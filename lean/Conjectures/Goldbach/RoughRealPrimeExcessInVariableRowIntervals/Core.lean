import Conjectures.Goldbach.RoughPrimeReflectionsByRankAndFactorWindow
import Conjectures.Goldbach.RoughRealPrimeExcessInVariableRowIntervals.Defs

noncomputable section
open Finset
open scoped Classical
namespace PEx

-- Adapting the interval, endpoint and factor arguments of xianjierenjian77-dev.
def core (N:ℕ) (l h:ℕ → ℕ) (d:ℕ) :=
  (I N l h d).filter fun q => ((d*q:ℕ):ℝ)+RR.gap N ≤ N
def edge (N:ℕ) (l h:ℕ → ℕ) (d:ℕ) :=
  (I N l h d).filter fun q => (N:ℝ) < ((d*q:ℕ):ℝ)+RR.gap N
def box (a:ℝ) (N d:ℕ) := (N:ℝ)^a≤d ∧ (d:ℝ)≤(N:ℝ)^(1-a)
def row (a:ℝ) (N d:ℕ) := box a N d ∧ (N:ℝ)^a≤(d.minFac:ℝ)
variable {N d q : ℕ} {a z : ℝ} {l h : ℕ → ℕ}
theorem span_eq (N d:ℕ) (l h:ℕ → ℕ) :
    RR.Q (fun e => RR.bot (core N l h e)) (fun e => RR.top (core N l h e)) d =
    core N l h d := by
  by_cases hn : (core N l h d).Nonempty
  · simp only [RR.Q,RR.bot,RR.top,dite_eq_left hn]
    ext q
    rw [mem_filter,mem_Icc]
    constructor
    · rintro ⟨⟨hl,hh⟩,hp⟩
      obtain ⟨hm,_⟩ := mem_filter.mp (min'_mem _ hn)
      obtain ⟨hu,hgap⟩ := mem_filter.mp (max'_mem _ hn)
      obtain ⟨hb,h1,_⟩ := mem_filter.mp hm
      obtain ⟨ht,_,h2⟩ := mem_filter.mp hu
      obtain ⟨hN,_,hlt,_⟩ := mem_filter.mp ht
      have mul := Nat.mul_le_mul_left d hh
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
        (hh.trans_lt (mem_range.mp hN)),hp,mul.trans_lt hlt,
        fun p h => ((mem_filter.mp hb).2.2.2 p h).trans_le hl⟩,
        h1.trans hl,hh.trans h2⟩,(add_le_add_left (Nat.cast_le.mpr mul) _).trans hgap⟩
    · intro hq
      exact ⟨⟨min'_le _ q hq,le_max' _ q hq⟩,
        (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).2.1⟩
  · simp [RR.Q,RR.bot,RR.top,not_nonempty_iff_eq_empty.mp hn,Nat.not_prime_zero]

theorem geom (hN:4≤N) (hz:(N:ℝ)^a ≤ z) (hd:d ∈ D N z) (hq:q ∈ Q N d) :
    row a N d ∧ box a N q := by
  obtain ⟨hi,hs,hw⟩ := mem_filter.mp hd
  have hd₂ := (mem_Ico.mp hi).1
  have hm:d.minFac ∈ d.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd d,hs.ne_zero⟩
  have hmin := hz.trans (hw _ hm)
  have hd' : (N:ℝ)^a ≤ (d:ℝ) := hmin.trans (Nat.cast_le.mpr
    (Nat.le_of_dvd (by omega) (Nat.minFac_dvd d)))
  obtain ⟨_,_,hlt,hgt⟩ := mem_filter.mp hq
  have hq' := hmin.trans (Nat.cast_le.mpr (hgt _ hm).le)
  have hmul:(d:ℝ)*(q:ℝ)≤N := by exact_mod_cast hlt.le
  have hn:0<(N:ℝ) := by positivity
  have upper (x y:ℝ) (hx:0≤x) (hy:(N:ℝ)^a≤y) (hxy:x*y≤(N:ℝ)) :
      x≤(N:ℝ)^(1-a) := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hn a)
    rw [←Real.rpow_add hn,sub_add_cancel,Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left hy hx).trans hxy
  exact ⟨⟨⟨hd',upper _ _ (by positivity) hq' hmul⟩,hmin⟩,
    hq',upper _ _ (by positivity) hd' (by rwa [mul_comm])⟩

theorem hits {g:ℝ} (hn:4≤N) (he:Even N) (hg:0<g) (hg':g<1/4)
    (hgap:(N:ℝ)^(1/4:ℝ)<RR.gap N) :
    (((I N l h d).filter (fun q => (N-d*q).Prime)).card:ℝ) ≤
    (∑ q ∈ core N l h d, RR.H g N (N-d*q)) + ((edge N l h d).card:ℝ) := by
  unfold core edge
  rw [← sum_boole, ← sum_boole, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun q hx => ?_
  by_cases hsmall : ((d*q:ℕ):ℝ)+RR.gap N ≤ N
  · rw [ite_eq_left hsmall, ite_eq_right (not_lt.mpr hsmall), add_zero]
    split
    next hp =>
      have hlt := (mem_filter.mp (mem_filter.mp hx).1).2.2.1
      have hgN : (N:ℝ)^g < ((N-d*q:ℕ):ℝ) := by
        rw [Nat.cast_sub hlt.le]
        refine (Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast (show 1 ≤ N by omega)) hg'.le).trans_lt ?_
        linarith
      exact (RR.weight_one hn he hg hp hgN).ge
    next => unfold RR.H; exact sq_nonneg _
  · rw [ite_eq_right hsmall, ite_eq_left (lt_of_not_ge hsmall), zero_add]
    split <;> simp
