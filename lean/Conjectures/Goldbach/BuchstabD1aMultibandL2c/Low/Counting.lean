import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Low.High
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Low.Integral

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, BuchstabD1a1717GrhThreshold and
BuchstabD1aMultibandL1 at aad9fe7. Changed sieve threshold, bands, grid and reward.
-/
section
namespace CubicStudy
def pool (N : ℕ) := (Finset.range N).filter fun p => Nat.Prime p ∧ Nat.Coprime (N-p) N
def hit (N p : ℕ) : ℤ := 1 - if 3 ≤ (N-p).primeFactorsList.length then 1 else 0
def CountBound : Prop := by
  classical
  exact
    let C2 : ℝ := ∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1
    let Θ : ℕ → ℝ := fun N =>
      (C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (2516771 / 1000000 - η) * Θ N ≤ ((∑ p ∈ pool N, hit N p : ℤ) : ℝ)

theorem reduce (h : CountBound) : (by
  classical
  exact
    let C2 : ℝ := ∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1
    let Θ : ℕ → ℝ := fun N =>
      (C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2
    ∃ (R M : ℕ) (root : Fin R → Fin M) (γ : Fin R → ℕ) (φ : Fin M → ℕ)
        (ψ : Fin M → Fin M → ℕ) (χ : Fin M → Fin M → Fin M → ℕ) (D : ℕ)
        (B : ℕ → Fin (M + 1) → ℝ),
      let pairWays (c : Fin M → ℕ) (i j : Fin M) : ℕ :=
        if j ≤ i then (if i = j then (c i).choose 2 else c i * c j) else 0
      let tripleWays (c : Fin M → ℕ) (i j k : Fin M) : ℕ :=
        if k ≤ j ∧ j ≤ i then
          if i = j ∧ j = k then (c i).choose 3
          else if i = j then (c i).choose 2 * c k
          else if j = k then c i * (c j).choose 2
          else c i * c j * c k
        else 0
      let weight (c : Fin M → ℕ) : ℤ :=
        (∑ r : Fin R, if (∀ j : Fin M, j < root r → c j = 0) then (γ r : ℤ) else 0) -
        (∑ i : Fin M, (φ i : ℤ) * (c i : ℤ)) +
        (∑ i : Fin M, ∑ j : Fin M, (ψ i j : ℤ) * (pairWays c i j : ℤ)) -
        (∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M, (χ i j k : ℤ) * (tripleWays c i j k : ℤ))
      let e (i j : Fin M) : ℕ := if i = j then 1 else 0
      0 < D ∧ (∑ r : Fin R, γ r) ≤ D ∧
      (∀ i : Fin M, weight (e i) ≤ (D : ℤ)) ∧
      (∀ i j : Fin M, j ≤ i → weight (fun k => e i k + e j k) ≤ (D : ℤ)) ∧
      (∀ N : ℕ, 4 ≤ N → (∀ i : Fin M, B N i.castSucc < B N i.succ) ∧
        B N (Fin.last M) = (N : ℝ)) ∧
      (∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
        let P := (Finset.range N).filter fun p : ℕ => p.Prime ∧ Nat.Coprime (N - p) N ∧
          (∀ q : ℕ, q.Prime → q ∣ N - p → B N 0 ≤ (q : ℝ))
        let total : ℤ := ∑ p ∈ P,
          let factors := (N - p).primeFactorsList
          let c (i : Fin M) := factors.countP (fun q : ℕ =>
            decide (B N i.castSucc ≤ (q : ℝ) ∧ (q : ℝ) < B N i.succ))
          let w := weight c
          w - (if 3 ≤ factors.length then max 0 w else 0)
        (D : ℝ) * ((2516771 / 1000000 - η) * Θ N) ≤ (total : ℝ))) := by
  classical
  refine ⟨1, 1, fun _ => 0, fun _ => 1, fun _ => 0, fun _ _ => 0,
    fun _ _ _ => 0, 1, fun N i => if i.val = 0 then 0 else (N : ℝ), ?_⟩
  refine ⟨by decide, by simp, ?_, ?_, ?_, ?_⟩
  · intro i
    simp
  · intro i j _
    simp
  · intro N hN
    constructor
    · intro i
      simp
      positivity
    · simp
  · intro η hη
    obtain ⟨n, hn⟩ := h η hη
    refine ⟨n, fun N hn' he => ?_⟩
    simpa [pool, hit] using hn N hn' he
end CubicStudy

end

section

noncomputable section
namespace L2c07
open Finset Filter
open scoped Classical
def defect (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1)^2 else 0

def universal : ℝ := ∏' p : ℕ, (1 - defect p)

def divisorFactor (N : ℕ) : ℝ :=
  ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1) / ((p : ℝ)-2)

def sing (N : ℕ) : ℝ := universal * divisorFactor N

def H (N : ℕ) : ℝ := sing N * (N : ℝ) / Real.log (N : ℝ)^2

def primeInputs (N : ℕ) : Finset ℕ :=
  (range N).filter (fun p => p.Prime ∧ ¬ p ∣ N)

def allowed (N : ℕ) : Finset ℕ :=
  (range (N+1)).filter (fun q => q.Prime ∧ 2 < q ∧ ¬ q ∣ N)

def hasSurvived (N m : ℕ) : Prop :=
  ∀ q ∈ allowed N, (q : ℝ) < (N : ℝ) ^ (7 / 100 : ℝ) → ¬ q ∣ m

def interval (N m : ℕ) (x y : ℝ) : Finset ℕ :=
  m.primeFactors.filter fun p => (N : ℝ)^x ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ)^y

def picked (N : ℕ) (x : ℝ) : Finset ℕ :=
  (range N).filter fun p => p.Prime ∧ ¬ p ∣ N ∧
    ∀ q : ℕ, q.Prime → q ∣ N-p → (N:ℝ)^x ≤ (q:ℝ)


def good (N : ℕ) := (range N).filter fun p =>
  p.Prime ∧ (N-p).Coprime N ∧ (N-p).primeFactorsList.length ≤ 2
def squareCost (N : ℕ) : Finset ℕ :=
  (range N).filter fun p => N-p = 1 ∨ ∃ q : ℕ, (N:ℝ)^(7/100:ℝ) ≤ q ∧ q^2 ∣ N-p

def theta (N : ℕ) : ℝ :=
  (∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1)^2 else 1) *
    (∏ p ∈ N.primeFactors.filter (2 < ·), ((p:ℝ)-1) / ((p:ℝ)-2)) *
    (N:ℝ) / (Real.log (N:ℝ))^2

theorem scale_eq (N : ℕ) : H N = theta N := by
  have h : Function.mulSupport (fun p : ℕ => 1 - defect p) ⊆
      {p : ℕ | p.Prime} := by
    intro p hp
    by_contra hn
    exact hp (by simp [defect, show ¬ p.Prime from hn])
  unfold H sing universal divisorFactor theta
  rw [← tprod_subtype_eq_of_mulSupport_subset h]
  congr 4
  funext p
  by_cases h₂ : 2 < p.val <;> simp [defect,show p.val.Prime from p.property,h₂]


end L2c07
end

end

section
noncomputable section
open Finset Filter
open scoped Classical
namespace L2c07

def live (N p : ℕ) : Prop := p ∈ primeInputs N ∧ hasSurvived N (N-p)
instance (N p : ℕ) : Decidable (live N p) :=
  @instDecidableAnd _ _ (Finset.decidableMem p (primeInputs N))
    (Classical.propDecidable (hasSurvived N (N-p)))
def inputs (N : ℕ) := (range N).filter (live N)
def weigh (N : ℕ) (w : ℕ → ℕ → ℝ) :=
  (∑ p ∈ range N, if live N p then w N (N-p) else 0) / H N

def A (N m : ℕ) := interval N m (7/100) (108/1000)
def B (N m : ℕ) := interval N m (108/1000) (193/1000)
def C (N m : ℕ) := interval N m (193/1000) (239/1000)
def D (N m : ℕ) := interval N m (239/1000) (3328/10000)
def U (N m : ℕ) := interval N m (7/100) (193/1000)

theorem mem_picked {N p : ℕ} (he : Even N) (h : p ∈ inputs N) :
    p ∈ picked N (7/100) := by
  obtain ⟨hp, hpi, hs⟩ := mem_filter.mp h
  obtain ⟨_,hpr,hnd⟩ := mem_filter.mp hpi
  have hpN := mem_range.mp hp
  refine mem_filter.mpr ⟨hp,hpr,hnd,fun q hq hdiv => ?_⟩
  have hqn : ¬ q ∣ N := by
    intro hn
    have hd := Nat.dvd_sub hn hdiv
    rw [show N-(N-p) = p by omega] at hd
    exact hnd ((Nat.prime_dvd_prime_iff_eq hq hpr).mp hd ▸ hn)
  have hq2 : 2 < q := lt_of_le_of_ne hq.two_le (by
    rintro rfl
    exact hqn (even_iff_two_dvd.mp he))
  have hqN : q ≤ N := (Nat.le_of_dvd (by omega) hdiv).trans (Nat.sub_le _ _)
  have hqa : q ∈ allowed N := mem_filter.mpr
    ⟨mem_range.mpr (by omega),hq,hq2,hqn⟩
  exact le_of_not_gt (fun h => hs q hqa h hdiv)


def poly (a b c d : ℕ) : ℝ := (Pack.gain a b c d:ℝ) - (Pack.loss a b c d:ℝ)
def score (N m : ℕ) := poly (A N m).card (B N m).card (C N m).card (D N m).card
end L2c07
end
end
section
open Finset LC07
namespace L2c07

theorem poly_cost (a b c d e : ℕ) (h : Pack.lowerCost [a,b,c,d,e] < 10000) :
    poly a b c d ≤ (Pack.coeff [a,b,c,d,e]:ℝ) := by
  simp only [poly, Pack.coeff, ite_eq_left h,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Option.getD_some]
  apply sub_le_iff_le_add.mpr
  have hr (x y : ℕ) : x ≤ x-y+y := by omega
  exact_mod_cast hr (Pack.gain a b c d) (Pack.loss a b c d)

set_option maxHeartbeats 1300000 in
theorem poly_low {a b c d : ℕ} (h : a+b+c+d ≤ 2) :
    poly a b c d ≤ 48 := by
  rw [poly, sub_le_iff_le_add]
  suffices Pack.gain a b c d ≤ 48 + Pack.loss a b c d by exact_mod_cast this
  have ha : a ≤ 2 := by omega
  have hb : b ≤ 2 := by omega
  have hc : c ≤ 2 := by omega
  have hd : d ≤ 2 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    first | omega | decide

theorem poly_high {a b c d : ℕ} (ha : a ≤ 14) (hb : b ≤ 14) (hc : c ≤ 14) (hd : d ≤ 14) :
    poly a b c d ≤ 16000 := by
  have hg : Pack.gain a b c d ≤ Pack.gain 14 14 14 14 := by
    have h₁ := Nat.choose_le_choose 2 ha
    have h₂ := Nat.choose_le_choose 2 hb
    unfold Pack.gain
    gcongr
  have h : Pack.gain a b c d ≤ 16000 := hg.trans (by decide)
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans (by exact_mod_cast h)

theorem sum_counts (l : List (Fin 5)) :
    l.count 0 + l.count 1 + l.count 2 + l.count 3 + l.count 4 = l.length := by
  induction l with
  | nil => simp
  | cons i l ih => fin_cases i <;> simp [List.count_cons] <;> omega

theorem occ_sum (N m : ℕ) : (occupation N m).sum = m.primeFactorsList.length := by
  simpa [occupation,add_assoc] using sum_counts (m.primeFactorsList.map (factorClass N))

end L2c07

end

section
open LC07 Finset
open scoped Classical
namespace L2c07

variable {N p m : ℕ}

theorem rank_bound (hn : 1 < N) (hm : 0 < m) (hu : m ≤ N)
    (hr : ∀ q ∈ m.primeFactorsList, (N:ℝ)^(7/100:ℝ) ≤ (q:ℝ)) :
    m.primeFactorsList.length ≤ 14 := by
  have h1 : (1:ℝ) < N := by exact_mod_cast hn
  have aux (l : List ℕ) (hl : ∀ q ∈ l, (N:ℝ)^(7/100:ℝ) ≤ (q:ℝ)) :
      ((N:ℝ)^(7/100:ℝ))^l.length ≤ (l.prod:ℝ) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.prod_cons,List.length_cons,pow_succ',Nat.cast_mul]
      exact mul_le_mul (hl a (by simp)) (ih (fun q hq => hl q (by simp [hq])))
        (by positivity) (by positivity)
  have h := aux _ hr
  rw [Nat.prod_primeFactorsList hm.ne', ← Real.rpow_mul_natCast (by positivity)] at h
  have h' := h.trans (Nat.cast_le.mpr hu)
  conv_rhs at h' => rw [← Real.rpow_one (N:ℝ)]
  have ht := (Real.rpow_le_rpow_left_iff h1).mp h'
  by_contra! hbad
  have : (15:ℝ) ≤ m.primeFactorsList.length := by exact_mod_cast hbad
  linarith

theorem info (he : Even N) (hp : p ∈ inputs N) :
    p < N ∧ p.Prime ∧ ¬p ∣ N ∧
    ∀ q ∈ (N-p).primeFactorsList, (N:ℝ)^(7/100:ℝ) ≤ (q:ℝ) := by
  obtain ⟨hp',hpq,hpn,h⟩ := mem_filter.mp (mem_picked he hp)
  exact ⟨mem_range.mp hp',hpq,hpn,fun q hq =>
    h q (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq)⟩

theorem regular (he : Even N) (hp : p ∈ inputs N) (hs : p ∉ squareCost N) :
    applies N p := by
  obtain ⟨hN,hq,hnd,hr⟩ := info he hp
  have hs' := fun h => hs (mem_filter.mpr ⟨mem_range.mpr hN,h⟩)
  refine ⟨hq,hnd,by have : N-p ≠ 1 := fun h => hs' (Or.inl h); omega,?_,hr⟩
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hpr hd
  rw [← sq] at hd
  have hdiv := dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hd
  exact hs' (.inr ⟨q, hr q ((Nat.mem_primeFactorsList (by omega : N-p ≠ 0)).mpr
    ⟨hpr,hdiv⟩),hd⟩)

end L2c07

end

section
open Finset LC07
namespace L2c07

variable {N m : ℕ}

theorem count_band (hm : 0 < m) (hs : Squarefree m) (i : Fin 5) (a b : ℝ)
    (h : ∀ q ∈ m.primeFactorsList, factorClass N q = i ↔
        (N:ℝ)^a ≤ (q:ℝ) ∧ (q:ℝ) < (N:ℝ)^b) :
    (m.primeFactorsList.map (factorClass N)).count i = (interval N m a b).card := by
  rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (((Nat.squarefree_iff_nodup_primeFactorsList hm.ne').mp hs).filter _)]
  congr 1
  ext q
  rw [List.mem_toFinset,List.mem_filter,interval,mem_filter,← Nat.toFinset_factors,List.mem_toFinset]
  exact and_congr_right fun hq => (beq_iff_eq.trans (h q hq))

set_option maxHeartbeats 1000000 in
theorem classes (hn : 1 < N) (hm : 0 < m) (hs : Squarefree m)
    (hr : ∀ q ∈ m.primeFactorsList, (N:ℝ)^(7/100:ℝ) ≤ (q:ℝ)) :
    ∃ e : ℕ, occupation N m = [(A N m).card,(B N m).card,(C N m).card,(D N m).card,e] := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn.le
  have h₁ := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (108:ℝ)/1000 ≤ 193/1000)
  have h₂ := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (193:ℝ)/1000 ≤ 239/1000)
  have h₃ := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (239:ℝ)/1000 ≤ 3328/10000)
  refine ⟨(m.primeFactorsList.map (factorClass N)).count 4,?_⟩
  simp only [occupation,A,B,C,D,List.cons.injEq]
  refine ⟨count_band hm hs 0 _ _ ?_,count_band hm hs 1 _ _ ?_,
    count_band hm hs 2 _ _ ?_,count_band hm hs 3 _ _ ?_,by simp⟩
  all_goals
    intro q hq
    have := hr q hq
    unfold factorClass
    split_ifs <;> norm_num <;> grind


theorem high_score (hn : 1 < N) (hm : 0 < m) (hu : m ≤ N)
    (hr : ∀ q ∈ m.primeFactorsList, (N:ℝ)^(7/100:ℝ) ≤ (q:ℝ)) : score N m ≤ 16000 := by
  have ha : m.primeFactors.card ≤ 14 :=
    (Nat.toFinset_factors m ▸ List.toFinset_card_le m.primeFactorsList).trans (rank_bound hn hm hu hr)
  apply poly_high <;> exact (card_filter_le ..).trans ha

private def vSum (l : List (Fin 5)) : ℕ :=
  700*l.count 0 + 1080*l.count 1 + 1930*l.count 2 + 2390*l.count 3 + 3328*l.count 4

private theorem vSum_cons (i : Fin 5) (l : List (Fin 5)) :
    vSum (i :: l) = endpoints[i.val]?.getD 0 + vSum l := by
  fin_cases i <;> norm_num [vSum,List.count_cons,endpoints] <;> omega

set_option maxHeartbeats 800000 in
private lemma class_range {N q : ℕ} (hl : (N:ℝ) ^ (7/100:ℝ) ≤ (q:ℝ)) (hu : q < N) :
    (N:ℝ)^edge (factorClass N q).val ≤ q ∧
      (q:ℝ) < (N:ℝ)^edge ((factorClass N q).val+1) := by
  have hn : (q:ℝ) < N := by exact_mod_cast hu
  unfold factorClass
  split_ifs <;> norm_num [edge,endpoints] at * <;>
    exact ⟨by first | assumption | exact le_of_not_gt (by assumption),by assumption⟩


theorem occupation_lt (hn : 1 < N) (hm : 0 < m) (hu : m < N)
    (hr : ∀ q ∈ m.primeFactorsList, (N:ℝ)^(7/100:ℝ) ≤ (q:ℝ)) :
    Pack.lowerCost (occupation N m) < 10000 := by
  have h1 : (1:ℝ) < N := by exact_mod_cast hn
  have aux (l : List ℕ) (hl : ∀ q ∈ l, (N:ℝ)^(7/100:ℝ) ≤ (q:ℝ) ∧ q < N) :
      (N:ℝ)^((vSum (l.map (factorClass N)):ℝ)/10000) ≤ (l.prod:ℝ) := by
    induction l with
    | nil => simp [vSum]
    | cons a l ih =>
      rw [List.prod_cons,List.map_cons,vSum_cons,Nat.cast_add,add_div,
        Real.rpow_add (by positivity),Nat.cast_mul]
      have h := hl a (by simp)
      exact mul_le_mul (class_range h.1 h.2).1 (ih (fun q hq => hl q (by simp [hq])))
        (by positivity) (by positivity)
  have h := aux m.primeFactorsList (fun q hq => ⟨hr q hq,
    (Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactorsList hq)).trans_lt hu⟩)
  rw [Nat.prod_primeFactorsList hm.ne'] at h
  have h' := h.trans_lt (Nat.cast_lt.mpr hu)
  conv_rhs at h' => rw [← Real.rpow_one (N:ℝ)]
  have ht := (Real.rpow_lt_rpow_left_iff h1).mp h'
  change vSum (m.primeFactorsList.map (factorClass N)) < 10000
  exact_mod_cast (show (vSum (m.primeFactorsList.map (factorClass N)):ℝ) < 10000 by linarith)

open Pack
private theorem high_zero (v : List ℕ) (hv : v.length = 5)
    (ha : 12 ≤ v.sum) (hb : v.sum ≤ 14) : Pack.coeff v = 0 := by
  have mem : ∀ (u : List ℕ) (k t : ℕ), u.length = k → u.sum = t → u ∈ comps k t := by
    intro u
    induction u with
    | nil =>
      intro k t hk ht
      subst k t
      simp [comps]
    | cons x u ih =>
      intro k t hk ht
      subst k t
      change x::u ∈ (List.range ((x::u).sum+1)).flatMap
        (fun i => (comps u.length ((x::u).sum-i)).map (i :: ·))
      simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.sum_cons]
      exact ⟨x,by omega,u,ih _ _ rfl (by omega),rfl⟩
  have h := mem v 5 v.sum hv rfl
  have hx : (comps 5 v.sum).all (fun u => coeff u == 0) = true := by
    generalize v.sum = s at *
    interval_cases s
    · exact high12
    · exact high13
    · exact high14
  exact beq_iff_eq.mp (List.all_eq_true.mp hx v h)

end L2c07

end

section
open Filter Finset
namespace L2c07


set_option maxHeartbeats 1700000 in
theorem score_eq (N : ℕ) :
    (∑ p ∈ inputs N, score N (N-p)) / H N =
    48 * weigh N (fun _ _ => 1) -
    39 * weigh N (fun n m => ((A n m).card:ℝ)) -
    30 * weigh N (fun n m => ((B n m).card:ℝ)) -
    24 * weigh N (fun n m => ((C n m).card:ℝ)) -
    18 * weigh N (fun n m => ((D n m).card:ℝ)) +
    30 * weigh N (fun n m => ((A n m).card.choose 2 : ℝ)) +
    21 * weigh N (fun n m => ((A n m).card:ℝ) * ((B n m).card:ℝ)) +
    15 * weigh N (fun n m => ((A n m).card:ℝ) * ((C n m).card:ℝ)) +
    9 * weigh N (fun n m => ((A n m).card:ℝ) * ((D n m).card:ℝ)) +
    12 * weigh N (fun n m => ((B n m).card.choose 2 : ℝ)) +
    6 * weigh N (fun n m => ((B n m).card:ℝ) * ((C n m).card:ℝ)) -
    21 * weigh N (fun n m => ((A n m).card.choose 3 : ℝ)) -
    12 * weigh N (fun n m => ((A n m).card.choose 2 : ℝ) * ((B n m).card:ℝ)) -
    8 * weigh N (fun n m => ((A n m).card.choose 2 : ℝ) * ((C n m).card:ℝ)) -
    6 * weigh N (fun n m => ((A n m).card:ℝ) * ((B n m).card.choose 2 : ℝ)) := by
  simp only [weigh,← sum_filter,inputs,score,poly,Pack.gain,Pack.loss,Nat.cast_mul,
    Nat.cast_add,Nat.cast_ofNat,sum_add_distrib,sum_sub_distrib,mul_assoc,← mul_sum]
  rw [show (∑ _ ∈ (range N).filter (live N), (48:ℝ)) =
      48 * ∑ _ ∈ (range N).filter (live N), (1:ℝ) by simp [sum_const,mul_comm]]
  ring

end L2c07

end

section
open Finset LC07
open scoped Classical
noncomputable section
namespace L2c07
open Pack

def surcharge (N p : ℕ) (c : ℕ × List ℕ) : ℝ :=
  if p ∈ targets (c.1-1) c.2 N then coeff c.2 else 0

theorem surcharge_nn (N p : ℕ) (c : ℕ × List ℕ) : 0 ≤ surcharge N p c := by
  unfold surcharge
  split <;> positivity

set_option maxHeartbeats 1500000 in
theorem point {N p : ℕ} (hN : 1 < N) (he : Even N) (hp : p ∈ inputs N) :
    score N (N-p) ≤ (if p ∈ good N then (48:ℝ) else 0) +
      (if p ∈ squareCost N then (16000:ℝ) else 0) + ∑ c ∈ patterns, surcharge N p c := by
  obtain ⟨hpN,hpr,hnd,hr⟩ := info he hp
  have hm0 : 0 < N-p := by omega
  have hlen := rank_bound hN hm0 (Nat.sub_le N p) hr
  have ho : 0 ≤ (if p ∈ good N then (48:ℝ) else 0) := by split <;> norm_num
  have hz := sum_nonneg (s:=patterns) (fun c _ => surcharge_nn N p c)
  by_cases hs : p ∈ squareCost N
  · have hl := high_score hN hm0 (Nat.sub_le N p) hr
    rw [ite_eq_left hs]
    linarith only [hl,ho,hz]
  rw [ite_eq_right hs,add_zero]
  have ha := regular he hp hs
  obtain ⟨e,hv⟩ := classes hN hm0 ha.2.2.2.1 hr
  have hsum := occ_sum N (N-p)
  by_cases ht : (N-p).primeFactorsList.length ≤ 2
  · have hg : p ∈ good N := mem_filter.mpr ⟨mem_range.mpr hpN,hpr,
      (Nat.coprime_self_sub_left hpN.le).mpr (hpr.coprime_iff_not_dvd.mpr hnd),ht⟩
    rw [ite_eq_left hg]
    refine (poly_low ?_).trans (le_add_of_nonneg_right hz)
    rw [hv] at hsum
    simp only [List.sum_cons,List.sum_nil] at hsum
    omega

  have hb := occupation_lt hN hm0 (show N-p < N by have := hpr.pos; omega) hr
  have ht' : score N (N-p) ≤ (coeff (occupation N (N-p)):ℝ) := by
    rw [hv] at hb ⊢
    exact poly_cost _ _ _ _ _ hb
  by_cases small : (N-p).primeFactorsList.length ≤ 11
  case neg =>
    have hzero := high_zero (occupation N (N-p)) (by rw [hv]; rfl) (by omega) (by omega)
    rw [hzero,Nat.cast_zero] at ht'
    exact ht'.trans (add_nonneg ho hz)
  let c := ((N-p).primeFactorsList.length,occupation N (N-p))
  have hc : c ∈ patterns := List.mem_toFinset.mpr ((enumeration.1 _ _).mpr
    ⟨by omega,small,by rw [hv]; rfl,hsum⟩)
  have hmem : p ∈ targets (c.1-1) c.2 N := by
    refine mem_filter.mpr ⟨mem_range.mpr hpN,ha,?_⟩
    simp only [c,Nat.sub_add_cancel (show 1 ≤ (N-p).primeFactorsList.length by omega)]
  refine le_trans ?_ (le_add_of_nonneg_left ho)
  refine le_trans ?_ (single_le_sum (f:=surcharge N p) (fun i _ => surcharge_nn N p i) hc)
  rw [surcharge,ite_eq_left hmem]
  change score N (N-p) ≤ (coeff (occupation N (N-p)):ℝ)
  exact ht'

end L2c07
end

end

section
open Finset Filter LC07
open scoped Classical
namespace L2c07
open Pack

theorem sum_cap (s t : Finset ℕ) {w : ℝ} (hw : 0 ≤ w) :
    (∑ p ∈ s, if p ∈ t then w else 0) ≤ w * t.card := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (card_le_card (show s.filter (· ∈ t) ⊆ t from fun _ h => (mem_filter.mp h).2))) hw


noncomputable def penalty (N : ℕ) : ℝ :=
  ∑ c ∈ patterns, (coeff c.2:ℝ) * (targets (c.1-1) c.2 N).card

theorem score_upper {N : ℕ} (hn : 1 < N) (he : Even N) :
    (∑ p ∈ inputs N, score N (N-p)) ≤
      48 * (good N).card + 16000 * (squareCost N).card + penalty N := by
  refine (sum_le_sum fun _ h => point hn he h).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_comm (s:=inputs N) (t:=patterns)]
  refine add_le_add (add_le_add (sum_cap _ _ (by norm_num)) (sum_cap _ _ (by norm_num))) ?_
  exact sum_le_sum fun c _ => sum_cap _ _ (Nat.cast_nonneg (coeff c.2))


def SignedLower : Prop :=
  ∀ᶠ N : ℕ in atTop, Even N →
    48 * 4.5417 ≤ (∑ p ∈ inputs N, score N (N-p)) / H N

theorem good_eq (N : ℕ) :
    ((∑ p ∈ CubicStudy.pool N, CubicStudy.hit N p : ℤ) : ℝ) = ((good N).card:ℝ) := by
  have he (p : ℕ) : CubicStudy.hit N p =
      if (N-p).primeFactorsList.length ≤ 2 then (1:ℤ) else 0 := by
    unfold CubicStudy.hit
    split_ifs <;> omega
  simp only [he, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  simp [CubicStudy.pool,good,filter_filter,and_assoc]

theorem count_of_bounds
    (hm : SignedLower)
    (hc : ∀ᶠ N : ℕ in atTop, Even N → penalty N / H N ≤ 97.18898)
    (hs : ∀ᶠ N : ℕ in atTop, ((squareCost N).card : ℝ) ≤ 1/100000000 * H N)
    (hp : ∀ N : ℕ, 1 < N → 0 < H N) : CubicStudy.CountBound := by
  intro η hη
  apply eventually_atTop.mp
  filter_upwards [hm,hc,hs,eventually_gt_atTop 1] with N h₁ h₃ h₄ hn he
  have hpos := hp N hn
  have lo := h₁ he
  have hlo := (le_div_iff₀ hpos).mp lo
  have hhi := (div_le_iff₀ hpos).mp (h₃ he)
  change (2516771/1000000-η) * theta N ≤ _
  rw [← scale_eq,good_eq]
  linarith only [hlo,hhi,h₄,hpos,score_upper hn he,mul_pos hη hpos]

end L2c07

end
