import Conjectures.Goldbach.FcxSquareSmall.Fibre
import Conjectures.Goldbach.FcxSquareSmall.Dihedral

/-
SPDX-License-Identifier: Apache-2.0
Sum the local estimates for the signature (2,3,n).
The finite support and fibre arguments adapt Covers and FourthRoots
from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/

noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape

/-- An integer whose support contains the primes of the measured term. -/
def Carrier (u l : ℕ) := 0 < l ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∣ l

def dyadicBonus (u : ℕ) : ℝ := if 2 ∣ u then 0.05888 else 0

def triadicCost (u : ℕ) : ℝ := if 3 ∣ u then 0.09464 else 0.25

def targetIso (u l : ℕ) (p : Nat.Primes) :=
  0.18213 * u.factorization p.val - 0.12506 * l.factorization p.val +
    (if p.val = 2 then dyadicBonus u else 0) - (if p.val = 3 then triadicCost u else 0)

theorem target_sum (u l : ℕ) : HasPrimeSum (targetIso u l)
    (0.18213 * log u - 0.12506 * log l + dyadicBonus u * log 2 - triadicCost u * log 3) := by
  refine (((((HasPrimeSum.factorization u).const_mul 0.18213).sub
    ((HasPrimeSum.factorization l).const_mul 0.12506)).add
    (HasPrimeSum.two.const_mul (dyadicBonus u))).sub
    (HasPrimeSum.three.const_mul (triadicCost u))).congr ?_
  intro p
  simp [targetIso,mul_ite]

variable {t u v l : ℕ} {p : Nat.Primes} {X Y' : ℤ}

lemma target_on (hl : Carrier u l) (hu : p.val ∣ u) :
    targetIso u l p ≤ earnIso (u.factorization p.val) + bonusIso p.val := by
  have ha : (1:ℝ) ≤ l.factorization p.val := by
    exact_mod_cast (show 1 ≤ l.factorization p.val from
      p.prop.factorization_pos_of_dvd hl.1.ne' (hl.2 _ p.prop hu))
  rcases prime_cases p.val with h|h|h
  · rw [h] at hu
    simp only [targetIso,earnIso,bonusIso,h,dyadicBonus,hu,ite_true,ite_eq_right (show (2:ℕ) ≠ 3 by decide)] at ha ⊢
    linarith
  · rw [h] at hu
    simp only [targetIso,earnIso,bonusIso,h,triadicCost,hu,ite_true,ite_eq_right (show (3:ℕ) ≠ 2 by decide)] at ha ⊢
    linarith
  simp only [targetIso,earnIso,bonusIso,ite_eq_right (show p.val ≠ 2 by omega),
    ite_eq_right (show p.val ≠ 3 by omega)]
  linarith

lemma target_off (l : ℕ) (hu : ¬p.val ∣ u) : targetIso u l p ≤ awayDIso p.val := by
  have ha : (0:ℝ) ≤ l.factorization p.val := by positivity
  rw [targetIso,vanishes hu,Nat.cast_zero,mul_zero]
  rcases prime_cases p.val with h|h|h
  · rw [h] at hu
    norm_num [awayDIso,h,dyadicBonus,hu] at ha ⊢
  · rw [h] at hu
    norm_num [awayDIso,h,triadicCost,hu] at ha ⊢
  simp only [awayDIso,ite_eq_right (show p.val ≠ 2 by omega),
    ite_eq_right (show p.val ≠ 3 by omega)]
  linarith

lemma localIso_bound (h : Signed t u v X Y') (ft : Full 3 t) (fu : Full 11 u)
    (fv : Full 2 v) (hl : Carrier u l)
    (p : Nat.Primes) {w x y : PadicAlgCl p.val} (hw : hex.Root w)
    (hx : x^2 = X) (hy : y^2 = Y') :
    LocalIso .first w (x+y) (x-y) (targetIso u l p) := by
  by_cases hu : p.val ∣ u
  · have hv := cop_not h.sum.bc hu
    refine LocalIso.mono ?_ (target_on hl hu)
    simpa only [ε,ite_true,one_mul,nearGain] using local_prime_near hw true
      (m:=u.factorization p.val) (fu _ p.prop hu)
      (x:=x) (y:=y) (hx.symm ▸ h.at_left hv) (hy.symm ▸ h.jet_right)
  refine LocalIso.mono ?_ (target_off l hu)
  by_cases hv : p.val ∣ v
  · apply local_swapIso
    simpa [ε,nearGain,add_comm y x] using local_prime_near hw false
      (m:=v.factorization p.val) (fv _ p.prop hv)
      (x:=y) (y:=x) (hy.symm ▸ h.at_right hu) (hx.symm ▸ h.jet_left)
  by_cases ht : p.val ∣ t
  · exact local_D_awayIso hw (by exact_mod_cast (ft _ p.property ht) :
      (3:ℝ) ≤ t.factorization p.val) (hy.symm ▸ h.at_right hu)
      (by rw [hx,hy]; exact h.jet_diff)
  have hp : p.val ≠ 2 := by
    intro he
    rw [he] at ht hu hv
    exact hv (h.even ht hu)
  exact local_D_unitIso hp hw (hx.symm ▸ h.at_left hv) (hy.symm ▸ h.at_right hu)
    (by rw [hx,hy]; exact (h.at_diff ht).val)

/-- The main height estimate. Here t is the cube, u is the high power and
v is the square. The carrier l can be the radical of the high power. -/
theorem signature_bound (hs : Signed t u v X Y') (hnr : ¬ IsSquare (-3*X*Y'))
    (ft : Full 3 t) (fu : Full 11 u) (fv : Full 2 v) (hl : Carrier u l) :
    0.18213 * log u - 0.12506 * log l + dyadicBonus u * log 2 - triadicCost u * log 3
      < logHt t u v / 6 + 0.19178 := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (show 0 < 2 by decide)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y':Qbar) (show 0 < 2 by decide)
  obtain ⟨w,hw⟩ := hex.exists_root Qbar
  have hn := hs.branch_ne (by decide) hx hy
  have hm : primeSum (targetIso u l) ≤ logHt t u v/6 + log 2/2 + log 3/4 + CoverIso.first.fee := by
    refine isolated_comparison w (fun _ : Unit => x+y) (fun _ => x-y) _ _ hw (fun _ => hn) ?_
      (target_sum u l).fin ?_ ?_
    · intro _ z hz
      exact Quadratic.dIso hw hnr hs.ne hx hy ((eq_div_iff hn.2).mp hz)
    · intro σ
      simp only [map_add,map_sub,Fintype.sum_unique,Fintype.card_unit,Nat.cast_one,one_mul]
      exact hs.archIso (x := σ x) (y := σ y)
        (by rw [← map_pow,hx,map_intCast]) (by rw [← map_pow,hy,map_intCast])
    · intro p σ
      refine ⟨fun _ => targetIso u l p,fun _ => ?_,by simp⟩
      rw [map_add,map_sub]
      exact localIso_bound hs ft fu fv hl p (hw.map σ)
        (by rw [← map_pow,hx,map_intCast]) (by rw [← map_pow,hy,map_intCast])
  rw [(target_sum u l).eq] at hm
  linarith only [hm, feeIso_lt .first,log_two_lt_d9,log_three_lt_d9]

end OrderTriple
end
