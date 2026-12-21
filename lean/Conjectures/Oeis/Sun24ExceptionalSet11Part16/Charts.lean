import Conjectures.Oeis.Sun24ExceptionalSet11Part16.Averaging
import Conjectures.Goldbach.Jacobi1829TwoSquareRepresentationFormula
import Conjectures.Oeis.Sun24AdmissibleChartAnd2adic

/-!
# A lower bound on the error for a missing representation

We use Sun24AdmissibleChartAnd2adic by roadtoagi and
Jacobi1829TwoSquareRepresentationFormula by konano. The involution
on divisors gives the exact pairing at each rational cutoff.

Proof by allezgavin with Codex (GPT-6.3-Astra).
-/

section XCJacPart

/- The two-square count is the approved Goldbach Proofs formalization
   of Jacobi's 1829 formula. We use it on the odd part of the remainder. -/
noncomputable section
namespace S24.XC
open Finset
open scoped Classical

private lemma two_lift {m v : ℕ} (hv : v ≤ 2) {i j : ℤ} (he : i^2+j^2 = (m:ℤ)) :
    ∃ a b : ℤ, a^2+b^2 = ((2^v*m : ℕ):ℤ) := by
  push_cast
  rw [← he]
  interval_cases v
  · exact ⟨i,j,by ring⟩
  · exact ⟨i+j,i-j,by ring⟩
  · exact ⟨2*i,2*j,by ring⟩

lemma lift_rep {m v a t n : ℕ} (hv : v ≤ 2) (he : n - F0 a t = 2^v*m)
    (hle : F0 a t ≤ n) (hsq : IsSquare (a^2 + 24*(t*(a+6*t))))
    {i j : ℤ} (h : i^2+j^2 = (m:ℤ)) : Represented n := by
  obtain ⟨z,w,hzw⟩ := two_lift hv h
  have h2 : z.natAbs^2+w.natAbs^2 = 2^v*m := by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq]
    exact hzw
  have hn : n = (a^2)^2 + (t*(a+6*t))^2 + z.natAbs^2 + w.natAbs^2 := by
    rw [add_assoc, h2, ← pow_mul]
    change n = F0 a t + 2^v*m
    omega
  have hsq' : IsSquare (a^2) := ⟨a,pow_two a⟩
  rcases le_total z.natAbs w.natAbs with hle|hle
  · exact ⟨_,_,_,_,hn,hle,hsq',hsq⟩
  · exact ⟨_,_,_,_,hn.trans (add_right_comm ..),hle,hsq',hsq⟩

lemma jacobi_zero {m : ℕ} (hm : 1 ≤ m)
    (hne : ∀ i j : ℤ, i^2+j^2 ≠ (m:ℤ)) :
    (∑ d ∈ m.divisors, chi d) = 0 := by
  have hJ : (((Icc (-(m:ℤ)) m ×ˢ Icc (-(m:ℤ)) m).filter
      fun q => q.1^2+q.2^2 = (m:ℤ)).card : ℤ) =
      4 * (((m.divisors.filter (fun d => d % 4=1)).card : ℤ) -
        ((m.divisors.filter (fun d => d % 4=3)).card : ℤ)) := by
    convert Conjectures.Goldbach.Jacobi1829TwoSquareRepresentationFormula m hm using 1 <;> congr! 10
  have he : ((Icc (-(m:ℤ)) m ×ˢ Icc (-(m:ℤ)) m).filter
      fun q => q.1^2+q.2^2 = (m:ℤ)) = ∅ :=
    filter_eq_empty_iff.mpr fun q _ => hne q.1 q.2
  rw [he,card_empty,Int.natCast_zero] at hJ
  have hc : (m.divisors.filter (fun d => d % 4=1)).card =
      (m.divisors.filter (fun d => d % 4=3)).card := by omega
  have hchi (d : ℕ) : chi d = (if d % 4=1 then (1:ℝ) else 0) -
      (if d % 4=3 then (1:ℝ) else 0) := by
    unfold chi
    split_ifs <;> norm_num; omega
  simp_rw [hchi]
  rw [sum_sub_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, hc, sub_self]

end S24.XC
end

end XCJacPart

section XCCutPart

noncomputable section
namespace S24.XC
open Finset
open scoped Classical

def leftD (P s : ℕ) := cut P s / scale P
def rightD (P s m : ℕ) := (scale P*m-1) / cut P s

lemma left_iff (P s d : ℕ) : d ≤ leftD P s ↔ scale P * d ≤ cut P s := by
  rw [leftD, Nat.le_div_iff_mul_le (scale_pos P), mul_comm d]

lemma right_iff {P m : ℕ} (hp : 1 ≤ P) (hm : 0 < m) (s d : ℕ) :
    d ≤ rightD P s m ↔ d * cut P s < scale P*m := by
  have h := Nat.mul_pos (scale_pos P) hm
  rw [rightD,Nat.le_div_iff_mul_le (cut_pos hp s)]
  omega

lemma right_scaled {P m r y : ℕ} (hp : 1 ≤ P) (hm : 0 < m)
    (hr : 1 ≤ r) (hy : y = r*m) (s d : ℕ) :
    d ≤ rightD P s m ↔ r*d*cut P s < scale P*y := by
  rw [right_iff hp hm,hy,mul_assoc,mul_left_comm (scale P) r m]
  exact ⟨fun h => Nat.mul_lt_mul_of_pos_left h hr,Nat.lt_of_mul_lt_mul_left⟩

lemma left_range {P s : ℕ} (hs : s < 4 * slots P) :
    P^2 ≤ leftD P s ∧ leftD P s ≤ Qmax P := by
  refine ⟨(left_iff ..).mpr (Nat.le_add_right (slots P) s),?_⟩
  have h := (left_iff P s _).mp (le_refl (leftD P s))
  have hlim : scale P * leftD P s < scale P * (5*P^2) := by
    rw [mul_left_comm (scale P) 5]
    exact h.trans_lt (cut_hi hs)
  have := Nat.lt_of_mul_lt_mul_left hlim
  unfold Qmax
  omega

lemma right_range {P s r y m : ℕ} (hp : 1 ≤ P) (hs : s < 4 * slots P)
    (hr : 1 ≤ r) (hr' : r ≤ 4) (h : y = r*m)
    (hy : 78*P^4 ≤ y) (hy' : y ≤ 1024*P^4) (hm : 0 < m) :
    P^2 ≤ rightD P s m ∧ rightD P s m ≤ Qmax P := by
  have hP : 0 < P := hp
  have h4 : 0 < P^4 := by positivity
  constructor
  · apply (right_scaled hp hm hr h s _).mpr
    calc
      _ ≤ (4*P^2)*(5*(scale P * P^2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hr') (cut_hi hs).le
      _ = scale P * (20*P^4) := by ring
      _ < scale P * y := Nat.mul_lt_mul_of_pos_left (by omega) (scale_pos P)
  · have hlim : scale P * (P^2 * rightD P s m) < scale P * m := by
      rw [← mul_assoc, mul_comm (scale P * P^2)]
      refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_add_right (slots P) s)) ?_
      exact (right_iff hp hm s _).mp le_rfl
    have hlt := Nat.lt_of_mul_lt_mul_left hlim
    have hmy : m ≤ y := h ▸ Nat.le_mul_of_pos_left _ hr
    apply le_of_lt
    apply Nat.lt_of_mul_lt_mul_left (a := P^2)
    rw [Qmax, show P^2 * (1024*P^2) = 1024*P^4 by ring]
    omega

end S24.XC
end

end XCCutPart

section XCPairPart

noncomputable section
namespace S24.XC
open Finset
open scoped Classical

def raw (m d : ℕ) : ℝ := if d ∣ m then chi d else 0
def portion (m D : ℕ) : ℝ := ∑ d ∈ Icc 1 D, raw m d

lemma portion_div {m : ℕ} (hm : 0 < m) (D : ℕ) :
    portion m D = ∑ d ∈ m.divisors, if d ≤ D then chi d else 0 := by
  unfold portion raw
  rw [← sum_filter, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [mem_filter,mem_Icc,Nat.mem_divisors]
  exact ⟨fun h => ⟨⟨h.2,hm.ne'⟩,h.1.2⟩,
    fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hm,h.2⟩,h.1.1⟩⟩

lemma chi_pair {d m : ℕ} (hm4 : m % 4 = 1) (hd : d ∣ m) : chi (m/d) = chi d := by
  have h : (m/d % 4)*(d % 4) % 4 = 1 := by rw [← Nat.mul_mod, Nat.div_mul_cancel hd, hm4]
  have h₁ := Nat.mod_lt (m/d) (by decide : 0 < 4)
  have h₂ := Nat.mod_lt d (by decide : 0 < 4)
  unfold chi
  generalize m/d % 4 = a at *
  generalize d % 4 = b at *
  interval_cases a <;> interval_cases b <;> norm_num at *

lemma split_iff {P m d : ℕ} (hp : 1 ≤ P) (hm : 0 < m) (hd : d ∣ m) (s : ℕ) :
    m/d ≤ rightD P s m ↔ ¬ d ≤ leftD P s := by
  have hq := Nat.div_pos (Nat.le_of_dvd hm hd) (Nat.pos_of_dvd_of_pos hd hm)
  have he : scale P*m = m/d*(scale P*d) := by rw [mul_left_comm (m/d), Nat.div_mul_cancel hd]
  rw [right_iff hp hm,left_iff,not_le,he]
  exact ⟨Nat.lt_of_mul_lt_mul_left,fun h => Nat.mul_lt_mul_of_pos_left h hq⟩

lemma pair_zero {P m : ℕ} (hp : 1 ≤ P) (hm : 0 < m) (hm4 : m % 4 = 1)
    (hz : (∑ d ∈ m.divisors, chi d) = 0) (s : ℕ) :
    portion m (leftD P s) + portion m (rightD P s m) = 0 := by
  have rev (f : ℕ → ℝ) : (∑ d ∈ m.divisors, f d) = ∑ d ∈ m.divisors, f (m/d) :=
    (Nat.sum_divisorsAntidiagonal (n:=m) (fun i _ => f i)).symm.trans
      (Nat.sum_divisorsAntidiagonal' (n:=m) (fun i _ => f i))
  rw [portion_div hm, portion_div hm, rev (fun d => if d ≤ rightD P s m then chi d else 0),
    ← sum_add_distrib]
  refine (sum_congr rfl ?_).trans hz
  intro d hd
  have hd' := (Nat.mem_divisors.mp hd).1
  simp only [chi_pair hm4 hd',split_iff hp hm hd']
  by_cases h : d ≤ leftD P s <;> simp [h]

end S24.XC
end

end XCPairPart

section XCErrorPart

noncomputable section
namespace S24.XC
open Finset
open scoped Classical

def dens (L n d : ℕ) : ℝ :=
  if d.Coprime L then chi d * (rho d n : ℝ) / (d:ℝ)^2 else 0

lemma point {L n a t m r : ℕ} (hle : F0 a t ≤ n) (he : n-F0 a t = r*m)
    (hL : r ∣ L) (hmL : m.Coprime L) (d : ℕ) :
    fee L d * discrepancy d n a t = ((raw m d - dens L n d : ℝ):ℂ) := by
  by_cases hd : d.Coprime L
  · have hi : F0 a t % d = n % d ↔ d ∣ m := by
      change Nat.ModEq d (F0 a t) n ↔ _
      rw [Nat.modEq_iff_dvd' hle,he]
      exact ⟨(Nat.Coprime.of_dvd_right hL hd).dvd_of_dvd_mul_left,
        fun h => dvd_mul_of_dvd_right h r⟩
    rw [fee,dens,ite_eq_left hd,ite_eq_left hd]
    by_cases hw : d ∣ m <;> simp [discrepancy,raw,hi,hw] <;> ring
  have hnd : ¬ d ∣ m := fun h => hd (Nat.Coprime.of_dvd_left h hmL)
  simp [fee,hd,raw,dens,hnd]

lemma truncated {P L n m D : ℕ} (hD : D ≤ Qmax P) :
    (∑ d ∈ Icc 1 (Qmax P), if d ≤ D then raw m d - dens L n d else 0) =
      portion m D - ∑ d ∈ Icc 1 D, dens L n d := by
  have hc : (Icc 1 (Qmax P)).filter (fun d => d ≤ D) = Icc 1 D := by
    ext d
    simp only [mem_filter,mem_Icc]
    omega
  rw [← sum_filter,hc,sum_sub_distrib,portion]

lemma fixed {P L n a t m r s : ℕ} {u : ℝ} (hp : 1 ≤ P) (hs : s < 4 * slots P)
    (hr : 1 ≤ r) (hr' : r ≤ 4) (hL : r ∣ L) (hmL : m.Coprime L)
    (hle : F0 a t ≤ n) (he : n-F0 a t = r*m)
    (hy : 78*P^4 ≤ n-F0 a t) (hy' : n-F0 a t ≤ 1024*P^4)
    (hm : 0 < m) (hm4 : m % 4 = 1) (hz : (∑ d ∈ m.divisors, chi d) = 0)
    (hl : lowerAt P n L u) :
    (∑ d ∈ Icc 1 (Qmax P), fee L d * (firstCut P s d + secondCut P r s d (n-F0 a t)) *
      discrepancy d n a t).re ≤ -(2*u) := by
  have ht (d : ℕ) :
      (fee L d * (firstCut P s d + secondCut P r s d (n-F0 a t)) * discrepancy d n a t).re =
        (if d ≤ leftD P s then raw m d - dens L n d else 0) +
        (if d ≤ rightD P s m then raw m d - dens L n d else 0) := by
    rw [mul_right_comm, point hle he hL hmL,firstCut,secondCut,
      ← left_iff,← right_scaled hp hm hr he]
    by_cases hd : d ≤ leftD P s <;> by_cases hd' : d ≤ rightD P s m <;>
      simp [flag,hd,hd']
    ring
  obtain ⟨h₁,h₂⟩ := left_range hs
  obtain ⟨h₃,h₄⟩ := right_range hp hs hr hr' he hy hy' hm
  rw [Complex.re_sum]
  simp_rw [ht]
  rw [sum_add_distrib,truncated h₂,truncated h₄]
  have hA : u ≤ ∑ d ∈ Icc 1 (leftD P s), dens L n d := hl _ h₁
  have hB : u ≤ ∑ d ∈ Icc 1 (rightD P s m), dens L n d := hl _ h₃
  linarith only [hA,hB,pair_zero hp hm hm4 hz s]

lemma average {P L n m r : ℕ} {z : ℕ × ℕ} {u : ℝ} (hp : 1 ≤ P)
    (hr : 1 ≤ r) (hr' : r ≤ 4) (hL : r ∣ L) (hmL : m.Coprime L)
    (hle : F0 z.1 z.2 ≤ n) (he : n-F0 z.1 z.2 = r*m)
    (hy : 78*P^4 ≤ n-F0 z.1 z.2) (hy' : n-F0 z.1 z.2 ≤ 1024*P^4)
    (hm : 0 < m) (hm4 : m % 4 = 1) (hz : (∑ d ∈ m.divisors, chi d) = 0)
    (hl : lowerAt P n L u) : 2*u ≤ -(headError P L r n z).re := by
  have : NeZero (slots P) := ⟨Nat.ne_of_gt (slots_pos hp)⟩
  suffices (headError P L r n z).re ≤ -(2*u) by linarith only [this]
  rw [headError]
  simp only [toll,expect_mul]
  rw [← expect_sum_comm, Complex.re_expect]
  refine expect_le univ_nonempty ?_
  intro s _
  exact fixed hp (total_lt s) hr hr' hL hmL hle he hy hy' hm hm4 hz hl

end S24.XC
end

end XCErrorPart

section XCPart

/- The progression and its 2-adic exponent come from the verified
   Sun24AdmissibleChartAnd2adic theorem in Goldbach Proofs. -/
namespace S24
open Finset XC
open scoped Classical

theorem charts : Charts := by
  intro S hS L P n u hp hn hn16 hnrep hl
  have hL : 0 < L := Nat.mul_pos (by decide : 0 < 16)
    (prod_pos fun p h => (hS p h).1.pos)
  have hp4 : 0 < P^4 := pow_pos hp _
  obtain ⟨hnlo,hnhi⟩ := hn
  unfold top at hnhi
  have hn1 : 1 ≤ n := by omega
  obtain ⟨a₀,t₀,v,hv,hchart⟩ :=
    Conjectures.Oeis.Sun24AdmissibleChartAnd2adic.1 n S hn1 hn16 hS
  have hr : 1 ≤ 2^v := Nat.one_le_pow v _ (by decide)
  have hr' : 2^v ≤ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) hv
  have hrL : 2^v ∣ L := dvd_trans (pow_dvd_pow 2 (by omega : v ≤ 4))
    (dvd_mul_right 16 (∏ p ∈ S, p))
  refine ⟨a₀ % L,t₀ % L,2^v,Nat.mod_lt _ hL,Nat.mod_lt _ hL,hr,hr',?_⟩
  rintro ⟨a,t⟩ hat
  have hf : F0 a t ≤ 50*P^4 := rect_le hat
  have hlt : F0 a t < n := by omega
  have hy : 78*P^4 ≤ n-F0 a t := by omega
  have hy' : n-F0 a t ≤ 1024*P^4 := by omega
  obtain ⟨ha,ht⟩ := mem_product.mp hat
  have ha' : a % L = a₀ % L := (mem_filter.mp ha).2.trans (Nat.mod_mod ..)
  have ht' : t % L = t₀ % L := (mem_filter.mp ht).2.trans (Nat.mod_mod ..)
  obtain ⟨hsq,hd,hm4,havoid⟩ := hchart a t ha' ht' hlt
  let m := (n-F0 a t) / 2^v
  change m % 4 = 1 at hm4
  have hm : 0 < m := lt_of_lt_of_le (by rw [hm4]; decide) (Nat.mod_le m 4)
  have he : n-F0 a t = 2^v*m := (Nat.mul_div_cancel' hd).symm
  have hmL : m.Coprime L := by
    have hm2 : m.Coprime 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ m)).symm
    refine Nat.coprime_mul_iff_right.mpr ⟨hm2.pow_right 4,Nat.coprime_prod_right_iff.mpr ?_⟩
    intro p hpS
    apply Nat.Coprime.symm
    apply (hS p hpS).1.coprime_iff_not_dvd.mpr
    exact fun h => (havoid p hpS).2 (dvd_trans h (Nat.div_dvd_of_dvd hd))
  have hz := jacobi_zero hm (fun _ _ h => hnrep (lift_rep hv he hlt.le hsq h))
  exact average hp hr hr' hrL hmL hlt.le he hy hy' hm hm4 hz hl

end S24

end XCPart
