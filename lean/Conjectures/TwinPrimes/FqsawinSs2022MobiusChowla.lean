import Mathlib
import Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars.WeilLFunction
import Conjectures.Goldbach.TgfqtLong.DivisorSums
import Conjectures.Goldbach.TgfqtLong.LocalAverages
import Conjectures.Goldbach.TgfqtLong.Descent
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFarCounts
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundlePoleIntegral
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundlePassAssemble

/- Two-point polynomial Chowla. The odd characteristic argument specializes the
   derivative fibers and Fourier bounds in TgfqtLong. The characteristic two
   argument takes the degree-zero slice in FunctionFieldCharTwoUniformShifts. -/

section
/- The vector parametrisation and both Moebius factors commute with a field isomorphism. -/
noncomputable section
namespace Chowla20
open Polynomial UniqueFactorizationMonoid
open Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars
open scoped Classical Polynomial

private lemma sf_image {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S)
    {f : R} (hf : Squarefree f) : Squarefree (e f) := by
  intro y hy
  obtain ⟨x, rfl⟩ := e.surjective y
  apply (MulEquiv.isUnit_map e).mpr
  apply hf
  rw [← map_mul] at hy
  exact (map_dvd_iff e).mp hy

private lemma mu_image {R S : Type} [CommRing R] [CommRing S]
    [Nontrivial R] [Nontrivial S] [UniqueFactorizationMonoid R] [UniqueFactorizationMonoid S]
    (e : R ≃+* S) (f : R) : moebius f = moebius (e f) := by
  by_cases hs : Squarefree f
  · have hs' := sf_image e hs
    rw [hs.moebius_eq, hs'.moebius_eq]
    have hm : ∀ y ∈ (factors f).map e, Irreducible y := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
      exact (MulEquiv.irreducible_iff e).mpr (irreducible_of_factor x hx)
    have hass : Associated ((factors f).map e).prod (factors (e f)).prod := by
      rw [Multiset.prod_hom]
      exact ((factors_prod hs.ne_zero).map e).trans (factors_prod hs'.ne_zero).symm
    have hc := Multiset.card_eq_card_of_rel (factors_unique hm irreducible_of_factor hass)
    rw [Multiset.card_map] at hc
    rw [hc]
  · have hs' : ¬Squarefree (e f) := by
      intro hh
      apply hs
      simpa only [RingEquiv.symm_apply_apply] using sf_image e.symm hh
    rw [moebius_of_not_squarefree hs, moebius_of_not_squarefree hs']

def corr {F : Type} [Field F] [Fintype F] (h : F[X]) (n : ℕ) : ℝ :=
   ∑ f : Fin n → F, (moebius (monicOfVec n f) : ℝ) * (moebius (monicOfVec n f + h) : ℝ)

theorem corr_map {F K : Type} [Field F] [Field K] [Fintype F] [Fintype K]
    (e : F ≃+* K) (h : F[X]) (n : ℕ) :
    corr h n = corr (Polynomial.mapEquiv e h) n := by
  let E : (Fin n → F) ≃ (Fin n → K) := Equiv.piCongrRight fun _ => e.toEquiv
  unfold corr
  refine Fintype.sum_equiv E _ _ fun f => ?_
  have hmap : Polynomial.mapEquiv e (monicOfVec n f) = monicOfVec n (E f) := by
    simp only [monicOfVec, Polynomial.mapEquiv_apply, Polynomial.map_add,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_C]
    rfl
  rw [mu_image (Polynomial.mapEquiv e) (monicOfVec n f),
    mu_image (Polynomial.mapEquiv e) (monicOfVec n f + h), map_add, hmap]

theorem char_from_card (p a : ℕ) [hp : Fact p.Prime] (F : Type) [Field F] [Fintype F]
    (hc : Fintype.card F = p ^ a) : ringChar F = p := by
  obtain ⟨d, hprime, hd⟩ := FiniteField.card F (ringChar F)
  have dvd : ringChar F ∣ p ^ a := by
    rw [← hc, hd]
    exact dvd_pow_self _ d.property.ne'
  exact (Nat.dvd_prime hp.out).mp (hprime.dvd_of_dvd_pow dvd) |>.resolve_left hprime.ne_one

end Chowla20
end
end

section
/-!
# Unsieved two-shift derivative fibres
Adapted from the verified TgfqtLong.DivisorSums proofs of all_marked,
Frame.rep, Frame.witness and Frame.accumulate. The sieve polynomial is 1,
but the shift excluding collisions of two local roots is still h.
-/

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof
open FqtPellet Shift

def RestrictedBound (K : Type) [Field K] [Fintype K] [DecidableEq K] (ε E : ℝ) : Prop :=
  ∀ (t : ℕ) (S : Finset K[X]) (w s : K[X] → ℕ) (u : K[X] → K[X] → ℝ),
    Inputs t S w s u → weighted S w ≤ 2 * ringChar K * t →
    err t S u ≤ E * (Fintype.card K : ℝ) ^ (-ε * (t:ℝ))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {n : ℕ} {h r D D' : K[X]}

private theorem no_primes_of_one (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    primes (1 : K[X]) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro P hp
  have hP := (mem_primes_iff one_ne_zero).mp hp
  exact hP.2.1.not_isUnit (isUnit_of_dvd_one hP.2.2)

/-- Collision control uses h, even when no local coprimality condition is imposed. -/
private theorem unsieved_marked (hd : D ≠ 0)
    {c b : K[X] → K[X]} (hc : good D 1 r 0 c) (hb : good D' 1 r h b) :
    ∃ s : K[X] → ℕ,
      (∀ P ∈ allSet D D' 1 1 1,
        Marked P (marks D D' 1 1 1 P) (s P) (signedAt D D' 1 1 1 c b P)) ∧
      ∀ P ∈ activeSet D 1 h, s P ≠ 0 := by
  have ch (P : K[X]) := classify P (c P) (b P) _ _ _ (all_allow D D' 1 1 1 P)
  choose s hs hact using ch
  refine ⟨s,fun P _ => hs P,?_⟩
  intro P hp
  obtain ⟨ha,_,hn,ho⟩ := active_mem hp
  obtain ⟨hm,hQ⟩ := mem_sel.mp ha
  have hi := ((mem_primes_iff hd).mp hm).2.1
  apply hact P
  · have hph : P ∉ primes (1 : K[X]) := by rw [no_primes_of_one]; simp
    simpa only [useExp,ite_eq_left ha,slot,ite_eq_right hph,mul_zero,add_zero] using ho
  intro hnz
  have hP : P ∈ avoid D' 1 := by
    by_contra hn'
    exact hnz (by rw [useExp,ite_eq_right hn'])
  have he : 1 * h = h + 1 * 0 := by simp
  exact mt (same_shift hi hQ (mem_sel.mp hP).2 he (hc P ha) (hb P hP)).mp hn

private def rawPair (h W : K[X]) : ℝ :=
  mob (0 + 1*W) * mob (h + 1*W)

private theorem raw_vanish (ho : Odd (Fintype.card K))
    (hf : Fit (1 : K[X]) 0 n) (hg : Fit 1 h n) {y : K[X]}
    (hd : DerSigns.D 1 0 y = 0 ∨ DerSigns.D 1 h y = 0) :
    fiberTotal n (rawPair h) y = 0 := by
  apply sum_eq_zero
  intro W hw
  obtain ⟨hW,rfl⟩ := mem_sel.mp hw
  rcases hd with hz|hz
  · rw [rawPair,hf.zero ho hW hz,zero_mul]
  · rw [rawPair,hg.zero ho hW hz,mul_zero]

private theorem raw_rep (ho : Odd (Fintype.card K))
    (hf : Fit (1 : K[X]) 0 n) (hg : Fit 1 h n)
    (hr : r ∈ mon n) (hd : D ≠ 0) (he : D = DerSigns.D 1 0 r.derivative)
    (hd' : D' ≠ 0) (he' : D' = DerSigns.D 1 h r.derivative) :
    ∃ (c b : K[X] → K[X]) (γ : ℝ), good D 1 r 0 c ∧ good D' 1 r h b ∧ |γ| ≤ 1 ∧
      ∀ x ∈ low (width K n), rawPair h (r+x^ringChar K) =
      γ * value (allSet D D' 1 1 1) (signedAt D D' 1 1 1 c b) x := by
  obtain ⟨c,hc⟩ := good_exists hd 1 r 0
  obtain ⟨b,hb⟩ := good_exists hd' 1 r h
  let α : ℝ := (constantPart 1 0 r D ((1 : K[X]).natDegree+n) : ℝ)
  let β : ℝ := (constantPart 1 h r D' ((1 : K[X]).natDegree+n) : ℝ)
  have hα : |α| ≤ 1 := constant_bound ho hd 1 0 r _
  have hβ : |β| ≤ 1 := constant_bound ho hd' 1 h r _
  refine ⟨c,b,α*β,hc,hb,?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hα).trans hβ
  intro x hx
  have hh : holes 1 c x = 1 := by rw [holes,no_primes_of_one,prod_empty]
  rw [rawPair,value,all_prod,hh,hf.prod ho hr hd he hc hx,hg.prod ho hr hd' he' hb hx]
  unfold α β
  ring

private theorem raw_weight (hf : Fit (1 : K[X]) 0 n) (hg : Fit 1 h n)
    (hr : r ∈ mon n) (hd : D ≠ 0) (he : D = DerSigns.D 1 0 r.derivative)
    (hd' : D' ≠ 0) (he' : D' = DerSigns.D 1 h r.derivative) :
    1 ≤ width K n ∧
    weighted (allSet D D' 1 1 1) (marks D D' 1 1 1) ≤ 2 * ringChar K * width K n := by
  have hd₁ : D.natDegree ≤ n := by simpa only [he,natDegree_one,mul_zero,add_zero] using hf.degree_D hr
  have hd₂ : D'.natDegree ≤ n := by simpa only [he',natDegree_one,mul_zero,add_zero] using hg.degree_D hr
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (by simpa only [natDegree_one,zero_add] using hg.bound : h.natDegree < n)
  have hp := (CharP.char_is_prime K (ringChar K)).pos
  have hm := Nat.mod_lt (n+ringChar K-1) hp
  have hdiv := Nat.mod_add_div (n+ringChar K-1) (ringChar K)
  have ht : n ≤ ringChar K * width K n := by unfold width; omega
  constructor
  · unfold width
    rw [Nat.le_div_iff_mul_le hp,one_mul]
    omega
  apply (marks_degree hd hd' (one_ne_zero : (1 : K[X]) ≠ 0) 1 1).trans
  rw [natDegree_one,mul_assoc]
  omega

private theorem raw_fiber (ho : Odd (Fintype.card K)) {ε E : ℝ}
    (hs : RestrictedBound K ε E)
    (hf : Fit (1 : K[X]) 0 n) (hg : Fit 1 h n)
    (hr : r ∈ mon n) (hd : D ≠ 0) (he : D = DerSigns.D 1 0 r.derivative)
    (hd' : D' ≠ 0) (he' : D' = DerSigns.D 1 h r.derivative) :
    |fiberTotal n (rawPair h) r.derivative| ≤ fiberCap h 1 0 r.derivative n ε E := by
  let t := width K n
  let S := allSet D D' 1 1 1
  obtain ⟨c,b,γ,hc,hb,hγ,hval⟩ := raw_rep ho hf hg hr hd he hd' he'
  obtain ⟨s,hshape,hact⟩ := unsieved_marked hd hc hb
  have hn := all_nice hd hd' (one_ne_zero : (1 : K[X]) ≠ 0) 1 1
  let z := signedAt D D' 1 1 1 c b
  obtain ⟨ht,hm⟩ := raw_weight hf hg hr hd he hd' he'
  have hlim : weighted S (marks D D' 1 1 1) ≤ 600 * ringChar K * t :=
    hm.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2 ≤ 600)))
  have hi : Inputs t S (marks D D' 1 1 1) s z :=
    ⟨ht,hn,fun _ hp => marks_pos hp,hshape,hlim⟩
  have hsub : activeSet D 1 h ⊆ S := fun _ hp =>
    mem_union_left _ (mem_union_left _ (active_mem hp).1)
  have hprod : |∏ P ∈ S, avg P.natDegree (z P)| ≤ DerSigns.mass 1 0 h r.derivative := by
    rw [DerSigns.mass,DerSigns.rad,← he,active_degree hd]
    exact complete_bound ho hn hshape hsub hact
  apply (unnorm hr hγ hval).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let a := avg t (value S z)
  let b' := ∏ P ∈ S, avg P.natDegree (z P)
  exact (show |a| ≤ |b'| + |a-b'| by
    simpa only [add_sub_cancel] using abs_add_le b' (a-b')).trans
      (add_le_add hprod (hs _ _ _ _ _ hi hm))

theorem unfiltered_bound (ho : Odd (Fintype.card K)) {ε E : ℝ}
    (hE : 0 ≤ E) (hs : RestrictedBound K ε E) (hh : h ≠ 0) (hn : h.natDegree < n) :
    |∑ W ∈ mon n, mob W * mob (W+h)| ≤ cap 1 h n ε E := by
  have hf : Fit (1 : K[X]) 0 n :=
    ⟨monic_one,isCoprime_one_right,by simpa using (show 0 < n by omega)⟩
  have hg : Fit 1 h n := ⟨monic_one,isCoprime_one_right,by simpa using hn⟩
  have hsum : (∑ W ∈ mon n, mob W * mob (W+h)) = ∑ W ∈ mon n, rawPair h W := by
    apply sum_congr rfl
    intro W _
    rw [rawPair,one_mul,zero_add,add_comm W h]
  rw [hsum]
  have hmass := DerSigns.mass_bound n (monic_one : (1 : K[X]).Monic) hh
    (Or.inl (rfl : (0 : K[X]) = 0))
  apply FqtGauss.sum_fibers K _ _ _ _ ε (fun y => by unfold DerSigns.mass; positivity)
    hmass _ E hE
  · exact fun _ _ hz => raw_vanish ho hf hg (Or.inl hz)
  · intro y hy
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hy
    intro hd
    by_cases hd' : DerSigns.D 1 h r.derivative = 0
    · change |fiberTotal n (rawPair h) r.derivative| ≤ fiberCap h 1 0 r.derivative n ε E
      rw [raw_vanish ho hf hg (Or.inr hd'),abs_zero]
      unfold fiberCap DerSigns.mass
      dsimp only
      positivity
    exact raw_fiber ho hs hf hg hr hd rfl hd' rfl

end TgfqtLongProof
end
end

section
/-!
# Comparison of the monic-polynomial and coefficient-vector sums
-/

open Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux TgfqtLongProof
open Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars
open scoped Classical
namespace Chowla20

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

open UniqueFactorizationMonoid in
lemma mob_eq_moebius (f : K[X]) : mob f = (UniqueFactorizationMonoid.moebius f : ℝ) := by
  rw [eq_mobZ]
  by_cases hs : Squarefree f
  · have hset : primes f = (normalizedFactors f).toFinset := by
      ext P
      rw [mem_primes_iff hs.ne_zero, Multiset.mem_toFinset,
        Polynomial.mem_normalizedFactors_iff hs.ne_zero]
      exact and_left_comm
    have hnd := (squarefree_iff_nodup_normalizedFactors hs.ne_zero).mp hs
    have hc : (primes f).card = (UniqueFactorizationMonoid.factors f).card := by
      rw [hset, ← Finset.card_val, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd,
        normalizedFactors, Multiset.card_map]
    rw [mobZ, ite_eq_left hs, hs.moebius_eq, hc]
  · rw [mobZ, ite_eq_right hs, moebius_of_not_squarefree hs]

lemma odd_sum (h : K[X]) (n : ℕ) :
    (∑ f : Fin n → K, (UniqueFactorizationMonoid.moebius (monicOfVec n f) : ℝ) *
        (UniqueFactorizationMonoid.moebius (monicOfVec n f + h) : ℝ)) =
      ∑ W ∈ mon n, mob W * mob (W+h) := by
  refine Finset.sum_bij (fun f _ => monicOfVec n f) ?_ ?_ ?_ ?_
  · exact fun f _ => mem_mon_iff.mpr ⟨monicOfVec_monic n f, monicOfVec_natDegree n f⟩
  · exact fun _ _ _ _ he => monicOfVec_injective n he
  · intro W hw
    obtain ⟨hm,hd⟩ := mem_mon_iff.mp hw
    subst n
    exact ⟨_, mem_univ _, (eq_monicOfVec hm).symm⟩
  · intro f _
    rw [mob_eq_moebius,mob_eq_moebius]

end Chowla20
end

section
/-!
The short-interval estimate below specializes TgfqtLong.Wave.from_top.
For this sum of two Möbius factors, the weight is at most twice the degree.
The auxiliary parameter in the binomial tail can therefore be reduced.
The last step adapts the absorption argument of TgfqtLong.LocalAverages.
-/

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof

private theorem half_parameter_bound {p q : ℕ} (hq : 685090 * p ^ 2 < q) :
    (600 * Real.exp 1 * ((p / 2 : ℕ) : ℝ)) ^ 2 < (q : ℝ) := by
  have hr : 2 * ((p / 2 : ℕ) : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (show 2 * (p / 2) ≤ p by omega)
  have he : Real.exp 1 ≤ 11 / 4 := by linarith [Real.exp_one_lt_d9]
  have hl : 600 * Real.exp 1 * ((p / 2 : ℕ) : ℝ) ≤ 825 * (p : ℝ) := by
    calc
      _ ≤ 600 * (11 / 4 : ℝ) * ((p / 2 : ℕ) : ℝ) := by gcongr
      _ ≤ _ := by linarith
  calc
    _ ≤ (825 * (p : ℝ)) ^ 2 := by gcongr
    _ ≤ 685090 * (p : ℝ) ^ 2 := by nlinarith [sq_nonneg (p : ℝ)]
    _ < _ := by exact_mod_cast hq

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

namespace Wave
open Shift

private theorem restricted_of_top (hp : 3 ≤ ringChar K)
    (hq : 685090 * ringChar K ^ 2 < Fintype.card K) (hw : TopBound K) :
    ∃ ε E : ℝ, 0 < ε ∧ 0 < E ∧ RestrictedBound K ε E := by
  let x := (Fintype.card K : ℝ)
  let r := ringChar K / 2
  have hx : 1 < x := by unfold x; exact_mod_cast Fintype.one_lt_card (α := K)
  have hx0 := zero_lt_one.trans hx
  have hr : 0 < r := by unfold r; omega
  have hqr : (600 * Real.exp 1 * r : ℝ)^2 < x := half_parameter_bound hq
  have hs : (600 : ℝ) * Real.exp 1 * r < Real.sqrt x :=
    (Real.lt_sqrt (by positivity)).mpr hqr
  have hlog := Real.log_pos ((one_lt_div (by positivity :
    (0 : ℝ) < 600 * Real.exp 1 * r)).mpr hs)
  obtain ⟨ψ,hψ⟩ := nontrivial_char K
  refine ⟨_,x * Real.sqrt x,div_pos hlog (Real.log_pos hx),by positivity,?_⟩
  intro t S w s u hi hM
  rcases le_total (wt S) t with h|h
  · rw [err_zero hi.primes (fun P hP => (hi.shape P hP).periodic) h]
    positivity
  have hm : wt S ≤ weighted S w := sum_le_sum
    (fun P hP => Nat.le_mul_of_pos_right P.natDegree (hi.slots P hP))
  apply (via_top hψ hi (fun d hd => hw t S w s u hi d hd ψ hψ) h).trans
  rw [mul_assoc x (Real.sqrt x)]
  apply mul_le_mul_of_nonneg_left _ hx0.le
  have hmt : weighted S w ≤ 600 * r * t :=
    hM.trans (Nat.mul_le_mul_right t (by unfold r; omega))
  have hh := tail_to_power hx hqr hi.pos ((hi.pos.trans h).trans hm) hr hmt
  rw [mul_assoc 2 (Real.sqrt x)] at hh
  exact le_of_mul_le_mul_left hh (by norm_num)

end Wave

theorem odd_estimate (ho : Odd (Fintype.card K))
    (hq : 685090 * ringChar K ^ 2 < Fintype.card K) (h : K[X]) (hh : h ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, h.natDegree < n →
      |∑ W ∈ mon n, mob W * mob (W+h)| ≤ C * (Fintype.card K : ℝ) ^ ((1 - c) * (n : ℝ)) := by
  let p := ringChar K
  have hp : 3 ≤ p := by
    have h₂ := (CharP.char_is_prime K (ringChar K)).two_le
    have hn := charNotTwo ho
    unfold p
    omega
  have hw : Wave.TopBound K :=
    Wave.from_pure (Fourier.from_dual ho
      (Fourier.complete_dual (Polar.Forms.Glass.nonempty_bound ho)))
  obtain ⟨ε,E,he,hE,hs⟩ := Wave.restricted_of_top hp hq hw
  let x := (Fintype.card K : ℝ)
  let c := min (1/4800 : ℝ) (ε/(400*(p:ℝ)))
  let om := (primes ((1 : K[X])*h)).card + (primes (1 : K[X])).card
  let M := (om : ℝ)
  let A := 3 * coef K * x^(M+1) + E
  let D := A * (c * Real.log x)⁻¹
  have hx : (2 : ℝ) ≤ x := by unfold x; exact_mod_cast Fintype.one_lt_card (α := K)
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hc : 0 < c := lt_min (by norm_num) (div_pos he (by positivity))
  have hH := coef_pos K
  have hA : 0 < A := by positivity
  have hD : 0 < D := mul_pos hA (inv_pos.mpr (mul_pos hc (Real.log_pos hx1)))
  have hc₁ : 2*c ≤ 1/2400 := by
    have hb : c ≤ 1/4800 := min_le_left _ _
    linarith
  have hc₂ : 2*c ≤ ε/(200*(p:ℝ)) := by
    have hb : c ≤ ε/(400*(p:ℝ)) := min_le_right _ _
    calc
      _ ≤ 2*(ε/(400*(p:ℝ))) := by linarith
      _ = _ := by ring
  refine ⟨c,hc,D,hD,?_⟩
  intro n hn
  have hn1 : 1 ≤ n := by omega
  have hgap : (n : ℝ) / 200 ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcount : (om : ℝ) ≤ M + (n : ℝ)/2400 := le_add_of_nonneg_right (by positivity)
  have hb := FqtDerivativeTail.scaled_bound hx hH hE he hn1 hp hgap hc₁ hc₂ hcount
  rw [sub_self, Real.rpow_zero, one_mul] at hb
  apply (unfiltered_bound ho hE.le hs hh hn).trans
  apply (cap_le (n := n) (by simp)).trans
  exact hb.trans (FqtDerivativeTail.absorbed_bound x c A hx1 hc hA.le n)

end TgfqtLongProof
end
end

section
/- The d_b = d_d = 0 slice of the certified region 4C estimate is the full
two-point Moebius correlation. The absorption argument follows BundleFarCounts. -/

namespace Chowla20

open Polynomial UniqueFactorizationMonoid ChowlaAndTwinPrimeOverFqT
open scoped Classical Polynomial
open Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars

set_option maxHeartbeats 1600000 in
theorem raw_eq (F : Type) [Field F] [Fintype F] (h : Polynomial F) (n : ℕ)
    (hn : h.natDegree < n) :
    (rawQuadSum F h n 0 0 : ℝ) =
      (let mkM : (Fin n → F) → Polynomial F := fun f =>
         Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)
       let mu : Polynomial F → ℤ := fun f => UniqueFactorizationMonoid.moebius f
       ∑ f : Fin n → F, (mu (mkM f) : ℝ) * (mu (mkM f + h) : ℝ)) := by
  symm
  change (∑ f : Fin n → F, (moebius (monicOfVec n f) : ℝ) *
    (moebius (monicOfVec n f + h) : ℝ)) = _
  unfold rawQuadSum
  simp only [Int.cast_sum, Int.cast_mul]
  refine Finset.sum_bij (fun f _ => (monicOfVec n f, 1, monicOfVec n f + h, 1)) ?_ ?_ ?_ ?_
  · intro v _
    rw [Set.Finite.mem_toFinset]
    have hm := monicOfVec_monic n v
    have hd := monicOfVec_natDegree n v
    have hlt : h.degree < (monicOfVec n v).degree := by
      rw [degree_eq_natDegree hm.ne_zero, hd]
      exact degree_le_natDegree.trans_lt (Nat.cast_lt.mpr hn)
    refine ⟨⟨hm, hd⟩, ⟨monic_one, natDegree_one⟩, ⟨hm.add_of_left hlt, ?_⟩,
      ⟨monic_one, natDegree_one⟩, ?_⟩
    · exact (natDegree_add_eq_left_of_degree_lt hlt).trans hd
    · simp
  · intro f _ g _ he
    exact monicOfVec_injective n (congrArg Prod.fst he)
  · rintro ⟨f,b,g,d⟩ hw
    rw [Set.Finite.mem_toFinset] at hw
    have hfm : f.Monic := hw.1.1
    have hfn : f.natDegree = n := hw.1.2
    have hb : b = 1 := eq_one_of_monic_natDegree_zero hw.2.1.1 hw.2.1.2
    have hd : d = 1 := eq_one_of_monic_natDegree_zero hw.2.2.2.1.1 hw.2.2.2.1.2
    have he : f * b + h = g * d := hw.2.2.2.2
    rw [hb, hd, mul_one, mul_one] at he
    subst b; subst d; subst g; subst n
    refine ⟨fun i => f.coeff i, Finset.mem_univ _, ?_⟩
    rw [← eq_monicOfVec hfm]
  · intro f _
    rfl

private lemma raw_small (F : Type) [Field F] [Finite F] (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n < N → ∀ h : F[X], h.degree < (n : WithBot ℕ) →
      |(rawQuadSum F h n 0 0 : ℝ)| ≤ C := by
  let m (n : ℕ) := ∑ h ∈ (finite_degree_lt (F := F) n).toFinset,
    |(rawQuadSum F h n 0 0 : ℝ)|
  have hm (n : ℕ) : 0 ≤ m n := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(∑ n ∈ Finset.range N, m n) + 1,
    (Finset.sum_nonneg fun n _ => hm n).trans_lt (lt_add_of_pos_right _ zero_lt_one), ?_⟩
  intro n hn h hh
  have h₀ : |(rawQuadSum F h n 0 0 : ℝ)| ≤ m n :=
    Finset.single_le_sum (f := fun u => |(rawQuadSum F u n 0 0 : ℝ)|)
      (fun _ _ => abs_nonneg _) ((finite_degree_lt (F := F) n).mem_toFinset.mpr hh)
  have h₁ := Finset.single_le_sum (f := m) (fun k _ => hm k) (Finset.mem_range.mpr hn)
  exact (h₀.trans h₁).trans (le_add_of_nonneg_right zero_le_one)

set_option maxHeartbeats 2500000 in
theorem even_bound (a : ℕ) (ha : 19 ≤ a) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ h : Polynomial (GaloisField 2 a), h ≠ 0 → ∀ n : ℕ, h.natDegree < n →
        |(rawQuadSum (GaloisField 2 a) h n 0 0 : ℝ)| ≤
          C * ((2 ^ a : ℕ) : ℝ) ^ ((1 - c) * (n : ℝ)) := by
  let F := GaloisField 2 a
  let q : ℝ := ((2 ^ a : ℕ) : ℝ)
  have hq : 1 < q := by
    have hp : 1 < (2 : ℕ) ^ a := one_lt_pow₀ (by decide) (by omega)
    unfold q
    exact_mod_cast hp
  have hq0 := zero_lt_one.trans hq
  have hAS : VandermondeASBound a := Pole.estimate_of_low Pole.uniform_low ha
  have hlarge : FarLargeInput a := by
    let : Fintype F := Fintype.ofFinite F
    have ha0 : a ≠ 0 := by omega
    have hcard : Fintype.card F = 2 ^ a := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 a ha0]
    exact sum3_large_prime_exceptional_uniform hcard ha
      (asVandermondeBoundMax2_of_vandermondeASBound ha0 hAS)
  obtain ⟨A, hA, h4⟩ := rawQuadSum_region4C_bound ha hAS hlarge
  obtain ⟨B, hB, hb⟩ := exists_poly_pow_exp_bound hq (by norm_num : (0 : ℝ) < 1/50000000) 5
  obtain ⟨D, hD, hd⟩ := raw_small F 200000000
  have hpos : 0 < max (A*B) D := hD.trans_le (le_max_right _ _)
  refine ⟨1/50000000, by norm_num, max (A*B) D, hpos, ?_⟩
  intro h hh n hn
  have hdeg : h.degree < (n : WithBot ℕ) := degree_le_natDegree.trans_lt (Nat.cast_lt.mpr hn)
  change |(rawQuadSum F h n 0 0 : ℝ)| ≤ max (A*B) D * q ^ ((1-1/50000000 : ℝ)*(n : ℝ))
  by_cases hn0 : n < 200000000
  · refine (hd n hn0 h hdeg).trans ((le_max_right (A*B) D).trans ?_)
    exact le_mul_of_one_le_right hpos.le
      (Real.one_le_rpow hq.le (mul_nonneg (by norm_num) (Nat.cast_nonneg n)))
  have h0 := h4 h hh n 0 0 hdeg (le_of_not_gt hn0) le_rfl
    (by rw [Nat.cast_zero]; positivity)
    (by rw [Nat.cast_zero, add_zero]; positivity)
  refine h0.trans ?_
  calc
    A * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1/25000000 : ℝ) * (n : ℝ))
        = A * (((n : ℝ) + 1) ^ 5 * q ^ (-(1/50000000 : ℝ) * (n : ℝ))) *
            q ^ ((1 - 1/50000000 : ℝ) * (n : ℝ)) := by
          rw [← mul_assoc A, mul_assoc (A * _), ← Real.rpow_add hq0]
          congr 2
          ring
    _ ≤ A * B * q ^ ((1 - 1/50000000 : ℝ) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb n) hA.le)
        (Real.rpow_nonneg hq0.le _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hq0.le _)

end Chowla20
end

theorem Conjectures.TwinPrimes.FqsawinSs2022MobiusChowla : (by
  classical
  exact ∀ (p a : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F],
      Fintype.card F = p ^ a → 685090 * p ^ 2 < p ^ a →
      ∀ (h : Polynomial F), h ≠ 0 →
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
        ∀ n : ℕ, h.natDegree < n →
          let mkM : (Fin n → F) → Polynomial F := fun f =>
            Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)
          let mu : Polynomial F → ℤ := fun f => UniqueFactorizationMonoid.moebius f
          |∑ f : Fin n → F, (mu (mkM f) : ℝ) * (mu (mkM f + h) : ℝ)| ≤
            C * (Fintype.card F : ℝ) ^ ((1 - c) * (n : ℝ))) := by
  classical
  intro p a hp F _ _ hc hq h hh
  by_cases hp2 : p = 2
  · subst p
    have ha : 19 ≤ a := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (le_trans (by norm_num : (2:ℕ)^19 ≤ 685090 * 2^2) hq.le)
    let K := GaloisField 2 a
    let : Fintype K := Fintype.ofFinite K
    have hK : Fintype.card K = 2 ^ a := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 a (by omega)]
    let e : F ≃+* K := FiniteField.ringEquivOfCardEq (hc.trans hK.symm)
    let H := Polynomial.mapEquiv e h
    have hH : H ≠ 0 := (map_ne_zero_iff _ (Polynomial.mapEquiv e).injective).mpr hh
    obtain ⟨c, hc0, C, hC, hbound⟩ := Chowla20.even_bound a ha
    refine ⟨c, hc0, C, hC, ?_⟩
    intro n hn
    have hn' : H.natDegree < n := (Polynomial.natDegree_map e.toRingHom).trans_lt hn
    have hb := hbound H hH n hn'
    have hsum : (ChowlaAndTwinPrimeOverFqT.rawQuadSum K H n 0 0 : ℝ) =
        Chowla20.corr H n := Chowla20.raw_eq K H n hn'
    rw [hsum] at hb
    change |Chowla20.corr h n| ≤ C * (Fintype.card F : ℝ) ^ ((1 - c) * (n : ℝ))
    rw [Chowla20.corr_map e h n, hc]
    exact hb
  · have ho : Odd (Fintype.card F) := by
      rw [hc]
      exact (hp.out.odd_of_ne_two hp2).pow
    have hx : 685090 * ringChar F ^ 2 < Fintype.card F := by
      rw [Chowla20.char_from_card p a F hc, hc]
      exact hq
    obtain ⟨c, hc0, C, hC, hbound⟩ := TgfqtLongProof.odd_estimate ho hx h hh
    refine ⟨c, hc0, C, hC, ?_⟩
    intro n hn
    exact (congrArg abs (Chowla20.odd_sum h n)).le.trans (hbound n hn)
