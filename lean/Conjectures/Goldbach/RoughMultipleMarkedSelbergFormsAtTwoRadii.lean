import Mathlib
import Conjectures.Goldbach.RoughMixedMarkedForm
import Conjectures.Goldbach.RoughUniformSelbergDenominator

/- Based on the divisor kernels and single-prime split of RoughMixedMarkedForm
   (cediric) and the uniform estimate of RoughUniformSelbergDenominator
   (carl-joseph-lee). Factor each index into its part dividing m and its
   part coprime to m. Removing the former on both sides leaves the
   unmarked diagonal kernel, with both cutoffs divided independently. -/

section
noncomputable section
namespace M2
open Finset Mix
def μ (d : ℕ) : ℝ := ArithmeticFunction.moebius d
def F (N R T m : ℕ) := (m.totient : ℝ) * Z N R * Z N T * L N R T m
def B (R T m : ℕ) (g : ℕ → ℝ) :=
      ∑ a ∈ m.divisors, ∑ b ∈ m.divisors, μ a * μ b * g (min (R/a) (T/b))
end M2
end
end

section
noncomputable section
namespace M2
open Finset Mix

-- Adapted the divisor splitting and prime step of Mix.kMul from
-- Conjectures.Goldbach.RoughMixedMarkedForm to arbitrary multiples of p.
private lemma m2split (p u : ℕ) (hp : p.Prime) (hn : ¬p ∣ u) (hu : u ≠ 0)
    (F : ℕ → ℝ) : ∑ d ∈ (p*u).divisors, F d =
      ∑ d ∈ u.divisors, (F (p*d) + F d) := by
  have hne := mul_ne_zero hp.ne_zero hu
  have h : ((p*u).divisors.filter (fun d => ¬p ∣ d)) = u.divisors := by
    ext d
    rw [mem_filter, Nat.mem_divisors,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd,_⟩,hnd⟩
      exact ⟨(hp.coprime_iff_not_dvd.mpr hnd).symm.dvd_of_dvd_mul_left hd,hu⟩
    · rintro ⟨hd,_⟩
      exact ⟨⟨hd.trans (dvd_mul_left u p),hne⟩,fun h => hn (h.trans hd)⟩
  rw [← sum_filter_add_sum_filter_not (p*u).divisors (fun d => p ∣ d),h,sum_add_distrib]
  congr 1
  symm
  apply sum_bij (fun d _ => p*d)
  · intro d hd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_left p (Nat.mem_divisors.mp hd).1,hne⟩,dvd_mul_right _ _⟩
  · intro x hx y hy hxy
    exact Nat.eq_of_mul_eq_mul_left hp.pos hxy
  · intro x hx
    obtain ⟨hxu,hpx⟩ := mem_filter.mp hx
    obtain ⟨d,rfl⟩ := hpx
    exact ⟨d,Nat.mem_divisors.mpr
      ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos (Nat.mem_divisors.mp hxu).1,hu⟩,rfl⟩
  · intros; rfl

private lemma m2lcm (d e p m : ℕ) (hc : p.Coprime d) (hm : p ∣ m) :
    Nat.lcm (Nat.lcm (p*d) e) m = Nat.lcm (Nat.lcm d e) m := by
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd (Nat.lcm_dvd (hc.mul_dvd_of_dvd_of_dvd (hm.trans (Nat.dvd_lcm_right _ _))
      ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)))
      ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _))) (Nat.dvd_lcm_right _ _)
  · exact Nat.lcm_dvd (Nat.lcm_dvd ((dvd_mul_left d p).trans
      ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)))
      ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _))) (Nat.dvd_lcm_right _ _)

private lemma m2a (d p : ℕ) (hp : p.Prime) (hc : p.Coprime d) :
    a (p*d) = -((p:ℝ)-1)*a d := by
  unfold a
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,
    ArithmeticFunction.moebius_apply_prime hp, Nat.totient_mul hc, Nat.totient_prime hp,
    Nat.cast_mul, Nat.cast_sub hp.pos]
  push_cast
  ring

private lemma m2mul (u v p m : ℕ) (hm : p ∣ m) (hp : p.Prime) (hn : ¬p ∣ u) (hu : Squarefree u) :
    K (p*u) v m = -((p:ℝ)-2) * K u v m := by
  unfold K
  rw [m2split p u hp hn hu.ne_zero, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have hc : p.Coprime d := hp.coprime_iff_not_dvd.mpr
    (fun h => hn (h.trans (Nat.mem_divisors.mp hd).1))
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [m2lcm d e p m hc hm,m2a d p hp hc]
  ring

lemma k_left (a l v m : ℕ) (ha : a ∣ m) (hm : Squarefree m) (hl : l.Coprime m)
    (hs : Squarefree l) :
    K (a*l) v m = (ArithmeticFunction.moebius a : ℝ) * ψ a * K l v m := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases h : a = 1
    · simp [h,ψ]
    obtain ⟨p,hp,u,rfl⟩ := Nat.exists_prime_and_dvd h
    have hpm := (dvd_mul_right p u).trans ha
    have hum := (dvd_mul_left u p).trans ha
    obtain ⟨hpu,_,hu⟩ := Nat.squarefree_mul_iff.mp (hm.squarefree_of_dvd ha)
    have hpl := hl.symm.of_dvd_left hpm
    have hsu : Squarefree (u*l) := Nat.squarefree_mul_iff.mpr
      ⟨hl.symm.of_dvd_left hum,hu,hs⟩
    have hlt : u < p*u := by
      have h₀ := Nat.pos_of_ne_zero hu.ne_zero
      have h₁ := hp.one_lt
      nlinarith
    rw [mul_assoc,m2mul _ _ p m hpm hp
      (hp.coprime_iff_not_dvd.mp (hpu.mul_right hpl)) hsu,ih u hlt hum,
      psiMul _ _ hp (hp.coprime_iff_not_dvd.mp hpu),
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hpu,
      ArithmeticFunction.moebius_apply_prime hp]
    push_cast
    ring

end M2
end
end

section
noncomputable section
namespace M2
open Finset Mix

lemma free (l k m : ℕ) (hl : l.Coprime m) (hk : k.Coprime m) :
    K l k m = K l k 1 / (m.totient : ℝ) := by
  unfold K
  rw [sum_div]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_div]
  refine sum_congr rfl fun e he => ?_
  have h : (Nat.lcm d e).Coprime m := by
    apply Nat.Coprime.of_dvd_left (Nat.lcm_dvd (dvd_mul_right d e) (dvd_mul_left e d))
    exact (hl.of_dvd_left (Nat.mem_divisors.mp hd).1).mul_left
      (hk.of_dvd_left (Nat.mem_divisors.mp he).1)
  rw [Nat.lcm_one_right,h.lcm_eq_mul,Nat.totient_mul h,Nat.cast_mul,div_mul_eq_div_div]

lemma facts {N R m a l : ℕ} (hm : Squarefree m) (hc : m.Coprime N) (he : Even N)
    (ha : a ∈ m.divisors) (hl : l ∈ D (N*m) R) :
    a ∣ m ∧ Squarefree l ∧ l.Coprime m ∧
    ψ (a*l) = ψ a * ψ l ∧ ψ a ≠ 0 ∧ ψ l ≠ 0 := by
  have had := (Nat.mem_divisors.mp ha).1
  have has := hm.squarefree_of_dvd had
  obtain ⟨_,hs,hlc⟩ := mem_filter.mp hl
  have hlm := (Nat.coprime_mul_iff_right.mp hlc).2
  refine ⟨had, hs, hlm, ?_, ?_, (psiPos _ _ _ (he.mul_right m) hl).ne'⟩
  · unfold ψ
    rw [Nat.primeFactors_mul has.ne_zero hs.ne_zero,prod_union
      (hlm.symm.of_dvd_left had).disjoint_primeFactors]
  apply (psiPos N m a he _).ne'
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero has.ne_zero,
    Nat.le_of_dvd (Nat.pos_of_ne_zero hm.ne_zero) had⟩,has,hc.of_dvd_left had⟩

def term (m u v : ℕ) := (m.totient : ℝ) * ((ψ u)⁻¹ * (ψ v)⁻¹ * K u v m)
def Left : Prop := ∀ a l v m : ℕ, a ∣ m → Squarefree m → l.Coprime m → Squarefree l →
    K (a*l) v m = (ArithmeticFunction.moebius a : ℝ) * ψ a * K l v m

lemma at_pair (hK : Left) {N R T m a b l k : ℕ}
    (hm : Squarefree m) (hc : m.Coprime N) (he : Even N)
    (ha : a ∈ m.divisors) (hb : b ∈ m.divisors)
    (hl : l ∈ D (N*m) R) (hk : k ∈ D (N*m) T) :
    term m (a*l) (b*k) = if l = k then μ a * μ b * (ψ l)⁻¹ else 0 := by
  obtain ⟨ha',hls,hlm,hψa,hpa,hpl⟩ := facts hm hc he ha hl
  obtain ⟨hb',hks,hkm,hψb,hpb,hpk⟩ := facts hm hc he hb hk
  have hpm : (m.totient:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm.ne_zero)).ne'
  rw [term,hψa,hψb,hK _ _ _ _ ha' hm hlm hls,kSwap l,hK _ _ _ _ hb' hm hkm hks,
    free _ _ _ hkm hlm,kDiag k l hks hls]
  by_cases h : l = k
  · subst k
    simp only [ite_true, μ]
    field_simp
  simp [h,Ne.symm h]

end M2
end
end

section
noncomputable section
namespace M2
open Finset Mix
open scoped Classical

lemma split (N R m : ℕ) (hm : Squarefree m) (hc : m.Coprime N) (f : ℕ → ℝ) :
    (∑ u ∈ D N R, f u) = ∑ a ∈ m.divisors, ∑ l ∈ D (N*m) (R/a), f (a*l) := by
  have hmaps : ∀ u ∈ D N R, Nat.gcd u m ∈ m.divisors :=
    fun u _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right u m,hm.ne_zero⟩
  rw [← sum_fiberwise_of_maps_to hmaps f]
  refine sum_congr rfl fun a ha => ?_
  have had := Nat.dvd_of_mem_divisors ha
  have hap : 0 < a := Nat.pos_of_dvd_of_pos had (Nat.pos_of_ne_zero hm.ne_zero)
  symm
  refine sum_bij (fun l _ => a*l) ?_ ?_ ?_ (fun l _ => rfl)
  · intro l hl
    simp only [D,mem_filter,mem_Icc] at hl ⊢
    obtain ⟨⟨hl,hR⟩,hs,hc'⟩ := hl
    obtain ⟨hlN,hlm⟩ := Nat.coprime_mul_iff_right.mp hc'
    refine ⟨⟨⟨Nat.mul_pos hap hl,?_⟩,Nat.squarefree_mul_iff.mpr
      ⟨(hlm.of_dvd_right had).symm,hm.squarefree_of_dvd had,hs⟩,
      Nat.coprime_mul_iff_left.mpr ⟨hc.of_dvd_left had,hlN⟩⟩,?_⟩
    · rw [mul_comm]; exact (Nat.le_div_iff_mul_le hap).mp hR
    · obtain ⟨k,hk⟩ := had
      have hck := hlm.of_dvd_right (show k ∣ m from hk ▸ dvd_mul_left k a)
      rw [hk,Nat.gcd_mul_left,hck.gcd_eq_one,mul_one]
  · intro l _ k _ he
    exact Nat.eq_of_mul_eq_mul_left hap he
  · intro u hu
    simp only [D,mem_filter,mem_Icc] at hu
    obtain ⟨⟨⟨hu,hR⟩,hs,huN⟩,hg⟩ := hu
    have hau : a ∣ u := hg ▸ Nat.gcd_dvd_left u m
    obtain ⟨l,rfl⟩ := hau
    obtain ⟨hal,_,hsl⟩ := Nat.squarefree_mul_iff.mp hs
    refine ⟨l,?_,rfl⟩
    simp only [D,mem_filter,mem_Icc]
    refine ⟨⟨Nat.pos_of_ne_zero (right_ne_zero_of_mul (Nat.ne_of_gt hu)),
      (Nat.le_div_iff_mul_le hap).mpr (by rwa [mul_comm])⟩,hsl,
      Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_mul_iff_left.mp huN).2,?_⟩⟩
    have hd : Nat.gcd l m ∣ a := by
      rw [← hg]
      exact Nat.dvd_gcd ((Nat.gcd_dvd_left l m).trans (dvd_mul_left l a)) (Nat.gcd_dvd_right l m)
    exact Nat.eq_one_of_dvd_one (hal.gcd_eq_one ▸ Nat.dvd_gcd hd (Nat.gcd_dvd_left l m))
end M2
end
end

section
noncomputable section
namespace M2
open Finset Mix

lemma diag (N R T : ℕ) (x : ℝ) :
    (∑ l ∈ D N R, ∑ k ∈ D N T, if l = k then x * (ψ l)⁻¹ else 0) =
      x * Z N (min R T) := by
  have h : D N (min R T) = (D N R).filter (· ∈ D N T) := by
    ext i
    simp only [D,mem_filter,mem_Icc,le_min_iff]
    tauto
  rw [Z,h,mul_sum,sum_filter]
  refine sum_congr rfl fun l _ => ?_
  simp

theorem exactF (N R T m : ℕ) (_hN : 2 ≤ N) (he : Even N) (hR : 1 ≤ R) (hT : 1 ≤ T)
    (_hm : 1 ≤ m) (hm : Squarefree m) (hc : m.Coprime N) :
    F N R T m = M2.B R T m (Z (N*m)) := by
  have hZ := mul_ne_zero (zPos N R he hR).ne' (zPos N T he hT).ne'
  calc
    _ = ∑ u ∈ D N R, ∑ v ∈ D N T, term m u v := by
      rw [F,expand, mul_assoc (m.totient:ℝ), mul_assoc,
        mul_div_cancel₀ _ hZ]
      simp only [term,mul_sum]
    _ = _ := by
      rw [M2.split N R m hm hc,M2.B]
      refine sum_congr rfl fun a ha => ?_
      simp_rw [M2.split N T m hm hc]
      rw [sum_comm]
      refine sum_congr rfl fun b hb => ?_
      rw [← diag]
      refine sum_congr rfl fun l hl => sum_congr rfl fun k hk => ?_
      exact at_pair k_left hm hc he ha hb hl hk

end M2
end
end

section
noncomputable section
namespace M2
open Finset Mix Filter Real
open scoped Classical

private lemma log_mark {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) (hmN : m ≤ N)
    (hl : 1 ≤ Real.log N) :
    0 ≤ DenEuler.B (N*m) ∧ DenEuler.B (N*m) ≤ 2*(1+Real.log (Real.log N)) := by
  have h₁ : N ≤ N*m := Nat.le_mul_of_pos_right N hm
  have h₂ : N*m ≤ N^2 := by rw [sq]; exact Nat.mul_le_mul_left N hmN
  have h₃ := Real.log_le_log (show (0:ℝ) < N by positivity)
    (show (N:ℝ) ≤ (↑(N*m:ℕ):ℝ) by exact_mod_cast h₁)
  have h₄ := Real.log_le_log (show (0:ℝ) < (↑(N*m:ℕ):ℝ) by positivity)
    (show (↑(N*m:ℕ):ℝ) ≤ (N:ℝ)^2 by exact_mod_cast h₂)
  rw [Real.log_pow,Nat.cast_ofNat] at h₄
  have h₅ := Real.log_le_log (zero_lt_one.trans_le (hl.trans h₃)) h₄
  rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hl).ne'] at h₅
  unfold DenEuler.B
  constructor
  · exact add_nonneg zero_le_one (Real.log_nonneg (hl.trans h₃))
  · linarith [Real.log_nonneg hl,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem error (exactF : ∀ N R T m : ℕ, 2 ≤ N → Even N → 1 ≤ R → 1 ≤ T →
    1 ≤ m → Squarefree m → m.Coprime N → F N R T m = M2.B R T m (Z (N*m))) :
    ∃ A : ℝ, 0 < A ∧ ∃ n₀ : ℕ, ∀ N R T m : ℕ,
      n₀ ≤ N → Even N → 1 ≤ R → R ≤ N → 1 ≤ T → T ≤ N →
      1 ≤ m → m ≤ N → Squarefree m → m.Coprime N →
      |F N R T m - M2.B R T m (fun k => Real.log (max 1 (k:ℝ))/DenEuler.S (N*m))| ≤
       A * (m.divisors.card:ℝ)^2 * (1+Real.log (Real.log N))^2 := by
  obtain ⟨C,hC,M,hM⟩ := DenEuler.result
  have hl : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨n₁,hn₁⟩ := eventually_atTop.mp (hl.eventually_ge_atTop 1)
  refine ⟨4*C,by positivity,max (max 2 M) n₁,?_⟩
  intro N R T m hn he hR hRN hT _ hm hmN hs hcp
  obtain ⟨hmax,hn'⟩ := max_le_iff.mp hn
  obtain ⟨hN,hMN⟩ := max_le_iff.mp hmax
  have hnm := Nat.le_mul_of_pos_right N hm
  have hz := (hM (N*m) (hMN.trans hnm) (he.mul_right m)).2
  obtain ⟨hb0,hb⟩ := log_mark hN hm hmN (hn₁ N hn')
  have herr (k : ℕ) (hk : k ≤ N) :
      |Z (N*m) k - Real.log (max 1 (k:ℝ)) / DenEuler.S (N*m)| ≤
        4*C*(1+Real.log (Real.log N))^2 := by
    rcases k.eq_zero_or_pos with rfl|hk0
    · simp only [Z,D,Icc_eq_empty_of_lt (by decide : 0 < (1:ℕ)),filter_empty,sum_empty,
        Nat.cast_zero,max_eq_left zero_le_one,Real.log_one,zero_div,sub_zero,abs_zero]
      positivity
    rw [max_eq_right (show (1:ℝ) ≤ k by exact_mod_cast (show 1 ≤ k from hk0))]
    exact (hz k hk0 (hk.trans hnm)).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hb 2) hC.le).trans_eq (by ring))
  have hμ (a : ℕ) (ha : a ∈ m.divisors) : |(ArithmeticFunction.moebius a:ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree
      (hs.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha))
  rw [exactF N R T m hN he hR hT hm hs hcp]
  unfold M2.B μ
  simp only [← sum_sub_distrib,← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b :=
    ∑ _a ∈ m.divisors, ∑ _b ∈ m.divisors, 4*C*(1+Real.log (Real.log N))^2)
      (sum_le_sum ?_) ?_)
  · intro a ha
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b hb => ?_)
    rw [abs_mul,abs_mul,hμ a ha,hμ b hb,one_mul,one_mul]
    exact herr _ ((min_le_left _ _).trans ((Nat.div_le_self R a).trans hRN))
  · simp only [sum_const,nsmul_eq_mul]
    exact le_of_eq (by ring)

end M2
end
end

section
theorem Conjectures.Goldbach.RoughMultipleMarkedSelbergFormsAtTwoRadii : (by
  classical
  exact
    let D := fun N T : ℕ => (Finset.Icc 1 T).filter (fun d => Squarefree d ∧ d.Coprime N)
    let μ := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ)
    let h := fun d : ℕ => (∏ p ∈ d.primeFactors, ((p:ℝ)-2))⁻¹
    let Z := fun N T : ℕ => ∑ k ∈ D N T, h k
    let c := fun N R d : ℕ => μ d * d.totient / Z N R *
      ∑ k ∈ (D N R).filter (fun k => d ∣ k), h k
    let F := fun N R T m : ℕ => (m.totient : ℝ) * Z N R * Z N T *
      ∑ d ∈ D N R, ∑ e ∈ D N T, c N R d * c N T e /
        ((Nat.lcm (Nat.lcm d e) m).totient : ℝ)
    let B := fun (R T m : ℕ) (g : ℕ → ℝ) =>
      ∑ a ∈ m.divisors, ∑ b ∈ m.divisors, μ a * μ b * g (min (R/a) (T/b))
    let C := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let S := fun N : ℕ => 2*C*∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p:ℝ)-1)/((p:ℝ)-2)
    (∀ N R T m : ℕ, 2 ≤ N → Even N → 1 ≤ R → 1 ≤ T →
      1 ≤ m → Squarefree m → m.Coprime N → F N R T m = B R T m (Z (N*m))) ∧
    ∃ A : ℝ, 0 < A ∧ ∃ n₀ : ℕ, ∀ N R T m : ℕ,
      n₀ ≤ N → Even N → 1 ≤ R → R ≤ N → 1 ≤ T → T ≤ N →
      1 ≤ m → m ≤ N → Squarefree m → m.Coprime N →
      |F N R T m - B R T m (fun k => Real.log (max 1 (k:ℝ))/S (N*m))| ≤
       A * (m.divisors.card:ℝ)^2 * (1+Real.log (Real.log N))^2) := by
  intro D μ h Z c F B C S
  exact ⟨M2.exactF, M2.error M2.exactF⟩
end
