import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Tw
open Finset

theorem coeff :
    let D := fun N T : ℕ => (Finset.Icc 1 T).filter (fun d => Squarefree d ∧ d.Coprime N)
    let ψ := fun d : ℕ => ∏ p ∈ d.primeFactors, ((p:ℝ)-2)
    let Z := fun N T : ℕ => ∑ k ∈ D N T, (ψ k)⁻¹
    let c := fun N T d : ℕ => (ArithmeticFunction.moebius d:ℝ)*(d.totient:ℝ)/Z N T *
      ∑ k ∈ (D N T).filter (fun k => d ∣ k), (ψ k)⁻¹
    let μ := fun d : ℕ => (ArithmeticFunction.moebius d:ℝ)
    let ρ := fun d : ℕ => μ d * (d.totient:ℝ) / ψ d
∀ N R d : ℕ, d ∈ D N R → c N R d =
      ∑ j ∈ D N R, (ψ j * Z N R)⁻¹ * (if d*j ≤ R ∧ d.Coprime j then ρ d else 0) := by
  classical
  intro D ψ Z c μ ρ N R d hd
  obtain ⟨hdI,hsd,hnd⟩ := mem_filter.mp hd
  have hd0 := (mem_Icc.mp hdI).1
  unfold c
  rw [Finset.mul_sum]
  simp only [mul_ite,mul_zero]
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun j _ => d*j)
  · intro j hj
    obtain ⟨hj,hR,hc⟩ := mem_filter.mp hj
    obtain ⟨hjI,hsj,hnj⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd0 (mem_Icc.mp hjI).1,hR⟩,
      (Nat.squarefree_mul hc).mpr ⟨hsd,hsj⟩,Nat.coprime_mul_iff_left.mpr ⟨hnd,hnj⟩⟩,
      dvd_mul_right _ _⟩
  · intro j _ l _ h
    exact Nat.eq_of_mul_eq_mul_left hd0 h
  · intro k hk
    obtain ⟨hk,⟨j,rfl⟩⟩ := mem_filter.mp hk
    obtain ⟨hI,hs,hn⟩ := mem_filter.mp hk
    obtain ⟨h0,hR⟩ := mem_Icc.mp hI
    have hj : 1 ≤ j := Nat.pos_of_ne_zero (fun hj => by simp [hj] at h0)
    have hle : j ≤ R := (Nat.le_mul_of_pos_left j hd0).trans hR
    exact ⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hj,hle⟩,hs.of_mul_right,
      (Nat.coprime_mul_iff_left.mp hn).2⟩,hR,Nat.coprime_of_squarefree_mul hs⟩,rfl⟩
  · intro j hj
    have hc := (mem_filter.mp hj).2.2
    have hp : ψ (d*j) = ψ d * ψ j := by
      unfold ψ
      rw [hc.primeFactors_mul,prod_union hc.disjoint_primeFactors]
    rw [hp]
    unfold ρ μ
    simp only [mul_inv_rev,div_eq_mul_inv]
    ring

end Tw


namespace Tw
theorem point :
    let ψ := fun d : ℕ => ∏ p ∈ d.primeFactors, ((p:ℝ)-2)
    let μ := fun d : ℕ => (ArithmeticFunction.moebius d:ℝ)
    let ρ := fun d : ℕ => μ d * (d.totient:ℝ) / ψ d
    ∀ N R T j k g x y : ℕ, 0 < g → 0 < x → 0 < y → 0 < j → 0 < k →
    (if g*x ≤ max R T ∧ g*y ≤ max R T ∧ x.Coprime y then
      (if Squarefree (g*x) ∧ (g*x).Coprime N ∧ g*x*j ≤ R ∧ (g*x).Coprime j then ρ (g*x) else 0) *
      (if Squarefree (g*y) ∧ (g*y).Coprime N ∧ g*y*k ≤ T ∧ (g*y).Coprime k then ρ (g*y) else 0)
      else 0) =
    (if g.Coprime x ∧ g.Coprime y ∧ x.Coprime y then
      (if g*x*j ≤ R ∧ g*y*k ≤ T ∧ g.Coprime (N*j*k) ∧ x.Coprime (N*j) ∧ y.Coprime (N*k)
      then ρ g ^ 2 * ρ x * ρ y else 0) else 0) := by
  intro ψ μ ρ N R T j k g x y _ _ _ hj hk
  have hm (a b : ℕ) (hab : a.Coprime b) : ρ (a*b) = ρ a * ρ b := by
    unfold ρ ψ μ
    rw [hab.primeFactors_mul, Finset.prod_union hab.disjoint_primeFactors,
      Nat.totient_mul hab, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab,
      Int.cast_mul,Nat.cast_mul,div_mul_div_comm]
    ring
  have he (d : ℕ) (P : Prop) [Decidable P] :
      (if Squarefree d ∧ P then ρ d else 0) = (if P then ρ d else 0) := by
    by_cases h : Squarefree d
    · simp [h]
    · simp [ρ, μ, h, ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
  by_cases hx : g.Coprime x
  · by_cases hy : g.Coprime y
    · rw [he, he, ite_zero_mul_ite_zero, hm _ _ hx, hm _ _ hy,
        show ρ g * ρ x * (ρ g * ρ y) = ρ g ^ 2 * ρ x * ρ y by ring, ← ite_and, ← ite_and]
      apply if_congr _ rfl rfl
      have hxr (h : g*x*j ≤ R) : g*x ≤ max R T :=
        ((Nat.le_mul_of_pos_right _ hj).trans h).trans (le_max_left _ _)
      have hyt (h : g*y*k ≤ T) : g*y ≤ max R T :=
        ((Nat.le_mul_of_pos_right _ hk).trans h).trans (le_max_right _ _)
      simp only [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
      tauto
    · have h : ¬ Squarefree (g*y) := fun hs => hy (Nat.coprime_of_squarefree_mul hs)
      simp [hy,h]
  · have h : ¬ Squarefree (g*x) := fun hs => hx (Nat.coprime_of_squarefree_mul hs)
    simp [hx,h]
end Tw


namespace Tw
theorem inner :
    let ψ := fun d : ℕ => ∏ p ∈ d.primeFactors, ((p:ℝ)-2)
    let μ := fun d : ℕ => (ArithmeticFunction.moebius d:ℝ)
    let ρ := fun d : ℕ => μ d * (d.totient:ℝ) / ψ d
    ∀ (N R T j k g x y : ℕ) (F : ℕ → ℝ), 0 < g → 0 < x → 0 < y → 0 < j → 0 < k →
    (if g*x ≤ max R T ∧ g*y ≤ max R T ∧ x.Coprime y then
      (if Squarefree (g*x) ∧ (g*x).Coprime N ∧ g*x*j ≤ R ∧ (g*x).Coprime j then ρ (g*x) else 0) *
      (if Squarefree (g*y) ∧ (g*y).Coprime N ∧ g*y*k ≤ T ∧ (g*y).Coprime k then ρ (g*y) else 0) * F (Nat.lcm (g*x) (g*y))
      else 0) =
    (if g.Coprime x ∧ g.Coprime y ∧ x.Coprime y then
      (if g*x*j ≤ R ∧ g*y*k ≤ T ∧ g.Coprime (N*j*k) ∧ x.Coprime (N*j) ∧ y.Coprime (N*k)
      then ρ g ^ 2 * ρ x * ρ y else 0) * F (g*x*y) else 0) := by
  intro ψ μ ρ N R T j k g x y F hg hx hy hj hk
  by_cases h : x.Coprime y
  · rw [Nat.lcm_mul_left, h.lcm_eq_mul, ← Nat.mul_assoc]
    have h' := congrArg (fun z : ℝ => z * F (g*x*y)) (point N R T j k g x y hg hx hy hj hk)
    simpa only [ite_mul, zero_mul] using h'
  · simp [h]
end Tw


namespace Tw
open Finset

private theorem lcm_square (b s f : ℕ) (hb : 0 < b) (hs : 0 < s) (hf : 0 < f) :
    (Nat.lcm (Nat.lcm b s) f)^2 ∣ Nat.lcm s f * Nat.lcm b s * Nat.lcm b f := by
  let j := Nat.lcm (Nat.lcm b s) f
  let t := Nat.lcm s f * Nat.lcm b s * Nat.lcm b f
  have hj : 0 < j := Nat.lcm_pos (Nat.lcm_pos hb hs) hf
  have ha : j * Nat.lcm b s ∣ t := by
    have h : j ∣ Nat.lcm s f * Nat.lcm b f :=
      Nat.lcm_dvd (Nat.lcm_dvd (dvd_mul_of_dvd_right (Nat.dvd_lcm_left b f) _)
        (dvd_mul_of_dvd_left (Nat.dvd_lcm_left s f) _))
        (dvd_mul_of_dvd_left (Nat.dvd_lcm_right s f) _)
    unfold t
    rw [mul_right_comm]
    exact Nat.mul_dvd_mul h (dvd_refl _)
  have hc : j * f ∣ t := Nat.mul_dvd_mul
    (Nat.lcm_dvd (dvd_mul_of_dvd_right (dvd_refl _) _)
      (dvd_mul_of_dvd_left (Nat.dvd_lcm_right s f) _)) (Nat.dvd_lcm_right b f)
  obtain ⟨d,hd⟩ := dvd_trans (dvd_mul_right j _) ha
  rw [hd] at ha hc
  change j^2 ∣ t
  rw [hd, sq]
  exact Nat.mul_dvd_mul (dvd_refl _) (Nat.lcm_dvd
    (Nat.dvd_of_mul_dvd_mul_left hj ha) (Nat.dvd_of_mul_dvd_mul_left hj hc))

theorem bound (H : ℕ) :
    let B := fun b s f : ℕ => Nat.lcm s f * Nat.lcm b s * Nat.lcm b f
    let I := Finset.Icc 1 H
    (∀ b ∈ I, ∀ s ∈ I, ∀ f ∈ I, (Nat.lcm (Nat.lcm b s) f)^2 ∣ B b s f) ∧
    (∑ b ∈ I, ∑ s ∈ I, ∑ f ∈ I, (B b s f : ℝ)⁻¹) ≤
      ∑ j ∈ Finset.Icc 1 (H^3), (j.divisors.card:ℝ)^3 / (j:ℝ)^2 := by
  intro B I
  have dvd (b : ℕ) (hb : b ∈ I) (s : ℕ) (hs : s ∈ I) (f : ℕ) (hf : f ∈ I) :=
    lcm_square b s f (mem_Icc.mp hb).1 (mem_Icc.mp hs).1 (mem_Icc.mp hf).1
  refine ⟨dvd, ?_⟩
  let T := I ×ˢ (I ×ˢ I)
  let L := fun p : ℕ × ℕ × ℕ => Nat.lcm (Nat.lcm p.1 p.2.1) p.2.2
  let W := fun p : ℕ × ℕ × ℕ => (B p.1 p.2.1 p.2.2 : ℝ)⁻¹
  have maps : ∀ p ∈ T, L p ∈ Icc 1 (H^3) := by
    rintro ⟨b,s,f⟩ hp
    simp only [T,mem_product,I,mem_Icc] at hp
    obtain ⟨⟨hb,hb'⟩,⟨hs,hs'⟩,⟨hf,hf'⟩⟩ := hp
    refine mem_Icc.mpr ⟨Nat.lcm_pos (Nat.lcm_pos hb hs) hf,?_⟩
    have hf'': 0 < b*s*f := Nat.mul_pos (Nat.mul_pos hb hs) hf
    have ha : Nat.lcm (Nat.lcm b s) f ∣ b*s*f :=
      dvd_trans (Nat.lcm_dvd_mul _ _) (Nat.mul_dvd_mul (Nat.lcm_dvd_mul b s) (dvd_refl _))
    rw [pow_succ, sq]
    exact (Nat.le_of_dvd hf'' ha).trans (Nat.mul_le_mul (Nat.mul_le_mul hb' hs') hf')
  have eq : (∑ p ∈ T, W p) = ∑ b ∈ I, ∑ s ∈ I, ∑ f ∈ I, (B b s f : ℝ)⁻¹ := by
    simp only [T,sum_product,W]
  rw [← eq, ← sum_fiberwise_of_maps_to maps W]
  refine sum_le_sum fun j hj => ?_
  have hj' : 0 < j := (mem_Icc.mp hj).1
  have sub : T.filter (fun p => L p = j) ⊆ j.divisors ×ˢ (j.divisors ×ˢ j.divisors) := by
    rintro ⟨b,s,f⟩ hp
    have he : Nat.lcm (Nat.lcm b s) f = j := (mem_filter.mp hp).2
    have hbs : Nat.lcm b s ∣ j := he ▸ Nat.dvd_lcm_left _ _
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_lcm_left _ _) hbs,hj'.ne'⟩,
      mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_lcm_right _ _) hbs,hj'.ne'⟩,
        Nat.mem_divisors.mpr ⟨he ▸ Nat.dvd_lcm_right _ _, hj'.ne'⟩⟩⟩
  calc
    _ ≤ ∑ _p ∈ T.filter (fun p => L p = j), ((j:ℝ)^2)⁻¹ := by
      apply sum_le_sum
      rintro ⟨b,s,f⟩ hp
      obtain ⟨ht,he⟩ := mem_filter.mp hp
      simp only [T,mem_product] at ht
      obtain ⟨hb,hs,hf⟩ := ht
      have hpos : 0 < B b s f := Nat.mul_pos (Nat.mul_pos
        (Nat.lcm_pos (mem_Icc.mp hs).1 (mem_Icc.mp hf).1)
        (Nat.lcm_pos (mem_Icc.mp hb).1 (mem_Icc.mp hs).1))
        (Nat.lcm_pos (mem_Icc.mp hb).1 (mem_Icc.mp hf).1)
      have hle : j^2 ≤ B b s f := he ▸ Nat.le_of_dvd hpos (dvd b hb s hs f hf)
      change (B b s f : ℝ)⁻¹ ≤ _
      apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
      exact_mod_cast hle
    _ ≤ ∑ _p ∈ j.divisors ×ˢ (j.divisors ×ˢ j.divisors), ((j:ℝ)^2)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_product, card_product, Nat.cast_mul, Nat.cast_mul,
        div_eq_mul_inv, pow_succ' (j.divisors.card:ℝ) 2, sq (j.divisors.card:ℝ)]
end Tw


namespace Tw
open Finset

theorem decomp (H : ℕ) (a : ℕ → ℕ → ℝ) :
    let I := Finset.Icc 1 H
    (∑ d ∈ I, ∑ e ∈ I, a d e) = ∑ g ∈ I, ∑ x ∈ I, ∑ y ∈ I,
      if g*x ≤ H ∧ g*y ≤ H ∧ x.Coprime y then a (g*x) (g*y) else 0 := by
  intro I
  let ok (t : ℕ × ℕ × ℕ) := t.1*t.2.1 ≤ H ∧ t.1*t.2.2 ≤ H ∧ t.2.1.Coprime t.2.2
  let val (t : ℕ × ℕ × ℕ) := a (t.1*t.2.1) (t.1*t.2.2)
  classical
  symm
  calc
    _ = ∑ t ∈ (I ×ˢ (I ×ˢ I)).filter ok, val t := by
      rw [sum_filter, sum_product]
      simp_rw [sum_product]
      rfl
    _ = ∑ p ∈ I ×ˢ I, a p.1 p.2 := by
      refine sum_bij (fun t _ => (t.1*t.2.1, t.1*t.2.2)) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨g,x,y⟩ h
        simp only [mem_filter, mem_product, I, mem_Icc, ok] at h ⊢
        obtain ⟨⟨⟨hg,_⟩,⟨hx,_⟩,⟨hy,_⟩⟩,h1,h2,_⟩ := h
        exact ⟨⟨Nat.mul_pos hg hx,h1⟩,Nat.mul_pos hg hy,h2⟩
      · rintro ⟨g,x,y⟩ h ⟨g',x',y'⟩ h' eq
        simp only [mem_filter, mem_product, I, mem_Icc, ok] at h h'
        obtain ⟨h1,h2⟩ := Prod.mk.inj eq
        change g*x = g'*x' at h1
        change g*y = g'*y' at h2
        have eg : g = g' := by
          have e := congrArg₂ Nat.gcd h1 h2
          rwa [Nat.gcd_mul_left, Nat.gcd_mul_left, h.2.2.2.gcd_eq_one,
            h'.2.2.2.gcd_eq_one, Nat.mul_one, Nat.mul_one] at e
        subst g'
        rw [Nat.mul_left_cancel h.1.1.1 h1, Nat.mul_left_cancel h.1.1.1 h2]
      · rintro ⟨d,e⟩ he
        simp only [mem_product,I,mem_Icc] at he
        have hg := Nat.gcd_pos_of_pos_left e he.1.1
        have h1 := Nat.gcd_le_left e he.1.1
        have h2 := Nat.gcd_le_right d he.2.1
        have d1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)
        have d2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)
        refine ⟨(d.gcd e,d / d.gcd e,e / d.gcd e),?_,?_⟩
        · simp only [mem_filter, mem_product, I, mem_Icc, ok, d1, d2]
          exact ⟨⟨⟨hg,h1.trans he.1.2⟩,
            ⟨Nat.div_pos h1 hg, (Nat.div_le_self _ _).trans he.1.2⟩,
            Nat.div_pos h2 hg, (Nat.div_le_self _ _).trans he.2.2⟩,
            he.1.2,he.2.2,Nat.coprime_div_gcd_div_gcd hg⟩
        · exact Prod.ext d1 d2
    _ = _ := sum_product' _ _ _
end Tw

namespace Tw
open Finset
private lemma twIndex (T p : ℕ) (hp : 0 < p) (f : ℕ → ℝ) :
    (∑ k ∈ Icc 1 (T/p), f (p*k)) = ∑ n ∈ (Icc 1 T).filter (fun n => p ∣ n), f n := by
  apply sum_bij' (fun k _ => p*k) (fun n _ => n/p)
  · intro k hk
    obtain ⟨a,b⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp a,by rw [mul_comm];exact (Nat.le_div_iff_mul_le hp).mp b⟩,dvd_mul_right _ _⟩
  · intro n hn
    obtain ⟨h,d⟩ := mem_filter.mp hn
    obtain ⟨a,b⟩ := mem_Icc.mp h
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd a d) hp,Nat.div_le_div_right b⟩
  · intro k _
    exact Nat.mul_div_cancel_left _ hp
  · intro n hn
    exact Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intros;rfl

private lemma tw_extend (H p : ℕ) (hp : 0 < p) (f : ℕ → ℝ)
    (hf : ∀ n, H < n → f n = 0) :
    (∑ n ∈ (Icc 1 H).filter (fun n => p ∣ n), f n) =
      ∑ k ∈ Icc 1 H, f (p*k) := by
  rw [← twIndex H p hp f]
  apply sum_subset (Icc_subset_Icc le_rfl (Nat.div_le_self H p))
  intro k hk hn
  apply hf
  rw [mul_comm]
  exact (Nat.div_lt_iff_lt_mul hp).mp (lt_of_not_ge (fun h =>
    hn (mem_Icc.mpr ⟨(mem_Icc.mp hk).1,h⟩)))

theorem change_sum (H u v w : ℕ) (a : ℕ → ℕ → ℕ → ℝ)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (ha : ∀ g x y, 0 < g → 0 < x → 0 < y →
      (H < g ∨ H < x ∨ H < y) → a g x y = 0) :
    let I := Finset.Icc 1 H
    (∑ g ∈ I, ∑ x ∈ I, ∑ y ∈ I, if u ∣ g ∧ v ∣ x ∧ w ∣ y then a g x y else 0) =
      ∑ G ∈ I, ∑ X ∈ I, ∑ Y ∈ I, a (u*G) (v*X) (w*Y) := by
  intro I
  let L (p : ℕ) := I.filter (fun n => p ∣ n)
  have pos (p n : ℕ) (hn : n ∈ L p) : 0 < n := (mem_Icc.mp (mem_filter.mp hn).1).1
  trans ∑ g ∈ L u, ∑ x ∈ L v, ∑ y ∈ L w, a g x y
  · unfold L
    rw [sum_filter]
    refine sum_congr rfl fun g _ => ?_
    by_cases hg : u ∣ g
    · rw [ite_eq_left hg,sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : v ∣ x
      · rw [ite_eq_left hx,sum_filter]
        simp [hg,hx]
      · simp [hx]
    · simp [hg]
  rw [tw_extend H u hu (fun g => ∑ x ∈ L v, ∑ y ∈ L w, a g x y)
    (fun g hg => sum_eq_zero fun x hx => sum_eq_zero fun y hy =>
      ha g x y (by omega) (pos v x hx) (pos w y hy) (.inl hg))]
  refine sum_congr rfl fun G hG => ?_
  have gpos := Nat.mul_pos hu (show 0 < G from (mem_Icc.mp hG).1)
  rw [tw_extend H v hv (fun x => ∑ y ∈ L w, a (u*G) x y)
    (fun x hx => sum_eq_zero fun y hy =>
      ha _ x y gpos (by omega) (pos w y hy) (.inr (.inl hx)))]
  refine sum_congr rfl fun X hX => ?_
  have xpos := Nat.mul_pos hv (show 0 < X from (mem_Icc.mp hX).1)
  exact tw_extend H w hw (a (u*G) (v*X)) fun y hy =>
    ha _ _ y gpos xpos (by omega) (.inr (.inr hy))
end Tw

namespace Tw
open Finset
private theorem tw_indicator (H x y : ℕ) (hx : x ∈ Icc 1 H) :
    (∑ i ∈ Icc 1 H, if i ∣ x ∧ i ∣ y then (ArithmeticFunction.moebius i:ℝ) else 0) =
      if x.Coprime y then (1:ℝ) else 0 := by
  obtain ⟨hpos,hmax⟩ := mem_Icc.mp hx
  have hp : 0 < x.gcd y := Nat.gcd_pos_of_pos_left y hpos
  have e : (Icc 1 H).filter (fun i => i ∣ x ∧ i ∣ y) = (x.gcd y).divisors := by
    ext i
    rw [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    refine ⟨fun h => ⟨h.2,hp.ne'⟩,fun h => ⟨mem_Icc.mpr ⟨?_,?_⟩,h.1⟩⟩
    · exact Nat.pos_of_dvd_of_pos h.1.1 hpos
    · exact (Nat.le_of_dvd hpos h.1.1).trans hmax
  rw [← sum_filter, e]
  simpa only [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply, Nat.Coprime] using
    congrArg (fun f : ArithmeticFunction ℝ => f (x.gcd y)) (ArithmeticFunction.coe_zeta_mul_coe_moebius (R:=ℝ))

private theorem tw_swap (I : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, ∑ d ∈ I, ∑ e ∈ I, ∑ u ∈ I, f a b c d e u) =
    ∑ d ∈ I, ∑ e ∈ I, ∑ u ∈ I, ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, f a b c d e u := by
  simpa only [sum_product] using (sum_comm (s := I ×ˢ I ×ˢ I) (t := I ×ˢ I ×ˢ I)
    (f := fun a b => f a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2))

theorem ie (H : ℕ) (a : ℕ → ℕ → ℕ → ℝ) :
    let I := Finset.Icc 1 H
    let μ := fun d : ℕ => (ArithmeticFunction.moebius d:ℝ)
    (∑ g ∈ I, ∑ x ∈ I, ∑ y ∈ I, if g.Coprime x ∧ g.Coprime y ∧ x.Coprime y then a g x y else 0) =
      ∑ b ∈ I, ∑ s ∈ I, ∑ f ∈ I, μ b * μ s * μ f * ∑ g ∈ I, ∑ x ∈ I, ∑ y ∈ I,
        if Nat.lcm s f ∣ g ∧ Nat.lcm b s ∣ x ∧ Nat.lcm b f ∣ y then a g x y else 0 := by
  intro I μ
  simp only [mul_sum]
  rw [tw_swap]
  refine sum_congr rfl fun g hg => sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  calc
    _ = (if x.Coprime y then (1:ℝ) else 0) * (if g.Coprime x then (1:ℝ) else 0) *
        (if g.Coprime y then (1:ℝ) else 0) * a g x y := by
      simp only [ite_mul, mul_ite, zero_mul, mul_zero, one_mul]
      split_ifs <;> first | rfl | tauto
    _ = _ := by
      rw [← tw_indicator H x y hx, ← tw_indicator H g x hg, ← tw_indicator H g y hg]
      rw [mul_assoc (∑ i ∈ Icc 1 H, if i ∣ x ∧ i ∣ y then (ArithmeticFunction.moebius i:ℝ) else 0) _ _]
      simp only [sum_mul_sum]
      simp only [sum_mul, mul_sum]
      refine sum_congr rfl fun b _ => sum_congr rfl fun s _ => sum_congr rfl fun f _ => ?_
      simp only [μ, mul_assoc, Nat.lcm_dvd_iff, ite_mul, zero_mul, mul_ite, mul_zero]
      split_ifs <;> first | rfl | tauto
end Tw

namespace Tw
open Finset

private theorem reorder2 (I D E : Finset ℕ) (H : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ d ∈ I, ∑ e ∈ I, ∑ j ∈ D, ∑ k ∈ E, H d e j k) =
      ∑ j ∈ D, ∑ k ∈ E, ∑ d ∈ I, ∑ e ∈ I, H d e j k := by
  conv_lhs =>
    arg 2; ext d
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun j _ => ?_)
  conv_lhs =>
    arg 2; ext d
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem change2 (D E I : Finset ℕ) (w v : ℕ → ℝ) (a b : ℕ → ℕ → ℝ) (F : ℕ → ℕ → ℝ) :
    (∑ d ∈ I, ∑ e ∈ I, (∑ j ∈ D, w j * a j d) * (∑ k ∈ E, v k * b k e) * F d e) =
    ∑ j ∈ D, ∑ k ∈ E, w j * v k * ∑ d ∈ I, ∑ e ∈ I, a j d * b k e * F d e := by
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  simp only [Finset.sum_mul]
  rw [reorder2 I D E]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
  ring
end Tw


namespace Tw
open Finset
theorem fill (D E I : Finset ℕ) (hd : D ⊆ I) (he : E ⊆ I) (a b : ℕ → ℝ) (F : ℕ → ℕ → ℝ) :
    (∑ d ∈ D, ∑ e ∈ E, a d * b e * F d e) =
    ∑ d ∈ I, ∑ e ∈ I, (if d ∈ D then a d else 0) * (if e ∈ E then b e else 0) * F d e := by
  symm
  rw [← sum_subset hd (f := fun d => ∑ e ∈ I,
    (if d ∈ D then a d else 0) * (if e ∈ E then b e else 0) * F d e)
    (by intro d _ h; simp [h])]
  refine sum_congr rfl fun d h => ?_
  rw [ite_eq_left h, ← sum_subset he (f := fun e => a d * (if e ∈ E then b e else 0) * F d e)
    (by intro e _ k; simp [k])]
  exact sum_congr rfl fun e k => by rw [ite_eq_left k]
end Tw

open Tw Finset in
set_option maxHeartbeats 2800000 in
theorem Conjectures.Goldbach.RoughThreeWaySelbergLcmSeparation : (by
  classical
  exact
    let D := fun N T : ℕ => (Finset.Icc 1 T).filter (fun d => Squarefree d ∧ d.Coprime N)
    let ψ := fun d : ℕ => ∏ p ∈ d.primeFactors, ((p:ℝ)-2)
    let Z := fun N T : ℕ => ∑ k ∈ D N T, (ψ k)⁻¹
    let c := fun N T d : ℕ => (ArithmeticFunction.moebius d:ℝ)*(d.totient:ℝ)/Z N T *
      ∑ k ∈ (D N T).filter (fun k => d ∣ k), (ψ k)⁻¹
    let μ := fun d : ℕ => (ArithmeticFunction.moebius d:ℝ)
    let ρ := fun d : ℕ => μ d * (d.totient:ℝ) / ψ d
    let B := fun b s f : ℕ => Nat.lcm s f * Nat.lcm b s * Nat.lcm b f
    ∀ N R T : ℕ, 0 < N → Even N → 0 < R → 0 < T →
    let H := max R T
    let I := Finset.Icc 1 H
    let w := fun t j : ℕ => (ψ j * Z N t)⁻¹
    let A := fun (j k g x y : ℕ) =>
      if g*x*j ≤ R ∧ g*y*k ≤ T ∧ g.Coprime (N*j*k) ∧
          x.Coprime (N*j) ∧ y.Coprime (N*k)
        then ρ g ^ 2 * ρ x * ρ y else 0
    let cell := fun (F : ℕ → ℝ) (j k b s f : ℕ) =>
      ∑ G ∈ I, ∑ X ∈ I, ∑ Y ∈ I,
        A j k (Nat.lcm s f * G) (Nat.lcm b s * X) (Nat.lcm b f * Y) *
          F (B b s f * G * X * Y)
    (∀ F : ℕ → ℝ,
      (∑ d ∈ D N R, ∑ e ∈ D N T, c N R d * c N T e * F (Nat.lcm d e)) =
      ∑ j ∈ D N R, ∑ k ∈ D N T, w R j * w T k *
        ∑ b ∈ I, ∑ s ∈ I, ∑ f ∈ I,
          μ b * μ s * μ f * cell F j k b s f) ∧
    (∀ b ∈ I, ∀ s ∈ I, ∀ f ∈ I, (Nat.lcm (Nat.lcm b s) f)^2 ∣ B b s f) ∧
    (∑ b ∈ I, ∑ s ∈ I, ∑ f ∈ I, (B b s f : ℝ)⁻¹) ≤
      ∑ j ∈ Finset.Icc 1 (H^3), (j.divisors.card:ℝ)^3 / (j:ℝ)^2) := by
  classical
  intro D ψ Z c μ ρ B N R T _ _ _ _ H I w A cell
  refine ⟨?_, Tw.bound H⟩
  intro F
  let z := fun t j d : ℕ => if Squarefree d ∧ d.Coprime N ∧ d*j ≤ t ∧ d.Coprime j then ρ d else 0
  have pos (t j : ℕ) (h : j ∈ D N t) : 0 < j := (mem_Icc.mp (mem_filter.mp h).1).1
  have ipos (j : ℕ) (h : j ∈ I) : 0 < j := (mem_Icc.mp h).1
  have sub (t : ℕ) (h : t ≤ H) : D N t ⊆ I := by
    intro j hj
    exact mem_Icc.mpr ⟨pos t j hj, ((mem_Icc.mp (mem_filter.mp hj).1).2.trans h)⟩
  have aux (t d : ℕ) (hd : d ∈ I) : (if d ∈ D N t then c N t d else 0) =
      ∑ j ∈ D N t, w t j * z t j d := by
    split
    next h =>
      rw [show c N t d = ∑ j ∈ D N t, w t j * (if d*j ≤ t ∧ d.Coprime j then ρ d else 0) from Tw.coeff N t d h]
      obtain ⟨_,hs,hc⟩ := mem_filter.mp h
      refine sum_congr rfl fun j hj => ?_
      unfold z
      split <;> split <;> first | rfl | tauto
    next h =>
      symm
      refine sum_eq_zero fun j hj => ?_
      have hn : ¬(Squarefree d ∧ d.Coprime N ∧ d*j ≤ t ∧ d.Coprime j) := by
        rintro ⟨hs,hc,ht,_⟩
        exact h (mem_filter.mpr ⟨mem_Icc.mpr ⟨ipos d hd,(Nat.le_mul_of_pos_right d (pos t j hj)).trans ht⟩,hs,hc⟩)
      simp [z,hn]
  refine (Tw.fill _ _ I (sub R (le_max_left R T)) (sub T (le_max_right R T)) (c N R) (c N T)
    (fun d e => F (Nat.lcm d e))).trans ?_
  refine Eq.trans ?_ ((Tw.change2 (D N R) (D N T) I (w R) (w T) (z R) (z T)
    (fun d e => F (Nat.lcm d e))).trans ?_)
  · refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
    rw [aux R d hd, aux T e he]
  refine sum_congr rfl fun j hj => sum_congr rfl fun k hk => congrArg (w R j * w T k * ·) ?_
  let a := fun g x y : ℕ => A j k g x y * F (g*x*y)
  have pj := pos R j hj
  have pk := pos T k hk
  refine (Tw.decomp H (fun d e => z R j d * z T k e * F (Nat.lcm d e))).trans ?_
  refine Eq.trans ?_ ((Tw.ie H a).trans ?_)
  · refine sum_congr rfl fun g hg => sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    exact Tw.inner N R T j k g x y F (ipos g hg) (ipos x hx) (ipos y hy) pj pk
  have ha : ∀ g x y : ℕ, 0 < g → 0 < x → 0 < y → (H < g ∨ H < x ∨ H < y) → a g x y = 0 := by
    intro g x y hg hx hy bad
    unfold a A
    split
    next ok =>
      have lx := ((Nat.le_mul_of_pos_right (g*x) pj).trans ok.1).trans (le_max_left R T)
      have ly := ((Nat.le_mul_of_pos_right (g*y) pk).trans ok.2.1).trans (le_max_right R T)
      have h1 := (Nat.le_mul_of_pos_right g hx).trans lx
      have h2 := (Nat.le_mul_of_pos_left x hg).trans lx
      have h3 := (Nat.le_mul_of_pos_left y hg).trans ly
      omega
    next => exact zero_mul _
  refine sum_congr rfl fun b hb => sum_congr rfl fun s hs => sum_congr rfl fun f hf => ?_
  refine congrArg (μ b * μ s * μ f * ·) ?_
  have pb := ipos b hb
  have ps := ipos s hs
  have pf := ipos f hf
  refine (Tw.change_sum H _ _ _ a (Nat.lcm_pos ps pf) (Nat.lcm_pos pb ps) (Nat.lcm_pos pb pf) ha).trans ?_
  refine sum_congr rfl fun G _ => sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
  unfold a B
  congr 2
  ring
