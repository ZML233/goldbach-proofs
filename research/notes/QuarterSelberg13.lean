import QuarterMoment13
import QuarterGRH

namespace QuarterFifth.Dyadic11
open Finset Filter Mass12 KcTwoLin
open scoped Classical
noncomputable section

def join13 (x : ℕ × ℕ) := Nat.lcm x.1 x.2
def pairs13 (N z : ℕ) := support13 N z ×ˢ support13 N z
def moduli13 (N z : ℕ) := (pairs13 N z).image join13
def fiber13 (N z q : ℕ) := (pairs13 N z).filter fun x => join13 x = q
def coeff13 (N z q : ℕ) := ∑ x ∈ fiber13 N z q, lambda13 N z x.1 * lambda13 N z x.2

theorem sfJoin13 {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp h
  have hv := (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha.ne_zero hb.ne_zero)).mp
    (by rwa [sq] : p ^ 2 ∣ Nat.lcm a b)
  rw [Nat.factorization_lcm ha.ne_zero hb.ne_zero, Finsupp.sup_apply] at hv
  have bound (n : ℕ) (hn : Squarefree n) : n.factorization p ≤ 1 := by
    by_contra! hlt
    exact hp.not_isUnit (hn p (by rw [← sq]; exact (hp.pow_dvd_iff_le_factorization hn.ne_zero).mpr hlt))
  have := bound a ha
  have := bound b hb
  omega

theorem admissible13 {N z q : ℕ} (hq : q ∈ moduli13 N z) :
    0 < q ∧ q ≤ z^2 ∧ Squarefree q ∧ N.Coprime q := by
  obtain ⟨⟨d,e⟩,h,rfl⟩ := mem_image.mp hq
  obtain ⟨hd,he⟩ := mem_product.mp h
  obtain ⟨hdz,_,sd,cd⟩ := mem_support13.mp hd
  obtain ⟨hez,_,se,ce⟩ := mem_support13.mp he
  have pd := Nat.pos_of_ne_zero sd.ne_zero
  have pe := Nat.pos_of_ne_zero se.ne_zero
  exact ⟨Nat.lcm_pos pd pe, (Nat.lcm_le_mul pd pe).trans
    (by rw [sq]; exact Nat.mul_le_mul hdz.le hez.le), sfJoin13 sd se,
    ((cd.mul_left ce).coprime_dvd_left (Nat.lcm_dvd_mul d e)).symm⟩

def code13 (q : ℕ) (x : ℕ × ℕ) (p : ↥q.primeFactors) : Fin 3 :=
  if p.val ∣ x.1 then if p.val ∣ x.2 then 2 else 1 else 0

private theorem recover13 {q a b : ℕ} (hq : 0 < q) (ha : Squarefree a) (hb : Squarefree b)
    (da : a ∣ q) (db : b ∣ q) (h : ∀ p ∈ q.primeFactors, p ∣ a ↔ p ∣ b) : a = b := by
  have he : a.primeFactors = b.primeFactors := by
    ext p
    rw [Nat.mem_primeFactors, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp,d,_⟩
      exact ⟨hp,(h p (Nat.mem_primeFactors.mpr ⟨hp,d.trans da,hq.ne'⟩)).mp d,hb.ne_zero⟩
    · rintro ⟨hp,d,_⟩
      exact ⟨hp,(h p (Nat.mem_primeFactors.mpr ⟨hp,d.trans db,hq.ne'⟩)).mpr d,ha.ne_zero⟩
  exact (Nat.prod_primeFactors_of_squarefree ha).symm.trans
    (by rw [he]; exact Nat.prod_primeFactors_of_squarefree hb)

theorem countFiber13 {N z q : ℕ} (hq : 0 < q) :
    (fiber13 N z q).card ≤ 3^q.primeFactors.card := by
  suffices (fiber13 N z q).card ≤ (univ : Finset (↥q.primeFactors → Fin 3)).card by
    simpa [Fintype.card_fun] using this
  refine card_le_card_of_injOn (code13 q) (fun _ _ => mem_univ _) ?_
  intro x hx y hy he
  obtain ⟨mx,ex⟩ := mem_filter.mp hx
  obtain ⟨my,ey⟩ := mem_filter.mp hy
  change Nat.lcm x.1 x.2 = q at ex
  change Nat.lcm y.1 y.2 = q at ey
  have eq (p : ℕ) (hp : p ∈ q.primeFactors) :
      (p ∣ x.1 ↔ p ∣ y.1) ∧ (p ∣ x.2 ↔ p ∣ y.2) := by
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
    have dx := pr.dvd_lcm.mp (ex.symm ▸ d : p ∣ Nat.lcm x.1 x.2)
    have dy := pr.dvd_lcm.mp (ey.symm ▸ d : p ∣ Nat.lcm y.1 y.2)
    have hc := congrFun he ⟨p,hp⟩
    simp only [code13] at hc
    split_ifs at hc <;> norm_num at hc <;> tauto
  have sf (d : ℕ) (hd : d ∈ support13 N z) := (mem_support13.mp hd).2.2.1
  exact Prod.ext (recover13 hq (sf _ (mem_product.mp mx).1) (sf _ (mem_product.mp my).1)
    (ex ▸ Nat.dvd_lcm_left _ _) (ey ▸ Nat.dvd_lcm_left _ _) (fun p hp => (eq p hp).1))
    (recover13 hq (sf _ (mem_product.mp mx).2) (sf _ (mem_product.mp my).2)
    (ex ▸ Nat.dvd_lcm_right _ _) (ey ▸ Nat.dvd_lcm_right _ _) (fun p hp => (eq p hp).2))

theorem coeffBound13 {N z q : ℕ} (hz : 2 ≤ z) (hq : q ∈ moduli13 N z) :
    |coeff13 N z q| ≤ (3:ℝ)^q.primeFactors.card := by
  unfold coeff13
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ fiber13 N z q, (1:ℝ) := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hd,he⟩ := mem_product.mp (mem_filter.mp hx).1
      rw [abs_mul]
      exact (mul_le_mul (lambda13_bound hz hd) (lambda13_bound hz he)
        (abs_nonneg _) zero_le_one).trans (by simp)
    _ = ((fiber13 N z q).card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast countFiber13 (N := N) (z := z) (admissible13 hq).1

theorem group13 (N z : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ support13 N z, ∑ e ∈ support13 N z,
      lambda13 N z d * lambda13 N z e * f (Nat.lcm d e)) =
    ∑ q ∈ moduli13 N z, coeff13 N z q * f q := by
  rw [← sum_product (f := fun x : ℕ × ℕ => lambda13 N z x.1 * lambda13 N z x.2 * f (Nat.lcm x.1 x.2))]
  have h : ∀ x ∈ support13 N z ×ˢ support13 N z, join13 x ∈ moduli13 N z :=
    fun _ hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro q _
  unfold coeff13 fiber13
  rw [sum_mul]
  apply sum_congr rfl
  intro x hx
  rw [show Nat.lcm x.1 x.2 = q from (mem_filter.mp hx).2]

def apQuad13 (N X z : ℕ) := ∑ d ∈ support13 N z, ∑ e ∈ support13 N z,
  lambda13 N z d * lambda13 N z e *
    massAP12 N (canonical12 N X) (N : ZMod (Nat.lcm d e))

theorem main13 (N X : ℕ) {z : ℕ} (hz : 2 ≤ z) :
    apQuad13 N X z - total N (canonical12 N X) / normalizer13 N z =
      ∑ q ∈ moduli13 N z, coeff13 N z q * delta13 N X q := by
  rw [← group13, div_eq_mul_one_div (total N _), ← lambda13_quad N hz]
  unfold apQuad13
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  unfold delta13 invPhi
  ring

theorem grhSelberg13 (hg : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ X z : ℕ, 2 ≤ z → z^2 ≤ level12 N →
      |apQuad13 N X z - total N (canonical12 N X) / normalizer13 N z| ≤
        C*N / Real.log N^8 := by
  obtain ⟨C,hc,h⟩ := grhWeightedSF13 hg
  refine ⟨C,hc,?_⟩
  filter_upwards [h] with N hn
  intro X z hz hl
  rw [main13 N X hz]
  apply hn X _ _ _ (fun _ hq => (admissible13 hq).2.2.2) (fun _ hq => coeffBound13 hz hq)
  intro q hq
  obtain ⟨p,b,s,_⟩ := admissible13 hq
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨p,b.trans hl⟩,s⟩

def sieveSquare13 (N X z : ℕ) := ∑ n ∈ Icc 1 N, canonical12 N X n *
  (∑ d ∈ support13 N z with d ∣ N-n, lambda13 N z d)^2

theorem squareEq13 (N X z : ℕ) : apQuad13 N X z = sieveSquare13 N X z := by
  unfold apQuad13 massAP12 sieveSquare13
  simp_rw [sum_filter, mul_sum]
  conv_lhs => arg 2; ext d; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [sq, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun e _ => ?_
  have hu := (mem_Icc.mp hn).2
  have he : ((N : ZMod (Nat.lcm d e)) = n) ↔ d ∣ N-n ∧ e ∣ N-n := by
    rw [eq_comm, ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' hu, Nat.lcm_dvd_iff]
  by_cases hd : d ∣ N-n <;> by_cases hf : e ∣ N-n <;> simp [he,hd,hf,mul_comm]

theorem grhSquare13 (hg : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ X z : ℕ, 2 ≤ z → z^2 ≤ level12 N →
      |sieveSquare13 N X z - total N (canonical12 N X) / normalizer13 N z| ≤
        C*N / Real.log N^8 := by
  simpa only [squareEq13] using grhSelberg13 hg

end
end QuarterFifth.Dyadic11
