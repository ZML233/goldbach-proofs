import Conjectures.Goldbach.FnsIrreducibility.Proof003
import Conjectures.Goldbach.FnsIrreducibility.Proof006
import Conjectures.Goldbach.FnsIrreducibility.Proof007
import Conjectures.Goldbach.FnsIrreducibility.Proof017

/- CMDirect -/
section
namespace Mazur9
open FNS29 Mazur8
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] {a b c : ℤ}

omit hq in
private theorem zero_trace {t : ℤ} (ht : (t : ZMod p)^2 = ((q:ZMod p)+1)^2)
    (hz : t = 0) : (q : ZMod p) = -1 := by
  rw [hz,Int.cast_zero,zero_pow (by decide : 2 ≠ 0)] at ht
  exact eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero ht.symm)

omit hq in
private theorem lift_trace {t : ℤ} (ht : (t : ZMod p)^2 = ((q:ZMod p)+1)^2) :
    (t : (AlgebraicClosure (ZMod p)))^2 = ((q:(AlgebraicClosure (ZMod p)))+1)^2 := by
  simpa only [map_pow,map_add,map_intCast,map_natCast,map_one] using
    congrArg (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) ht

theorem three_sign (hp11 : 11 ≤ p) (hr : p % 3 = 2)
    (h3 : 3 < q) (he : a^2+b^3=c^p) (hc : ¬ (q:ℤ) ∣ c)
    (ht : (intTrace q a b : ZMod p)^2 = ((q:ZMod p)+1)^2)
    (hj : localJ p q b c = 0 ∨ localJ p q b c = 54000) : PrimeSign p 3 q := by
  obtain ⟨B,hn,hB⟩ := cm_three_shift h3 he hc hj
  by_cases hs : q % 3 = 1
  · obtain ⟨χ,ho⟩ := cm_char hp11 h3 (Or.inl rfl) hs
    have hne : q ≠ p := by omega
    refine Or.inl ⟨hs,jacobi_norm hp11 h3 hne χ (Or.inl ⟨ho,hr⟩) B hn ?_⟩
    rw [← cubic_sum hp11 h3 ho B,← hB]
    exact lift_trace ht
  have hd : ¬ 3 ∣ q := by rw [Nat.dvd_prime hq.out]; omega
  have hi : q % 3 = 2 := by omega
  exact Or.inr ⟨hi,zero_trace ht (hB.trans (inert_three h3 hi B))⟩

theorem four_sign (hp11 : 11 ≤ p) (hr : p % 4 = 3)
    (h3 : 3 < q) (he : a^2+b^3=c^p) (hc : ¬ (q:ℤ) ∣ c)
    (ht : (intTrace q a b : ZMod p)^2 = ((q:ZMod p)+1)^2)
    (hj : localJ p q b c = 1728 ∨ localJ p q b c = 287496) : PrimeSign p 4 q := by
  obtain ⟨B,hn,hB⟩ := cm_four_shift h3 he hc hj
  by_cases hs : q % 4 = 1
  · obtain ⟨χ,ho⟩ := cm_char hp11 h3 (Or.inr rfl) hs
    have hne : q ≠ p := by omega
    refine Or.inl ⟨hs,jacobi_norm hp11 h3 hne χ (Or.inr ⟨ho,hr⟩) B hn ?_⟩
    rw [← quartic_sum hp11 h3 ho B,← hB]
    exact lift_trace ht
  have hd : ¬ 2 ∣ q := by rw [Nat.dvd_prime hq.out]; omega
  have hi : q % 4 = 3 := by omega
  exact Or.inr ⟨hi,zero_trace ht (hB.trans (inert_four h3 hi B))⟩

end Mazur9
end

/- SignsEleven -/
section
namespace Mazur9
open Mazur8

variable {p m : ℕ} {a b c : ℤ}

private theorem signed_small (hp : 11 ≤ p) (hm : 3 ≤ m) {x : ℤ}
    (h : PrimeSigns p m x) : Signed p m x := by
  have plus {q n : ℕ} (e : q % n = 1) : (q : ℤ) ≡ 1 [ZMOD (n : ℤ)] := by
    simpa only [← Int.natCast_emod, e, Nat.cast_one] using
      (Int.mod_modEq (q : ℤ) (n : ℤ)).symm
  have minus {q n : ℕ} (hn : 1 ≤ n) (e : q % n = n-1) :
      (q : ℤ) ≡ -1 [ZMOD (n : ℤ)] := by
    apply (Int.mod_modEq (q : ℤ) (n : ℤ)).symm.trans
    rw [← Int.natCast_emod, e, Int.natCast_sub hn, Nat.cast_one, sub_eq_add_neg]
    exact Int.add_modEq_left
  have lift (n : ℕ) (hd : (n : ℤ) ∣ x) : Signed p m n := by
    induction n using induction_on_primes with
    | zero =>
      have := h 2 Nat.prime_two (dvd_trans (by simp : (2 : ℤ) ∣ ↑(0 : ℕ)) hd)
      have he : 2 % p = 2 := Nat.mod_eq_of_lt (by omega)
      omega
    | one => rw [Nat.cast_one]; exact ⟨1, Or.inl rfl, .refl _, .refl _⟩
    | prime_mul q n hq ih =>
      rw [Nat.cast_mul] at hd ⊢
      apply Signed.mul _ (ih ((dvd_mul_left ..).trans hd))
      rcases h q hq ((dvd_mul_right ..).trans hd) with ⟨u,v⟩ | ⟨u,v⟩
      · exact ⟨1, Or.inl rfl, plus u, plus v⟩
      · exact ⟨-1, Or.inr rfl, minus (by omega) u, minus (by omega) v⟩
  have hx := lift x.natAbs (Int.natAbs_dvd.mpr (dvd_refl x))
  rcases Int.natAbs_eq x with e | e
  · exact e ▸ hx
  · rw [e]; exact hx.neg

variable [hpr : Fact p.Prime]

private theorem pair_small (hp : 11 ≤ p) (h6 : (6 : ℤ) ∣ c)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2+b^3 = c^p)
    (hm : 3 ≤ m) (hm' : m ∣ 36) (u v : ℤ) (hne : ¬ (p : ℤ) ∣ v-u)
    (hs : ∀ (q : ℕ) [Fact q.Prime], 3 < q → ¬ (q : ℤ) ∣ c →
      (localJ p q b c = u ∨ localJ p q b c = v) → matchesSign p m q) :
    (p : ℤ) ∣ c := by
  have hcop : IsCoprime c b := by
    apply (IsCoprime.pow_left_iff hpr.out.pos).mp
    rw [← he, pow_succ b 2]
    exact (Int.isCoprime_iff_nat_coprime.mpr cop).pow_left.add_mul_right_left _
  have hd : 1728 * c^2 ∣ c^p := by
    have h := (by decide : (1728 : ℤ) ∣ 6^6).trans (pow_dvd_pow_of_dvd h6 6)
    exact (mul_dvd_mul_right h (c^2)).trans (by rw [← pow_add]; exact pow_dvd_pow c (by omega))
  let t := c^p / 1728
  have ht : 1728 * t = c^p := Int.mul_ediv_cancel' ((dvd_mul_right ..).trans hd)
  have hct : c^2 ∣ t := Int.dvd_ediv_of_mul_dvd hd
  have hsign (r : ℤ) (hr : r = u ∨ r = v) : Signed p m (b^3 - r*t) := by
    apply signed_small hp hm
    intro q hq hdiv
    let : Fact q.Prime := ⟨hq⟩
    have hn : ¬ (q : ℤ) ∣ c := by
      intro hq'
      have hqt := (dvd_pow hq' (by decide : 2 ≠ 0)).trans hct
      have hb : (q : ℤ) ∣ b^3 := by simpa using dvd_add hdiv (dvd_mul_of_dvd_right hqt r)
      exact (Nat.prime_iff_prime_int.mp hq).not_isUnit (hcop.pow_right.isUnit_of_dvd' hq' hb)
    have h2 : q ≠ 2 := fun e => hn (e.symm ▸ (by decide : (2 : ℤ) ∣ 6).trans h6)
    have h3 : q ≠ 3 := fun e => hn (e.symm ▸ (by decide : (3 : ℤ) ∣ 6).trans h6)
    have hj : localJ p q b c = r := by
      have h0 := dvd_mul_of_dvd_right hdiv 1728
      rw [mul_sub, mul_left_comm 1728 r t, ht] at h0
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr h0
      push_cast at hz
      exact (div_eq_iff (pow_ne_zero p (mt (ZMod.intCast_zmod_eq_zero_iff_dvd c q).mp hn))).mpr
        (sub_eq_zero.mp hz)
    apply hs q (by have := hq.two_le; omega) hn
    rcases hr with rfl | rfl
    · exact Or.inl hj
    · exact Or.inr hj
  have hmt : (m : ℤ) ∣ t :=
    ((Int.natCast_dvd_natCast.mpr hm').trans (pow_dvd_pow_of_dvd h6 2)).trans hct
  have e : b^3 - u*t - (b^3 - v*t) = (v-u)*t := by ring
  have h := Int.modEq_iff_dvd.mp (Signed.transfer hm (hsign v (Or.inr rfl)) (hsign u (Or.inl rfl))
    (Int.modEq_iff_dvd.mpr (by rw [e]; exact dvd_mul_of_dvd_right hmt _)))
  rw [e] at h
  have pi := Nat.prime_iff_prime_int.mp hpr.out
  apply pi.dvd_of_dvd_pow (n := p)
  rw [← ht]
  exact dvd_mul_of_dvd_right ((pi.dvd_mul.mp h).resolve_left hne) _

theorem signs_three_eleven (hp : 11 ≤ p) (h6 : (6 : ℤ) ∣ c) (hc : c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2 + b^3 = c^p)
    (hs : ∀ (q : ℕ) [Fact q.Prime], 3 < q → ¬ (q : ℤ) ∣ c →
      (localJ p q b c = 0 ∨ localJ p q b c = 54000) → matchesSign p 3 q) :
    (p : ℤ) ∣ c := by
  by_cases hp' : 29 ≤ p
  · exact signs_three_local hp' h6 hc cop he hs
  apply pair_small hp h6 cop he (by decide : 3 ≤ 3) (by decide) 0 54000
  · have h : ∀ n : Fin 29, 11 ≤ n.val → n.val.Prime → ¬ (n.val : ℤ) ∣ 54000-0 := by decide
    exact h ⟨p,by omega⟩ hp hpr.out
  · simpa only [Int.cast_zero, Int.cast_ofNat] using hs

theorem signs_four_eleven (hp : 11 ≤ p) (h6 : (6 : ℤ) ∣ c) (hc : c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2 + b^3 = c^p)
    (hs : ∀ (q : ℕ) [Fact q.Prime], 3 < q → ¬ (q : ℤ) ∣ c →
      (localJ p q b c = 1728 ∨ localJ p q b c = 287496) → matchesSign p 4 q) :
    (p : ℤ) ∣ c := by
  by_cases hp' : 29 ≤ p
  · exact signs_four_local hp' h6 hc cop he hs
  apply pair_small hp h6 cop he (by decide : 3 ≤ 4) (by decide) 1728 287496
  · have h : ∀ n : Fin 29, 11 ≤ n.val → n.val.Prime → ¬ (n.val : ℤ) ∣ 287496-1728 := by decide
    exact h ⟨p,by omega⟩ hp hpr.out
  · simpa only [Int.cast_ofNat] using hs

end Mazur9
end

/- Divisibility -/
section
namespace Mazur9
open FNS29 Mazur8

theorem exponent_dvd {p : ℕ} {a b c : ℤ}
    (hp : p.Prime) (hp11 : 11 ≤ p) (hr : p % 12 ≠ 1)
    (ha : a ≠ 0) (hc : c ≠ 0) (cop : Nat.Coprime a.natAbs b.natAbs)
    (he : a^2+b^3=c^p) (hs : Stable p (frey a b)) : (p : ℤ) ∣ c := by
  let : Fact p.Prime := ⟨hp⟩
  have h6 := six_dvd hp hp11 ha cop he hs
  by_cases h : p % 3 = 2
  · apply signs_three_eleven hp11 h6 hc cop he
    intro q hq h3 hd hj
    exact match_small (Or.inl rfl) (three_sign hp11 h h3 he hd
      (good_trace hp11 ha hc cop he hs h3 hd) hj)
  have h2 : ¬ 2 ∣ p := by rw [Nat.dvd_prime hp]; omega
  have h3 : ¬ 3 ∣ p := by rw [Nat.dvd_prime hp]; omega
  have h4 : p % 4 = 3 := by omega
  apply signs_four_eleven hp11 h6 hc cop he
  intro q hq hq3 hd hj
  exact match_small (Or.inr rfl) (four_sign hp11 h4 hq3 he hd
    (good_trace hp11 ha hc cop he hs hq3 hd) hj)

theorem no_line_of_good {p : ℕ} {a b c : ℤ}
    (hp : p.Prime) (hp11 : 11 ≤ p) (hr : p % 12 ≠ 1)
    (ha : a ≠ 0) (hc : c ≠ 0) (cop : Nat.Coprime a.natAbs b.natAbs)
    (he : a^2+b^3=c^p) (hd : ¬ (p:ℤ) ∣ c) : ¬ Stable p (frey a b) :=
  fun hs => hd (exponent_dvd hp hp11 hr ha hc cop he hs)

end Mazur9
end

/- SmallCount -/
section
namespace Mazur9

private def shortSum {q : ℕ} [Fact q.Prime] (a b : ZMod q) : ℤ :=
  ∑ x : ZMod q, quadraticChar (ZMod q) (x^3 + 3*b*x - 2*a)

private def checkSum {q : ℕ} [NeZero q] (a b : ZMod q) : ℤ :=
  ∑ x : ZMod q, let y := x^3 + 3*b*x - 2*a
                 if y = 0 then 0 else if y^(q/2) = 1 then 1 else -1

private theorem shortSum_eq {q : ℕ} [Fact q.Prime] (hq : 3 < q) (a b : ZMod q) :
    shortSum a b = checkSum a b := by
  apply Finset.sum_congr rfl
  intro x _
  dsimp only
  have hr : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  split
  · rename_i h
    rw [h, quadraticChar_zero]
  · rename_i h
    rw [quadraticChar_eq_pow_of_char_ne_two hr h, ZMod.card]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem check17 : ∀ t : ZMod 17, |checkSum t 0| ≤ 8 ∧
    |checkSum 0 t| ≤ 8 ∧ |checkSum t t| ≤ 8 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem check19 : ∀ t : ZMod 19, |checkSum t 0| ≤ 8 ∧
    |checkSum 0 t| ≤ 8 ∧ |checkSum t t| ≤ 8 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem check23 : ∀ t : ZMod 23, |checkSum t 0| ≤ 9 ∧
    |checkSum 0 t| ≤ 9 ∧ |checkSum t t| ≤ 9 := by
  decide +kernel

private theorem small_count_of_checks {q : ℕ} [Fact q.Prime] {N : ℤ} (hq3 : 3 < q)
    (h : ∀ t : ZMod q, |checkSum t 0| ≤ N ∧ |checkSum 0 t| ≤ N ∧ |checkSum t t| ≤ N)
    (a b : ℤ) : |intTrace q a b| ≤ N := by
  have he (u v : ℤ) : intTrace q u v = checkSum (u : ZMod q) v :=
    shortSum_eq hq3 _ _
  by_cases ha : (a : ZMod q) = 0
  · rw [he, ha]
    exact (h _).2.1
  by_cases hb : (b : ZMod q) = 0
  · rw [he, hb]
    exact (h _).1
  let d : ℤ := ((b : ZMod q) / a).val
  have hd : (d : ZMod q) = b / (a : ZMod q) := by
    rw [show d = _ from rfl, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hd₀ : (d : ZMod q) ≠ 0 := hd ▸ div_ne_zero hb ha
  have hχ : |quadraticChar (ZMod q) d| = 1 := by
    rcases quadraticChar_dichotomy hd₀ with e|e <;> simp [e]
  have hx : ((a*d^3 : ℤ) : ZMod q) = ((b*d^2 : ℤ) : ZMod q) := by
    push_cast
    rw [pow_succ' _ 2, ← mul_assoc, hd, mul_div_cancel₀ _ ha]
  have ht : |intTrace q (a*d^3) (b*d^2)| ≤ N := by
    rw [he, hx]
    exact (h _).2.2
  rwa [twist_int_trace a b hd₀, abs_mul, hχ, one_mul] at ht

theorem small_count_eight {q : ℕ} [Fact q.Prime] (hq : q = 17 ∨ q = 19) (a b : ℤ) :
    |intTrace q a b| ≤ 8 := by
  rcases hq with rfl | rfl
  · exact small_count_of_checks (by decide) check17 a b
  · exact small_count_of_checks (by decide) check19 a b

theorem small_count_nine {q : ℕ} [Fact q.Prime] (hq : q = 19 ∨ q = 23) (a b : ℤ) :
    |intTrace q a b| ≤ 9 := by
  rcases hq with rfl | rfl
  · exact (small_count_eight (Or.inr rfl) a b).trans (by decide)
  · exact small_count_of_checks (by decide) check23 a b

theorem small_count {q : ℕ} [Fact q.Prime] (hq : q = 19 ∨ q = 23) (a b : ℤ) :
    |intTrace q a b| ≤ 12 :=
  (small_count_nine hq a b).trans (by decide)

end Mazur9
end

/- FullSieve -/
section
namespace Mazur9
open FNS29 Mazur8
variable {p q : ℕ} {a b c : ℤ}

theorem more_primes (hp : p.Prime) (hp29 : 29 ≤ p) (ha : a ≠ 0) (hc : c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2+b^3=c^p)
    (hs : Stable p (frey a b)) (hq : q.Prime)
    (hl : q = 17 ∨ q = 19 ∨ q = 23 ∧ 37 ≤ p) : (q : ℤ) ∣ c := by
  let : Fact q.Prime := ⟨hq⟩
  have h6 := six_dvd hp (by omega) ha cop he hs
  have h3 : 3 < q := by omega
  by_contra hd
  obtain ⟨d,hu,hdiv⟩ := away_count hp (by omega) ha hc cop he h6 hs h3 (by omega : q ≠ p) hd
  have hc' := count_eq h3 (residue_twist_elliptic (good_at_q h3 he hd) hu)
  apply Nat.not_dvd_of_pos_of_lt _ _ hdiv
  · have := abs_le.mp (intTrace_bound q (a*d^3) (b*d^2))
    omega
  · by_cases h : q = 23
    · have := abs_le.mp (small_count_nine (Or.inr h) (a*d^3) (b*d^2))
      omega
    have := abs_le.mp (small_count_eight (q := q) (by omega) (a*d^3) (b*d^2))
    omega

theorem base_product (hp : p.Prime) (hp29 : 29 ≤ p) (ha : a ≠ 0) (hc : c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2+b^3=c^p)
    (hs : Stable p (frey a b)) : (9699690 : ℤ) ∣ c ∧ (37 ≤ p → (223092870 : ℤ) ∣ c) := by
  have h := initial_primes hp hp29 ha hc cop he hs
  have h17 := more_primes hp hp29 ha hc cop he hs (by decide : Nat.Prime 17) (by omega)
  have h19 := more_primes hp hp29 ha hc cop he hs (by decide : Nat.Prime 19) (by omega)
  have hN : (9699690:ℤ) ∣ c := by
    change (30030*17*19 : ℤ) ∣ c
    apply IsCoprime.mul_dvd (Int.isCoprime_iff_nat_coprime.mpr (by decide)) _ h19
    exact IsCoprime.mul_dvd (Int.isCoprime_iff_nat_coprime.mpr (by decide)) h h17
  refine ⟨hN,fun h37 => ?_⟩
  have h23 := more_primes hp hp29 ha hc cop he hs (by decide : Nat.Prime 23) (by omega)
  change (9699690*23 : ℤ) ∣ c
  exact IsCoprime.mul_dvd (Int.isCoprime_iff_nat_coprime.mpr (by decide)) hN h23

def Survivor (p : ℕ) (a b c : ℤ) : Prop :=
  6 ∣ c ∧ (p % 12 = 1 ∨ (p:ℤ) ∣ c) ∧
  (29 ≤ p → (9699690 : ℤ) ∣ c ∧ (37 ≤ p → (223092870 : ℤ) ∣ c)) ∧
  (∀ q : ℕ, q.Prime → 2*q+1 < p → (q : ℤ) ∣ c) ∧
  (∀ (q : ℕ) [Fact q.Prime], 3 < q → ¬ (q:ℤ) ∣ c →
    (intTrace q a b : ZMod p)^2 = ((q : ZMod p)+1)^2)

theorem survivor (hp : p.Prime) (hp11 : 11 ≤ p) (ha : a ≠ 0) (hc : c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2+b^3=c^p)
    (hs : Stable p (frey a b)) : Survivor p a b c := by
  let : Fact p.Prime := ⟨hp⟩
  exact ⟨six_dvd hp hp11 ha cop he hs, or_iff_not_imp_left.mpr
    (fun h => exponent_dvd hp hp11 h ha hc cop he hs),
    fun h29 => base_product hp h29 ha hc cop he hs,
    fun _ hq => primorial_dvd hp hp11 ha hc cop he hs hq,
    fun _ _ => good_trace hp11 ha hc cop he hs⟩

end Mazur9
end

/- Pointwise -/
section
namespace Mazur9
open FNS29

def Pointwise (p : ℕ) (a b : ℤ) : Prop := by
  classical
  exact
    let K := AlgebraicClosure ℚ
    let T (E : WeierstrassCurve ℚ) : AddSubgroup (E.toAffine.baseChange K).Point :=
      ((p:ℤ) • AddMonoidHom.id (E.toAffine.baseChange K).Point).ker
    let act (E : WeierstrassCurve ℚ) (g : K ≃ₐ[ℚ] K) (P : T E) : T E :=
      let h := WeierstrassCurve.Affine.Point.map (W' := E.toAffine) g.toAlgHom
      ⟨h P.val, by
        change (p:ℤ) • h P.val = 0
        rw [← map_zsmul,show (p:ℤ) • P.val = 0 from P.property,map_zero]⟩
    let E (d : ℤ) : WeierstrassCurve ℚ :=
      ⟨0,0,0,3*((d:ℚ)^2*(b:ℚ)),-2*((d:ℚ)^3*(a:ℚ))⟩
    (∀ P : T (E 1), P ≠ 0 → ¬ ∀ g : K ≃ₐ[ℚ] K, ∃ m : ℤ, act (E 1) g P = m • P)

theorem pointwise_of_no_line {p : ℕ} {a b : ℤ} (h : ¬ Stable p (frey a b)) :
    Pointwise p a b := by
  classical
  unfold Pointwise
  intro K T act E P hn hs
  apply h
  have hE : E 1 = frey a b := by simp [E, frey]
  rw [← hE]
  refine ⟨P.val, fun h => hn (Subtype.ext h), ?_, ?_⟩
  · simpa only [natCast_zsmul] using (show (p:ℤ) • P.val = 0 from P.property)
  · intro g
    obtain ⟨m, hm⟩ := hs g
    exact ⟨m, congrArg Subtype.val hm⟩

theorem sieve_cases (p : ℕ) (hp : p.Prime) (hp11 : 11 ≤ p) (a b c : ℤ)
    (hx : ¬ Survivor p a b c) (habc : a*b*c ≠ 0) (cop : Nat.Coprime a.natAbs b.natAbs)
    (he : a^2+b^3=c^p) : Pointwise p a b :=
  pointwise_of_no_line (fun hs => hx (survivor hp hp11
    (left_ne_zero_of_mul (left_ne_zero_of_mul habc)) (right_ne_zero_of_mul habc) cop he hs))

theorem odd_cases (p : ℕ) (hp : p.Prime) (hp11 : 11 ≤ p) (a b c : ℤ)
    (ho : c % 2 = 1) (habc : a*b*c ≠ 0) (cop : Nat.Coprime a.natAbs b.natAbs)
    (he : a^2+b^3=c^p) : Pointwise p a b :=
  sieve_cases p hp hp11 a b c (fun hu => by have := hu.1; omega) habc cop he

theorem good_cases (p : ℕ) (hp : p.Prime) (hp11 : 11 ≤ p) (a b c : ℤ)
    (hr : p % 12 ≠ 1) (hd : ¬ (p:ℤ) ∣ c) (habc : a*b*c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2+b^3=c^p) : Pointwise p a b :=
  sieve_cases p hp hp11 a b c (fun hu => hd (hu.2.1.resolve_left hr)) habc cop he

theorem base_cases (p : ℕ) (hp : p.Prime) (hp29 : 29 ≤ p) (a b c : ℤ)
    (hd : ¬ (9699690:ℤ) ∣ c) (habc : a*b*c ≠ 0) (cop : Nat.Coprime a.natAbs b.natAbs)
    (he : a^2+b^3=c^p) : Pointwise p a b :=
  sieve_cases p hp (by omega) a b c (fun hu => hd (hu.2.2.1 hp29).1) habc cop he

end Mazur9
end

/- Bounded -/
section
namespace FNSHeight
open FNS29 Mazur9
variable {p : ℕ} {a b c : ℤ}

theorem survivor_height (hp : p.Prime) (h29 : 29 ≤ p) (hc : c ≠ 0)
    (hu : Survivor p a b c) : 2^813 < c.natAbs^p := by
  obtain ⟨hm,hM⟩ := hu.2.2.1 h29
  have hpos := Int.natAbs_pos.mpr hc
  by_cases h37 : 37 ≤ p
  · have hl : 223092870 ≤ c.natAbs := Nat.le_of_dvd hpos
      (Int.natCast_dvd.mp (show ((223092870 : ℕ):ℤ) ∣ c from hM h37))
    exact lt_of_lt_of_le (show 2^813 < (223092870 : ℕ)^37 by decide +kernel)
      ((Nat.pow_le_pow_left hl 37).trans (Nat.pow_le_pow_right hpos h37))
  have hd := hu.2.1.resolve_left (by omega)
  have hcop : p.Coprime 9699690 := by
    interval_cases p <;> first | decide | exact (absurd hp (by decide))
  have hd' : p * 9699690 ∣ c.natAbs :=
    hcop.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hd) (Int.natCast_dvd.mp hm)
  have hl : 29*9699690 ≤ c.natAbs := (Nat.mul_le_mul_right _ h29).trans (Nat.le_of_dvd hpos hd')
  exact lt_of_lt_of_le (show 2^813 < (29*9699690 : ℕ)^29 by decide +kernel)
    ((Nat.pow_le_pow_left hl 29).trans (Nat.pow_le_pow_right hpos h29))

theorem height_cases (p : ℕ) (hp : p.Prime) (h29 : 29 ≤ p) (a b c : ℤ)
    (hlim : c.natAbs^p ≤ 2^813) (habc : a*b*c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2+b^3=c^p) : Pointwise p a b :=
  sieve_cases p hp (by omega) a b c
    (fun hu => (not_lt_of_ge hlim) (survivor_height hp h29 (right_ne_zero_of_mul habc) hu))
    habc cop he

theorem height734 (p : ℕ) (hp : p.Prime) (h29 : 29 ≤ p) (a b c : ℤ)
    (hlim : c.natAbs^p ≤ 2^734) (habc : a*b*c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2+b^3=c^p) : Pointwise p a b :=
  height_cases p hp h29 a b c (hlim.trans (by decide +kernel)) habc cop he

theorem signed {p x y z : ℕ} (hp : p.Prime) (h11 : 11 ≤ p)
    (e : x^2+y^3=z^p ∨ x^2+z^p=y^3 ∨ y^3+z^p=x^2) :
    ∃ v w : ℤ, v.natAbs = y ∧ w.natAbs = z ∧ (x:ℤ)^2 + v^3 = w^p := by
  have odd := hp.odd_of_ne_two (by omega : p ≠ 2)
  rcases e with h | h | h
  · exact ⟨y, z, rfl, rfl, by exact_mod_cast h⟩
  · refine ⟨-(y : ℤ), -(z : ℤ), Int.natAbs_neg _, Int.natAbs_neg _, ?_⟩
    have he : (x:ℤ)^2 + (z:ℤ)^p = (y:ℤ)^3 := by exact_mod_cast h
    rw [odd.neg_pow]
    linarith
  · refine ⟨-(y : ℤ), (z : ℤ), Int.natAbs_neg _, rfl, ?_⟩
    have he : (y:ℤ)^3 + (z:ℤ)^p = (x:ℤ)^2 := by exact_mod_cast h
    linarith

theorem cubeprime_pointwise {p x y z : ℕ} (hp : p.Prime) (h29 : 29 ≤ p)
    (hx : 1 < x) (hy : 1 < y) (hz : 1 < z) (hxy : x.Coprime y)
    (e : x^2+y^3=z^p ∨ x^2+z^p=y^3 ∨ y^3+z^p=x^2)
    (hlim : z^p ≤ 2^813) :
    ∃ b c : ℤ, b.natAbs = y ∧ c.natAbs = z ∧ (x:ℤ)^2+b^3=c^p ∧
      Pointwise p (x:ℤ) b := by
  obtain ⟨b,c,hb,hc,he⟩ := signed hp (by omega) e
  refine ⟨b,c,hb,hc,he,height_cases p hp h29 _ b c ?_ ?_ ?_ he⟩
  · rw [hc]
    exact hlim
  · exact mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)
  · rw [hb,Int.natAbs_natCast]
    exact hxy

end FNSHeight
end
