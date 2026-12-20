import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Ring.GeomSum

theorem Conjectures.Goldbach.Hpz54mDecode : (by
  classical
  exact
    ∀ (S : Finset ℕ) (n t : ℕ) (ω u : ℂ) (z : ℕ → ℂ),
      (∀ i ∈ S, 2*i+1 < n) → 0 < t → t < n →
      IsPrimitiveRoot ω n → ‖u‖ = 1 → u^n = Complex.I →
      (∀ j < n, (z j)^2 = u * ω^j) →
      let I := fun v : ℂ => ‖1 + ∑ i ∈ S, v^(2*i+1)‖^2
      let D : ℂ → ℝ := fun v : ℂ => ((I v - I (-v))/2)^2 - I v - I (-v) + 2
      (∑ j ∈ Finset.range n, Complex.ofReal (D (z j)) * star (((z j)^2)^t)).re =
        (n:ℝ) * ((S ×ˢ S).filter (fun p => (2*p.1+1)+(2*p.2+1) = 2*t)).card) := by
  classical
  intro S n t ω u z hs ht tn hw hu un hz I D
  have contrast : ∀ (S : Finset ℕ) (z : ℂ),
      let I := fun u : ℂ => ‖1 + ∑ i ∈ S, u^(2*i+1)‖^2
      let F := ∑ p ∈ S ×ˢ S, (z^2)^(p.1+p.2+1)
      (((((I z - I (-z))/2)^2 - I z - I (-z) + 2 : ℝ)) : ℂ) = F + star F := by
      intro S z I F
      let a := ∑ i ∈ S, z^(2*i+1)
      have e : (∑ i ∈ S, (-z)^(2*i+1)) = -a := by
        unfold a
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_succ,pow_mul,neg_sq,← pow_mul,pow_succ,mul_neg]
      have q : F = a*a := by
        unfold F a
        rw [Finset.sum_product,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [← pow_add, ← pow_mul]
        congr 1
        omega
      have norm (b : ℂ) : ((‖b‖^2 : ℝ) : ℂ) = b * star b := by
        rw [Complex.sq_norm,Complex.star_def,Complex.mul_conj]
      have plus : (I z : ℂ) = (1+a)*star (1+a) := norm _
      have neg : (I (-z) : ℂ) = (1+ -a)*star (1+ -a) := by
        unfold I
        rw [e,norm]
      rw [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_sub,Complex.ofReal_pow,
        Complex.ofReal_div,Complex.ofReal_sub,plus,neg,q]
      simp only [Complex.ofReal_ofNat,star_mul,star_add,star_one,star_neg]
      ring
  have twist : ∀ (n s t : ℕ) (ω u : ℂ), 0 < s → s < n → 0 < t → t < n →
      IsPrimitiveRoot ω n → ‖u‖ = 1 → u^n = Complex.I →
      let v := fun j : ℕ => u * ω^j
      (∑ j ∈ Finset.range n, ((v j)^s + star ((v j)^s)) * star ((v j)^t)).re =
        if s = t then (n:ℝ) else 0 := by
      intro n s t ω u hs sn ht tn hw hu un v
      have good (j k : ℕ) : v j ^ k * star (v j ^ k) = 1 := by
        have norm : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hw.pow_eq_one (by omega)
        rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
        simp [v,norm_pow,hu,norm]
      have van (k) (hk : 0 < k) (kn : k < 2*n) :
          (∑ j ∈ Finset.range n, (v j)^k).re = 0 := by
        have eq : (∑ j ∈ Finset.range n, (v j)^k) =
            u^k * ∑ j ∈ Finset.range n, (ω^k)^j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          unfold v
          rw [mul_pow,← pow_mul,← pow_mul,mul_comm j k]
        rw [eq]
        by_cases e : ω^k = 1
        · have d := (hw.pow_eq_one_iff_dvd k).mp e
          have le := Nat.le_of_dvd hk d
          have ke : k = n := by
            by_contra ne
            have := Nat.le_of_dvd (show 0 < k-n by omega) (Nat.dvd_sub d (dvd_refl n))
            omega
          rw [e,ke,un]
          simp
        · have z : (∑ j ∈ Finset.range n, (ω^k)^j) = 0 := by
            apply (mul_eq_zero.mp (show (∑ j ∈ Finset.range n, (ω^k)^j) * (ω^k-1) = 0 by
              rw [geom_sum_mul,← pow_mul,mul_comm k n,pow_mul,hw.pow_eq_one,one_pow,sub_self])).resolve_right
            exact sub_ne_zero.mpr e
          rw [z,mul_zero,Complex.zero_re]
      have first : (∑ j ∈ Finset.range n, (v j)^s * star ((v j)^t)).re =
          if s = t then (n:ℝ) else 0 := by
        rcases lt_trichotomy s t with h|h|h
        · rw [ite_eq_right h.ne]
          have e (j : ℕ) : v j^s * star (v j^t) = star (v j^(t-s)) := by
            conv_lhs => rhs; arg 1; rw [← Nat.sub_add_cancel h.le,pow_add]
            rw [star_mul,← mul_assoc,good,one_mul]
          simp only [e,← star_sum]
          rw [Complex.star_def,Complex.conj_re]
          exact van _ (by omega) (by omega)
        · subst s
          simp only [good]
          simp
        · rw [ite_eq_right h.ne']
          have e (j : ℕ) : v j^s * star (v j^t) = v j^(s-t) := by
            conv_lhs => lhs; rw [← Nat.sub_add_cancel h.le,pow_add]
            rw [mul_assoc,good,mul_one]
          simp only [e]
          exact van _ (by omega) (by omega)
      have e (j : ℕ) : star ((v j)^s) * star ((v j)^t) = star (v j^(s+t)) := by
        rw [add_comm,pow_add,star_mul]
      simp only [add_mul,e,Finset.sum_add_distrib,Complex.add_re,← star_sum]
      rw [first,Complex.star_def,Complex.conj_re,van _ (by omega) (by omega),add_zero]
  let v := fun j : ℕ => u * ω^j
  let f := fun (p : ℕ × ℕ) j => (v j)^(p.1+p.2+1)
  have e (j) (hj : j ∈ Finset.range n) :
      (D (z j) : ℂ) * star (((z j)^2)^t) =
        ∑ p ∈ S ×ˢ S, (f p j + star (f p j)) * star ((v j)^t) := by
    have eq : (D (z j) : ℂ) =
        (∑ p ∈ S ×ˢ S, ((z j)^2)^(p.1+p.2+1)) +
        star (∑ p ∈ S ×ˢ S, ((z j)^2)^(p.1+p.2+1)) := contrast S (z j)
    rw [eq,hz j (Finset.mem_range.mp hj),star_sum,← Finset.sum_add_distrib,Finset.sum_mul]
  rw [Finset.sum_congr rfl e, Finset.sum_comm,Complex.re_sum]
  have b (p : ℕ × ℕ) (m : p ∈ S ×ˢ S) :
      (∑ j ∈ Finset.range n, (f p j + star (f p j)) * star ((v j)^t)).re =
       if (2*p.1+1)+(2*p.2+1) = 2*t then (n:ℝ) else 0 := by
    obtain ⟨i,k⟩ := Finset.mem_product.mp m
    have := hs _ i
    have := hs _ k
    simp only [show (2*p.1+1)+(2*p.2+1) = 2*t ↔ p.1+p.2+1 = t by omega]
    exact twist n (p.1+p.2+1) t ω u (by omega) (by omega) ht tn hw hu un
  rw [Finset.sum_congr rfl b,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
