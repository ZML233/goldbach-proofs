import Mathlib
set_option maxHeartbeats 2000000 in

theorem Conjectures.Goldbach.FerrNextPrimitiveCorner : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let P := (Finset.univ : Finset (ZMod N)ˣ).filter (fun a : (ZMod N)ˣ => (a : ZMod N).val.Prime ∧ (-(a : ZMod N)).val.Prime)
    let X := (Finset.univ : Finset (DirichletCharacter ℂ N))
    let S := fun χ : DirichletCharacter ℂ N => ∑ a ∈ P, χ (a : ZMod N)
    (∀ t : ℕ → (ZMod N)ˣ, (∀ p ∈ N.primeFactors, (t p : ZMod N).val % (N/p) = 1 % (N/p)) → ∀ u : (ZMod N)ˣ, (∑ J ∈ N.primeFactors.powerset, (-1:ℤ)^J.card * (if u * (∏ p ∈ J, t p) ∈ P then 1 else 0)) ≠ 0 → ∃ χ ∈ X, χ.IsPrimitive ∧ χ (-1) = 1 ∧ S χ ≠ 0)) := by
  classical
  intro N inst hn he P X S
  have ort (a b : (ZMod N)ˣ) : (∑ χ : DirichletCharacter ℂ N, star (χ (a:ZMod N)) * χ (b:ZMod N)) = if a = b then (N.totient : ℂ) else 0 := by
    simpa only [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit, Units.val_inj] using DirichletCharacter.sum_char_inv_mul_char_eq ℂ a.isUnit (b:ZMod N)
  intro t ht u ne
  have imp (χ : DirichletCharacter ℂ N) (bad : ¬ χ.IsPrimitive) :
      ∃ p ∈ N.primeFactors, χ (t p:ZMod N) = 1 := by
    have d := χ.conductor_dvd_level
    obtain ⟨k,hk⟩ := d
    have hk1 : k ≠ 1 := by
      intro e; rw [e,mul_one] at hk; exact bad hk.symm
    obtain ⟨p,pr,hp⟩ := Nat.exists_prime_and_dvd hk1
    obtain ⟨r,hr⟩ := hp
    have eq : N = p*(χ.conductor*r) := hk.trans (by rw [hr];ring)
    have hm : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨pr,⟨_,eq⟩,NeZero.ne N⟩
    have hd : N/p = χ.conductor*r := by
      conv => lhs; rw [eq,Nat.mul_div_cancel_left _ pr.pos]
    have ft := DirichletCharacter.FactorsThrough.mono χ χ.factorsThrough_conductor (show χ.conductor ∣ N/p by rw [hd]; exact dvd_mul_right _ _) (Nat.div_dvd_of_dvd (show p ∣ N from ⟨_,eq⟩))
    refine ⟨p,hm,?_⟩
    have z := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (ht p hm)
    rw [Nat.cast_one] at z
    obtain ⟨_,ψ,hψ⟩ := ft
    rw [hψ,DirichletCharacter.changeLevel_eq_cast_of_dvd,ZMod.cast_eq_val,z,map_one]
  have evenχ (χ : DirichletCharacter ℂ N) (e : S χ ≠ 0) : χ (-1) = 1 := by
    apply mul_right_cancel₀ e
    rw [one_mul]
    unfold S
    rw [Finset.mul_sum]
    have neg (a : (ZMod N)ˣ) : -a ∈ P ↔ a ∈ P := by simp [P,and_comm]
    apply Finset.sum_bij (fun a _ => -a)
    · exact fun a ha => (neg a).mpr ha
    · exact fun _ _ _ _ h => neg_injective h
    · exact fun b hb => ⟨-b,(neg b).mpr hb,neg_neg _⟩
    · intro a _
      rw [← map_mul,Units.val_neg,neg_one_mul]
  have inv (v : (ZMod N)ˣ) :
      (∑ χ : DirichletCharacter ℂ N, star (χ (v:ZMod N))*S χ) =
      if v ∈ P then (N.totient:ℂ) else 0 := by
    unfold S
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [ort]
    simp
  by_contra bad
  let L := fun J : Finset ℕ => u * ∏ p ∈ J, t p
  have z : (∑ J ∈ N.primeFactors.powerset, (-1:ℂ)^J.card * (if L J ∈ P then (N.totient:ℂ) else 0)) = 0 := by
    simp_rw [← inv,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro χ _
    by_cases e : S χ = 0
    · simp [e]
    obtain ⟨p,hp,hχ⟩ := imp χ (fun h => bad ⟨χ,Finset.mem_univ _,h,evenχ χ e,e⟩)
    trans (star (χ (u:ZMod N))*S χ) * ∏ i ∈ N.primeFactors, (1 + (-1:ℂ)*star (χ (t i:ZMod N)))
    · rw [Finset.prod_one_add,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro J _
      simp only [L,Units.val_mul,Units.coe_prod,map_mul,map_prod,star_mul,star_prod,Finset.prod_mul_distrib,Finset.prod_const]
      ring
    · rw [Finset.prod_eq_zero hp (by rw [hχ,star_one];norm_num),mul_zero]
  have nc : ((∑ J ∈ N.primeFactors.powerset, (-1:ℤ)^J.card * (if L J ∈ P then 1 else 0) : ℤ):ℂ) ≠ 0 :=
    by exact_mod_cast (show (∑ J ∈ N.primeFactors.powerset, (-1:ℤ)^J.card * (if L J ∈ P then 1 else 0)) ≠ 0 from ne)
  apply mul_ne_zero nc (show (N.totient:ℂ) ≠ 0 by exact_mod_cast (Nat.totient_pos.mpr (show 0<N by omega)).ne')
  simp only [Int.cast_sum,Finset.sum_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_ite,Int.cast_zero]
  simpa only [mul_assoc,ite_mul,one_mul,zero_mul] using z
