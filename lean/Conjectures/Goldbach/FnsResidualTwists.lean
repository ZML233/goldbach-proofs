import Mathlib
import Conjectures.Goldbach.FcxSquareLarge.Builtn
import Conjectures.Goldbach.FcxSquareSum.Builtp
import Conjectures.Goldbach.FcxSquareSum.PositiveApply
import Conjectures.Goldbach.FctBalanced.BConjecture
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Quadratic
import Conjectures.Goldbach.FcxBelow.Proof
import Conjectures.Goldbach.FcxBelow.Cert23ff
import Conjectures.Goldbach.FcxBelow.Cert23ft
import Conjectures.Goldbach.FcxBelow.Cert23tf

/-
SPDX-License-Identifier: Apache-2.0
Adapts the bound in quietsmile's FctCubeprime and uses FcxBelow certificates from
goldbach-proofs. The unit case uses the Beal proof adapted from OpenAI/math
and the quadratic classification of Yao Xu from the Tijdeman formalization.
For the remaining two signs of a the twist is isomorphic by equality to entry 5.
-/

namespace ResidualCubes

open Conjectures.Goldbach Fcx

private theorem cubicBound {p : ℕ} (hp : 11 ≤ p) (hp' : p.Prime ∨ p = 25)
    (x y z : ℕ) (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (hxy : x.Coprime y) (hxz : x.Coprime z) (hyz : y.Coprime z)
    (he : x^2+y^3=z^p ∨ x^2+z^p=y^3 ∨ y^3+z^p=x^2) :
    max (x^2) (max (y^3) (z^p)) ≤ 902576261010649 := by
  have hAll := PositiveGrid.Verify.clear_all PositiveGrid.Verify.pdone PositiveGrid.Verify.pzero
  rcases he with h|h|h
  · have hu := PositiveGrid.power hAll hp hp' hx hy hz hxy hxz hyz h
    omega
  · have hu : y^3 ≤ 902576261010649 :=
      EndGrid.close LargeProfile.Extended.pos_table
        (HighGrid.Verify.clear_all HighGrid.Verify.ndone HighGrid.Verify.nzero)
        (EndGrid.Verify.clear_all EndGrid.Verify.ndone EndGrid.Verify.nzero)
        hp hp' hx hy hz hxy hxz hyz h (by omega) le_rfl (by omega)
    omega
  have hu := PositiveGrid.sum hAll hp hp' hx hy hz hxy hxz hyz h
  omega


private theorem unitSolution : ∀ u v i j : ℕ, 2 ≤ u → 2 ≤ v → 2 ≤ i → 2 ≤ j → u^i = v^j + 1 →
    u = 3 ∧ v = 2 ∧ i = 2 ∧ j = 3 := by
  intro u v i j hu hv hi hj he
  obtain ⟨p,hp,r,hr⟩ := Nat.exists_prime_and_dvd (by omega : i ≠ 1)
  obtain ⟨q,hq,s,hs⟩ := Nat.exists_prime_and_dvd (by omega : j ≠ 1)
  have hr0 : r ≠ 0 := by intro h; rw [h,mul_zero] at hr; omega
  have hs0 : s ≠ 0 := by intro h; rw [h,mul_zero] at hs; omega
  have huu : 1 < u^r := Nat.one_lt_pow hr0 hu
  have hvv : 1 < v^s := Nat.one_lt_pow hs0 hv
  rw [hr,hs,mul_comm p,mul_comm q,pow_mul,pow_mul] at he
  have ht : p = 2 ∨ q = 2 := by
    by_contra! h
    obtain ⟨d,hd,hd1,_⟩ := OAI.NumberTheory.Beal.imbalanced_beal 1 (v^s) (u^r) 3 q p
      (by decide) (by omega) (by omega) (by decide)
      (by have := hq.two_le; omega) (by have := hp.two_le; omega)
      (by rw [one_pow,add_comm]; exact he.symm)
    exact hd.ne_one (Nat.eq_one_of_dvd_one hd1)
  have hz : ((u^r : ℕ) : ℤ)^p = ((v^s : ℕ) : ℤ)^q + 1 := by exact_mod_cast he
  obtain ⟨hp2,hq3,hx,hy⟩ :=
    TijdemanReduction.prime_quadratic_classification p q hp hq ht (u^r : ℕ) (v^s : ℕ)
      (by exact_mod_cast huu) (by exact_mod_cast hvv) hz
  have hr1 : r = 1 := by
    by_contra h
    have h4 := (Nat.pow_le_pow_left hu 2).trans (Nat.pow_le_pow_right (by omega) (show 2 ≤ r by omega))
    omega
  have hs1 : s = 1 := by
    by_contra h
    have h4 := (Nat.pow_le_pow_left hv 2).trans (Nat.pow_le_pow_right (by omega) (show 2 ≤ s by omega))
    omega
  rw [hr1,pow_one] at hx
  rw [hs1,pow_one] at hy
  rw [hr1,mul_one] at hr
  rw [hs1,mul_one] at hs
  omega

private theorem consecutive {u v i j : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (he : u^i = v^j + 1) :
    u = 3 ∧ v = 2 ∧ i = 2 ∧ j = 3 := by
  have hvp : 0 < v^j := Nat.pow_pos hv
  have hu2 : 2 ≤ u := by
    by_contra h
    rw [show u = 1 by omega,one_pow] at he
    omega
  have hv2 : 2 ≤ v := by
    by_contra h
    rw [show v = 1 by omega,one_pow] at he
    have h4 := (Nat.pow_le_pow_left hu2 2).trans (Nat.pow_le_pow_right hu hi)
    omega
  exact unitSolution u v i j hu2 hv2 hi hj he

private theorem unitCase {x y z p : ℕ} (h11 : 11 ≤ p)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (eq : x^2 + y^3 = z^p ∨ x^2 + z^p = y^3 ∨ y^3 + z^p = x^2)
    (unit : x = 1 ∨ y = 1 ∨ z = 1) : x = 3 ∧ y = 2 ∧ z = 1 := by
  have hX : 0 < x^2 := Nat.pow_pos hx
  have hY : 0 < y^3 := Nat.pow_pos hy
  have hZ : 0 < z^p := Nat.pow_pos hz
  have hp : 2 ≤ p := by omega
  rcases unit with h|h|h
  · rw [h,one_pow] at eq
    rcases eq with eq|eq|eq
    · have := consecutive hz hy hp (by decide : 2 ≤ 3) (by omega)
      omega
    · have := consecutive hy hz (by decide : 2 ≤ 3) hp (by omega)
      omega
    · omega
  · rw [h,one_pow] at eq
    rcases eq with eq|eq|eq
    · have := consecutive hz hx hp (by decide : 2 ≤ 2) (by omega)
      omega
    · omega
    · have := consecutive hx hz (by decide : 2 ≤ 2) hp (by omega)
      omega
  rw [h,one_pow] at eq
  rcases eq with eq|eq|eq
  · omega
  · have := consecutive hy hx (by decide : 2 ≤ 3) (by decide : 2 ≤ 2) (by omega)
    omega
  · have := consecutive hx hy (by decide : 2 ≤ 2) (by decide : 2 ≤ 3) (by omega)
    omega

private def absent (n : ℕ) : Bool :=
  decide (∀ t ∈ table, n ≠ t.1 ∧ n ≠ t.2.1 ∧ n ≠ t.2.2)

private theorem noLargePower : (pool 11).all (fun n => decide (n = 1) || absent n) = true := by
  decide +kernel

private theorem notListed {a b c n : ℕ} (hn : absent n = true)
    (h : n = a ∨ n = b ∨ n = c) : good a b c = false := by
  rw [good,decide_eq_false_iff_not]
  intro hm
  unfold absent at hn
  have hv := of_decide_eq_true hn (min a b,max a b,c) hm
  dsimp at hv
  rcases le_total a b with k|k
  · rw [min_eq_left k,max_eq_right k] at hv
    omega
  · rw [min_eq_right k,max_eq_left k] at hv
    omega

private theorem positive {x y z p : ℕ} (hpr : p.Prime) (h11 : 11 ≤ p)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (cop : x.Coprime y)
    (eq : x^2 + y^3 = z^p ∨ x^2 + z^p = y^3 ∨ y^3 + z^p = x^2) :
    x = 3 ∧ y = 2 ∧ z = 1 := by
  by_cases unit : x = 1 ∨ y = 1 ∨ z = 1
  · exact unitCase h11 hx hy hz eq unit
  have hx' : 1 < x := by omega
  have hy' : 1 < y := by omega
  have hz' : 1 < z := by omega
  have cp : (x^2).Coprime (y^3) := (cop.pow_left _).pow_right _
  have both : (x^2).Coprime (z^p) ∧ (y^3).Coprime (z^p) := by
    rcases eq with e|e|e
    · rw [← e, Nat.coprime_self_add_right, Nat.coprime_add_self_right]
      exact ⟨cp,cp.symm⟩
    · rw [← e, Nat.coprime_add_self_left]
      rw [← e,Nat.coprime_self_add_right] at cp
      exact ⟨cp,cp⟩
    · rw [← e, Nat.coprime_add_self_left]
      have cp' := cp.symm
      rw [← e,Nat.coprime_self_add_right] at cp'
      exact ⟨cp',cp'⟩
  have bound : max (x^2) (max (y^3) (z^p)) ≤ B :=
    cubicBound h11 (.inl hpr) x y z hx' hy' hz' cop
      ((Nat.coprime_pow_left_iff (by decide : 0 < 2) _ _).mp
        ((Nat.coprime_pow_right_iff (by omega : 0 < p) _ _).mp both.1))
      ((Nat.coprime_pow_left_iff (by decide : 0 < 3) _ _).mp
        ((Nat.coprime_pow_right_iff (by omega : 0 < p) _ _).mp both.2)) eq
  have by3 : y^3 ≤ B := by omega
  have bzp : z^p ≤ B := by omega
  have hv := List.all_eq_true.mp noLargePower _ (pool_mem hz h11 (by decide) bzp)
  have hn : z^p ≠ 1 := (Nat.one_lt_pow (by omega : p ≠ 0) hz').ne'
  have absentZ : absent (z^p) = true := by simpa only [Bool.or_eq_true, decide_eq_true_eq, hn, false_or] using hv
  have badCase : bad (x^2) (y^3) (z^p) := by
    rcases eq with e|e|e
    · exact .inr (.inr ⟨e.symm,notListed absentZ (.inr (.inr rfl))⟩)
    · exact .inr (.inl ⟨e.symm,notListed absentZ (.inr (.inl rfl))⟩)
    · exact .inl ⟨e.symm,notListed absentZ (.inr (.inl rfl))⟩
  obtain ⟨i,hi,hval⟩ := yval_mem hy (by decide : 3 ≤ 3) by3
  exfalso
  exact run_no hi (pool_mem hz (by omega : 7 ≤ p) (by decide) bzp) (by rw [hval]; exact both.2)
    (Nat.pow_pos hx) (by rw [hval]; exact Nat.pow_pos hy) (Nat.pow_pos hz) Cert23ff Cert23tf
    Cert23ft (by rwa [hval])

private theorem signs (p : ℕ) (hpr : p.Prime) (h11 : 11 ≤ p) (a b c : ℤ)
    (h0 : a*b*c ≠ 0) (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2 + b^3 = c^p) :
    (a = 3 ∨ a = -3) ∧ b = -2 := by
  have ha : 0 < a.natAbs := Int.natAbs_pos.mpr (by intro h; simp [h] at h0)
  have hb : 0 < b.natAbs := Int.natAbs_pos.mpr (by intro h; simp [h] at h0)
  have hc : 0 < c.natAbs := Int.natAbs_pos.mpr (by intro h; simp [h] at h0)
  have h2 : a^2 = (↑(a.natAbs^2) : ℤ) := by
    rw [← Int.natAbs_pow, Int.natAbs_of_nonneg (sq_nonneg a)]
  have h3 := Int.natAbs_eq (b^3)
  have hp := Int.natAbs_eq (c^p)
  rw [Int.natAbs_pow] at h3 hp
  have hp' : 0 < c.natAbs^p := pow_pos hc _
  have h3' : 0 < b.natAbs^3 := pow_pos hb _
  have he' : a.natAbs^2 + b.natAbs^3 = c.natAbs^p ∨
      a.natAbs^2 + c.natAbs^p = b.natAbs^3 ∨
      b.natAbs^3 + c.natAbs^p = a.natAbs^2 := by omega

  obtain ⟨ha3,hb2,hc1⟩ := positive hpr h11 ha hb hc cop he'
  refine ⟨Int.natAbs_eq_iff.mp ha3,?_⟩
  rw [hc1,one_pow] at hp
  rw [ha3] at h2
  have hn : b^3 < 0 := by omega
  rcases Int.natAbs_eq_iff.mp hb2 with h|h
  · rw [h] at hn
    norm_num at hn
  · exact h

end ResidualCubes

theorem Conjectures.Goldbach.FnsResidualTwists : (by
  classical
  exact
    ∀ p : ℕ, p.Prime → 11 ≤ p → ∀ a b c : ℤ,
    a*b*c ≠ 0 → Nat.Coprime a.natAbs b.natAbs → a^2 + b^3 = c^p →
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
    let F : Fin 7 → WeierstrassCurve ℚ :=
      ![⟨0,0,1,0,-7⟩,⟨0,0,0,189,702⟩,⟨0,1,0,-2,0⟩,⟨0,0,0,3,0⟩,
        ⟨0,0,0,-3,6⟩,⟨0,0,0,-24,48⟩,⟨0,0,0,24,-16⟩]
    let fits (d : ℤ) (i : Fin 7) : Prop :=
      d ∣ 6 ∧ ∃ u : T (E d) →+ T (F i), Function.Bijective u ∧
        ∀ g P, u (act (E d) g P) = act (F i) g (u P)
    (∀ P : T (E 1), P ≠ 0 → ¬ ∀ g : K ≃ₐ[ℚ] K, ∃ m : ℤ, act (E 1) g P = m • P) →
    ∃ d i, fits d i) := by
  intro p hpr h11 a b c h0 cop he K T act E F fits _
  obtain ⟨ha,hb⟩ := ResidualCubes.signs p hpr h11 a b c h0 cop he
  have hd : ∃ d : ℤ, d ∣ 6 ∧ 3*((d:ℚ)^2*(b:ℚ)) = -24 ∧ -2*((d:ℚ)^3*(a:ℚ)) = 48 := by
    rcases ha with ha|ha
    · exact ⟨-2,by decide,by norm_num [hb],by norm_num [ha]⟩
    · exact ⟨2,by decide,by norm_num [hb],by norm_num [ha]⟩
  obtain ⟨d,hd,hA,hB⟩ := hd
  have hw : E d = F 5 := by
    change (⟨0,0,0,3*((d:ℚ)^2*(b:ℚ)),-2*((d:ℚ)^3*(a:ℚ))⟩ : WeierstrassCurve ℚ) =
      ⟨0,0,0,-24,48⟩
    rw [hA,hB]
  have same (W W' : WeierstrassCurve ℚ) (h : W = W') :
      ∃ u : T W →+ T W', Function.Bijective u ∧ ∀ g P, u (act W g P) = act W' g (u P) := by
    subst W'
    exact ⟨AddMonoidHom.id _,Function.bijective_id,fun _ _ => rfl⟩
  exact ⟨d,5,hd,same _ _ hw⟩

