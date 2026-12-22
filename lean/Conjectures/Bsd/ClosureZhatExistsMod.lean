import Mathlib

theorem Conjectures.Bsd.ClosureZhatExistsMod : (by classical exact ∀ (m : ℕ) (h : m ≠ 0), let ZHat := ∀ p : Nat.Primes, @PadicInt p.val ⟨p.2⟩; ∃ f : ZHat →+* ZMod m, ∀ x : ZHat, f x = 0 → (m : ZHat) ∣ x) := by
  intro m
  induction m using Nat.recOnPrimeCoprime with
  | zero => intro h; exact (h rfl).elim
  | prime_pow p n hp =>
    intro _ ZHat
    letI : Fact p.Prime := ⟨hp⟩
    let pi : ZHat →+* PadicInt p := Pi.evalRingHom (fun q : Nat.Primes =>
      @PadicInt q.val ⟨q.2⟩) ⟨p,hp⟩
    refine ⟨(PadicInt.toZModPow n).comp pi,?_⟩
    intro x hx
    have h : pi x ∈ RingHom.ker (PadicInt.toZModPow n) := hx
    rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at h
    have hdiv (q : Nat.Primes) : ((↑(p^n : ℕ) : ZHat) q) ∣ x q := by
      rw [Pi.natCast_apply,Nat.cast_pow]
      by_cases e : q = ⟨p,hp⟩
      · subst q; exact h
      haveI : Fact (Nat.Prime q.val) := ⟨q.2⟩
      have co := (Nat.coprime_primes q.2 hp).mpr (fun h => e (Subtype.ext h))
      exact ((PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr co)).pow n).dvd
    choose y hy using hdiv
    exact ⟨y,funext hy⟩
  | coprime a b ha hb hab ia ib =>
    intro _ ZHat
    obtain ⟨fa,fa0⟩ := ia (by omega)
    obtain ⟨fb,fb0⟩ := ib (by omega)
    let e := ZMod.chineseRemainder hab
    refine ⟨e.symm.toRingHom.comp (fa.prod fb),?_⟩
    intro x hx
    have H : (fa x,fb x) = 0 := e.symm.injective (hx.trans (map_zero e.symm).symm)
    have co : IsCoprime (a : ZHat) (b : ZHat) := by
      simpa using hab.isCoprime.map (Int.castRingHom ZHat)
    rw [Nat.cast_mul]
    exact co.mul_dvd (fa0 x (congrArg Prod.fst H)) (fb0 x (congrArg Prod.snd H))
