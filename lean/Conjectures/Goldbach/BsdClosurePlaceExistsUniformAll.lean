import Mathlib
import Conjectures.Goldbach.BsdClosurePlacePadFrobUnique
import Conjectures.Bsd.ClosureSeedPlace

/- BSD closure, Goldbach. Statement from OpenAI math family 386,
   OAI/NumberTheory/RankCircuits/Place/Uniformizer.lean, revision
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/

open Conjectures.Bsd.SeedPlace NumberField
namespace PatchPrimes

theorem patch {R ι : Type*} [CommRing R] [Finite ι] (P : ι → Ideal R)
    (hp : ∀ i, (P i).IsMaximal) (hinj : Function.Injective P) (n : ι → ℕ)
    (a : ι → R) : ∃ x : R, ∀ i, x - a i ∈ P i ^ n i := by
  classical
  let I := fun i => P i ^ n i
  have hc : Pairwise (Function.onFun IsCoprime I) := by
    intro i j hij
    exact (Ideal.isCoprime_of_isMaximal (hinj.ne hij)).pow
  obtain ⟨y,hy⟩ := (Ideal.quotientInfRingEquivPiQuotient I hc).surjective
    (fun i => Ideal.Quotient.mk (I i) (a i))
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨x,fun i => Ideal.Quotient.eq.mp (congrFun hy i)⟩

end PatchPrimes

open Conjectures.Bsd.SeedPlace NumberField
namespace PatchPrimes
variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}

theorem small (v : FinEmb K p) (n : ℕ) {x : 𝓞 K} (h : x ∈ padCenter v ^ n) :
    ‖v x‖ ≤ padRadius K p ^ n := by
  induction n generalizing x with
  | zero => simpa using finEmb_norm_le_one v x
  | succ n ih =>
    rw [pow_succ] at h
    refine Submodule.mul_induction_on (C := fun z : 𝓞 K => ‖v z‖ ≤ padRadius K p ^ (n+1))
      h ?_ ?_
    · intro a ha b hb
      change ‖v ((a:K) * b)‖ ≤ _
      rw [map_mul, norm_mul, pow_succ]
      exact mul_le_mul (ih ha) (le_padRadius_int v b hb) (norm_nonneg _) (pow_nonneg padRadius_pos.le _)
    · intro a b ha hb
      change ‖v ((a:K) + b)‖ ≤ _
      rw [map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)

end PatchPrimes

open Conjectures.Bsd.SeedPlace NumberField
namespace PatchPrimes
variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}

lemma same {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    {x y : E} (h : ‖x-y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  apply le_antisymm
  · simpa only [sub_add_cancel, max_eq_right h.le] using
      IsUltrametricDist.norm_add_le_max (x-y) y
  · have h' := IsUltrametricDist.norm_add_le_max (y-x) x
    rw [sub_add_cancel, norm_sub_rev y x] at h'
    exact (le_max_iff.mp h').resolve_left h.not_ge

end PatchPrimes

open Conjectures.Bsd.SeedPlace NumberField
namespace PatchPrimes
variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}

/-- Prescribe independent nonnegative valuations at all the primes over p.
    The exponent is indexed by the center, so conjugate labels of one place agree. -/
theorem prescribe (p : Nat.Primes) (n : Ideal (𝓞 K) → ℕ) :
    ∃ x : 𝓞 K, ∀ v : FinEmb K p, ‖v x‖ = padRadius K p ^ n (padCenter v) := by
  classical
  let S := Set.range (padCenter (K := K) (p := p))
  have hs : ∀ j : S, ∃ v : FinEmb K p, padCenter v = j.val := fun j => j.property
  choose w hw using hs
  have hm : ∀ j : S, j.val.IsMaximal := by
    intro j
    rw [← hw j]
    infer_instance
  choose a ha using (fun j => exists_uniform_int (w j))
  obtain ⟨x,hx⟩ := patch (fun j : S => j.val) hm Subtype.val_injective
    (fun j => n j.val + 1) (fun j => a j ^ n j.val)
  refine ⟨x,fun v => ?_⟩
  let j : S := ⟨padCenter v, v, rfl⟩
  have hv : padAV (w j) = padAV v := padCenter_eq.mp (hw j)
  have hr : ‖v (a j)‖ = padRadius K p := by
    change padAV v _ = _
    rw [← hv]
    exact ha j
  let m := n (padCenter v)
  have ht : ‖v ((a j : K) ^ m)‖ = padRadius K p ^ m := by rw [map_pow, norm_pow, hr]
  refine (same (y := v ((a j : K) ^ m)) ?_).trans ht
  have hb := small v (m+1) (x := x - a j ^ m) (hx j)
  change ‖v ((x : K) - (a j : K) ^ m)‖ ≤ _ at hb
  rw [map_sub, pow_succ] at hb
  rw [ht]
  exact lt_of_le_of_lt hb (mul_lt_of_lt_one_right (pow_pos padRadius_pos _) padRadius_lt)

end PatchPrimes


theorem Conjectures.Goldbach.BsdClosurePlaceExistsUniformAll : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] (p : Nat.Primes), ∃ x : NumberField.RingOfIntegers K, ∀ v : Conjectures.Bsd.SeedPlace.FinEmb K p, ‖v x‖ = Real.exp (-Real.log (p.val : ℝ) / (((Ideal.span {(p.val : ℤ)} : Ideal ℤ).ramificationIdxIn (NumberField.RingOfIntegers K) : ℕ) : ℝ))) := by
  intro K _ _ _ p
  obtain ⟨x,h⟩ := PatchPrimes.prescribe (K := K) p (fun _ => 1)
  exact ⟨x,fun v => (h v).trans (pow_one _)⟩
