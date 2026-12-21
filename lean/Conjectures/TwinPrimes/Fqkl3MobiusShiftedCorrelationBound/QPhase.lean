import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.FiniteFieldModel

/- Adapted for prime-power fields from PrimeGap186Kloosterman2Correlation
   (BirchEuler), based on gfhdhytghd's
   FriedlanderIwaniec1985Tau3Ap58over115 at f4c721348ad9eaa771f94ca31ca511989fca50c4.
   The underlying Dwork theory is from yanshaokai's verified Kl3 formalization
   at 63445203fd0c05cb0e0198d20674c852ec5d0b94. Portions derive from
   Google DeepMind formal-papers, Apache-2.0.
   https://github.com/google-deepmind/formal-papers/tree/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/
open Function Dwork
open scoped Classical
noncomputable section
namespace Kl3Mill.Moments

theorem sum_phase_blocks {K X : Type*} [AddCommMonoid K] [Monoid K]
    (p d m : ℕ) (σ : X → X) (f : X → K) (hf : ∀ x, f (σ x) = f x ^ (p ^ d)) (x : X) :
    (∑ j ∈ Finset.range m, ∑ i ∈ Finset.range d, f (σ^[j] x) ^ (p ^ i)) =
      ∑ j ∈ Finset.range (d * m), f x ^ (p ^ j) := by
  have hit (j : ℕ) : f (σ^[j] x) = f x ^ (p ^ (d * j)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', hf, ih, Nat.mul_succ, pow_add, pow_mul (f x)]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add, hit]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => by rw [pow_add, pow_mul (f x)])

section Fiber

variable {A B C D : Type*}

structure FixedRange (i : A → B) (σ : B → B) : Prop where
  inj : Injective i
  fix : ∀ y, σ y = y ↔ ∃ x, i x = y

theorem FixedRange.prod {i : A → B} {j : C → D} {σ : B → B} {τ : D → D}
    (hi : FixedRange i σ) (hj : FixedRange j τ) :
    FixedRange (Prod.map i j) (Prod.map σ τ) where
  inj := fun x y h => Prod.ext (hi.inj (congr_arg Prod.fst h)) (hj.inj (congr_arg Prod.snd h))
  fix := by
    rintro ⟨x,y⟩
    simp only [Prod.map_apply, Prod.mk.injEq, hi.fix, hj.fix]
    exact ⟨fun ⟨⟨a, ha⟩,⟨b, hb⟩⟩ => ⟨(a,b),Prod.ext ha hb⟩,
      fun ⟨⟨a,b⟩,h⟩ => ⟨⟨a, congr_arg Prod.fst h⟩,⟨b, congr_arg Prod.snd h⟩⟩⟩

theorem FixedRange.sum {i : A → B} {j : C → D} {σ : B → B} {τ : D → D}
    (hi : FixedRange i σ) (hj : FixedRange j τ) :
    FixedRange (Sum.map i j) (Sum.map σ τ) where
  inj := by
    rintro (_ | _) (_ | _) h <;> simp_all [hi.inj.eq_iff, hj.inj.eq_iff]
  fix := by
    rintro (x|y)
    · simp only [Sum.map_inl, Sum.inl.injEq, hi.fix]
      refine ⟨fun ⟨a,ha⟩ => ⟨.inl a, congr_arg Sum.inl ha⟩, ?_⟩
      rintro ⟨a|b,h⟩
      · exact ⟨a, Sum.inl.inj h⟩
      · contradiction
    · simp only [Sum.map_inr, Sum.inr.injEq, hj.fix]
      refine ⟨fun ⟨b,hb⟩ => ⟨.inr b, congr_arg Sum.inr hb⟩, ?_⟩
      rintro ⟨a|b,h⟩
      · contradiction
      · exact ⟨b, Sum.inr.inj h⟩

theorem FixedRange.pi (T : Type*) {i : A → B} {σ : B → B}
    (hi : FixedRange i σ) :
    FixedRange (fun x : T → A => fun t => i (x t))
      (fun y : T → B => fun t => σ (y t)) where
  inj := fun _ _ h => funext fun t => hi.inj (congr_fun h t)
  fix y := by
    constructor
    · intro h
      choose f hf using fun t => (hi.fix (y t)).mp (congr_fun h t)
      exact ⟨f, funext hf⟩
    · rintro ⟨x,rfl⟩
      exact funext fun t => (hi.fix _).mpr ⟨x t,rfl⟩

end Fiber

section Map
variable {K L : Type*} [Field K] [Field L]

def uMap (i : K →+* L) := Units.map i.toMonoidHom

theorem FixedRange.units {i : K →+* L} {σ : L →+* L}
    (hi : FixedRange i σ) : FixedRange (uMap i) (uMap σ) where
  inj := fun _ _ h => Units.ext (hi.inj (congr_arg Units.val h))
  fix y := by
    rw [← Units.val_inj]
    change σ (y : L) = y ↔ _
    rw [hi.fix]
    constructor
    · rintro ⟨x,hx⟩
      have hx0 : x ≠ 0 := by
        intro e
        rw [e, map_zero] at hx
        exact y.ne_zero hx.symm
      exact ⟨Units.mk0 x hx0, Units.ext hx⟩
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,rfl⟩

end Map

variable {p d m : ℕ} [Fact p.Prime]

abbrev Bar (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)

theorem fixedField_range (p : ℕ) [Fact p.Prime] (hd : 1 ≤ d) (hm : 1 ≤ m) :
    FixedRange (FqSubfield p d m).subtype (iterateFrobenius (Bar p) p (d*m)) := by
  refine ⟨(FqSubfield p d m).subtype.injective, fun y => ?_⟩
  change y ^ (p ^ (d * m)) = y ↔ ∃ x : FqSubfield p d m, x.val = y
  rw [← mem_fqSubfield_of_pos hd hm]
  exact ⟨fun h => ⟨⟨y,h⟩,rfl⟩, fun ⟨x,h⟩ => h ▸ x.property⟩

def baseUnit (a : (FqSubfield p d 1)ˣ) : (Bar p)ˣ :=
  uMap (FqSubfield p d 1).subtype a

theorem base_fixed (hd : 1 ≤ d) (a : (FqSubfield p d 1)ˣ) :
    uMap (iterateFrobenius (Bar p) p d) (baseUnit a) = baseUnit a := by
  apply Units.ext
  have h := (mem_fqSubfield_of_pos hd le_rfl).mp (a : FqSubfield p d 1).2
  rw [mul_one] at h
  exact h


/-- Trace on a q-orbit of a phase equivariant for x ↦ x^q. -/
theorem phase_trace {X : Type*} (hd : 1 ≤ d) (hm : 1 ≤ m) (σ : X → X)
    (f : X → Bar p) (hf : ∀ x, f (σ x) = f x ^ (p^d))
    (x : X) (y : FqSubfield p d m) (h : f x = y.1) :
    (∑ j ∈ Finset.range m, ∑ i ∈ Finset.range d, f (σ^[j] x) ^ (p^i)) =
      algebraMap (ZMod p) (Bar p) (fqTrace p d m y) := by
  rw [sum_phase_blocks p d m σ f hf, h, algebraMap_fqTrace, max_eq_right hd, max_eq_right hm]

end Kl3Mill.Moments
end
