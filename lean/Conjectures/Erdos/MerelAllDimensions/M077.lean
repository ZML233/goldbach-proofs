import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M055
import Conjectures.Erdos.MerelAllDimensions.M076

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Lie.Automorphism.ElementaryGroup
alias Up0465_smul_pow := smul_pow
section
open Matrix
noncomputable section
theorem Submodule.map_mulVecLin_eq_self_of_mapsTo {n : ℕ} {K : Type} [Field K] {g : GL (Fin n) K}
    {W : Submodule K (Fin n → K)} (maps : ∀ y ∈ W, g.1 *ᵥ y ∈ W) : W.map g.1.mulVecLin = W :=
  Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 maps)
    (W.equivMapOfInjective g.1.mulVecLin (mulVec_injective_of_isUnit g.isUnit)).finrank_eq.symm
namespace Polynomial
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {a b : A} {n : ℕ}
variable (R n) in
def truncatedExp : R[X] := ∑ k ∈ .range n, Ring.inverse (k.factorial : R) • X ^ k
theorem aeval_truncatedExp :
    aeval a (truncatedExp R n) = ∑ k ∈ .range n, Ring.inverse (k.factorial : R) • a ^ k := by
  simp [truncatedExp]
open Finset in
theorem aeval_add_truncatedExp (unit : IsUnit ((2 * n).factorial : R)) (commute : Commute a b)
    (ha : a ^ n = 0) (hb : b ^ n = 0) : aeval (a + b) (truncatedExp R (2 * n)) =
      aeval a (truncatedExp R (2 * n)) * aeval b (truncatedExp R (2 * n)) := by
  let G (i j : ℕ) :=
    (Ring.inverse (i.factorial : R) * Ring.inverse (j.factorial : R)) • (a ^ i * b ^ j)
  calc _ = ∑ k ∈ range (2 * n), ∑ p ∈ HasAntidiagonal.antidiagonal k, G p.1 p.2 := by
        simp only [aeval_truncatedExp, commute.add_pow', smul_sum]
        refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
        have unit_k := unit.natCast_factorial_of_le (mem_range.1 hk).le
        rw [← Nat.cast_smul_eq_nsmul R, smul_smul, Nat.castChoose_eq unit_k hp, mul_assoc,
          Ring.inverse_mul_cancel_left _ _ unit_k]
    _ = _ := by
        simp only [Nat.sum_antidiagonal_eq_sum_range_succ G, sum_range_diag_flip,
          aeval_truncatedExp, sum_mul_sum, smul_mul_smul_comm]
        refine sum_congr rfl fun i _ ↦ sum_subset (by simp) fun j _ _ ↦ ?_
        obtain large | large : n ≤ i ∨ n ≤ j := by grind
        · simp [G, pow_eq_zero_of_le large ha]
        · simp [G, pow_eq_zero_of_le large hb]
theorem aeval_truncatedExp_mul_neg (unit : IsUnit ((2 * n).factorial : R)) (ha : a ^ n = 0) :
    aeval a (truncatedExp R (2 * n)) * aeval (-a) (truncatedExp R (2 * n)) = 1 := by
  rw [← aeval_add_truncatedExp unit (.neg_right rfl) ha (by simp [neg_pow a, ha]), add_neg_cancel]
  cases n with
  | zero => simpa [truncatedExp] using ha.symm
  | succ n => simp [truncatedExp, mul_add, Finset.sum_range_succ']
end Polynomial
open Polynomial
namespace LieLattice
variable {n m : ℕ} (L : LieLattice n) {R S K : Type} [CommRing R] [CommRing S] [Field K]
open Classical in
def expAdUnit (y : Fin n → R) : GL (Fin n) R :=
  if good : IsUnit ((2 * n).factorial : R) ∧ L.ad R y ^ n = 0 then
    (IsUnit.of_mul_eq_one _ (aeval_truncatedExp_mul_neg good.1 good.2)).unit
  else 1
def elementaryGroup (V : Submodule R (Fin n → R)) : Subgroup (GL (Fin n) R) :=
  Subgroup.closure (L.expAdUnit '' V)
variable {L} {L' : LieLattice m}
section Ring
variable {x y h : Fin n → R} {g : GL (Fin n) R} {V W : Submodule R (Fin n → R)}
theorem ad_mulVec_pow_eq_zero_iff (hg : g ∈ L.autGroup R) {k : ℕ} :
    L.ad R (g.1 *ᵥ y) ^ k = 0 ↔ L.ad R y ^ k = 0 := by
  simp [IsHom.ad_mulVec_eq_conj y hg g.mul_inv, Units.conj_pow, -coe_units_inv]
theorem isNilpotent_ad_mulVec_iff (hg : g ∈ L.autGroup R) :
    IsNilpotent (L.ad R (g.1 *ᵥ y)) ↔ IsNilpotent (L.ad R y) :=
  exists_congr fun _ ↦ ad_mulVec_pow_eq_zero_iff hg
variable (y) in
theorem expAdUnit_eq_one_or :
    L.expAdUnit y = 1 ∨ IsUnit ((2 * n).factorial : R) ∧ L.ad R y ^ n = 0 :=
  or_iff_not_imp_right.2 fun bad ↦ by simp only [expAdUnit, bad, dite_false]
section Series
variable (unit : IsUnit ((2 * n).factorial : R)) (nilpotent : L.ad R y ^ n = 0)
include unit nilpotent
theorem val_expAdUnit (N := 2 * n) (le : 2 * n ≤ N := by omega) :
    (L.expAdUnit y).1 = aeval (L.ad R y) (truncatedExp R N) := by
  simp only [expAdUnit, unit, nilpotent, and_self, dite_true, IsUnit.unit_spec, aeval_truncatedExp]
  refine Finset.sum_subset (Finset.range_mono le) fun k _ large ↦ ?_
  rw [pow_eq_zero_of_le (by grind) nilpotent, smul_zero]
theorem expAdUnit_mulVec_sub_sum_mem (m : ℕ) (stable : y ∈ W.normalizer)
    (mem : L.ad R y ^ m *ᵥ x ∈ W) : (L.expAdUnit y).1 *ᵥ x -
      ∑ k ∈ .range m, Ring.inverse (k.factorial : R) • L.ad R y ^ k *ᵥ x ∈ W := by
  have tail (k : ℕ) : L.ad R y ^ (m + k) *ᵥ x ∈ W := by
    rw [add_comm, pow_add, ← mulVec_mulVec]
    exact mulVec_mem_of_mem_adjoin_singleton
      (pow_mem (Algebra.self_mem_adjoin_singleton R _) k) stable _ mem
  rw [val_expAdUnit unit nilpotent (m + 2 * n), aeval_truncatedExp, Finset.sum_range_add]
  simpa [add_mulVec, sum_mulVec, smul_mulVec] using sum_mem fun k _ ↦ W.smul_mem _ (tail k)
theorem expAdUnit_mulVec_of_cube (zero : ⁅y, ⁅y, ⁅y, x⁆⁆⁆ = 0) :
    (L.expAdUnit y).1 *ᵥ x = x + ⁅y, x⁆ + Ring.inverse (2 : R) • ⁅y, ⁅y, x⁆⁆ := by
  simpa [sub_eq_zero, Finset.sum_range_succ, pow_succ, ← mulVec_mulVec, zero,
    Submodule.mem_transporter] using expAdUnit_mulVec_sub_sum_mem (W := ⊥) (x := x) unit nilpotent 3
theorem map_expAdUnit_of_pow_eq_zero (f : R →+* S) :
    (L.expAdUnit y).map f = L.expAdUnit (f ∘ y) := by
  have image : L.ad S (f ∘ y) ^ n = 0 := by simp [← L.map_ad, ← Matrix.map_pow, nilpotent]
  have series : (truncatedExp R (2 * n)).map f = truncatedExp S (2 * n) :=
    (Polynomial.map_sum ..).trans <| Finset.sum_congr rfl fun k hk ↦ by
      simp [(unit.natCast_factorial_of_le (Finset.mem_range.1 hk).le).map_ringInverse]
  rw [Units.ext_iff, GeneralLinearGroup.val_map_apply, val_expAdUnit unit nilpotent,
    val_expAdUnit (by simpa using unit.map f) image, Matrix.map_aeval, map_ad, series]
omit nilpotent in
theorem expAdUnit_add (hx : L.ad R x ^ n = 0) (hy : L.ad R y ^ n = 0)
    (hxy : L.ad R (x + y) ^ n = 0) (commute : ⁅x, y⁆ = 0) :
    L.expAdUnit (x + y) = L.expAdUnit x * L.expAdUnit y := by
  rw [Units.ext_iff, Units.val_mul, val_expAdUnit unit hx, val_expAdUnit unit hy,
    val_expAdUnit unit hxy, map_add,
    aeval_add_truncatedExp unit (commute_ad_of_lie_eq_zero commute) hx hy]
theorem expAdUnit_add_smul (s t : R) :
    L.expAdUnit ((s + t) • y) = L.expAdUnit (s • y) * L.expAdUnit (t • y) := by
  have zero (t : R) : L.ad R (t • y) ^ n = 0 := by
    rw [map_smul, Up0465_smul_pow, nilpotent, smul_zero]
  rw [add_smul, expAdUnit_add unit (zero s) (zero t) (by rw [← add_smul, zero]) (by simp)]
end Series
theorem expAdUnit_mulVec_sub_mem (stable : y ∈ W.normalizer) (mem : ⁅y, x⁆ ∈ W) :
    (L.expAdUnit y).1 *ᵥ x - x ∈ W := by
  obtain one | ⟨unit, nilpotent⟩ := L.expAdUnit_eq_one_or y
  · simp [one]
  · simpa using expAdUnit_mulVec_sub_sum_mem unit nilpotent 1 stable (by simpa)
theorem expAdUnit_mulVec_eq_self_of_lie_eq_zero (commute : ⁅y, x⁆ = 0) :
    (L.expAdUnit y).1 *ᵥ x = x :=
  sub_eq_zero.1 (expAdUnit_mulVec_sub_mem (W := ⊥) (by simp [Submodule.mem_transporter]) commute)
@[simp] theorem expAdUnit_zero : L.expAdUnit (0 : Fin n → R) = 1 :=
  Units.ext (ext_iff_mulVec.2 fun _ ↦ by simp [expAdUnit_mulVec_eq_self_of_lie_eq_zero])
theorem expAdUnit_neg : L.expAdUnit (-y) = (L.expAdUnit y)⁻¹ := by
  have neg_iff : L.ad R (-y) ^ n = 0 ↔ L.ad R y ^ n = 0 := by simp [neg_pow (L.ad R y)]
  by_cases good : IsUnit ((2 * n).factorial : R) ∧ L.ad R y ^ n = 0
  case neg => simp [expAdUnit, neg_iff, good, -map_neg]
  exact eq_inv_of_mul_eq_one_left (by simpa using (expAdUnit_add_smul good.1 good.2 (-1) 1).symm)
theorem expAdUnit_mem_autGroup : L.expAdUnit y ∈ L.autGroup R := by
  obtain one | ⟨unit, nilpotent⟩ := L.expAdUnit_eq_one_or y
  · simp [one]
  intro v
  set Y := L.ad R y
  let e := truncatedExp R (2 * n)
  have neg : (-Y) ^ n = 0 := by simp [neg_pow Y, nilpotent]
  have conj := calc L.ad R (aeval Y e *ᵥ v)
    _ = aeval (LinearMap.mulLeft R Y + .mulRight R (-Y)) e (L.ad R v) := by
      simpa [aeval_mulVecLin] using Module.End.apply_aeval (f := Y.mulVecLin) (T := L.ad R)
        (by simp [Y, ad_lie, sub_eq_add_neg]) e v
    _ = aeval Y e * (L.ad R v * aeval (-Y) e) := by
      rw [aeval_add_truncatedExp unit (LinearMap.commute_mulLeft_right ..) (by simp [nilpotent])
        (by simp [neg])]
      simp [e, aeval_truncatedExp, Finset.sum_mul, Finset.mul_sum]
  have inverse : aeval (-Y) e * aeval Y e = 1 := by simpa using aeval_truncatedExp_mul_neg unit neg
  rw [val_expAdUnit unit nilpotent, conj, mul_assoc, mul_assoc, inverse, mul_one]
theorem conj_expAdUnit (hg : g ∈ L.autGroup R) :
    g * L.expAdUnit y * g⁻¹ = L.expAdUnit (g.1 *ᵥ y) := by
  by_cases good : IsUnit ((2 * n).factorial : R) ∧ L.ad R y ^ n = 0
  case neg => simp [expAdUnit, ad_mulVec_pow_eq_zero_iff hg, good]
  rw [mul_inv_eq_iff_eq_mul, Units.ext_iff, Units.val_mul, Units.val_mul,
    val_expAdUnit good.1 good.2, val_expAdUnit good.1 ((ad_mulVec_pow_eq_zero_iff hg).2 good.2),
    aeval_intertwine (hg y).symm]
theorem expAdUnit_mem_elementaryGroup (hy : y ∈ V) : L.expAdUnit y ∈ L.elementaryGroup V :=
  Subgroup.subset_closure ⟨y, hy, rfl⟩
theorem elementaryGroup_induction {motive : GL (Fin n) R → Prop}
    (exp : ∀ x ∈ V, IsNilpotent (L.ad R x) → motive (L.expAdUnit x))
    (one : motive 1) (mul : ∀ g g', motive g → motive g' → motive (g * g'))
    (hg : g ∈ L.elementaryGroup V) : motive g := by
  replace exp (x) (hx : x ∈ V) : motive (L.expAdUnit x) := by
    obtain junk | ⟨-, nilpotent⟩ := L.expAdUnit_eq_one_or x
    · rwa [junk]
    · exact exp x hx ⟨n, nilpotent⟩
  have inverse (x) (hx : x ∈ V) : motive (L.expAdUnit x)⁻¹ := by
    simpa only [expAdUnit_neg] using exp (-x) (neg_mem hx)
  exact Subgroup.closure_induction'' (Set.forall_mem_image.2 exp) (Set.forall_mem_image.2 inverse)
    one (fun g g' _ _ ↦ mul g g') hg
theorem elementaryGroup_le_of_expAdUnit_mem {H : Subgroup (GL (Fin n) R)}
    (mem : ∀ y ∈ V, IsNilpotent (L.ad R y) → L.expAdUnit y ∈ H) : L.elementaryGroup V ≤ H :=
  fun _ ↦ elementaryGroup_induction mem (one_mem H) fun _ _ ↦ mul_mem
theorem elementaryGroup_mono (le : V ≤ W) : L.elementaryGroup V ≤ L.elementaryGroup W :=
  Subgroup.closure_mono (Set.image_mono le)
theorem elementaryGroup_le_autGroup : L.elementaryGroup V ≤ L.autGroup R :=
  elementaryGroup_le_of_expAdUnit_mem fun _ _ _ => expAdUnit_mem_autGroup
theorem conj_mem_elementaryGroup {k : GL (Fin n) R} (hk : k ∈ L.autGroup R)
    (maps : ∀ y ∈ V, k.1 *ᵥ y ∈ W) (hg : g ∈ L.elementaryGroup V) :
    k * g * k⁻¹ ∈ L.elementaryGroup W :=
  elementaryGroup_le_of_expAdUnit_mem (H := (L.elementaryGroup W).comap (MulAut.conj k).toMonoidHom)
    (fun y hy _ => by simpa [conj_expAdUnit hk] using expAdUnit_mem_elementaryGroup (maps y hy)) hg
theorem map_mem_elementaryGroup (f : R →+* S) {U : Submodule S (Fin n → S)}
    (maps : ∀ y ∈ V, f ∘ y ∈ U) (hg : g ∈ L.elementaryGroup V) : g.map f ∈ L.elementaryGroup U := by
  refine elementaryGroup_le_of_expAdUnit_mem
    (H := (L.elementaryGroup U).comap (GeneralLinearGroup.map f))
    (fun y hy _ ↦ ?_) hg
  obtain one | ⟨unit, nilpotent⟩ := L.expAdUnit_eq_one_or y
  · simp [one]
  · rw [Subgroup.mem_comap, map_expAdUnit_of_pow_eq_zero unit nilpotent]
    exact expAdUnit_mem_elementaryGroup (maps y hy)
theorem mulVec_sub_mem_of_mem_elementaryGroup (hg : g ∈ L.elementaryGroup V)
    {U : Submodule R (Fin n → R)} (le : W ≤ U) (maps : V ≤ U.transporter W) :
    ∀ w ∈ U, g.1 *ᵥ w - w ∈ W := by
  refine elementaryGroup_induction (motive := fun b => ∀ w ∈ U, b.1 *ᵥ w - w ∈ W) (fun a ha _ w hw => ?exp) (by simp)
    (fun g k of_g of_k w hw => ?mul) hg
  case exp => exact expAdUnit_mulVec_sub_mem (fun y hy ↦ maps ha y (le hy)) (maps ha w hw)
  case mul =>
    have image : k.1 *ᵥ w ∈ U := (U.sub_mem_iff_left hw).1 (le (of_k w hw))
    have sum : g.1 *ᵥ k.1 *ᵥ w - k.1 *ᵥ w + (k.1 *ᵥ w - w) ∈ W := add_mem (of_g _ image) (of_k w hw)
    simpa using sum
theorem mulVec_mem_of_mem_elementaryGroup (stable : V ≤ W.normalizer)
    (hg : g ∈ L.elementaryGroup V) : ∀ w ∈ W, g.1 *ᵥ w ∈ W := fun w hw =>
  (W.sub_mem_iff_left hw).1 (mulVec_sub_mem_of_mem_elementaryGroup hg le_rfl stable w hw)
theorem mulVec_eq_self_of_mem_centralizer (hg : g ∈ L.elementaryGroup V)
    (central : y ∈ V.centralizer) : g.1 *ᵥ y = y :=
  sub_eq_zero.1 (mulVec_sub_mem_of_mem_elementaryGroup (W := ⊥) hg bot_le
    Submodule.le_centralizer_centralizer y central)
theorem exists_mem_elementaryGroup_mulVec_eq_add (unit : IsUnit ((2 * n).factorial : R))
    {F : ℕ → Submodule R (Fin n → R)} (anti : Antitone F) {c : ℕ} (bot : F c = ⊥)
    (nilpotent : ∀ y ∈ F 0, L.ad R y ^ n = 0)
    (raises : ∀ y ∈ F 0, ∀ d, ∀ w ∈ F d, ⁅y, w⁆ ∈ F (d + 1))
    (onto : F 0 ≤ (F 0).map (L.ad R h).mulVecLin) (hx : x ∈ F 0) :
    ∃ u ∈ L.elementaryGroup (F 0), u.1 *ᵥ h = h + x := by
  suffices ∀ d ≤ c, ∀ z ∈ F d, ∃ u ∈ L.elementaryGroup (F 0), u.1 *ᵥ h = h + z from
    this 0 c.zero_le x hx
  intro d le
  induction le using Nat.decreasingInduction with
  | self => exact fun z hz ↦ ⟨1, one_mem _, by simp_all⟩
  | of_succ d _ ih =>
    intro z hz
    obtain ⟨y, hy, cancels : ⁅h, y⁆ = z⟩ := onto (anti d.zero_le hz)
    let g := L.expAdUnit y
    have stable : y ∈ (F (d + 1)).normalizer := fun w hw ↦ raises y hy d w (anti d.le_succ hw)
    have moves : g.1 *ᵥ h - (h - z) ∈ F (d + 1) := by
      simpa [Finset.sum_range_succ, ← lie_skew y h, cancels, sub_eq_add_neg] using
        expAdUnit_mulVec_sub_sum_mem (x := h) unit (nilpotent y hy) 2 stable
          (by simpa [sq, ← mulVec_mulVec, ← lie_skew y h, cancels] using
            Submodule.lie_mem_comm.1 (raises y hy d z hz))
    have fixes : g.1 *ᵥ z - z ∈ F (d + 1) := expAdUnit_mulVec_sub_mem stable (raises y hy d z hz)
    have error : g.1 *ᵥ (h + z) - h ∈ F (d + 1) := by
      simpa [mulVec_add, ← sub_add, add_sub_right_comm] using add_mem moves fixes
    obtain ⟨u, hu, eq⟩ := ih _ error
    exact ⟨g⁻¹ * u, mul_mem (inv_mem (expAdUnit_mem_elementaryGroup hy)) hu, by
      simp [← mulVec_mulVec _ _ u.1, eq, -coe_units_inv]⟩
end Ring
variable {x y : Fin n → K} {g : GL (Fin n) K}
  {V W : Submodule K (Fin n → K)}
theorem map_eq_of_mem_elementaryGroup (hg : g ∈ L.elementaryGroup V)
    (stable : V ≤ W.normalizer) : W.map g.1.mulVecLin = W :=
  Submodule.map_mulVecLin_eq_self_of_mapsTo (mulVec_mem_of_mem_elementaryGroup stable hg)
theorem mulVec_mem_transporter (hg : g ∈ L.autGroup K) (hV : ∀ x ∈ V, g.1 *ᵥ x ∈ V)
    (hW : ∀ x ∈ W, g.1 *ᵥ x ∈ W) : ∀ x ∈ V.transporter W, g.1 *ᵥ x ∈ V.transporter W := by
  intro x hx a ha
  obtain ⟨b, hb, rfl⟩ := (Submodule.map_mulVecLin_eq_self_of_mapsTo hV).ge ha
  simpa [← IsHom.mulVec_lie hg] using hW _ (hx b hb)
theorem ad_pow_eq_zero (nilpotent : IsNilpotent (L.ad K y)) : L.ad K y ^ n = 0 :=
  pow_eq_zero_of_isNilpotent_of_card_le nilpotent (by simp)
variable [CharZero K]
theorem val_expAdUnit_eq_sum {m : ℕ} (zero : L.ad K y ^ m = 0) :
    (L.expAdUnit y).1 = ∑ k ∈ .range m, (k.factorial : K)⁻¹ • L.ad K y ^ k := by
  rw [val_expAdUnit (.natCast_factorial_of_algebra K _) (ad_pow_eq_zero ⟨m, zero⟩) (m + 2 * n),
    aeval_truncatedExp, Finset.sum_range_add]
  simp [pow_add, zero]
theorem map_expAdUnit (f : K →+* S) (nilpotent : IsNilpotent (L.ad K y)) :
    (L.expAdUnit y).map f = L.expAdUnit (f ∘ y) :=
  map_expAdUnit_of_pow_eq_zero (.natCast_factorial_of_algebra K _) (ad_pow_eq_zero nilpotent) f
theorem expAdUnit_mul_eq_mul {z : Fin m → K} {X : Matrix (Fin n) (Fin m) K}
    (hy : IsNilpotent (L.ad K y)) (hz : IsNilpotent (L'.ad K z))
    (intertwines : L.ad K y * X = X * L'.ad K z) :
    (L.expAdUnit y).1 * X = X * (L'.expAdUnit z).1 := by
  rw [val_expAdUnit (.natCast_factorial_of_algebra K _) (ad_pow_eq_zero hy) (2 * (n + m)),
    val_expAdUnit (.natCast_factorial_of_algebra K _) (ad_pow_eq_zero hz) (2 * (n + m)),
    aeval_intertwine intertwines]
theorem commute_of_forall_commute_ad {A : Matrix (Fin n) (Fin n) K} (hg : g ∈ L.elementaryGroup V)
    (commute : ∀ y ∈ V, Commute (L.ad K y) A) : Commute g.1 A :=
  elementaryGroup_induction (motive := fun b => Commute b.1 A)
    (fun y hy nilpotent ↦ expAdUnit_mul_eq_mul nilpotent nilpotent (commute y hy))
    (.one_left A) (fun _ _ ↦ .mul_left) hg
end LieLattice
end
end

-- Lib.Lie.Lattice.Products
section
open Matrix
namespace LieLattice
variable {n m : ℕ} {L : LieLattice n} {L' : LieLattice m} {R S α β : Type} [CommRing R] [CommRing S]
  {U : Matrix (Fin n) α R}
variable (L U) in
def killingProducts : Option α → Matrix α α R
  | none => Uᵀ * L.killing R * U
  | some c => Uᵀ * L.killing R * (L.ad R (U.col c) * U)
theorem map_killingProducts (f : R →+* S) (o : Option α) :
    (L.killingProducts U o).map f = L.killingProducts (U.map f) o := by
  cases o <;> simp only [killingProducts, Matrix.map_mul, map_killing, map_ad] <;> rfl
theorem killingProducts_mem_subring {A : Subring R} (hU : ∀ i a, U i a ∈ A) (o a b) :
    L.killingProducts U o a b ∈ A := by
  let U' : Matrix (Fin n) α A := of fun i a ↦ ⟨U i a, hU i a⟩
  have lift : (L.killingProducts U' o).map Subtype.val = L.killingProducts U o :=
    map_killingProducts A.subtype o
  rw [← lift]
  exact (L.killingProducts U' o a b).2
theorem IsHom.killingProducts_mul {E : Matrix (Fin m) (Fin n) R} (hom : L.IsHom L' E)
    (isometry : (E * U)ᵀ * L'.killing R * E = Uᵀ * L.killing R) :
    L'.killingProducts (E * U) = L.killingProducts U := by
  ext1 (_ | c)
  · rw [killingProducts, ← Matrix.mul_assoc, isometry, killingProducts]
  · rw [killingProducts, col_mul_eq_mulVec_col, ← Matrix.mul_assoc _ E, ← hom, Matrix.mul_assoc E,
      ← Matrix.mul_assoc, isometry, killingProducts]
end LieLattice
end

-- Lib.Lie.Lattice.StructureConstants
section
open Matrix
def StructureConstants (n : ℕ) (A : Type) : Type := Fin n → Matrix (Fin n) (Fin n) A
variable {n : ℕ} {A B : Type} [CommRing A] [CommRing B]
namespace StructureConstants
variable (c : StructureConstants n A) (T : GL (Fin n) A) (f : A →+* B) (v : Fin n → A)
def adjoint : (Fin n → A) →ₗ[A] Matrix (Fin n) (Fin n) A := Fintype.linearCombination A c
theorem adjoint_apply : c.adjoint v = ∑ k, v k • c k := rfl
@[simp] theorem adjoint_single (k : Fin n) : c.adjoint (Pi.single k 1) = c k :=
  (Fintype.linearCombination_apply_single ..).trans (one_smul ..)
noncomputable def killing : Matrix (Fin n) (Fin n) A := LieLattice.traceForm c.adjoint
def map : StructureConstants n B := fun k ↦ (c k).map f
theorem map_map {B' : Type} [CommRing B'] (g : B →+* B') : (c.map f).map g = c.map (g.comp f) := rfl
theorem map_injective {f : A →+* B} (injective : Function.Injective f) :
    Function.Injective fun c : StructureConstants n A ↦ c.map f :=
  fun _ _ eq ↦ funext fun k ↦ Matrix.map_injective injective (congrFun eq k)
theorem map_adjoint : (c.adjoint v).map f = (c.map f).adjoint (f ∘ v) := by
  ext i j
  simp [adjoint_apply, map, Matrix.sum_apply]
theorem killing_map : (c.map f).killing = c.killing.map f := by
  ext i j
  simp [killing, LieLattice.traceForm, map, ← Matrix.map_mul, trace]
instance : SMul (GL (Fin n) A) (StructureConstants n A) where
  smul T c k := T.1 * c.adjoint (T⁻¹.1.col k) * T⁻¹.1
theorem adjoint_smul : (T • c).adjoint v = T.1 * c.adjoint (T⁻¹.1 *ᵥ v) * T⁻¹.1 := by
  rw [mulVec_eq_sum, map_sum, Matrix.mul_sum, Matrix.sum_mul, adjoint_apply]
  simp only [op_smul_eq_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul]
  rfl
variable {c} in
theorem ext {c' : StructureConstants n A} (eq : ∀ v, c.adjoint v = c'.adjoint v) : c = c' :=
  funext fun k ↦ by simpa using eq (Pi.single k 1)
instance : MulAction (GL (Fin n) A) (StructureConstants n A) where
  one_smul c := ext fun v ↦ by simp [adjoint_smul]
  mul_smul T T' c := ext fun v ↦ by simp [adjoint_smul, mul_assoc, -coe_units_inv]
variable {c T} in
theorem smul_eq_iff {c' : StructureConstants n A} :
    T • c = c' ↔ ∀ k, T.1 * c k = c'.adjoint (T.1.col k) * T.1 := by
  rw [smul_eq_iff_eq_inv_smul]
  refine funext_iff.trans (forall_congr' fun k ↦ ?_)
  change c k = T⁻¹.1 * c'.adjoint (T⁻¹⁻¹.1.col k) * T⁻¹⁻¹.1 ↔ _
  rw [inv_inv, mul_assoc, T.eq_inv_mul_iff_mul_eq]
theorem map_smul : (T • c).map f = T.map f • c.map f := funext fun k ↦ by
  change (T.1 * c.adjoint (T⁻¹.1.col k) * T⁻¹.1).map f = _
  rw [Matrix.map_mul, Matrix.map_mul, map_adjoint]
  rfl
variable {c T} in
theorem mul_adjoint {c'} (lie : T • c = c') : T.1 * c.adjoint v = c'.adjoint (T.1 *ᵥ v) * T.1 := by
  simp [← lie, adjoint_smul, -coe_units_inv]
theorem transpose_mul_killing_smul_mul : T.1ᵀ * (T • c).killing * T.1 = c.killing := by
  refine ext_dotProduct_mulVec fun v w ↦ ?_
  simp only [dotProduct_transpose_mul_mul_mulVec, killing, LieLattice.dotProduct_traceForm_mulVec]
  simpa [adjoint_smul, mul_assoc, -coe_units_inv] using
    trace_units_conj T (c.adjoint v * c.adjoint w)
variable {c T} in
theorem det_sq_mul_det_killing {c'} (lie : T • c = c') :
    T.1.det ^ 2 * c'.killing.det = c.killing.det := by
  simp [← c.transpose_mul_killing_smul_mul T, lie, sq, mul_right_comm]
variable {c f} in
theorem exists_map_eq {c' : StructureConstants n A} {P Q : GL (Fin n) B}
    (injective : Function.Injective f) (lie : P • c.map f = c'.map f) (unit : IsUnit c.killing)
    (mem : Q.1 ∈ f.range.matrix) (det : Q.1.det ^ 2 = P.1.det ^ 2 := by rfl) :
    ∃ T : GL (Fin n) A, T.map f = Q := by
  refine Q.exists_map_eq_of_isUnit_det mem fun d eq ↦ ?_
  have square : d ^ 2 * c'.killing.det = c.killing.det := injective <| by
    simpa [RingHom.map_det, eq, det, killing_map] using det_sq_mul_det_killing lie
  rw [isUnit_iff_isUnit_det, ← square] at unit
  exact (isUnit_pow_iff two_ne_zero).1 (isUnit_of_mul_isUnit_left unit)
end StructureConstants
namespace LieLattice
variable (L : LieLattice n) (A)
def table : StructureConstants n A := fun k ↦ (L.c k).map (↑)
variable {L A}
@[simp] theorem adjoint_table (v : Fin n → A) : (L.table A).adjoint v = L.ad A v := rfl
@[simp] theorem map_table (f : A →+* B) : (L.table A).map f = L.table B :=
  funext fun _ ↦ Matrix.ext fun _ _ ↦ map_intCast f _
@[simp] theorem killing_table : (L.table A).killing = L.killing A := L.killing_eq_traceForm.symm
theorem smul_table_eq_iff {g : GL (Fin n) A} : g • L.table A = L.table A ↔ g ∈ L.autGroup A :=
  StructureConstants.smul_eq_iff.trans isHom_iff_forall_col.symm
end LieLattice
end

-- Lib.Lie.Root.ChevalleyBasis
section
open Matrix Module LieModule LieSubalgebra
namespace LieAlgebra.IsKilling
variable {K 𝔤 : Type} [Field K] [CharZero K] [IsAlgClosed K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  [FiniteDimensional K 𝔤] [IsKilling K 𝔤] {H : LieSubalgebra K 𝔤} [H.IsCartanSubalgebra]
  {α β γ : H.root} {x : H.root → 𝔤}
theorem exists_eq_smul_of_mem_rootSpace {v w : 𝔤} (hv : v ∈ rootSpace H α.1) (ne : v ≠ 0)
    (hw : w ∈ rootSpace H α.1) : ∃ c : K, w = c • v := by
  simpa [eq_comm, Submodule.mem_span_singleton] using
    (toSubmodule_rootSpace_eq_span _ (H.isNonZero_coe_root α) v ne hv).le hw
theorem apply_coroot_eq (α β : H.root) : α.1 (coroot β.1) = (rootSystem H).pairingIn ℤ α β :=
  ((rootSystem H).algebraMap_pairingIn ℤ α β).symm
theorem abs_pairingIn_le (α β : H.root) : |(rootSystem H).pairingIn ℤ α β| ≤ 3 := by
  have table := (rootSystem H).pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed α β
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at table
  exact abs_le.2 (by omega)
variable (H) in
theorem exists_basis_fundamental_coweights :
    ∃ (l : ℕ) (ω : Module.Basis (Fin l) K H) (s : Fin l → H.root)
    (μ : H.root ↪ Fin l → ℤ), (∀ h a, ω.repr h a = (s a).1 h) ∧ (∀ α a, α.1 (ω a) = μ α a) ∧
      ∀ α, μ α ≠ 0 ∧ (0 ≤ μ α ∨ μ α ≤ 0) := by
  obtain ⟨base⟩ := (rootSystem H).nonempty_base
  let s := (Fintype.equivFin base.support).symm
  let simple : Module.Basis _ K (Dual K H) := base.toWeightBasis.reindex s.symm
  let ω := simple.dualBasis.map (evalEquiv K H).symm
  have repr_eq (h a) : ω.repr h a = simple a h := by simp [ω]
  choose f _ sign sum using base.exists_root_eq_sum_int
  let μ (α a) := f α (s a)
  have expansion (α : H.root) : α.1 = ∑ a, μ α a • simple a := by
    simpa [simple] using (sum α).trans ((s.sum_comp _).trans (Finset.sum_coe_sort ..)).symm
  have value (α : H.root) (a) : α.1 (ω a) = μ α a := by
    simp [← Weight.coe_coe, expansion, ← repr_eq, Finsupp.single_apply]
  have injective (α β) (eq : μ α = μ β) : α = β :=
    (rootSystem H).root.injective (by simp [expansion, eq])
  have ne (α) : μ α ≠ 0 := fun zero ↦ by simpa [zero] using expansion α
  exact ⟨_, ω, (s ·), ⟨μ, injective⟩, by simp [repr_eq, simple], value,
    fun α ↦ ⟨ne α, (sign α).imp (fun pos _ ↦ pos.le _) fun neg _ ↦ neg.le _⟩⟩
variable (H) in
theorem exists_involution_eq_neg_on_cartan :
    ∃ θ : 𝔤 →ₗ⁅K⁆ 𝔤, (∀ v, θ (θ v) = v) ∧ ∀ h : H, θ h = -h := by
  obtain ⟨base⟩ := (rootSystem H).nonempty_base
  obtain ⟨B, -⟩ := exists_basis_of_base base
  let B' := B.symm
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝔤 →ₗ⁅K⁆ 𝔤,
      ∀ i, θ (B.h i) = -B.h i ∧ θ (B.e i) = B.f i ∧ θ (B.f i) = B.e i :=
    B.exists_lieHom_of_chevalley_relations B'.h B'.e B'.f (B'.sl2 · |>.lie_e_f) B'.lie_e_f_ne
      B'.lie_h_e B'.lie_h_f
  refine ⟨θ, fun v ↦ ?_, fun ⟨h, mem⟩ ↦ ?_⟩
  · have mem : v ∈ lieSpan K 𝔤 _ := B.span_ef.ge (mem_top v)
    induction mem using lieSpan_induction with
    | mem _ generator => obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := generator <;> simp [hθ]
    | _ => simp [*]
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (B.coe_cartan_eq_span.le mem)
    simp [hθ]
structure IsChevalleySystem (x : H.root → 𝔤) : Prop where
  mem : ∀ α, x α ∈ rootSpace H α.1
  lie_neg : ∀ α, ⁅x α, x (-α)⁆ = coroot α.1
  exists_lieHom : ∃ θ : 𝔤 →ₗ⁅K⁆ 𝔤, ∀ α, θ (x α) = -x (-α)
variable (H) in
theorem exists_isChevalleySystem : ∃ x : H.root → 𝔤, IsChevalleySystem x := by
  obtain ⟨θ, involutive, hθ⟩ := exists_involution_eq_neg_on_cartan H
  have map_mem {χ : H → K} {v} (hv : v ∈ rootSpace H χ) : θ v ∈ rootSpace H (-χ) :=
    weightSpace_le_genWeightSpace _ _ <| (mem_weightSpace ..).2 fun h ↦ by
      simpa [hθ, -lie_skew] using (have eqStep1 := lie_eq_smul_of_mem_rootSpace hv h; congr(-θ ($eqStep1)))
  have scaled (α : H.root) : ∃ v ∈ rootSpace H α.1, ⁅θ v, v⁆ = coroot α.1 := by
    have root := H.isNonZero_coe_root α
    obtain ⟨_, e, f, triple, he, hf⟩ := exists_isSl2Triple_of_weight_isNonZero root
    obtain rfl := triple.h_eq_coroot root he hf
    obtain ⟨a, eq : θ e = a • f⟩ :=
      exists_eq_smul_of_mem_rootSpace (α := -α) hf triple.f_ne_zero (map_mem he)
    have ne : a ≠ 0 := fun zero ↦ triple.e_ne_zero (by simpa [involutive, zero] using congr(θ $eq))
    obtain ⟨s, square : -a⁻¹ = s * s⟩ := IsAlgClosed.isSquare (-a⁻¹)
    refine ⟨s • e, SMulMemClass.smul_mem _ he, ?_⟩
    calc ⁅θ (s • e), s • e⁆ = (s * s * a) • ⁅f, e⁆ := by simp [eq, mul_smul]
      _ = _ := by simp [← square, ne, triple.lie_e_f]
  classical
  choose v mem lie_eq using scaled
  obtain ⟨base⟩ := (rootSystem H).nonempty_base
  have neg (α) : base.IsPos (-α) ↔ ¬base.IsPos α := by
    simpa [rootSystem_reflectionPerm_self_eq_neg] using RootPairing.Base.IsPos.neg_iff_not base α
  have opposite (α) : θ (v (-α)) ∈ rootSpace H α.1 := by simpa using map_mem (mem (-α))
  let x (α) := if base.IsPos α then v α else -θ (v (-α))
  refine ⟨x, fun α ↦ ?_, fun α ↦ ?_, θ, fun α ↦ ?_⟩ <;> by_cases pos : base.IsPos α <;>
    simp [x, pos, neg, mem, opposite, lie_eq, involutive]
namespace IsChevalleySystem
variable (hx : IsChevalleySystem x)
include hx
theorem isSl2Triple (α : H.root) : IsSl2Triple (coroot α.1 : 𝔤) (x α) (x (-α)) := by
  have weight (β) := lie_eq_smul_of_mem_rootSpace (hx.mem β) (coroot α.1)
  have root := H.isNonZero_coe_root α
  exact ⟨by simp, hx.lie_neg α, by simpa [root_apply_coroot root, two_smul] using weight α,
    by simpa [root_apply_coroot root, two_smul] using weight (-α)⟩
theorem ne_zero (α : H.root) : x α ≠ 0 := (hx.isSl2Triple α).e_ne_zero
theorem exists_lie_eq_smul (sum : (α.1 + β.1 : Dual K H) = γ.1) :
    ∃ c : K, ⁅x α, x β⁆ = c • x γ :=
  exists_eq_smul_of_mem_rootSpace (hx.mem γ) (hx.ne_zero γ) <| congr(rootSpace H $sum).le <|
    lie_mem_genWeightSpace_of_mem_genWeightSpace (hx.mem α) (hx.mem β)
theorem lie_lie_eq_smul (sum : (α.1 + β.1 : Dual K H) = γ.1) :
    let p := (chainTopCoeff (Subtype.val (-α) : Weight K H 𝔤) (Subtype.val β))
    let q := (chainTopCoeff (Subtype.val α : Weight K H 𝔤) (Subtype.val γ))
    p + q ≤ 2 ∧ (rootSystem H).pairingIn ℤ γ α = p + 1 - q ∧
      ⁅x α, ⁅x (-α), x γ⁆⁆ = ((q + 1) * (p + 1) : K) • x γ := by
  intro p q
  have root := H.isNonZero_coe_root α
  let δ : H.root := ⟨chainTop α.1 γ.1, by simpa using chainTop_isNonZero _ _ root⟩
  have below : (chainBotCoeff α.1 γ.1 : ℤ) = p + 1 :=
    chainBotCoeff_of_eq_zsmul_add α.1 β.1 root γ.1 1 (by simpa using congr(⇑$sum.symm))
  have value : γ.1 (coroot α.1) = (p + 1 - q : ℤ) := by rw [apply_coroot_eq_cast, below]
  have weight : δ.1 (coroot α.1) = (p + 1 + q : ℕ) := by
    simp [δ, q, value, root_apply_coroot root, mul_two, add_comm (p + 1)]
  have primitive : (hx.isSl2Triple α).HasPrimitiveVectorWith (x δ) (δ.1 (coroot α.1)) :=
    { ne_zero := hx.ne_zero δ
      lie_h := lie_eq_smul_of_mem_rootSpace (hx.mem δ) (coroot α.1)
      lie_e := (genWeightSpace_add_chainTop α.1 γ.1 root).le
        (lie_mem_genWeightSpace_of_mem_genWeightSpace (hx.mem α) (hx.mem δ)) }
  obtain ⟨s, eq⟩ : ∃ s : K, x γ = s • (toEnd K 𝔤 𝔤 (x (-α)) ^ q) (x δ) :=
    exists_eq_smul_of_mem_rootSpace
      (by simpa [δ, q] using toEnd_pow_apply_mem (hx.mem (-α)) (hx.mem δ) q)
      (primitive.pow_toEnd_f_ne_zero_of_eq_nat weight (by omega)) (hx.mem γ)
  refine ⟨?_, mod_cast (apply_coroot_eq γ α).symm.trans value, ?_⟩
  · rw [apply_coroot_eq] at weight
    norm_cast at weight
    grind [le_of_abs_le (abs_pairingIn_le δ α)]
  · rw [eq, lie_smul, lie_smul, primitive.lie_f_pow_toEnd_f, primitive.lie_e_pow_succ_toEnd_f,
      weight]
    module
theorem chainTopCoeff_comm (sum : (α.1 + β.1 : Dual K H) = γ.1) : (chainTopCoeff (Subtype.val α : Weight K H 𝔤) (Subtype.val γ)) = (chainTopCoeff (Subtype.val γ : Weight K H 𝔤) (Subtype.val α)) := by
  obtain ⟨le, value, -⟩ := hx.lie_lie_eq_smul sum
  obtain ⟨le', value', -⟩ := hx.lie_lie_eq_smul (α := γ) (β := -β) (γ := α) (by simp [← sum])
  have sign : (rootSystem H).pairingIn ℤ γ α < 0 ↔ (rootSystem H).pairingIn ℤ α γ < 0 :=
    (rootSystem H).pairingIn_lt_zero_iff ℤ
  have weight (α γ : H.root) : 1 ≤ (chainTopCoeff (Subtype.val α : Weight K H 𝔤) (Subtype.val γ)) ↔ rootSpace H (α.1 + γ.1) ≠ ⊥ := by
    simpa using (rootSpace_zsmul_add_ne_bot_iff α.1 γ.1 (H.isNonZero_coe_root α) 1).symm
  have positive : 1 ≤ (chainTopCoeff (Subtype.val α : Weight K H 𝔤) (Subtype.val γ)) ↔ 1 ≤ (chainTopCoeff (Subtype.val γ : Weight K H 𝔤) (Subtype.val α)) := by rw [weight, weight, add_comm]
  omega
theorem mul_eq_of_lie_eq_smul (sum : (α.1 + β.1 : Dual K H) = γ.1) {c e : K}
    (hc : ⁅x α, x β⁆ = c • x γ) (he : ⁅x (-γ), x α⁆ = e • x (-β)) :
    e * c = ((chainTopCoeff (Subtype.val γ : Weight K H 𝔤) (Subtype.val α)) + 1) * ((chainTopCoeff (Subtype.val (-α) : Weight K H 𝔤) (Subtype.val β)) + 1) := by
  obtain ⟨θ, hθ⟩ := hx.exists_lieHom
  have opposite : ⁅x (-α), x γ⁆ = e • x β := by
    simpa [hθ, ← lie_skew (x (-α)), -lie_skew] using congr(-θ $he)
  apply smul_left_injective K (hx.ne_zero γ)
  calc (e * c) • x γ = ⁅x α, ⁅x (-α), x γ⁆⁆ := by rw [opposite, lie_smul, hc, smul_smul]
    _ = (((chainTopCoeff (Subtype.val γ : Weight K H 𝔤) (Subtype.val α)) + 1) * ((chainTopCoeff (Subtype.val (-α) : Weight K H 𝔤) (Subtype.val β)) + 1) : K) • x γ :=
      hx.chainTopCoeff_comm sum ▸ (hx.lie_lie_eq_smul sum).2.2
theorem exists_lie_eq_zsmul (sum : (α.1 + β.1 : Dual K H) = γ.1) :
    ∃ c : ℤ, c.natAbs ∈ Set.Icc 1 3 ∧ ⁅x α, x β⁆ = c • x γ := by
  have sum_β : (β.1 + (-γ).1 : Dual K H) = (-α).1 := by simp [← sum]
  have sum_γ : ((-γ).1 + α.1 : Dual K H) = (-β).1 := by simp [← sum]
  obtain ⟨c, hc⟩ : ∃ c : K, ⁅x α, x β⁆ = c • x γ := hx.exists_lie_eq_smul sum
  obtain ⟨d, hd⟩ : ∃ d : K, ⁅x β, x (-γ)⁆ = d • x (-α) := hx.exists_lie_eq_smul sum_β
  obtain ⟨e, he⟩ : ∃ e : K, ⁅x (-γ), x α⁆ = e • x (-β) := hx.exists_lie_eq_smul sum_γ
  let u := (chainTopCoeff (Subtype.val (-α) : Weight K H 𝔤) (Subtype.val β))
  let v := (chainTopCoeff (Subtype.val (-β) : Weight K H 𝔤) (Subtype.val (-γ)))
  let w := (chainTopCoeff (Subtype.val γ : Weight K H 𝔤) (Subtype.val α))
  have ec : e * c = (w + 1) * (u + 1) := hx.mul_eq_of_lie_eq_smul sum hc he
  have cd : c * d = (u + 1) * (v + 1) :=
    hx.mul_eq_of_lie_eq_smul sum_β hd (by rwa [neg_neg, neg_neg])
  have de : d * e = (v + 1) * (w + 1) := by
    simpa only [neg_neg] using hx.mul_eq_of_lie_eq_smul sum_γ he (by rwa [neg_neg])
  have square : c ^ 2 = (u + 1) ^ 2 :=
    mul_right_cancel₀ (mul_ne_zero v.cast_add_one_ne_zero w.cast_add_one_ne_zero)
      (by linear_combination c * d * ec + (w + 1) * (u + 1) * cd - c ^ 2 * de)
  have le : u ≤ 2 := le_of_add_le_left (hx.lie_lie_eq_smul sum).1
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 square
  · exact ⟨u + 1, ⟨by omega, by omega⟩, by rw [hc]; module⟩
  · exact ⟨-(u + 1), ⟨by omega, by omega⟩, by rw [hc]; module⟩
theorem exists_basis_eq_sumElim {ι} (ω : Module.Basis ι K H) :
    ∃ b : Module.Basis (ι ⊕ H.root) K 𝔤, b = Sum.elim ((↑) ∘ ω) x := by
  have spaces : iSupIndep fun χ ↦ (rootSpace H χ).toSubmodule :=
    LieSubmodule.iSupIndep_toSubmodule.2 (iSupIndep_genWeightSpace K H 𝔤)
  have cartan : Submodule.span K (Set.range ((↑) ∘ ω)) = (rootSpace H 0).toSubmodule := by
    rw [rootSpace_zero_eq, Set.range_comp]
    exact (Submodule.span_val_image_eq_iff H.toSubmodule _).2 ω.span_eq
  have lines : Submodule.span K (Set.range x) = ⨆ α : H.root, (rootSpace H α.1).toSubmodule :=
    Submodule.span_range_eq_iSup.trans <| iSup_congr fun α ↦ .symm <|
      toSubmodule_rootSpace_eq_span _ (H.isNonZero_coe_root α) _ (hx.ne_zero α) (hx.mem α)
  have roots : LinearIndependent K x :=
    (spaces.comp (DFunLike.coe_injective.comp Subtype.val_injective)).linearIndependent _ hx.mem
      hx.ne_zero
  have nonzero : Submodule.span K (Set.range x) ≤ ⨆ χ ≠ 0, (rootSpace H χ).toSubmodule :=
    lines.trans_le (iSup_le fun α ↦ le_iSup₂_of_le _ (H.isNonZero_coe_root α) le_rfl)
  have independent : LinearIndependent K (Sum.elim ((↑) ∘ ω) x) :=
    .sum_type (ω.linearIndependent.map' _ H.toSubmodule.ker_subtype) roots
      ((spaces 0).mono cartan.le nonzero)
  refine ⟨.mk independent ?_, Module.Basis.coe_mk ..⟩
  rw [Set.Sum.elim_range, Submodule.span_union, cartan, lines]
  simpa [iSup_subtype] using (have eqStep1 := cartan_sup_iSup_rootSpace_eq_top H; congr(($eqStep1).toSubmodule))
variable {ι : Type} {ω : ι → H} {μ η : H.root → ι → ℤ} {b : ι ⊕ H.root → 𝔤}
  (hb : b = Sum.elim ((↑) ∘ ω) x) (value : ∀ α a, α.1 (ω a) = μ α a)
include hb value
theorem lie_inl_eq_zsmul (a : ι) (u : ι ⊕ H.root) :
    ⁅b (.inl a), b u⁆ = (u.elim 0 μ : ι → ℤ) a • b u := by
  obtain a' | α := u
  · simp [hb, ← coe_bracket, trivial_lie_zero]
  · simpa [hb, value, Int.cast_smul_eq_zsmul] using lie_eq_smul_of_mem_rootSpace (hx.mem α) (ω a)
theorem lie_mem_span_int [Fintype ι] (coroot_eq : ∀ α, coroot α.1 = ∑ a, η α a • ω a) (u w) :
    ⁅b u, b w⁆ ∈ Submodule.span ℤ (Set.range b) := by
  have mem (u) (k : ℤ) : k • b u ∈ Submodule.span ℤ (Set.range b) :=
    zsmul_mem (Submodule.subset_span (Set.mem_range_self u)) k
  match u, w with
  | .inl a, w => simp [hx.lie_inl_eq_zsmul hb value, mem]
  | u, .inl a => simp [← lie_skew (b u), -lie_skew, hx.lie_inl_eq_zsmul hb value, mem]
  | .inr α, .inr β =>
    obtain opposite | root := eq_or_ne (α.1 + β.1 : H → K) 0
    · obtain rfl : β = -α :=
        Subtype.ext (DFunLike.coe_injective (eq_neg_of_add_eq_zero_right opposite))
      simpa [hb, hx.lie_neg, coroot_eq] using sum_mem fun a _ ↦ mem (.inl a) (η α a)
    obtain zero | nonzero := eq_or_ne ⁅x α, x β⁆ 0
    · simp [hb, zero]
    have sum := lie_mem_genWeightSpace_of_mem_genWeightSpace (hx.mem α) (hx.mem β)
    let γ : H.root := ⟨⟨α.1 + β.1, fun bot ↦ nonzero (bot.le sum)⟩, by simpa using! root⟩
    obtain ⟨c, -, eq⟩ := hx.exists_lie_eq_zsmul (γ := γ) rfl
    simpa [hb, eq] using mem (.inr γ) c
end IsChevalleySystem
end LieAlgebra.IsKilling
open LieLattice in
theorem Module.Basis.exists_lieLattice {K 𝔤 : Type} [Field K] [CharZero K] [LieRing 𝔤]
    [LieAlgebra K 𝔤] [LieAlgebra.IsKilling K 𝔤] {n : ℕ} (b : Basis (Fin n) K 𝔤)
    (closed : ∀ i j, ⁅b i, b j⁆ ∈ Submodule.span ℤ (Set.range b)) :
    ∃ L : LieLattice n, Nonempty ((Fin n → K) ≃ₗ⁅K⁆ 𝔤) ∧ L.IsKilling ∧
      ∀ i k j, L.c i k j = b.repr ⁅b i, b j⁆ k := by
  choose c hc using fun i j ↦ (Submodule.mem_span_range_iff_exists_fun ℤ).1 (closed i j)
  let L := ofLinearIndependent (b.linearIndependent.restrict_scalars' ℤ) fun i j ↦ (hc i j).symm
  have c_eq (i k j) : L.c i k j = c i j k := rfl
  let e : (Fin n → K) ≃ₗ⁅K⁆ 𝔤 := { b.equivFun.symm with
    map_lie' := L.map_lie_of_single (by simp [c_eq, Pi.single_apply, hc]) _ _ }
  have : LieAlgebra.IsKilling K (Fin n → K) := LieAlgebra.isKilling_of_equiv e.symm
  have nondegenerate : (L.killing K).Nondegenerate := by
    simpa [nondegenerate_def, ← killingForm_eq] using!
      LieAlgebra.IsKilling.killingForm_nondegenerate K (Fin n → K)
  exact ⟨L, ⟨e⟩, (isKilling_iff_det_ne_zero K).2 (nondegenerate_iff_det_ne_zero.1 nondegenerate),
    by simp [c_eq, ← hc, Finsupp.single_apply]⟩
open LieLattice LieAlgebra LieAlgebra.IsKilling in
theorem LieAlgebra.IsKilling.exists_chevalleyLattice (K 𝔤 : Type) [Field K] [CharZero K]
    [IsAlgClosed K] [LieRing 𝔤] [LieAlgebra K 𝔤] [FiniteDimensional K 𝔤] [IsKilling K 𝔤] {n : ℕ}
    (rank : finrank K 𝔤 = n) :
    ∃ _ : ChevalleyLattice n, Nonempty ((Fin n → K) ≃ₗ⁅K⁆ 𝔤) := by
  classical
  obtain ⟨z, _⟩ := exists_isCartanSubalgebra_engel K 𝔤
  let H := engel K z
  obtain ⟨l, o, s, μ, dual : ∀ h a, o.repr h a = (s a).1 h,
      value : ∀ α a, α.1 (o a) = μ α a, sign : ∀ α, μ α ≠ 0 ∧ (0 ≤ μ α ∨ μ α ≤ 0)⟩ :=
    exists_basis_fundamental_coweights H
  obtain ⟨x, hx⟩ := exists_isChevalleySystem H
  obtain ⟨b, hb : b = Sum.elim ((↑) ∘ o) x⟩ := hx.exists_basis_eq_sumElim o
  let P := rootSystem H
  have coroot_eq (α) : coroot α.1 = ∑ a, P.pairingIn ℤ (s a) α • o a := by
    simp only [P, ← Int.cast_smul_eq_zsmul K, ← apply_coroot_eq, ← dual, o.sum_repr]
  let ε := b.indexEquiv (finBasisOfFinrankEq K 𝔤 rank)
  obtain ⟨L, equiv, isKilling, c_eq : ∀ i k j, L.c i k j =
      (b.reindex ε).repr ⁅b.reindex ε i, b.reindex ε j⁆ k⟩ := (b.reindex ε).exists_lieLattice
    (by simp [hx.lie_mem_span_int hb value coroot_eq])
  let ω (a) := ε (.inl a)
  let e (α) := ε (.inr α)
  let wt (i) : Fin l → ℤ := (ε.symm i).elim 0 μ
  have cast {m m' : ℤ} : m = m' ↔ (m : K) = m' := Int.cast_inj.symm
  have wt_ω (a) : wt (ω a) = 0 := by simp [wt, ω]
  have wt_e (α) : wt (e α) = μ α := by simp [wt, e]
  have index {p : Fin n → Prop} : (∀ i, p i) ↔ (∀ a, p (ω a)) ∧ ∀ α, p (e α) :=
    ε.surjective.forall.trans Sum.forall
  have μ_neg (α) : -μ α = μ (-α) := funext fun a ↦ by simp [cast, ← value]
  let opp (i) := ε ((ε.symm i).map id (-·))
  have opp_ω (a) : opp (ω a) = ω a := by simp [opp, ω]
  have opp_e (α) : opp (e α) = e (-α) := by simp [opp, e]
  let co (i a) : ℤ := (ε.symm i).elim 0 (P.pairingIn ℤ (s a))
  have co_ω (a) : co (ω a) = 0 := by simp [co, ω, funext_iff]
  have entry (α a) : L.c (e α) (ω a) (e (-α)) = co (e α) a := by
    have bracket : ⁅b (.inr α), b (.inr (-α))⁆ = ∑ a, P.pairingIn ℤ (s a) α • b (.inl a) := by
      simp [hb, hx.lie_neg, coroot_eq]
    simp [cast, c_eq, co, ω, e, bracket, Finsupp.single_apply]
  have pairing (α β) : μ β ⬝ᵥ co (e α) = P.pairingIn ℤ β α := by
    simp [dotProduct, co, e, cast, P, ← apply_coroot_eq β α, coroot_eq, value, mul_comm]
  have c_ω (a) : L.c (ω a) = Matrix.diagonal (wt · a) := Matrix.ext fun k j ↦ by
    by_cases eq : k = j <;> simp [cast, c_eq, ω, wt, hx.lie_inl_eq_zsmul hb value, eq]
  have simple (a) : wt (e (s a)) = Pi.single a 1 := funext fun a' ↦ by
    simp [wt_e, cast, ← value, ← dual, Finsupp.single_apply, Pi.single_apply]
  refine ⟨{ L with
    rank := l, isKilling, wt, ω, c_ω
    simpleRoot a := e (s a)
    oppositeRoot := opp
    coroot := co
    eq_of_wt_eq := by simp [index, wt_ω, wt_e, sign, e]
    wt_eq_zero_iff := index.2 ⟨by simp [wt_ω], by simp [wt_e, sign, ω, e]⟩
    nonneg_or_nonpos := by simp [index, wt_ω, wt_e, sign]
    wt_simpleRoot := simple
    wt_oppositeRoot := by simp [index, opp_ω, opp_e, wt_ω, wt_e, μ_neg]
    oppositeRoot_involutive := index.2 ⟨by simp [opp_ω], by simp [opp_e]⟩
    c_oppositeRoot := by simp [index, opp_ω, opp_e, wt_ω, co_ω, c_ω, Matrix.diagonal_apply, entry]
    wt_dotProduct_coroot_self := by simp [index, wt_ω, wt_e, pairing]
    abs_wt_dotProduct_coroot_le := by simp [index, wt_ω, wt_e, co_ω, pairing, P, abs_pairingIn_le]
    natAbs_c_mem := ?_ }, equiv⟩
  suffices ∀ α β γ, μ γ = μ α + μ β → (L.c (e α) (e γ) (e β)).natAbs ∈ Set.Icc 1 3 by
    simpa [index, wt_ω, wt_e, sign]
  intro α β γ sum
  have linear : (α.1 + β.1 : Dual K H) = γ.1 := o.ext (by simp [value, sum])
  obtain ⟨m, mem, eq⟩ :
      ∃ m : ℤ, m.natAbs ∈ Set.Icc 1 3 ∧ ⁅b (.inr α), b (.inr β)⁆ = m • b (.inr γ) := by
    simpa only [hb] using! hx.exists_lie_eq_zsmul linear
  rwa [show L.c (e α) (e γ) (e β) = m by simp [cast, c_eq, e, eq]]
end

-- Lib.Theta.Identities.Riemann
section
open Complex Matrix Heisenberg
open scoped Real
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace SiegelSpace
variable (τ : SiegelSpace ι)
omit [DecidableEq ι] in
theorem theta_neg (x : ι ⊕ ι → ℝ) : τ.theta (-x) 0 = τ.theta x 0 := by
  rw [theta, theta, ← (Equiv.neg _).tsum_eq]
  refine tsum_congr fun n ↦ congrArg exp ?_
  simp [dotProduct, mulVec, ← neg_add, -neg_add_rev]
theorem exists_unitaryThetaVector_neg_eq {M : ℕ} [NeZero M] (c : ThetaChar ι M) : ∃ k : ℕ, ∀ x,
    τ.unitaryThetaVector M (-x) c = thetaRootOfUnity M ^ k * τ.unitaryThetaVector M x (-c) := by
  obtain ⟨l, lift, eq⟩ := c.exists_toReal_eq_div
  obtain ⟨k, reduce⟩ := exists_unitaryTheta_eq_pow_mul (M := M) (-l)
  have opposite : ((-l) · / M : _ → ℝ) = -c.toReal := funext (by simp [eq, neg_div])
  have residue : (↑) ∘ (-l) = -c := funext (by simp [← lift])
  have even (c x) : τ.unitaryTheta c (-x) = τ.unitaryTheta (-c) x := by
    simp [unitaryTheta_eq_symplecticPhase_mul_theta, symplecticPhase, ← τ.theta_neg (c + -x), add_comm]
  exact ⟨k, fun x ↦ by rw [unitaryThetaVector, even, ← opposite, reduce, residue]⟩
theorem prod_theta_eq_sum (a b c d : ι ⊕ ι → ℝ) :
    2 ^ Fintype.card ι * ∏ i, τ.theta ((![a + b, a - b, c + d, c - d]) i) 0 = ∑ η : ThetaChar ι 2,
      symplecticPhase η.toReal (2 • (b - c)) *
        ∏ i, τ.theta ((![a + (c - η.toReal), a - (c - η.toReal), (b + η.toReal) + d, (b + η.toReal) - d]) i) 0 := by
  let F (x y) := τ.theta (x + y) 0 * τ.theta (x - y) 0
  have mem (x) : F x ∈ τ.thetaSpace 2 := by
    simpa only [div_self'] using add_mul_sub_mem_thetaFunctions (by simp)
      τ.theta_mem_thetaFunctions τ.theta_mem_thetaFunctions x
  have product (b c) : ∏ i, τ.theta ((![a + b, a - b, c + d, c - d]) i) 0 = F a b * F d c := by
    simp [Fin.prod_univ_four, F, ← τ.theta_neg (c - d), add_comm c, mul_assoc]
  let T := twistedTranslation (2 • -J ι ℤ)
  calc _ = 2 ^ Fintype.card ι * F d c * F a b := by simp only [product, mul_assoc, mul_comm (F d c)]
    _ = ∑ η : ThetaChar ι 2, T (-η.toReal) (F a) c * T η.toReal (F d) b :=
        (congrFun (smul_eq_sum_twistedTranslation (mem d) (mem a) c) b).trans (Finset.sum_apply ..)
    _ = _ := Finset.sum_congr rfl fun η _ ↦ by
        rw [product]
        simp [T, twistedTranslation_apply, symplecticPhase, sub_eq_add_neg, two_smul, mul_add,
          exp_add, Complex.exp_neg, field]
theorem prod_unitaryTheta_eq_sum (a b c d s w z u : ι ⊕ ι → ℝ) :
    2 ^ Fintype.card ι * ∏ i, τ.unitaryTheta ((![a + b, a - b, c + d, c - d]) i) ((![s + w, s - w, z + u, z - u]) i) =
      ∑ η : ThetaChar ι 2, symplecticPhase η.toReal (2 • (b - c)) *
        ∏ i, τ.unitaryTheta ((![a + (c - η.toReal), a - (c - η.toReal), (b + η.toReal) + d, (b + η.toReal) - d]) i) ((![s + z, s - z, w + u, w - u]) i) := by
  let e := symplecticPhase (ι := ι)
  have product (b c w z) : ∏ i, τ.unitaryTheta ((![a + b, a - b, c + d, c - d]) i) ((![s + w, s - w, z + u, z - u]) i) =
      (e a s * e b w * e c z * e d u) ^ 2 * ∏ i, τ.theta ((![(a + s) + (b + w), (a + s) - (b + w), (c + z) + (d + u), (c + z) - (d + u)]) i) 0 := by
    simp [Fin.prod_univ_four, unitaryTheta_eq_symplecticPhase_mul_theta, e, symplecticPhase, add_add_add_comm a, add_add_add_comm c, sub_add_sub_comm, mul_add, mul_sub, exp_add, exp_sub,
      Complex.exp_neg, field]
  have phase (η) : (e a s * e b w * e c z * e d u) ^ 2 * e η (2 • (b + w - (c + z))) =
      e η (2 • (b - c)) * (e a s * e (c - η) z * e (b + η) w * e d u) ^ 2 := by
    simp [e, symplecticPhase, two_smul, mul_add, mul_sub, exp_add, exp_sub, Complex.exp_neg, field]
  rw [product, mul_left_comm, prod_theta_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [← mul_assoc, phase, mul_assoc, product, add_sub_right_comm c, add_right_comm b]
variable {M : ℕ} [NeZero M]
theorem exists_prod_unitaryThetaVector_eq_sum (even : Even M) {c : Fin 4 → ThetaChar ι M}
    (hc : ∑ j, (c j).parity = 0) :
    ∃ (k : ThetaChar ι 2 → ℕ) (e : ThetaChar ι 2 → Fin 4 → ThetaChar ι M),
    ∀ (τ : SiegelSpace ι) s w z u,
      2 ^ Fintype.card ι * ∏ j, τ.unitaryThetaVector M ((![s + w, s - w, z + u, z - u]) j) (c j) =
        ∑ η, thetaRootOfUnity M ^ k η * ∏ j, τ.unitaryThetaVector M ((![s + z, s - z, w + u, w - u]) j) (e η j) := by
  choose n (lift : ∀ j, Int.cast ∘ n j = c j)
    (point : ∀ j, (c j).toReal = (n j · / M : _ → ℝ)) using fun j => (c j).exists_toReal_eq_div
  choose m _ half using fun η : ThetaChar ι 2 => (η.raiseLevel M).exists_toReal_eq_div
  simp only [ThetaChar.toReal_raiseLevel even.two_dvd] at half
  have even_sum (s) : Even (n 0 s - n 1 s - n 2 s - n 3 s) := by
    rw [← ZMod.intCast_eq_zero_iff_even]
    simpa [← lift, ThetaChar.parity, even.two_dvd, Fin.sum_univ_four, CharTwo.sub_eq_add] using
      congrFun hc s
  choose h sum_eq using even_sum
  simp only [sub_eq_iff_eq_add] at sum_eq
  let x (j) := (c j).toReal / 2
  have left (j) : (c j).toReal = (![(x 0 + x 1) + (x 0 - x 1), (x 0 + x 1) - (x 0 - x 1), (x 2 + x 3) + (x 2 - x 3), (x 2 + x 3) - (x 2 - x 3)]) j := by
    ext
    fin_cases j <;> simp [x]
  let l (η j) := n j + ![-1, 1, 1, 1] j • (h + m η)
  have right (η j) : (![(x 0 + x 1) + (x 2 + x 3 - η.toReal), (x 0 + x 1) - (x 2 + x 3 - η.toReal), (x 0 - x 1 + η.toReal) + (x 2 - x 3), (x 0 - x 1 + η.toReal) - (x 2 - x 3)]) j =
      (l η j · / M : _ → ℝ) := by
    ext
    fin_cases j <;> simp [x, l, point, half, sum_eq] <;> ring
  choose k₀ coefficient using fun η => exists_pow_eq_symplecticPhase
    (y := 2 • (x 0 - x 1 - (x 2 + x 3))) (m η) (n 0 - n 1 - (n 2 + n 3)) (half η)
    (funext (by simp [x, point, field]))
  choose k reduce using exists_unitaryTheta_eq_pow_mul (ι := ι) (M := M)
  refine ⟨fun η => k₀ η + ∑ j, k (l η j), fun η j => (↑) ∘ l η j, fun τ s w z u => ?_⟩
  calc 2 ^ Fintype.card ι * ∏ j, τ.unitaryTheta (c j).toReal ((![s + w, s - w, z + u, z - u]) j)
    _ = ∑ η, thetaRootOfUnity M ^ k₀ η * ∏ j, τ.unitaryTheta (l η j · / M) ((![s + z, s - z, w + u, w - u]) j) := by
      simp only [left, prod_unitaryTheta_eq_sum, coefficient, right]
    _ = _ := by
      simp only [reduce, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pow_add, mul_assoc]
theorem unitaryThetaVector_ne_zero (even : Even M) (x : ι ⊕ ι → ℝ) :
    τ.unitaryThetaVector M x ≠ 0 := fun zero ↦ by
  obtain ⟨a, add_ne, sub_ne⟩ :
      ∃ a, τ.unitaryThetaVector M (a + x) 0 ≠ 0 ∧ τ.unitaryThetaVector M (a - x) 0 ≠ 0 :=
    τ.exists_unitaryTheta_add_ne_zero _ _ x
  obtain ⟨k, e, relation⟩ := exists_prod_unitaryThetaVector_eq_sum (ι := ι) even (c := 0)
    (by simp [ThetaChar.parity])
  simpa [Fin.prod_univ_four, zero, add_ne, sub_ne] using relation τ a x (a + x) 0
theorem thetaNull_ne_zero_of_even (even : Even M) : τ.thetaNull M ≠ 0 := by
  simpa using τ.unitaryThetaVector_ne_zero even 0
theorem exists_parity_eq_theta_mul_ne_zero {m : ι ⊕ ι → ℕ} (odd : ∀ i, Odd (m i))
    (s : ThetaChar ι 2) :
    ∃ c : ThetaChar ι 4, c.parity = s ∧ τ.theta (fun i => m i * c.toReal i) 0 ≠ 0 := by
  choose j m_eq using odd
  let x (i) : ℝ := m i * (s i).val / 4
  obtain ⟨η, ne_zero⟩ := Function.ne_iff.1 (τ.unitaryThetaVector_ne_zero even_two x)
  have digits : ∀ a b : ZMod 2, ∃ c : ZMod 4, c.cast = a ∧ c.val = a.val + 2 * b.val := by decide
  choose c parity val_eq using fun i ↦ digits (s i) (η i)
  have char_eq : (fun i => m i * ThetaChar.toReal c i) =
      η.toReal + x + Int.cast ∘ fun i => (j i * (η i).val : ℤ) := by
    ext i
    simp [x, ThetaChar.toReal, val_eq, m_eq, -ZMod.natCast_val]
    ring
  refine ⟨c, funext parity, ?_⟩
  rw [char_eq, theta_add_intCast]
  simpa [unitaryThetaVector, unitaryTheta_eq_symplecticPhase_mul_theta, zpow_ne_zero] using ne_zero
theorem exists_parity_eq_thetaNull_ne_zero (s : ThetaChar ι 2) :
    ∃ c : ThetaChar ι 4, c.parity = s ∧ τ.thetaNull 4 c ≠ 0 := by
  simpa [thetaNull] using τ.exists_parity_eq_theta_mul_ne_zero (fun _ => odd_one) s
theorem isOffZeroLocus_thetaNull (hM : 4 ∣ M) :
    IsOffZeroLocus (cuspSupports ι M) (τ.thetaNull M) :=
  exists_mem_cuspSupports_iff.2 <| by
    simpa [τ.thetaNull_raiseLevel hM] using τ.exists_parity_eq_thetaNull_ne_zero
end SiegelSpace
end
end

-- Lib.Theta.Marking.Torus
section
open Matrix ProfiniteInt Heisenberg Complex
open scoped Real Kronecker
noncomputable section
variable {κ μ : Type} [Fintype κ] [Fintype μ] {N : ℕ} [NeZero N] {σ σ' : ℂ ≃+* ℂ}
  {U U' : Matrix κ κ ProfiniteInt} {V : Matrix μ μ ProfiniteInt} {φ φ' : Matrix κ μ ℤ}
  {a a' b b' : κ → ℤ} {j j' : Matrix κ κ ℝ} {E E' F F' : Matrix κ κ ℤ}
  {f f' f'' g g' : (κ → ℝ) → ℂ}
theorem Heisenberg.apply_div_congr (hf : f ∈ thetaFunctions j E)
    (congr : ((↑) ∘ a : _ → ZMod (2 * N ^ 2)) = (↑) ∘ b) : f (a · / N) = f (b · / N) := by
  simpa [torsionTranslation_comp_nsmul, twistedTranslation_apply, -nsmul_eq_mul] using
    congrFun (torsionTranslation_congr (comp_nsmul_mem_thetaFunctions hf N) congr) 0
variable (σ U f f') in
def IsConjugateFunction : Prop := ∀ (d : ℕ) [NeZero d] ⦃a a'⦄,
  MulVecModEq (2 * d ^ 2) U a a' → σ (f (a · / d)) = f' (a' · / d)
section
namespace IsConjugateFunction
end IsConjugateFunction
open IsConjugateFunction
theorem IsConjugateFunction.refl [DecidableEq κ] (hf : f ∈ thetaFunctions j E) : IsConjugateFunction 1 1 f f :=
  fun _ _ _ _ congr => apply_div_congr hf (by simpa [MulVecModEq] using congr)
theorem IsConjugateFunction.map_eq_of_continuous {A : Matrix κ κ ℤ} (hf : IsConjugateFunction σ (A.map (Int.cast : ℤ → ProfiniteInt)) f f')
    (left : Continuous fun x => σ (f x)) (right : Continuous f') (x) :
    σ (f x) = f' (A.map (↑) *ᵥ x) := by
  have closed : IsClosed {x | σ (f x) = f' (A.map (↑) *ᵥ x)} := isClosed_eq left (by fun_prop)
  refine closed.mem_of_forall_div_mem (fun d _ a => ?_) x
  simpa [map_intCast_mulVec_div] using hf d (mulVecModEq_map_intCast _ a A)
variable (hf : IsConjugateFunction σ U f f')
include hf
theorem IsConjugateFunction.mul (hg : IsConjugateFunction σ U g g') : IsConjugateFunction σ U (f * g) (f' * g') :=
  fun d _ _ _ congr => by simp [hf d congr, hg d congr]
theorem IsConjugateFunction.pow (n : ℕ) : IsConjugateFunction σ U (f ^ n) (f' ^ n) :=
  fun d _ _ _ congr => by simp [hf d congr]
theorem IsConjugateFunction.smul (c : ℂ) : IsConjugateFunction σ U (c • f) (σ c • f') :=
  fun d _ _ _ congr => by simp [hf d congr]
theorem IsConjugateFunction.apply_zero : σ (f 0) = f' 0 := by
  simpa [← Pi.zero_def] using hf 1 (a := 0) (a' := 0) (by simp [MulVecModEq])
theorem IsConjugateFunction.left_unique (hg : IsConjugateFunction σ U g f') (left : Continuous f)
    (right : Continuous g) : f = g := by
  refine funext ((isClosed_eq left right).mem_of_forall_div_mem fun d _ a => ?_)
  obtain ⟨a', congr⟩ := exists_mulVecModEq (2 * d ^ 2) U a
  exact σ.injective ((hf d congr).trans (hg d congr).symm)
theorem IsConjugateFunction.comp (comm : U * φ.map (Int.cast : ℤ → ProfiniteInt) = φ'.map (Int.cast : ℤ → ProfiniteInt) * V) :
    IsConjugateFunction σ V (f <| φ.map (↑) *ᵥ ·) (f' <| φ'.map (↑) *ᵥ ·) :=
  fun d _ _ _ congr => by
    simpa [map_intCast_mulVec_div] using
      hf d (mul_eq_mul_iff_forall_mulVecModEq.1 comm _ _ _ congr)
theorem IsConjugateFunction.comp_nsmul (n : ℕ) : IsConjugateFunction σ U (f <| n • ·) (f' <| n • ·) :=
  fun d _ _ _ congr => by simpa [Pi.mul_def, mul_div_assoc] using hf d (congr.nsmul n)
theorem IsConjugateFunction.trans (hf' : IsConjugateFunction σ' U' f' f'') :
    IsConjugateFunction (σ' * σ) (U' * U) f f'' := by
  intro d _ a a'' congr
  obtain ⟨a', middle⟩ := exists_mulVecModEq (2 * d ^ 2) U a
  exact (congrArg σ' (hf d middle)).trans (hf' d (middle.mul_iff.1 congr))
theorem IsConjugateFunction.symm [DecidableEq κ] (inverse : U * U' = 1) : IsConjugateFunction σ⁻¹ U' f' f :=
  fun d _ _ _ congr =>
    σ.symm_apply_eq.2 (hf d (congr.mul_iff.1 (by simp [MulVecModEq, inverse]))).symm
variable (similitude : Uᵀ * E'.map (↑) * U = cyclotomic σ • E.map (↑))
include similitude
omit hf in
theorem map_zpow_dotProduct_mulVec {ζ : ℂ} (hζ : ζ ^ N = 1)
    (ha : MulVecModEq N U a a') (hb : MulVecModEq N U b b') :
    σ (ζ ^ (a ⬝ᵥ E *ᵥ b)) = ζ ^ (a' ⬝ᵥ E' *ᵥ b') := by
  let r : ℤ → ZMod N := (↑)
  let c := reduce N (cyclotomic σ)
  have form : (U.map (reduce N))ᵀ * E'.map r * U.map (reduce N) = c • E.map r := by
    simpa [Matrix.map_mul, transpose_map, map_smul' _ _ _ (map_mul _), Function.comp_def]
      using congr(($similitude).map (reduce N))
  have pairing : r ∘ a' ⬝ᵥ E'.map r *ᵥ r ∘ b' = c * (r ∘ a ⬝ᵥ E.map r *ᵥ r ∘ b) := by
    rw [← ha, ← hb, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, form,
      smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact map_zpow_of_reduce_cyclotomic_mul_eq σ hζ
    (by simpa [r, dotProduct, mulVec] using pairing.symm)
theorem IsConjugateFunction.torsionTranslation (hf' : f' ∈ thetaFunctions j' (N • E')) (skew : E'ᵀ = -E')
    (congr : MulVecModEq (2 * N) U b b') :
    IsConjugateFunction σ U (torsionTranslation N b E f) (torsionTranslation N b' E' f') := by
  intro d _ a a' image
  let S := 2 * (N * d) ^ 2
  obtain ⟨a₁, ha, same_a⟩ := image.exists_of_dvd (N' := S) ⟨N ^ 2, by ring⟩
  obtain ⟨b₁, hb, same_b⟩ := congr.exists_of_dvd (N' := S) ⟨N * d ^ 2, by ring⟩
  let ζ := exp (π * I / d)
  have root : ζ ^ S = 1 := by
    rw [← exp_nat_mul, exp_eq_one_iff]
    exact ⟨N ^ 2 * d, by simp [S, field]⟩
  have sum : MulVecModEq S U (N • a + d • b) (N • a₁ + d • b₁) := (ha.nsmul N).add (hb.nsmul d)
  calc σ (Heisenberg.torsionTranslation N b E f (a · / d))
    _ = σ (ζ ^ (b ⬝ᵥ E *ᵥ a)) * σ (f ((N • a + d • b) · / (N * d : ℕ))) := by
      rw [torsionTranslation_apply_div, map_mul]
    _ = ζ ^ (b₁ ⬝ᵥ E' *ᵥ a₁) * f' ((N • a₁ + d • b₁) · / (N * d : ℕ)) := by
      rw [map_zpow_dotProduct_mulVec similitude root hb ha, hf (N * d) sum]
    _ = Heisenberg.torsionTranslation N b₁ E' f' (a₁ · / d) := (torsionTranslation_apply_div d).symm
    _ = Heisenberg.torsionTranslation N b' E' f' (a' · / d) := by
      rw [apply_div_congr (torsionTranslation_mem b' hf' skew) same_a,
        torsionTranslation_congr hf' same_b]
end
structure IsTorusMarking (σ : ℂ ≃+* ℂ) (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (j' : Matrix κ κ ℝ)
    (E' : Matrix κ κ ℤ) (U : Matrix κ κ ProfiniteInt) : Prop where
  map_form : Uᵀ * E'.map (Int.cast : ℤ → ProfiniteInt) * U = cyclotomic σ • E.map (Int.cast : ℤ → ProfiniteInt)
  exists_isConjugateFunction : ∃ n ≠ (0 : ℕ), ∃ f ∈ thetaFunctions j (n • E),
    ∃ f' ∈ thetaFunctions j' (n • E'), f 0 ≠ 0 ∧ IsConjugateFunction σ U f f'
namespace IsTorusMarking
section
variable (hU : IsTorusMarking σ j E j' E' U)
include hU
theorem add (hU' : IsTorusMarking σ j F j' F' U) : IsTorusMarking σ j (E + F) j' (E' + F') U := by
  obtain ⟨form, n, n_ne, f, hf, f', hf', f_ne, conj⟩ := hU
  obtain ⟨form', m, m_ne, g, hg, g', hg', g_ne, conj'⟩ := hU'
  have mem {j : Matrix κ κ ℝ} {E F f g} (hf : f ∈ thetaFunctions j (n • E))
      (hg : g ∈ thetaFunctions j (m • F)) :
      f ^ m * g ^ n ∈ thetaFunctions j ((n * m) • (E + F)) := by
    let A := thetaFunctions j
    simpa only [smul_add, smul_smul, mul_comm m] using SetLike.mul_mem_graded (A := A)
      (SetLike.pow_mem_graded (A := A) m hf) (SetLike.pow_mem_graded (A := A) n hg)
  exact ⟨by simp [Matrix.map_add, Matrix.mul_add, Matrix.add_mul, form, form'], n * m,
    by positivity, _, mem hf hg, _, mem hf' hg', by simp [*], (conj.pow m).mul (conj'.pow n)⟩
theorem comap {i i'} (hφ : IsComplexTorusHom i j φ) (hφ' : IsComplexTorusHom i' j' φ')
    (comm : U * φ.map (Int.cast : ℤ → ProfiniteInt) = φ'.map (Int.cast : ℤ → ProfiniteInt) * V) : IsTorusMarking σ i (φᵀ * E * φ) i' (φ'ᵀ * E' * φ') V := by
  obtain ⟨form, n, n_ne, f, hf, f', hf', f_ne, conj⟩ := hU
  refine ⟨?_, n, n_ne, _, comp_mem_thetaFunctions_nsmul hφ hf, _,
    comp_mem_thetaFunctions_nsmul hφ' hf', by simpa, conj.comp comm⟩
  simp only [map_mul_intCast, transpose_map]
  rw [← pullback_mul, ← comm, pullback_mul, form, Matrix.mul_smul, Matrix.smul_mul]
protected theorem submatrix (s : μ ≃ κ) : IsTorusMarking σ (j.submatrix s s) (E.submatrix s s)
    (j'.submatrix s s) (E'.submatrix s s) (U.submatrix s s) := by
  classical
  let p : Matrix κ μ ℤ := submatrix 1 id s
  have form (E : Matrix κ κ ℤ) : E.submatrix s s = pᵀ * E * p :=
    Matrix.ext (by simp [p, Matrix.mul_apply, Matrix.one_apply])
  have comm {R : Type} [CommRing R] (A : Matrix κ κ R) :
      A * p.map (Int.cast : ℤ → R) = p.map (Int.cast : ℤ → R) * A.submatrix s s :=
    Matrix.ext (by simp [p, Matrix.mul_apply, Matrix.one_apply, s.surjective.forall])
  rw [form E, form E']
  exact hU.comap (comm j) (comm j') (comm U)
protected theorem fromBlocks [DecidableEq κ] [DecidableEq μ] {i i' F F'}
    (hV : IsTorusMarking σ i F i' F' V) : IsTorusMarking σ (fromBlocks j 0 0 i)
      (fromBlocks E 0 0 F) (fromBlocks j' 0 0 i') (fromBlocks E' 0 0 F') (fromBlocks U 0 0 V) := by
  let p : Matrix κ (κ ⊕ μ) ℤ := fromCols 1 0
  let q : Matrix μ (κ ⊕ μ) ℤ := fromCols 0 1
  have form (E : Matrix κ κ ℤ) (F : Matrix μ μ ℤ) :
      fromBlocks E 0 0 F = pᵀ * E * p + qᵀ * F * q :=
    Matrix.ext (by simp [p, q, Matrix.mul_apply, Matrix.one_apply])
  rw [form E, form E']
  refine (hU.comap ?_ ?_ ?_).add (hV.comap ?_ ?_ ?_) <;>
    simp [p, q, IsComplexTorusHom, fromCols_map, fromCols_mul_fromBlocks]
theorem conj_left : IsTorusMarking (starRingAut * σ) j E (-j') (-E') U := by
  obtain ⟨form, n, n_ne, f, hf, f', hf', f_ne, conj⟩ := hU
  exact ⟨by simp [Matrix.map_neg, cyclotomic_starRingAut, form], n, n_ne, f, hf, star f',
    by simpa using star_mem_thetaFunctions hf', f_ne,
    fun d _ _ _ congr => congrArg star (conj d congr)⟩
theorem symm [DecidableEq κ] (inverse : U * U' = 1) : IsTorusMarking σ⁻¹ j' E' j E U' := by
  obtain ⟨form, n, n_ne, f, hf, f', hf', f_ne, conj⟩ := hU
  refine ⟨?_, n, n_ne, f', hf', f, hf, by simpa [← conj.apply_zero], conj.symm inverse⟩
  have back : E'.map (Int.cast : ℤ → ProfiniteInt) = cyclotomic σ • (U'ᵀ * E.map (Int.cast : ℤ → ProfiniteInt) * U') := by
    simpa [inverse, form] using pullback_mul (E'.map (Int.cast : ℤ → ProfiniteInt)) U U'
  simp [back, smul_smul, ← map_mul]
end
theorem neg_of_conj (hU : IsTorusMarking (starRingAut * σ * starRingAut) j E j' E' U) :
    IsTorusMarking σ (-j) (-E) (-j') (-E') U := by
  obtain ⟨form, n, n_ne, f, hf, f', hf', f_ne, conj⟩ := hU
  exact ⟨by simpa [Matrix.map_neg, cyclotomic_starRingAut] using form, n, n_ne,
    star f, by simpa using star_mem_thetaFunctions hf,
    star f', by simpa using star_mem_thetaFunctions hf', by simpa,
    fun d _ _ _ congr => by simpa using congrArg star (conj d congr)⟩
theorem sum {α : Type} (s : Finset α) {E E' : α → _}
    (hU : ∀ r, IsTorusMarking σ j (E r) j' (E' r) U) :
    IsTorusMarking σ j (∑ r ∈ s, E r) j' (∑ r ∈ s, E' r) U :=
  have zero : IsTorusMarking σ j 0 j' 0 U :=
    ⟨by simp, 1, one_ne_zero, 1, by simpa using SetLike.one_mem_graded (thetaFunctions j), 1,
      by simpa using SetLike.one_mem_graded (thetaFunctions j'), one_ne_zero,
      fun _ _ _ _ _ => map_one σ⟩
  s.sum_hom_rel (r := (IsTorusMarking σ j · j' · U)) zero fun r _ _ => (hU r).add
protected theorem one_kronecker (hU : IsTorusMarking σ j E j' E' U) (I : Type) [Fintype I]
    [DecidableEq I] :
    IsTorusMarking (κ := I × κ) σ (1 ⊗ₖ j) (1 ⊗ₖ E) (1 ⊗ₖ j') (1 ⊗ₖ E') (1 ⊗ₖ U) := by
  classical
  let p (r : I) : Matrix κ (I × κ) ℤ := submatrix 1 (r, ·) id
  have form (E : Matrix κ κ ℤ) : 1 ⊗ₖ E = ∑ r, (p r)ᵀ * E * p r :=
    Matrix.ext (by simp [p, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, ite_and, eq_comm])
  have comm {R : Type} [CommRing R] (A : Matrix κ κ R) (r) :
      A * (p r).map (Int.cast : ℤ → R) = (p r).map (Int.cast : ℤ → R) * (1 : Matrix I I R) ⊗ₖ A :=
    Matrix.ext (by simp [p, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_and])
  rw [form E, form E']
  exact sum _ fun r => hU.comap (comm j r) (comm j' r) (comm U r)
variable (N) in
theorem nsmul_iff : IsTorusMarking σ j (N • E) j' (N • E') U ↔ IsTorusMarking σ j E j' E' U := by
  constructor
  · rintro ⟨form, n, n_ne, pair⟩
    have multiple : (N : ℤ) • (Uᵀ * E'.map (Int.cast : ℤ → ProfiniteInt) * U) = (N : ℤ) • cyclotomic σ • E.map (Int.cast : ℤ → ProfiniteInt) := by
      simpa [Matrix.map_smul (Int.cast : ℤ → ProfiniteInt) N (by simp), smul_comm N, -nsmul_eq_mul] using form
    exact ⟨smul_right_injective _ (NeZero.ne (N : ℤ)) multiple, n * N, by simp [n_ne, NeZero.ne],
      by simpa only [mul_smul] using pair⟩
  ·
    intro hU
    simpa [-nsmul_eq_mul] using sum (.range N) fun _ => hU
variable [DecidableEq κ]
theorem isUnit (hU : IsTorusMarking σ j E j' E U) (det_ne : E.det ≠ 0) : IsUnit U := by
  have square : U.det * U.det = cyclotomic σ ^ Fintype.card κ := smul_right_injective _ det_ne <| by
    simpa [← Int.cast_det, mul_comm, mul_left_comm] using congrArg det hU.map_form
  exact (isUnit_iff_isUnit_det U).2
    (isUnit_of_mul_isUnit_left (square ▸ (isUnit_cyclotomic σ).pow _))
theorem reduce_cyclotomic_eq_one [Nonempty κ] (hU : IsTorusMarking σ j E j' E U)
    (det_ne : E.det ≠ 0) (level : U.map (reduce N) = 1) : reduce N (cyclotomic σ) = 1 := by
  have ne : E ≠ 0 := fun zero ↦ det_ne (by simp [zero])
  obtain ⟨d, d_ne, F, c, rfl, coprime⟩ : ∃ d ≠ (0 : ℤ), ∃ (F : Matrix κ κ ℤ) (c : κ × κ → ℤ),
      E = d • F ∧ ∑ p : κ × κ, F p.1 p.2 * c p = 1 :=
    have ⟨d, d_ne, F, c, eq, coprime⟩ :=
      Int.exists_eq_smul_dotProduct_eq_one (Function.uncurry_injective.ne ne)
    ⟨d, d_ne, F.curry, c, congrArg Function.curry eq, coprime⟩
  have form : Uᵀ * F.map (Int.cast : ℤ → ProfiniteInt) * U = cyclotomic σ • F.map (Int.cast : ℤ → ProfiniteInt) := smul_right_injective _ d_ne <| by
    simpa [Matrix.map_smul (Int.cast : ℤ → ProfiniteInt) d (by simp), smul_comm d, -zsmul_eq_mul] using hU.map_form
  have reduced : (cyclotomic σ • F.map (Int.cast : ℤ → ProfiniteInt)).map (reduce N) = (F.map (Int.cast : ℤ → ProfiniteInt)).map (reduce N) := by
    simp [← form, Matrix.map_mul, transpose_map, level]
  have one : ∑ p : κ × κ, (F p.1 p.2 * c p : ZMod N) = 1 :=
    mod_cast congrArg (Int.cast : ℤ → ZMod N) coprime
  simpa [mul_assoc, ← Finset.mul_sum, one] using congr(∑ p : κ × κ, $reduced p.1 p.2 * c p)
theorem of_comap {i i' ψ ψ' V} (hV : IsTorusMarking σ i (ψᵀ * E * ψ) i' (ψ'ᵀ * F * ψ') V)
    (hψ : IsComplexTorusHom i j ψ) (hψ' : IsComplexTorusHom i' j' ψ') (ne : ψ.det ≠ 0)
    (ne' : ψ'.det ≠ 0) (comm : U * ψ.map (Int.cast : ℤ → ProfiniteInt) = ψ'.map (Int.cast : ℤ → ProfiniteInt) * V) : IsTorusMarking σ j E j' F U := by
  have scaled (A B : Matrix κ κ ℤ) :
      (A.det • B.adjugate).map (Int.cast : ℤ → ProfiniteInt) = (A.map (Int.cast : ℤ → ProfiniteInt)).det • (B.map (Int.cast : ℤ → ProfiniteInt)).adjugate := by
    rw [map_smul' _ _ _ Int.cast_mul, Int.cast_det, map_intCast_adjugate]
  have back : V * (ψ'.det • ψ.adjugate).map (Int.cast : ℤ → ProfiniteInt) = (ψ.det • ψ'.adjugate).map (Int.cast : ℤ → ProfiniteInt) * U := calc
    _ = (ψ'.map (Int.cast : ℤ → ProfiniteInt)).adjugate * (ψ'.map (Int.cast : ℤ → ProfiniteInt) * V) * (ψ.map (Int.cast : ℤ → ProfiniteInt)).adjugate := by
      simp [↓scaled, ← mul_assoc, adjugate_mul]
    _ = (ψ'.map (Int.cast : ℤ → ProfiniteInt)).adjugate * (U * ψ.map (Int.cast : ℤ → ProfiniteInt)) * (ψ.map (Int.cast : ℤ → ProfiniteInt)).adjugate := by rw [comm]
    _ = _ := by simp [↓scaled, mul_assoc, mul_adjugate]
  let d := (ψ'.det * ψ.det).natAbs
  have multiple : IsTorusMarking σ j (d ^ 2 • E) j' (d ^ 2 • F) U := by
    simpa only [pullback_smul_adjugate_pullback, mul_comm ψ.det] using
      hV.comap ((hψ.adjugate ne).smul _) ((hψ'.adjugate ne').smul _) back
  have : NeZero d := ⟨by simp [d, ne, ne']⟩
  exact (nsmul_iff _).1 multiple
end IsTorusMarking
end
end

-- Lib.Theta.Marking.Basic
section
open Matrix ProfiniteInt Heisenberg Complex
open scoped Real
theorem div_sub_div_mem_intVectors_iff {κ : Type} {N : ℕ} [NeZero N] {a b : κ → ℤ} :
    (fun i => (a i / N : ℝ)) - (fun i => (b i / N : ℝ)) ∈ intVectors κ ↔
      ((↑) ∘ b : κ → ZMod N) = (↑) ∘ a := by
  have integral_iff (a b z : ℤ) : z = (a / N - b / N : ℝ) ↔ a - b = N * z := by
    rw [← sub_div, eq_comm, div_eq_iff (NeZero.ne _), mul_comm]
    norm_cast
  simp [funext_iff, integral_iff, ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_def, Classical.skolem]
namespace SiegelSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι] {σ σ' : ℂ ≃+* ℂ} {τ τ' τ'' : SiegelSpace ι}
  {u u' : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt} {M N : ℕ} [NeZero M] [NeZero N]
  {f f' : (ι ⊕ ι → ℝ) → ℂ}
noncomputable def thetaShift (v : Matrix (ι ⊕ ι) (ι ⊕ ι) (ZMod 2)) : ThetaChar ι 2 :=
  fun t => ((v⁻¹ *ᵥ (↑) ∘ (-J ι ℤ t)) ∘ Sum.inl ⬝ᵥ (v⁻¹ *ᵥ (↑) ∘ (-J ι ℤ t)) ∘ Sum.inr)
@[simp] theorem thetaShift_one : thetaShift (ι := ι) 1 = 0 := by
  ext (t | t) <;> simp [thetaShift, J, dotProduct]
variable (σ τ τ' u) in
abbrev IsMarking : Prop :=
  IsTorusMarking σ τ.complexStructure (-J ι ℤ) τ'.complexStructure (-J ι ℤ) u
theorem similitude_neg_J_iff {k : ProfiniteInt} :
    uᵀ * (-J ι ℤ).map (↑) * u = k • (-J ι ℤ).map (↑) ↔ uᵀ * J ι _ * u = k • J ι _ := by
  simp [Matrix.map_neg, map_intCast_J]
theorem exists_isConjugateFunction_of_ne_zero (similitude : uᵀ * J ι _ * u = cyclotomic σ • J ι _)
    (hf : f ∈ τ.thetaSpace N) (hf' : f' ∈ τ'.thetaSpace N) (ne : f ≠ 0)
    (conj : IsConjugateFunction σ u f f') :
    ∀ g ∈ τ.thetaSpace N, ∃ g' ∈ τ'.thetaSpace N, IsConjugateFunction σ u g g' := by
  intro g hg
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (thetaSpace_le_span_torsionTranslation hf ne hg)
  choose b' image using exists_mulVecModEq (2 * N) u
  let T (b) := torsionTranslation N b (-J ι ℤ)
  have translate (b) : IsConjugateFunction σ u (T b f) (T (b' b) f') :=
    conj.torsionTranslation (similitude_neg_J_iff.2 similitude) hf' (by simp) (image b)
  refine ⟨c.sum fun b a => σ a • T (b' b) f',
    Submodule.sum_smul_mem _ _ fun b _ => torsionTranslation_mem _ hf' (by simp),
    fun d _ _ _ congr => ?_⟩
  simp [Finsupp.sum, ← translate _ d congr, T]
theorem isMarking_of_isConjugateFunction (similitude : uᵀ * J ι _ * u = cyclotomic σ • J ι _)
    (hf' : f' ∈ τ'.thetaSpace (2 ^ 2)) (conj : IsConjugateFunction σ u (τ.thetaBasis 2 · 0) f') :
    IsMarking σ τ τ' u := by
  obtain ⟨c, origin⟩ := Function.ne_iff.1 (τ.unitaryThetaVector_ne_zero even_two (2 • 0))
  have mem := τ.thetaBasis_mem_thetaFunctions even_two
  obtain ⟨g', hg', member⟩ := exists_isConjugateFunction_of_ne_zero similitude (mem 0) hf'
    (τ.thetaBasis_ne_zero 0) conj _ (mem c)
  exact ⟨similitude_neg_J_iff.2 similitude, 2 ^ 2, by decide, _, mem c, g', hg', origin, member⟩
theorem isMarking_one (τ : SiegelSpace ι) : IsMarking 1 τ τ 1 :=
  have mem := τ.thetaBasis_mem_thetaFunctions even_two 0
  isMarking_of_isConjugateFunction (by simp) mem (.refl mem)
theorem isMarking_one_smul (τ : SiegelSpace ι) (γ : symplecticGroup ι ℤ) :
    IsMarking 1 τ (γ • τ) (γ.1.map (↑)) := by
  simpa [SymplecticGroup.mem_iff'.1 γ.2] using (γ • τ).isMarking_one.comap
    (V := γ.1.map (↑)) (τ.isComplexTorusHom_smul γ) (isComplexTorusHom_one _) (by simp)
namespace IsMarking
variable (hu : IsMarking σ τ τ' u)
include hu
theorem similitude : uᵀ * J ι _ * u = cyclotomic σ • J ι _ := similitude_neg_J_iff.1 hu.map_form
theorem isUnit : IsUnit u := IsTorusMarking.isUnit hu τ.isRiemannForm_neg_J.det_ne_zero
theorem mul_inv : u * u⁻¹ = 1 := u.mul_nonsing_inv (u.isUnit_iff_isUnit_det.1 hu.isUnit)
theorem inv_mul : u⁻¹ * u = 1 := mul_eq_one_comm.1 hu.mul_inv
theorem symm : IsMarking σ⁻¹ τ' τ u⁻¹ := IsTorusMarking.symm hu hu.mul_inv
theorem exists_eq_smul_of_isConjugateFunction_theta (even : Even M) {G}
    (hG : G ∈ τ'.thetaSpace (M ^ 2)) (conj : IsConjugateFunction σ u (τ.thetaBasis M · 0) G) :
    let η := thetaShift (u.map (reduce 2))
    ∃ κ : ℂ, G = κ • (τ'.thetaBasis M · (η.raiseLevel M)) := by
  refine exists_eq_smul_thetaBasis even hG fun t => ?_
  obtain ⟨l, image⟩ := exists_mulVecModEq_of_isUnit hu.isUnit (2 * M ^ 2) (-J ι ℤ t)
  have shift : thetaShift (u.map (reduce 2)) t = ↑(l ∘ Sum.inl ⬝ᵥ l ∘ Sum.inr) := by
    have : Invertible (u.map (reduce 2)) := (hu.isUnit.map (reduce 2).mapMatrix).invertible
    rw [thetaShift, inv_mulVec_eq_vec (image.of_dvd (dvd_mul_right 2 _)).symm]
    simp [dotProduct]
  let θ := (τ.thetaBasis M · 0)
  have moved : IsConjugateFunction σ u ((torsionTranslation (M ^ 2) (M • l) (-J ι ℤ)) θ) ((torsionTranslation (M ^ 2) (M • -J ι ℤ t) (-J ι ℤ)) G) :=
    conj.torsionTranslation hu.map_form hG (by simp) (image.nsmul M)
  have scaled : IsConjugateFunction σ u ((torsionTranslation (M ^ 2) (M • l) (-J ι ℤ)) θ) ((-1 : ℂ) ^ (l ∘ Sum.inl ⬝ᵥ l ∘ Sum.inr) • G) := by
    simpa [θ, thetaBasis_zero, torsionTranslation_nsmul τ.theta_mem_thetaFunctions,
      -nsmul_eq_mul] using conj.smul ((-1) ^ (l ∘ Sum.inl ⬝ᵥ l ∘ Sum.inr))
  rw [ThetaChar.stdAddChar_raiseLevel_two even shift]
  exact (moved.symm hu.mul_inv).left_unique (scaled.symm hu.mul_inv)
    (hG.1.twistedTranslation _).continuous (hG.1.smul _).continuous
theorem exists_isConjugateFunction_theta : ∃ κ ≠ (0 : ℂ), IsConjugateFunction σ u (τ.theta · 0)
    (κ • (τ'.unitaryThetaVector 2 · (thetaShift (u.map (reduce 2))))) := by
  obtain ⟨n, n_ne, f, hf, f', hf', f_ne, conj⟩ := hu.exists_isConjugateFunction
  have : NeZero n := ⟨n_ne⟩
  have even := even_two_mul n
  have power {τ : SiegelSpace ι} {f} (hf : f ∈ τ.thetaSpace n) :
      f ^ (4 * n) ∈ τ.thetaSpace ((2 * n) ^ 2) := by
    convert SetLike.pow_mem_graded (4 * n) hf using 2
    ring
  have power_ne : f ^ (4 * n) ≠ 0 := Function.ne_iff.2 ⟨0, by simp [f_ne]⟩
  have mem := τ.thetaBasis_mem_thetaFunctions even 0
  obtain ⟨G, hG, scaled : IsConjugateFunction σ u (τ.thetaBasis (2 * n) · 0) G⟩ :=
    exists_isConjugateFunction_of_ne_zero hu.similitude (power hf) (power hf') power_ne
      (conj.pow _) _ mem
  have G_ne : G ≠ 0 := fun zero => τ.thetaBasis_ne_zero 0 <|
    scaled.left_unique (by simp [zero, IsConjugateFunction]) mem.1.continuous continuous_zero
  let η := thetaShift (u.map (reduce 2))
  obtain ⟨κ, rfl⟩ : ∃ κ : ℂ, G = κ • (τ'.thetaBasis (2 * n) · (η.raiseLevel (2 * n))) :=
    hu.exists_eq_smul_of_isConjugateFunction_theta even hG scaled
  refine ⟨κ, left_ne_zero_of_smul G_ne,
    .symm (σ := σ⁻¹) (fun d _ a' a image => ?_) hu.inv_mul⟩
  obtain ⟨b, close, same⟩ := image.exists_of_dvd (N' := 2 * (2 * n * d) ^ 2) ⟨(2 * n) ^ 2, by ring⟩
  calc σ⁻¹ (κ * τ'.unitaryThetaVector 2 (a' · / d) η) = τ.theta (b · / d) 0 := by
        simpa [thetaBasis_zero, thetaBasis_raiseLevel _ even.two_dvd, Pi.mul_def, mul_div_assoc',
          mul_div_mul_left, n_ne] using scaled.symm hu.mul_inv (2 * n * d) close
    _ = τ.theta (a · / d) 0 := by rw [τ.theta_intCast_div_congr same]
theorem exists_isConjugateFunction_theta_of_reduce_eq_one (two : u.map (reduce 2) = 1) :
    ∃ κ ≠ (0 : ℂ), IsConjugateFunction σ u (τ.theta · 0) (κ • (τ'.theta · 0)) := by
  simpa [two, unitaryThetaVector, ThetaChar.toReal_zero, unitaryTheta_zero_left] using
    hu.exists_isConjugateFunction_theta
theorem proportional_thetaNull (congr : u.map (reduce (2 * M ^ 2)) = 1) :
    Proportional (τ'.thetaNull M) (σ ∘ τ.thetaNull M) :=
  have ⟨κ, ne, conj⟩ := hu.exists_isConjugateFunction_theta_of_reduce_eq_one
    (map_reduce_eq_one_of_dvd (dvd_mul_right ..) congr)
  ⟨κ, ne, funext fun c => conj M (a := fun s => (c s).val) (by simp [MulVecModEq, congr])⟩
section
variable (even : Even M)
include even
theorem exists_isConjugateFunction_torsionTranslation :
    letI η := (thetaShift (u.map (reduce 2))).raiseLevel M
    ∃ κ ≠ (0 : ℂ), ∀ (c : ThetaChar ι M) ⦃c'⦄, MulVecModEq (2 * M ^ 2) u (fun s => (c s).val) c' →
      IsConjugateFunction σ u (τ.thetaBasis M · c) (κ • (torsionTranslation (M ^ 2) c' (-J ι ℤ)) (τ'.thetaBasis M · η)) := by
  obtain ⟨κ, ne, law⟩ := hu.exists_isConjugateFunction_theta
  let η := (thetaShift (u.map (reduce 2))).raiseLevel M
  have conj : IsConjugateFunction σ u (τ.thetaBasis M · 0) (κ • (τ'.thetaBasis M · η)) := by
    simpa only [η, thetaBasis_zero, thetaBasis_raiseLevel _ even.two_dvd] using! law.comp_nsmul M
  refine ⟨κ, ne, fun c c' image => ?_⟩
  rw [← τ.torsionTranslation_thetaBasis_zero, ← map_smul]
  exact conj.torsionTranslation hu.map_form
    (Submodule.smul_mem _ κ (thetaBasis_mem_thetaFunctions even η)) (by simp) image
theorem exists_isConjugateFunction_thetaBasis : ∃ κ ≠ (0 : ℂ),
    ∃ (n : ThetaChar ι M → ℕ) (p : ThetaChar ι M → _), p.Surjective ∧ ∀ c, IsConjugateFunction σ u
      (τ.thetaBasis M · c) ((κ * thetaRootOfUnity M ^ n c) • (τ'.thetaBasis M · (p c))) := by
  obtain ⟨κ, ne, conj⟩ := hu.exists_isConjugateFunction_torsionTranslation even
  let η := (thetaShift (u.map (reduce 2))).raiseLevel M
  choose c' image using
    fun c : ThetaChar ι M => exists_mulVecModEq (2 * M ^ 2) u fun s => (c s).val
  choose n translate using fun c => τ'.exists_torsionTranslation_thetaBasis_eq (c' c) η
  have reduced (c) : (↑) ∘ c' c = u.map (reduce M) *ᵥ c := by
    rw [← (image c).of_dvd ⟨2 * M, by ring⟩]
    exact congrArg _ (funext (by simp))
  have onto := mulVec_surjective_iff_isUnit.2 (hu.isUnit.map (reduce M).mapMatrix)
  refine ⟨κ, ne, n, (η + u.map (reduce M) *ᵥ ·), (add_left_surjective η).comp onto, fun c => ?_⟩
  have moved : IsConjugateFunction σ u (τ.thetaBasis M · c) (κ • (torsionTranslation (M ^ 2) (c' c) (-J ι ℤ)) (τ'.thetaBasis M · η)) :=
    conj c (image c)
  simpa only [translate, reduced, smul_smul] using moved
theorem exists_mem_thetaFunctions :
    ∀ f ∈ τ.thetaSpace (M ^ 2), ∃ f' ∈ τ'.thetaSpace (M ^ 2), IsConjugateFunction σ u f f' := by
  obtain ⟨κ, -, n, p, -, conj⟩ := hu.exists_isConjugateFunction_thetaBasis even
  exact exists_isConjugateFunction_of_ne_zero hu.similitude
    (thetaBasis_mem_thetaFunctions even 0)
    (Submodule.smul_mem _ _ (thetaBasis_mem_thetaFunctions even (p 0))) (τ.thetaBasis_ne_zero 0)
    (conj 0)
theorem exists_isConjugateFunction_thetaBasis_of_reduce_eq_one
    (level : u.map (reduce (2 * M ^ 2)) = 1) : ∃ κ ≠ (0 : ℂ),
      ∀ c, IsConjugateFunction σ u (τ.thetaBasis M · c) (κ • (τ'.thetaBasis M · c)) := by
  obtain ⟨κ, ne, conj⟩ := hu.exists_isConjugateFunction_torsionTranslation even
  have zero : (thetaShift (u.map (reduce 2))).raiseLevel M = 0 := funext <| by
    simp [map_reduce_eq_one_of_dvd (dvd_mul_right ..) level, ThetaChar.raiseLevel]
  refine ⟨κ, ne, fun c => ?_⟩
  rw [← τ'.torsionTranslation_thetaBasis_zero, ← zero]
  exact conj c (by simp [MulVecModEq, level])
end
theorem trans (hu' : IsMarking σ' τ' τ'' u') : IsMarking (σ' * σ) τ τ'' (u' * u) :=
  have ⟨f', hf', first⟩ :=
    hu.exists_mem_thetaFunctions even_two _ (thetaBasis_mem_thetaFunctions even_two 0)
  have ⟨_, hf'', second⟩ := hu'.exists_mem_thetaFunctions even_two f' hf'
  isMarking_of_isConjugateFunction
    (by simp [↓pullback_mul, hu'.similitude, hu.similitude, mul_smul]) hf'' (first.trans second)
end IsMarking
end SiegelSpace
end

-- Lib.Theta.Transformation.Law
section
open Matrix Heisenberg
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace SiegelSpace
variable (τ : SiegelSpace ι) (γ : symplecticGroup ι ℤ)
theorem exists_theta_eq_mul_unitaryTheta : ∃ κ ≠ 0, ∀ x, τ.theta x 0 =
    κ * (γ • τ).unitaryTheta (thetaShift (γ.1.map (↑))).toReal (γ.1.map (↑) *ᵥ x) := by
  obtain ⟨κ, ne, conj⟩ := (τ.isMarking_one_smul γ).exists_isConjugateFunction_theta
  use κ, ne
  intro x
  simpa [Function.comp_def] using! conj.map_eq_of_continuous
    (continuous_theta_comp continuous_const continuous_id)
    (((γ • τ).isHolomorphicSection_unitaryTheta _).smul _).continuous x
def thetaMultiplier : ℂ := (τ.exists_theta_eq_mul_unitaryTheta γ).choose
theorem thetaMultiplier_ne_zero : τ.thetaMultiplier γ ≠ 0 :=
  (τ.exists_theta_eq_mul_unitaryTheta γ).choose_spec.1
theorem unitaryTheta_smul (c x : ι ⊕ ι → ℝ) : τ.unitaryTheta c x =
    τ.thetaMultiplier γ * twistedTranslation (-J ι ℤ) (γ.1.map (↑) *ᵥ c)
      ((γ • τ).unitaryTheta (thetaShift (γ.1.map (↑))).toReal) (γ.1.map (↑) *ᵥ x) := by
  let V x := (γ • τ).unitaryTheta (thetaShift (γ.1.map (↑))).toReal (γ.1.map (↑) *ᵥ x)
  have law : ∀ x, τ.theta x 0 = τ.thetaMultiplier γ * V x :=
    (τ.exists_theta_eq_mul_unitaryTheta γ).choose_spec.2
  have form : γ.1ᵀ * -J ι ℤ * γ.1 = -J ι ℤ := by simp [SymplecticGroup.mem_iff'.1 γ.2]
  calc τ.unitaryTheta c x
    _ = τ.thetaMultiplier γ * twistedTranslation (-J ι ℤ) c V x := by
      simp only [unitaryTheta_eq_twistedTranslation τ, twistedTranslation_apply, law, mul_left_comm]
    _ = _ := by rw [← form, twistedTranslation_comp, form]
omit τ in
theorem exists_unitaryThetaVector_eq_thetaMultiplier_mul {M : ℕ} [NeZero M] (even : Even M)
    (c : ThetaChar ι M) : ∃ (ζ : rootsOfUnity (2 * M ^ 2) ℂ) (c' : ThetaChar ι M),
      ∀ (τ : SiegelSpace ι) x, τ.unitaryThetaVector M x c =
        τ.thetaMultiplier γ * (ζ : ℂˣ) * (γ • τ).unitaryThetaVector M (γ.1.map (↑) *ᵥ x) c' := by
  let η := (thetaShift (γ.1.map (↑))).raiseLevel M
  obtain ⟨l, -, hl⟩ := c.exists_toReal_eq_div
  obtain ⟨k, translate⟩ := exists_twistedTranslation_unitaryThetaVector_eq (γ.1 *ᵥ l) η
  refine ⟨rootsOfUnity.mkOfPowEq _ (thetaRootOfUnity_zpow_pow k), η + (↑) ∘ (γ.1 *ᵥ l),
    fun τ x => ?_⟩
  calc τ.unitaryTheta c.toReal x
    _ = τ.thetaMultiplier γ * twistedTranslation (-J ι ℤ) ((γ.1 *ᵥ l) · / M)
        ((γ • τ).unitaryThetaVector M · η) (γ.1.map (↑) *ᵥ x) := by
      simp only [τ.unitaryTheta_smul γ, hl, map_intCast_mulVec_div, unitaryThetaVector, η,
        ThetaChar.toReal_raiseLevel even.two_dvd]
    _ = _ := by simp [translate, mul_assoc]
end SiegelSpace
end
end

-- Lib.Theta.Transformation.EvenLevel
section
open Complex Matrix
open scoped Real
noncomputable section
open symplecticGroup
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ}
variable (ι M) in
def thetaNullStabilizer : Subgroup (symplecticGroup ι ℤ) where
  carrier := {γ | γ ∈ congruenceSubgroup ι (2 * M) ∧ ∀ (τ : SiegelSpace ι) (l : ι ⊕ ι → ℤ),
    τ.theta ((γ.1 *ᵥ l) · / M) = τ.theta (l · / M)}
  mul_mem' hγ hδ := ⟨mul_mem hγ.1 hδ.1, by simp [← mulVec_mulVec, hγ.2, hδ.2]⟩
  one_mem' := ⟨one_mem _, by simp⟩
  inv_mem' {γ} hγ :=
    ⟨inv_mem hγ.1, fun τ l => by simpa [← Submonoid.coe_mul] using (hγ.2 τ (γ⁻¹.1 *ᵥ l)).symm⟩
variable [NeZero M]
theorem congruenceSubgroup_le_thetaNullStabilizer :
    congruenceSubgroup ι (2 * M ^ 2) ≤ thetaNullStabilizer ι M := fun γ hγ =>
  ⟨MonoidHom.congruenceSubgroup_anti ⟨M, by ring⟩ hγ, fun τ l => τ.theta_intCast_div_congr <| by
    rw [intCast_comp_mulVec, show γ.1.map ((↑) : ℤ → ZMod (2 * M ^ 2)) = 1 from hγ, one_mulVec]⟩
namespace SiegelSpace
variable (τ : SiegelSpace ι) {γ : symplecticGroup ι ℤ} (hγ : γ ∈ thetaNullStabilizer ι M)
include hγ
theorem unitaryThetaVector_smul (x : ι ⊕ ι → ℝ) :
    τ.unitaryThetaVector M x = τ.thetaMultiplier γ • (γ • τ).unitaryThetaVector M
      (γ.1.map (↑) *ᵥ x) := by
  ext c
  have zero : thetaShift (γ.1.map (↑)) = 0 :=
    (congrArg _ (MonoidHom.congruenceSubgroup_anti (dvd_mul_right ..) hγ.1)).trans thetaShift_one
  obtain ⟨l, -, toReal_eq⟩ := c.exists_toReal_eq_div
  have same : (γ • τ).theta (γ.1.map (↑) *ᵥ c.toReal) = (γ • τ).theta c.toReal := by
    rw [toReal_eq, map_intCast_mulVec_div, hγ.2]
  rw [unitaryThetaVector, τ.unitaryTheta_smul γ, zero, twistedTranslation_unitaryTheta]
  simp [unitaryThetaVector, unitaryTheta, same, ThetaChar.toReal_zero, symplecticPhase]
theorem proportional_thetaNull_smul : Proportional (τ.thetaNull M) ((γ • τ).thetaNull M) :=
  .symm ⟨_, τ.thetaMultiplier_ne_zero γ, by simpa using τ.unitaryThetaVector_smul hγ 0⟩
end SiegelSpace
end
end

-- Lib.Theta.Transformation.ConstantBound
section
open Complex Matrix MeasureTheory
open scoped Real
noncomputable section
variable {ι : Type} [Fintype ι]
namespace SiegelSpace
variable (τ : SiegelSpace ι)
theorem isPeriodic_norm_theta : TorusFourier.IsPeriodic (‖τ.theta · 0‖) := by
  classical
  exact Heisenberg.isPeriodic_norm τ.theta_mem_thetaFunctions
theorem continuous_theta_zero : Continuous (τ.theta · 0) :=
  continuous_theta_comp continuous_const continuous_id
def thetaMax : ℝ := ⨆ x, ‖τ.theta x 0‖
theorem norm_theta_le_thetaMax (x : ι ⊕ ι → ℝ) : ‖τ.theta x 0‖ ≤ τ.thetaMax :=
  le_ciSup (τ.isPeriodic_norm_theta.isCompact_range τ.continuous_theta_zero.norm).bddAbove x
theorem one_le_thetaMax : 1 ≤ τ.thetaMax := τ.one_le_of_norm_theta_le τ.norm_theta_le_thetaMax
theorem thetaMax_pos : 0 < τ.thetaMax := one_pos.trans_le τ.one_le_thetaMax
variable {τ} in
theorem thetaMax_le_of_imPart_lower_bound {K : ℝ} (hK : 1 ≤ K)
    (lower : ∀ v : ι → ℝ, v ⬝ᵥ v ≤ K * (v ⬝ᵥ τ.imPart *ᵥ v)) :
    τ.thetaMax ≤ (9 * K) ^ Fintype.card ι := by
  refine ciSup_le fun x ↦ ?_
  have pos : 0 < K⁻¹ := by positivity
  obtain ⟨b, hb, sum_le, le⟩ := Real.exists_summable_gaussian_translate_le (ι := ι) pos 0 (1 / 2)
  let y := x + Int.cast ∘ fun s ↦ -round (x s)
  have short : ‖y ∘ .inl‖ ≤ 1 / 2 := (pi_norm_le_iff_of_nonneg one_half_pos.le).2 fun i ↦ by
    simpa [y, sub_eq_add_neg] using abs_sub_round (x (.inl i))
  have term_le (n) : ‖τ.thetaTerm y 0 n‖ ≤ b n := by
    grw [← le (fun v ↦ (inv_mul_le_iff₀ (by positivity)).2 (lower v)) n _ short, norm_thetaTerm]
    simp [Matrix.gaussian, add_comm, Function.comp_def, Pi.add_def]
  have exponent : (0 + K⁻¹) ^ 2 / (4 * K⁻¹) + K⁻¹ * (1 / 2) ≤ 1 := by
    field_simp
    linarith
  calc ‖τ.theta x 0‖ = ‖τ.theta y 0‖ := (τ.isPeriodic_norm_theta _ x).symm
    _ ≤ (Real.exp 1 * (1 + 2 * K)) ^ Fintype.card ι := by
        grw [theta, tsum_of_norm_bounded hb.hasSum term_le, sum_le, exponent, div_inv_eq_mul]
    _ ≤ _ := by
        gcongr ?_ ^ _
        grw [Real.exp_one_lt_three]
        linarith
variable [DecidableEq ι]
theorem thetaMax_le_mul_one_add_pow {c : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (entry_le : ∀ i j, |τ.complexStructure i j| ≤ c * r) :
    τ.thetaMax ≤ (9 * (1 + Fintype.card ι * c)) ^ Fintype.card ι * (1 + r) ^ Fintype.card ι := by
  have trace_le : τ.imPart⁻¹.trace ≤ Fintype.card ι • (c * r) :=
    Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ by
      simpa [τ.complexStructure_eq_fromBlocks rfl rfl]
        using le_of_abs_le (entry_le (.inl i) (.inr i))
  rw [← mul_pow, mul_assoc]
  refine thetaMax_le_of_imPart_lower_bound (by bound) fun v ↦ ?_
  have form_nonneg : 0 ≤ v ⬝ᵥ τ.imPart *ᵥ v := τ.posDef_im.posSemidef.dotProduct_mulVec_nonneg v
  calc v ⬝ᵥ v ≤ τ.imPart⁻¹.trace * (v ⬝ᵥ τ.imPart *ᵥ v) := by
        simpa using! τ.posDef_im.dotProduct_mulVec_le_trace_mul PosSemidef.one v
    _ ≤ _ := by grw [trace_le, nsmul_eq_mul, ← mul_assoc, ← le_add_of_nonneg_left zero_le_one,
        ← le_add_of_nonneg_left zero_le_one]
variable (γ : symplecticGroup ι ℤ)
theorem norm_theta_eq_norm_thetaMultiplier_mul (x : ι ⊕ ι → ℝ) :
    ‖τ.theta x 0‖ = ‖τ.thetaMultiplier γ‖ *
      ‖(γ • τ).theta (γ.1.map (↑) *ᵥ x + (thetaShift (γ.1.map (↑))).toReal) 0‖ := by
  simpa [twistedTranslation_unitaryTheta, symplecticPhase, norm_exp, add_comm] using
    (have eqStep1 := τ.unitaryTheta_smul γ x 0; congr(‖($eqStep1)‖))
theorem thetaMax_smul : τ.thetaMax = ‖τ.thetaMultiplier γ‖ * (γ • τ).thetaMax := by
  have onto : Function.Surjective (γ.1.map (↑) *ᵥ · + (thetaShift (γ.1.map (↑))).toReal) :=
    (add_right_surjective _).comp
      (bijective_mulVec_map_intCast (SymplecticGroup.symplectic_det γ.2).ne_zero).surjective
  simp only [thetaMax, τ.norm_theta_eq_norm_thetaMultiplier_mul γ,
    ← Real.mul_iSup_of_nonneg (norm_nonneg _), onto.iSup_comp (‖(γ • τ).theta · 0‖)]
theorem integral_norm_theta_sq :
    ∫ x in Set.Icc 0 1, ‖τ.theta x 0‖ ^ 2 = (√((2 : ℝ) • τ.imPart).det)⁻¹ := by
  let G := ((2 : ℝ) • τ.imPart).gaussian
  have posDef : ((2 : ℝ) • τ.imPart).PosDef := τ.posDef_im.smul two_pos
  have split : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ ι ↦ ℝ).symm
      ((volume.restrict (Set.Icc 0 1)).prod (volume.restrict (Set.Icc 0 1)))
      (volume.restrict (Set.Icc 0 1)) := by
    simpa only [← Measure.restrict_pi_pi, Set.pi_univ_Icc] using!
      measurePreserving_sumPiEquivProdPi_symm fun _ ↦ volume.restrict (Set.Icc (0 : ℝ) 1)
  calc _ = ∫ a in Set.Icc 0 1, ∫ b in Set.Icc 0 1, ‖τ.theta (a ⊕ᵥ b) 0‖ ^ 2 :=
        (split.integral_comp' (‖τ.theta · 0‖ ^ 2)).symm.trans <| integral_prod _ <|
          split.integrable_comp_of_integrable (τ.continuous_theta_zero.norm.pow 2).integrableOn_Icc
    _ = ∫ a in Set.Icc 0 1, ∑' n, ‖τ.thetaTerm (a ⊕ᵥ 0) 0 n‖ ^ 2 := by
        simp [← TorusFourier.integral_norm_tsum_sq (τ.summable_thetaTerm ..),
          theta_elim_eq_mul_tsum]
    _ = ∫ a : ι → ℝ in Set.Icc 0 1, ∑' n : ι → ℤ, G fun j ↦ a j + n j := by
        simp [G, gaussian, norm_thetaTerm, ← Real.exp_nat_mul, smul_mulVec, Pi.add_def,
          Function.comp_def, add_comm, mul_left_comm]
    _ = ∫ u, G u := Real.integral_cube_tsum_translate posDef.integrable_gaussian
    _ = _ := posDef.integral_gaussian
theorem integral_norm_theta_mulVec_add_sq {A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ} (unit : IsUnit A) (v) :
    ∫ x in Set.Icc 0 1, ‖τ.theta (A.map (↑) *ᵥ x + v) 0‖ ^ 2 = (√((2 : ℝ) • τ.imPart).det)⁻¹ := by
  have periodic : TorusFourier.IsPeriodic (‖τ.theta · 0‖ ^ 2) :=
    fun l ↦ (τ.isPeriodic_norm_theta l).comp (· ^ 2)
  rw [periodic.integral_comp_mulVec_add unit, integral_norm_theta_sq]
theorem norm_det_tangentMap : ‖(τ.tangentMap γ).det‖ = ‖τ.thetaMultiplier γ‖ ^ 2 := by
  let r (τ : SiegelSpace ι) := √((2 : ℝ) • τ.imPart).det
  have r_ne : r τ ≠ 0 := Real.sqrt_ne_zero'.2 (τ.posDef_im.smul two_pos).det_pos
  have means : (r τ)⁻¹ = ‖τ.thetaMultiplier γ‖ ^ 2 * (r (γ • τ))⁻¹ := by
    simp only [r, ← τ.integral_norm_theta_sq, τ.norm_theta_eq_norm_thetaMultiplier_mul γ,
      mul_pow, integral_const_mul, integral_norm_theta_mulVec_add_sq _ (SymplecticGroup.isUnit γ)]
  have scales : r (γ • τ) = ‖(τ.tangentMap γ).det‖ * r τ := by
    simp [r, det_imPart_smul, mul_left_comm]
  rw [scales] at means
  grind
theorem det_imPart_smul_le_thetaMax_pow_mul_det :
    (γ • τ).imPart.det ≤ τ.thetaMax ^ 4 * τ.imPart.det := by
  grw [det_imPart_smul, norm_det_tangentMap, ← pow_mul, τ.thetaMax_smul γ, ← one_le_thetaMax,
    mul_one]
  exact τ.posDef_im.det_pos.le
end SiegelSpace
end
end

-- Lib.Theta.Torus.Point
section
open Matrix
noncomputable section
namespace SiegelSpace
variable {κ κ' : Type}
def IsTorsionPoint (x : κ → ℝ) : Prop := ∃ q : κ → ℚ, x = (↑) ∘ q
theorem isTorsionPoint_intCast (l : κ → ℤ) : IsTorsionPoint ((↑) ∘ l) :=
  ⟨(↑) ∘ l, funext fun _ => (Rat.cast_intCast _).symm⟩
theorem isTorsionPoint_div (l : κ → ℤ) (N : ℕ) : IsTorsionPoint fun s ↦ (l s / N : ℝ) :=
  ⟨fun s ↦ l s / N, funext fun _ ↦ by simp⟩
theorem IsTorsionPoint.intMulVec [Fintype κ] {x : κ → ℝ} (hx : IsTorsionPoint x)
    (φ : Matrix κ' κ ℤ) : IsTorsionPoint (φ.map (↑) *ᵥ x) := by
  obtain ⟨q, rfl⟩ := hx
  exact ⟨φ.map (↑) *ᵥ q, funext fun s => by simp [mulVec, dotProduct]⟩
variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] (τ : SiegelSpace ι)
theorem thetaBasis_four_ne_zero (x : ι ⊕ ι → ℝ) : τ.thetaBasis 4 x ≠ 0 :=
  τ.unitaryThetaVector_ne_zero (by decide) _
end SiegelSpace
end
end

-- Lib.LFunction.Hecke.ArakelovClassGroup
section
open MeasureTheory Module NumberField.Divisor NumberField.InfinitePlace
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
variable (K) in
abbrev ArakelovDivisor := Divisor K × (InfinitePlace K → ℝ)
instance : MeasurableSpace (Divisor K) := ⊤
instance : MeasurableAdd (ArakelovDivisor K) where
  measurable_const_add D := (measurable_const_add D.1).prodMap (measurable_const_add D.2)
  measurable_add_const D := (measurable_add_const D.1).prodMap (measurable_add_const D.2)
instance : MeasurableNeg (ArakelovDivisor K) := ⟨measurable_neg.prodMap measurable_neg⟩
variable (K) in
noncomputable abbrev ArakelovDivisor.haar : Measure (ArakelovDivisor K) :=
  .prod .count ((2 ^ finrank ℚ K : NNReal) • volume)
instance : (ArakelovDivisor.haar K).IsNegInvariant := ⟨((Measure.measurePreserving_neg _).prod
  ((Measure.measurePreserving_neg _).smul_measure _)).map_eq⟩
variable (K) in
noncomputable def ArakelovDivisor.principal : Additive Kˣ →+ ArakelovDivisor K :=
  (Divisor.principal K).prod <|
    -.mk' (fun x w => Real.log (w x.toMul)) fun _ _ => funext fun _ => by simp [Real.log_mul]
variable (K) in
abbrev ArakelovClassGroup := ArakelovDivisor K ⧸ (ArakelovDivisor.principal K).range
namespace ArakelovClassGroup
variable (D : ArakelovClassGroup K)
noncomputable def degree : ArakelovClassGroup K →+ ℝ :=
  let dilation : (InfinitePlace K → ℝ) →+ ℝ :=
    .mk' (fun u => ∑ w, w.mult * u w) (by simp [mul_add, Finset.sum_add_distrib])
  QuotientAddGroup.lift _ (Divisor.degree.coprod dilation) <| by
    rintro _ ⟨x, rfl⟩
    simp [ArakelovDivisor.principal, degree_principal, dilation, ← prod_eq_abs_norm, Real.log_prod,
      -Rat.cast_abs]
theorem degree_mk (E : ArakelovDivisor K) :
    degree (K := K) E = E.1.degree + ∑ w, w.mult * E.2 w := rfl
theorem exists_degree_mk_eq (a : Divisor K) (t : ℝ) :
    ∃ E : ArakelovDivisor K, E.1 = a ∧ degree (K := K) E = t :=
  ⟨(a, fun _ => (t - a.degree) / finrank ℚ K), rfl, by simp [degree_mk, ← Finset.sum_mul,
    ← Nat.cast_sum, sum_mult_eq, mul_div_cancel₀, finrank_pos.ne']⟩
noncomputable def logCovolume : ℝ := Real.log √|(discr K : ℝ)| - degree D
theorem measurable_logCovolume : Measurable (logCovolume (K := K)) := by
  refine .const_sub (measurable_from_quotient.2 ?_) _
  change Measurable fun E : ArakelovDivisor K => E.1.degree + ∑ w, w.mult * E.2 w
  fun_prop
variable (K) in
noncomputable def canonical : ArakelovClassGroup K :=
  QuotientAddGroup.mk (ofIdeal (differentIdeal ℤ (𝓞 K)), 0)
@[simp] theorem logCovolume_canonical_sub : (canonical K - D).logCovolume = -D.logCovolume := by
  have degree_eq : degree (canonical K) = Real.log |(discr K : ℝ)| := by
    simp [canonical, degree_mk, degree_ofIdeal, FractionalIdeal.coeIdeal_absNorm,
      absNorm_differentIdeal K]
  rw [logCovolume, logCovolume, map_sub, degree_eq, Real.log_sqrt (abs_nonneg _)]
  ring
end ArakelovClassGroup
end NumberField
end

-- Lib.Height.Hypersurface
section
open MvPolynomial NumberField Real
namespace NumberField
variable {σ F : Type*} [Field F] [NumberField F]
def HasBoundedHeightRelation (D : ℕ) (H : ℝ) (t : σ → F) : Prop :=
  ∃ P : MvPolynomial σ F, P ≠ 0 ∧ P.totalDegree ≤ D ∧ (∀ a, absLogHeight₁ (P.coeff a) ≤ H) ∧
    eval t P = 0
theorem HasBoundedHeightRelation.mono {t : σ → F} {D D' : ℕ} {H H' : ℝ}
    (h : HasBoundedHeightRelation D H t) (hD : D ≤ D')
    (hH : H ≤ H') : HasBoundedHeightRelation D' H' t := by
  obtain ⟨P, ne_zero, degree_le, height_le, eval_eq⟩ := h
  exact ⟨P, ne_zero, degree_le.trans hD, fun a ↦ (height_le a).trans hH, eval_eq⟩
theorem hasBoundedHeightRelation_of_dotProduct_eq_zero {ι : Type*} [Fintype ι] {e : ι → σ →₀ ℕ}
    (he : e.Injective) {D : ℕ} {H : ℝ} (degree_le : ∀ i, (e i).degree ≤ D) {t : σ → F} {c : ι → F}
    (hc : c ≠ 0) (height_le : absLogHeight c ≤ H)
    (relation : c ⬝ᵥ (fun i ↦ eval t (monomial (e i) 1)) = 0) : HasBoundedHeightRelation D H t := by
  classical
  obtain ⟨j, hj : c j ≠ 0⟩ := Function.ne_iff.1 hc
  let P : MvPolynomial σ F := ∑ i, monomial (e i) (c i / c j)
  have coeff_eq (i) : P.coeff (e i) = c i / c j := by simp [P, coeff_monomial, he.eq_iff]
  refine ⟨P, fun P_eq ↦ by simpa [P_eq, hj] using coeff_eq j, totalDegree_finsetSum_le fun i _ ↦
    (totalDegree_monomial_le ..).trans (degree_le i), fun a ↦ ?_, ?_⟩
  · grw [← height_le]
    obtain ⟨i, rfl⟩ | ne := em (∃ i, e i = a)
    · exact coeff_eq i ▸ absLogHeight₁_div_le_absLogHeight c i j
    · simp [P, coeff_monomial, not_exists.1 ne, absLogHeight_nonneg]
  · simpa [P, dotProduct, eval_monomial, div_mul_eq_mul_div, ← Finset.sum_div, hj] using relation
theorem HasBoundedHeightRelation.absLogHeight₁_le {H : ℝ} {t : F}
    (h : HasBoundedHeightRelation 1 H fun _ : Unit ↦ t) :
    absLogHeight₁ t ≤ 2 * H := by
  obtain ⟨P, ne_zero, degree_le, height_le, root⟩ := h
  let Q := uniqueAlgEquiv F Unit P
  have coeff_le (n) : absLogHeight₁ (Q.coeff n) ≤ H := coeff_uniqueAlgEquiv F P n ▸ height_le _
  have Q_degree : Q.natDegree ≤ 1 :=
    aeval_natDegree_le P degree_le (fun _ ↦ .X) fun _ ↦ Polynomial.natDegree_X_le
  have Q_root : Q.IsRoot t := (eval₂_const_uniqueAlgEquiv ..).trans root
  grw [Q.absLogHeight₁_le_of_isRoot (EmbeddingLike.map_ne_zero_iff.2 ne_zero) Q_root Q_degree,
    affineAbsLogHeight_le_sum, coeff_le]
  simp [two_mul]
theorem cardLE_of_forall_hasBoundedHeightRelation {k κ : ℕ} {U : Set ℚ} {H : ℝ} (hk : k ≠ 0)
    (hH : 1 ≤ H) (relation : ∀ t : Fin k → ℚ, (∀ j, t j ∈ U) → HasBoundedHeightRelation κ H t) :
    U.CardLE (exp (49 * (κ + 1) ^ k * H)) := by
  obtain ⟨S, card_S, mem_S⟩ := exists_finset_card_le_of_coeff_le ℚ (Fin k) κ (H := H) (by linarith)
  let relations := {P ∈ S | P ≠ 0 ∧ P.totalDegree ≤ κ}
  have product_ne : ∏ P ∈ relations, P ≠ 0 := by simp [Finset.prod_eq_zero_iff, relations]
  have product_le : (∏ P ∈ relations, P).totalDegree ≤ S.card * κ := by
    grw [totalDegree_finsetProd, Finset.sum_le_card_nsmul _ _ κ (by simp [relations]),
      Finset.card_filter_le, smul_eq_mul]
  have vanish (t : Fin k → ℚ) (ht : ∀ j, t j ∈ U) : eval t (∏ P ∈ relations, P) = 0 := by
    obtain ⟨P, ne_zero, degree_le, height_le, root⟩ := relation t ht
    have mem : P ∈ relations :=
      Finset.mem_filter.2 ⟨mem_S P degree_le height_le, ne_zero, degree_le⟩
    rw [map_prod, Finset.prod_eq_zero mem root]
  have card_U : U.CardLE (S.card * κ : ℕ) := by
    rw [Set.cardLE_natCast_iff]
    grw [encard_le_totalDegree_of_eval_eq_zero product_ne vanish, product_le]
  set T : ℝ := (κ + 1) ^ k
  have S_le : S.card ≤ exp (48 * T * H) := by
    grw [card_S, show H + 2 ≤ 3 * H by linarith]
    simp [T]
    linarith
  have κ_le : κ ≤ exp (T * H) := by
    grw [← add_one_le_exp, ← hH]
    linarith [show κ + 1 ≤ T from le_self_pow₀ (by simp) hk]
  refine card_U.mono subset_rfl ?_
  grw [Nat.cast_mul, S_le, κ_le, ← exp_add]
  exact exp_le_exp.2 (by linarith)
end NumberField
end
