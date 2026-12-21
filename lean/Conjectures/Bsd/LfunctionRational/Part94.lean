import Conjectures.Bsd.LfunctionRational.Part19
import Conjectures.Bsd.LfunctionRational.Part91
import Conjectures.Bsd.LfunctionRational.Part92
import Conjectures.Bsd.LfunctionRational.Part93
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic.Ring

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Adams -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

universe u v

section
variable {R : Type u} [Ring R] {S : Type v} [Ring S]



def adams : ℕ → R → R → R
  | 0, _, _ => 2
  | 1, x, _ => x
  | n+2, x, z => x * adams (n+1) x z - z * adams n x z

variable (n : ℕ) (x z : R)

@[simp] theorem adams_zero : adams 0 x z = 2 := adams.eq_1 ..
@[simp] theorem adams_one : adams 1 x z = x := adams.eq_2 ..
theorem adams_add_two :
    adams (n+2) x z = x * adams (n+1) x z - z * adams n x z := adams.eq_3 ..

theorem adams_two : adams 2 x z = x*x - z*2 := by rw [adams_add_two]; simp

theorem map_adams {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) :
    f (adams n x z) = adams n (f x) (f z) := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [adams_zero, map_ofNat]
  | one => simp
  | more n h h' => simp only [adams_add_two, map_sub, map_mul, h, h']

theorem Commute.adams_right (n : ℕ) {a x z : R} (hx : Commute a x) (hz : Commute a z) :
    Commute a (adams n x z) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [adams_zero]; exact .ofNat_right ..
  | one => simpa
  | more n h h' => rw [adams_add_two]; exact (hx.mul_right h').sub_right (hz.mul_right h)
end

section
variable {R : Type u} [CommRing R]

theorem adams_roots (n : ℕ) (a b : R) : adams n (a+b) (a*b) = a^n + b^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [one_add_one_eq_two]
  | one => simp
  | more n h h' =>
    rw [adams_add_two, h, h']
    ring

theorem adams_scale (n : ℕ) (r x z : R) :
    adams n (r*x) (r^2*z) = r^n * adams n x z := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h h' =>
    rw [adams_add_two, h, h', adams_add_two]
    ring

theorem adams_stride (x z : R) (k n : ℕ) :
    adams (k+n+n) x z = adams n x z * adams (k+n) x z - z^n * adams k x z := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero => simp; ring
  | one => simpa using adams_add_two k x z
  | more n h h' =>
    calc
      _ = x * adams (k+1+(n+1)+(n+1)) x z - z * adams (k+2+n+n) x z := by
        rw [show k+(n+2)+(n+2)=k+2+n+n+2 by omega, adams_add_two,
          show k+1+(n+1)+(n+1)=k+2+n+n+1 by omega]
      _ = _ := by
        rw [h', h, show k+1+(n+1)=k+(n+2) by omega, show k+2+n=k+(n+2) by omega,
          adams_add_two k, adams_add_two n]
        ring

theorem adams_mul (m n : ℕ) (x z : R) :
    adams (m*n) x z = adams n (adams m x z) (z^m) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h h' =>
    rw [adams_add_two n, show m*(n+2)=m*n+m+m by ring, adams_stride, h,
      show m*n+m=m*(n+1) by ring, h']
end
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Hinge -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Spot
open GL2 Amp

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v : Spot K (some p))

def iw : Subgroup (GL2 v.F) where
  carrier := {x | x ∈ v.ballG ∧ ‖x.c‖ < 1}
  one_mem' := ⟨v.ballG.one_mem, by simp⟩
  mul_mem' := by
    rintro x y ⟨hx,cx⟩ ⟨hy,cy⟩
    refine ⟨v.ballG.mul_mem hx hy, ?_⟩
    rw [mul_c]
    apply (IsUltrametricDist.norm_add_le_max ..).trans_lt
    rw [norm_mul, norm_mul]
    exact max_lt
      (lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (mem_ballG.mp hy).1) cx)
      (lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (mem_ballG.mp hx).2.2.2.1) cy)
  inv_mem' := by
    rintro x ⟨hx,cx⟩
    refine ⟨v.ballG.inv_mem hx, ?_⟩
    simpa [inv_c, (mem_ballG.mp hx).2.2.2.2]

lemma mem_iw {x} : x ∈ v.iw ↔ x ∈ v.ballG ∧ ‖x.c‖ < 1 := Iff.rfl

lemma iw_le : v.iw ≤ v.ballG := fun _ h => h.1

lemma iw_open : IsOpen (v.iw : Set (GL2 v.F)) :=
  v.ballG_open.inter (isOpen_lt
    GL2.continuous_c.norm (continuous_const (y := 1)))

lemma iw_compact : IsCompact (v.iw : Set (GL2 v.F)) :=
  v.ballG_compact.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ v.iw_open) v.iw_le

def eI : Amp (GL2 (Ade K)) := (Amp.sub v.iw).push v.place.postG

def U : Amp (GL2 (Ade K)) :=
  v.rootQ • (v.eI * point (diagA v.P) * v.eI)

def CI (k n : ℕ) : Amp (GL2 (Ade K)) :=
  (v.U^(k*(n+2)) - ((v.size : ℂ)⁻¹ ^ k) • (v.Z^k * v.U^(k*n))) * v.eI

def CS (k n : ℕ) : Amp (GL2 (Ade K)) :=
  (adams (k*(n+2)) v.T v.Z - ((v.size : ℂ)⁻¹ ^ k) • (v.Z^k * adams (k*n) v.T v.Z)) * v.eK

lemma eI_avg : v.eI.Avg (v.iw.map v.place.postG) :=
  (avg_sub v.iw_compact).push v.place.continuous_postG

@[simp] lemma eI_mul_self : v.eI * v.eI = v.eI := v.eI_avg.idem

@[simp] lemma star_eI : star v.eI = v.eI := v.eI_avg.star_eq

lemma point_mul_eI {x} (hx : x ∈ v.iw) :
    point (v.place.postG x) * v.eI = v.eI :=
  v.eI_avg.left _ ⟨x,hx,rfl⟩

lemma eI_mul_point {x} (hx : x ∈ v.iw) :
    v.eI * point (v.place.postG x) = v.eI :=
  v.eI_avg.right _ ⟨x,hx,rfl⟩

lemma eI_act_fixed {f : GL2 (Ade K) → ℂ} (hf : Continuous f) :
    v.eI.act f = f ↔ ∀ g, ∀ k ∈ v.iw, f (g * v.place.postG k) = f g := by
  rw [v.eI_avg.fixed_iff hf]
  simp

@[simp] lemma eI_mul_U : v.eI * v.U = v.U := by
  rw [U, mul_smul_comm, ← mul_assoc, ← mul_assoc, eI_mul_self]

@[simp] lemma U_mul_eI : v.U * v.eI = v.U := by
  rw [U, smul_mul_assoc, mul_assoc, eI_mul_self]

@[simp] lemma eK_mul_eI : v.eK * v.eI = v.eK := by
  apply v.eI_avg.mul_of_right
  rintro _ ⟨x,h,rfl⟩
  exact v.eK_mul_point (v.iw_le h)

@[simp] lemma eI_mul_eK : v.eI * v.eK = v.eK := by
  apply v.eI_avg.mul_of_left
  rintro _ ⟨x,h,rfl⟩
  exact v.point_mul_eK (v.iw_le h)

@[simp] lemma CI_mul_eI (k n : ℕ) : v.CI k n * v.eI = v.CI k n := by
  rw [CI, mul_assoc, eI_mul_self]

@[simp] lemma CS_mul_eK (k n : ℕ) : v.CS k n * v.eK = v.CS k n := by
  rw [CS, mul_assoc, eK_mul_self]

@[simp] lemma eI_mul_CI (k n : ℕ) : v.eI * v.CI k n = v.CI k n := by
  have h : Commute v.eI v.U := v.eI_mul_U.trans v.U_mul_eI.symm
  have hc : Commute v.eI (v.CI k n) :=
    ((h.pow_right _).sub_right ((((v.Z_commute _).symm.pow_right _).mul_right (h.pow_right _)).smul_right
      _)).mul_right (.refl _)
  rw [hc.eq, CI_mul_eI]

@[simp] lemma eK_mul_CS (k n : ℕ) : v.eK * v.CS k n = v.CS k n := by
  have z := (v.Z_commute v.eK).symm
  have h i := Commute.adams_right i (show Commute v.eK v.T from v.eK_mul_T.trans v.T_mul_eK.symm) z
  have hc : Commute v.eK (v.CS k n) :=
    ((h _).sub_right (((z.pow_right _).mul_right (h _)).smul_right _)).mul_right (.refl _)
  rw [hc.eq, CS_mul_eK]

end Spot

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.Bfold -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT


open XL.Auto

section

variable {G H : Type*} [Monoid G] [Monoid H]


def bfold (σ : G → G) (n : ℕ) (x : G) : G :=
  ((List.range n).map fun i => σ^[i] x).prod

theorem bfold_zero (σ : G → G) (x : G) : bfold σ 0 x = 1 := by simp [bfold]

theorem bfold_succ (σ : G → G) (n : ℕ) (x : G) :
    bfold σ (n+1) x = bfold σ n x * σ^[n] x := by
  simp [bfold, List.range_succ]

theorem bfold_succ' (σ : G → G) (n : ℕ) (x : G) :
    bfold σ (n+1) x = x * bfold σ n (σ x) := by
  induction n with
  | zero => simp [bfold_succ, bfold_zero]
  | succ n ih => rw [bfold_succ, ih, bfold_succ σ n, Function.iterate_succ_apply, mul_assoc]

theorem bfold_one (σ : G → G) (x : G) : bfold σ 1 x = x := by
  rw [bfold_succ', bfold_zero, mul_one]

theorem bfold_fixed {σ : G → G} {x : G} (hx : σ x = x) (n : ℕ) :
    bfold σ n x = x^n := by
  induction n with
  | zero => rw [bfold_zero, pow_zero]
  | succ n ih => rw [bfold_succ', hx, ih, pow_succ']

variable {F : Type*} [FunLike F G H] [MonoidHomClass F G H]

theorem map_bfold (f : F) {σ : G → G} {τ : H → H}
    (h : ∀ y, f (σ y) = τ (f y)) (n : ℕ) (x : G) :
    f (bfold σ n x) = bfold τ n (f x) := by
  induction n generalizing x with
  | zero => rw [bfold_zero, map_one, bfold_zero]
  | succ n ih => rw [bfold_succ', map_mul, ih, h, bfold_succ']

variable {S : Type*} [FunLike S G G] [MonoidHomClass S G G]

theorem bfold_map_self (σ : S) (n : ℕ) (x : G) :
    bfold σ n (σ x) = σ (bfold σ n x) :=
  (map_bfold σ (fun _ => rfl) n x).symm

theorem bfold_rotate (σ : S) (n : ℕ) (x : G) :
    x * σ (bfold σ n x) = bfold σ n x * σ^[n] x := by
  rw [← bfold_map_self, ← bfold_succ', bfold_succ]

theorem bfold_intertwine (σ : S) {x y g : G} (h : g * y = x * σ g) (n : ℕ) :
    g * bfold σ n y = bfold σ n x * σ^[n] g := by
  induction n with
  | zero => simp [bfold_zero]
  | succ n ih =>
    rw [bfold_succ', bfold_succ', ← mul_assoc, h, mul_assoc, bfold_map_self, ← map_mul,
      ih, map_mul, ← bfold_map_self, Function.iterate_succ_apply', mul_assoc]

theorem bfold_mul (σ : S) (x y : G) (h : ∀ i j : ℕ, Commute (σ^[i] y) (σ^[j] x))
    (n : ℕ) : bfold σ n (x*y) = bfold σ n x * bfold σ n y := by
  induction n generalizing x y with
  | zero => simp [bfold_zero]
  | succ n ih =>
    have cc (m : ℕ) : Commute y (bfold σ m (σ x)) := by
      induction m with
      | zero => rw [bfold_zero]; exact Commute.one_right _
      | succ m ih => rw [bfold_succ]; exact ih.mul_right (h 0 (m+1))
    rw [bfold_succ', map_mul, ih _ _ (fun i j => h (i+1) (j+1)), bfold_succ', bfold_succ',
      mul_assoc, (cc n).left_comm, mul_assoc]

theorem continuous_bfold [TopologicalSpace G] [ContinuousMul G] {σ : G → G}
    (h : Continuous σ) (n : ℕ) : Continuous (bfold σ n) := by
  induction n with
  | zero => exact continuous_const.congr fun x => (bfold_zero σ x).symm
  | succ n ih =>
    exact (continuous_id.mul (ih.comp h)).congr (fun x => (bfold_succ' σ n x).symm)

end

theorem bfold_comm {G : Type*} [CommMonoid G] (σ : G → G) (n : ℕ) (x : G) :
    bfold σ n x = ∏ i ∈ Finset.range n, σ^[i] x := by
  induction n with
  | zero => simp [bfold_zero]
  | succ n h => rw [bfold_succ, h, Finset.prod_range_succ]

theorem bfold_action {G S : Type*} [Group G] [FunLike S G G] [MonoidHomClass S G G]
    (σ : S) (n : ℕ) (x g : G) :
    bfold σ n (g⁻¹ * x * σ g) = g⁻¹ * bfold σ n x * σ^[n] g := by
  rw [mul_assoc _ (bfold ..), eq_inv_mul_iff_mul_eq]
  exact bfold_intertwine σ (by rw [← mul_assoc, mul_inv_cancel_left]) n

variable {R S : Type*} [CommRing R] [CommRing S]

def traceDet (x : GL2 R) : R × R := (x.a + x.d, x.det)

theorem continuous_traceDet [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (traceDet (R := R)) := by
  exact (GL2.continuous_a.add GL2.continuous_d).prodMk (Units.continuous_val.comp GL2.continuous_det)

theorem traceDet_map (f : R →+* S) (x : GL2 R) :
    traceDet (GL2.map f x) = Prod.map f f (traceDet x) := by simp [traceDet]

theorem traceDet_mul (x y : GL2 R) : traceDet (x*y) = traceDet (y*x) := by
  apply Prod.ext <;> simp [traceDet] <;> ring

theorem traceDet_conj (g x : GL2 R) : traceDet (g⁻¹*x*g) = traceDet x := by
  rw [traceDet_mul, mul_inv_cancel_left]

theorem traceDet_scalar (u : Rˣ) (x : GL2 R) :
    traceDet (GL2.scalar u * x) = ((u : R) * (traceDet x).1, (u : R)^2 * (traceDet x).2) := by
  simp [traceDet, mul_add]

variable (σ : R →+* R)

theorem iterate_glmap (n : ℕ) (x : GL2 R) :
    (GL2.map σ)^[n] x = GL2.map (σ ^ n) x := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ']; rfl

theorem iterate_glmap_fixed {n : ℕ} (h : ∀ x, σ^[n] x = x) (g : GL2 R) :
    (GL2.map σ)^[n] g = g := by
  rw [iterate_glmap]
  apply GL2.ext <;> simp [RingHom.coe_pow, h]

theorem bfold_traceDet_action {n : ℕ} (h : ∀ x, σ^[n] x = x) (x g : GL2 R) :
    traceDet (bfold (GL2.map σ) n (g⁻¹ * x * GL2.map σ g)) =
      traceDet (bfold (GL2.map σ) n x) := by
  rw [bfold_action, iterate_glmap_fixed σ h, traceDet_conj]

theorem bfold_traceDet_mul {n : ℕ} (h : ∀ x, σ^[n] x = x) (x y : GL2 R) :
    traceDet (bfold (GL2.map σ) n (x * y)) =
      traceDet (bfold (GL2.map σ) n (y * GL2.map σ x)) := by
  rw [← bfold_traceDet_action σ h (x*y) x, inv_mul_cancel_left]

theorem bfold_traceDet_fixed {n : ℕ} (h : ∀ x, σ^[n] x = x) (g : GL2 R) :
    Prod.map σ σ (traceDet (bfold (GL2.map σ) n g)) =
      traceDet (bfold (GL2.map σ) n g) := by
  rw [← traceDet_map, ← bfold_map_self]
  simpa using (bfold_traceDet_mul σ h g 1).symm

theorem bfold_scalar_mul (n : ℕ) (z : Rˣ) (x : GL2 R) :
    bfold (GL2.map σ) n (GL2.scalar z * x) =
      GL2.scalar (bfold (Units.map σ) n z) * bfold (GL2.map σ) n x := by
  rw [map_bfold GL2.scalar (τ := GL2.map σ) (fun z => (GL2.map_scalar ..).symm),
    bfold_mul]
  intro i j
  rw [iterate_glmap σ j, GL2.map_scalar]
  exact (GL2.scalar_commute ..).symm

theorem glmap_bfold {τ : S →+* S} (f : R →+* S)
    (h : ∀ x, f (σ x) = τ (f x)) (n : ℕ) (g : GL2 R) :
    GL2.map f (bfold (GL2.map σ) n g) = bfold (GL2.map τ) n (GL2.map f g) :=
  map_bfold _ (fun _ => by apply GL2.ext <;> simp [h]) _ _

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.Matches -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Flight

open XL.Auto

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
variable (t : Flight F E)


def castUp (x : GL2 (Ade E)) : Ade E × Ade E :=
  traceDet (bfold (GL2.map (Ade.map t.job)) t.d x)


def castDown (x : GL2 (Ade F)) : Ade E × Ade E :=
  traceDet (GL2.map (Ade.map t.i) x)


def Matches (A : Amp (GL2 (Ade E))) (B : Amp (GL2 (Ade F))) : Prop :=
  A.push t.castUp = B.push t.castDown

theorem continuous_castUp : Continuous t.castUp :=
  continuous_traceDet.comp (continuous_bfold (GL2.continuous_map (Ade.continuous_map t.job)) t.d)

theorem continuous_castDown : Continuous t.castDown :=
  continuous_traceDet.comp (GL2.continuous_map (Ade.continuous_map t.i))

theorem spin_period (x : Ade E) : (Ade.map t.job)^[t.d] x = x := by
  have step (n : ℕ) : (Ade.map t.job)^[n] x = Ade.map (t.σ ^ n).toRingHom x := by
    induction n with
    | zero =>
      rw [Function.iterate_zero_apply,pow_zero]
      apply Ade.ext; intro r; apply B.ext; intro a
      simp
      rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,pow_succ']
      apply Ade.ext; intro r; apply B.ext; intro a
      simp
      rfl
  rw [step, ← t.order, pow_orderOf_eq_one]
  simpa using (step 0).symm

theorem castUp_mul (x y : GL2 (Ade E)) :
    t.castUp (x*y) = t.castUp (y * GL2.map (Ade.map t.job) x) :=
  bfold_traceDet_mul _ t.spin_period ..

theorem castUp_fixed (x : GL2 (Ade E)) :
    Prod.map (Ade.map t.job) (Ade.map t.job) (t.castUp x) = t.castUp x :=
  bfold_traceDet_fixed _ t.spin_period _

theorem castDown_mul (x y : GL2 (Ade F)) :
    t.castDown (x*y) = t.castDown (y*x) := by
  simp only [castDown,map_mul]
  exact traceDet_mul ..

theorem castUp_scalar_mul (z : (Ade E)ˣ) (x : GL2 (Ade E)) :
    let b : Ade E := (bfold (Ade.mapU t.job) t.d z : (Ade E)ˣ)
    t.castUp (GL2.scalar z * x) = (b * (t.castUp x).1, b^2 * (t.castUp x).2) := by
  unfold castUp
  rw [bfold_scalar_mul, traceDet_scalar]
  rfl

theorem castDown_scalar_mul (z : (Ade F)ˣ) (x : GL2 (Ade F)) :
    let b := Ade.map t.i z
    t.castDown (GL2.scalar z * x) = (b * (t.castDown x).1, b^2 * (t.castDown x).2) := by
  unfold castDown
  rw [map_mul,GL2.map_scalar,traceDet_scalar]
  rfl

namespace Matches

variable {t}
  {A A' : Amp (GL2 (Ade E))} {B B' : Amp (GL2 (Ade F))}

theorem iff : t.Matches A B ↔ ∀ f, Continuous f →
    A (fun x => f (t.castUp x)) = B (fun x => f (t.castDown x)) := by
  constructor
  · intro h f hf
    rw [← Amp.push_apply _ t.continuous_castUp hf,
      ← Amp.push_apply _ t.continuous_castDown hf,
      (show _ = _ from h)]
  · intro h
    apply Amp.ext; intro f hf
    rw [Amp.push_apply _ t.continuous_castUp hf,
      Amp.push_apply _ t.continuous_castDown hf]
    exact h f hf

theorem eval (h : t.Matches A B) {f} (hf : Continuous f) :
    A (fun x => f (t.castUp x)) = B (fun x => f (t.castDown x)) :=
  iff.mp h f hf

theorem zero (t : Flight F E) : t.Matches 0 0 := by simp [Matches]

theorem add (h : t.Matches A B) (h' : t.Matches A' B') :
    t.Matches (A+A') (B+B') := by
  unfold Matches at *
  rw [Amp.push_add,Amp.push_add,h,h']

theorem smul (c : ℂ) (h : t.Matches A B) : t.Matches (c • A) (c • B) := by
  unfold Matches at *
  rw [Amp.push_smul,Amp.push_smul,h]

theorem sub (h : t.Matches A B) (h' : t.Matches A' B') :
    t.Matches (A-A') (B-B') := by
  unfold Matches at *
  rw [Amp.push_sub,Amp.push_sub,h,h']

theorem one (t : Flight F E) : t.Matches 1 1 := by
  have up : t.castUp 1 = traceDet 1 := by
    rw [castUp,bfold_fixed (map_one _),one_pow]
  have dn : t.castDown 1 = traceDet 1 := by rw [castDown,map_one]
  change (Amp.point 1).push t.castUp = (Amp.point 1).push t.castDown
  rw [Amp.push_point t.continuous_castUp,Amp.push_point t.continuous_castDown,up,dn]

end Matches

end OAI.NumberTheory.RankCircuits.LT.Flight
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Base.Transfer -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable (f : K →+* L)

def lifts (a : Emb K) : Finset (Emb L) := Finset.univ.filter (fun b => b.comp f = a)

omit [NumberField K] in
@[simp] lemma mem_lifts (a : Emb K) (b : Emb L) : b ∈ lifts f a ↔ b.comp f = a := by
  simp [lifts]

def normMap : L →* K :=
  letI := f.toAlgebra
  Algebra.norm K

lemma normMap_emb (a : Emb K) (x : L) : a (normMap f x) = ∏ b ∈ lifts f a, b x := by
  let := f.toAlgebra
  let := a.hom.toAlgebra
  have := Module.Finite.of_restrictScalars_finite ℚ K L
  change algebraMap K QB (Algebra.norm K x) = _
  rw [Algebra.norm_eq_prod_embeddings]
  refine Finset.prod_bij' (fun b _ => b.toRingHom) (fun b hb =>
    { b.hom with commutes' := DFunLike.congr_fun ((mem_lifts _ _ _).mp hb) })
    (fun b _ => (mem_lifts _ _ _).mpr (Emb.ext b.commutes))
    (fun _ _ => Finset.mem_univ _) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

namespace B

def normMap (r : Row) (f : K →+* L) : B L r →* B K r where
  toFun x := mk (fun a => ∏ b ∈ lifts f a, x b) (by
    intro g a
    rw [map_prod]
    symm
    refine Finset.prod_bij' (fun b _ => airLoc r g • b) (fun b _ => (airLoc r g)⁻¹ • b)
      ?_ ?_ (fun _ _ => by simp) (fun _ _ => by simp) (fun b _ => (x.equiv g b).symm)
    all_goals simp only [mem_lifts, Emb.smul_comp]; intro b e; simp [e])
  map_one' := by apply B.ext; intro a; simp
  map_mul' x y := by apply B.ext; intro a; simp [Finset.prod_mul_distrib]

lemma normMap_apply (x : B L r) (a : Emb K) :
    normMap r f x a = ∏ b ∈ lifts f a, x b := mk_apply ..

@[simp] lemma normMap_diag (r : Row) (x : L) :
    normMap r f (diag r x) = diag r (LT.normMap f x) := by
  apply B.ext; intro a; simp [normMap_apply, normMap_emb]

lemma normMap_int {x : B L r} (hx : x ∈ int L r) : normMap r f x ∈ int K r := by
  cases r
  · simp
  rw [mem_int, norm_le_iff] at *
  intro a
  rw [normMap_apply, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hx _)

lemma normMap_mass (x : B L r) : (normMap r f x).mass = x.mass := by
  simp only [mass, normMap_apply, norm_prod, lifts]
  exact Finset.prod_fiberwise _ (Emb.comp · f) _

lemma continuous_normMap (r : Row) (f : K →+* L) :
    Continuous (normMap r f) := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_spot.mpr fun v =>
    v.embed_isometry.isEmbedding.tendsto_nhds_iff.mpr ?_
  simp only [Function.comp_def, Spot.embed_read, normMap_apply]
  exact (show Continuous (fun x : B L r => ∏ b ∈ lifts f v.rep, x b) by fun_prop).tendsto x

end B

namespace Ade

def normMap : Ade L →* Ade K where
  toFun x := mk (fun r => B.normMap r f (x r)) (x.late.mono fun _ => B.normMap_int f)
  map_one' := by apply Ade.ext; intro r; simp
  map_mul' _ _ := by apply Ade.ext; intro r; simp

@[simp] lemma normMap_apply (x : Ade L) (r : Row) :
    normMap f x r = B.normMap r f (x r) := mk_apply ..

@[simp] lemma normMap_diag (x : L) : normMap f (diag x) = diag (LT.normMap f x) := ext (by simp)

@[simp] lemma normMap_post (x : B L r) : normMap f (post r x) = post r (B.normMap r f x) := by
  apply Ade.ext; intro q
  by_cases e : q = r
  · subst q; simp
  simp [post_apply_of_ne e]

lemma continuous_normMap : Continuous (normMap f) := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto.mpr ?_
  simp only [normMap_apply]
  obtain ⟨h,hf⟩ := tendsto.mp (tendsto_id (x:=𝓝 x))
  exact ⟨fun r => ((B.continuous_normMap r f).tendsto _).comp (h r),
    hf.mono fun _ => B.normMap_int f⟩

lemma normMap_mass (x : (Ade L)ˣ) : mass (Units.map (normMap f) x) = mass x := by
  simp [mass, B.normMap_mass]

end Ade


lemma B.mass_spots (x : B K r) : x.mass = ∏ v : Spot K r, v.mass (v.read x) := by
  unfold mass
  rw [← Finset.prod_fiberwise _ (Spot.of r)]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Spot.mass, Spot.deg, ← Finset.prod_const]
  have : Finset.univ.filter (fun a => Spot.of r a = v) = v.fiber := by ext; simp
  rw [this]
  exact Finset.prod_congr rfl fun a ha => (Spot.norm_read ((Spot.mem_fiber _ _).mp ha) x).symm

lemma B.mass_post (v : Spot K r) (x : v.F) : (v.post x).mass = v.mass x := by
  rw [mass_spots, Finset.prod_eq_single v]
  · rw [Spot.read_post]
  · intro w _ h; simp [Spot.read_post_of_ne h, Spot.mass]
  · simp

variable {v : Spot K r} {w : Spot L r}

def Spot.normMap (f : K →+* L) (_ : w.under f = v) : w.F →* v.F :=
  v.read.toMonoidHom.comp ((B.normMap r f).comp w.post)

variable (h : w.under f = v)
include h

lemma Spot.normMap_apply (x : w.F) :
    normMap f h x = v.read (B.normMap r f (w.post x)) := by rfl

lemma Spot.continuous_normMap : Continuous (normMap f h) :=
  v.continuous_read.comp ((B.continuous_normMap r f).comp w.continuous_post)

lemma B.normMap_post (x : w.F) :
    normMap r f (w.post x) = v.post (Spot.normMap f h x) := by
  refine ext_spot fun u => ?_
  by_cases hu : u = v
  · subst u; simp [Spot.normMap_apply]
  rw [Spot.read_post_of_ne hu]
  apply u.embed.injective
  rw [map_one, Spot.embed_read, normMap_apply]
  refine Finset.prod_eq_one fun b hb => ?_
  have hw : Spot.of r b ≠ w := fun e => hu (by
    rw [← h, ← e, Spot.under_of, (mem_lifts _ _ _).mp hb, Spot.of_rep])
  rw [← Spot.lift_read (v:=Spot.of r b) rfl, Spot.read_post_of_ne hw, map_one]

lemma Spot.normMap_mass (x : w.F) : v.mass (normMap f h x) = w.mass x := by
  rw [← B.mass_post, ← B.normMap_post, B.normMap_mass, B.mass_post]

lemma Ade.normMap_spot (x : w.F) :
    normMap f (w.place.post x) = v.place.post (Spot.normMap f h x) := by
  exact (normMap_post f (w.post x)).trans (congrArg (post r) (B.normMap_post f h x))

omit h
namespace Flight

variable (t : Flight K L)

abbrev N : L →* K := normMap t.i
abbrev NU : Lˣ →* Kˣ := Units.map t.N
abbrev NB (r : Row) : B L r →* B K r := B.normMap r t.i
abbrev NBU (r : Row) := Units.map (t.NB r)
abbrev NA : Ade L →* Ade K := Ade.normMap t.i
abbrev NAU := Units.map t.NA
abbrev NSpot (h : w.under t.i = v) : w.F →* v.F := Spot.normMap t.i h
abbrev NSpotU (h : w.under t.i = v) := Units.map (t.NSpot h)
end Flight
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Law -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch
variable {K : Type} [Field K] [NumberField K]


structure Windows (K : Type) [Field K] [NumberField K] where
  atPlace : ∀ (p : Nat.Primes) (v : Spot K (some p)), Set (GL2 v.F)
  nhds : ∀ p v, atPlace p v ∈ 𝓝 1


structure Chimes (ι : Type) where
  len : ℕ
  coeff : Fin len → ℝ
  exponent : Fin len → ℕ
  plays : Fin len → List (ι × Knob)

namespace Chimes

variable {ι : Type} {p : Nat.Primes}

def response (b : Chimes ι) : ℂ := ∑ j, (b.coeff j : ℂ) * (-2) ^ b.exponent j


def beat (v : Spot K (some p)) : Amp (GL2 (Ade K)) :=
  (2:ℂ)⁻¹ • (v.T + star v.T)

def total (b : Chimes ι) (r : ι → Spot K none) (v : Spot K (some p)) :
    Amp (GL2 (Ade K)) :=
  ∑ j, (b.coeff j : ℂ) • (beat v ^ b.exponent j *
    ((b.plays j).map (fun i ↦ i.2.ade (r i.1))).prod)



def Mutes (b : Chimes ι) (S : Set Nat.Primes) (w : Windows K) (Z : Set (Ade K)ˣ)
    (r : ι → Spot K none) (v : Spot K (some p)) : Prop :=
  ∀ f : GL2 (Ade K) → ℂ, Continuous f →
    (∀ u g, f (upper u * g) = f g) →
    (∀ x : Kˣ, ∀ g, f (diagA (Ade.diagU x) * g) = f g) →
    (∀ z ∈ Z, ∀ g, f (scalar z * g) = f g) →
    (∀ k ∈ v.ballG, ∀ g, f (g * v.place.postG k) = f g) →
    (∀ q ∈ S, ∀ y : Spot K (some q), ∀ k ∈ y.iw, ∀ g, f (g * y.place.postG k) = f g) →
    (∀ q ∉ S, ∀ y : Spot K (some q), ∀ k ∈ w.atPlace q y, ∀ g, f (g * y.place.postG k) = f g) →
    (b.total r v).act f = 0

end Chimes

class Law : Prop where
  match_nonsplit {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
      (t : Flight F E) (w : Spot E none) (v : Spot F none)
      (e : w.under t.i = v) (ns : ¬ t.Split v) (l : List Knob) :
    t.Matches (l.map (·.ade w)).prod (l.map (·.ade v)).prod
  annihilate {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
      (t : Flight F E) (ac : AllComplex E) (S : Set Nat.Primes) (co : S ∈ Filter.cofinite)
      (goodF : ∀ p ∈ S, Good F p) (goodE : ∀ p ∈ S, Good E p)
      (P : ∀ p : Nat.Primes, Spot E (some p) → Prop) (aux : t.Aux S P)
      (wE : Windows E) (wF : Windows F) :
    ∃ p ∈ S, ∃ w : Spot E (some p), P p w ∧ t.Split (w.under t.i) ∧
      ∃ b : Chimes (Spot E none), b.response ≠ 0 ∧
        b.Mutes S wE univ id w ∧
        b.Mutes S wF (range t.NAU) (Spot.under t.i) (w.under t.i)

end Arch
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Wire -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

namespace Prism

open Amp
variable {𝕜 : Type} [RCLike 𝕜] [MeasureSpace 𝕜]
variable {ι : Type} [Fintype ι]

def prismValue (r : ℝ → ℝ → ℂ) (h : Knob) : ℂ :=
  ∫ z, (h.curve z : ℂ) * ∫ t, braid h t * r z t

def rayWeight (m n : ℕ) (z t : ℝ) : ℂ :=
  (Real.exp (2*z) : ℂ)^m * (Real.exp (z-t/2) : ℂ)^n

variable [Components 𝕜] [(Measure.haar (G := GL2 𝕜)).IsMulRightInvariant]
  [BorelSpace 𝕜] [Measure.IsAddHaarMeasure (volume (α := 𝕜))]




lemma wire_trace
    (s : Shade 𝕜) (a : Knob → Amp (GL2 𝕜)) (r : ℝ → ℝ → ℂ) (twist : ι → ι)
    (m : ι → GL2 𝕜 → ℂ) (c : ι → ι → GL2 𝕜 → ℂ)
    (wire : ι → ℂ)
    (cm : ∀ i, Continuous (m i))
    (cc : ∀ i j, Continuous (c i j))
    (basis : ∀ (x y : ι → ℂ), (∀ g ∈ pos 𝕜, ∑ i, x i * m i g = ∑ i, y i * m i g) →
      ∀ i, x i = y i)
    (mat : ∀ j x g, m j (x*g) = ∑ i, c i j g * m i x)
    (triang : ∀ i z t u g, m i (tri z t u * g) = r z t * m i g)
    (line : ∀ k : rots 𝕜, ∑ i, wire i * m i k = s.χ k)
    (symmetric : ∀ i, wire (twist i) = wire i)
    (shade : ∀ h i, (a h).act (m i) = (s.out h).act (m i))
    (l : List Knob) (ne : l ≠ []) :
    (l.map a).prod (fun g => ∑ i, c (twist i) i g) =
      (l.map (prismValue r)).prod := by
  let W x := ∑ i, wire i * m i x
  have cw : Continuous W := by unfold W; fun_prop
  have p (k : rots 𝕜) z t u : W (tri z t u * (k:GL2 𝕜)) = r z t * s.χ k := by
    rw [← line, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [triang,mul_left_comm]

  have mat' (A : Amp (GL2 𝕜)) (j) x :
      A.act (m j) x = ∑ i, A (c i j) * m i x := by
    simp only [act, mat]
    rw [eval_sum _ _ (by intros; fun_prop)]
    simp only [eval_right _ _ (cc _ _)]
  have coeff (A : Amp (GL2 𝕜)) j (d : ℂ)
      (e : ∀ g ∈ pos 𝕜, A.act (m j) g = d * W g) i : A (c i j) = d * wire i :=
    basis (fun i => A (c i j)) (fun i => d * wire i)
      (fun g hg => by rw [← mat', e g hg]; simp [W,Finset.mul_sum,mul_assoc]) i

  let val h i := s.out h (m i)
  have proj h j g : (a h).act (m j) g = val h j * W g := by
    have e x (hx : x ∈ pos 𝕜) : (a h).act (m j) x = val h j * W x := by
      obtain ⟨z,t,u,k,hk,rfl⟩ := exists_tri_rots hx
      rw [p ⟨k,hk⟩ z t u, shade, s.act_rotate h ⟨k,hk⟩ (cm _), act]
      simp only [triang,val,eval_left _ _ (cm j)]
      ring
    simp only [mat', coeff (a h) j _ e, mul_assoc, W, Finset.mul_sum]

  have aval h : ∑ i, wire i * val h i = prismValue r h := by
    have e : s.out h W = prismValue r h := (s.eval _ cw).trans (s.abel_line _ r p)
    unfold W at e
    rw [eval_sum _ _ (by intros; fun_prop)] at e
    simpa only [val, eval_left _ _ (cm _)] using e
  have eigen h g : (a h).act W g = prismValue r h * W g := by
    rw [act, ← aval, Finset.sum_mul]
    conv_lhs => unfold W
    rw [eval_sum _ _ (by intros; fun_prop)]
    exact Finset.sum_congr rfl fun i _ => by
      rw [eval_left _ _ (by fun_prop), mul_assoc, ← proj]; rfl

  have prod : ∃ v : ι → ℂ, (∀ i g, (l.map a).prod.act (m i) g = v i * W g) ∧
      ∑ i, wire i * v i = (l.map (prismValue r)).prod := by
    induction l with
    | nil => contradiction
    | cons h l ih =>
      simp only [List.map_cons,List.prod_cons]
      rcases eq_or_ne l [] with rfl | nl
      · simp only [List.map_nil,List.prod_nil,mul_one]
        exact ⟨_,proj h,aval h⟩
      obtain ⟨v,e,total⟩ := ih nl
      refine ⟨fun i => v i * prismValue r h, fun i g => ?_, ?_⟩
      · rw [mul_act _ _ (cm i), act]
        simp only [e]
        rw [eval_left _ _ (by fun_prop), mul_assoc, ← eigen]; rfl
      · rw [mul_comm (prismValue r h), ← total, Finset.sum_mul]
        simp only [mul_assoc]
  obtain ⟨v,e,total⟩ := prod
  rw [eval_sum _ _ (fun _ _ => cc _ _), ← total]
  exact Finset.sum_congr rfl fun i _ => by rw [coeff _ i _ (fun _ _ => e i _), symmetric, mul_comm]

end Prism
end Arch
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Prism -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

namespace Prism

open Polynomial

abbrev Index (n : ℕ) := Fin (n+1)
variable {n : ℕ}

def mono (i : Index n) (x y : ℂ) : ℂ := x^i.val * y^(n-i.val)

lemma mono_one (i : Index n) (x : ℂ) : mono i x 1 = x ^ i.val := by simp [mono]

lemma mono_scale (i : Index n) (z x y : ℂ) : mono i (z*x) (z*y) = z^n * mono i x y := by
  rw [mono,mono,mul_pow,mul_pow,mul_mul_mul_comm,← pow_add,
    Nat.add_sub_of_le (show i.val ≤ n by omega)]

def coeffPoly (n j : ℕ) (a b c d : ℂ) : Polynomial ℂ :=
  (C a * X + C c)^j * (C b * X + C d)^(n-j)

def grid (i j : Index n) (a b c d : ℂ) : ℂ :=
  (coeffPoly n j a b c d).coeff i

lemma coeffPoly_degree {j : ℕ} (h : j ≤ n) (a b c d : ℂ) :
    (coeffPoly n j a b c d).natDegree ≤ n := by
  unfold coeffPoly
  compute_degree!
  omega

lemma grid_eq (j : Index n) (x y a b c d : ℂ) :
    mono j (x*a+y*c) (x*b+y*d) = ∑ i, grid i j a b c d * mono i x y := by
  have one (x : ℂ) : mono j (x*a+c) (x*b+d) = ∑ i, grid i j a b c d * mono i x 1 := by
    have h := eval_eq_sum_range' (Nat.lt_succ_of_le (coeffPoly_degree
      (show j.val ≤ n by omega) a b c d)) x
    rw [← Fin.sum_univ_eq_sum_range] at h
    simpa [mono,coeffPoly,grid,mul_comm x] using h
  let P := {y | mono j (x*a+y*c) (x*b+y*d) = ∑ i, grid i j a b c d * mono i x y}
  have cl : IsClosed P := isClosed_eq (by unfold mono; fun_prop) (by unfold mono; fun_prop)
  refine cl.closure_subset_iff.mpr ?_ (dense_compl_singleton 0 y)
  intro y hy
  simp only [P,mem_ofPred_eq]
  have h : y * (x/y) = x := mul_div_cancel₀ _ hy
  rw [show x*a+y*c = y*((x/y)*a+c) by rw [mul_add,← mul_assoc,h],
    show x*b+y*d = y*((x/y)*b+d) by rw [mul_add,← mul_assoc,h], mono_scale,one, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm,← mono_scale,h,mul_one]

lemma eq_of_powers {a b : Index n → ℂ}
    (h : ∀ t : ℝ, ∑ i, a i * (t:ℂ)^i.val = ∑ i, b i * (t:ℂ)^i.val)
    (i : Index n) : a i = b i := by
  let p (f : Index n → ℂ) := ∑ i, C (f i) * X^i.val
  have e : p a = p b := eq_of_infinite_eval_eq _ _
    ((infinite_range_of_injective Complex.ofReal_injective).mono (by
      rintro _ ⟨t,rfl⟩
      simpa [p,eval_finsetSum] using h t))
  simpa [p,coeff_C_mul,coeff_X_pow,Fin.val_inj] using congrArg (fun q => q.coeff i) e

lemma eq_of_pair_powers {a b : Index n × Index n → ℂ}
    (h : ∀ t : ℂ, ∑ i, a i * (t^i.1.val * conj t^i.2.val) =
      ∑ i, b i * (t^i.1.val * conj t^i.2.val))
    (i : Index n × Index n) : a i = b i := by
  let p (f : Index n × Index n → ℂ) u v := ∑ i, f i * (u^i.1.val * v^i.2.val)
  
  have e (u v : ℝ) : p a u v = p b u v := by
    let x : ℂ := (u+v)/2
    let y : ℂ := Complex.I * ((v-u)/2)
    let q (f : Index n × Index n → ℂ) :=
      ∑ i, C (f i) * ((C x + X * C y)^i.1.val *
        (C (conj x) + X * C (conj y))^i.2.val)
    have s : q a = q b := eq_of_infinite_eval_eq _ _
      ((infinite_range_of_injective Complex.ofReal_injective).mono (by
        rintro _ ⟨t,rfl⟩
        simpa [q,eval_finsetSum] using h (x+y*t)))
    have ex : x + y * Complex.I = u := by
      apply Complex.ext <;> simp [x,y]
      ring
    have ey : conj x + conj y * Complex.I = v := by
      apply Complex.ext <;> simp [x,y,map_ofNat]
      ring
    simpa [q,p,eval_finsetSum,ex,ey] using congrArg (eval Complex.I) s
  refine eq_of_powers (a := fun j => a (i.1,j)) (b := fun j => b (i.1,j)) (fun v => ?_) i.2
  refine eq_of_powers (a := fun m => ∑ j, a (m,j) * (v:ℂ)^j.val)
    (b := fun m => ∑ j, b (m,j) * (v:ℂ)^j.val) (fun u => ?_) i.1
  simp only [Finset.sum_mul]
  simpa only [p, Fintype.sum_prod_type, mul_assoc, mul_comm, mul_left_comm] using e u v

lemma grid_cont {T : Type*} [TopologicalSpace T] (i j : Index n)
    {a b c d : T → ℂ} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun t => grid i j (a t) (b t) (c t) (d t)) := by
  let l : (Index n → ℂ) →ₗ[ℂ] (ℝ → ℂ) :=
    { toFun v x := ∑ i, v i * (x:ℂ)^i.val
      map_add' v w := funext fun _ => by simp [add_mul,Finset.sum_add_distrib]
      map_smul' c v := funext fun _ => by simp [mul_assoc,Finset.mul_sum] }
  have hl : Function.Injective l := fun _ _ e => funext (eq_of_powers (congrFun e))
  suffices Continuous (fun t i => grid i j (a t) (b t) (c t) (d t)) from
    (continuous_apply i).comp this
  rw [(LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hl)).isInducing.continuous_iff]
  refine continuous_pi fun x => ?_
  change Continuous (fun t => ∑ i, grid i j (a t) (b t) (c t) (d t) * (x:ℂ)^i.val)
  simp only [← mono_one, ← grid_eq]
  unfold mono; fun_prop

def cell (i j : Index n) (g : GL2 ℂ) := grid i j g.a g.b g.c g.d

lemma cell_cont (i j : Index n) : Continuous (cell i j) := by
  exact grid_cont i j GL2.continuous_a GL2.continuous_b GL2.continuous_c GL2.continuous_d

lemma cell_eq (j : Index n) (x g : GL2 ℂ) :
    mono j (x*g).c (x*g).d = ∑ i, cell i j g * mono i x.c x.d := by
  rw [mul_c,mul_d]; exact grid_eq ..

lemma cell_mul (i j : Index n) (g h : GL2 ℂ) :
    cell i j (g*h) = ∑ k, cell i k g * cell k j h := by
  refine eq_of_powers (a := fun i => cell i j (g*h))
    (b := fun i => ∑ k, cell i k g * cell k j h) (fun t => ?_) i
  have e := congrArg (fun m : GL2 ℂ => mono j m.c m.d)
    (mul_assoc (lower (t:ℂ)) g h).symm
  rw [cell_eq, cell_eq] at e
  simp only [cell_eq, lower_c, lower_d, mono_one, Finset.mul_sum] at e
  rw [e, Finset.sum_comm]
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Prism
end Arch
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Band -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

namespace Prism

def color : ℕ → ℂ → ℂ → ℂ
| 0, _, _ => 1
| 1, t, _ => t
| n+2, t, d => t * color (n+1) t d - d * color n t d

lemma color_cont {T : Type*} [TopologicalSpace T] (n)
    {t d : T → ℂ} (ht : Continuous t) (hd : Continuous d) :
    Continuous (fun x => color n (t x) (d x)) := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [color]; exact continuous_const
  | one => simpa only [color]
  | more n h₀ h₁ => simp only [color]; exact (ht.mul h₁).sub (hd.mul h₀)

open Polynomial in
private lemma recurrence (a b c d : ℂ) (m : ℕ) :
    color m (a+d) (a*d-b*c) =
      ∑ i ∈ Finset.range (m+1), (coeffPoly m i a b c d).coeff i := by
  let P (n i : ℕ) := coeffPoly n i a b c d
  change _ = ∑ i ∈ Finset.range (m+1), (P m i).coeff i
  induction m using Nat.twoStepInduction with
  | zero => simp [color,P,coeffPoly]
  | one => simp [color,P,coeffPoly,Finset.sum_range_succ,add_comm]
  | more n h₀ h₁ =>
    rw [color,h₀,h₁]
    have A (n i) : P (n+1) (i+1) = (C a * X + C c) * P n i := by
      simp only [P,coeffPoly,pow_succ', Nat.succ_sub_succ_eq_sub, mul_assoc]
    have B (n i) (h : i ≤ n) : P (n+1) i = (C b * X + C d) * P n i := by
      simp only [P,coeffPoly,show n+1-i=n-i+1 by omega,pow_succ']
      ring
    have A' i : (P (n+2) (i+1)).coeff (i+1) =
        a * (P (n+1) i).coeff i + c * (P (n+1) i).coeff (i+1) := by
      rw [A,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul,coeff_C_mul]
    have D i (hi : i ∈ Finset.range (n+1)) :
        d * (P (n+1) (i+1)).coeff (i+1) - c * (P (n+1) i).coeff (i+1) =
          (a*d-b*c) * (P n i).coeff i := by
      rw [A,B n i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
      simp only [add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul]
      ring
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [A',Finset.sum_add_distrib, ← Finset.mul_sum]
    have H := Finset.sum_congr rfl D
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at H
    have z : (P (n+1) (n+1)).coeff (n+1+1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (coeffPoly_degree le_rfl _ _ _ _))
    have b0 : (P (n+2) 0).coeff 0 = d * (P (n+1) 0).coeff 0 := by
      rw [B _ _ (by omega)]
      simp
    rw [← H, Finset.sum_range_succ' (fun i => (P (n+1) i).coeff i),
      Finset.sum_range_succ (fun i => (P (n+1) i).coeff (i+1)) (n+1), z, b0]
    ring

lemma color_trace (g : GL2 ℂ) (n : ℕ) :
    color n (g.a+g.d) (det g) = ∑ i : Index n, cell i i g := by
  rw [val_det, recurrence, ← Fin.sum_univ_eq_sum_range]
  rfl

def stripe (m n : ℕ) (x : ℝ × ℝ) : ℂ :=
  (x.2:ℂ)^m * color n x.1 x.2

lemma stripe_cont (m n) : Continuous (stripe m n) :=
  ((Complex.continuous_ofReal.comp continuous_snd).pow m).mul
    (color_cont n (Complex.continuous_ofReal.comp continuous_fst) (Complex.continuous_ofReal.comp continuous_snd))

lemma stripe_ext {A B : Amp (ℝ × ℝ)} (h : ∀ m n, A (stripe m n) = B (stripe m n)) :
    A = B := by
  let p (r m n : ℕ) (x : ℝ × ℝ) := (x.1:ℂ)^r * stripe m n x
  have c r m n : Continuous (p r m n) := ((Complex.continuous_ofReal.comp continuous_fst).pow r).mul (stripe_cont m n)
  have all (r m n) : A (p r m n) = B (p r m n) := by
    induction r generalizing m n with
    | zero => simpa only [p,pow_zero,one_mul] using h m n
    | succ r ih =>
      cases n with
      | zero =>
        rw [show p (r+1) m 0 = p r m 1 by funext; simp [p,stripe,color]; ring, ih]
      | succ n =>
        rw [show p (r+1) m (n+1) = (fun x => p r m (n+2) x + p r (m+1) n x) by
            funext x; unfold p stripe; simp only [color]; ring,
          A.eval_add (c ..) (c ..), ih, ih]
        exact (B.eval_add (c ..) (c ..)).symm
  have tests : Amp.Tests (fun g => ∃ r m, g = p r m 0) := by
    constructor
    · rintro _ ⟨r,m,rfl⟩; exact c ..
    · exact ⟨0,0,by funext; simp [p,stripe,color]⟩
    · rintro _ _ ⟨r,m,rfl⟩ ⟨s,n,rfl⟩
      exact ⟨r+s,m+n,by funext; simp [p,stripe,color,pow_add]; ring⟩
    · rintro _ ⟨r,m,rfl⟩
      exact ⟨r,m,by funext; simp [p,stripe,color]⟩
  refine tests.ext_amp (fun x y e => Prod.ext ?_ ?_) ?_
  · simpa [p,stripe,color] using e _ ⟨1,0,rfl⟩
  · simpa [p,stripe,color] using e _ ⟨0,1,rfl⟩
  · rintro _ ⟨r,m,rfl⟩; exact all ..

end Prism
end Arch
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Paint -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

namespace Prism

def realMark (g : GL2 ℝ) : ℝ × ℝ := (g.a+g.d,det g)

lemma realMark_cont : Continuous realMark :=
  (GL2.continuous_a.add GL2.continuous_d).prodMk (Units.continuous_val.comp GL2.continuous_det)

lemma real_moment (m n : ℕ) (l : List Knob) (ne : l ≠ []) :
    ((l.map Knob.real).prod.push realMark) (stripe m n) =
      (l.map (prismValue (rayWeight m n))).prod := by
  let s := if Even n then day else night
  let δ (g : GL2 ℝ) := (((det g:ℝ):ℂ))^m
  let M (i : Index n) g := δ g * mono i g.c g.d
  let C (i j : Index n) g := δ g * grid i j g.a g.b g.c g.d
  let p : Index n := ⟨n/2,by omega⟩
  let wire (i : Index n) := grid i p Complex.I (-Complex.I) 1 1
  have trace (g) : stripe m n (realMark g) = ∑ i, C i i g := by
    let G := GL2.map Complex.ofRealHom g
    have e : color n (g.a+g.d) ((det g:ℝ):ℂ) = ∑ i : Index n, grid i i g.a g.b g.c g.d := by
      simpa [G,cell] using color_trace G n
    simp only [stripe,realMark,Complex.ofReal_add,e,Finset.mul_sum,C,δ]
  rw [Amp.push_apply _ realMark_cont (stripe_cont _ _), funext trace]
  have cδ : Continuous δ := (Complex.continuous_ofReal.comp (Units.continuous_val.comp GL2.continuous_det)).pow m
  have cM (i) : Continuous (M i) :=
    cδ.mul (((Complex.continuous_ofReal.comp GL2.continuous_c).pow i.val).mul
      ((Complex.continuous_ofReal.comp GL2.continuous_d).pow (n - i.val)))
  have cC (i j) : Continuous (C i j) :=
    cδ.mul (grid_cont i j (Complex.continuous_ofReal.comp GL2.continuous_a)
      (Complex.continuous_ofReal.comp GL2.continuous_b)
      (Complex.continuous_ofReal.comp GL2.continuous_c)
      (Complex.continuous_ofReal.comp GL2.continuous_d))
  refine wire_trace s Knob.real _ id M C wire cM cC
    ?_ ?_ ?_ ?_ (fun _ => rfl) ?_ l ne
  · intro x y e
    exact eq_of_powers (fun t => by
      simpa [M,δ,mono_one] using e (lower t) (pos_real.mpr (by simp)))
  · intro j x g
    simp only [M,C,δ,mul_c,mul_d,map_mul,Units.val_mul,Complex.ofReal_mul,Complex.ofReal_add,mul_pow]
    rw [grid_eq,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · intro i z t u g
    simp only [M,δ,rayWeight,mul_c,mul_d,map_mul,tri_c,tri_d,zero_mul,zero_add,tri_det,
      Units.val_mul,val_real_ray,Complex.ofReal_mul,mul_pow,mono_scale]
    ring
  · intro k
    simp only [wire,M,δ,rots_real_det k.2,Units.val_one,Complex.ofReal_one,one_pow,one_mul]
    rw [← grid_eq,mul_one]
    have inv := letter_conj k.2
    have e : ((k:GL2 ℝ).c : ℂ) * (-Complex.I) + (k:GL2 ℝ).d = (letter k)⁻¹ := by
      simpa [letter] using inv
    rw [e]
    change letter k ^ (n/2) * (letter k)⁻¹ ^ (n - n/2) = _
    have := letter_ne k
    unfold s
    split
    · rename_i h
      rw [day_χ, show n-n/2=n/2 by obtain ⟨_,_⟩ := h; omega,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ this)]
    · rename_i h
      rw [night_χ, show n-n/2=n/2+1 by obtain ⟨_,_⟩ := Nat.not_even_iff_odd.mp h; omega,
        pow_succ,inv_pow, ← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ this),one_mul]
  · intro h i
    funext x
    have sign g : M i (x * (g * scalar (-1))) = (-1)^n * M i (x*g) := by
      rw [← mul_assoc]
      generalize x*g = y
      simpa [M,δ,mul_left_comm] using congrArg (δ y * ·) (mono_scale i (-1) y.c y.d)
    have c : Continuous (fun g => M i (x*g)) := (cM _).comp (by fun_prop)
    unfold s
    split
    · rename_i e
      exact h.real_eval_even c (fun g => by simpa only [e.neg_one_pow,one_mul] using sign g)
    · rename_i e
      exact h.real_eval_odd c (fun g => by
        simpa only [(Nat.not_even_iff_odd.mp e).neg_one_pow,neg_one_mul] using sign g)

def complexMark (g : GL2 ℂ) : ℝ × ℝ :=
  (((g*conjG g).a + (g*conjG g).d).re, ‖(det g:ℂ)‖^2)

lemma complexMark_cont : Continuous complexMark := by
  have hcg : Continuous (fun g : GL2 ℂ => g * conjG g) := continuous_id.mul continuous_conjG
  exact (Complex.continuous_re.comp ((GL2.continuous_a.comp hcg).add (GL2.continuous_d.comp hcg))).prodMk
    ((Units.continuous_val.comp GL2.continuous_det).norm.pow 2)

lemma mark_trace (g : GL2 ℂ) :
    ((complexMark g).1 : ℂ) = (g*conjG g).a + (g*conjG g).d := by
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]; simp [conjG]; ring

lemma mark_det (g : GL2 ℂ) :
    ((complexMark g).2 : ℂ) = det (g*conjG g) := by
  simp [complexMark,conjG,Complex.mul_conj,Complex.normSq_eq_norm_sq]

private def loom (n : ℕ) (i : Index n × Index n) : ℂ :=
  if i.2 = i.1 then (n.choose i.1 : ℂ) else 0

private lemma loom_eq (n : ℕ) (g : GL2 ℂ) :
    ∑ i, loom n i * (mono i.1 g.c g.d * mono i.2 (conjG g).c (conjG g).d) =
      (rowSize g : ℂ)^n := by
  unfold rowSize
  rw [Fintype.sum_prod_type, Complex.ofReal_add,add_pow, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [loom,mono,conjG, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,mul_pow]; ring
  · intro j _ h; simp [loom,h]
  · simp

lemma complex_moment (m n : ℕ) (l : List Knob) (ne : l ≠ []) :
    ((l.map Knob.complex).prod.push complexMark) (stripe m n) =
      (l.map (prismValue (rayWeight m n))).prod := by
  let δ (g : GL2 ℂ) := ((‖(det g:ℂ)‖^2:ℝ):ℂ)^m
  let M (i : Index n × Index n) g :=
    δ g * (mono i.1 g.c g.d * mono i.2 (conjG g).c (conjG g).d)
  let C (i j : Index n × Index n) g :=
    δ g * (cell i.1 j.1 g * cell i.2 j.2 (conjG g))
  have trace g : stripe m n (complexMark g) = ∑ i, C i.swap i g := by
    rw [stripe,mark_trace]
    change δ g * color n _ _ = _
    rw [mark_det,color_trace,Fintype.sum_prod_type]
    simp only [cell_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    rfl
  rw [Amp.push_apply _ complexMark_cont (stripe_cont _ _), funext trace]
  have cδ : Continuous δ := (Complex.continuous_ofReal.comp ((Units.continuous_val.comp GL2.continuous_det).norm.pow 2)).pow m
  have cM (i : Index n × Index n) : Continuous (M i) :=
    cδ.mul (((GL2.continuous_c.pow i.1.val).mul (GL2.continuous_d.pow (n - i.1.val))).mul
      (((GL2.continuous_c.comp continuous_conjG).pow i.2.val).mul ((GL2.continuous_d.comp continuous_conjG).pow (n - i.2.val))))
  have cC (i j : Index n × Index n) : Continuous (C i j) :=
    cδ.mul ((cell_cont i.1 j.1).mul ((cell_cont i.2 j.2).comp continuous_conjG))
  refine wire_trace sphere Knob.complex _ Prod.swap M C (loom n) cM cC
    ?_ ?_ ?_ ?_ ?_ (fun _ _ => rfl) l ne
  · intro x y e
    exact eq_of_pair_powers (fun t => by
      simpa [M,δ,conjG,mono_one] using e (lower t) (mem_pos_complex _))
  · intro j x g
    simp only [M,Fintype.sum_prod_type,map_mul]
    rw [cell_eq,cell_eq]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum,C,δ,map_mul,Units.val_mul,
      norm_mul,mul_pow,Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · intro i z t u g
    have e (x : ℝ) : Real.exp x = Real.exp (x/2) ^ 2 := by rw [sq,← Real.exp_add,add_halves]
    unfold M δ rayWeight
    rw [e (2*z), e (z-t/2)]
    simp only [conjG,map_mul,map_c,map_d,mul_c,mul_d,tri_c,tri_d,map_zero,conj_ray,
      zero_mul,zero_add,mono_scale,tri_det,Units.val_mul,norm_mul,norm_ray]
    simp only [val_ray,dim_complex,RCLike.ofReal_eq_complex_ofReal,mul_pow,Complex.ofReal_mul,Complex.ofReal_pow]
    ring
  · intro k
    have r : rowSize (k:GL2 ℂ) = 1 := by
      simpa [rowSize] using rowSize_mul_orth 1 k.2.1
    simpa [M,δ,orth_det k.2.1,r] using loom_eq n k
  · rintro ⟨i,j⟩
    by_cases h : i = j
    · subst i; rfl
    · simp [loom,h,Ne.symm h]

theorem match_color (l : List Knob) :
    (l.map Knob.complex).prod.push complexMark = (l.map Knob.real).prod.push realMark := by
  rcases eq_or_ne l [] with rfl | ne
  · simp only [List.map_nil,List.prod_nil]
    apply Amp.ext; intro f hf
    rw [Amp.push_apply _ complexMark_cont hf, Amp.push_apply _ realMark_cont hf,
      Amp.one_apply (show Continuous (fun x => f (complexMark x)) from hf.comp complexMark_cont), Amp.one_apply (show Continuous (fun x => f (realMark x)) from hf.comp realMark_cont)]
    simp [realMark,complexMark]
  exact stripe_ext fun m n => (complex_moment m n l ne).trans (real_moment m n l ne).symm

end Prism
end Arch
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Stamp -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Amp

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X : Type*} [TopologicalSpace X]

lemma push_rotate {p : G → X} (hp : Continuous p) {σ : G → G} (c : Continuous σ)
    (rot : ∀ x y, p (x*y) = p (y * σ x)) (A B : Amp G) :
    (A*B).push p = (B * A.push σ).push p := by
  apply Amp.ext; intro f hf
  rw [push_apply _ hp hf, push_apply _ hp hf,
      mul_apply _ _ (by fun_prop), mul_apply _ _ (by fun_prop),
      A.swap B (by fun_prop)]
  refine congrArg _ (funext fun y => ?_)
  rw [push_apply _ c (by fun_prop)]
  exact congrArg _ (funext fun x => congrArg f (rot x y))

lemma push_cyclic {p : G → X} (hp : Continuous p) (rot : ∀ x y, p (x*y) = p (y*x))
    (A B : Amp G) : (A*B).push p = (B*A).push p := by
  rw [push_rotate hp continuous_id rot, push_id]

end Amp

variable {R : Type*} [CommRing R] (s : R →+* R) (d : ℕ)

def stamp (x : GL2 R) := traceDet (bfold (GL2.map s) d x)

lemma stamp_one (x : GL2 R) : stamp s 1 x = traceDet x := by rw [stamp, bfold_one]

variable [TopologicalSpace R] [IsTopologicalRing R]

lemma continuous_stamp (c : Continuous s) : Continuous (stamp s d) := by
  exact continuous_traceDet.comp (continuous_bfold (GL2.continuous_map c) d)

lemma stamp_rotate (c : Continuous s) (per : ∀ x, s^[d] x = x)
    (A B : Amp (GL2 R)) :
    (A*B).push (stamp s d) = (B * A.push (GL2.map s)).push (stamp s d) :=
  Amp.push_rotate (continuous_stamp _ _ c) (GL2.continuous_map c) (bfold_traceDet_mul s per) A B

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Reach -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Spot
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {r : Row} {v : Spot K r}

section
variable {w : Spot L r} (f : K →+* L) (h : w.under f = v)

private def mapAlg : v.F →ₐ[Ground r] w.F :=
  { map f h with commutes' := map_algebraMap f h }

lemma map_surj_deg (e : v.deg = w.deg) : Function.Surjective (map f h) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mapAlg f h).toLinearMap) (by rw [v.finrank, w.finrank, e])).mp (map f h).injective

lemma mapG_surj_deg (e : v.deg = w.deg) : Function.Surjective (mapG f h) := by
  let g := RingEquiv.ofBijective (map f h) ⟨(map f h).injective, map_surj_deg _ _ e⟩
  intro x
  refine ⟨GL2.map g.symm.toRingHom x, ?_⟩
  apply GL2.ext <;> exact g.apply_symm_apply _

include h in
lemma deg_le_map : v.deg ≤ w.deg := by
  rw [← v.finrank, ← w.finrank]
  exact (mapAlg f h).toLinearMap.finrank_le_finrank_of_injective (map f h).injective

lemma mapG_post_unique (only : ∀ u : Spot L r, u.under f = v → u = w) (x : GL2 v.F) :
    Ade.mapG f (v.place.postG x) = w.place.postG (mapG f h x) := by
  rw [Place.postG_def, Place.postG_def, Ade.mapG_postG]
  refine congrArg (Ade.postG r) (show B.mapG r f (v.postG x) = w.postG (mapG f h x) from
    B.ext_readG fun u => ?_)
  by_cases e : u = w
  · subst u; rw [← mapG_readG f h, readG_postG, readG_postG]
  · rw [← mapG_readG f (w := u) rfl, readG_postG_of_ne (mt (only u) e),
      map_one, readG_postG_of_ne e]

end
variable {w : Spot K r} (f : K →+* K) (h : w.under f = v)

lemma under_inj_endo : Function.Injective (under (r := r) f) :=
  Finite.injective_iff_surjective.mpr (under_surjective f)

include h in
lemma deg_endo : v.deg = w.deg := by
  let σ := Equiv.ofBijective (under (r := r) f) ⟨under_inj_endo f, under_surjective f⟩
  have le (u) : (σ u).deg ≤ u.deg := deg_le_map f rfl
  have e := Equiv.sum_comp σ deg
  rw [← h]
  exact (Finset.sum_eq_sum_iff_of_le (fun u _ => le u)).mp e w (Finset.mem_univ _)

lemma mapG_post_endo (x : GL2 v.F) :
    Ade.mapG f (v.place.postG x) = w.place.postG (mapG f h x) :=
  mapG_post_unique f h (fun _ hu => under_inj_endo f (hu.trans h.symm)) x

end Spot

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Base.Deck -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

namespace Flight
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable (t : Flight K L)

lemma pow_d : t.σ ^ t.d = 1 := t.order ▸ pow_orderOf_eq_one _

@[simp] lemma σ_i (x : K) : t.σ (t.i x) = t.i x :=
  (t.fixed _).mpr ⟨_,rfl⟩

@[simp] lemma job_i (x : K) : t.job (t.i x) = t.i x := t.σ_i x

def deck (j : ℕ) : L →+* L := (t.σ ^ j).toRingHom

@[simp] lemma deck_zero : t.deck 0 = RingHom.id _ := by unfold deck; rw [pow_zero]; rfl
@[simp] lemma deck_one : t.deck 1 = t.job := by unfold deck; rw [pow_one]
@[simp] lemma deck_d : t.deck t.d = RingHom.id _ := by unfold deck; rw [t.pow_d]; rfl
lemma deck_add (m n : ℕ) : t.deck (m+n) = (t.deck m).comp (t.deck n) := by
  unfold deck; rw [pow_add]; rfl

lemma deck_iterate (j : ℕ) (x : L) : t.deck j x = t.job^[j] x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Nat.add_comm, deck_add,
      deck_one, RingHom.comp_apply, ih]

lemma job_d (x : L) : t.job^[t.d] x = x := by rw [← deck_iterate, deck_d]; rfl

@[simp] lemma deck_i (j : ℕ) (x : K) : t.deck j (t.i x) = t.i x := by
  rw [deck_iterate]
  exact Function.IsFixedPt.iterate (t.job_i x) j

@[simp] lemma comp_deck_comp (b : Emb L) (j : ℕ) :
    (b.comp (t.deck j)).comp t.i = b.comp t.i := Emb.ext fun x => by simp

lemma comp_deck_inj (b : Emb L) :
    Set.InjOn (fun j => b.comp (t.deck j)) (Finset.range t.d) := by
  intro i hi j hj e
  apply pow_injOn_Iio_orderOf (x:=t.σ) (by simpa [t.order] using hi) (by simpa [t.order] using hj)
  exact RingEquiv.ext fun x => b.injective (DFunLike.congr_fun e x)

lemma deck_trace (x : L) : ∃ y, t.i y = ∑ j ∈ Finset.range t.d, t.deck j x := by
  apply (t.fixed _).mp
  have h := Finset.sum_range_succ' (fun j => t.deck j x) t.d
  rw [Finset.sum_range_succ] at h
  simp only [deck_zero, deck_d, add_left_inj] at h
  rw [map_sum, h]
  exact Finset.sum_congr rfl fun j _ => by rw [Nat.add_comm, deck_add, deck_one]; rfl

private lemma set_unique (s t : Finset (Emb L))
    (h : ∀ x, ∑ a ∈ s, a x = ∑ a ∈ t, a x) : s = t := by
  have hli : LinearIndependent QB (fun b : Emb L => (b : L → QB)) :=
    (linearIndependent_monoidHom L QB).comp (fun b : Emb L => b.hom.toMonoidHom)
      (fun _ _ e => Emb.ext fun x => DFunLike.congr_fun e x)
  have he := Fintype.linearIndependent_iff.mp hli
    (fun b => (if b ∈ s then 1 else 0) - if b ∈ t then 1 else 0) (by
      ext x
      simp [sub_mul, Finset.sum_sub_distrib, h])
  ext b
  specialize he b
  split_ifs at he <;> simp_all

lemma comp_trans {b c : Emb L} (e : b.comp t.i = c.comp t.i) :
    ∃ j < t.d, b.comp (t.deck j) = c := by
  let s (a : Emb L) := (Finset.range t.d).image (fun j => a.comp (t.deck j))
  have he : s b = s c := set_unique _ _ (by
    intro x
    simp only [s, Finset.sum_image (t.comp_deck_inj _), Emb.comp_apply, ← map_sum]
    obtain ⟨y,hy⟩ := t.deck_trace x
    rw [← hy]
    exact DFunLike.congr_fun e y)
  have : c ∈ s b := by
    rw [he]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr t.prime.pos, by rw [deck_zero]; rfl⟩
  simpa [s] using this

lemma lifts_eq (b : Emb L) :
    lifts t.i (b.comp t.i) = (Finset.range t.d).image (fun j => b.comp (t.deck j)) := by
  ext c
  simp only [mem_lifts, Finset.mem_image, Finset.mem_range]
  exact ⟨fun h => t.comp_trans h.symm, by rintro ⟨_,_,rfl⟩; exact comp_deck_comp ..⟩

lemma card_lifts (a : Emb K) : (lifts t.i a).card = t.d := by
  obtain ⟨b,rfl⟩ := a.extend t.i
  rw [lifts_eq, Finset.card_image_iff.mpr (t.comp_deck_inj b), Finset.card_range]

lemma finrank : Module.finrank ℚ L = Module.finrank ℚ K * t.d := by
  have : ∑ a : Emb K, (lifts t.i a).card = Fintype.card (Emb L) := by
    have hs (a : Emb K) : lifts t.i a = Finset.univ.filter (fun b => b.comp t.i = a) := by
      ext; simp
    simp_rw [hs, Finset.card_filter]
    rw [Finset.sum_comm]; simp
  simpa [card_lifts, Emb.card] using this.symm

lemma i_N (x : L) : t.i (t.N x) = ∏ j ∈ Finset.range t.d, t.job^[j] x := by
  let b : Emb L := Classical.arbitrary _
  apply b.injective
  change b.comp t.i (normMap t.i x) = _
  rw [normMap_emb, t.lifts_eq, Finset.prod_image (t.comp_deck_inj b)]
  simp [deck_iterate]

lemma N_i (x : K) : t.N (t.i x) = x ^ t.d := by
  apply t.i.injective
  rw [i_N]
  simp_rw [← deck_iterate]; simp

lemma N_job (x : L) : t.N (t.job x) = t.N x := by
  apply t.i.injective
  calc
    _ = t.job (t.i (t.N x)) := by
      rw [i_N, i_N, map_prod]
      simp_rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    _ = _ := t.job_i _
end Flight
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Base.Fixed -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

namespace Flight
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable (t : Flight K L)


lemma deckB (j : ℕ) (x : B L r) :
    B.map r (t.deck j) x = (B.map r t.job)^[j] x := by
  induction j with
  | zero =>
    rw [deck_zero, Function.iterate_zero_apply]
    exact B.ext fun a => by rw [B.map_apply]; rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← ih, Nat.add_comm, deck_add, deck_one]
    exact B.ext fun a => by rw [B.map_apply, B.map_apply, B.map_apply]; rfl

lemma jobB_d (x : B L r) : (B.map r t.job)^[t.d] x = x := by
  rw [← deckB, deck_d, ← deck_zero t, deckB]; rfl

lemma jobB_i (x : B K r) : B.map r t.job (B.map r t.i x) = B.map r t.i x := by
  apply B.ext; intro b
  rw [B.map_apply, B.map_apply, B.map_apply, ← deck_one t, comp_deck_comp]

lemma fixedB (x : B L r) :
    B.map r t.job x = x ↔ ∃ y, B.map r t.i y = x := by
  refine ⟨fun h => ?_, by rintro ⟨_,rfl⟩; exact jobB_i ..⟩
  choose b hb using fun a => Emb.extend a t.i
  have hx (c : Emb L) : x (b (c.comp t.i)) = x c := by
    obtain ⟨j,_,he⟩ := t.comp_trans (hb (c.comp t.i)).symm
    rw [← he, ← B.map_apply, deckB, Function.IsFixedPt.iterate h]
  refine ⟨B.mk (fun a => x (b a)) ?_, B.ext (fun _ => by rw [B.map_apply, B.mk_apply, hx])⟩
  intro g a
  simpa [Emb.smul_comp, hb, x.equiv] using hx (airLoc r g • b a)

lemma i_NB (x : B L r) :
    B.map r t.i (t.NB r x) = ∏ j ∈ Finset.range t.d, (B.map r t.job)^[j] x := by
  apply B.ext; intro b
  rw [B.map_apply, NB, B.normMap_apply, lifts_eq,
    Finset.prod_image (t.comp_deck_inj b), B.prod_apply]
  simp_rw [← deckB, B.map_apply]

lemma NB_i (x : B K r) : t.NB r (B.map r t.i x) = x ^ t.d := by
  apply (B.map_isometry r t.i).injective
  rw [i_NB]
  have h (j : ℕ) : (B.map r t.job)^[j] (B.map r t.i x) = _ :=
    Function.IsFixedPt.iterate (t.jobB_i x) j
  simp_rw [h]
  simp

lemma NB_job (x : B L r) : t.NB r (B.map r t.job x) = t.NB r x := by
  apply (B.map_isometry r t.i).injective
  calc
    _ = B.map r t.job (B.map r t.i (t.NB r x)) := by
      rw [i_NB, i_NB, map_prod]
      simp_rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    _ = _ := t.jobB_i _

lemma trace_exists (x : B L r) :
    ∃ y, B.map r t.i y = ∑ j ∈ Finset.range t.d, (B.map r t.job)^[j] x := by
  apply (t.fixedB _).mp
  rw [map_sum]
  have h := Finset.sum_range_succ' (fun j => (B.map r t.job)^[j] x) t.d
  rw [Finset.sum_range_succ, jobB_d, Function.iterate_zero_apply, add_left_inj] at h
  simpa only [Function.iterate_succ_apply'] using h.symm

lemma trace_eq {x : B L r} {y : B K r}
    (h : B.map r t.i y = ∑ j ∈ Finset.range t.d, (B.map r t.job)^[j] x) :
    B.trace r y = B.trace r x := by
  apply (algebraMap _ (Air r)).injective
  rw [B.trace_eq, B.trace_eq, ← Finset.sum_fiberwise _ (Emb.comp · t.i) x.ap]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨b,rfl⟩ := a.extend t.i
  have : Finset.univ.filter (fun c => c.comp t.i = b.comp t.i) = lifts t.i (b.comp t.i) := by
    ext; simp
  rw [← B.map_apply, h, B.sum_apply, this, lifts_eq, Finset.sum_image (t.comp_deck_inj b)]
  simp_rw [← deckB, B.map_apply]

lemma iterate_apply (j : ℕ) (x : Ade L) (r : Row) :
    ((Ade.map t.job)^[j] x) r = (B.map r t.job)^[j] (x r) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Ade.map_apply, ih]

lemma deckA (j : ℕ) (x : Ade L) :
    Ade.map (t.deck j) x = (Ade.map t.job)^[j] x :=
  Ade.ext fun _ => by rw [Ade.map_apply, deckB, iterate_apply]

lemma jobA_d (x : Ade L) : (Ade.map t.job)^[t.d] x = x :=
  Ade.ext fun _ => by rw [iterate_apply, jobB_d]

lemma jobA_i (x : Ade K) : Ade.map t.job (Ade.map t.i x) = Ade.map t.i x :=
  Ade.ext fun _ => by rw [Ade.map_apply, Ade.map_apply, jobB_i]

lemma fixedA (x : Ade L) :
    Ade.map t.job x = x ↔ ∃ y, Ade.map t.i y = x := by
  refine ⟨fun h => ?_, by rintro ⟨_,rfl⟩; exact jobA_i ..⟩
  choose y hy using fun r => (t.fixedB (x r)).mp (by rw [← Ade.map_apply, h])
  refine ⟨Ade.mk y (x.late.mono fun r hx => ?_), Ade.ext (fun r => by
    rw [Ade.map_apply, Ade.mk_apply, hy])⟩
  rwa [← B.map_int t.i, hy]

lemma i_NA (x : Ade L) :
    Ade.map t.i (t.NA x) = ∏ j ∈ Finset.range t.d, (Ade.map t.job)^[j] x := by
  apply Ade.ext; intro r
  simp only [Ade.map_apply, NA, Ade.normMap_apply, Ade.prod_apply, iterate_apply]
  exact t.i_NB _

lemma NA_i (x : Ade K) : t.NA (Ade.map t.i x) = x ^ t.d := by
  apply Ade.ext; intro r
  simp only [NA, Ade.normMap_apply, Ade.map_apply, Ade.pow_apply]
  exact t.NB_i _

lemma NA_job (x : Ade L) : t.NA (Ade.map t.job x) = t.NA x := by
  apply Ade.ext; intro r
  simp only [NA, Ade.normMap_apply, Ade.map_apply]
  exact t.NB_job _
end Flight
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Base.Rift -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

namespace Flight
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable (t : Flight K L)

section
variable {w w' : Spot L r} {v : Spot K r}

lemma under_deck (j : ℕ) (w : Spot L r) :
    w.under (t.deck j) = (Spot.under t.job)^[j] w := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← ih, deck_add, deck_one, Spot.under_comp]

lemma under_job_d (w : Spot L r) : (Spot.under t.job)^[t.d] w = w := by
  rw [← under_deck, deck_d, Spot.under_id]

lemma under_deck_i (j : ℕ) (w : Spot L r) :
    (w.under (t.deck j)).under t.i = w.under t.i := by
  rw [← Spot.under_comp, show (t.deck j).comp t.i = t.i by ext; simp]

lemma under_job_i (w : Spot L r) : (w.under t.job).under t.i = w.under t.i := by
  rw [← deck_one, under_deck_i]

lemma under_trans (e : w.under t.i = w'.under t.i) :
    ∃ j < t.d, w.under (t.deck j) = w' := by
  obtain ⟨b,rfl⟩ := Spot.of_surjective w
  obtain ⟨c,rfl⟩ := Spot.of_surjective w'
  rw [Spot.under_of, Spot.under_of] at e
  obtain ⟨g,hg⟩ := Spot.of_eq.mp e.symm
  rw [← Emb.smul_comp] at hg
  obtain ⟨j,hj,h⟩ := t.comp_trans hg.symm
  exact ⟨j,hj,by rw [Spot.under_of, h, Spot.of_smul]⟩

lemma split_iff (h : w.under t.i = v) :
    t.Split v ↔ w.under t.job ≠ w := by
  refine ⟨?_, fun h' => ⟨w,h,h'⟩⟩
  rintro ⟨w',h',hne⟩ hw
  obtain ⟨j,_,e⟩ := t.under_trans (h.trans h'.symm)
  apply hne
  rw [← e, under_deck, Function.IsFixedPt.iterate hw, hw]

lemma nonsplit_job (h : w.under t.i = v) (hs : ¬ t.Split v) : w.under t.job = w :=
  not_not.mp (mt (t.split_iff h).mpr hs)

lemma nonsplit_unique (h : w.under t.i = v) (hs : ¬ t.Split v)
    (h' : w'.under t.i = v) : w' = w := by
  obtain ⟨j,_,e⟩ := t.under_trans (h.trans h'.symm)
  rw [← e, under_deck, Function.IsFixedPt.iterate (t.nonsplit_job h hs)]

lemma split_period (h : w.under t.i = v) (hs : t.Split v) :
    Function.minimalPeriod (Spot.under t.job) w = t.d := by
  have : Fact t.d.Prime := ⟨t.prime⟩
  exact Function.minimalPeriod_eq_prime (t.under_job_d w) ((t.split_iff h).mp hs)

lemma split_inj (h : w.under t.i = v) (hs : t.Split v) :
    Set.InjOn (fun j => w.under (t.deck j)) (Finset.range t.d) := by
  rw [Finset.coe_range, ← t.split_period h hs]
  simp_rw [under_deck]
  exact Function.iterate_injOn_Iio_minimalPeriod

lemma split_card (hs : t.Split v) :
    (Finset.univ.filter (fun (w : Spot L r) => w.under t.i = v)).card = t.d := by
  obtain ⟨w,h⟩ := Spot.under_surjective t.i v
  have : Finset.univ.filter (fun (w : Spot L r) => w.under t.i = v) =
      (Finset.range t.d).image (fun j => w.under (t.deck j)) := by
    ext y
    simp
    exact ⟨fun hy => t.under_trans (h.trans hy.symm), by rintro ⟨_,_,rfl⟩; rw [under_deck_i,h]⟩
  rw [this, Finset.card_image_iff.mpr (t.split_inj h hs), Finset.card_range]

variable (h : w.under t.i = v)

lemma split_norm (hs : t.Split v) (x : w.F) :
    Spot.map t.i h (t.NSpot h x) = x := by
  rw [NSpot, Spot.normMap_apply, Spot.map_read, show B.normMap r t.i = t.NB r from rfl,
    i_NB, map_prod, Finset.prod_eq_single 0]
  · simp
  · intro j hj hj0
    have hw : w.under (t.deck j) ≠ w := fun e => hj0 (t.split_inj h hs hj
      (Finset.mem_range.mpr t.prime.pos) (by dsimp; rw [e, deck_zero, Spot.under_id]))
    rw [← deckB, ← Spot.map_read _ rfl, Spot.read_post_of_ne hw, map_one]
  · exact fun h => (h (Finset.mem_range.mpr t.prime.pos)).elim

lemma split_map_surjective (hs : t.Split v) : Function.Surjective (Spot.map t.i h) :=
  fun x => ⟨_, t.split_norm h hs x⟩

def splitEquiv (hs : t.Split v) : v.F ≃+* w.F :=
  RingEquiv.ofBijective _ ⟨(Spot.map t.i h).injective, t.split_map_surjective h hs⟩

lemma splitEquiv_apply (hs : t.Split v) (x : v.F) :
    t.splitEquiv h hs x = Spot.map t.i h x := by rfl

lemma splitEquiv_symm (hs : t.Split v) (x : w.F) :
    (t.splitEquiv h hs).symm x = t.NSpot h x :=
  (t.splitEquiv h hs).injective (by rw [RingEquiv.apply_symm_apply, splitEquiv_apply, t.split_norm h hs])

section
variable (hs : ¬ t.Split v)

abbrev localJob := Spot.map t.job (t.nonsplit_job h hs)

include hs

lemma nonsplit_map_post (x : v.F) :
    B.map r t.i (v.post x) = w.post (Spot.map t.i h x) := by
  refine B.ext_spot fun w' => ?_
  by_cases hw : w' = w
  · subst w'; rw [← Spot.map_read _ h, Spot.read_post, Spot.read_post]
  · rw [← Spot.map_read _ rfl, Spot.read_post_of_ne hw,
      Spot.read_post_of_ne (mt (t.nonsplit_unique h hs) hw), map_one]

lemma localJob_read (x : B L r) :
    t.localJob h hs (w.read x) = w.read (B.map r t.job x) :=
  Spot.map_read ..

lemma localJob_iterate_read (j : ℕ) (x : B L r) :
    (t.localJob h hs)^[j] (w.read x) = w.read ((B.map r t.job)^[j] x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, localJob_read]

lemma localJob_d (x : w.F) : (t.localJob h hs)^[t.d] x = x := by
  obtain ⟨x,rfl⟩ := w.read_surjective x
  rw [localJob_iterate_read, jobB_d]

lemma localJob_i (x : v.F) : t.localJob h hs (Spot.map t.i h x) = Spot.map t.i h x := by
  obtain ⟨x,rfl⟩ := v.read_surjective x
  rw [Spot.map_read, localJob_read, jobB_i]

lemma localJob_post (x : w.F) :
    B.map r t.job (w.post x) = w.post (t.localJob h hs x) := by
  refine B.ext_spot fun w' => ?_
  by_cases hw : w' = w
  · subst w'; rw [← t.localJob_read h hs, Spot.read_post, Spot.read_post]
  · have e : w'.under t.job ≠ w := fun e => hw (t.nonsplit_unique h hs
      (by rw [← under_job_i, e, h]))
    rw [← Spot.map_read _ rfl, Spot.read_post_of_ne hw, Spot.read_post_of_ne e, map_one]

lemma localJob_fixed (x : w.F) :
    t.localJob h hs x = x ↔ ∃ y, Spot.map t.i h y = x := by
  refine ⟨fun hx => ?_, by rintro ⟨_,rfl⟩; exact localJob_i ..⟩
  obtain ⟨y,hy⟩ := (t.fixedB (w.post x)).mp (by rw [t.localJob_post h hs, hx])
  exact ⟨v.read y, by rw [Spot.map_read, hy, Spot.read_post]⟩

lemma read_NB (x : B L r) :
    Spot.map t.i h (v.read (t.NB r x)) =
      ∏ j ∈ Finset.range t.d, (t.localJob h hs)^[j] (w.read x) := by
  rw [Spot.map_read, i_NB, map_prod]
  simp_rw [localJob_iterate_read]

lemma nonsplit_norm (x : w.F) :
    Spot.map t.i h (t.NSpot h x) = ∏ j ∈ Finset.range t.d, (t.localJob h hs)^[j] x := by
  rw [NSpot, Spot.normMap_apply]
  simpa only [Spot.read_post] using t.read_NB h hs (w.post x)

lemma nonsplit_read (x : B L r) :
    v.read (t.NB r x) = t.NSpot h (w.read x) := by
  apply (Spot.map t.i h).injective
  rw [t.read_NB h hs, t.nonsplit_norm h hs]

lemma nonsplit_norm_job (x : w.F) : t.NSpot h (t.localJob h hs x) = t.NSpot h x := by
  obtain ⟨x,rfl⟩ := w.read_surjective x
  rw [localJob_read, ← t.nonsplit_read h hs, ← t.nonsplit_read h hs, NB_job]
end

lemma NSpot_map (x : v.F) : t.NSpot h (Spot.map t.i h x) = x ^ t.stretch v := by
  unfold stretch
  split
  · rename_i hs
    rw [pow_one]
    apply (Spot.map t.i h).injective
    rw [t.split_norm h hs]
  · rename_i hs
    obtain ⟨x,rfl⟩ := v.read_surjective x
    rw [Spot.map_read, ← t.nonsplit_read h hs, NB_i, map_pow]

include h in
lemma deg : w.deg = v.deg * t.stretch v := by
  obtain ⟨x,hx⟩ := NormedField.exists_one_lt_norm v.F
  have hm : v.mass (t.NSpot h (Spot.map t.i h x)) = _ := Spot.normMap_mass _ _ _
  rw [NSpot_map, Spot.mass, Spot.mass, norm_pow, ← pow_mul, Spot.map_norm, mul_comm] at hm
  exact (pow_right_strictMono₀ hx).injective hm.symm

lemma norm_NSpot (x : w.F) : ‖t.NSpot h x‖ = ‖x‖ ^ t.stretch v := by
  rw [← pow_left_inj₀ (norm_nonneg _) (by positivity) (Nat.ne_of_gt v.deg_pos),
    ← pow_mul, mul_comm, ← t.deg h]
  exact Spot.normMap_mass _ _ _

section
variable (hs : ¬ t.Split v)

def localσ : w.F ≃+* w.F :=
  RingEquiv.ofBijective (t.localJob h hs) ⟨(t.localJob h hs).injective,
    fun x => ⟨(t.localJob h hs)^[t.d.pred] x, by
      rw [← Function.iterate_succ_apply' (t.localJob h hs), Nat.succ_pred_eq_of_pos t.prime.pos, localJob_d]⟩⟩

lemma localσ_apply (x : w.F) : t.localσ h hs x = t.localJob h hs x := by rfl

lemma localσ_order : orderOf (t.localσ h hs) = t.d := by
  have hp (n : ℕ) (x : w.F) : (t.localσ h hs ^ n) x = (t.localJob h hs)^[n] x := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← ih, pow_succ']
      rfl
  have : Fact t.d.Prime := ⟨t.prime⟩
  refine orderOf_eq_prime (RingEquiv.ext fun x => by rw [hp, localJob_d]; rfl) ?_
  intro he
  have h1 : t.σ = 1 := RingEquiv.ext fun x => w.diag.injective (by
    rw [show w.diag (t.σ x) = t.localσ h hs (w.diag x) from
      (Spot.map_diag t.job (t.nonsplit_job h hs) x).symm, he]
    rfl)
  exact t.prime.ne_one (t.order.symm.trans (by simp [h1]))

end

end

variable {p : Nat.Primes} {v : Spot K (some p)} {w : Spot L (some p)} (h : w.under t.i = v)

lemma NSpotU_pi : t.NSpotU h w.pi = v.pi ^ t.stretch v := by
  ext
  change t.NSpot h (w.pi : w.F) = _
  simpa using t.NSpot_map h (v.pi : v.F)

include h in
lemma NAU_P : t.NAU w.P = v.P ^ t.stretch v := by
  rw [Spot.P, Spot.P, ← map_pow, ← t.NSpotU_pi h]
  exact Units.ext (Ade.normMap_spot _ h (w.pi : w.F))
end Flight
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Slot -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

namespace Place
variable (v : Place K)


def plate (z : v.F × v.F) : Ade K × Ade K :=
  (v.post z.1 + v.post 0, v.post z.2)

lemma plate_cont : Continuous v.plate :=
  ((v.continuous_post.comp continuous_fst).add continuous_const).prodMk (v.continuous_post.comp continuous_snd)

lemma plate_traceDet (x : GL2 v.F) :
    v.plate (traceDet x) = traceDet (v.postG x) := by
  simp only [traceDet, plate, postG_a, postG_d, det_postG]
  refine Prod.ext (Ade.ext_place fun w => ?_) rfl
  by_cases hw : w = v
  · subst w; simp
  · simp [read_post_of_ne hw]

lemma read_plate (z : v.F × v.F) :
    Prod.map v.read v.read (v.plate z) = z := by simp [plate]

end Place

namespace Flight

variable (t : Flight K L) {r : Row} {v : Spot K r} {w : Spot L r}
    (h : w.under t.i = v) (hs : ¬ t.Split v)

lemma castUp_post (x : GL2 w.F) :
    t.castUp (w.place.postG x) =
      w.place.plate (stamp (t.localJob h hs) t.d x) := by
  rw [castUp, stamp, Place.plate_traceDet,
    map_bfold _ (τ := Ade.mapG t.job)
      (fun y => (Spot.mapG_post_endo t.job (t.nonsplit_job h hs) y).symm)]

include hs in
lemma castDown_post (x : GL2 v.F) :
    t.castDown (v.place.postG x) =
      w.place.plate (traceDet (Spot.mapG t.i h x)) := by
  rw [castDown, Place.plate_traceDet, Spot.mapG_post_unique t.i h
    (fun _ => t.nonsplit_unique h hs)]

lemma matches_nonsplit {A : Amp (GL2 w.F)} {B : Amp (GL2 v.F)}
    (eq : A.push (stamp (t.localJob h hs) t.d) =
       B.push (fun x => traceDet (Spot.mapG t.i h x))) :
    t.Matches (A.push w.place.postG) (B.push v.place.postG) := by
  have H := congrArg (Amp.push w.place.plate) eq
  rw [Amp.push_push _ (continuous_stamp _ _ (Spot.continuous_map _ _)) w.place.plate_cont,
    Amp.push_push _ (show Continuous (fun x => traceDet (Spot.mapG t.i h x)) from continuous_traceDet.comp (Spot.continuous_mapG _ _)) w.place.plate_cont] at H
  rw [Matches,
    Amp.push_push _ w.place.continuous_postG t.continuous_castUp,
    Amp.push_push _ v.place.continuous_postG t.continuous_castDown]
  simp_rw [t.castUp_post h hs, t.castDown_post h hs]
  exact H

end Flight

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Refraction -/
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

open Prism Amp

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

lemma stage_lift {𝕜 : Type} [RCLike 𝕜] (v : Spot F none)
    (e : 𝕜 →+* v.F) (he : Continuous e) (a : Knob → Amp (GL2 𝕜))
    (ea : ∀ h, h.loc v = (a h).push (GL2.map e)) (l : List Knob) :
    (l.map (·.ade v)).prod = ((l.map a).prod.push (GL2.map e)).push v.place.postG := by
  change _ = pushHom _ v.place.continuous_postG (pushHom _ (GL2.continuous_map he) _)
  rw [map_list_prod, map_list_prod,List.map_map,List.map_map]
  simp_rw [Knob.ade,ea]; rfl

lemma conjugate {K : Type} [NormedField K]
    (e : K ≃+* ℂ) (he : Isometry e)
    (s : K →+* K) (hs : Continuous s) (ne : s ≠ RingHom.id K) (z : ℂ) :
    s (e.symm z) = e.symm (conj z) := by
  let f := (e : K →+* ℂ).comp (s.comp (e.symm : ℂ →+* K))
  have cf : Continuous f := he.continuous.comp (hs.comp (iso_symm he).continuous)
  rcases Complex.ringHom_eq_id_or_conj_of_continuous cf with eq | eq
  · exfalso
    refine ne (RingHom.ext fun x => e.injective ?_)
    have a : f (e x) = e x := by rw [eq]; rfl
    simpa [f] using a
  · apply e.injective
    rw [e.apply_symm_apply]
    change f z = _
    rw [eq]

theorem match_nonsplit (t : Flight F E) (w : Spot E none) (v : Spot F none)
    (e : w.under t.i = v) (ns : ¬ t.Split v) (l : List Knob) :
    t.Matches (l.map (·.ade w)).prod (l.map (·.ade v)).prod := by
  obtain ⟨dw,dv,d⟩ : w.deg = 2 ∧ v.deg = 1 ∧ t.d = 2 := by
    have h := t.deg e
    rw [Flight.stretch, ite_eq_right ns] at h
    have := t.prime.two_le
    have := w.arch_cases
    rcases v.arch_cases with a|a <;> rw [a] at h <;> omega
  let j : ℂ →+* w.F := (w.cplx dw).symm
  have cj : Continuous j := (iso_symm (w.cplx_isometry dw)).continuous
  let i : ℝ →+* v.F := (v.real dv).symm
  have ci : Continuous i := (iso_symm (v.real_isometry dv)).continuous
  rw [stage_lift w j cj Knob.complex (fun h => h.loc_complex w dw),
    stage_lift v i ci Knob.real (fun h => h.loc_real v dv)]
  apply t.matches_nonsplit e ns
  have cls : Continuous (t.localJob e ns) := Spot.continuous_map _ _
  rw [push_push _ (GL2.continuous_map cj) (continuous_stamp _ _ cls),
    push_push _ (GL2.continuous_map ci)
      (show Continuous (fun x => traceDet (Spot.mapG t.i e x)) from continuous_traceDet.comp (Spot.continuous_mapG _ _))]

  let k := j.comp Complex.ofRealHom
  have ck : Continuous k := cj.comp Complex.continuous_ofReal
  have cp : Continuous (Prod.map k k) := by fun_prop
  have plus x : stamp (t.localJob e ns) t.d (GL2.map j x) = Prod.map k k (complexMark x) := by
    have ne : t.localJob e ns ≠ RingHom.id _ := by
      intro h
      have id : t.localσ e ns = 1 := RingEquiv.ext fun x => by rw [Flight.localσ_apply,h]; rfl
      have b := t.localσ_order e ns
      rw [id,orderOf_one,d] at b; contradiction
    have conj' z : t.localJob e ns (j z) = j (conj z) :=
      conjugate _ (w.cplx_isometry dw) _ cls ne z
    have mx : GL2.map (t.localJob e ns) (GL2.map j x) = GL2.map j (conjG x) := by
      apply GL2.ext <;> simp [conjG,conj']
    rw [d,stamp,bfold_succ',bfold_one,mx, ← map_mul, traceDet_map]
    exact Prod.ext (congrArg j (mark_trace x).symm) (congrArg j (mark_det x).symm)
  have minus x : traceDet (Spot.mapG t.i e (GL2.map i x)) = Prod.map k k (realMark x) := by
    have eq : (Spot.map t.i e).comp i = k := RingHom.ext fun y =>
      Rat.denseRange_cast.induction_on y
        (isClosed_eq (show Continuous _ from (Spot.continuous_map t.i e).comp ci) ck)
        (fun _ => by simp)
    change traceDet (GL2.map ((Spot.map t.i e).comp i) x) = _
    rw [eq,traceDet_map]; rfl
  simp_rw [plus, minus]
  rw [← push_push _ complexMark_cont cp, ← push_push _ realMark_cont cp, match_color]

end Arch
end OAI.NumberTheory.RankCircuits.LT
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Base.Good -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable {p : Nat.Primes}

lemma via_late (x : QB) : ∀ᶠ p in cofinite, ‖via p x‖ ≤ 1 := by
  let E := IntermediateField.adjoin ℚ {x}
  have : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral x)
  have : NumberField E := ⟨⟩
  let y : E := ⟨x,IntermediateField.mem_adjoin_simple_self ℚ _⟩
  filter_upwards [cofinite_row.mp (B.diag_late y)] with p hp
  have h := B.norm_le_iff.mp (B.mem_int.mp hp) (E.val.toRingHom : Emb E)
  change ‖liftAir (some p) x‖ ≤ 1 at h
  rwa [liftAir_some] at h

lemma via_eq_late {x : QB} (hx : x ≠ 0) : ∀ᶠ p in cofinite, ‖via p x‖ = 1 := by
  filter_upwards [via_late x, via_late x⁻¹] with p h h'
  rw [map_inv₀, norm_inv, inv_le_one₀ (norm_pos_iff.mpr ((map_ne_zero _).mpr hx))] at h'
  exact le_antisymm h h'

lemma good_late (K : Type) [Field K] [NumberField K] : ∀ᶠ p in cofinite, Good K p := by
  obtain ⟨x,hx⟩ := Emb.generator K
  have he (a b : Emb K) : ∀ᶠ p in cofinite, ‖via p (b x - a x)‖ < 1 → b = a := by
    by_cases h : b = a
    · simp [h]
    exact (via_eq_late (sub_ne_zero.mpr (hx.ne h))).mono fun _ he hl => (hl.ne he).elim
  filter_upwards [cofinite_large (Module.finrank ℚ K),
    eventually_all.mpr (fun a : Emb K => via_late (a x)),
    eventually_all.mpr (fun a => eventually_all.mpr (he a))] with p hl ha hp
  refine ⟨hl, fun g hg a => hp a _ ?_⟩
  rw [Emb.smul_apply, map_sub, via_loc]
  exact (mem_inertia_iff p).mp hg _ (ha a)

lemma Good.under (h : Good L p) (f : K →+* L) : Good K p where
  large := by
    rw [← Emb.card]
    refine lt_of_le_of_lt ?_ h.large
    rw [← Emb.card]
    exact Fintype.card_le_of_surjective (Emb.comp · f) (fun a => a.extend f)
  fixed g hg a := by
    obtain ⟨b,rfl⟩ := a.extend f
    rw [← Emb.smul_comp, h.fixed g hg b]

namespace Spot
variable (v : Spot K (some p))

lemma norm_p : ‖(p.val : v.F)‖ = (p.val : ℝ)⁻¹ := by
  rw [← v.norm_embed, map_natCast]
  exact North.norm_p p

lemma norm_p_pos : 0 < ‖(p.val : v.F)‖ :=
  norm_pos_iff.mpr (Nat.cast_ne_zero.mpr p.prop.ne_zero)

lemma norm_p_lt_one : ‖(p.val : v.F)‖ < 1 := by
  rw [← v.norm_embed, map_natCast]
  exact North.norm_p_lt_one p

lemma pi_mass : v.mass v.pi = (v.size : ℝ)⁻¹ := by
  simp [mass, size, norm_p]

lemma one_lt_size : 1 < v.size :=
  one_lt_pow₀ p.prop.one_lt v.deg_pos.ne'

lemma p_le_size : p.val ≤ v.size :=
  le_self_pow₀ p.prop.one_lt.le v.deg_pos.ne'

end Spot

namespace Good
variable (h : Good K p) (v : Spot K (some p))
include h

lemma inertia_embed (x : v.F) : ∀ g ∈ inertia p, g (v.embed x) = v.embed x := by
  intro g hg
  obtain ⟨x,rfl⟩ := v.read_surjective x
  rw [Spot.embed_read]
  simpa only [airLoc_some, h.fixed g hg] using (x.equiv g v.rep).symm

lemma norm_zpow {x : v.F} (hx : x ≠ 0) :
    ∃ n : ℤ, ‖x‖ = ‖(p.val : v.F)‖ ^ n := by
  simp only [← v.norm_embed, map_natCast]
  exact unram_zpow ((map_ne_zero _).mpr hx) (h.inertia_embed v x)

lemma factor (x : v.Fˣ) :
    ∃ (n : ℤ) (u : v.Fˣ), ‖(u : v.F)‖ = 1 ∧ x = v.pi ^ n * u := by
  obtain ⟨n,hn⟩ := h.norm_zpow v x.ne_zero
  exact ⟨n,x / v.pi ^ n, by simp [← hn], by simp⟩

lemma bound {x : v.F} : ‖x‖ < 1 ↔ ‖x‖ ≤ ‖(p.val : v.F)‖ := by
  refine ⟨?_, fun hx => hx.trans_lt v.norm_p_lt_one⟩
  simp only [← v.norm_embed, map_natCast]
  exact unram_bound (h.inertia_embed v x)

lemma boundB {x : B K (some p)} (hx : ‖x‖ < 1) : ‖x‖ ≤ (p.val : ℝ)⁻¹ := by
  apply B.norm_le_spots.mpr
  intro w
  rw [← w.norm_p, ← h.bound w]
  exact (B.norm_le_spots.mp le_rfl w).trans_lt hx
end Good
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Gate -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Spot
open GL2 Amp

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v : Spot K (some p))

lemma upper_mem_iw {x : v.F} : upper x ∈ v.iw ↔ ‖x‖ ≤ 1 := by
  simp [mem_iw, upper_mem_ballG]

lemma diagA_mem_iw {z : v.Fˣ} : diagA z ∈ v.iw ↔ ‖(z : v.F)‖ = 1 := by
  simp [mem_iw, diagA_mem_ballG]

lemma diagD_mem_iw {z : v.Fˣ} : diagD z ∈ v.iw ↔ ‖(z : v.F)‖ = 1 := by
  simp [mem_iw, diagD_mem_ballG]

def weft : GL2 v.F := ⟨0,1,1,0,by simp⟩

lemma weft_sq : v.weft * v.weft = 1 := by apply GL2.ext <;> simp [weft]

lemma weft_inv : v.weft⁻¹ = v.weft := (eq_inv_of_mul_eq_one_left v.weft_sq).symm

lemma weft_diagA (x : v.Fˣ) : v.weft * diagA x = diagD x * v.weft := by apply GL2.ext <;> simp [weft]

lemma weft_diagD (x : v.Fˣ) : v.weft * diagD x = diagA x * v.weft := by apply GL2.ext <;> simp [weft]

lemma weft_mem : v.weft ∈ v.ballG := by simp [mem_ballG, val_det, weft]

def gate : GL2 v.F := v.weft * diagA v.pi

lemma weft_gate : v.weft * v.gate = diagA v.pi := by rw [gate, ← mul_assoc, weft_sq, one_mul]

lemma gate_weft : v.gate * v.weft = diagD v.pi := by
  rw [gate, weft_diagA, mul_assoc, weft_sq, mul_one]

lemma gate_sq : v.gate * v.gate = scalar v.pi := by
  conv_lhs => lhs; rw [gate, weft_diagA]
  rw [mul_assoc, weft_gate]
  apply GL2.ext <;> simp

private lemma gate_norm (h : Good K p) {x} (hx : x ∈ v.iw) :
    v.gate⁻¹ * x * v.gate ∈ v.iw := by
  obtain ⟨ha,hb,_,hd,ht⟩ := mem_ballG.mp hx.1
  have hc := hx.2
  have t : det (v.gate⁻¹ * x * v.gate) = det x := by
    rw [map_mul, map_mul, map_inv, mul_comm _ (det x), inv_mul_cancel_right]
  have c' : ‖x.b * p.val‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left v.norm_p_pos.le hb).trans_lt v.norm_p_lt_one
  have b' : ‖(p.val : v.F)‖⁻¹ * ‖x.c‖ ≤ 1 := by
    rwa [inv_mul_le_iff₀ v.norm_p_pos, mul_one, ← h.bound]
  rw [mem_iw, mem_ballG, t, gate, mul_inv_rev, v.weft_inv, ← map_inv]
  have d' : (p.val : v.F)⁻¹ * x.d * p.val = x.d := by
    rw [mul_comm _ x.d, inv_mul_cancel_right₀ (norm_pos_iff.mp v.norm_p_pos)]
  rw [norm_mul] at c'
  simp [weft, -map_inv, d']
  exact ⟨⟨hd,b',c'.le,ha,ht⟩,c'⟩

lemma eI_gate (h : Good K p) : Commute v.eI (point (v.place.postG v.gate)) := by
  rw [← push_point v.place.continuous_postG]
  refine Commute.map (show Commute (Amp.sub v.iw) (point v.gate) from ?_)
    (pushHom _ v.place.continuous_postG)
  refine (avg_sub v.iw_compact).commutes_normalizing _ (fun x => ⟨fun hx => ?_, v.gate_norm h⟩)
  have := v.gate_norm h hx
  rwa [← mul_assoc, ← mul_assoc, ← mul_inv_rev, mul_assoc, gate_sq,
    mul_assoc, (scalar_commute ..).symm.eq, inv_mul_cancel_left] at this

lemma gate_sq_global : point (v.place.postG v.gate) * point (v.place.postG v.gate) = v.Z := by
  rw [← point_mul, ← map_mul, gate_sq, Place.postG_scalar, Z, P]

lemma weft_gate_global : point (v.place.postG v.weft) * point (v.place.postG v.gate) =
    point (diagA v.P) := by
  rw [← point_mul, ← map_mul, weft_gate, Place.postG_diagA, P]

lemma T_gate : v.T =
    (v.rootQ + v.rootQ⁻¹) • (v.eK * point (v.place.postG v.gate) * v.eK) := by
  rw [T, ← weft_gate_global, ← mul_assoc, v.eK_mul_point v.weft_mem]

lemma Z_mul_star_T : v.Z * star v.T = v.T := by
  rw [T_gate, star_smul, star_mul, star_mul, star_point, star_eK, mul_smul_comm,
      (v.Z_commute _).left_comm, ← mul_assoc v.Z, ← gate_sq_global,
      ← point_mul, ← point_mul, mul_inv_cancel_right, mul_assoc]
  simp [rootQ]

lemma star_T : star v.T = star v.Z * v.T := by
  conv_rhs => rw [← Z_mul_star_T, ← mul_assoc, star_Z_mul_Z, one_mul]

lemma T_commute_star : Commute v.T (star v.T) := by
  rw [star_T]
  simpa using ((v.Z_commute (star v.T)).symm.star_star).mul_right (.refl _)

end Spot

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Geo.Modulus -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


















open MeasureTheory MeasureTheory.Measure Metric Filter Set Module
open scoped Pointwise ENNReal NNReal


class JacGround (𝕜 : Type) [NontriviallyNormedField 𝕜] : Prop where
  map_det {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsAddHaarMeasure μ]
    {f : E →ₗ[𝕜] E} (hf : LinearMap.det f ≠ 0) :
    Measure.map f μ = ENNReal.ofReal ‖(LinearMap.det f)⁻¹‖ • μ

instance : JacGround ℝ := ⟨by intros; apply map_linearMap_addHaar_eq_smul_addHaar; assumption⟩

section padic

variable {p : ℕ} [Fact p.Prime]

variable [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
  (μ : Measure ℚ_[p]) [μ.IsAddHaarMeasure]

private theorem ball_count :
    μ (closedBall 0 1) = p * μ (closedBall 0 (p : ℝ)⁻¹) := by
  have hh (x : ℚ_[p]) : ‖x‖ < 1 ↔ x ∈ closedBall 0 (p : ℝ)⁻¹ := by
    simpa using Padic.norm_lt_pow_iff_norm_le_pow_sub_one x 0
  let S (i : ℕ) := (fun x : ℚ_[p] => x - i) ⁻¹' closedBall 0 (p : ℝ)⁻¹
  have hex (x : ℚ_[p]) (h : ‖x‖ ≤ 1) : ∃! i, i < p ∧ x ∈ S i := by
    simpa only [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
      ← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_def, hh, S, mem_preimage,
      PadicInt.coe_sub, PadicInt.coe_natCast] using!
      PadicInt.existsUnique_mem_range ⟨x, h⟩
  have sub {x} {i} (h : x ∈ S i) : ‖x‖ ≤ 1 := by
    nth_rw 1 [← sub_add_cancel x i]
    refine (Padic.nonarchimedean ..).trans (max_le ((hh _).mpr h).le ?_)
    simpa using (show ‖(((i : ℤ_[p]) : ℚ_[p]))‖ ≤ 1 from (i : ℤ_[p]).2)
  have dj : Pairwise (Function.onFun Disjoint (fun i : Fin p => S i)) := by
    intro i j h
    exact disjoint_left.mpr fun {x} hi hj =>
      h (Fin.ext ((hex x (sub hi)).unique ⟨i.2, hi⟩ ⟨j.2, hj⟩))
  have union : closedBall 0 1 = ⋃ i : Fin p, S i := by
    ext x
    rw [mem_closedBall_zero_iff, mem_iUnion]
    refine ⟨fun h => ?_, fun ⟨_,h⟩ => sub h⟩
    obtain ⟨i, hi, hs⟩ := (hex x h).exists
    exact ⟨⟨i, hi⟩, hs⟩
  rw [union, measure_iUnion dj (fun i =>
    measurableSet_closedBall.preimage (by fun_prop)), tsum_fintype]
  simp only [S, sub_eq_add_neg, measure_preimage_add_right]
  simp

include μ in
private theorem dist_char (x : ℚ_[p]ˣ) :
    distribHaarChar ℚ_[p] x = ‖(x : ℚ_[p])‖₊ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let P : ℚ_[p]ˣ := Units.mk0 p (Nat.cast_ne_zero.mpr hp.ne')
  let n := Padic.valuation (x : ℚ_[p])
  have un (a b : ℚ_[p]ˣ) (h : ‖(a : ℚ_[p])‖ = ‖(b : ℚ_[p])‖) :
      distribHaarChar ℚ_[p] a = distribHaarChar ℚ_[p] b := by
    apply distribHaarChar_eq_of_measure_smul_eq_mul
      (measure_closedBall_pos μ 0 zero_lt_one).ne'
      (isCompact_closedBall ..).measure_lt_top.ne
    rw [distribHaarChar_mul]
    change μ ((a : ℚ_[p]) • _) = μ ((b : ℚ_[p]) • _)
    rw [smul_closedBall' a.ne_zero, smul_closedBall' b.ne_zero, h, smul_zero, smul_zero]
  have N : ‖(x : ℚ_[p])‖ = (p : ℝ)⁻¹ ^ n := by
    rw [Padic.norm_eq_zpow_neg_valuation x.ne_zero, zpow_neg, inv_zpow]
  have hP : distribHaarChar ℚ_[p] P = (p : ℝ≥0)⁻¹ := by
    apply distribHaarChar_eq_of_measure_smul_eq_mul
      (measure_closedBall_pos μ 0 zero_lt_one).ne'
      (isCompact_closedBall ..).measure_lt_top.ne
    change μ ((p : ℚ_[p]) • _) = _
    rw [smul_closedBall' (Nat.cast_ne_zero.mpr hp.ne'), smul_zero, Padic.norm_p, mul_one, ball_count]
    rw [ENNReal.coe_inv (by positivity), ENNReal.coe_natCast,
      ENNReal.inv_mul_cancel_left (by positivity) (by simp)]
  rw [un x (P ^ n) (by rw [N, Units.val_zpow_eq_zpow_val, norm_zpow]; simp [P, Padic.norm_p]),
    map_zpow, hP]
  apply NNReal.eq; simpa using N.symm

private theorem scale_base (a : ℚ_[p]) (ha : a ≠ 0) (s : Set ℚ_[p]) :
    ENNReal.ofReal ‖a‖ * μ ((a * ·) ⁻¹' s) = μ s := by
  let u := Units.mk0 a ha
  rw [show ENNReal.ofReal ‖a‖ = distribHaarChar ℚ_[p] u by rw [dist_char μ]; simp [u]; rfl,
    distribHaarChar_mul]
  rw [show u • ((a * ·) ⁻¹' s) = s from image_preimage_eq _ (by
    intro y; exact ⟨a⁻¹ * y, mul_inv_cancel_left₀ ha _⟩)]

end padic

section port

open Matrix

variable {p : ℕ} [Fact p.Prime]
  [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
  (ν : Measure ℚ_[p]) [IsAddHaarMeasure ν]
  {ι : Type} [Fintype ι]

private theorem smul_map_diagonal_volume_pi [DecidableEq ι] {D : ι → ℚ_[p]} (h : det (diagonal D) ≠ 0) :
    ENNReal.ofReal (norm (det (diagonal D))) • Measure.map (toLin' (diagonal D)) (Measure.pi fun _ : ι => ν) =
      Measure.pi fun _ : ι => ν := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  simp only [det_diagonal, Measure.coe_smul, smul_eq_mul, Pi.smul_apply]
  rw [Measure.map_apply _ (MeasurableSet.univ_pi hs)]
  swap; · exact Continuous.measurable (LinearMap.continuous_on_pi _)
  have :
    (Matrix.toLin' (diagonal D) ⁻¹' Set.pi Set.univ fun i : ι => s i) =
      Set.pi Set.univ fun i : ι => (D i * ·) ⁻¹' s i := by
    ext f
    simp only [LinearMap.coe_proj, smul_eq_mul, LinearMap.smul_apply, mem_univ_pi,
      mem_preimage, LinearMap.pi_apply, diagonal_toLin']
  have B : ∀ i, ENNReal.ofReal (norm (D i)) * ν ((D i * ·) ⁻¹' s i) = ν (s i) := by
    intro i
    have A : D i ≠ 0 := by
      simp only [det_diagonal, Ne] at h
      exact Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i)
    exact scale_base ν (D i) A _
  rw [this, Measure.pi_pi, norm_prod,
    ENNReal.ofReal_prod_of_nonneg fun i _ => norm_nonneg (D i), ← Finset.prod_mul_distrib]
  simp only [B]

private theorem volume_preserving_transvectionStruct [DecidableEq ι] (t : TransvectionStruct ι ℚ_[p]) :
    MeasurePreserving (toLin' t.toMatrix) (Measure.pi fun _ : ι => ν) (Measure.pi fun _ : ι => ν) := by
  have ht : Measurable (toLin' t.toMatrix) :=
    (toLin' t.toMatrix).continuous_of_finiteDimensional.measurable
  refine ⟨ht, ?_⟩
  refine (pi_eq fun s hs ↦ ?_).symm
  have h2s : MeasurableSet (univ.pi s) := .pi countable_univ fun i _ ↦ hs i
  simp_rw [← pi_pi, ← lintegral_indicator_one h2s]
  rw [lintegral_map (measurable_one.indicator h2s) ht]
  refine lintegral_eq_of_lmarginal_eq {t.i} ((measurable_one.indicator h2s).comp ht)
    (measurable_one.indicator h2s) ?_
  simp_rw [lmarginal_singleton]
  ext x
  cases t with | mk t_i t_j t_hij t_c =>
  simp [transvection, single_mulVec, t_hij.symm, ← Function.update_add,
    lintegral_add_right_eq_self fun xᵢ ↦ indicator (univ.pi s) 1 (Function.update x t_i xᵢ)]

private theorem map_matrix_volume_pi_eq_smul_volume_pi [DecidableEq ι] {M : Matrix ι ι ℚ_[p]} (hM : det M ≠ 0) :
    Measure.map (toLin' M) (Measure.pi fun _ : ι => ν) = ENNReal.ofReal (norm (det M)⁻¹) • (Measure.pi fun _ : ι => ν) := by
  apply diagonal_transvection_induction_of_det_ne_zero _ M hM
  · intro D hD
    conv_rhs => rw [← smul_map_diagonal_volume_pi ν hD]
    rw [smul_smul, ← ENNReal.ofReal_mul (norm_nonneg _), ← norm_mul, inv_mul_cancel₀ hD, norm_one,
      ENNReal.ofReal_one, one_smul]
  · intro t
    simp_rw [Matrix.TransvectionStruct.det, inv_one, norm_one, ENNReal.ofReal_one, one_smul,
      (volume_preserving_transvectionStruct ν _).map_eq]
  · intro A B _ _ IHA IHB
    rw [toLin'_mul, det_mul, LinearMap.coe_comp, ← Measure.map_map, IHB, Measure.map_smul, IHA,
      smul_smul, ← ENNReal.ofReal_mul (norm_nonneg _), ← norm_mul, mul_comm, mul_inv]
    all_goals
      first
      | exact (LinearMap.continuous_on_pi _).measurable
      | exact (LinearMap.continuous_on_pi _).measurable.aemeasurable

private theorem map_linearMap_volume_pi_eq_smul_volume_pi {f : (ι → ℚ_[p]) →ₗ[ℚ_[p]] ι → ℚ_[p]}
    (hf : LinearMap.det f ≠ 0) : Measure.map f (Measure.pi fun _ : ι => ν) =
      ENNReal.ofReal (norm (LinearMap.det f)⁻¹) • (Measure.pi fun _ : ι => ν) := by
  classical
    let M := LinearMap.toMatrix' f
    have A : LinearMap.det f = det M := by simp only [M, LinearMap.det_toMatrix']
    have B : f = toLin' M := by simp only [M, toLin'_toMatrix']
    rw [A, B]
    apply map_matrix_volume_pi_eq_smul_volume_pi ν
    rwa [A] at hf

private theorem map_linearMap_addHaar_pi_eq_smul_addHaar {ι : Type} [Finite ι] {f : (ι → ℚ_[p]) →ₗ[ℚ_[p]] ι → ℚ_[p]}
    (hf : LinearMap.det f ≠ 0) (μ : Measure (ι → ℚ_[p])) [IsAddHaarMeasure μ] :
    Measure.map f μ = ENNReal.ofReal (norm (LinearMap.det f)⁻¹) • μ := by
  cases nonempty_fintype ι
  let ν₀ : Measure ℚ_[p] := addHaar
  rw [isAddLeftInvariant_eq_smul μ (Measure.pi fun _ : ι => ν₀), Measure.map_smul,
    map_linearMap_volume_pi_eq_smul_volume_pi ν₀ hf, smul_comm]
  exact f.continuous_on_pi.measurable.aemeasurable

end port

instance (p : ℕ) [Fact p.Prime] : JacGround ℚ_[p] where
 map_det {E} _ _ _ _ _ μ _ {f} hf := by
  borelize ℚ_[p]
  let ι := Fin (finrank ℚ_[p] E)
  have : FiniteDimensional ℚ_[p] (ι → ℚ_[p]) := by infer_instance
  have : finrank ℚ_[p] E = finrank ℚ_[p] (ι → ℚ_[p]) := by simp [ι]
  have e : E ≃ₗ[ℚ_[p]] ι → ℚ_[p] := LinearEquiv.ofFinrankEq E (ι → ℚ_[p]) this
  obtain ⟨g, hg⟩ : ∃ g, g = (e : E →ₗ[ℚ_[p]] ι → ℚ_[p]).comp (f.comp (e.symm : (ι → ℚ_[p]) →ₗ[ℚ_[p]] E)) := ⟨_, rfl⟩
  have gdet : LinearMap.det g = LinearMap.det f := by rw [hg]; exact LinearMap.det_conj f e
  rw [← gdet] at hf ⊢
  have fg : f = (e.symm : (ι → ℚ_[p]) →ₗ[ℚ_[p]] E).comp (g.comp (e : E →ₗ[ℚ_[p]] ι → ℚ_[p])) := by
    ext x
    simp only [LinearEquiv.coe_coe, Function.comp_apply, LinearMap.coe_comp,
      LinearEquiv.symm_apply_apply, hg]
  simp only [fg, LinearEquiv.coe_coe, LinearMap.coe_comp]
  have Ce : Continuous e := (e : E →ₗ[ℚ_[p]] ι → ℚ_[p]).continuous_of_finiteDimensional
  have Cg : Continuous g := LinearMap.continuous_of_finiteDimensional g
  have Cesymm : Continuous e.symm := (e.symm : (ι → ℚ_[p]) →ₗ[ℚ_[p]] E).continuous_of_finiteDimensional
  rw [← map_map Cesymm.measurable (Cg.comp Ce).measurable, ← map_map Cg.measurable Ce.measurable]
  have : IsAddHaarMeasure (map e μ) := (e : E ≃+ (ι → ℚ_[p])).isAddHaarMeasure_map μ Ce Cesymm
  have ecomp : e.symm ∘ e = id := by
    ext x; simp only [id, Function.comp_apply, LinearEquiv.symm_apply_apply]
  rw [map_linearMap_addHaar_pi_eq_smul_addHaar hf (map e μ), Measure.map_smul,
    map_map Cesymm.measurable Ce.measurable, ecomp, Measure.map_id]
  exact Cesymm.measurable.aemeasurable

theorem JacGround.image_det {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [JacGround 𝕜]
    {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsAddHaarMeasure μ]
    {f : E →ₗ[𝕜] E} (hf : LinearMap.det f ≠ 0) (s : Set E) :
    μ (f '' s) = ENNReal.ofReal ‖LinearMap.det f‖ * μ s := by
  have h : MeasurableEmbedding f := (f.equivOfDetNeZero hf).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  conv_rhs =>
    rhs
    rw [← preimage_image_eq s h.injective, ← h.map_apply, JacGround.map_det μ hf,
      Measure.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg _), ← norm_mul, mul_inv_cancel₀ hf,
    norm_one, ENNReal.ofReal_one, one_mul]

end OAI.NumberTheory.RankCircuits.LT.Geo
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Base.Scale -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal


instance (r : Row) : Geo.JacGround (Ground r) := by
  cases r <;> dsimp [Ground] <;> infer_instance

namespace Spot
variable (v : Spot K r)

lemma norm_hom (f : v.F →ₐ[Ground r] Air r) (x : v.F) : ‖f x‖ = ‖x‖ := by
  obtain ⟨a,rfl⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨v.lift_injective, by rw [AlgHom.card, finrank, Fintype.card_coe]; rfl⟩).2 f
  obtain ⟨x,rfl⟩ := v.read_surjective x
  rw [lift_read, v.norm_read ((v.mem_fiber _).mp a.property)]

lemma mass_norm (x : v.F) : v.mass x = ‖Algebra.norm (Ground r) x‖ := by
  rw [← norm_algebraMap' (Air r), Algebra.norm_eq_prod_embeddings, norm_prod]
  simp [v.norm_hom, mass, AlgHom.card, v.finrank]

variable (μ : Measure v.F) [IsAddHaarMeasure μ]

lemma measure_mul {x : v.F} (hx : x ≠ 0) (s : Set v.F) :
    μ ((x * ·) '' s) = ENNReal.ofReal (v.mass x) * μ s := by
  rw [mass_norm, Algebra.norm_apply]
  exact Geo.JacGround.image_det μ (f:=Algebra.lmul (Ground r) v.F x)
    (by rw [← Algebra.norm_apply]; exact Algebra.norm_ne_zero_iff.mpr hx) s

lemma map_mul_measure {x : v.F} (hx : x ≠ 0) :
    μ.map (x * ·) = ENNReal.ofReal ((v.mass x)⁻¹) • μ := by
  rw [mass_norm, Algebra.norm_apply, ← norm_inv]
  exact Geo.JacGround.map_det μ (f:=Algebra.lmul (Ground r) v.F x)
    (by rw [← Algebra.norm_apply]; exact Algebra.norm_ne_zero_iff.mpr hx)

end Spot

namespace B

lemma basis_repr_diag {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ K) (r : Row)
    (x : K) (i : ι) :
    (basis r b).repr (diag r x) i = (b.repr x i : Ground r) := by
  nth_rw 1 [← b.sum_repr x]
  have hms : ∀ (s : Finset ι) (g : ι → K), diag r (∑ j ∈ s, g j) = ∑ j ∈ s, diag r (g j) :=
    fun s g => Finset.induction_on s (by simp) (fun a s ha ih => by simp [Finset.sum_insert ha, ih])
  rw [hms]
  simp [diag_qsmul, ← basis_apply, Finsupp.single_apply]

lemma norm_diag (r : Row) (x : K) :
    Algebra.norm (Ground r) (diag r x) = (Algebra.norm ℚ x : Ground r) := by
  let b := Module.finBasis ℚ K
  change _ = Rat.castHom (Ground r) _
  rw [Algebra.norm_eq_matrix_det (basis r b), Algebra.norm_eq_matrix_det b, RingHom.map_det]
  congr 1
  ext
  simp [Algebra.leftMulMatrix_eq_repr_mul, basis_apply, ← map_mul, basis_repr_diag]

lemma mass_diag (r : Row) (x : K) :
    (diag r x).mass = ‖(Algebra.norm ℚ x : Ground r)‖ := by
  simp only [mass, diag_apply, ← norm_prod, ← map_prod]
  rw [Fintype.prod_equiv Emb.alg (fun a => a x) (fun a => a x) (fun _ => rfl),
    ← Algebra.norm_eq_prod_embeddings, eq_ratCast, map_ratCast]
  exact (show _ = ‖algebraMap (Ground r) (Air r) ((Algebra.norm ℚ x : Ground r))‖ by
    rw [map_ratCast]).trans (norm_algebraMap' _ _)

lemma continuous_mass : Continuous (mass (K:=K) (r:=r)) := by
  have h (a : Emb K) : Continuous (fun x : B K r => ‖x a‖) := (continuous_ap (a := a)).norm
  unfold mass
  exact Finset.induction_on (Finset.univ : Finset (Emb K))
    (by simp only [Finset.prod_empty]; exact continuous_const)
    (fun a s ha ih => by simp only [Finset.prod_insert ha]; exact (h a).mul ih)

lemma mass_norm (x : B K r) : x.mass = ‖Algebra.norm (Ground r) x‖ := by
  refine DenseRange.induction_on (dense K r) x (isClosed_eq continuous_mass (Continuous.norm ?_))
    (fun x => by rw [mass_diag, norm_diag])
  change Continuous (fun y : B K r => Algebra.norm (Ground r) y)
  simp_rw [Algebra.norm_eq_matrix_det (Module.finBasis (Ground r) (B K r))]
  exact Continuous.matrix_det
    (Algebra.leftMulMatrix (Module.finBasis (Ground r) (B K r))).toLinearMap.continuous_of_finiteDimensional

lemma mass_pos {x : B K r} (hx : IsUnit x) : 0 < x.mass := by
  rw [mass_norm, norm_pos_iff]
  exact (hx.map _).ne_zero

variable (μ : Measure (B K r)) [IsAddHaarMeasure μ]

lemma measure_mul {x : B K r} (hx : IsUnit x) (s : Set (B K r)) :
    μ ((x * ·) '' s) = ENNReal.ofReal x.mass * μ s := by
  rw [mass_norm, Algebra.norm_apply]
  exact Geo.JacGround.image_det μ (f:=Algebra.lmul (Ground r) _ x)
    (by rw [← Algebra.norm_apply]; exact (hx.map _).ne_zero) s

lemma map_mul_measure {x : B K r} (hx : IsUnit x) :
    μ.map (x * ·) = ENNReal.ofReal x.mass⁻¹ • μ := by
  rw [mass_norm, Algebra.norm_apply, ← norm_inv]
  exact Geo.JacGround.map_det μ (f:=Algebra.lmul (Ground r) _ x)
    (by rw [← Algebra.norm_apply]; exact (hx.map _).ne_zero)
end B
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Base.Reps -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace Spot
variable {p : Nat.Primes} (v : Spot K (some p))

open Metric IsUltrametricDist

private def pick (s : Set v.F) : v.F := if 0 ∈ s then 0 else if h : s.Nonempty then h.choose else 0

def round (x : v.F) : v.F := v.pick (ball x 1)

@[simp] lemma round_zero : v.round 0 = 0 := by simp [round, pick]

lemma round_ball (x : v.F) : x ∈ ball (v.round x) 1 := by
  rw [mem_ball_comm]
  unfold round pick
  split
  · assumption
  · rw [dite_eq_left (nonempty_ball.mpr one_pos)]
    exact Set.Nonempty.some_mem _

lemma round_eq {x y : v.F} (h : x ∈ ball y 1) : v.round x = v.round y :=
  congrArg v.pick (ball_eq_of_mem h).symm

@[simp] lemma round_round (x : v.F) : v.round (v.round x) = v.round x :=
  (v.round_eq (v.round_ball x)).symm

private lemma ball_int {x y : v.F} (hx : x ∈ ball y 1) (hy : ‖y‖ ≤ 1) : ‖x‖ ≤ 1 := by
  rw [mem_ball, dist_eq_norm] at hx
  simpa using (norm_add_le_max (x-y) y).trans (max_le hx.le hy)

private lemma finite_reps : {x : v.F | ‖x‖ ≤ 1 ∧ v.round x = x}.Finite := by
  obtain ⟨s,_,hs,h⟩ := v.int_compact.finite_cover_balls one_pos
  refine (hs.image v.round).subset ?_
  rintro x ⟨hx,rfl'⟩
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (h (mem_int.mpr hx))
  exact ⟨y,hy,(v.round_eq hxy).symm.trans rfl'⟩

def reps : Finset v.F := v.finite_reps.toFinset

lemma mem_reps {x : v.F} : x ∈ v.reps ↔ ‖x‖ ≤ 1 ∧ v.round x = x := by simp [reps]

lemma reps_norm {x : v.F} (hx : x ∈ v.reps) : ‖x‖ ≤ 1 := (v.mem_reps.mp hx).1

@[simp] lemma zero_mem_reps : 0 ∈ v.reps := by simp [mem_reps]

lemma round_mem {x : v.F} (hx : ‖x‖ ≤ 1) : v.round x ∈ v.reps :=
  v.mem_reps.mpr ⟨v.ball_int (mem_ball_comm.mp (v.round_ball x)) hx, v.round_round x⟩

lemma round_eq_of_mem {x y : v.F} (hy : y ∈ v.reps) (h : x ∈ ball y 1) : v.round x = y :=
  (v.round_eq h).trans (v.mem_reps.mp hy).2

lemma reps_sep {x y : v.F} (hx : x ∈ v.reps) (hy : y ∈ v.reps) (h : ‖x - y‖ < 1) : x = y :=
  (v.mem_reps.mp hx).2.symm.trans (v.round_eq_of_mem hy (by rwa [mem_ball,dist_eq_norm]))

lemma reps_cover {x : v.F} (hx : ‖x‖ ≤ 1) : ∃! y, y ∈ v.reps ∧ ‖x - y‖ < 1 :=
  ⟨v.round x, ⟨v.round_mem hx, by rw [← dist_eq_norm]; exact v.round_ball x⟩,
    fun _ h => (v.round_eq_of_mem h.1 (by rw [mem_ball,dist_eq_norm]; exact h.2)).symm⟩

private lemma reps_measure (μ : Measure v.F) [IsAddHaarMeasure μ] :
    μ ↑v.int = v.reps.card * μ (ball 0 1) := by
  have e : (v.int : Set v.F) = ⋃ y : v.reps, ball (y : v.F) 1 := by
    ext x
    rw [Set.mem_iUnion]
    exact ⟨fun hx => ⟨⟨_,v.round_mem (mem_int.mp hx)⟩,v.round_ball x⟩,
      by rintro ⟨y,h⟩; exact mem_int.mpr (v.ball_int h (v.reps_norm y.property))⟩
  rw [e, measure_iUnion _ (fun _ => measurableSet_ball), tsum_fintype]
  · rw [Finset.sum_congr rfl (fun y _ => μ.addHaar_ball_center _ 1)]
    simp
  · exact fun y z h => Set.disjoint_left.mpr fun _ hy hz =>
      h (Subtype.ext ((v.round_eq_of_mem y.property hy).symm.trans (v.round_eq_of_mem z.property hz)))

lemma int_pi (h : Good K p) : ((v.pi : v.F) * ·) '' v.int = ball 0 1 := by
  ext x
  rw [mem_ball_zero_iff, h.bound]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [norm_mul, coe_pi]
    exact mul_le_of_le_one_right (norm_nonneg _) (mem_int.mp hy)
  · intro hx
    refine ⟨x / v.pi, mem_int.mpr ?_, mul_div_cancel₀ _ v.pi.ne_zero⟩
    rwa [norm_div, coe_pi, div_le_one v.norm_p_pos]

lemma card_reps (h : Good K p) : v.reps.card = v.size := by
  let μ : Measure v.F := addHaar
  have hs : v.size ≠ 0 := (lt_trans zero_lt_one v.one_lt_size).ne'
  have he := v.measure_mul μ v.pi.ne_zero v.int
  rw [v.int_pi h, pi_mass, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast] at he
  have hh : (v.reps.card : ℝ≥0∞) = v.size := by
    have hp : 0 < μ (ball 0 1) := isOpen_ball.measure_pos μ (nonempty_ball.mpr one_pos)
    apply (ENNReal.mul_left_inj hp.ne' measure_ball_lt_top.ne).mp
    rw [← reps_measure, he, ENNReal.mul_inv_cancel_left (by positivity) (by simp)]
  exact_mod_cast hh
end Spot
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Terraces -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Spot
open GL2 Amp

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v : Spot K (some p))

def rail : Option v.reps → GL2 v.F
  | none => 1
  | some x => upper (x : v.F) * v.weft

lemma rail_mem : ∀ i, v.rail i ∈ v.ballG
  | none => v.ballG.one_mem
  | some x => v.ballG.mul_mem (upper_mem_ballG.mpr (v.reps_norm x.property)) v.weft_mem

lemma rail_cover (g : GL2 v.F) (hg : g ∈ v.ballG) :
    ∃ i, (v.rail i)⁻¹ * g ∈ v.iw := by
  obtain ⟨ha,_,hc,_⟩ := mem_ballG.mp hg
  rcases hc.lt_or_eq with hc|hc
  · exact ⟨none, by simp [rail, mem_iw, hg, hc]⟩
  obtain ⟨x,⟨hx,l⟩,_⟩ := v.reps_cover (x := g.a / g.c) (by rwa [norm_div, hc, div_one])
  refine ⟨some ⟨x,hx⟩, v.ballG.mul_mem (v.ballG.inv_mem (v.rail_mem _)) hg, ?_⟩
  have : ‖g.a - x * g.c‖ < 1 := by
    have z : g.c ≠ 0 := norm_pos_iff.mp (hc.symm ▸ one_pos)
    rwa [div_sub' z, mul_comm g.c, norm_div, hc, div_one] at l
  rw [rail, mul_inv_rev, ← upper_neg, weft_inv]
  simpa [weft, sub_eq_add_neg]


private lemma rail_sep (i j : Option v.reps) (h : (v.rail i)⁻¹ * v.rail j ∈ v.iw) :
    i = j := by
  have l := h.2
  rcases i with _ | x
  · rcases j with _ | y
    · rfl
    · simp [rail, weft] at l
  rw [rail, mul_inv_rev, ← upper_neg, weft_inv] at l
  rcases j with _ | y
  · simp [rail, weft] at l
  · symm
    refine congrArg some (Subtype.ext (v.reps_sep y.property x.property ?_))
    simpa [rail, weft, sub_eq_add_neg, add_comm] using l

lemma terrace (good : Good K p) :
    ((v.size : ℂ) + 1) • v.eK =
      v.eI + ∑ x ∈ v.reps, point (v.place.postG (upper x * v.weft)) * v.eI := by
  have := congrArg (pushHom _ v.place.continuous_postG)
    ((avg_sub v.ballG_compact).terrace (avg_sub v.iw_compact)
     v.iw_le v.rail v.rail_mem v.rail_cover v.rail_sep)
  rw [map_smul, map_sum, Fintype.sum_option] at this
  simp only [rail, map_mul] at this
  simp only [pushHom_apply, push_point v.place.continuous_postG,
    map_one, point_one, one_mul, Fintype.card_option, Fintype.card_coe, v.card_reps good,
    Nat.cast_add, Nat.cast_one] at this
  rw [← Finset.sum_attach]
  exact this

lemma iw_cosets (good : Good K p) :
    ((v.size : ℂ) + 1) • v.eK =
      v.eI + (v.size : ℂ) • (v.eI * point (v.place.postG v.weft) * v.eI) := by
  have e := congrArg (v.eI * ·) (v.terrace good)
  rw [mul_smul_comm, eI_mul_eK, mul_add, eI_mul_self, Finset.mul_sum] at e
  rw [e, ← v.card_reps good, Nat.cast_smul_eq_nsmul, ← Finset.sum_const]
  refine congrArg _ (Finset.sum_congr rfl (fun x hx => ?_))
  rw [map_mul, point_mul, ← mul_assoc, ← mul_assoc,
      v.eI_mul_point (v.upper_mem_iw.mpr (v.reps_norm hx))]

end Spot

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Action -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Spot
open GL2 Amp

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v : Spot K (some p))

lemma T_formula (good : Good K p) :
    v.T = v.rootQ⁻¹ •
      (((∑ x ∈ v.reps, point (v.place.postG (upper x) * diagA v.P)) +
        point (diagD v.P)) * v.eK) := by
  have size : v.rootQ + v.rootQ⁻¹ = v.rootQ⁻¹ * ((v.size : ℂ) + 1) := by
    rw [mul_add, mul_one, ← v.rootQ_sq, sq, inv_mul_cancel_left₀ v.rootQ_ne_zero]
  rw [T_gate, size, ← smul_smul]
  refine congrArg _ ?_
  rw [← smul_mul_assoc, ← smul_mul_assoc, v.terrace good,
/- -/ add_mul, add_comm (_ * _), add_mul, add_mul]
  congr 1
  · rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [mul_assoc _ v.eI, (v.eI_gate good).eq, ← mul_assoc, mul_assoc _ v.eI, eI_mul_eK,
        map_mul, point_mul, mul_assoc (point (v.place.postG (upper x))),
        weft_gate_global, ← point_mul]
  · rw [(v.eI_gate good).eq, mul_assoc, eI_mul_eK]
    conv_lhs => rw [← v.point_mul_eK v.weft_mem]
    rw [← mul_assoc, ← point_mul, ← map_mul, gate_weft, Place.postG_diagD, P]

lemma T_act (good : Good K p) {f : GL2 (Ade K) → ℂ}
    (hf : Continuous f) (fixed : v.eK.act f = f) (g) :
    v.T.act f g = v.rootQ⁻¹ *
      ((∑ x ∈ v.reps, f (g * v.place.postG (upper x) * diagA v.P)) +
        f (g * diagD v.P)) := by
  have c : Continuous fun y => f (g*y) := by fun_prop
  rw [v.T_formula good, smul_act, mul_act _ _ hf, fixed,
    Pi.smul_apply, smul_eq_mul, act_eq, Amp.add_apply, Amp.sum_apply]
  simp only [point_apply _ c, mul_assoc]

end Spot

end OAI.NumberTheory.RankCircuits.LT
end
end
end

