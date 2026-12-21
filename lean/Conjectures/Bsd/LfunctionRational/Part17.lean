import Conjectures.Bsd.LfunctionRational.Part03
import Conjectures.Bsd.LfunctionRational.Part04
import Conjectures.Bsd.LfunctionRational.Part07
import Conjectures.Bsd.LfunctionRational.Part08
import Conjectures.Bsd.LfunctionRational.Part11
import Conjectures.Bsd.LfunctionRational.Part13
import Conjectures.Bsd.LfunctionRational.Part14
import Conjectures.Bsd.LfunctionRational.Part15
import Conjectures.Bsd.LfunctionRational.Part16
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Cross.Weight -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Nat (Primes)
open Classic

variable {p : Primes} {t : Primes → ℤ_[p]} {s : SymH p t}
variable {B : ℕ} {k : KA} {x y : Fin 4 → ℤ}

open scoped Classical in
def weight (B : ℕ) (k : KA) (x : Fin 4 → ℤ) :
    SymH p t →ₗ[ℤ_[p]] Divs p :=
  if h : ∃ A, Clean B A ∧ mark A = x then
    jumpN two (clipped B h.choose * k) else 0

theorem support_weight (h : weight B k x s ≠ 0) :
    ∃ A, Clean B A ∧ mark A = x := by
  by_contra hn
  rw [weight, dite_eq_right hn] at h
  exact h rfl

theorem weight_mark {A} (h : Clean B A) (k : KA) :
    weight (t := t) B k (mark A) = jumpN two (clipped B A * k) := by
  have hx : ∃ A', Clean B A' ∧ mark A' = mark A := ⟨A,h,rfl⟩
  rw [weight, dite_eq_left hx, mark_injective hx.choose_spec.2]

theorem weight_scale {A} (h : Clean B A) (k : KA) {u : ℕ} (hu : Rough B u) :
    weight (t := t) B k (u • mark A) = weight B k (mark A) := by
  rw [← map_nsmul, show u • A = (u • 1) * A by rw [smul_mul_assoc, one_mul],
    weight_mark ((clean_scalar hu).mul h), weight_mark h, clipped_mul (clean_scalar hu) h, mul_assoc]
  exact LinearMap.ext (jumpN_central two (clipped_central hu) _)



structure Mesh (p : Primes) (M B L : ℕ) : Prop where
  odd : 3 ≤ p.val
  small : p.val ≤ B
  ne : L ≠ 0
  dvd : ∀ q : Primes, q.val ≤ B → q.val ∣ L
  level : Level.full L ≤ Level.full M
  coeff : Level.full L ≤ Level.tiny p
  color : Level.full L ≤ Level.tiny two

theorem exists_mesh (hp : 3 ≤ p.val) (M : ℕ) (hb : p.val ≤ B) :
    ∃ L, Mesh p M B L := by
  obtain ⟨C,cn,cle⟩ := (Level.good_full M).exists_full
  let L := B.factorial * C * p.val^2 * two.val^2
  have hn : L ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _) cn)
      (pow_ne_zero _ p.property.ne_zero)) (pow_ne_zero _ two.property.ne_zero)
  refine ⟨L,hp,hb,hn,fun q hq => ?_,(Level.full_anti hn ?_).trans cle,
    Level.full_anti hn ?_, Level.full_anti hn (dvd_mul_left ..)⟩
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (Nat.dvd_factorial q.property.pos hq) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_left ..) _

variable {M L : ℕ}

namespace Mesh

theorem bound (w : Mesh p M B L) : 2 ≤ B :=
  (Nat.le_of_lt w.odd).trans w.small

theorem vanish (w : Mesh p M B L) (hk : Aimed k)
    (z : ∃ i, res (2*L) x i = 0) :
    weight (t := t) B k x = 0 := by
  refine LinearMap.ext fun s => ?_
  change weight B k x s = 0
  by_contra h
  obtain ⟨A,hA,rfl⟩ := support_weight h
  rw [weight_mark hA] at h
  obtain ⟨i,hi⟩ := z
  have e := mark_odd w.bound hA hk (aimed_of_jumpN h) i
  have d : two.val ∣ 2 * L := dvd_mul_right ..
  have f := congrArg (ZMod.castHom d (ZMod two.val)) hi
  rw [res, map_intCast, map_zero] at f
  exact one_ne_zero (e.symm.trans f)

theorem lift (w : Mesh p M B L) {A} (h : Clean B A)
    (e : res (2*L) (mark A) = res (2*L) y) :
    ∃ A', Clean B A' ∧ mark A' = y ∧ ink (ZMod L) A = ink (ZMod L) A' := by
  obtain ⟨A',rfl,d⟩ := lift_mark _ _ _ e
  exact ⟨_,h.congr w.dvd d,rfl,d⟩

theorem residue_scale (w : Mesh p M B L) (k : KA) (x : Fin 4 → ℤ)
    {u : ℕ} (hu : u ≡ 1 [MOD 2*L]) :
    res (2*L) x = res (2*L) (u • x) ∧
    weight (t := t) B k (u • x) = weight B k x := by
  have rough : Rough B u := by
    intro q d
    by_contra! hq
    have h := hu.of_dvd (dvd_mul_of_dvd_right (w.dvd q hq) 2)
    exact q.property.not_dvd_one ((h.dvd_iff (dvd_refl _)).mp d)
  have e : res (2*L) x = res (2*L) (u • x) := by
    funext i
    simp [res, (ZMod.natCast_eq_natCast_iff ..).mpr hu]
  refine ⟨e, ?_⟩
  by_cases h : ∃ A, Clean B A ∧ mark A = x
  · obtain ⟨A,hA,rfl⟩ := h
    exact weight_scale hA _ rough
  have h' : ¬ ∃ A, Clean B A ∧ mark A = u • x := by
    rintro ⟨A,hA,d⟩
    obtain ⟨A',hA',d',_⟩ := w.lift hA (d ▸ e.symm)
    exact h ⟨A',hA',d'⟩
  rw [weight, dite_eq_right h', weight, dite_eq_right h]



theorem move (w : Mesh p M B L) (k : KA) {A} (h : Clean B A)
    (e : res (2*L) (mark A) = res (2*L) y) (s : SymH p t) :
    ∃ A', Clean B A' ∧ mark A' = y ∧
      ∃ g ∈ (Level.full L).ka,
        g = (clipped B A * k)⁻¹ * (clipped B A' * k) ∧
        weight B k y s = weight B k (mark A) (ig g • s) := by
  obtain ⟨A',h',rfl,d⟩ := w.lift h e
  have hg := clipped_congr h h' d k
  refine ⟨_,h',rfl,_,hg,rfl,?_⟩
  rw [weight_mark h', weight_mark h, ← jumpN_shift, mul_inv_cancel_left]
  exact neat_gray two (Level.ga_mono (w.color.trans (Level.tiny_le_neat two))
    ((Level.ig_mem_ga ..).mpr hg))

theorem periodic (w : Mesh p M B L) (k : KA) (hs : Fixed (Level.full M) s)
    (e : res (2*L) x = res (2*L) y) :
    weight B k x s = weight B k y s := by
  have aux {x y} (h : weight B k x s ≠ 0) (e : res (2*L) x = res (2*L) y) :
      weight B k x s = weight B k y s := by
    obtain ⟨A,hA,rfl⟩ := support_weight h
    obtain ⟨_,_,_,g,hg,_,d⟩ := w.move k hA e s
    rw [d, (hs.mono w.level).eq_ig hg]
  by_cases hx : weight B k x s = 0
  · by_cases hy : weight B k y s = 0
    · rw [hx,hy]
    exact (aux hy e.symm).symm
  exact aux hx e

end Mesh

end OAI.NumberTheory.RankCircuits.XL.Cross
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Cross.Chart -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open MvPolynomial

theorem linear_substitution {R I J : Type*} [CommSemiring R] [Nontrivial R] [Fintype I]
    (L : (I → R) →ₗ[R] (J → R)) (f : MvPolynomial J R) :
    ∃ g : MvPolynomial I R, g.totalDegree ≤ f.totalDegree ∧
      ∀ x, eval x g = eval (L x) f := by
  classical
  let e (i : I) (k : I) : R := if i = k then 1 else 0
  let w (j : J) := ∑ i : I, X i * C (L (e i) j)
  have deg (j) : (w j).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun _ _ => (totalDegree_mul ..).trans (by simp)
  have sub (x) (j) : eval x (w j) = L x j := by
    conv => rhs; rw [pi_eq_sum_univ x]
    simp [w, e, Finset.sum_apply]
  refine ⟨eval₂ C w f, ?_, ?_⟩
  · rw [eval₂_eq]
    refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul ..).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd ..).trans (le_trans ?_ (le_totalDegree hd))
    exact Finset.sum_le_sum fun j _ => (totalDegree_pow ..).trans
      ((Nat.mul_le_mul_left _ (deg j)).trans (mul_one _).le)
  · intro x
    rw [eval₂_eq, eval_eq (L x)]
    simp only [map_sum, map_mul, map_prod, map_pow, sub, eval_C]

open Classic
open Nat (Primes)

variable {p : Primes} {t : Primes → ℤ_[p]} {s : SymH p t} {M B L d : ℕ}

theorem short_shift (hs : Short p M d s) {g : KA} (hg : g ∈ (Level.full M).ka) :
    ig g • s = wheel p (g p) s := by
  have fix : Fixed ((Level.full M).set p ⊥) s :=
    fixed_set_iff.mpr ⟨fun a ha => by rw [Subgroup.mem_bot.mp ha, map_one, one_smul], hs.1⟩
  rw [wheel_apply, ← ig_single, ← inv_smul_eq_iff, ← mul_smul, ← map_inv, ← map_mul]
  apply fix.eq_ig
  rw [Level.mem_ka]
  intro q
  by_cases h : q = p
  · subst q; simp
  · simpa [h] using (Level.mem_ka ..).mp hg q


def rowVec (R : Type*) [CommRing R] : Mat R →ₗ[R] (Fin 4 → R) where
  toFun A := ![A 0 0,A 0 1,A 1 0,A 1 1]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl


def coords (p : Primes) (g : KA) : Fin 4 → ℚ_[p] :=
  rowVec _ (kin p (g p)).mat

theorem coords_entries (g : KA) :
    coords p g = fun i => ((Iw.entries (g p) i : ℤ_[p]) : ℚ_[p]) := by
  funext i; fin_cases i <;> rfl

theorem Mesh.coefficient [Iw.Beam] (w : Mesh p M B L) (hs : Short p M d s)
    (ℓ : SymH p t →ₗ[ℤ_[p]] Divs p) :
    ∃ f : MvPolynomial (Fin 4) ℚ_[p], f.totalDegree ≤ 10 * d ∧
      ∀ g ∈ (Level.full L).ka,
        Divs.reduce p (eval (coords p g) f) = ℓ (ig g • s) := by
  rcases hs.2 with h|h
  · 
    obtain ⟨a,ha⟩ := Divs.reduce_surjective p (ℓ s)
    refine ⟨C a, by simp, fun g hg => ?_⟩
    have hm := Level.ka_mono w.level hg
    rw [short_shift hs hm, wheel_apply, h _ ((Level.mem_ka ..).mp hm p), eval_C, ha]
  · have smooth : ∃ n, Iw.FixedBall (wheel p) n s := by
      obtain ⟨_,_,hf⟩ := exists_fixed_full s
      exact ⟨_,hf p⟩
    have center (u) : wheel p (GL2.scalar u) s = s :=
      s.centered.stable_center p _ (GL2.scalar_mem_center _)
    obtain ⟨f,fd,fe⟩ := Iw.Beam.lift w.odd smooth center h ℓ
    refine ⟨f,fd,fun g hg => ?_⟩
    rw [short_shift hs (Level.ka_mono w.level hg), coords_entries]
    apply fe
    simpa using w.coeff p ((Level.mem_ka ..).mp hg p)



def variation (p : Primes) (l k : KA) : (Fin 4 → ℚ_[p]) →ₗ[ℚ_[p]] (Fin 4 → ℚ_[p]) where
  toFun x := rowVec _ ((kin p (l p)).mat * (unmark _ x * (kin p (k p)).mat))
  map_add' _ _ := by rw [map_add, add_mul, mul_add, map_add]
  map_smul' _ _ := by rw [map_smul, smul_mul_assoc, mul_smul_comm, map_smul]; rfl

theorem variation_at (hb : p.val ≤ B) (l k : KA) {A} (h : Clean B A) :
    variation p l k (fun i => (mark A i : ℚ_[p])) =
      coords p (l * (clipped B A * k)) := by
  have e : (kin p (clipped B A p)).mat = ink _ A := by
    rw [kin, GL2.mat_map, clipped_small h hb, map_ink]
  simp only [variation, LinearMap.coe_mk, AddHom.coe_mk, coords, Pi.mul_apply, map_mul,
    unmark_mark, e]

theorem Mesh.approx [Iw.Beam] (w : Mesh p M B L) {k : KA} (hk : Aimed k)
    (hs : Short p M d s) (ρ : Fin 4 → ZMod (2*L)) :
    ∃ f : MvPolynomial (Fin 4) ℚ_[p],
      f.totalDegree ≤ 10 * d ∧
      ((∃ i, ρ i = 0) → f = 0) ∧
      ∀ x : Fin 4 → ℤ, res (2*L) x = ρ → ∀ u : ℕ, u ≡ 1 [MOD 2*L] →
        Divs.reduce p (eval (fun i => u * (x i : ℚ_[p])) f) = weight B k x s := by
  by_cases hz : ∀ x, res (2*L) x = ρ → weight B k x s = 0
  · exact ⟨0, by simp, fun _ => rfl, fun x e _ _ => by rw [hz x e, map_zero, map_zero]⟩
  push Not at hz
  obtain ⟨x,rfl,hx⟩ := hz
  obtain ⟨A,hA,rfl⟩ := support_weight hx
  
  obtain ⟨f,fd,fe⟩ := w.coefficient hs (weight B k (mark A))
  obtain ⟨F,Fd,Fe⟩ := linear_substitution (variation p (clipped B A * k)⁻¹ k) f
  refine ⟨F,Fd.trans fd,?_,?_⟩
  · intro z
    rw [w.vanish hk z] at hx
    exact (hx rfl).elim
  · intro y ey u hu
    obtain ⟨er,es⟩ := w.residue_scale (t := t) k y hu
    obtain ⟨A',h',d,g,hg,eg,ew⟩ := w.move k hA (ey.symm.trans er) s
    have cast : (fun i => (u : ℚ_[p]) * (y i : ℚ_[p])) = fun i => (mark A' i : ℚ_[p]) := by
      rw [d]; funext i; simp
    rw [cast, Fe, variation_at w.small _ _ h', ← eg, fe g hg, ← ew, es]

end OAI.NumberTheory.RankCircuits.XL.Cross
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Back -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


namespace Hecke

variable (q : Primes)


def back (i : Option (Fin q.val)) : QG :=
  QG.scalar (primeRat q) * (step q 1 i)⁻¹

def backK (i : Option (Fin q.val)) : KA :=
  KA.scalar (primeHat q) * (stepK q 1 i)⁻¹

@[simp] lemma back_none : back q none = QG.primeA q := by
  rw [back,step,mul_inv_eq_iff_eq_mul]
  exact QG.ext (GL2.diagA_mul_diagD _).symm

@[simp] lemma back_some (i : Fin q.val) :
    back q (some i) = QG.primeD q * QG.upper (-(i.val : ℚ)) := by
  rw [back,step,mul_one,stepA,mul_inv_eq_iff_eq_mul]
  apply QG.ext
  apply GL2.ext <;> simp

variable (i : Option (Fin q.val))

@[simp] lemma det_back : (back q i).m.det = primeRat q := by
  cases i <;> simp

@[simp] lemma backK_self : backK q i q = 1 := by simp [backK]

lemma kin_backK {l : Primes} (h : l ≠ q) :
    kin l (backK q i l) = qrat l (back q i) := by
  rw [back,backK,map_mul,qrat_primeScalar]
  simp [kinUnit_primeHat h,kin_stepK _ _ _ h]

end Hecke

lemma Centered.sect {X : Type*} [MulAction QG X] {s : Sect X} (c : Centered s)
    (g : GA) {z : GA} (m : z ∈ Subgroup.center GA) :
    s (z * g) = s g := by
  rw [← Subgroup.mem_center_iff.mp m g,← Sect.shift_apply,c _ m]

open Hecke

lemma Symb.Hec_back {W : Type*} [AddCommGroup W]
    {s : Symb W} {q : Primes} (c : Centered s) (h : Sph q s) (k : KA) (x y : P) :
    Hec q s (ig k) x y =
      ∑ i, s (ig (backK q i * k)) (back q i • x) (back q i • y) := by
  rw [Sect.Hec_ig_one h,Paths.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have m : ig (KA.scalar (primeHat q)) ∈ Subgroup.center GA :=
    (ig_mem_center _).mpr ((KA.mem_center_iff _).mpr ⟨_,rfl⟩)
  rw [Paths.shift_apply,backK,mul_assoc,map_mul ig (KA.scalar _),c.sect _ m,back]
  simp [mul_smul]

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Cross.Branches -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Nat (Primes)

def Ends (C B : Box) : Prop := ∃ A, C = A * B

theorem ends_adj (C B : Box) :
    Ends C B ↔ Ends (C * B.adj) (Box.scale B.det B.det_ne) := by
  simp only [Ends, ← B.mul_adj, ← mul_assoc, mul_left_inj]

private theorem pos_quotient (C : Box) (n : ℕ) (M : Mat ℤ) (e : C.mat = n • M) :
    0 < M.det := by
  have h := C.pos
  rw [e, Matrix.det_smul_of_tower, nsmul_eq_mul] at h
  exact pos_of_mul_pos_right h (by positivity)

theorem ends_scale (C : Box) (n : ℕ) (h : n ≠ 0) :
    Ends C (Box.scale n h) ↔ ink (ZMod n) C.mat = 0 := by
  constructor
  · rintro ⟨A,rfl⟩
    rw [Box.mat_mul, Box.mat_scale, mul_smul_comm, map_nsmul,
      ← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self, zero_smul]
  · intro h0
    have d (i j) : (n : ℤ) ∣ C.mat i j :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (Matrix.ext_iff.mpr h0 i j)
    choose f hf using d
    have e : C.mat = n • Matrix.of f := by ext i j; simpa using hf i j
    refine ⟨⟨_, pos_quotient C n _ e⟩, Box.ext ?_⟩
    rw [Box.mat_mul, Box.mat_scale, mul_smul_comm, mul_one]
    exact e

theorem ends_iff (C B : Box) :
    Ends C B ↔ ink (ZMod B.det) C.mat * ink (ZMod B.det) B.adj.mat = 0 := by
  rw [ends_adj, ends_scale, Box.mat_mul, map_mul]

variable (q : Primes)

abbrev BranchIndex := Option (Fin q.val)

def branch : BranchIndex q → Box
  | none => ⟨!![q.val,0;0,1], by simpa [Matrix.det_fin_two_of] using q.property.pos⟩
  | some i => ⟨!![1,-(i.val : ℤ);0,q.val], by simpa [Matrix.det_fin_two_of] using q.property.pos⟩

@[simp] theorem det_branch (i : BranchIndex q) : (branch q i).det = q.val := by
  apply Int.ofNat_inj.mp
  rw [← Box.det_mat]
  cases i <;> simp [branch, Matrix.det_fin_two_of]

theorem q_branch (i : BranchIndex q) : (branch q i).q = Hecke.back q i := by
  cases i <;> apply QG.ext <;> apply GL2.ext <;> simp [branch]

def roundBox : Box := Box.scale q.val q.property.ne_zero

@[simp] theorem det_roundBox : (roundBox q).det = q.val ^ 2 := Box.det_scale ..

theorem ends_round {C : Box} (h : Ends C (roundBox q)) (i : BranchIndex q) :
    Ends C (branch q i) := by
  rw [roundBox, ends_scale] at h
  rw [ends_iff, det_branch, h, zero_mul]

private theorem ends_none (C : Box) :
    Ends C (branch q none) ↔ (ink (ZMod q.val) C.mat).col 0 = 0 := by
  rw [ends_iff, det_branch, ← Matrix.ext_iff, funext_iff]
  simp [branch, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Fin.forall_fin_two]

private theorem ends_some (C : Box) (i : Fin q.val) :
    Ends C (branch q (some i)) ↔
      (i.val : ZMod q.val) • (ink (ZMod q.val) C.mat).col 0 +
        (ink (ZMod q.val) C.mat).col 1 = 0 := by
  rw [ends_iff, det_branch, ← Matrix.ext_iff, funext_iff]
  simp [branch, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Fin.forall_fin_two]
  simp only [mul_comm]

private theorem unique_slope {K : Type*} [Field K] (M : Mat K) (d : M.det = 0) (nz : M.col 0 ≠ 0) :
    ∃! t : K, t • M.col 0 + M.col 1 = 0 := by
  obtain ⟨v,hv,e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr d
  have h : v 0 • M.col 0 + v 1 • M.col 1 = 0 := by
    funext i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using congrFun e i
  have ne : v 1 ≠ 0 := by
    intro h1
    rw [h1, zero_smul, add_zero] at h
    have h0 := (smul_eq_zero.mp h).resolve_right nz
    exact hv (funext (Fin.forall_fin_two.mpr ⟨h0,h1⟩))
  let t := (v 1)⁻¹ * v 0
  have a : t • M.col 0 + M.col 1 = 0 := by
    simpa [t, smul_add, mul_smul, ne] using congrArg ((v 1)⁻¹ • ·) h
  refine ⟨t,a,?_⟩
  intro t' b
  have eq : (t' - t) • M.col 0 = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact add_right_cancel (b.trans a.symm)
  exact sub_eq_zero.mp ((smul_eq_zero.mp eq).resolve_right nz)

theorem unique_end {C : Box} (d : q.val ∣ C.det) (h : ¬ Ends C (roundBox q)) :
    ∃! i, Ends C (branch q i) := by
  let M := ink (ZMod q.val) C.mat
  have hd : M.det = 0 := by simpa [M, ZMod.natCast_eq_zero_iff] using d
  rcases eq_or_ne (M.col 0) 0 with z|nz
  · rw [roundBox, ends_scale] at h
    have nz : M.col 1 ≠ 0 := by
      intro e
      exact h (Matrix.ext (fun i => Fin.forall_fin_two.mpr ⟨congrFun z i, congrFun e i⟩))
    refine ⟨none, (ends_none ..).mpr z, ?_⟩
    rintro (_|i) u
    · rfl
    · rw [ends_some, z, smul_zero, zero_add] at u
      exact (nz u).elim
  obtain ⟨t,ht,un⟩ := unique_slope M hd nz
  let j : Fin q.val := ⟨t.val,t.val_lt⟩
  have e : (j.val : ZMod q.val) = t := ZMod.natCast_zmod_val t
  refine ⟨some j, (ends_some ..).mpr (by rw [e]; exact ht), ?_⟩
  rintro (_|i) u
  · exact (nz ((ends_none ..).mp u)).elim
  · exact congrArg some (Hecke.fin_injective q ((un _ ((ends_some ..).mp u)).trans e.symm))

end OAI.NumberTheory.RankCircuits.XL.Cross
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Cross.Packet -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Nat (Primes)

variable {W : Type*} [AddCommGroup W]
variable {m n : ℕ}

abbrev Packet (m : ℕ) := {A : Box // A.det = m}

abbrev PacketSum (m : ℕ) (f : Box → W) (a : W) :=
  Totals (fun A : Packet m => f A.val) a

variable {f : Box → W} {a : W}

theorem packet_zero (f : Box → W) : PacketSum 0 f 0 :=
  Totals.zero.congr fun A => (A.val.det_ne A.property).elim

theorem packet_one (h : Totals (fun γ => f (Box.sd γ)) a) :
    PacketSum 1 f a := by
  apply h.push (fun γ => ⟨Box.sd γ,Box.det_sd _⟩)
    (fun _ _ e => Box.sd_injective (congrArg Subtype.val e)) (fun _ => rfl)
  rintro ⟨A,hA⟩ _
  obtain ⟨γ,rfl⟩ := A.exists_sd hA
  exact ⟨γ,rfl⟩

open scoped Classical

theorem packet_ends (B : Box) (e : m * B.det = n)
    (h : PacketSum m (fun A => f (A * B)) a) :
    PacketSum n (fun C => if Ends C B then f C else 0) a := by
  apply h.push (fun A => ⟨A.val * B, by rw [map_mul, A.property, e]⟩)
  · exact fun _ _ d => Subtype.ext (mul_right_cancel (congrArg Subtype.val d))
  · intro A
    exact (ite_eq_left ⟨A.val,rfl⟩).symm
  · rintro ⟨C,hC⟩ nz
    have : Ends C B := by_contra fun hn => nz (ite_eq_right hn)
    obtain ⟨A,rfl⟩ := this
    rw [map_mul, ← e] at hC
    exact ⟨⟨A,Nat.eq_of_mul_eq_mul_right B.det_pos hC⟩, rfl⟩

variable (q : Primes)

theorem packet_round
    (h : q.val ∣ m → PacketSum (m / q.val) (fun A => f (A * roundBox q)) a) :
    PacketSum (q.val * m)
      (fun C => q.val • (if Ends C (roundBox q) then f C else 0))
      (if q.val ∣ m then q.val • a else 0) := by
  by_cases d : q.val ∣ m
  · rw [ite_eq_left d]
    have e : m / q.val * (roundBox q).det = q.val * m := by
      rw [det_roundBox, sq, ← mul_assoc, Nat.div_mul_cancel d, mul_comm]
    exact (packet_ends _ e (h d)).map (nsmulAddMonoidHom q.val)
  rw [ite_eq_right d]
  apply Totals.zero.congr
  rintro ⟨C,hC⟩
  have : ¬ Ends C (roundBox q) := by
    rintro ⟨A,rfl⟩
    rw [map_mul, det_roundBox, mul_comm A.det, sq, mul_assoc] at hC
    exact d ⟨_,Nat.eq_of_mul_eq_mul_left q.property.pos hC.symm⟩
  simp [this]

theorem packet_step (f : Box → W) (parts : BranchIndex q → W) (extra : W)
    (h : ∀ i, PacketSum m (fun A => f (A * branch q i)) (parts i))
    (j : q.val ∣ m → PacketSum (m / q.val) (fun A => f (A * roundBox q)) extra) :
    PacketSum (q.val * m) f
      ((∑ i, parts i) - if q.val ∣ m then q.val • extra else 0) := by
  have row (i) := packet_ends (branch q i)
    (show m * (branch q i).det = q.val * m by rw [det_branch, mul_comm]) (h i)
  apply ((Totals.sum row).sub (packet_round q j)).congr
  rintro ⟨C,hC⟩
  change (∑ i, if Ends C (branch q i) then f C else 0) -
    q.val • (if Ends C (roundBox q) then f C else 0) = f C
  by_cases d : Ends C (roundBox q)
  · simp [d, ends_round q d, Fintype.card_option, add_smul]
  obtain ⟨i,hi,un⟩ := unique_end q ⟨m,hC⟩ d
  rw [ite_eq_right d, smul_zero, sub_zero, Fintype.sum_eq_single i, ite_eq_left hi]
  exact fun i' ne => ite_eq_right (fun e => ne (un i' e))

end OAI.NumberTheory.RankCircuits.XL.Cross
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Euler -/
section
section
noncomputable section


namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)



namespace Euler

variable {R : Type*} [CommRing R] (t z : Primes → R)

def factor (q : Primes) : ℕ → R
  | 0 => 1
  | 1 => t q
  | r+2 => t q * factor q (r+1) - z q * factor q r



def term (n : ℕ) : R :=
  if n = 0 then 0 else n.factorization.prod
    (fun p r => if h : Nat.Prime p then factor t z ⟨p,h⟩ r else 1)

@[simp] lemma term_zero : term t z 0 = 0 := by simp [term]

@[simp] lemma term_one : term t z 1 = 1 := by simp [term]

lemma term_mul {m n : ℕ} (c : m.Coprime n) :
    term t z (m*n) = term t z m * term t z n := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  simp only [term,ite_eq_right hm,ite_eq_right hn,ite_eq_right (mul_ne_zero hm hn),
    Nat.factorization_mul_of_coprime c]
  exact Finsupp.prod_add_index_of_disjoint c.disjoint_primeFactors _

variable (q : Primes)

lemma term_prime_pow (r : ℕ) :
    term t z (q.val ^ r) = factor t z q r := by
  rw [term,ite_eq_right (pow_ne_zero _ q.property.ne_zero),q.property.factorization_pow,
    Finsupp.prod_single_index]
  · simp [q.property]; rfl
  · simp [q.property,factor]

@[simp] lemma term_prime : term t z q.val = t q := by
  simpa [factor] using term_prime_pow t z q 1

lemma term_prime_mix (n : ℕ) :
    term t z (q.val * (q.val * n)) =
      t q * term t z (q.val * n) - z q * term t z n := by
  by_cases hn : n = 0
  · simp [hn]
  obtain ⟨r,m,c,rfl⟩ : ∃ r m : ℕ, q.val.Coprime m ∧ q.val ^ r * m = n :=
    ⟨_,_,q.property.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl q.property hn),
      Nat.ordProj_mul_ordCompl_eq_self n q.val⟩
  have e (k : ℕ) : q.val * (q.val ^ k * m) = q.val ^ (k+1) * m := by
    rw [pow_succ',mul_assoc]
  rw [e r,e (r+1),term_mul _ _ (c.pow_left _),term_mul _ _ (c.pow_left _),
    term_mul _ _ (c.pow_left _), term_prime_pow, term_prime_pow, term_prime_pow,
    factor, sub_mul, mul_assoc, mul_assoc]

lemma term_prime_mul (n : ℕ) :
    term t z (q.val * n) =
      t q * term t z n - if q.val ∣ n then z q * term t z (n / q.val) else 0 := by
  split
  · next h =>
      obtain ⟨m,rfl⟩ := h
      rw [Nat.mul_div_cancel_left _ q.property.pos]
      exact term_prime_mix ..
  · next h =>
      rw [term_mul _ _ (q.property.coprime_iff_not_dvd.mpr h), term_prime, sub_zero]

lemma induction {P : ℕ → Prop} (n : ℕ)
    (zero : P 0) (one : P 1)
    (step : ∀ (q : Primes) (n : ℕ), n ≠ 0 → P n →
      (q.val ∣ n → P (n / q.val)) → P (q.val*n)) : P n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl|hn
    · exact zero
    rcases eq_or_ne n 1 with rfl|h
    · exact one
    obtain ⟨q,p,m,rfl⟩ := Nat.exists_prime_and_dvd h
    have hm := (mul_ne_zero_iff.mp hn).2
    have lt : m < q * m := by
      simpa using Nat.mul_lt_mul_of_pos_right p.one_lt (Nat.pos_of_ne_zero hm)
    exact step ⟨q,p⟩ m hm (ih _ lt) (fun _ => ih _ (lt_of_le_of_lt (Nat.div_le_self ..) lt))

end Euler

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Composite -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


namespace Hecke

variable (X : Type*) [AddCommGroup X] [DistribMulAction GA X]

def alg : Subalgebra ℤ (Module.End ℤ X) :=
  Algebra.adjoin ℤ (Set.range (fun q => HecL q ℤ))

instance : IsMulCommutative (alg X) := by
  unfold alg
  apply Algebra.isMulCommutative_adjoin
  rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩
  intro _
  show (HecL p ℤ : Module.End ℤ X) * HecL q ℤ = HecL q ℤ * HecL p ℤ
  apply LinearMap.ext
  intro x
  exact Hec_comm p q x

def generator (q : Primes) : alg X :=
  ⟨HecL q ℤ,Algebra.subset_adjoin (Set.mem_range_self q)⟩

open scoped IsMulCommutative in
def polyTerm (n : ℕ) : alg X :=
  Euler.term (generator X) (fun q => q.val) n

def op (n : ℕ) : Module.End ℤ X := curtain (polyTerm X n).val

end Hecke

variable {X Y : Type*}
  [AddCommGroup X] [DistribMulAction GA X]
  [AddCommGroup Y] [DistribMulAction GA Y]

open Hecke


def HecN (n : ℕ) : X → X := op X n

section
open scoped IsMulCommutative

lemma HecN_eq (n : ℕ) (x : X) :
    HecN n x = (Euler.term (generator X) (fun q => q.val) n).val x := by
  rw [HecN,op,curtain_eq,polyTerm]

@[simp] lemma HecN_zero_idx (x : X) : HecN 0 x = 0 := by rw [HecN_eq,Euler.term_zero]; rfl

@[simp] lemma HecN_one (x : X) : HecN 1 x = x := by rw [HecN_eq,Euler.term_one]; rfl

variable (q : Primes)

@[simp] lemma HecN_prime (x : X) : HecN q.val x = Hec q x := by rw [HecN_eq,Euler.term_prime]; rfl

lemma HecN_mul {m n : ℕ} (c : m.Coprime n) (x : X) :
    HecN (m*n) x = HecN m (HecN n x) := by
  rw [HecN_eq,HecN_eq,HecN_eq,Euler.term_mul _ _ c]; rfl

lemma HecN_comm (m n : ℕ) (x : X) :
    HecN m (HecN n x) = HecN n (HecN m x) := by
  simp_rw [HecN_eq]
  exact congrArg (fun u : alg X => u.val x) (mul_comm (polyTerm X m) (polyTerm X n))

lemma HecN_prime_mul (n : ℕ) (x : X) :
    HecN (q.val * n) x = Hec q (HecN n x) -
      if q.val ∣ n then q.val • HecN (n / q.val) x else 0 := by
  rw [HecN_eq,Euler.term_prime_mul,HecN_eq,HecN_eq]
  split
  · rw [Subalgebra.coe_sub,Subalgebra.coe_mul,Subalgebra.coe_mul]
    change _ - (↑q.val : Module.End ℤ X) _ = _
    rw [Module.End.natCast_apply]
    rfl
  · rfl

end

variable (n : ℕ)

@[simp] lemma HecN_zero : HecN n (0 : X) = 0 := map_zero (op X n)

@[simp] lemma HecN_add (x y : X) : HecN n (x+y) = HecN n x + HecN n y :=
  map_add (op X n) x y

@[simp] lemma HecN_sub (x y : X) : HecN n (x-y) = HecN n x - HecN n y :=
  map_sub (op X n) x y

@[simp] lemma HecN_neg (x : X) : HecN n (-x) = - HecN n x :=
  map_neg (op X n) x

lemma HecN_sum {ι : Type*} (s : Finset ι) (f : ι → X) :
    HecN n (∑ i ∈ s, f i) = ∑ i ∈ s, HecN n (f i) :=
  map_sum (op X n) f s

lemma Hec_HecN (q : Primes) (x : X) :
    Hec q (HecN n x) = HecN n (Hec q x) := by
  rw [← HecN_prime,HecN_comm,HecN_prime]

section

variable {F : Type*} [FunLike F X Y] [AddMonoidHomClass F X Y]

lemma map_HecN_of_Hec (f : F)
    (h : ∀ q : Primes, q.val ∣ n → ∀ x, f (Hec q x) = Hec q (f x))
    (x : X) : f (HecN n x) = HecN n (f x) := by
  induction n using Euler.induction with
  | zero => simp
  | one => simp
  | step q n _ i j =>
    rw [HecN_prime_mul,HecN_prime_mul,map_sub,h q (dvd_mul_right ..),
      i (fun p d => h p (dvd_mul_of_dvd_right d _))]
    split
    · next e =>
        rw [map_nsmul,j e (fun p d => h p (dvd_mul_of_dvd_right (d.trans (Nat.div_dvd_of_dvd e)) _))]
    · rw [map_zero]

lemma map_HecN (f : F) (h : ∀ (g : GA) (x : X), f (g • x) = g • f x) (x : X) :
    f (HecN n x) = HecN n (f x) :=
  map_HecN_of_Hec n f (fun q _ => map_Hec q f h) x

end

@[simp] lemma HecN_smul {R : Type*} [DistribSMul R X] [SMulCommClass GA R X]
    (r : R) (x : X) :
    HecN n (r • x) = r • HecN n x :=
  (map_HecN n (DistribSMul.toAddMonoidHom X r)
    (fun g y => (smul_comm g r y).symm) x).symm

def HecNL (R : Type*) [Semiring R] [Module R X] [SMulCommClass GA R X] :
    Module.End R X where
  toFun := HecN n
  map_add' := HecN_add n
  map_smul' := HecN_smul n

@[simp] lemma HecNL_apply (R : Type*) [Semiring R] [Module R X] [SMulCommClass GA R X]
    (x : X) : HecNL n R x = HecN n x := rfl

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.CompositeLevel -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


variable {X : Type*} [AddCommGroup X] [DistribMulAction GA X]
  {q : Primes} {n : ℕ} {x : X}

lemma HecN_mem (W : AddSubgroup X) (hx : x ∈ W)
    (h : ∀ q : Primes, q.val ∣ n → ∀ y ∈ W, Hec q y ∈ W) :
    HecN n x ∈ W := by
  induction n using Euler.induction with
  | zero => simp
  | one => simpa
  | step q n _ i j =>
    rw [HecN_prime_mul]
    apply W.sub_mem
    · exact h q (dvd_mul_right ..) _ (i fun p d => h p (dvd_mul_of_dvd_right d _))
    · split
      · next e =>
          exact W.nsmul_mem (j e (fun p d =>
            h p (dvd_mul_of_dvd_right (d.trans (Nat.div_dvd_of_dvd e)) _))) _
      · exact W.zero_mem

lemma Sph.hecN (h : Sph q x) (n : ℕ) : Sph q (HecN n x) := by
  apply HecN_mem (stableGroup X q ⊤) h
  intro p _ y hy
  rcases eq_or_ne q p with rfl|ne
  · exact Sph.hec hy
  exact Stable.Hec_away hy ne

lemma Centered.hecN (h : Centered x) (n : ℕ) : Centered (HecN n x) :=
  HecN_mem (centeredGroup X) h (fun _ _ _ hy => Centered.Hec hy)

lemma Stable.HecN_away {U : Subgroup (Kq q)} (h : Stable q U x) (d : ¬ q.val ∣ n) :
    Stable q U (HecN n x) :=
  HecN_mem (stableGroup X q U) h (fun p e _ hy =>
    Stable.Hec_away hy (by rintro rfl; exact d e))

lemma New.HecN_away {r : ℕ} (h : New q r x) (d : ¬ q.val ∣ n) :
    New q r (HecN n x) :=
  HecN_mem (newGroup X q r) h (fun p e _ hy =>
    New.Hec_away hy (by rintro rfl; exact d e))

lemma Fixed.hecN {L : Level} (h : Fixed L x) (s : ∀ q : Primes, q.val ∣ n → Sph q x) :
    Fixed L (HecN n x) := by
  intro q
  by_cases d : q.val ∣ n
  · exact ((s q d).hecN n).stable _
  exact (h q).HecN_away d

lemma shift_HecN (g : GA)
    (h : ∀ q : Primes, q.val ∣ n → evG q g = 1 ∨ (Sph q x ∧ evG q g ∈ integral q)) :
    g • HecN n x = HecN n (g • x) := by
  induction n using Euler.induction with
  | zero => simp
  | one => simp
  | step q n _ i j =>
    rw [HecN_prime_mul, HecN_prime_mul, smul_sub, ← i (fun p d => h p (dvd_mul_of_dvd_right d _))]
    congr 1
    · rcases h q (dvd_mul_right ..) with e|⟨s,m⟩
      · rw [Hec_shift q e]
      · exact (s.hecN _).shift_hec g m
    · split
      · next e =>
          rw [smul_comm g q.val,
            j e (fun p d => h p (dvd_mul_of_dvd_right (d.trans (Nat.div_dvd_of_dvd e)) _))]
      · rw [smul_zero]

lemma eigen_HecN {R : Type*} [CommRing R] [Module R X] [SMulCommClass GA R X]
    (t : Primes → R) (h : ∀ q : Primes, q.val ∣ n → Hec q x = t q • x) :
    HecN n x = Euler.term t (fun q => q.val) n • x := by
  induction n using Euler.induction with
  | zero => simp
  | one => simp
  | step q n _ i j =>
    rw [HecN_prime_mul, Euler.term_prime_mul,
      i (fun p d => h p (dvd_mul_of_dvd_right d _)), Hec_smul,
      h q (dvd_mul_right ..), ← mul_smul, mul_comm _ (t q), sub_smul]
    split
    · next e =>
        congr 1
        rw [j e (fun p d => h p (dvd_mul_of_dvd_right (d.trans (Nat.div_dvd_of_dvd e)) _)),
          mul_smul,Nat.cast_smul_eq_nsmul]
    · rw [zero_smul]

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Cross.Composite -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Nat (Primes)
open Classic

variable {p : Primes} {t : Primes → ℤ_[p]} {s : SymH p t} {B : ℕ} {q : Primes}

theorem clean_branch (hq : B < q.val) (i) :
    Clean B (branch q i).mat := by
  rw [Box.clean, det_branch, rough_prime]
  exact hq

theorem TailSph.hecN (hs : TailSph B s) (n : ℕ) : TailSph B (HecN n s) :=
  fun l h => (hs l h).hecN n

def visit (B : ℕ) (s : SymH p t) (k : KA) (x y : P) (D : Box) :=
  readout (clipped B D.mat * k) (D.q • x) (D.q • y) s

theorem readout_Hec (hs : TailSph B s) (hq : B < q.val) (k : KA) (x y : P) :
    readout k x y (Hec q s) = ∑ i, visit B s k x y (branch q i) := by
  rw [readout_apply, SymH.val_Hec,
    Symb.Hec_back s.centered_val ((s.sph_val q).mpr (hs q hq))]
  apply Finset.sum_congr rfl
  intro i _
  rw [← q_branch, ← readout_apply, visit]
  apply readout_congr hs
  intro l hl
  have ne : l ≠ q := by rintro rfl; exact (not_le_of_gt hq) hl
  rw [map_mul, map_mul, map_mul, map_mul, evG_clipped _ (clean_branch hq i) hl,
    evG_ig, Hecke.kin_backK q i ne, q_branch, evG_irat]

theorem visit_round (hq : B < q.val) (s : SymH p t) (k : KA) (x y : P) :
    visit B s k x y (roundBox q) = readout k x y s := by
  have z := clipped_central ((rough_prime q).mpr hq)
  rw [visit, roundBox, scale_smul, scale_smul, Box.mat_scale,
    ← Subgroup.mem_center_iff.mp z k, readout_shift, s.centered _ ((ig_mem_center _).mpr z)]

theorem readout_step (hs : TailSph B s) (hq : B < q.val) (m : ℕ) (k : KA) (x y : P) :
    readout k x y (HecN (q.val * m) s) =
      (∑ i, visit B (HecN m s) k x y (branch q i)) -
        if q.val ∣ m then q.val • visit B (HecN (m / q.val) s) k x y (roundBox q) else 0 := by
  rw [HecN_prime_mul, map_sub, readout_Hec (hs.hecN m) hq, visit_round hq]
  split
  · rw [map_nsmul]
  · rw [map_zero]

def contribution (r : Primes) (B : ℕ) (s : SymH p t) (k : KA) (x y : P) (A : Box) :=
  link (A.q • x) (A.q • y) o₀ ∞ • jumpN r (clipped B A.mat * k) s

def CompositeFormula (r : Primes) (B : ℕ) (s : SymH p t) (m : ℕ) : Prop :=
  ∀ (k : KA) (x y : P), Red r (ig k) x → Red r (ig k) y →
    PacketSum m (contribution r B s k x y) (readout k x y (HecN m s))

variable {r : Primes} {m : ℕ} {k : KA} {x y : P}

theorem CompositeFormula.visit (ih : CompositeFormula r B s m)
    (hr : r.val ≤ B) (hm : Rough B m)
    (hx : Red r (ig k) x) (hy : Red r (ig k) y)
    {D : Box} (hd : Clean B D.mat) :
    PacketSum m (fun A => contribution r B s k x y (A * D))
      (Cross.visit B (HecN m s) k x y D) := by
  apply Totals.congr (ih _ _ _
    ((hue_clipped _ hd hr k x).trans hx)
    ((hue_clipped _ hd hr k y).trans hy))
  rintro ⟨A,hA⟩
  have h : Clean B A.mat := A.clean.mpr (hA ▸ hm)
  simp only [contribution, map_mul, mul_smul, Box.mat_mul, clipped_mul h hd, mul_assoc]

theorem composite (hp : 3 ≤ p.val) (hr : r.val ≤ B) (hs : TailSph B s)
    (hm : Rough B m) :
    CompositeFormula r B s m := by
  induction m using Euler.induction with
  | zero =>
      intro k x y _ _
      rw [HecN_zero_idx, map_zero]
      exact packet_zero _
  | one =>
      intro k x y hx hy
      rw [HecN_one]
      apply packet_one
      apply (jumpN_expansion r hp s k hx hy).congr
      intro γ
      rw [contribution, Box.q_sd]
      congr 1
      apply jumpN_congr r hr hs
      intro l hl
      have h : Clean B (Box.sd γ).mat := (Box.sd γ).clean.mpr (by rw [Box.det_sd]; exact hm)
      rw [map_mul, map_mul, map_mul, map_mul, evG_clipped _ h hl, Box.q_sd, irat_sgQ]
  | step q n _ i j =>
      obtain ⟨hq,hn⟩ := rough_mul.mp hm
      have b := (rough_prime _).mp hq
      intro k x y hx hy
      rw [readout_step hs b]
      refine packet_step _ _ _ _ ?_ ?_
      · intro a
        exact (i hn).visit hr hn hx hy (clean_branch b a)
      · intro d
        have hd := hn.div d
        exact (j d hd).visit hr hd hx hy (by rw [roundBox, Box.mat_scale]; exact clean_scalar hq)

end OAI.NumberTheory.RankCircuits.XL.Cross
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Cross.Expand -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Classic
open Nat (Primes)

variable {p : Primes} {t : Primes → ℤ_[p]} {s : SymH p t} {B : ℕ} {k : KA}


def probe (B : ℕ) (k : KA) (n : ℕ) : SymH p t →ₗ[ℤ_[p]] Divs p :=
  if Rough B n then (readout k oNeg o₁).comp (HecNL n _) else 0

theorem probe_apply (B : ℕ) (k : KA) (n : ℕ) (s : SymH p t) :
    probe B k n s = if Rough B n then readout k oNeg o₁ (HecN n s) else 0 := by
  rw [probe]
  split <;> rfl

theorem probe_zero (B : ℕ) (k : KA) : probe (t := t) B k 0 = 0 :=
  LinearMap.ext fun _ => by simp [probe_apply]

theorem probe_sparse {n} (h : ¬ Rough B n) : probe (t := t) B k n = 0 := by
  rw [probe, ite_eq_right h]

theorem probe_hecke {q : Primes} (hq : B < q.val) (n : ℕ) (s : SymH p t) :
    probe B k n (Hec q s) = probe B k (q.val * n) s +
      if q.val ∣ n then q.val • probe B k (n / q.val) s else 0 := by
  simp only [probe_apply, rough_mul, and_iff_right ((rough_prime _).mpr hq),
    HecN_prime_mul, Hec_HecN]
  by_cases d : q.val ∣ n
  · simp only [ite_eq_left d, rough_div_iff hq d]
    split <;> simp
  · rw [ite_eq_right d, ite_eq_right d, add_zero, sub_zero]

private theorem lift_tile {n : ℕ} {x : Fin 4 → ℤ}
    (hx : x ∈ tiles n) (h : weight B k x s ≠ 0) :
    ∃ A : Box, Rough B A.det ∧ mark A.mat = x ∧ 2 * A.det = n := by
  obtain ⟨M,hm,rfl⟩ := support_weight h
  obtain ⟨A,rfl⟩ := box_of_mark hx
  exact ⟨A,A.clean.mp hm,rfl,mark_det A hx⟩

private theorem probe_expand_good (hp : 3 ≤ p.val) (hB : 2 ≤ B)
    (hk : Aimed k) (hs : TailSph B s)
    {m : ℕ} (hm : Rough B m) :
    probe B k m s = ∑ x ∈ tiles (2*m), Classic.sign x • weight B k x s := by
  rw [probe_apply, ite_eq_left hm]
  let f (x : Fin 4 → ℤ) :=
    if x ∈ tiles (2*m) then Classic.sign x • weight B k x s else 0
  have sum : Totals f (∑ x ∈ tiles (2*m), Classic.sign x • weight B k x s) := by
    have e := Totals.on_finset f (tiles (2*m)) (fun _ h => by
      by_contra hn
      exact h (ite_eq_right hn))
    exact e.via (fun _ => rfl) (Finset.sum_congr rfl (fun _ h => ite_eq_left h))
  apply Totals.unique _ sum
  apply (composite hp (r := two) hB hs hm k _ _ hk.left hk.right).push
    (fun A => mark A.val.mat)
  · exact fun _ _ e => Subtype.ext (Box.ext (mark_injective e))
  · rintro ⟨A,hA⟩
    have h : Clean B A.mat := A.clean.mpr (hA ▸ hm)
    dsimp only [contribution, f]
    rw [link_mark, hA, weight_mark h]
    split
    · rfl
    · exact zero_smul _ _
  · intro x hx
    dsimp only [f] at hx
    split at hx
    · obtain ⟨A,_,e,d⟩ := lift_tile ‹_› (right_ne_zero_of_smul hx)
      exact ⟨⟨A, by omega⟩, e⟩
    · exact (hx rfl).elim

theorem probe_expand (hp : 3 ≤ p.val) (hB : 2 ≤ B)
    (hk : Aimed k) (hs : TailSph B s) (n : ℕ) :
    (if 2 ∣ n then probe B k (n / 2) s else 0) =
      ∑ x ∈ tiles n, Classic.sign x • weight B k x s := by
  by_cases h : ∃ m, Rough B m ∧ 2 * m = n
  · obtain ⟨m,hm,rfl⟩ := h
    rw [ite_eq_left (dvd_mul_right ..), Nat.mul_div_cancel_left _ (by decide)]
    exact probe_expand_good hp hB hk hs hm
  rw [Finset.sum_eq_zero]
  · split
    · have : ¬ Rough B (n / 2) := fun hr => h ⟨_,hr,Nat.mul_div_cancel' ‹_›⟩
      rw [probe_sparse this]; rfl
    · rfl
  · intro x hx
    by_contra hn
    obtain ⟨A,hr,_,d⟩ := lift_tile hx (right_ne_zero_of_smul hn)
    exact h ⟨_,hr,d⟩

theorem probe_one_ne (h : jumpN two k s ≠ 0) : probe B k 1 s ≠ 0 := by
  rw [probe_apply, ite_eq_left (rough_one _), HecN_one]
  exact readout_of_jumpN h

end OAI.NumberTheory.RankCircuits.XL.Cross
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Cross.FanProof -/
section
section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto


theorem fan [Iw.Beam] : Fan where
  detect := by
    intro p hp M B hB
    obtain ⟨L,w⟩ := exists_mesh hp M hB
    refine ⟨2*L, mul_ne_zero (by decide) w.ne, ?_⟩
    intro t d s hs
    obtain ⟨k,h⟩ := jumps_detect two hp d hs
    have aim := aimed_of_jumpN h
    exact ⟨{
      b := probe B k
      zero := probe_zero B k
      sparse := fun _ => probe_sparse
      hecke := fun _ hq => probe_hecke hq
      weight := weight B k
      expand := fun _ fix => probe_expand hp w.bound aim fix
      vanish := fun _ => w.vanish aim
      periodic := fun _ fix _ _ e => w.periodic k fix e
      approx := fun short => w.approx aim short
    }, probe_one_ne h⟩

end OAI.NumberTheory.RankCircuits.XL.Cross
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Tests -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber
open Auto North
open Nat (Primes)
open Filter
open scoped Topology










variable (q : Primes)


def mirror (t : GLoc q) : Kq q := GL2.diagA (cycl q (loc q t))

variable {M : Type}


def Inert [SMul GQ M] (x : M) : Prop :=
  ∀ t ∈ inertia q, loc q t • x = x

variable (M) [AddCommGroup M] [DistribMulAction GA M] [DistribMulAction GQ M]


def Alt : AddSubgroup M :=
  AddSubgroup.closure {z | ∃ (g : GA), evG q g = 1 ∧ (∀ r, (evG r g).det = 1) ∧
    ∃ x, Inert q x ∧ g • x - x = z}

variable {M}


structure Shallow (x : M) : Prop where
  alt : x ∈ Alt q M
  fixed : Stable q (flag q 1) x


structure Runoff (f : M → M) : Prop where
  add {x y} : Shallow q x → Shallow q y → f (x+y) = f x + f y
  away {g : GA} {x} : evG q g = 1 → Shallow q x → f (g • x) = g • f x
  sph {x} : Shallow q x → Sph q (f x)
  centered {x} : Shallow q x → Centered x → Centered (f x)


def swell (x : M) : M :=
  ∑ i : ZMod q, hereK q (GL2.upper i.val) • x


def echoTame (t : Kq q) (r : ℕ) (x : M) : M :=
  ∑ i ∈ Finset.range r, hereK q (t ^ i) • loc q (tau q) ^ i • x


def downstream (x : M) : M :=
  echoTame q (mirror q (tau q)) (q.val ^ 2 - 1) (swell q x)


def spill (t : GLoc q) (x : M) : M := loc q t • x - x
end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Case -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber
open Auto North
open Nat (Primes)
open Filter
open scoped Topology







variable (q : Primes)
variable (M : Type) [AddCommGroup M] [DistribMulAction GA M] [DistribMulAction GQ M]
variable (b : ℕ)



structure Case : Prop where
  pos : 0 < b
  
  unram (t : GLoc q) (ht : t ∈ inertia q) (x : M) (hx : Stable q GL2.det.ker x) :
    b • (hereK q (mirror q t) • loc q t • x - x) = 0
  
  es (x : M) (hx : Sph q x) :
    b • (Hec q x -
      (loc q (frob q) • x + q.val • Zq q • (loc q (frob q))⁻¹ • x)) = 0
  
  high (n : ℕ) (hn : 2 ≤ n) (x : M) (hx : x ∈ Alt q M) (new : New q n x) :
    b • x = 0
  
  quadratic (x : M) (hx : x ∈ Alt q M) (new : New q 1 x) :
    let y := loc q (frob q) • x - Up q x
    b • (loc q (frob q) • y - q.val • Up q y) = 0
  

  mazur : ∃ f : M → M, Runoff q f ∧
    ∀ x ∈ Alt q M, New q 1 x → f x = 0 →
      b • (loc q (frob q) • x - q.val • Up q x) = 0
  
  wild (t : GLoc q) (ht : t ∈ North.wild q) (x : M) (hx : Stable q (ball q 1) x) :
    spill q t (spill q t x) = 0
  

  dl : ∃ t : Kq q, orderOf (GL2.map PadicInt.toZMod t) = q.val ^ 2 - 1 ∧
    ∀ x : M, Stable q (ball q 1) x →
      (∀ k, downstream q (hereK q k • x) = 0) →
      b • echoTame q t (q.val + 1) x = 0
end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Wave -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Module

structure Wave (R L M : Type) [CommRing R] [Field L] [Algebra R L]
    [AddCommGroup M] [Module R M] where
  out : L →ₗ[R] M

namespace Wave

variable {R L M N : Type} [CommRing R] [Field L] [Algebra R L]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

instance : FunLike (Wave R L M) L M where
  coe w := w.out
  coe_injective _ _ h := by cases ‹Wave R L M›; cases ‹Wave R L M›; exact congrArg _ (DFunLike.coe_injective h)

lemma ext {x y : Wave R L M} (h : ∀ b, x b = y b) : x = y :=
  DFunLike.ext _ _ h

instance : LinearMapClass (Wave R L M) R L M where
  map_add f := map_add f.out
  map_smulₛₗ f := map_smul f.out

@[simp] lemma out_apply (x : Wave R L M) (b) : x.out b = x b := rfl
@[simp] lemma mk_apply (l : L →ₗ[R] M) (b) : (Wave.mk l) b = l b := rfl

lemma out_injective : Function.Injective (@out R L M _ _ _ _ _) := by
  rintro ⟨x⟩ ⟨y⟩ h
  exact congrArg _ h

instance : Zero (Wave R L M) := ⟨⟨0⟩⟩
instance : Add (Wave R L M) := ⟨fun x y => ⟨x.out + y.out⟩⟩
instance : Neg (Wave R L M) := ⟨fun x => ⟨-x.out⟩⟩
instance : Sub (Wave R L M) := ⟨fun x y => ⟨x.out - y.out⟩⟩
instance : SMul ℕ (Wave R L M) := ⟨fun r x => ⟨r • x.out⟩⟩
instance : SMul ℤ (Wave R L M) := ⟨fun r x => ⟨r • x.out⟩⟩

instance : AddCommGroup (Wave R L M) :=
  Function.Injective.addCommGroup out out_injective rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : SMul L (Wave R L M) :=
  ⟨fun a x => ⟨x.out.comp (LinearMap.mulLeft R a)⟩⟩

@[simp] lemma zero_apply (b : L) : (0 : Wave R L M) b = 0 := rfl
@[simp] lemma add_apply (x y : Wave R L M) (b) : (x+y) b = x b + y b := rfl
@[simp] lemma neg_apply (x : Wave R L M) (b) : (-x) b = -x b := rfl
@[simp] lemma sub_apply (x y : Wave R L M) (b) : (x-y) b = x b - y b := rfl
@[simp] lemma nsmul_apply (n : ℕ) (x : Wave R L M) (b) : (n • x) b = n • x b := rfl
@[simp] lemma zsmul_apply (n : ℤ) (x : Wave R L M) (b) : (n • x) b = n • x b := rfl
@[simp] lemma smul_apply (a : L) (x : Wave R L M) (b) : (a • x) b = x (a*b) := rfl

instance : Module L (Wave R L M) where
        smul_zero _ := rfl
        smul_add _ _ _ := rfl
        one_smul _ := ext fun _ => by simp
        mul_smul _ _ _ := ext fun _ => by simp [mul_assoc, mul_left_comm]
        zero_smul _ := ext fun _ => by simp
  /- -/ add_smul _ _ _ := ext fun _ => by simp [add_mul]


def read (b : L) : Wave R L M →+ M where
  toFun x := x b
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma read_apply (b : L) (x : Wave R L M) : read b x = x b := rfl

@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → Wave R L M) (b : L) :
    (∑ i ∈ s, f i) b = ∑ i ∈ s, f i b :=
  map_sum (read b) f s



abbrev deck : Module R (Wave R L M) :=
  letI : SMul R (Wave R L M) := ⟨fun r x => ⟨r • x.out⟩⟩
  Function.Injective.module R (⟨⟨out, rfl⟩, fun _ _ => rfl⟩ : Wave R L M →+ (L →ₗ[R] M)) out_injective (fun _ _ => rfl)

local instance : Module R (Wave R L M) := deck

@[simp] lemma deck_apply (r : R) (x : Wave R L M) (b) : (r • x) b = r • x b := rfl

lemma tower : IsScalarTower R L (Wave R L M) := by
  constructor
  intro r a x
  apply Wave.ext; intro b
  simp [map_smul]

local instance : IsScalarTower R L (Wave R L M) := tower

lemma deck_comm : SMulCommClass L R (Wave R L M) := ⟨fun _ _ _ => rfl⟩
lemma deck_comm' : SMulCommClass R L (Wave R L M) := ⟨fun _ _ _ => rfl⟩

local instance : SMulCommClass L R (Wave R L M) := deck_comm
local instance : SMulCommClass R L (Wave R L M) := deck_comm'

variable (L)


def send : (M →ₗ[R] N) →ₗ[R] (Wave R L M →ₗ[L] Wave R L N) where
  toFun f := {
    toFun := fun x => ⟨f.comp x.out⟩
    map_add' := fun _ _ => ext fun _ => map_add f _ _
    map_smul' := fun _ _ => rfl
  }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl


def act : End R M →+* End L (Wave R L M) where
  __ := (send L).toAddMonoidHom
  map_one' := rfl
  map_mul' _ _ := rfl

variable {L}

@[simp] lemma send_apply (f : M →ₗ[R] N) (x : Wave R L M) (b) :
    send L f x b = f (x b) := rfl

@[simp] lemma act_apply (f : End R M) (x : Wave R L M) (b) :
    act L f x b = f (x b) := rfl


def overSub (L : Type) [Field L] [Algebra R L] (S : Submodule R M) :
          Submodule L (Wave R L M) where
        carrier := {x | ∀ b, x b ∈ S}
        zero_mem' _ := S.zero_mem
  /- -/ add_mem' h k _ := S.add_mem (h _) (k _)
        smul_mem' _ _ h _ := h _

@[simp] lemma mem_over {S : Submodule R M} {x : Wave R L M} :
    x ∈ overSub L S ↔ ∀ b, x b ∈ S := Iff.rfl

lemma over_mono {S T : Submodule R M} (h : S ≤ T) : overSub L S ≤ overSub L T :=
  fun _ hx b => h (hx b)

lemma send_over {S : Submodule R M} {T : Submodule R N} {f : M →ₗ[R] N}
    (hf : ∀ v ∈ S, f v ∈ T) {x : Wave R L M} (hx : x ∈ overSub L S) :
    send L f x ∈ overSub L T := fun _ => hf _ (hx _)

lemma act_over {S : Submodule R M} {f : End R M} (hf : ∀ v ∈ S, f v ∈ S)
    {x : Wave R L M} (hx : x ∈ overSub L S) : act L f x ∈ overSub L S :=
  send_over hf hx

def restr {S : Submodule R M} (x : Wave R L M) (hx : x ∈ overSub L S) : Wave R L S :=
  ⟨x.out.codRestrict S hx⟩

@[simp] lemma restr_apply {S : Submodule R M} (x : Wave R L M) hx (b) :
    (restr (S := S) x hx b : M) = x b := rfl

end Wave
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Tide -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Auto Module

abbrev Tide (p : Primes) (M : Type) [AddCommGroup M] [Module ℤ_[p] M] :=
  Wave ℤ_[p] (QL p) M

namespace Wave

variable {p : Primes} {M : Type} [AddCommGroup M] [Module ℤ_[p] M]

instance : Module ℤ_[p] (Tide p M) := deck
instance : SMulCommClass ℤ_[p] (QL p) (Tide p M) := deck_comm'
instance : SMulCommClass (QL p) ℤ_[p] (Tide p M) := deck_comm
instance : IsScalarTower ℤ_[p] (QL p) (Tide p M) := tower

theorem ink_smul (x : Tide p M) (a : ℤ_[p]) :
    algebraMap _ (QL p) a • x = a • x := algebraMap_smul _ _ _


def sample (z : QL p) : Tide p M →ₗ[ℤ_[p]] M where
  __ := read z
  map_smul' _ _ := rfl

@[simp] theorem sample_apply (z : QL p) (x : Tide p M) : sample z x = x z := rfl

section
variable (G : Type) [Monoid G] [DistribMulAction G M] [SMulCommClass G ℤ_[p] M]

abbrev liftAction : DistribMulAction G (Tide p M) where
  smul g x := act (QL p) (DistribSMul.toLinearMap ℤ_[p] M g) x
  one_smul _ := ext fun _ => one_smul _ _
  mul_smul _ _ _ := ext fun _ => mul_smul _ _ _
  smul_zero _ := ext fun _ => smul_zero _
  smul_add _ _ _ := ext fun _ => smul_add _ _ _

end

section
variable [DistribMulAction GA M] [SMulCommClass GA ℤ_[p] M]
instance : DistribMulAction GA (Tide p M) := liftAction GA
instance : SMulCommClass GA (QL p) (Tide p M) := ⟨fun _ _ _ => rfl⟩
instance : SMulCommClass (QL p) GA (Tide p M) := ⟨fun _ _ _ => rfl⟩
instance : SMulCommClass GA ℤ_[p] (Tide p M) :=
  ⟨fun _ _ _ => ext fun _ => smul_comm _ _ _⟩
instance : SMulCommClass ℤ_[p] GA (Tide p M) := .symm _ _ _

@[simp] lemma ga_apply (g : GA) (x : Tide p M) (z) : (g • x) z = g • x z := rfl
end

section
variable [DistribMulAction GQ M] [SMulCommClass GQ ℤ_[p] M]
instance : DistribMulAction GQ (Tide p M) := liftAction GQ
instance : SMulCommClass GQ (QL p) (Tide p M) := ⟨fun _ _ _ => rfl⟩
instance : SMulCommClass (QL p) GQ (Tide p M) := ⟨fun _ _ _ => rfl⟩
instance : SMulCommClass GQ ℤ_[p] (Tide p M) :=
  ⟨fun _ _ _ => ext fun _ => smul_comm _ _ _⟩
instance : SMulCommClass ℤ_[p] GQ (Tide p M) := .symm _ _ _

@[simp] lemma gq_apply (g : GQ) (x : Tide p M) (z) : (g • x) z = g • x z := rfl
end

variable [DistribMulAction GA M] [SMulCommClass GA ℤ_[p] M]
  [DistribMulAction GQ M] [SMulCommClass GQ ℤ_[p] M]
  [SMulCommClass GQ GA M]

instance : SMulCommClass GQ GA (Tide p M) :=
  ⟨fun _ _ _ => ext fun _ => smul_comm _ _ _⟩
instance : SMulCommClass GA GQ (Tide p M) := .symm _ _ _
end Wave
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.DL.Melt -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset Sys North Fiber


variable {p q : Primes} {X : Type} [AddCommGroup X] [Module ℤ_[p] X]
    [DistribMulAction GA X] [SMulCommClass GA ℤ_[p] X]
    [DistribMulAction GQ X] [SMulCommClass GQ ℤ_[p] X]



structure Snow (q : Primes) (X : Type) [AddCommGroup X] [DistribMulAction GA X]
    [DistribMulAction GQ X] : Prop where
  tests : ∃ b, Case q X b
  alt (x : X) : Inert q x → x ∈ Alt q X

variable {x : Tide p X}

namespace Snow

section Eval
omit [DistribMulAction GQ X] [SMulCommClass GQ ℤ_[p] X]

theorem stable {U} (h : Stable q U x) (z) : Stable q U (x z) :=
  fun _ e => DFunLike.congr_fun (h _ e) z

theorem batch (b : Batch q) (x : Tide p X) (z) :
    b.act x z = b.act (x z) := by simp [Batch.act_eq]

theorem up_sample (x : Tide p X) (z) : Up q x z = Up q (x z) := batch _ _ _
theorem hec_sample (x : Tide p X) (z) : Hec q x z = Hec q (x z) := batch _ _ _


theorem new_sample {n} (h : New q n x) (z) : New q n (x z) := by
  refine ⟨stable h.stable z, ?_, ?_⟩
  · simpa [Lower,batch] using DFunLike.congr_fun h.left z
  · simpa [Lower,batch] using DFunLike.congr_fun h.right z

end Eval

omit [DistribMulAction GA X] [SMulCommClass GA ℤ_[p] X]
    [DistribMulAction GQ X] [SMulCommClass GQ ℤ_[p] X] in
private theorem thaw {b : ℕ} (pos : 0 < b) (hx : ∀ z, b • x z = 0) : x = 0 := by
  have nz : (b : QL p) ≠ 0 := by exact_mod_cast pos.ne'
  exact (smul_eq_zero.mp (show (b : QL p) • x = 0 by
    rw [Nat.cast_smul_eq_nsmul]; exact Wave.ext hx)).resolve_left nz

variable (s : Snow q X)
include s

omit [SMulCommClass GA ℤ_[p] X] in
theorem alt_sample (h : Inert q x) (z) : x z ∈ Alt q X :=
  s.alt _ (fun _ e => DFunLike.congr_fun (h _ e) z)

theorem unram {t} (ht : t ∈ inertia q) (h : Stable q GL2.det.ker x) :
    hereK q (mirror q t) • loc q t • x = x := by
  obtain ⟨_,c⟩ := s.tests
  exact sub_eq_zero.mp (thaw c.pos fun z => c.unram _ ht _ (stable h z))


theorem sph_inert (h : Sph q x) : Inert q x := by
  intro t ht
  apply (MulAction.injective (hereK q (mirror q t)))
  dsimp only
  rw [s.unram ht (h.mono le_top),h.eq]

theorem es (h : Sph q x) :
    Hec q x = loc q (frob q) • x + q.val • Zq q • (loc q (frob q))⁻¹ • x := by
  obtain ⟨_,c⟩ := s.tests
  refine sub_eq_zero.mp (thaw c.pos (fun z => ?_))
  rw [Wave.sub_apply,hec_sample]
  exact c.es _ (stable h z)

theorem wild {t} (ht : t ∈ North.wild q) (h : Stable q (ball q 1) x) :
    spill q t (spill q t x) = 0 := by
  obtain ⟨_,c⟩ := s.tests
  exact Wave.ext fun z => c.wild _ ht _ (stable h z)

theorem high {n} (hn : 2 ≤ n) (h : Inert q x) (u : New q n x) : x = 0 := by
  obtain ⟨_,c⟩ := s.tests
  exact thaw c.pos fun z => c.high n hn _ (s.alt_sample h z) (new_sample u z)

theorem quadratic (h : Inert q x) (u : New q 1 x) :
    let y := loc q (frob q) • x - Up q x
    loc q (frob q) • y = q.val • Up q y := by
  obtain ⟨_,c⟩ := s.tests
  dsimp only
  refine sub_eq_zero.mp (thaw c.pos (fun z => ?_))
  simp only [Wave.sub_apply,Wave.gq_apply,Wave.nsmul_apply,up_sample]
  exact c.quadratic _ (s.alt_sample h z) (new_sample u z)


omit s in
private theorem echo (t : Kq q) (n) (x : Tide p X) (z) :
    echoTame q t n x z = echoTame q t n (x z) := by
  simp [echoTame]

theorem dl : ∃ t : Kq q, orderOf (GL2.map PadicInt.toZMod t) = q.val ^ 2 - 1 ∧
    ∀ x : Tide p X, Stable q (ball q 1) x →
      (∀ k, downstream q (hereK q k • x) = 0) →
      echoTame q t (q.val + 1) x = 0 := by
  obtain ⟨_,c⟩ := s.tests
  obtain ⟨t,order,h⟩ := c.dl
  refine ⟨t,order,fun x hx a => thaw c.pos (fun z => ?_)⟩
  rw [echo]
  exact h _ (stable hx z) fun k => by
    simpa [downstream,echo,swell] using DFunLike.congr_fun (a k) z

end Snow
end OAI.NumberTheory.RankCircuits.XL.DL
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Color -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North

variable {p : Nat.Primes}


abbrev ink (p : Nat.Primes) := algebraMap ℤ_[p] (QL p)

def IsInk (x : QL p) : Prop := ∃ a : ℤ_[p], ink p a = x


def Reduces (x : QL p) (a : ZMod p) : Prop := ‖x - (a.val : QL p)‖ < 1

lemma ink_norm (u : ℤ_[p]) : ‖ink p u‖ = ‖u‖ := by
  rw [ink, IsScalarTower.algebraMap_apply _ ℚ_[p], norm_algebraMap', PadicInt.algebraMap_apply]
  rfl

lemma ink_isometry (p : Nat.Primes) : Isometry (ink p) :=
  .of_dist_eq fun x y => by rw [dist_eq_norm, ← map_sub, ink_norm, dist_eq_norm]

lemma ink_injective (p : Nat.Primes) : Function.Injective (ink p) := (ink_isometry p).injective

lemma ink_continuous (p : Nat.Primes) : Continuous (ink p) := (ink_isometry p).continuous

lemma padic_zero_iff {z : ℤ_[p]} :
    PadicInt.toZMod z = 0 ↔ ‖z‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]

lemma padic_unit_iff {z : ℤ_[p]} : IsUnit z ↔ PadicInt.toZMod z ≠ 0 := by
  rw [PadicInt.isUnit_iff, Ne, padic_zero_iff, not_lt]
  exact ⟨Eq.ge, fun h => ((PadicInt.norm_le_one z).antisymm h)⟩

lemma ink_reduces_iff {u : ℤ_[p]} {a : ZMod p} :
    Reduces (ink p u) a ↔ PadicInt.toZMod u = a := by
  rw [Reduces, ← map_natCast (ink p) _, ← map_sub, ink_norm, ← padic_zero_iff,
    map_sub, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero]

lemma ink_reduces (u : ℤ_[p]) : Reduces (ink p u) (PadicInt.toZMod u) := ink_reduces_iff.mpr rfl

variable {x y : QL p} {a b : ZMod p}

lemma reduces_zero : Reduces x 0 ↔ ‖x‖ < 1 := by simp [Reduces]

namespace Reduces

open IsUltrametricDist

lemma of_near (h : Reduces x a) (hy : ‖y - x‖ < 1) : Reduces y a := by
  rw [Reduces, ← sub_add_sub_cancel y x _]
  exact (norm_add_le_max ..).trans_lt (max_lt hy h)

lemma close (h : Reduces x a) (k : Reduces y a) : ‖x - y‖ < 1 := by
  rw [← sub_add_sub_cancel x (a.val : QL p) y]
  exact (norm_add_le_max ..).trans_lt (max_lt h (by rw [norm_sub_rev]; exact k))

lemma unique (h : Reduces x a) (k : Reduces x b) : a = b := by
  have : Reduces (ink p (a.val : ℤ_[p])) b :=
    k.of_near (by rw [map_natCast, norm_sub_rev]; exact h)
  simpa using ink_reduces_iff.mp this

lemma near_ink (h : Reduces x a) : ‖x - ink p (a.val : ℤ_[p])‖ < 1 := by
  rw [map_natCast]
  exact h

lemma norm_le (h : Reduces x a) : ‖x‖ ≤ 1 := by
  rw [← sub_add_cancel x (ink p (a.val : ℤ_[p]))]
  exact (norm_add_le_max ..).trans (max_le h.near_ink.le (by rw [ink_norm]; exact PadicInt.norm_le_one _))

lemma norm_eq (h : Reduces x a) (hne : a ≠ 0) : ‖x‖ = 1 :=
  h.norm_le.eq_or_lt.resolve_right fun hlt => hne (h.unique (reduces_zero.mpr hlt))

lemma ne (h : Reduces x a) (hne : a ≠ 0) : x ≠ 0 :=
  norm_ne_zero_iff.mp ((h.norm_eq hne).trans_ne one_ne_zero)

protected lemma zero : Reduces (0 : QL p) 0 := reduces_zero.mpr (by simp)
protected lemma one : Reduces (1 : QL p) 1 := by simpa using ink_reduces (1 : ℤ_[p])
protected lemma natCast (n : ℕ) : Reduces (n : QL p) n := by simpa using ink_reduces (n : ℤ_[p])
protected lemma intCast (z : ℤ) : Reduces (z : QL p) z := by simpa using ink_reduces (z : ℤ_[p])

protected lemma add (h : Reduces x a) (k : Reduces y b) : Reduces (x + y) (a + b) := by
  refine ((ink_reduces_iff (u := (a.val : ℤ_[p]) + (b.val : ℤ_[p]))).mpr (by simp)).of_near ?_
  rw [map_add, add_sub_add_comm]
  exact (norm_add_le_max ..).trans_lt (max_lt h.near_ink k.near_ink)

protected lemma neg (h : Reduces x a) : Reduces (-x) (-a) := by
  refine ((ink_reduces_iff (u := -(a.val : ℤ_[p]))).mpr (by simp)).of_near ?_
  rw [map_neg, neg_sub_neg, norm_sub_rev]
  exact h.near_ink

protected lemma sub (h : Reduces x a) (k : Reduces y b) : Reduces (x - y) (a - b) := by
  simpa [sub_eq_add_neg] using h.add k.neg

protected lemma mul (h : Reduces x a) (k : Reduces y b) : Reduces (x * y) (a * b) := by
  refine ((ink_reduces_iff (u := (a.val : ℤ_[p]) * (b.val : ℤ_[p]))).mpr (by simp)).of_near ?_
  rw [map_mul, ← sub_add_sub_cancel _ (ink p (a.val : ℤ_[p]) * y), ← sub_mul, ← mul_sub]
  refine (norm_add_le_max ..).trans_lt (max_lt ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) k.norm_le).trans_lt h.near_ink
  · rw [norm_mul, ink_norm]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans_lt k.near_ink

protected lemma pow (h : Reduces x a) (n : ℕ) : Reduces (x^n) (a^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact .one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

protected lemma inv (h : Reduces x a) (hne : a ≠ 0) : Reduces x⁻¹ a⁻¹ := by
  have k : Reduces ((a⁻¹).val : QL p) a⁻¹ := by simp [Reduces]
  have hv := h.mul k
  rw [mul_inv_cancel₀ hne] at hv
  have he := Reduces.one.close hv
  rwa [← mul_inv_cancel₀ (h.ne hne), ← mul_sub, norm_mul, h.norm_eq hne, one_mul] at he

protected lemma div (h : Reduces x a) (k : Reduces y b) (hne : b ≠ 0) :
    Reduces (x/y) (a/b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact h.mul (k.inv hne)

protected lemma sum {ι : Type*} {f : ι → QL p} {g : ι → ZMod p} {s : Finset ι}
    (h : ∀ i ∈ s, Reduces (f i) (g i)) : Reduces (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Reduces

def unink (x : QL p) : ℤ_[p] := Function.invFun (ink p) x

lemma unink_ink (u : ℤ_[p]) : unink (ink p u) = u :=
  Function.leftInverse_invFun (ink_injective p) _

lemma isInk_ink (u : ℤ_[p]) : IsInk (ink p u) := ⟨u, rfl⟩

lemma isInk_iff_mem : IsInk x ↔ x ∈ (⊥ : Subalgebra ℤ_[p] (QL p)) := by rfl

namespace IsInk

lemma eq (h : IsInk x) : ink p (unink x) = x := by
  rcases h with ⟨a, rfl⟩
  rw [unink_ink]

protected lemma add (h : IsInk x) (k : IsInk y) : IsInk (x + y) := (ink p).range.add_mem h k
protected lemma mul (h : IsInk x) (k : IsInk y) : IsInk (x * y) := (ink p).range.mul_mem h k
protected lemma neg (h : IsInk x) : IsInk (-x) := (ink p).range.neg_mem h
protected lemma sub (h : IsInk x) (k : IsInk y) : IsInk (x - y) := (ink p).range.sub_mem h k
protected lemma zero : IsInk (0 : QL p) := (ink p).range.zero_mem
protected lemma one : IsInk (1 : QL p) := (ink p).range.one_mem

end IsInk

def MatRed (X : Mat (QL p)) (A : Mat (ZMod p)) : Prop :=
  ∀ i j, Reduces (X i j) (A i j)

namespace MatRed

variable {X Y : Mat (QL p)} {A B : Mat (ZMod p)}

lemma ink_map (m : Mat ℤ_[p]) :
    MatRed ((ink p).mapMatrix m) (PadicInt.toZMod.mapMatrix m) := fun _ _ => ink_reduces _

lemma unique (h : MatRed X A) (k : MatRed X B) : A = B :=
  Matrix.ext fun _ _ => (h ..).unique (k ..)

protected lemma zero : MatRed (0 : Mat (QL p)) 0 := fun _ _ => .zero
protected lemma one : MatRed (1 : Mat (QL p)) 1 := by simpa only [map_one] using ink_map (1 : Mat ℤ_[p])

protected lemma add (h : MatRed X A) (k : MatRed Y B) : MatRed (X + Y) (A + B) :=
  fun _ _ => (h ..).add (k ..)

protected lemma sub (h : MatRed X A) (k : MatRed Y B) : MatRed (X - Y) (A - B) :=
  fun _ _ => (h ..).sub (k ..)

protected lemma neg (h : MatRed X A) : MatRed (-X) (-A) := fun _ _ => (h ..).neg

protected lemma mul (h : MatRed X A) (k : MatRed Y B) : MatRed (X * Y) (A * B) := by
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact .sum fun _ _ => (h ..).mul (k ..)

protected lemma smul (hx : Reduces x a) (h : MatRed X A) : MatRed (x • X) (a • A) :=
  fun _ _ => hx.mul (h ..)

lemma trace (h : MatRed X A) : Reduces X.trace A.trace := by
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two]
  exact (h ..).add (h ..)

lemma det (h : MatRed X A) : Reduces X.det A.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  exact ((h ..).mul (h ..)).sub ((h ..).mul (h ..))

end MatRed

end OAI.NumberTheory.RankCircuits.XL.Gal
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Packet -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North

open scoped Matrix

variable {p q : Nat.Primes} {G : Type} [Group G] [TopologicalSpace G]
  {χ : G →* ℤ_[p]ˣ}


structure Lifting (r : Resid χ) where
  rho : G →* Mat (QL p)
  continuous : Continuous rho
  det (g : G) : (rho g).det = ink p (χ g : ℤ_[p])
  reduction (g : G) : MatRed (rho g) (r.rho g)

namespace Lifting

variable {r : Resid χ}

theorem ext {V W : Lifting r} (h : ∀ g, V.rho g = W.rho g) : V = W := by
  have he := DFunLike.ext _ _ h
  cases V; cases W; cases he; rfl

variable (V : Lifting r)

def tr (g : G) : QL p := (V.rho g).trace

lemma continuous_tr : Continuous V.tr := V.continuous.matrix_trace

lemma tr_mul_comm (g h : G) : V.tr (g*h) = V.tr (h*g) := by
  rw [tr, tr, map_mul, map_mul, Matrix.trace_mul_comm]

lemma tr_conj (g h : G) : V.tr (g * h * g⁻¹) = V.tr h := by
  rw [tr_mul_comm, inv_mul_cancel_left]

lemma reduces_tr (g : G) : Reduces (V.tr g) (r.tr g) := (V.reduction g).trace


def Solid : Prop := ∀ g i j, IsInk (V.rho g i j)

lemma Solid.tr {V : Lifting r} (h : V.Solid) (g : G) : IsInk (V.tr g) := by
  rw [Lifting.tr, Matrix.trace_fin_two]
  exact (h ..).add (h ..)

end Lifting

namespace Lifting

variable {r : LRes p q} (V : Lifting r)

def Ur : Prop := ∀ g ∈ inertia q, V.rho g = 1

def Tame : Prop := ∀ g ∈ wild q, V.rho g = 1

def FinIn : Prop := (Set.range fun g : inertia q => V.rho g).Finite

def HasInv : Prop :=
  ∃ v : Fin 2 → QL p, v ≠ 0 ∧ ∀ g ∈ inertia q, V.rho g *ᵥ v = v

def profile (g : inertia q) : QL p := V.tr g


def StSign (s : ℤˣ) : Prop :=
  V.profile = (fun _ => 2) ∧ V.tr (frob q) = ((s : ℤ) : QL p) * ((q : ℕ) + 1)

def St : Prop := ∃ s, V.StSign s

def Strict : Prop := V.St ∧ ¬ V.Ur

variable {V}

lemma Ur.res (h : V.Ur) : r.Ur := by
  intro g hg
  exact (V.reduction g).unique (by rw [h g hg]; exact .one)

lemma Tame.res (h : V.Tame) : r.Tame := by
  intro g hg
  exact (V.reduction g).unique (by rw [h g hg]; exact .one)

lemma Ur.tame (h : V.Ur) : V.Tame := fun g hg => h g (wild_le_inertia q hg)

lemma Ur.finIn (h : V.Ur) : V.FinIn :=
  (Set.finite_singleton 1).subset (Set.range_subset_iff.mpr fun g =>
    Set.mem_singleton_iff.mpr (h _ g.property))

end Lifting

namespace Lifting

variable {r : GRes p} (V : Lifting r)


def here (q : Nat.Primes) : Lifting (r.here q) where
  rho := V.rho.comp (loc q)
  continuous := V.continuous.comp (continuous_loc q)
  det _ := V.det _
  reduction _ := V.reduction _

lemma here_rho (g : GLoc q) : (V.here q).rho g = V.rho (loc q g) := rfl
lemma here_tr (g : GLoc q) : (V.here q).tr g = V.tr (loc q g) := rfl

lemma Solid.here {V : Lifting r} (h : V.Solid) (q : Nat.Primes) : (V.here q).Solid :=
  fun g => h (loc q g)

end Lifting


structure Anchor (p : Nat.Primes) where
  bar : GRes p
  three_le : 3 ≤ (p : ℕ)
  irred : bar.Irred
  h : GQ
  sigma : bar.rho conjInf = !![1, 0; 0, -1]
  upper : bar.rho h 0 1 = 1
  lower : bar.rho h 1 0 ≠ 0


def Anchor.Aux (a : Anchor p) (S : Finset Nat.Primes) (n : ℕ) (Q : Finset Nat.Primes) : Prop :=
  Disjoint Q S ∧ ∀ q ∈ Q, ((q : ℕ) ≡ 1 [MOD (p : ℕ)^n]) ∧ (a.bar.trFr q)^2 ≠ 4


structure Packet (a : Anchor p) extends Lifting a.bar where
  sigma : rho conjInf = !![1, 0; 0, -1]
  upper : rho a.h 0 1 = 1

namespace Packet

variable {a : Anchor p}

theorem ext {V W : Packet a} (h : ∀ g, V.rho g = W.rho g) : V = W := by
  have he := Lifting.ext h
  cases V; cases W; cases he; rfl

variable (V : Packet a)

lemma lower : V.rho a.h 1 0 ≠ 0 := (V.reduction _ _ _).ne a.lower

def trFr (q : Nat.Primes) : QL p := V.tr (loc q (frob q))

abbrev Ur (q : Nat.Primes) : Prop := (V.here q).Ur
abbrev Tame (q : Nat.Primes) : Prop := (V.here q).Tame
abbrev FiniteAt (q : Nat.Primes) : Prop := (V.here q).FinIn
abbrev HasInv (q : Nat.Primes) : Prop := (V.here q).HasInv
abbrev profile (q : Nat.Primes) := (V.here q).profile
abbrev StSign (q : Nat.Primes) (s : ℤˣ) : Prop := (V.here q).StSign s
abbrev St (q : Nat.Primes) : Prop := (V.here q).St
abbrev Strict (q : Nat.Primes) : Prop := (V.here q).Strict

end Packet

end OAI.NumberTheory.RankCircuits.XL.Gal
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Gal.Inertia -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North Filter
open scoped Matrix

variable {p q : Nat.Primes}



structure LodeLaw (r : LRes p q) : Prop where
  
  wild_iff (Y : Lifting r) {w} (hw : w ∈ wild q) :
    Y.rho w = 1 ↔ r.rho w = 1
  
  wild_rigid (Y : Lifting r) {w} (hw : w ∈ wild q) {k : ℕ}
    (h : (Y.rho w - 1)^k = 0) : Y.rho w = 1
  
  eigen (Y : Lifting r) :
    ∃ θ : QL p, θ ^ (q.val^2 - 1) = 1 ∧ Y.tr (tau q) = θ + θ⁻¹ ∧
      ∃ v, v ≠ 0 ∧ Y.rho (tau q) *ᵥ v = θ • v
  tame_match (Y Z : Lifting r) (ht : r.Tame) :
    Y.profile = Z.profile ↔ Y.tr (tau q) = Z.tr (tau q)
  tame_two (Y : Lifting r) (ht : Y.Tame) (h : Y.tr (tau q) = 2) :
    Y.profile = (fun _ => 2) ∧ Y.HasInv
  two_inv (Y : Lifting r) (h : Y.profile = fun _ => 2) : Y.HasInv
  two_st (Y : Lifting r) (h : Y.profile = fun _ => 2) (hu : ¬Y.Ur) : Y.St
  
  st_column (Y : Lifting r) {s} (h : Y.StSign s) :
    Y.rho (frob q) * (Y.rho (tau q) - 1) =
      (((s : ℤ) : QL p) * q.val) • (Y.rho (tau q) - 1)
  
  interface (Y : Lifting r) (hu : r.Ur) (hy : Y.Solid) {s} (hs : Y.StSign s) :
    ∃ Z : Lifting r, Z.Solid ∧ Z.Ur ∧ Z.StSign s
  
  selector (Y : Lifting r) (hy : Y.Solid) :
    ∃ P : FreeAlgebra ℤ_[p] (GLoc q), ∀ Z : Lifting r,
      FreeAlgebra.lift ℤ_[p] Z.tr P ≠ 0 ↔ Z.profile = Y.profile
  solid_ur (Y : Lifting r) (hy : Y.Solid) (hu : r.Ur) (hf : Y.FinIn) : Y.Ur
  scalar (hm : r.Mild) (hs : r.ScalarI) : r.Ur
  dichotomy (Y : Lifting r) (hm : r.Mild) : Y.FinIn ∨ Y.Strict
  match_five (hp : p.val = 5) (hm : r.Mild) (hs : ¬r.ScalarI)
    (Y Z : Lifting r) (hy : Y.Solid) (hz : Z.Solid) : Y.profile = Z.profile
  
  mismatch (hp : p.val = 3) (hm : r.Mild) (hs : ¬r.ScalarI)
    (Y Z : Lifting r) (hy : Y.Solid) (hz : Z.Solid) (hf : Y.FinIn)
    (hne : Y.profile ≠ Z.profile) :
    r.Tame ∧ Y.tr (tau q) = -1 ∧ Z.tr (tau q) = 2
  
  ambiguity (hp : p.val = 3) (hm : r.Mild) (hw : ¬r.Tame)
    (Y : Lifting r) (hy : Y.Solid) :
    q.val = 2 ∧ ∃ i ∈ inertia q, ∀ Z : Lifting r,
      (Z.tr i = 0 ↔ Z.profile = Y.profile) ∧ (Z.tr i ≠ 0 → (Z.tr i)^2 = 3)

class Inertia : Prop where
  laws {p q : Nat.Primes} (hp : 3 ≤ p.val) (hq : q ≠ p) (r : LRes p q) : LodeLaw r

namespace LodeLaw

variable {r : LRes p q}

lemma tame (L : LodeLaw r) (Y : Lifting r) (ht : r.Tame) : Y.Tame :=
  fun w hw => (L.wild_iff Y hw).mpr (ht w hw)

lemma endpoints (L : LodeLaw r) (Y : Lifting r) (hy : Y.Solid) (hm : r.Mild) (hu : r.Ur) :
    Y.Ur ∨ Y.Strict := (L.dichotomy Y hm).imp_left (L.solid_ur Y hy hu)
end LodeLaw
end OAI.NumberTheory.RankCircuits.XL.Gal
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.DL.Column -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset Sys North Fiber Gal


open scoped Matrix

variable {p q : Primes} {X : Type} [AddCommGroup X] [Module ℤ_[p] X]
    [DistribMulAction GA X] [SMulCommClass GA ℤ_[p] X]
    [DistribMulAction GQ X] [SMulCommClass GQ ℤ_[p] X]


structure Column (X : Type) [AddCommGroup X] [Module ℤ_[p] X]
    [DistribMulAction GQ X] [SMulCommClass GQ ℤ_[p] X]
    {a : Anchor p} (V : Packet a) where
  f : (Fin 2 → QL p) →ₗ[QL p] Tide p X
  inj : Function.Injective f
  intertwine (g v) : f (V.rho g *ᵥ v) = g • f v

namespace Column

variable {a : Anchor p} {V : Packet a}
variable (C : Column X V)

omit [DistribMulAction GA X] [SMulCommClass GA ℤ_[p] X] in
theorem inert {v} : Inert q (C.f v) ↔ ∀ g ∈ inertia q, (V.here q).rho g *ᵥ v = v := by
  unfold Inert
  simp_rw [V.toLifting.here_rho,← C.intertwine,C.inj.eq_iff]


theorem ur (s : Snow q X) (h : ∀ v, Sph q (C.f v)) : V.Ur q := by
  intro g hg
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [Matrix.one_mulVec]
  exact C.inert.mp (s.sph_inert (h _)) g hg

theorem high (s : Snow q X) {n} (hn : 2 ≤ n)
    (h : ∀ v, New q n (C.f v)) : ¬ V.HasInv q := by
  rintro ⟨v,nv,hv⟩
  exact nv (C.inj ((s.high hn (C.inert.mpr hv) (h v)).trans (map_zero C.f).symm))

theorem tame [Inertia] (qp : q ≠ p) (s : Snow q X)
    (h : ∀ v, Stable q (ball q 1) (C.f v)) : V.Tame q := by
  intro g hg
  refine (Inertia.laws a.three_le qp _).wild_rigid _ hg (k := 2)
    (Matrix.ext_of_mulVec_single (fun i => C.inj ?_))
  have e v : C.f (((V.here q).rho g - 1) *ᵥ v) = spill q g (C.f v) := by
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,map_sub,V.toLifting.here_rho,C.intertwine]; rfl
  rw [pow_two,← Matrix.mulVec_mulVec,e,e,Matrix.zero_mulVec,map_zero,
    s.wild hg (h _)]


theorem scalar [SMulCommClass GQ GA X]
    (s : Snow q X) (h : ∀ v, Stable q GL2.det.ker (C.f v)) :
    a.bar.ScalarI q := by
  intro t ht
  let g := loc q t
  let j := hereK q (mirror q t)
  have e v : C.f (V.rho g *ᵥ v) = j⁻¹ • C.f v := by
    rw [C.intertwine]
    exact (inv_smul_eq_iff.mpr (s.unram ht (h v)).symm).symm
  have global (u) : V.rho u * V.rho g = V.rho g * V.rho u := by
    refine Matrix.ext_of_mulVec_single (fun i => C.inj ?_)
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,e,C.intertwine,e,C.intertwine,smul_comm]
  have central (m : Mat (ZMod p)) : Commute m (a.bar.rho g) := by
    have mm : m ∈ Submodule.span (ZMod p) (Set.range a.bar.rho) := by
      rw [a.irred]; exact Submodule.mem_top
    induction mm using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨u,rfl⟩ := h
      apply ((V.reduction u).mul (V.reduction g)).unique
      rw [global u]
      exact (V.reduction g).mul (V.reduction u)
    | zero => exact Commute.zero_left _
    | add _ _ _ _ i j => exact i.add_left j
    | smul _ _ _ i => exact i.smul_left _
  obtain ⟨z,eq⟩ := Matrix.mem_range_scalar_of_commute_single (fun _ _ _ => central _)
  refine ⟨z,eq.symm.trans ?_⟩
  ext i j
  by_cases d : i = j <;> simp [Matrix.scalar_apply,d]




theorem stSign [Inertia] (qp : q ≠ p) (snow : Snow q X)
    (s : ℤˣ)
    (h : ∀ v, New q 1 (C.f v))
    (up : ∀ v, Up q (C.f v) = ((s : ℤ) : QL p) • C.f v)
    (two : (V.here q).tr (tau q) = 2)
    (tr : ∀ v, loc q (frob q) • C.f v + q.val • (loc q (frob q))⁻¹ • C.f v =
      (V.here q).tr (frob q) • C.f v) :
    V.StSign q s := by
  obtain ⟨profile,v,nv,hv⟩ := (Inertia.laws a.three_le qp _).tame_two (V.here q)
    (C.tame qp snow fun v => (h v).stable.mono (ball_le_flag ..)) two
  refine ⟨profile,?_⟩
  let g := loc q (frob q)
  let t : QL p := (s : ℤ)
  have t2 : t*t = 1 := by
    dsimp [t]
    rcases Int.units_eq_one_or s with e|e <;> simp [e]
  let y := V.rho g *ᵥ v - t • v
  have e : g • C.f v - t • C.f v = C.f y := by
    rw [← C.intertwine,← map_smul,← map_sub]
  have k : g • C.f y = (q.val : QL p) • t • C.f y := by
    have k := snow.quadratic (C.inert.mpr hv) (h v)
    dsimp only at k
    rw [up,e,up] at k
    rw [Nat.cast_smul_eq_nsmul]; exact k
  have nx : C.f v ≠ 0 := fun k => nv (C.inj (k.trans (map_zero _).symm))
  have d := congrArg (g⁻¹ • ·) k
  rw [inv_smul_smul,← e,smul_comm g⁻¹,smul_comm g⁻¹ t,smul_sub g⁻¹,
    inv_smul_smul,smul_comm g⁻¹ t,smul_sub t,smul_smul t t,t2,one_smul,smul_sub,
    Nat.cast_smul_eq_nsmul _ _ (g⁻¹ • C.f v)] at d
  refine smul_left_injective _ nx ?_
  dsimp only
  rw [← tr,mul_add,mul_one,add_smul,mul_comm,mul_smul]
  exact sub_eq_sub_iff_add_eq_add.mp d

end Column
end OAI.NumberTheory.RankCircuits.XL.DL
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Sys.Stock -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open Auto Filter
open scoped Topology


structure Stock (L : Level) : Prop where
  good : L.Good
  central : L.Central


structure Calm (p : Primes) (L : Level) : Prop extends Stock L where
  neat : L ≤ Level.neat p

variable {p q : Primes} {L : Level}

lemma stock_top : Stock ⊤ := ⟨Level.good_top, Level.central_top⟩

lemma Stock.plus (h : L.Good) : Stock L.plus := ⟨h.plus, L.central_plus⟩

lemma Stock.set (h : Stock L) {U : Subgroup (Kq q)}
    (op : IsOpen (U : Set (Kq q))) (cent : Subgroup.center _ ≤ U) :
    Stock (L.set q U) :=
  ⟨h.good.set op, h.central.set cent⟩

lemma Calm.set (h : Calm p L) (qp : q ≠ p) {U : Subgroup (Kq q)}
    (op : IsOpen (U : Set (Kq q))) (cent : Subgroup.center _ ≤ U) :
    Calm p (L.set q U) := by
  refine ⟨h.toStock.set op cent, fun l => ?_⟩
  by_cases lp : l = p
  · subst l
    simpa [qp.symm] using h.neat p
  · rw [Level.neat_ne lp]
    exact le_top

variable (p)
def blank (L : Level) : Level := L.set p ⊥

def pool (n : ℕ) : Subgroup (Kq p) := ball p n ⊔ Subgroup.center _

def plug (n : ℕ) (L : Level) : Level := L.set p (pool p n)

variable (n : ℕ)

lemma ball_le_pool : ball p n ≤ pool p n := le_sup_left
lemma center_le_pool : Subgroup.center _ ≤ pool p n := le_sup_right
lemma open_pool : IsOpen (pool p n : Set (Kq p)) :=
  Subgroup.isOpen_mono (ball_le_pool ..) (isOpen_ball ..)
lemma pool_anti : Antitone (pool p) := fun _ _ h => sup_le_sup (ball_anti _ h) le_rfl
@[simp] lemma pool_zero : pool p 0 = ⊤ := by simp [pool]

@[simp] lemma blank_self (L) : blank p L p = ⊥ := Level.set_self ..
@[simp] lemma plug_self (L) : plug p n L p = pool p n := Level.set_self ..

variable {p}

@[simp] lemma blank_ne (L) (qp : q ≠ p) : blank p L q = L q := Level.set_ne _ _ _ qp
@[simp] lemma plug_ne (L) (qp : q ≠ p) : plug p n L q = L q := Level.set_ne _ _ _ qp

variable (p)

lemma blank_le (L) : blank p L ≤ L := Level.set_le bot_le
lemma blank_le_plug (L) : blank p L ≤ plug p n L := Level.set_mono le_rfl bot_le
lemma blank_mono : Monotone (blank p) := fun _ _ h => Level.set_mono h le_rfl
lemma plug_anti {m n : ℕ} (h : m ≤ n) (L) : plug p n L ≤ plug p m L :=
  Level.set_mono le_rfl (pool_anti p h)
lemma plug_mono : Monotone (plug p n) := fun _ _ h => Level.set_mono h le_rfl

lemma Stock.plug (h : Stock L) : Stock (plug p n L) :=
  h.set (open_pool ..) (center_le_pool ..)

lemma Stock.calm (h : Stock L) {n : ℕ} (hn : 2 ≤ n) : Calm p (Sys.plug p n L) := by
  refine ⟨h.plug _ _, fun q => ?_⟩
  rcases eq_or_ne q p with rfl | qp
  · rw [plug_self, Level.neat, Level.plus, Level.tiny_self]
    exact pool_anti _ hn
  rw [Level.neat_ne qp]
  exact le_top

lemma exists_calm (h : L.Good) :
    ∃ J : Level, Calm p J ∧ J ≤ L.plus := by
  refine ⟨L.plus ⊓ Level.neat p, ⟨⟨h.plus.inf (Level.good_neat _),
    L.central_plus.inf (Level.central_neat _)⟩, inf_le_right⟩, inf_le_left⟩

variable {p n}
variable {X : Type*} [MulAction GA X] {x : X}

lemma stable_bot : Stable q ⊥ x := by
  rintro k (rfl : k = _)
  simp

lemma fixed_blank :
    Fixed (blank p L) x ↔ ∀ q ≠ p, Stable q (L q) x := by
  rw [blank, fixed_set_iff, and_iff_right stable_bot]

lemma pool_of_ball (c : Centered x) (h : Stable p (ball p n) x) :
    Stable p (pool p n) x := h.sup (c.stable_center _)

lemma fixed_plug (c : Centered x) :
    Fixed (plug p n L) x ↔ Fixed (blank p L) x ∧ Stable p (ball p n) x := by
  rw [plug, fixed_set_iff, fixed_blank, and_comm]
  exact and_congr_right (fun _ => ⟨fun h => h.mono (ball_le_pool ..), pool_of_ball c⟩)

lemma blank_shift (hx : Fixed (blank p L) x) (g : Gq p) :
    Fixed (blank p L) (hereG p g • x) :=
  fixed_blank.mpr (fun q qp => (fixed_blank.mp hx q qp).away qp g)

lemma blank_local (hx : Fixed (blank p L) x) (k : Kq p) :
    Fixed (blank p L) (hereK p k • x) :=
  blank_shift hx (kin p k)

lemma some_ball [AdSmooth X] (p : Primes) (x : X) (b : ℕ) :
    ∃ n ≥ b, Stable p (ball p n) x := by
  obtain ⟨N, -, hx⟩ := exists_fixed_full x
  exact ⟨_, le_max_left .., (hx p).mono (ball_anti _ (le_max_right ..))⟩

lemma some_plug [AdSmooth X] (hx : Fixed (blank p L) x) (c : Centered x) (b : ℕ) :
    ∃ n ≥ b, Fixed (plug p n L) x := by
  obtain ⟨n, nb, hn⟩ := some_ball p x b
  exact ⟨n, nb, (fixed_plug c).mpr ⟨hx, hn⟩⟩

lemma some_calm [AdSmooth X] (p : Primes) (c : Centered x) :
    ∃ L, Calm p L ∧ Fixed L x := by
  obtain ⟨N,-,hx⟩ := exists_fixed_full x
  obtain ⟨J,hj,e⟩ := exists_calm p (Level.good_full N)
  exact ⟨J,hj,(hx.plus c).mono e⟩

lemma Stock.gk_bound (p : Primes) (h : Stock L) :
    ∃ B : ℕ, B ≠ 0 ∧ (p : ℕ) ∣ B ∧
      (∀ n, Level.full (B * (p : ℕ)^n) ≤ Sys.plug p (n+2) L) ∧
      (∀ q : Primes, ¬ (q : ℕ) ∣ B → L q = ⊤) := by
  obtain ⟨N, hn, le⟩ := h.good.exists_full
  refine ⟨N * p.val^2, mul_ne_zero hn (pow_ne_zero _ p.property.ne_zero),
    dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _, ?_, ?_⟩
  · intro n q
    have nz : N * p.val ^ 2 * p.val ^ n ≠ 0 :=
      mul_ne_zero (mul_ne_zero hn (pow_ne_zero _ p.property.ne_zero)) (pow_ne_zero _ p.property.ne_zero)
    by_cases qp : q = p
    · subst q
      have dv : p.val ^ (n+2) ∣ N * p.val^2 * p.val^n :=
        ⟨N, by rw [pow_add]; ac_rfl⟩
      apply (Level.full_anti nz dv p).trans
      rw [Level.full_prime_power, plug_self]
      exact ball_le_pool ..
    rw [plug_ne _ _ qp]
    exact (Level.full_anti nz (dvd_mul_of_dvd_left (dvd_mul_right ..) _) q).trans (le q)
  · intro q hq
    have nq : ¬ q.val ∣ N := fun d => hq (dvd_mul_of_dvd_left d _)
    exact top_unique ((Level.full_of_not_dvd nq).ge.trans (le q))
end OAI.NumberTheory.RankCircuits.XL.Sys
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.DL.Strings -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset


variable (q : Primes)

abbrev k : Type := ZMod q
abbrev G : Type := GL2 (k q)

def n : ℕ := q.val - 1
def m : ℕ := q.val + 1

scoped instance : NeZero (n q) := ⟨by have := q.property.two_le; unfold n; omega⟩
scoped instance : NeZero (m q) := ⟨by unfold m; omega⟩
scoped instance : Fintype (G q) := Fintype.ofFinite _

theorem n_add : n q + 1 = q.val := by have := q.property.two_le; unfold n; omega
theorem n_add_two : n q + 2 = m q := by unfold m; have := n_add q; omega
theorem cast_n {K} [Ring K] : (n q : K) = q.val - 1 := by
  rw [← n_add q,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
theorem cast_m {K} [Semiring K] : (m q : K) = q.val + 1 := by simp [m]
theorem period : q.val ^ 2 - 1 = n q * m q := by
  unfold m; rw [← n_add q]; apply Nat.sub_eq_of_eq_add; ring



structure Strings where
  a : (k q)ˣ
  B : G q
  split : orderOf a = n q
  nonsplit : orderOf B = n q * m q

theorem card_k : Fintype.card (k q) = q.val := ZMod.card q
theorem card_units : Fintype.card ((k q)ˣ) = n q := by
  rw [Fintype.card_units,card_k]; rfl

abbrev u : G q := upper 1

variable {q}

def Strings.D (S : Strings q) : G q := diagA S.a

theorem unit_pow (x : (k q)ˣ) : x ^ n q = 1 := by
  rw [← card_units]; exact pow_card_eq_one

theorem Strings.D_pow (S : Strings q) : S.D ^ n q = 1 := by
  rw [D,← map_pow,unit_pow,map_one]

theorem upper_pow (x : k q) (i : ℕ) : upper x ^ i = upper (i * x) := by
  induction i with
  | zero => simp
  | succ _ ih => rw [pow_succ,ih,← upper_add,Nat.cast_succ,add_mul,one_mul]

theorem diag_upper (y : (k q)ˣ) (x : k q) :
    diagA y * upper x = upper ((y : k q) * x) * diagA y := by
  apply GL2.ext <;> simp

theorem u_power (x : k q) : ∃ i : ℕ, u q ^ i = upper x :=
  ⟨x.val,by simp [u,upper_pow]⟩

theorem u_conj {x : k q} (h : x ≠ 0) : IsConj (upper x) (u q) := by
  refine (isConj_iff.mpr ⟨diagA (Units.mk0 x h),?_⟩).symm
  simp [u,diag_upper]

theorem upper_diag {X : G q} (h : X.c = 0) : X.a ≠ 0 ∧ X.d ≠ 0 := by
  simpa [h] using X.unit.ne_zero

theorem big {X : G q} (h : orderOf X = n q * m q) : X.c ≠ 0 := by
  intro z
  have vals (i : ℕ) : (X ^ i).a = X.a ^ i ∧ (X ^ i).c = 0 ∧ (X ^ i).d = X.d ^ i := by
    induction i with
    | zero => simp
    | succ _ ih => simp [pow_succ,z,ih.1,ih.2.1,ih.2.2]
  have e (y : k q) (nz : y ≠ 0) : y ^ n q = 1 :=
    congrArg Units.val (unit_pow (Units.mk0 _ nz))
  have f : X ^ n q = upper (X ^ n q).b := by
    obtain ⟨ha,hc,hd⟩ := vals (n q)
    obtain ⟨a,d⟩ := upper_diag z
    apply GL2.ext
    · exact ha.trans (e _ a)
    · rfl
    · exact hc
    · exact hd.trans (e _ d)
  have dv : n q * m q ∣ n q * q.val := by
    rw [← h,orderOf_dvd_iff_pow_eq_one,pow_mul,f,upper_pow]
    simp [k]
  have lt := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self q.val) (NeZero.pos (n q))
  exact Nat.not_le_of_gt lt (Nat.le_of_dvd (Nat.mul_pos (NeZero.pos _) q.property.pos) dv)


def act (X : G q) : Module.End (k q) (k q × k q) where
  toFun v := (X.a * v.1 + X.b * v.2, X.c * v.1 + X.d * v.2)
  map_add' := by intros; ext <;> simp <;> ring
  map_smul' := by intros; ext <;> simp <;> ring

theorem act_mul (X Y : G q) (v) :
    act (X * Y) v = act X (act Y v) := by
  ext <;> simp [act] <;> ring

theorem basis {v : k q × k q} (hv : v ≠ 0) :
    ∃ X : G q, act X (1,0) = v := by
  obtain ⟨x,y⟩ := v
  by_cases h : x = 0
  · subst x
    have nz : y ≠ 0 := fun z => hv (by cases z; rfl)
    exact ⟨⟨0, -1, y, 0, by simpa⟩,by simp [act]⟩
  · exact ⟨⟨x, 0, y, 1, by simpa⟩,by simp [act]⟩

namespace Strings

variable (S : Strings q) {X Y : G q}

theorem central_eq (hx : Commute S.B X) (hy : Commute S.B Y)
    {v : k q × k q} (hv : v ≠ 0) (e : act X v = act Y v) : X = Y := by
  have e' : act X (act S.B v) = act Y (act S.B v) := by
    rw [← act_mul,← act_mul, ← hx.eq,← hy.eq,act_mul,act_mul,e]
  obtain ⟨M,rfl⟩ := basis hv
  let Z := M⁻¹ * S.B * M
  have inter : M * Z = S.B * M := by simp [Z,mul_assoc]
  have nz : Z.c ≠ 0 :=
    big ((SemiconjBy.orderOf_eq _ inter).trans S.nonsplit)
  rw [← act_mul,← act_mul] at e
  rw [← act_mul S.B,← inter,act_mul M,← act_mul X,← act_mul Y] at e'
  apply mul_right_cancel (b := M)
  generalize X * M = A, Y * M = B at *
  simp [act] at e
  simp [act,e.1,e.2,nz] at e'
  exact GL2.ext e.1 e'.1 e.2 e'.2

theorem upper_central (hx : Commute S.B X) (z : X.c = 0) : ∃ t, X = scalar t := by
  refine ⟨Units.mk0 X.a (upper_diag z).1,
    S.central_eq hx (scalar_commute ..).symm (v := (1,0)) (by simp) ?_⟩
  simp [act,z]

theorem scalar_index {i : ℕ} {t} (e : S.B ^ i = scalar t) : m q ∣ i := by
  have h : n q * m q ∣ n q * i := by
    rw [← S.nonsplit, orderOf_dvd_iff_pow_eq_one,mul_comm,pow_mul,e,
      ← map_pow,unit_pow,map_one]
  exact (Nat.mul_dvd_mul_iff_left (NeZero.pos _)).mp h

def twist (i : ℕ) (s : (k q)ˣ) : G q := S.B ^ i * scalar s

theorem twist_comm (i s) : Commute S.B (S.twist i s) :=
  ((Commute.refl _).pow_right _).mul_right (scalar_commute ..).symm

theorem twist_index {i j : ℕ} (hi : i < m q) (hj : j < m q) {s t}
    (e : S.twist i s = S.twist j t) : i = j ∧ s = t := by
  wlog h : i ≤ j generalizing i j s t
  · obtain ⟨rfl,rfl⟩ := this hj hi e.symm (by omega)
    exact ⟨rfl,rfl⟩
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold twist at e
  rw [pow_add,mul_assoc,mul_right_inj] at e
  have div : m q ∣ r := by
    apply S.scalar_index (t := s * t⁻¹)
    rw [map_mul,map_inv,e,mul_inv_cancel_right]
  have : r = 0 := by
    by_contra ne
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero ne) div
    omega
  subst r
  rw [pow_zero,one_mul] at e
  exact ⟨rfl, Units.ext (congrArg GL2.a e)⟩

theorem central_form (hx : Commute S.B X) :
    ∃ i < m q, ∃ s, X = S.twist i s := by
  let col (Y : G q) : {v : k q × k q // v ≠ 0} :=
    ⟨act Y (1,0), by
      intro h
      have g := congrArg (act Y⁻¹) h
      rw [map_zero,← act_mul,inv_mul_cancel] at g
      simp [act] at g⟩
  have inj {X Y} (u : Commute S.B X) (v : Commute S.B Y)
      (e : col X = col Y) : X = Y :=
    S.central_eq u v (v := (1,0)) (by simp) (congrArg Subtype.val e)
  have b : Function.Bijective (fun z : Fin (m q) × (k q)ˣ => col (S.twist z.1 z.2)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro ⟨⟨i,hi⟩,s⟩ ⟨⟨j,hj⟩,t⟩ e
      obtain ⟨rfl,rfl⟩ := S.twist_index hi hj
        (inj (S.twist_comm i s) (S.twist_comm j t) e)
      rfl
    · rw [Fintype.card_subtype_compl (· = 0), Fintype.card_prod,Fintype.card_fin,
        card_units,Fintype.card_prod,card_k,mul_comm,← sq,← period]
      simp
  obtain ⟨⟨i,s⟩,e⟩ := b.2 (col X)
  exact ⟨i,i.isLt,s,inj hx (S.twist_comm ..) e.symm⟩

theorem B_pow : ∃ t, S.B ^ m q = scalar t := by
  obtain ⟨i,hi,t,e⟩ := S.central_form ((Commute.refl S.B).pow_right (m q))
  have f : S.B ^ (m q - i) = scalar t := by
    apply mul_left_cancel (a := S.B ^ i)
    rw [← pow_add,Nat.add_sub_cancel' hi.le]
    exact e
  have g := Nat.le_of_dvd (Nat.sub_pos_of_lt hi) (S.scalar_index f)
  exact ⟨t, by rwa [← (show m q - i = m q by omega)]⟩

theorem B_big {i} (pos : 0 < i) (l : i < m q) : (S.B ^ i).c ≠ 0 := by
  intro z
  obtain ⟨t,e⟩ := S.upper_central ((Commute.refl _).pow_right _) z
  exact Nat.not_le_of_gt l (Nat.le_of_dvd pos (S.scalar_index e))

theorem a_bij : Function.Bijective (fun i : Fin (n q) => S.a ^ i.val) := by
  rw [Fintype.bijective_iff_injective_and_card,card_units,Fintype.card_fin]
  exact ⟨fun i j e => Fin.ext (pow_injOn_Iio_orderOf (by rw [S.split]; exact i.isLt)
    (by rw [S.split]; exact j.isLt) e),rfl⟩

end Strings
end OAI.NumberTheory.RankCircuits.XL.DL
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.DL.Labels -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset


variable {q : Primes}

abbrev Key (q : Primes) := k q × (k q)ˣ

def key (X : G q) : Key q := (X.a + X.d, det X)


def Root (l : Key q) (X : G q) : Prop :=
  ∀ v, act X (act X v) + act (scalar l.2) v = l.1 • act X v

theorem root_key (X : G q) : Root (key X) X := by
  intro v; ext <;> simp [act,key,val_det] <;> ring

theorem scalar_root {X : G q} (z : X.c = 0) (s : (k q)ˣ) (e : X.d = s) :
    Root (key X) (scalar s) := by
  intro v
  ext <;> simp [act,key,val_det,z,e] <;> ring

namespace Strings

variable (S : Strings q)


theorem root_pair {l : Key q} {X Y : G q}
    (hx : Commute S.B X) (hy : Commute S.B Y) (c : Commute X Y)
    (x : Root l X) (y : Root l Y) (h : X ≠ Y) :
    X * Y = scalar l.2 := by
  have sum v : act X v + act Y v = l.1 • v := by
    by_contra ne
    apply h
    apply S.central_eq hx hy (sub_ne_zero.mpr ne)
    simp only [map_sub,map_add,map_smul]
    rw [← x v,← y v,← act_mul X Y,c.eq,act_mul]
    abel
  refine S.central_eq (hx.mul_right hy) (scalar_commute ..).symm
    (v := (1,0)) (by simp) ?_
  rw [act_mul]
  generalize ((1,0) : k q × k q) = v
  have k := congrArg (act X) (sum v)
  rw [map_add,map_smul,← x v] at k
  exact add_left_cancel k

end Strings

abbrev Tag (q : Primes) :=
  (Fin (n q) ⊕ Fin (m q)) × (k q)ˣ

namespace Strings

variable (S : Strings q)

def label : Tag q → Key q
  | (.inl i,s) => key (S.D ^ i.val * scalar s)
  | (.inr i,s) => key (S.twist i.val s)


def seed : Tag q → G q
  | (.inl _,s) => scalar s
  | (.inr i,s) => S.twist i.val s

theorem seed_root (x) : Root (S.label x) (S.seed x) := by
  rcases x with (⟨i|i,s⟩)
  · apply scalar_root <;> simp [D,← map_pow]
  · exact root_key _

theorem seed_comm (x) : Commute S.B (S.seed x) := by
  rcases x with (⟨i|i,s⟩)
  · exact (scalar_commute ..).symm
  · exact S.twist_comm ..

theorem seed_both (x y) : Commute (S.seed x) (S.seed y) := by
  rcases x with (⟨i|i,s⟩)
  · exact scalar_commute ..
  · exact ((S.seed_comm y).pow_left _).mul_left (scalar_commute ..)

theorem det_split (i s) : (S.label (.inl i,s)).2 = S.a ^ i.val * s ^ 2 := by
  simp [label,key,D]

theorem seed_inj {x y}
    (side : x.1.isLeft = y.1.isLeft)
    (det_e : (S.label x).2 = (S.label y).2) (e : S.seed x = S.seed y) : x = y := by
  rcases x with (⟨i|i,s⟩) <;> rcases y with (⟨j|j,t⟩)
  · have : s = t := Units.ext (congrArg GL2.a e)
    subst t
    rw [det_split,det_split] at det_e
    have : i = j := S.a_bij.1 (mul_right_cancel det_e)
    cases this; rfl
  · cases side
  · cases side
  · obtain ⟨u,rfl⟩ := S.twist_index i.isLt j.isLt e
    cases Fin.ext u; rfl

theorem seed_pair {x y} (h : S.label x = S.label y) (ne : x ≠ y) :
    S.seed x * S.seed y = scalar (S.label x).2 := by
  by_cases e : S.seed x = S.seed y
  · have k : x.1.isLeft ≠ y.1.isLeft :=
      fun g => ne (S.seed_inj g (congrArg Prod.snd h) e)
    rcases x with (⟨i|i,s⟩) <;> rcases y with (⟨j|j,t⟩)
    · exact False.elim (k rfl)
    · rw [h]
      change _ = scalar (det (S.seed (.inr j,t)))
      rw [← e]; simp [seed,pow_two]
    · change _ = scalar (det (S.seed (.inr i,s)))
      rw [e]; simp [seed,pow_two]
    · exact False.elim (k rfl)
  · exact S.root_pair (S.seed_comm x) (S.seed_comm y)
      (S.seed_both x y) (S.seed_root _) (h ▸ S.seed_root _) e

theorem labels_count (l : Key q) :
    Finset.card {x | S.label x = l} = 2 := by
  have bound l : #{x | S.label x = l} ≤ 2 := by
    have diff {x y z} (ex : S.label x = l) (ey : S.label y = l) (ez : S.label z = l)
        (a : x ≠ y) (b : x ≠ z) (c : y ≠ z) : y.1.isLeft ≠ z.1.isLeft := by
      intro side
      apply c
      apply S.seed_inj side (by rw [ey,ez])
      exact mul_left_cancel ((S.seed_pair (ex.trans ey.symm) a).trans
        (S.seed_pair (ex.trans ez.symm) b).symm)
    by_contra! h
    rw [two_lt_card_iff] at h
    simp only [mem_filter, mem_univ,true_and] at h
    obtain ⟨x,y,z,hx,hy,hz,a,b,c⟩ := h
    have k := diff hx hy hz a b c
    have i := diff hy hx hz a.symm c b
    have j := diff hz hx hy b.symm c.symm a
    revert k i j; generalize x.1.isLeft = u, y.1.isLeft = v, z.1.isLeft = w
    cases u <;> cases v <;> cases w <;> simp
  refine (sum_eq_sum_iff_of_le (s := univ) (fun l _ => bound l)).mp ?_ l (mem_univ _)
  rw [sum_card_fiberwise_eq_card_filter]
  simp only [mem_univ,filter_true,card_univ,Tag,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,
    card_units,sum_const,smul_eq_mul,Key,card_k]
  rw [← n_add_two,← n_add]; ring

theorem has_label (l) : ∃ x, S.label x = l := by
  have h := card_pos.mp (show 0 < #{x | S.label x = l} by rw [S.labels_count]; decide)
  obtain ⟨x,h⟩ := h
  exact ⟨x,(mem_filter.mp h).2⟩

theorem sum_label {R : Type} [CommSemiring R] (f : Key q → R) :
    ∑ x, f (S.label x) = 2 * ∑ l, f l := by
  rw [← sum_fiberwise _ S.label, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  calc
    _ = ∑ _x ∈ {x | S.label x = l}, f l :=
      sum_congr rfl fun _ h => by rw [(mem_filter.mp h).2]
    _ = _ := by rw [sum_const,S.labels_count,nsmul_eq_mul,Nat.cast_ofNat]

theorem det_twist (y : (k q)ˣ) :
    ∃ (i : ℕ) (s : (k q)ˣ), y = det S.B ^ i * s ^ 2 := by
  by_contra! h
  have many : Function.Surjective (fun s : (k q)ˣ => ((y * s⁻¹ : (k q)ˣ) : k q) + s) := by
    intro t
    obtain ⟨⟨i|i,s⟩,e⟩ := S.has_label (t,y)
    · refine ⟨s,?_⟩
      have d := congrArg Prod.snd e
      rw [S.det_split] at d
      have u : y * s⁻¹ = S.a ^ i.val * s := by
        change _ = y at d
        rw [← d,pow_two,mul_assoc,mul_inv_cancel_right]
      dsimp only
      rw [u]
      simpa [label,D,← map_pow,key] using congrArg Prod.fst e
    · exact False.elim (h i.val s (by
        simpa [label,key,twist] using congrArg Prod.snd e.symm))
  have := Fintype.card_le_of_surjective _ many
  rw [card_k,card_units,← n_add] at this
  omega

end Strings
end OAI.NumberTheory.RankCircuits.XL.DL
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.DL.Cells -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset


variable {q : Primes}

def Scalar (X : G q) : Prop := ∃ s, X = scalar s

variable {X Y : G q}

theorem not_scalar (h : X.c ≠ 0) : ¬ Scalar X := by
  rintro ⟨s,rfl⟩
  exact h rfl

def companion (l : Key q) : G q :=
  ⟨0,-(l.2 : k q),1,l.1,by simp⟩

theorem companion_conj (h : ¬ Scalar X) : IsConj (companion (key X)) X := by
  have found : ∃ r s, r * (X.c * r + X.d * s) - (X.a * r + X.b * s) * s ≠ 0 := by
    by_contra! k
    have hc : X.c = 0 := by simpa using k 1 0
    have hb : X.b = 0 := by simpa using k 0 1
    have e : X.d = X.a := by simpa [hc,hb,sub_eq_zero] using k 1 1
    exact h ⟨Units.mk0 X.a (upper_diag hc).1,by apply GL2.ext <;> simp [hb,hc,e]⟩
  obtain ⟨r,s,w⟩ := found
  refine isConj_iff.mpr ⟨⟨r,_,s,_,isUnit_iff_ne_zero.mpr w⟩,?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  apply GL2.ext <;> simp [companion,key,val_det] <;> ring

theorem same_conj (x : ¬ Scalar X) (y : ¬ Scalar Y) (e : key X = key Y) : IsConj X Y := by
  apply (companion_conj x).symm.trans
  rw [e]
  exact companion_conj y

theorem adj_conj (X : G q) : IsConj (X⁻¹ * scalar (det X)) X := by
  by_cases h : Scalar X
  · obtain ⟨s,rfl⟩ := h
    rw [det_scalar,pow_two,map_mul,inv_mul_cancel_left]
  · apply same_conj _ h
    · apply Prod.ext
      · change (_ * _ : G q).a + _ = _
        rw [mul_a,mul_d,inv_a,inv_d]
        rw [scalar_a,scalar_b,scalar_c,scalar_d,mul_zero,mul_zero,add_zero,zero_add]
        rw [mul_right_comm _ X.d,mul_right_comm _ X.a,Units.inv_mul,one_mul,one_mul,add_comm]; rfl
      · simp [key,pow_two]
    · rintro ⟨s,e⟩
      apply h
      refine ⟨det X * s⁻¹,?_⟩
      rw [map_mul,map_inv,← e,mul_inv_rev,inv_inv,mul_inv_cancel_left]

namespace Strings

variable (S : Strings q)


abbrev Big (q : Primes) := Key q × (k q)ˣ × k q

abbrev Little (q : Primes) := Fin (n q) × (k q)ˣ × k q

def below (l : Key q) (c : (k q)ˣ) (a : k q) : G q :=
  ⟨a,(a * (l.1-a) - l.2) / c,c,l.1-a,by
    rw [div_mul_cancel₀ _ c.ne_zero,sub_sub_cancel]
    exact l.2.isUnit⟩

def above (i : ℕ) (s : (k q)ˣ) (x : k q) : G q :=
  S.D ^ i * upper x * scalar s

def cover : Big q ⊕ Little q → G q
  | .inl (l,c,a) => below l c a
  | .inr (i,s,x) => S.above i.val s x

theorem below_key (l : Key q) (c a) : key (below l c a) = l := by
  ext
  · simp [key,below]
  · simp [key,below,val_det]

theorem below_c (l : Key q) (c a) : (below l c a).c ≠ 0 := c.ne_zero

theorem above_c (i s x) : (S.above i s x).c = 0 := by
  simp [above,D,← map_pow]

theorem cover_bij : Function.Bijective S.cover := by
  constructor
  · rintro (⟨l,c,a⟩|⟨i,s,x⟩) (⟨l',c',a'⟩|⟨i',s',x'⟩) e <;> simp only [cover] at e
    · have e' := congrArg key e
      rw [below_key,below_key] at e'
      rw [e', show c = c' from Units.ext (congrArg GL2.c e), show a = a' from congrArg GL2.a e]
    · exact False.elim (below_c l c a (by rw [e,S.above_c]))
    · exact False.elim (below_c l' c' a' (by rw [← e,S.above_c]))
    · simp [above,D,← map_pow,GL2.ext_iff] at e
      cases Units.ext e.2.2
      have g : i = i' := by
        apply S.a_bij.1
        exact Units.ext (mul_right_cancel₀ s.ne_zero e.1)
      cases g
      have u := e.2.1
      simpa [pow_ne_zero] using u
  · intro X
    by_cases z : X.c = 0
    · let a := Units.mk0 _ (upper_diag z).1
      let s := Units.mk0 _ (upper_diag z).2
      obtain ⟨i,h⟩ := S.a_bij.2 (a * s⁻¹)
      dsimp only at h
      refine ⟨.inr (i,s,X.b / X.a), ?_⟩
      rw [cover,above,D,← map_pow,h]
      obtain ⟨ha,hd⟩ := upper_diag z
      apply GL2.ext <;> simp [a,s,z,-map_mul,-map_inv] <;> try field_simp
    · refine ⟨.inl (key X,Units.mk0 _ z,X.a),?_⟩
      apply GL2.ext <;> simp [cover,key,below,val_det,z]

theorem above_key (i : Fin (n q)) (s x) :
    key (S.above i.val s x) = S.label (.inl i,s) := by
  simp [key,label,above,D,← map_pow]

theorem above_mover (i : Fin (n q)) (s x)
    (h : i ≠ 0 ∨ x ≠ 0) : ¬ Scalar (S.above i.val s x) := by
  rintro ⟨t,e⟩
  have e' := congrArg GL2.d e
  have : s = t := Units.ext (by simpa [above,D,← map_pow] using e')
  subst t
  rw [above,mul_eq_right] at e
  have hi : i = 0 := S.a_bij.1 (Units.ext (by
    simpa [D,← map_pow] using congrArg GL2.a e))
  subst i
  have hx : x = 0 := by simpa using congrArg GL2.b e
  simp [hx] at h

theorem D_upper {i : Fin (n q)} (hi : i ≠ 0) (x : k q) :
    IsConj (S.D ^ i.val * upper x) (S.D ^ i.val) := by
  have h := same_conj (S.above_mover i 1 x (.inl hi))
    (S.above_mover i 1 0 (.inl hi)) (by rw [S.above_key,S.above_key])
  rw [above,above,upper_zero,map_one,mul_one,mul_one,mul_one] at h
  exact h

open Classical in

def tempered {r} [NeZero r] (X : G q) (i : Fin r) : G q :=
  if i = 0 then u q else X ^ i.val

theorem tag_D (i : Fin (n q)) (s) :
    IsConj (companion (S.label (.inl i,s))) (tempered S.D i * scalar s) := by
  unfold tempered
  split
  · next e =>
    subst i
    have h := companion_conj (S.above_mover 0 s 1 (.inr one_ne_zero))
    rw [S.above_key,above,Fin.val_zero,pow_zero,one_mul] at h
    exact h
  · next e =>
    have h := companion_conj (S.above_mover i s 0 (.inl e))
    rw [S.above_key,above,upper_zero,mul_one] at h
    exact h

theorem tag_B (i : Fin (m q)) (s) :
    IsConj (companion (S.label (.inr i,s))) (tempered S.B i * scalar s) := by
  unfold tempered
  split
  · next e =>
    subst i
    have h := S.tag_D 0 s
    rw [label,Fin.val_zero,pow_zero,tempered,ite_eq_left rfl] at h
    rw [label,twist,Fin.val_zero,pow_zero]
    exact h
  · next e =>
    exact companion_conj (not_scalar (by
      have h := S.B_big (Fin.pos_of_ne_zero e) i.isLt
      simp [twist,h]))

end Strings
end OAI.NumberTheory.RankCircuits.XL.DL
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.DL.Whistle -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset


variable {q : Primes}


def bite {A : Type*} [AddCommGroup A] (f : G q → A) : A :=
  ∑ t : (k q)ˣ, (f (diagA t) - f (diagA t * u q))

theorem map_bite {A C : Type*} [AddCommGroup A] [AddCommGroup C]
    {F : Type*} [FunLike F A C] [AddMonoidHomClass F A C]
    (L : F) (f : G q → A) :
    L (bite f) = bite (fun g => L (f g)) := by simp [bite]

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]

def whistle (r : Representation R (G q) V) : End R V := bite (fun g => r g)

def upSum (r : Representation R (G q) V) : End R V :=
  ∑ x : k q, r (upper x)

variable (r : Representation R (G q) V)

theorem whistle_apply (x : V) : whistle r x = bite (fun g => r g x) := by
  simp [whistle,bite,LinearMap.sum_apply]


theorem upper_upSum (x) : r (upper x) * upSum r = upSum r := by
  simp_rw [upSum, mul_sum, ← map_mul, ← upper_add]
  exact Equiv.sum_comp (Equiv.addLeft x) (fun z => r (upper z))

theorem upSum_upper (x) : upSum r * r (upper x) = upSum r := by
  simp_rw [upSum, sum_mul, ← map_mul, ← upper_add]
  exact Equiv.sum_comp (Equiv.addRight x) (fun z => r (upper z))

theorem diag_upSum (t) : Commute (r (diagA t)) (upSum r) := by
  simp_rw [Commute,SemiconjBy,upSum,mul_sum, sum_mul, ← map_mul, diag_upper]
  exact Equiv.sum_comp (t.mulLeft) (fun x => r (upper x * diagA t))

theorem whistle_expand :
    whistle r = ∑ t : (k q)ˣ, (r (diagA t) - r (upper t) * r (diagA t)) := by
  simp_rw [whistle,bite,u,diag_upper,mul_one,map_mul]

theorem diag_whistle (t) : r (diagA t) * whistle r = whistle r := by
  simp_rw [whistle,bite,mul_sum,mul_sub, ← map_mul, ← mul_assoc, ← map_mul]
  exact Equiv.sum_comp (Equiv.mulLeft t) (fun x => r (diagA x) - r (diagA x * u q))

theorem upSum_whistle : upSum r * whistle r = 0 := by
  simp [whistle_expand,mul_sum,mul_sub, ← mul_assoc,upSum_upper]

private theorem sum_units {A : Type*} [AddCommMonoid A] (f : k q → A) (h : f 0 = 0) :
    ∑ t : (k q)ˣ, f t = ∑ t, f t := by
  calc
    _ = ∑ t ∈ univ.image (Units.val : (k q)ˣ → k q), f t :=
      (sum_image (fun _ _ _ _ e => Units.ext e)).symm
    _ = _ := by
      apply sum_subset (subset_univ _)
      intro x _ z
      by_cases k : x = 0
      · rw [k,h]
      · exact False.elim (z (mem_image.mpr ⟨Units.mk0 x k,mem_univ _,rfl⟩))

theorem whistle_sq : whistle r * whistle r = (q.val : R) • whistle r := by
  nth_rw 1 [whistle_expand]
  simp_rw [sum_mul, sub_mul,mul_assoc,diag_whistle]
  rw [sum_units (fun x => whistle r - r (upper x) * whistle r) (by simp),sum_sub_distrib,
    sum_const, ← sum_mul, ← upSum, upSum_whistle, sub_zero, card_univ, card_k,
    Nat.cast_smul_eq_nsmul]

theorem whistle_detect :
    ∑ x : k q, r (upper (-x)) * (whistle r * r (upper x)) =
    (q.val : R) • (1 - r (u q)) := by
  rw [whistle_expand]
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  have e (t : (k q)ˣ) (x : k q) :
      r (upper (-x)) * ((r (diagA t) - r (upper t) * r (diagA t)) * r (upper x)) =
      (1 - r (upper t)) * (r (upper ((t-1)*x)) * r (diagA t)) := by
    simp_rw [sub_mul,mul_sub,one_mul]
    simp_rw [← map_mul,mul_assoc,diag_upper]
    simp only [← mul_assoc,← upper_add]; ring_nf
  simp_rw [e,← mul_sum,← sum_mul]
  rw [sum_eq_single_of_mem 1 (mem_univ _)]
  · simp only [Units.val_one, sub_self,zero_mul,upper_zero,map_one,sum_const,card_univ,card_k]
    rw [mul_one,← Nat.cast_smul_eq_nsmul R,mul_smul_comm,mul_one]
  · intro t _ ne
    have g : (t : k q) - 1 ≠ 0 := sub_ne_zero.mpr (fun h => ne (Units.ext h))
    have k : (∑ x : k q, r (upper ((t-1)*x))) = upSum r :=
      Equiv.sum_comp (Units.mk0 _ g).mulLeft (fun x => r (upper x))
    rw [k,← mul_assoc,sub_mul,one_mul,upper_upSum,sub_self,zero_mul]

def Flat (r : Representation R (G q) V) (x : V) : Prop :=
  ∀ g, det g = 1 → r g x = x

theorem Flat.act {r : Representation R (G q) V} {x} (h : Flat r x) (k) :
    Flat r (r k x) := by
  intro g e
  have u : det (k⁻¹ * (g * k)) = 1 := by simp [e]
  nth_rw 2 [← h _ u]
  rw [← End.mul_apply,← map_mul,← End.mul_apply,← map_mul,mul_inv_cancel_left]

theorem flat_if (x) (up : ∀ s, r (upper s) x = x) (lo : ∀ s, r (lower s) x = x) :
    Flat r x := by
  have good (g : G q) (d : det g = 1) (nz : g.c ≠ 0) : r g x = x := by
    have factor : g = upper ((g.a - 1) / g.c) * lower g.c * upper ((g.d - 1)/g.c) := by
      have e : g.a * g.d - g.b * g.c = 1 := congrArg Units.val d
      apply GL2.ext <;> simp <;> field_simp
      · ring
      · linear_combination -e
      · ring
    rw [factor]
    simp [up,lo]
  intro g d
  by_cases z : g.c = 0
  · have e := good (g * lower 1) (by simp [d]) (by simpa [z] using (upper_diag z).2)
    rwa [map_mul,End.mul_apply,lo] at e
  · exact good g d z

theorem flat_normal (x)
    (h : ∀ g, r (u q) (r g x) = r g x) : Flat r x := by
  have fixed (s) (g) : r (upper s) (r g x) = r g x := by
    obtain ⟨i,e⟩ := u_power s
    rw [← e,map_pow]
    clear e
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ,End.mul_apply,h,ih]
  refine flat_if r x (fun s => by simpa using fixed s 1) ?_
  intro s
  have w : lower s = turn⁻¹ * (upper (-s) * turn) := by
    rw [eq_inv_mul_iff_mul_eq]; apply GL2.ext <;> simp
  rw [w,map_mul,map_mul,End.mul_apply,End.mul_apply,fixed,
    ← End.mul_apply,← map_mul,inv_mul_cancel,map_one]; rfl

theorem flat_of_silent (hq : IsUnit (q.val : R)) {x}
    (h : ∀ g, whistle r (r g x) = 0) : Flat r x := by
  refine flat_normal r x fun g => ?_
  have k := DFunLike.congr_fun (whistle_detect r).symm (r g x)
  rw [LinearMap.smul_apply, LinearMap.sum_apply,sum_eq_zero] at k
  · exact (sub_eq_zero.mp ((hq.smul_eq_zero).mp k)).symm
  · intro t _
    rw [End.mul_apply,End.mul_apply,← End.mul_apply (r (upper t)),← map_mul,h,map_zero]

end OAI.NumberTheory.RankCircuits.XL.DL
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.DL.Spin -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Polynomial Finset

variable {K : Type} [Field K] {n : ℕ}

def circle (K : Type) [Field K] (n : ℕ) : Finset K :=
  nthRootsFinset n 1

variable [NeZero n] {a : K}

@[simp] theorem mem_circle : a ∈ circle K n ↔ a ^ n = 1 :=
  mem_nthRootsFinset (NeZero.pos _) _

theorem circle_inv (h : a ∈ circle K n) : a⁻¹ ∈ circle K n := by
  rw [mem_circle] at *
  rw [inv_pow,h,inv_one]

omit [NeZero n] in
theorem circle_ne (h : a ∈ circle K n) : a ≠ 0 :=
  ne_zero_of_mem_nthRootsFinset one_ne_zero h

theorem sum_circle_inv {R : Type} [AddCommMonoid R] (f : K → R) :
    ∑ a ∈ circle K n, f a⁻¹ = ∑ a ∈ circle K n, f a :=
  sum_nbij' Inv.inv Inv.inv (fun _ => circle_inv) (fun _ => circle_inv)
    (fun a _ => inv_inv a) (fun a _ => inv_inv a) (fun _ _ => rfl)

section
variable (K) [CharZero K] [IsAlgClosed K] (n)

@[simp] theorem card_circle : #(circle K n) = n := by
  classical
  rw [circle,nthRootsFinset_def,nthRoots,Multiset.toFinset_card_of_nodup,
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots]
  · rw [natDegree_X_pow_sub_C]
  · exact nodup_roots (separable_X_pow_sub_C 1 (NeZero.ne _) one_ne_zero)

theorem sum_circle_pow (i : ℕ) :
    ∑ a ∈ circle K n, a ^ i = if n ∣ i then (n : K) else 0 := by
  split
  · next h =>
    obtain ⟨k,rfl⟩ := h
    calc
      _ = ∑ _a ∈ circle K n, (1 : K) := sum_congr rfl fun a ha => by
        rw [pow_mul,mem_circle.mp ha,one_pow]
      _ = _ := by simp
  next h =>
    have : NeZero (i % n) := ⟨mt Nat.dvd_of_mod_eq_zero h⟩
    have ex : ¬ circle K n ⊆ circle K (i % n) := by
      intro sub
      have := card_le_card sub
      rw [card_circle, card_circle] at this
      exact Nat.not_le_of_gt (Nat.mod_lt _ (NeZero.pos _)) this
    obtain ⟨b,hb,k⟩ := not_subset.mp ex
    have nil : b ^ i ≠ 1 := by
      rw [← Nat.mod_add_div i n,pow_add,pow_mul,mem_circle.mp hb,one_pow,mul_one]
      exact mt mem_circle.mpr k
    apply eq_zero_of_mul_eq_self_left nil
    rw [mul_sum]
    apply sum_nbij' (b * ·) (b⁻¹ * ·)
    · intro a ha; rw [mem_circle,mul_pow,mem_circle.mp hb,mem_circle.mp ha,mul_one]
    · intro a ha; rw [mem_circle,mul_pow,mem_circle.mp (circle_inv hb),mem_circle.mp ha,mul_one]
    · exact fun a _ => inv_mul_cancel_left₀ (circle_ne hb) a
    · exact fun a _ => mul_inv_cancel_left₀ (circle_ne hb) a
    · exact fun _ _ => (mul_pow ..).symm

end

variable {V : Type} [AddCommGroup V] [Module K V]


def ringSum (T : End K V) (n : ℕ) (z : K) : End K V :=
  ∑ i ∈ range n, z ^ i • T ^ i

omit [NeZero n] in
theorem mul_ringSum {T : End K V} (h : T ^ n = 1) (z : K) :
    (1 - z • T) * ringSum T n z = (1 - z ^ n) • 1 := by
  have hsp : ∀ k : ℕ, (z • T) ^ k = z ^ k • T ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih, smul_mul_smul_comm]
  simp_rw [ringSum, ← hsp]
  rw [mul_neg_geom_sum, hsp, h, sub_smul, one_smul]


def spin (T : End K V) (n : ℕ) (a : K) : End K V :=
  (n:K)⁻¹ • ringSum T n a⁻¹

variable {T : End K V}

theorem mul_spin (h : T ^ n = 1) (ha : a ∈ circle K n) :
    T * spin T n a = a • spin T n a := by
  have e := mul_ringSum h a⁻¹
  rw [mem_circle.mp (circle_inv ha),sub_self,zero_smul,sub_mul,one_mul,smul_mul_assoc,
    sub_eq_zero,eq_comm,inv_smul_eq_iff₀ (circle_ne ha)] at e
  rw [spin,mul_smul_comm,e,smul_comm]

theorem pow_mul_spin (h : T ^ n = 1) (ha : a ∈ circle K n) (i : ℕ) :
    T ^ i * spin T n a = a ^ i • spin T n a := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ,pow_succ',mul_assoc,mul_spin h ha,mul_smul_comm,ih,smul_smul]

theorem spin_fix [CharZero K] (nz : a ≠ 0) {x : V} (tx : T x = a • x) :
    spin T n a x = x := by
  have g i : (T ^ i) x = a ^ i • x := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ,pow_succ',End.mul_apply,tx,map_smul,ih,smul_smul]
  simp [spin,ringSum,LinearMap.sum_apply,g,smul_smul, nz,
    ← Nat.cast_smul_eq_nsmul K,NeZero.ne n]

theorem spin_idem [CharZero K] (h : T ^ n = 1) (ha : a ∈ circle K n) :
    spin T n a * spin T n a = spin T n a := by
  ext x
  exact spin_fix (circle_ne ha) (DFunLike.congr_fun (mul_spin h ha) x)

theorem sum_spin (T : End K V) (n : ℕ) [NeZero n] [CharZero K] [IsAlgClosed K] :
    ∑ a ∈ circle K n, spin T n a = 1 := by
  rw [← sum_circle_inv (spin T n)]
  simp_rw [spin, ringSum, inv_inv]
  rw [← smul_sum,sum_comm]
  simp_rw [← sum_smul,sum_circle_pow]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (NeZero.pos n))]
  · simp [smul_smul,NeZero.ne n]
  · intro i hi k
    rw [ite_eq_right,zero_smul]
    exact fun d => Nat.not_le_of_gt (mem_range.mp hi)
      (Nat.le_of_dvd (Nat.pos_of_ne_zero k) d)

theorem expand_T [CharZero K] [IsAlgClosed K] (h : T ^ n = 1) (i : ℕ) :
    T ^ i = ∑ a ∈ circle K n, a ^ i • spin T n a := by
  nth_rw 1 [← mul_one (T ^ i)]
  rw [← sum_spin T n,mul_sum]
  exact sum_congr rfl fun _ ha => pow_mul_spin h ha i

open LinearMap

variable [FiniteDimensional K V]

theorem trace_idem (e : T * T = T) : (LinearMap.trace K V) T = finrank K (LinearMap.range T) :=
  LinearMap.IsProj.trace ⟨fun _ => ⟨_,rfl⟩,
    fun _ hx => by obtain ⟨x,rfl⟩ := hx; exact DFunLike.congr_fun e x⟩

theorem trace_idem_zero [CharZero K] (e : T * T = T) : (LinearMap.trace K V) T = 0 ↔ T = 0 := by
  rw [trace_idem e,Nat.cast_eq_zero,Submodule.finrank_eq_zero,LinearMap.range_eq_bot]


def freq (T : End K V) (n : ℕ) (a : K) : ℕ :=
  finrank K (LinearMap.range (spin T n a))

variable [CharZero K]

theorem freq_cast (h : T ^ n = 1) (ha : a ∈ circle K n) :
    (freq T n a : K) = (LinearMap.trace K V) (spin T n a) :=
  (trace_idem (spin_idem h ha)).symm

theorem freq_formula (h : T ^ n = 1) (ha : a ∈ circle K n) :
    (freq T n a : K) =
      (n:K)⁻¹ * ∑ i ∈ range n, a⁻¹ ^ i * (LinearMap.trace K V) (T ^ i) := by
  rw [freq_cast h ha]; simp [spin,ringSum]

def Mirrors (T : End K V) (n : ℕ) : Prop :=
  ∀ i ≤ n, (LinearMap.trace K V) (T ^ (n-i)) = (LinearMap.trace K V) (T ^ i)

theorem freq_inv (h : T ^ n = 1) (m : Mirrors T n) (ha : a ∈ circle K n) :
    freq T n a⁻¹ = freq T n a := by
  have e := sum_range_reflect (fun i => a ^ i * (LinearMap.trace K V) (T ^ i)) (n+1)
  simp only [Nat.add_sub_cancel] at e
  rw [sum_range_succ,sum_range_succ, Nat.sub_self, h,mem_circle.mp ha,
    pow_zero,pow_zero,add_left_inj] at e
  rw [← Nat.cast_inj (R:=K),freq_formula h (circle_inv ha),freq_formula h ha,inv_inv,← e]
  congr 1
  apply sum_congr rfl
  intro i hi
  have l := (mem_range.mp hi).le
  rw [m i l,pow_sub₀ _ (circle_ne ha) l,mem_circle.mp ha,one_mul,inv_pow]

variable [IsAlgClosed K]

theorem expand_trace (h : T ^ n = 1) (i : ℕ) :
    (LinearMap.trace K V) (T ^ i) = ∑ a ∈ circle K n, a ^ i * (freq T n a : K) := by
  rw [expand_T h i,map_sum]
  exact sum_congr rfl fun _ ha => by rw [freq_cast h ha,map_smul,smul_eq_mul]

theorem sum_freq (h : T ^ n = 1) : ∑ a ∈ circle K n, freq T n a = finrank K V := by
  rw [← Nat.cast_inj (R:=K)]
  simpa using (expand_trace h 0).symm

theorem parseval (h : T ^ n = 1) (m : Mirrors T n) :
    (n:K)⁻¹ * ∑ i ∈ range n, (LinearMap.trace K V) (T ^ i) ^ 2 =
      ∑ a ∈ circle K n, (freq T n a : K) ^ 2 := by
  have step i : (LinearMap.trace K V) (T ^ i) ^ 2 = ∑ a ∈ circle K n, a ^ i * (LinearMap.trace K V) (T ^ i) * freq T n a := by
    rw [sq]
    nth_rw 1 [expand_trace h i]
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => mul_right_comm ..
  simp_rw [step]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro a ha
  have g := freq_formula h (circle_inv ha)
  rw [freq_inv h m ha,inv_inv] at g
  rw [← sum_mul, ← mul_assoc, ← g,sq]

end OAI.NumberTheory.RankCircuits.XL.DL
end
end
end

