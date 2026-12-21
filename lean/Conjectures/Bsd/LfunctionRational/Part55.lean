import Conjectures.Bsd.LfunctionRational.Part04
import Conjectures.Bsd.LfunctionRational.Part10
import Conjectures.Bsd.LfunctionRational.Part14
import Conjectures.Bsd.LfunctionRational.Part54
import Mathlib.Algebra.DualNumber
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Smooth.Field

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Water -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}


structure Water (p : Nat.Primes) (R : Type) [CommRing R] [Algebra ℤ_[p] R] where
  atW : ℕ → Submodule ℤ_[p] R
  mono : Antitone atW
  mul {x y} {m n} : x ∈ atW m → y ∈ atW n → x*y ∈ atW (m+n)
  one : 1 ∈ atW 0
  pval : ((p : ℕ) : R) ∈ atW 6
  finite : (atW 0).FG

namespace Water
variable {R : Type} [CommRing R] [Algebra ℤ_[p] R] (I : Water p R)

instance : CoeFun (Water p R) (fun _ => ℕ → Submodule ℤ_[p] R) := ⟨atW⟩

variable {x y : R} {m n k : ℕ}

lemma fg (n : ℕ) : (I n).FG := I.finite.of_le (I.mono (Nat.zero_le _))

lemma down (hx : x ∈ I m) (le : n ≤ m := by omega) : x ∈ I n := I.mono le hx

lemma prod (hx : x ∈ I m) (hy : y ∈ I n) (le : k ≤ m+n := by omega) : x*y ∈ I k :=
  I.down (I.mul hx hy) le

lemma p_mul (hx : x ∈ I m) : 𝔭 p • x ∈ I (m+6) := by
  rw [Algebra.smul_def,𝔭,map_natCast]
  exact I.prod I.pval hx

lemma span (le : n ≤ m+6 := by omega) : ∀ x ∈ I m, 𝔭 p • x ∈ I n :=
  fun _ hx => I.down (I.p_mul hx) le

lemma sm (c : ℤ_[p]) (hx : x ∈ I m) : c • x ∈ I m := (I _).smul_mem c hx

lemma redzero {c : ℤ_[p]} (hc : 𝔯 p c = 0) (hx : x ∈ I m)
    (le : n ≤ m+6 := by omega) : c • x ∈ I n := by
  obtain ⟨b,rfl⟩ := red_dvd hc
  rw [mul_smul]
  exact I.span le _ (I.sm _ hx)

lemma cancel_two (ne : (2 : F p) ≠ 0) (h : 2*x ∈ I m) : x ∈ I m := by
  have u : IsUnit (2 : ℤ_[p]) := padic_unit_iff.mpr (by rwa [map_ofNat])
  rw [← map_ofNat (algebraMap ℤ_[p] R) 2,← Algebra.smul_def,← u.unit_spec] at h
  have := I.sm (↑(u.unit)⁻¹) h
  rwa [smul_smul,Units.inv_mul,one_smul] at this

variable [TopologicalSpace R] [T2Space R] [IsTopologicalRing R] [ContinuousSMul ℤ_[p] R]

lemma detect (hx : x ∈ I m) (le : n ≤ m+6)
    (h : ∀ s : Sight (I m) (I n), s.see x = 0) : x ∈ I n :=
  Sight.detect (I.fg _) (I.span le) hx h

lemma climb (n : ℕ) {σ : G p →* F p} {q} (probe : Probes σ q)
    (r : G p → ℤ_[p]) (hr : ∀ g, 𝔯 p (r g) = σ g)
    {y : G p → R} (cy : Continuous y) (hy : ∀ g, y g ∈ I 0)
    (pinned : σ (tau p) ≠ 1 → y (tau p) ∈ I n)
    (hit : ∀ i, y (q i) ∈ I n)
    (law : ∀ m < n, (∀ g, y g ∈ I m) → ∀ g h, diff r y g h ∈ I (m+1)) :
    ∀ g, y g ∈ I n := by
  suffices ∀ m ≤ n, ∀ g, y g ∈ I m from this n le_rfl
  intro m le
  induction m with
  | zero => exact hy
  | succ m ih =>
    have hi := ih (by omega)
    exact Sight.pass (I m) (I (m+1)) (I.fg _) (I.span (by omega)) probe r hr y cy hi
      (fun e => I.down (pinned e)) (fun i => I.down (hit i)) (law m le hi)

end Water
end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Crew -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}


structure Crew {E : Face p} (R : Rotor E) (ι : Type) where
  z : ι → Lifting E.r
  pinned_hi (k) : (z k).rho (tau p) 0 1 = 0
  pinned_lo (k) : (z k).rho (tau p) 1 0 = 0
  frozen {i} : R.Ice i → ∀ k, (z k).rho (R.up i) 0 1 =
    ink p (R.block i * E.βz (R.up i))

namespace Crew
variable {E : Face p} {R : Rotor E} {ι : Type} (S : Crew R ι)

def pull {ι' : Type} (u : ι' → ι) : Crew R ι' where
  z := S.z ∘ u
  pinned_hi _ := S.pinned_hi _
  pinned_lo _ := S.pinned_lo _
  frozen h _ := S.frozen h _

def raw (g : G p) (i j : Fin 2) : ι → QL p :=
  fun k => (S.z k).rho g i j

lemma raw_cont (i j) : Continuous (fun g => S.raw g i j) :=
  continuous_pi fun k => (S.z k).continuous.matrix_elem i j

lemma raw_mul (g h i j) :
    S.raw (g*h) i j = S.raw g i 0 * S.raw h 0 j + S.raw g i 1 * S.raw h 1 j := by
  funext k
  rw [raw,map_mul,mm]
  rfl

lemma raw_reduce (g i j k) : Reduces (S.raw g i j k) (E.r.rho g i j) :=
  (S.z k).reduction g i j

def west (g : G p) (i : Fin 2) := E.αz g⁻¹ • S.raw g i 0
def east (g : G p) (i : Fin 2) := E.βz g⁻¹ • S.raw g i 1

lemma raw_w (g i) : S.raw g i 0 = E.αz g • S.west g i := by
  rw [west,smul_smul,char_cancel,one_smul]

lemma raw_e (g i) : S.raw g i 1 = E.βz g • S.east g i := by
  rw [east,smul_smul,char_cancel,one_smul]

private lemma twist (a b : ℤ_[p]) (x y : ι → QL p) :
    a • ((b • x) * y) = (b*a) • (x*y) := by rw [smul_mul_assoc,smul_smul,mul_comm a]

lemma west_mul (g h i) : S.west (g*h) i =
    S.west g i * S.west h 0 + E.sink g • (S.east g i * S.west h 1) := by
  rw [west,mul_inv_rev,map_mul,mul_comm (E.αz _),mul_smul,
    raw_mul,smul_add, ← mul_smul_comm, ← mul_smul_comm,
    raw_w S g,raw_e S g,smul_add,twist,twist,char_cancel,one_smul]
  rfl

lemma east_mul (g h i) : S.east (g*h) i =
    E.rise g • (S.west g i * S.east h 0) + S.east g i * S.east h 1 := by
  rw [east,mul_inv_rev,map_mul,mul_comm (E.βz _),mul_smul,
    raw_mul,smul_add, ← mul_smul_comm, ← mul_smul_comm,
    raw_w S g,raw_e S g,smul_add,twist,twist,char_cancel,one_smul]
  rfl

lemma raw_det (g) :
    S.raw g 0 0 * S.raw g 1 1 - S.raw g 0 1 * S.raw g 1 0 =
      algebraMap ℤ_[p] (ι → QL p) (χ p g) := by
  funext k
  exact (Matrix.det_fin_two ((S.z k).rho g)).symm.trans ((S.z k).det _)

lemma aligned_det (g) :
    S.west g 0 * S.east g 1 - S.east g 0 * S.west g 1 = 1 := by
  unfold west east
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,E.pairz,
    mul_smul_comm,smul_mul_assoc,smul_smul,E.pairz,
    ← smul_sub,raw_det,Algebra.smul_def, ← map_mul,char_cancel',map_one]

def a (g : G p) := S.west g 0 - 1
def b (g : G p) := S.east g 0
def c (g : G p) := S.west g 1
def e (g : G p) := S.east g 1 - 1

lemma plus_a (g) : S.west g 0 = S.a g + 1 := by rw [a,sub_add_cancel]
lemma plus_e (g) : S.east g 1 = S.e g + 1 := by rw [e,sub_add_cancel]

lemma a_law (g h) : diff 1 S.a g h = S.a g * S.a h + E.sink g • (S.b g * S.c h) := by
  rw [diff_one,a,west_mul,plus_a,plus_a,b,c,add_mul,mul_add,mul_one,one_mul]
  abel

lemma b_law (g h) : diff E.rise S.b g h =
    S.b g * S.e h + E.rise g • (S.b h * S.a g) := by
  rw [diff]
  unfold b
  rw [east_mul,plus_a,plus_e,add_mul,one_mul,smul_add,mul_add,mul_one,mul_comm (S.a g)]
  abel

lemma c_law (g h) : diff E.sink S.c g h =
    S.c g * S.a h + E.sink g • (S.c h * S.e g) := by
  rw [diff]
  unfold c
  rw [west_mul,plus_a,plus_e,mul_add,mul_one,add_mul,one_mul,smul_add,mul_comm (S.e g)]
  abel

lemma det (g) : S.e g + S.a g = S.b g * S.c g - S.a g * S.e g := by
  have h := S.aligned_det g
  rw [plus_a,plus_e,sub_eq_iff_eq_add,add_comm 1, ← sub_eq_iff_eq_add] at h
  rw [b,c, ← h]
  ring

lemma pin_b : S.b (tau p) = 0 := by
  rw [b,east,show S.raw (tau p) 0 1 = 0 from funext S.pinned_hi,smul_zero]

lemma pin_c : S.c (tau p) = 0 := by
  rw [c,west,show S.raw (tau p) 1 0 = 0 from funext S.pinned_lo,smul_zero]

lemma ice_b {i} (h : R.Ice i) :
    S.b (R.up i) = algebraMap ℤ_[p] (ι → QL p) (R.block i) := by
  rw [b,east,show S.raw (R.up i) 0 1 = algebraMap ℤ_[p] _ (R.block i * E.βz (R.up i))
      from funext (S.frozen h),
    Algebra.smul_def, ← map_mul,mul_left_comm,char_cancel',mul_one]

lemma b_one : S.b 1 = 0 := by
  have h : S.raw 1 0 1 = 0 := by funext k; rw [raw,map_one]; rfl
  rw [b,east,h,smul_zero]

lemma c_one : S.c 1 = 0 := by
  have h : S.raw 1 1 0 = 0 := by funext k; rw [raw,map_one]; rfl
  rw [c,west,h,smul_zero]

lemma ct_a : Continuous S.a :=
  ((rev_cont E.ctαz).smul (S.raw_cont 0 0)).sub continuous_const

lemma ct_b : Continuous S.b := (rev_cont E.ctβz).smul (S.raw_cont 0 1)
lemma ct_c : Continuous S.c := (rev_cont E.ctαz).smul (S.raw_cont 1 0)

lemma red_a (g k) : Reduces (S.a g k) 0 := by
  have h := ((ink_reduces_iff.mpr (E.redα g⁻¹)).mul (S.raw_reduce g 0 0 k)).sub Reduces.one
  rw [show E.r.rho g 0 0 = E.α g from rfl,char_cancel',sub_self] at h
  rw [a,west,Algebra.smul_def]
  exact h

lemma red_b (g k) : Reduces (S.b g k) (E.run g) := by
  rw [b,east,Algebra.smul_def,Face.run,mul_comm (E.r.rho _ _ _)]
  exact (ink_reduces_iff.mpr (E.redβ _)).mul (S.raw_reduce ..)

lemma red_c (g k) : Reduces (S.c g k) 0 := by
  have h := (ink_reduces_iff.mpr (E.redα g⁻¹)).mul (S.raw_reduce g 1 0 k)
  rw [E.upper,mul_zero] at h
  rw [c,west,Algebra.smul_def]
  exact h

lemma red_e (g k) : Reduces (S.e g k) 0 := by
  have h := ((ink_reduces_iff.mpr (E.redβ g⁻¹)).mul (S.raw_reduce g 1 1 k)).sub Reduces.one
  rw [show E.r.rho g 1 1 = E.β g from rfl,char_cancel',sub_self] at h
  rw [e,east,Algebra.smul_def]
  exact h

lemma pool_a (g) : S.a g ∈ pool S.z :=
  (pool S.z).sub_mem ((pool S.z).smul_mem (pool_in S.z g 0 0) _) (one_mem _)
lemma pool_b (g) : S.b g ∈ pool S.z :=
  (pool S.z).smul_mem (pool_in S.z g 0 1) _
lemma pool_c (g) : S.c g ∈ pool S.z :=
  (pool S.z).smul_mem (pool_in S.z g 1 0) _
lemma pool_e (g) : S.e g ∈ pool S.z :=
  (pool S.z).sub_mem ((pool S.z).smul_mem (pool_in S.z g 1 1) _) (one_mem _)

lemma entries (P : Subalgebra ℤ_[p] (ι → QL p))
    (ha : ∀ g, S.a g ∈ P) (hb : ∀ g, S.b g ∈ P) (hc : ∀ g, S.c g ∈ P)
    (he : ∀ g, S.e g ∈ P) : EntriesIn P S.z := by
  intro g
  refine Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨?_,?_⟩,Fin.forall_fin_two.mpr ⟨?_,?_⟩⟩ <;>
    change S.raw _ _ _ ∈ P
  · rw [raw_w,plus_a]; exact P.smul_mem (add_mem (ha _) (one_mem _)) _
  · rw [raw_e]; exact P.smul_mem (hb _) _
  · rw [raw_w]; exact P.smul_mem (hc _) _
  · rw [raw_e,plus_e]; exact P.smul_mem (add_mem (he _) (one_mem _)) _

def x (i : Idx) := S.a (R.flat i)
def y (i : Idx) := S.b (R.up i)
def w (i : Idx) := S.c (R.down i)

end Crew
end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Sound -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

namespace Crew
variable {E : Face p} {R : Rotor E} {ι : Type} [Finite ι] (S : Crew R ι)

lemma generate (P : Subalgebra ℤ_[p] (ι → QL p))
    (hx : ∀ i, S.x i ∈ P) (hy : ∀ i, S.y i ∈ P) (hw : ∀ i, S.w i ∈ P) :
    EntriesIn P S.z := by
  apply pool_test
  intro T cut
  let U := (pool S.z).toSubmodule
  let K := T.ker.toSubmodule
  have fg : U.FG := pool_fg _
  have hit {x} (h : x ∈ U) (g : x ∈ P) : x ∈ K := cut ⟨h,g⟩
  have light {x y} (vx : x ∈ U) (vy : y ∈ U)
      (rx : ∀ i, Reduces (x i) 0) (ry : ∀ i, Reduces (y i) 0) :
      x*y ∈ K := by
    refine ⟨(pool _).mul_mem vx vy,?_⟩
    rw [T.mul vx vy rx ry,mul_zero,zero_mul,add_zero]
  have kill {x y} (vx : x ∈ U) (ky : y ∈ K)
      (ry : ∀ i, Reduces (y i) 0) : x*y ∈ K := by
    obtain ⟨t,rt⟩ := T.dry x vx
    refine ⟨(pool _).mul_mem vx ky.1,?_⟩
    rw [T.mul vx ky.1 rt ry,ky.2,mul_zero,mul_zero,add_zero]
  have span : ∀ x ∈ U, 𝔭 p • x ∈ K := by
    intro x vx
    rw [Algebra.smul_def,mul_comm]
    exact kill vx (T.ker.algebraMap_mem _) (fun _ => ink_reduces_iff.mpr (red_p p))
  have kc : ∀ g, S.c g ∈ K := by
    refine Sight.pass U K fg span R.down_ok _ E.red_sink S.c S.ct_c S.pool_c
      (fun _ => by rw [pin_c]; exact zero_mem _) (fun i => hit (S.pool_c _) (hw i))
      (fun g h => ?_)
    rw [c_law]
    exact K.add_mem (light (S.pool_c _) (S.pool_a _) (S.red_c _) (S.red_a _))
      (K.smul_mem _ (light (S.pool_c _) (S.pool_e _) (S.red_c _) (S.red_e _)))
  have ka : ∀ g, S.a g ∈ K := by
    refine Sight.pass U K fg span R.gate.flat_ok 1 (fun _ => map_one _) S.a S.ct_a S.pool_a
      (fun n => (n rfl).elim) (fun i => hit (S.pool_a _) (hx i)) (fun g h => ?_)
    rw [a_law]
    exact K.add_mem (light (S.pool_a _) (S.pool_a _) (S.red_a _) (S.red_a _))
      (K.smul_mem _ (kill (S.pool_b _) (kc _) (S.red_c _)))
  have ke (g) : S.e g ∈ K := by
    rw [← add_sub_cancel_right (S.e g) (S.a g),det]
    exact K.sub_mem (K.sub_mem (kill (S.pool_b _) (kc _) (S.red_c _))
      (light (S.pool_a _) (S.pool_e _) (S.red_a _) (S.red_e _))) (ka _)
  have kb : ∀ g, S.b g ∈ K := by
    refine Sight.pass U K fg span R.up_ok _ E.red_rise S.b S.ct_b S.pool_b
      (fun _ => by rw [pin_b]; exact zero_mem _) (fun i => hit (S.pool_b _) (hy i))
      (fun g h => ?_)
    rw [b_law]
    exact K.add_mem (kill (S.pool_b _) (ke _) (S.red_e _))
      (K.smul_mem _ (kill (S.pool_b _) (ka _) (S.red_a _)))
  exact T.jet_zero.mpr (S.entries _ ka kb kc ke)

end Crew
end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Mark -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

namespace Crew
open Rotor Wash

variable {E : Face p} {R : Rotor E} {ι : Type} (S : Crew R ι)

def coord : R.Slot → ι → QL p :=
  Sum.elim S.x (Sum.elim (fun i => S.y i) (fun i => S.w i))

lemma pull_coord {ι' : Type} (u : ι' → ι) :
    (fun i => S.coord i ∘ u) = (S.pull u).coord := by
  funext i
  rcases i with (_ | (_ | _)) <;> rfl

lemma coord_red (i k) : Reduces (S.coord i k) 0 := by
  rcases i with (i | (i | i))
  · exact S.red_a _ k
  · have h := S.red_b (R.up i) k
    rw [not_ne_iff.mp i.property.2] at h
    exact h
  · exact S.red_c _ k

lemma coord_small (i k) : ‖S.coord i k‖ < 1 := reduces_zero.mp (S.coord_red i k)

lemma coord_pool (i) : S.coord i ∈ pool S.z := by
  rcases i with (i | (i | i))
  · exact S.pool_a _
  · exact S.pool_b _
  · exact S.pool_c _

lemma up_absent (h : ¬ E.NorthRow) : S.y 1 = 0 := by rw [y,R.up_short h,b_one]

lemma down_absent (h : ¬ E.SouthRow) : S.w 1 = 0 := by rw [w,R.down_short h,c_one]

variable [Finite ι]

lemma generation (P : Subalgebra ℤ_[p] (ι → QL p)) :
    EntriesIn P S.z ↔ ∀ i, S.coord i ∈ P := by
  refine ⟨fun h i => (pool_le.mpr h) (S.coord_pool i),fun h =>
    S.generate P (fun i => h (R.x i)) (fun i => ?_) (fun i => ?_)⟩
  · by_cases t : R.Ice i
    · rw [y,S.ice_b t]
      exact P.algebraMap_mem _
    by_cases n : i ≠ 1 ∨ E.NorthRow
    · exact h (R.y i ⟨n,t⟩)
    push Not at n
    rw [n.1,S.up_absent n.2]
    exact zero_mem _
  · by_cases n : i ≠ 1 ∨ E.SouthRow
    · exact h (R.w i n)
    push Not at n
    rw [n.1,S.down_absent n.2]
    exact zero_mem _

lemma deep_pool :
    R.weight.deep p S.coord 0 = (pool S.z).toSubmodule := by
  rw [Weight.deep_zero]
  congr 1
  rw [le_antisymm_iff, Algebra.adjoin_le_iff, Set.range_subset_iff, pool_le,
    S.generation]
  exact ⟨S.coord_pool,fun i => Algebra.subset_adjoin ⟨i,rfl⟩⟩

def I : Water p (ι → QL p) where
  atW := R.weight.deep p S.coord
  mono := Weight.deep_anti p R.weight S.coord
  mul := Weight.deep_mul
  one := Weight.one_mem_deep p R.weight S.coord
  pval := Weight.prime_mem_deep p R.weight S.coord le_rfl
  finite := by rw [S.deep_pool]; exact pool_fg _

lemma start {v} (h : v ∈ pool S.z) : v ∈ S.I 0 :=
  show v ∈ R.weight.deep p S.coord 0 from by rw [S.deep_pool]; exact h

lemma weight_x (i) : S.x i ∈ S.I (R.wx i) :=
  R.weight.var_mem_deep p S.coord (i := R.x i) le_rfl

lemma weight_w (i) : S.w i ∈ S.I (R.ww i) := by
  by_cases n : i ≠ 1 ∨ E.SouthRow
  · exact R.weight.var_mem_deep p S.coord (i := R.w i n) le_rfl
  push Not at n
  rw [n.1,S.down_absent n.2]
  exact zero_mem _


lemma residue_rep {v} (h : v ∈ S.I 0) :
    ∃ c, v - (algebraMap ℤ_[p] (ι → QL p)) c ∈ S.I 1 ∧ ∀ k, Reduces (v k) (𝔯 p c) := by
  have eq : S.I 0 = (Algebra.adjoin ℤ_[p] (Set.range S.coord)).toSubmodule :=
    Weight.deep_zero p R.weight S.coord
  rw [eq,Subalgebra.mem_toSubmodule] at h
  induction h using Algebra.adjoin_induction with
  | mem _ h =>
    rcases h with ⟨i,rfl⟩
    refine ⟨0,?_,fun k => by rw [map_zero]; exact S.coord_red _ _⟩
    rw [map_zero,sub_zero]
    exact R.weight.var_mem_deep p S.coord (R.weight.pos i)
  | algebraMap c => exact ⟨c,by rw [sub_self]; exact zero_mem _,fun _ => ink_reduces _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,va,ra⟩ := hx
    obtain ⟨b,vb,rb⟩ := hy
    refine ⟨a+b,?_,fun k => by rw [map_add]; exact (ra k).add (rb k)⟩
    rw [map_add,add_sub_add_comm]
    exact add_mem va vb
  | mul x y _ my hx hy =>
    obtain ⟨a,va,ra⟩ := hx
    obtain ⟨b,vb,rb⟩ := hy
    refine ⟨a*b,?_,fun k => by rw [map_mul]; exact (ra k).mul (rb k)⟩
    rw [map_mul,← sub_add_sub_cancel _ ((algebraMap ℤ_[p] (ι → QL p)) a * y), ← sub_mul, ← mul_sub, ← Algebra.smul_def]
    exact add_mem (S.I.prod va (show y ∈ S.I 0 from by rw [eq]; exact my)) (S.I.sm _ vb)

lemma tiny {v} (h : v ∈ pool S.z) (r : ∀ k, Reduces (v k) 0) : v ∈ S.I 1 := by
  cases isEmpty_or_nonempty ι with
  | inl _ => rw [show v = 0 from funext isEmptyElim]; exact zero_mem _
  | inr hι =>
    obtain ⟨k⟩ := hι
    obtain ⟨a,va,ra⟩ := S.residue_rep (S.start h)
    have qa : (algebraMap ℤ_[p] (ι → QL p)) a ∈ S.I 1 := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact S.I.redzero ((ra k).unique (r k)) S.I.one
    exact (sub_add_cancel v ((algebraMap ℤ_[p] (ι → QL p)) a)) ▸ add_mem va qa

end Crew
end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Falls -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

namespace Cascade

def z (p : Nat.Primes) (n : ℕ) := via p (zeta ((p : ℕ)^n))

lemma z_spec (p : Nat.Primes) (n) : IsPrimitiveRoot (z p n) ((p : ℕ)^n) :=
  via_primitive p (pow_ne_zero _ p.2.ne_zero)

def root (a : ℤ_[p]) (n : ℕ) := z p n ^ (PadicInt.toZModPow n a).val

lemma cont (p : Nat.Primes) (n) : Continuous fun a : ℤ_[p] => root a n :=
  (continuous_of_discreteTopology (f := fun b : ZMod ((p : ℕ)^n) => z p n ^ b.val)).comp
    (continuous_toZModPow n)

lemma inj : Injective (root (p := p)) := fun _ _ e =>
  PadicInt.ext_of_toZModPow.mp fun n => root_injective (z_spec p n) (congrFun e n)

lemma step (a : ℤ_[p]) (n : ℕ) : root a (n+1) ^ (p : ℕ) = root a n := by
  have e : z p (n+1) ^ (p : ℕ) = z p n := by
    rw [z,z,pow_succ', ← map_pow,zeta_pow p.2.ne_zero]
  rw [root,pow_right_comm,e,root, ← PadicInt.cast_toZModPow n (n+1) (Nat.le_succ _)]
  exact (root_cast (z_spec p n).pow_eq_one (pow_dvd_pow _ (Nat.le_succ _)) _).symm

lemma atOne (a : ℤ_[p]) : root a 1 = μ (PadicInt.toZMod a) := by
  rw [μ, ← cast_toZModPow_one,root_cast (via_primitive p p.2.ne_zero).pow_eq_one,
    root,z,congrArg zeta (pow_one _)]

lemma add (a b : ℤ_[p]) (n) : root (a+b) n = root a n * root b n := by
  rw [root,map_add,root_add (z_spec p n).pow_eq_one,root,root]

lemma act (g : G p) (a : ℤ_[p]) (n) : root (χ p g * a) n = g (root a n) := by
  rw [root,map_mul,root_mul (z_spec p n).pow_eq_one,root,map_pow,
    cycl_pow_loc p p g (z_spec p n).pow_eq_one,χ_cycl]

lemma onto {f : ℕ → QL p} (hf : ∀ n, f (n+1) ^ (p : ℕ) = f n) (h : f 0 = 1) :
    ∃ a, ∀ n, root a n = f n := by
  let S n := {a | root a n = f n}
  have hc (n) : IsClosed (S n) := isClosed_eq (cont p n) continuous_const
  have hm : Antitone S := antitone_nat_of_succ_le fun n a (ha : _ = _) =>
    show _ = _ from by rw [← step,ha,hf]
  have ne (n) : (S n).Nonempty := by
    have fn : f n ^ (p : ℕ)^n = 1 := by
      induction n with
      | zero => simp [h]
      | succ n ih => rw [pow_succ',pow_mul,hf,ih]
    obtain ⟨i,_,hi⟩ := (z_spec p n).eq_pow_of_pow_eq_one fn
    exact ⟨i,show _ = _ from by rw [root,map_natCast,root_nat (z_spec p n).pow_eq_one,hi]⟩
  obtain ⟨a,ha⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    hm.directed_ge ne (fun n => (hc n).isCompact) hc
  exact ⟨a,Set.mem_iInter.mp ha⟩

lemma sequence {B : G p → F p} (hB : Tip (ω p) B) :
    ∃ r : ℕ → QL p, (∀ n, r n ≠ 0) ∧ (∀ n, r (n+1) ^ (p : ℕ) = r n) ∧
      ∀ g : G p, g (r 1) = μ (B g) * r 1 := by
  obtain ⟨x,hx,e⟩ := finds_glow (H := ⊤) (c := fun g => B g.val)
    (hB.cont.comp continuous_subtype_val) (fun g j => hB.law g.val j.val)
  choose s hs using fun y : QL p => IsAlgClosed.exists_pow_nat_eq y p.2.pos
  let r : ℕ → QL p
    | 0 => x ^ (p : ℕ)
    | n+1 => s^[n] x
  have recu (n) : r (n+1) ^ (p : ℕ) = r n := by
    cases n with
    | zero => rfl
    | succ n => change (s^[n+1] x) ^ _ = _; rw [iterate_succ_apply',hs]
  refine ⟨r,fun n => ?_,recu,fun g => e ⟨g,trivial⟩⟩
  induction n with
  | zero => exact pow_ne_zero _ hx
  | succ n ih => exact fun h => ih (by rw [← recu,h,zero_pow p.2.ne_zero])

end Cascade

open Cascade

lemma Tip.rise {B : G p → F p} (hB : Tip (ω p) B) :
    ∃ b : G p → ℤ_[p], Continuous b ∧ (∀ g, PadicInt.toZMod (b g) = B g) ∧
      ∀ g h, b (g*h) = b g + χ p g * b h := by
  obtain ⟨r,ne,rr,re⟩ := sequence hB
  choose b hb using fun g : G p => onto (f := fun n => g (r n) / r n)
    (fun n => by rw [div_pow,← map_pow,rr])
    ((div_eq_one_iff_eq (ne _)).mpr (by rw [← rr,map_pow,re,mul_pow,μ_pow,one_mul]))
  refine ⟨b, ?_, fun g => μ_inj ?_, fun g h => inj (funext fun n => ?_)⟩
  · have cr : Continuous (root (p := p)) := continuous_pi (Cascade.cont p)
    apply (cr.isClosedEmbedding inj).isInducing.continuous_iff.mpr
    refine continuous_pi fun n => ?_
    simp only [comp_apply,hb]
    exact ((locally_eval _ (r n)).comp (· / r n)).continuous
  · rw [← atOne,hb,re,mul_div_cancel_right₀ _ (ne _)]
  · rw [Cascade.add,act,hb,hb,hb,AlgEquiv.mul_apply,map_div₀,mul_comm,
      div_mul_div_cancel₀ ((map_ne_zero g).mpr (ne n))]

end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Trellis -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

structure Woven (T : Sheet p) : Prop where
  warp (g) : Tip 1 (T g)
  weft (h) : Tip (ω p) (fun g => T g h)

def flipSheet : Sheet p →ₗ[F p] Sheet p where
  toFun T g h := ω p g * T h g
  map_add' _ _ := funext₂ fun _ _ => mul_add ..
  map_smul' _ _ := funext₂ fun _ _ => mul_left_comm ..

lemma flip_val (T : Sheet p) (g h) : flipSheet T g h = ω p g * T h g := rfl

lemma flip_cup (B A : Line p) : flipSheet (cup B A) = cap A B := by
  funext g h
  rw [flip_val,cup_val,cap]
  ring

namespace Lock

private lemma expand {σ : G p →* F p} {q} (probe : Probes σ q)
    (x : Idx → Line p) (tip : ∀ i, Tip σ (x i))
    (val : ∀ i j, x i (q j) = if i = j then 1 else 0)
    {y : Line p} (hy : Tip σ y) (g) :
    ∑ i, y (q i) * x i g = y g := by
  have eq : ∑ i, y (q i) • x i = y := by
    apply sub_eq_zero.mp
    apply probe
    · exact (tips σ).sub_mem ((tips σ).sum_mem (fun i _ => (tips σ).smul_mem _ (tip i))) hy
    · intro j
      simp only [Pi.sub_apply,sub_eq_zero,Finset.sum_apply,Pi.smul_apply,val,smul_eq_mul,
        mul_ite,mul_one,mul_zero]
      rw [Fintype.sum_ite_eq']
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun eq g

variable (L : Lock p) {T : Sheet p}

lemma resolve (h : Woven T) :
    T = ∑ j, ∑ i, T (L.high i) (L.flat j) • cup (L.B i) (L.A j) := by
  funext g k
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,cup_val,
    ← mul_assoc, ← Finset.sum_mul]
  rw [← expand L.flat_ok L.A L.ah L.flat_val (h.warp g) k]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [expand L.high_ok L.B L.bh L.high_val (h.weft (L.flat j)) g]

lemma read (h : Woven T) :
    L.readout T = ∑ i, T (L.high i) (L.flat i) := by
  conv => lhs; rw [L.resolve h]
  simp only [map_sum,map_smul,L.orth,smul_eq_mul,mul_ite,mul_one,mul_zero,
    Fintype.sum_ite_eq']

lemma read_flip (h : Woven T) :
    L.readout (flipSheet T) = -(∑ i, T (L.high i) (L.flat i)) := by
  conv => lhs; rw [L.resolve h]
  simp only [map_sum,map_smul,flip_cup,L.opposite,smul_eq_mul,mul_neg,mul_ite,mul_one,
    mul_zero,Finset.sum_neg_distrib,Fintype.sum_ite_eq']

section vert

variable {R : Type} [AddCommGroup R] [Module ℤ_[p] R] [TopologicalSpace R]

lemma see_two {U V : Submodule ℤ_[p] R} (s : Sight U V)
    {x : Idx → R} (hx : ∀ i, x i ∈ U) :
    s.see (∑ i, x i) = ∑ i, s.see (x i) := by
  rw [Fin.sum_univ_two,Fin.sum_univ_two,s.add (hx _) (hx _)]

variable [IsTopologicalAddGroup R] [ContinuousSMul ℤ_[p] R] [T2Space R]



lemma kills_diff (U : Submodule ℤ_[p] R) {V W : Submodule ℤ_[p] R}
    (fg : U.FG) (span : ∀ x ∈ U, 𝔭 p • x ∈ V) (s : Sight V W)
    {y : G p → R} (cy : Continuous y) (hy : ∀ g, y g ∈ U)
    (pin : y (tau p) ∈ V)
    (law : ∀ g h, diff (χ p) y g h ∈ V) :
    L.readout (fun g h => s.see (diff (χ p) y g h)) = 0 := by
  choose b cb rb eb using fun i => (L.bh i).rise
  let z (g) := ∑ i, b i g • y (L.high i)
  have cz : Continuous z :=
    continuous_finsetSum _ (fun i _ => (cb i).smul continuous_const)
  have hz (g) : z g ∈ U := U.sum_mem (fun _ _ => U.smul_mem _ (hy _))
  have ez (g h) : diff (χ p) z g h = 0 := by
    rw [diff,sub_sub,sub_eq_zero]
    simp only [z,eb,add_smul,mul_smul,Finset.sum_add_distrib,Finset.smul_sum]
  have hsub (g) : (y-z) g ∈ V := by
    refine Sight.detect fg span (sub_mem (hy _) (hz _)) (fun t => ?_)
    rw [Pi.sub_apply,t.sub (hy _) (hz _), sub_eq_zero]
    have tt := t.tip (ω p) _ red_χ y cy hy law (fun _ => pin)
    refine (expand L.high_ok _ L.bh L.high_val tt g).symm.trans ?_
    unfold z
    rw [see_two t (fun i => U.smul_mem _ (hy _))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [t.scale _ (hy _),show 𝔯 p (b i g) = _ from rb i g,mul_comm]
    rfl
  refine LinearMap.mem_ker.mp (L.kills ?_)
  refine ⟨s.see ∘ (y-z), s.cont.comp_continuous (cy.sub cz) hsub, ?_⟩
  funext g h
  rw [delta, ← sub_zero (diff _ _ _ _), ← ez g h, ← diff_sub,s.bend _ hsub]
  rfl

end vert
end Lock
end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Dam -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

namespace Water

variable {R : Type} [CommRing R] [Algebra ℤ_[p] R] [TopologicalSpace R]
    (I : Water p R)

structure Across (a : G p → R) : Prop where
  cont : Continuous a
  start (g) : a g ∈ I 6
  law (g h) : diff 1 a g h ∈ I 9

variable {I} {a b : G p → R} [IsTopologicalRing R]

lemma Across.sub (ha : I.Across a) (hb : I.Across b) : I.Across (a-b) where
  cont := ha.cont.sub hb.cont
  start _ := sub_mem (ha.start _) (hb.start _)
  law g h := by rw [diff_sub]; exact sub_mem (ha.law ..) (hb.law ..)

lemma Across.neg (ha : I.Across a) : I.Across (-a) where
  cont := ha.cont.neg
  start _ := neg_mem (ha.start _)
  law g h := by
    convert neg_mem (ha.law g h) using 1
    simp only [diff_one,Pi.neg_apply]
    abel

variable {n : ℕ} {v : G p → R}

private lemma weave (ha : I.Across a)
    (cv : Continuous v) (hv : ∀ g, v g ∈ I n) (pin : v (tau p) = 0)
    (law : ∀ g h, diff (χ p) v g h ∈ I (n+6))
    (s : Sight (I (n+6)) (I (n+9))) :
    Woven fun g h => s.see (v g * a h) := by
  constructor
  · intro j
    refine s.tip 1 1 (fun _ => map_one _)
      (fun h => v j * a h) (continuous_const.mul ha.cont)
      (fun _ => I.mul (hv _) (ha.start _)) (fun g h => ?_) (fun e => (e rfl).elim)
    rw [diff_one, ← mul_sub, ← mul_sub, ← diff_one]
    exact I.mul (hv _) (ha.law ..)
  · intro j
    refine s.tip (ω p) (χ p) red_χ
      (fun g => v g * a j) (cv.mul continuous_const)
      (fun _ => I.mul (hv _) (ha.start _)) (fun g h => ?_) ?_
    · rw [diff, ← smul_mul_assoc, ← sub_mul, ← sub_mul, ← diff]
      exact I.prod (law ..) (ha.start _)
    · intro _
      rw [pin,zero_mul]
      exact zero_mem _

variable [T2Space R] [ContinuousSMul ℤ_[p] R]

lemma dam (L : Lock p) (ha : I.Across a) (hb : I.Across b)
    (cv : Continuous v) (hv : ∀ g, v g ∈ I n) (pin : v (tau p) = 0)
    (approx : ∀ g h, diff (χ p) v g h - (v g * a h + χ p g • (v h * b g)) ∈ I (n+9)) :
    ∑ i, v (L.high i) * (a (L.flat i) - b (L.flat i)) ∈ I (n+9) := by
  have va (g h) := I.mul (hv g) (ha.start h)
  have vb (g h) := I.mul (hv g) (hb.start h)
  have terms (g h) := add_mem (va g h) (I.sm (χ p g) (vb h g))
  have law (g h) : diff (χ p) v g h ∈ I (n+6) := by
    have := add_mem (I.down (approx g h) (show n+6 ≤ _ by omega)) (terms g h)
    rwa [sub_add_cancel] at this
  simp only [mul_sub]
  have d (i) := sub_mem (va (L.high i) (L.flat i)) (vb (L.high i) (L.flat i))
  refine I.detect ((I _).sum_mem (fun i _ => d i)) (by omega) (fun s => ?_)
  have z := L.kills_diff (I n) (I.fg _) (I.span le_rfl) s cv hv
    (by rw [pin]; exact zero_mem _) law
  have e : (fun g h => s.see (diff (χ p) v g h)) =
      (fun g h => s.see (v g * a h)) + flipSheet (fun g h => s.see (v g * b h)) := by
    funext g h
    rw [s.eq (law ..) (terms ..) (approx ..),
      s.add (va ..) (I.sm _ (vb ..)),s.scale _ (vb ..)]
    rfl
  rw [e,map_add,L.read (weave ha cv hv pin law s),L.read_flip (weave hb cv hv pin law s),
    ← sub_eq_add_neg, ← Finset.sum_sub_distrib] at z
  rw [Lock.see_two s d]
  exact (Finset.sum_congr rfl (fun _ _ => s.sub (va ..) (vb ..))).trans z

end Water
end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Force -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

namespace Crew
open Rotor Wash

variable {E : Face p} {R : Rotor E} {ι : Type} (S : Crew R ι)
variable [Finite ι]

lemma a1 (g) : S.a g ∈ S.I 1 := S.tiny (S.pool_a _) (S.red_a _)
lemma e1 (g) : S.e g ∈ S.I 1 := S.tiny (S.pool_e _) (S.red_e _)
lemma b0 (g) : S.b g ∈ S.I 0 := S.start (S.pool_b _)

lemma c12 : ∀ g, S.c g ∈ S.I 12 := by
  refine S.I.climb 12 R.down_ok _ E.red_sink S.ct_c (fun _ => S.start (S.pool_c _))
    (fun _ => by rw [pin_c]; exact zero_mem _)
    (fun i => S.I.down (S.weight_w i) (R.ww_min i)) ?_
  intro m _ h g j
  rw [c_law]
  exact add_mem (S.I.mul (h _) (S.a1 _)) (S.I.sm _ (S.I.mul (h _) (S.e1 _)))

lemma a7 : ∀ g, S.a g ∈ S.I 7 := by
  refine S.I.climb 7 R.gate.flat_ok 1 (fun _ => map_one _) S.ct_a
    (fun _ => S.start (S.pool_a _)) (fun n => (n rfl).elim)
    (fun i => S.I.down (S.weight_x i) (R.wx_min i)) ?_
  intro m le h g j
  rw [a_law]
  exact add_mem (S.I.mul (h _) (S.a1 _)) (S.I.sm _ (S.I.prod (S.b0 _) (S.c12 _)))

lemma e7 (g) : S.e g ∈ S.I 7 := by
  rw [← add_sub_cancel_right (S.e g) (S.a g),det]
  exact sub_mem (sub_mem (S.I.prod (S.b0 _) (S.c12 _)) (S.I.prod (S.a7 _) (S.e1 _))) (S.a7 _)

lemma cancel (g) : S.e g + S.a g ∈ S.I 12 := by
  rw [det]
  exact sub_mem (S.I.prod (S.b0 _) (S.c12 _)) (S.I.prod (S.a7 _) (S.e7 _))

lemma across : S.I.Across S.a := by
  refine ⟨S.ct_a,fun g => S.I.down (S.a7 _), fun g h => ?_⟩
  rw [a_law]
  exact add_mem (S.I.prod (S.a7 _) (S.a7 _)) (S.I.sm _ (S.I.prod (S.b0 _) (S.c12 _)))

lemma upper (n : E.NorthRow) : S.x 0 * S.y 0 + S.x 1 * S.y 1 ∈ S.I 9 := by
  have d := Water.dam R.gate S.across.neg S.across S.ct_b S.b0 S.pin_b (by
    intro g h
    rw [← E.north n,b_law,Pi.neg_apply,add_sub_add_right_eq_sub,← mul_sub,sub_neg_eq_add]
    exact S.I.prod (S.b0 _) (S.cancel _))
  rw [Fin.sum_univ_two, ← R.up_long n] at d
  change S.y 0 * (-S.x 0 - S.x 0) + S.y 1 * (-S.x 1 - S.x 1) ∈ S.I 9 at d
  apply S.I.cancel_two (two_ne E.odd)
  convert neg_mem d using 1
  ring

end Crew
end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Shift -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

namespace Crew
open Rotor Wash

variable {E : Face p} {R : Rotor E} {ι : Type} (S : Crew R ι)


def offset (_ : Crew R ι) (g : G p) := bias p g • (((p : ℕ) : ι → QL p))

lemma amp (n : E.SouthRow) (g) (x : ι → QL p) :
    E.sink g • x = χ p g • (x + x * S.offset g) := by
  rw [E.south n,mul_smul,tilt_eq,add_smul,one_smul,mul_comm (𝔭 p),mul_smul,
    offset,mul_smul_comm]
  rw [Algebra.smul_def (𝔭 p),𝔭,map_natCast,mul_comm (((p : ℕ) : ι → QL p))]

variable [Finite ι]

lemma offset_across : S.I.Across S.offset := by
  refine ⟨(bias_cont p).smul (continuous_const (y := ((p : ℕ) : ι → QL p))), fun _ => S.I.sm _ S.I.pval, fun g h => ?_⟩
  rw [diff_one]
  unfold offset
  rw [← sub_smul,← sub_smul,bias_mul,sub_sub,add_sub_cancel_left,mul_assoc,mul_smul]
  exact S.I.span (show 9 ≤ 6+6 by decide) _ (S.I.sm _ S.I.pval)

lemma offset_zero : S.offset (R.flat 0) - (((p : ℕ) : ι → QL p)) ∈ S.I 12 := by
  rw [← one_smul ℤ_[p] (((p : ℕ) : ι → QL p)),offset, ← sub_smul]
  exact S.I.redzero (by rw [map_sub,R.bias_flat,ite_eq_left rfl,map_one,sub_self]) S.I.pval

lemma offset_one : S.offset (R.flat 1) ∈ S.I 12 :=
  S.I.redzero (by rw [R.bias_flat,ite_eq_right one_ne_zero]) S.I.pval

lemma shifted (n : E.SouthRow) (g h) :
    diff (χ p) S.c g h -
      (S.c g * S.a h + χ p g • (S.c h * (S.offset - S.a) g)) ∈ S.I (12+9) := by
  have law := S.c_law g h
  rw [diff,S.amp n,S.amp n,sub_eq_iff_eq_add] at law
  rw [diff,law,add_assoc,add_sub_assoc,add_sub_add_left_eq_sub,
    ← smul_add, ← smul_sub, ← smul_sub,Pi.sub_apply]
  apply S.I.sm
  have first : S.c h * (S.e g + S.a g) ∈ S.I (12+9) :=
    S.I.prod (S.c12 _) (S.cancel _)
  have second : S.c h * S.e g * S.offset g ∈ S.I (12+9) :=
    S.I.prod (S.I.mul (S.c12 _) (S.e7 _)) (S.offset_across.start _)
  convert add_mem first second using 1
  ring

private lemma tail_alg {A : Type} [CommRing A] (v w x y o t u : A) :
    v*u - 2*(y*w) =
      (v*x + v*x - (v*(x - (o - x)) + w*(y - (t - y)))) - (v*(o-u)+w*t) := by ring

lemma lower (n : E.SouthRow) : S.w 0 * (((p : ℕ) : ι → QL p)) - 2 * (S.x 1 * S.w 1) ∈ S.I 21 := by
  have d := Water.dam R.gate S.across (S.offset_across.sub S.across)
    S.ct_c S.c12 S.pin_c (S.shifted n)
  rw [Fin.sum_univ_two, ← R.down_long n] at d
  rw [show (12:ℕ)+9 = 21 by rfl] at d
  change S.w 0 * (S.x 0 - (S.offset (R.flat 0) - S.x 0)) +
      S.w 1 * (S.x 1 - (S.offset (R.flat 1) - S.x 1)) ∈ S.I 21 at d
  have w0 := S.weight_w 0
  rw [ww,ite_eq_left rfl] at w0
  have m : S.w 0 * S.x 0 ∈ S.I 21 := S.I.prod w0 (S.a7 _)
  have p0 : S.w 0 * (S.offset (R.flat 0) - (((p : ℕ) : ι → QL p))) ∈ S.I 21 :=
    S.I.prod w0 S.offset_zero
  have p1 : S.w 1 * S.offset (R.flat 1) ∈ S.I 21 :=
    S.I.prod (S.c12 _) S.offset_one
  rw [tail_alg (S.w 0) (S.w 1) (S.x 0) (S.x 1)
    (S.offset (R.flat 0)) (S.offset (R.flat 1)) (((p : ℕ) : ι → QL p))]
  exact sub_mem (sub_mem (add_mem m m) d) (add_mem p0 p1)

end Crew
end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Harden -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

namespace Crew
open Rotor Wash

variable {E : Face p} {R : Rotor E} {ι : Type} (S : Crew R ι)
variable [Finite ι]

lemma forge (d e : ℕ) (eq : d+1 = e)
    (l m : Word R.Slot)
    (hl : R.weight.mass l = d) (hm : R.weight.mass m = d)
    (u v : ℤ_[p]ˣ)
    (h : (u : ℤ_[p]) • stain p S.coord l - (v : ℤ_[p]) • stain p S.coord m ∈ S.I e) :
    Dye p R.weight S.coord l m := by
  refine ⟨hl.trans hm.symm,u⁻¹*v,?_⟩
  rw [hl,eq]
  have t := S.I.sm (↑u⁻¹) h
  rw [smul_sub,smul_smul,smul_smul,Units.inv_mul,one_smul] at t
  exact t

private def half (R : Rotor E) (n : E.NorthRow) (i : Idx) :=
  some (R.x i) :: R.tail n i

private lemma north_mass (R : Rotor E) (n : E.NorthRow) (i : Idx) :
    R.weight.mass (half R n i) = 8 := by
  have ht : R.weight.mass (R.tail n i) = R.wy i := by
    unfold tail
    split
    · rename_i h
      rw [Weight.mass_nil,wy,ite_eq_left h]
    · rw [Weight.mass_cons,Weight.mass_nil,add_zero]; rfl
  rw [half,Weight.mass_cons,ht]
  exact R.budget_up i

omit [Finite ι] in
private lemma north_half (n : E.NorthRow) (i : Idx) :
    ∃ u : ℤ_[p]ˣ, (u : ℤ_[p]) • stain p S.coord (half R n i) = S.x i * S.y i := by
  rw [half,stain_cons,drop_some]
  unfold tail
  split
  · rename_i h
    refine ⟨(R.unit_block h).unit, ?_⟩
    rw [stain_nil,mul_one,y,S.ice_b h,mul_comm (S.x i),
      ← Algebra.smul_def,(R.unit_block h).unit_spec]
    rfl
  · exact ⟨1,by rw [stain_cons,stain_nil,mul_one,Units.val_one,one_smul]; rfl⟩

private lemma north_tie (n : E.NorthRow) :
    Dye p R.weight S.coord (half R n 0) (half R n 1) := by
  obtain ⟨u,hu⟩ := S.north_half n 0
  obtain ⟨v,hv⟩ := S.north_half n 1
  refine S.forge 8 9 rfl _ _ (north_mass ..) (north_mass ..) u (-v) ?_
  rw [Units.val_neg,neg_smul,sub_neg_eq_add,hu,hv]
  exact S.upper n

private lemma south_tie (n : E.SouthRow) :
    Dye p R.weight S.coord [some (R.w 0 (.inr n)),none]
      [some (R.x 1),some (R.w 1 (.inr n))] := by
  have u : IsUnit (2 : ℤ_[p]) := padic_unit_iff.mpr (by rw [map_ofNat]; exact two_ne E.odd)
  refine S.forge 20 21 rfl _ _ ?_ ?_ 1 u.unit ?_
  · rw [Weight.mass_cons,Weight.mass_cons,Weight.mass_nil,add_zero]
    change R.ww 0 + 6 = 20
    rw [ww,ite_eq_left rfl]
  · rw [Weight.mass_cons,Weight.mass_cons,Weight.mass_nil,add_zero]
    exact R.budget_down
  · simp only [stain_cons,stain_nil,mul_one,u.unit_spec,Units.val_one,one_smul]
    rw [Algebra.smul_def,map_ofNat]
    exact S.lower n

lemma sticks : R.floor.Stuck p R.weight S.coord := by
  rintro ⟨(_ | _),h⟩
  · exact S.south_tie h
  · exact S.north_tie h

end Crew
end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Pinning -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

namespace Rotor
variable {E : Face p} (R : Rotor E)

private lemma hi (E : Face p) (g : G p) (a b c : F p) :
    E.r.motion !![a,b;c,0] g 0 1 =
      a * E.r.rho g 0 1 + b * (E.β g - E.α g) := by
  rw [Resid.motion_apply,Matrix.sub_apply,mm,mm]
  change a*_ + b*E.β g - (E.α g * b + _*0) = _
  ring

private lemma lo (E : Face p) (g : G p) (a b c : F p) :
    E.r.motion !![a,b;c,0] g 1 0 = c * (E.α g - E.β g) := by
  rw [Resid.motion_apply,Matrix.sub_apply,mm,mm,E.upper]
  change c*E.α g + _*0 - (0*_ + E.β g * c) = _
  ring

lemma crew : ∃ b : Gauge E.r, ∃ S : Crew R (Lifting E.r), S.z = b.slice := by
  let K := {i // R.Ice i}
  let s : Bool ⊕ K → Spot (G p)
    | .inl true => ⟨tau p,0,1⟩
    | .inl false => ⟨tau p,1,0⟩
    | .inr i => ⟨R.up i,0,1⟩
  let t : Bool ⊕ K → ℤ_[p]
    | .inl _ => 0
    | .inr i => R.block i * E.βz (R.up i)
  have ht : ∀ j, 𝔯 p (t j) = (s j).atMat E.r.rho := by
    rintro ((_ | _) | i)
    · exact (map_zero _).trans (E.upper _).symm
    · exact (map_zero _).trans E.diagonal.symm
    · dsimp only [t]
      rw [map_mul,red_block,E.redβ,Face.run,mul_assoc,char_cancel',mul_one]
      rfl
  have surj : Surjective fun x j => (s j).atMat (E.r.motion x) := by
    intro v
    let d (g) := E.β g - E.α g
    let b := v (.inl true) / d (tau p)
    let c := v (.inl false) / (E.α (tau p) - E.β (tau p))
    obtain ⟨a,ha⟩ : ∃ a, ∀ i : K, a * E.r.rho (R.up i) 0 1 + b * d (R.up i) = v (.inr i) := by
      rcases isEmpty_or_nonempty K with _|⟨⟨i⟩⟩
      · exact ⟨0,isEmptyElim⟩
      refine ⟨(v (.inr i) - b * d (R.up i)) / E.r.rho (R.up i) 0 1, fun j => ?_⟩
      obtain rfl : i = j := Subtype.ext (R.unique i.property j.property)
      have ne := (E.run_zero _).not.mp i.property
      rw [div_mul_cancel₀ _ ne,sub_add_cancel]
    refine ⟨!![a,b;c,0], funext ?_⟩
    rintro ((_ | _) | i) <;> dsimp only [s,Spot.atMat]
    · rw [lo]
      exact div_mul_cancel₀ _ (sub_ne_zero.mpr E.ne_tau)
    · rw [hi,E.diagonal,mul_zero,zero_add]
      exact div_mul_cancel₀ _ (sub_ne_zero.mpr E.ne_tau.symm)
    · rw [hi]
      exact ha i
  obtain ⟨b,hb⟩ := gauge_selector E.r s t ht surj
  exact ⟨b,⟨b.slice,
    fun k => (hb k (.inl true)).trans (map_zero _),
    fun k => (hb k (.inl false)).trans (map_zero _),
    fun h k => hb k (.inr ⟨_,h⟩)⟩,rfl⟩

end Rotor
end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Facet -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

private lemma done_diag (goal : ∀ s : Face p, HasChart s.r) (r : LRes p p)
    (hw : ∀ g ∈ wild p, r.rho g 1 0 = 0)
    (ht : r.rho (tau p) 1 0 = 0) (hu : r.rho (tau p) 0 1 = 0)
    (hp : 2 < (p : ℕ)) : HasChart r := by
  have hf : r.rho (frob p) 1 0 = 0 :=
    (commute_diagonal ht hu (pair_ne hp r ht) (by
      rw [← map_mul, frob_mul_tau, map_mul, map_pow, diagonal_pow ht hu])).1
  have one : r.rho 1 1 0 = 0 := by rw [map_one]; rfl
  let S : Subgroup (G p) :=
    { carrier := {g | r.rho g 1 0 = 0}
      one_mem' := one
      mul_mem' := fun {g h} (hg : r.rho g 1 0 = 0) (hh : r.rho h 1 0 = 0) =>
        show r.rho (g*h) 1 0 = 0 by rw [map_mul,mm,hg,hh,zero_mul,mul_zero,add_zero]
      inv_mem' := fun {g} (hg : r.rho g 1 0 = 0) =>
        show r.rho g⁻¹ 1 0 = 0 by
          have ne := char_ne (ω p) g
          rw [← pair_eq r hg,mul_ne_zero_iff] at ne
          have hz : r.rho (g*g⁻¹) 1 0 = 0 := by rw [mul_inv_cancel]; exact one
          rw [map_mul,mm,hg,zero_mul,zero_add] at hz
          exact (mul_eq_zero.mp hz).resolve_left ne.2 }

  have hc : IsClosed (S : Set (G p)) :=
    isClosed_eq (r.continuous.matrix_elem 1 0) continuous_const
  have he := gloc_generates p S hc hw ht hf
  exact goal ⟨hp,r,fun g => show g ∈ S by rw [he]; trivial,hu⟩

lemma done_upper (hp : 2 < (p : ℕ)) (goal : ∀ s : Face p, HasChart s.r) (r : LRes p p)
    (hw : ∀ g ∈ wild p, r.rho g 1 0 = 0)
    (ht : r.rho (tau p) 1 0 = 0) : HasChart r := by
  let T := r.rho (tau p)
  let t := T 0 1 / (T 0 0 - T 1 1)
  let U : Mat (F p) := !![1,t;0,1]
  have hdet : U.det = 1 := by simp [U,Matrix.det_fin_two]
  obtain ⟨u,hu⟩ : IsUnit U := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hdet]; exact isUnit_one)
  let s : LRes p p := r.tilt u
  have slide (g) : s.rho g * U = U * r.rho g := by
    rw [← hu]
    exact turn_slide u _
  have same (g) : s.rho g 1 0 = r.rho g 1 0 := by
    simpa [mm,U] using entry_eq (slide g) 1 0
  apply HasChart.of_tilt r u
  refine done_diag goal s (fun g hg => (same g).trans (hw g hg))
    ((same _).trans ht) ?_ hp

  have first : s.rho (tau p) 0 0 = r.rho (tau p) 0 0 := by
    simpa [mm,U,ht] using entry_eq (slide (tau p)) 0 0
  have he : T 0 0 * t + s.rho (tau p) 0 1 = T 0 1 + t * T 1 1 := by
    simpa [mm,U,first] using entry_eq (slide (tau p)) 0 1
  have div : t * (T 0 0 - T 1 1) = T 0 1 :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr (pair_ne hp r ht))
  rw [← div,mul_sub,sub_add_cancel,mul_comm] at he
  exact (add_eq_left).mp he

abbrev Vec (p : Nat.Primes) := Fin 2 → F p

open scoped Matrix

lemma align (r : LRes p p) {v : Vec p} (hv : v ≠ 0) :
    ∃ u : (Mat (F p))ˣ, ∀ g a, r.rho g *ᵥ v = (a : F p) • v →
      (r.tilt u).rho g 0 0 = a ∧ (r.tilt u).rho g 1 0 = 0 := by
  obtain ⟨b,c,h⟩ : ∃ b c, v 0 * c - b * v 1 ≠ 0 := by
    by_contra! hn
    apply hv
    funext i
    fin_cases i
    · simpa using hn 0 1
    · simpa using hn 1 0
  let M : Mat (F p) := !![v 0,b;v 1,c]
  have det : M.det ≠ 0 := by rw [Matrix.det_fin_two]; exact h
  obtain ⟨m,e⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det)
  let u := m⁻¹
  have col : m.val *ᵥ Pi.single 0 1 = v := by
    rw [Matrix.mulVec_single_one,e]
    funext i
    fin_cases i <;> rfl
  have he : u.val *ᵥ v = Pi.single 0 1 :=
    calc
      _ = u.val *ᵥ m.val *ᵥ Pi.single 0 1 := by rw [col]
      _ = _ := by rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

  refine ⟨u,fun g a hg => ?_⟩
  have e' : (r.tilt u).rho g *ᵥ Pi.single 0 1 = a • Pi.single 0 1 := by
    rw [← he, Matrix.mulVec_mulVec, Resid.tilt_rho, turn_slide, ← Matrix.mulVec_mulVec,
        hg, Matrix.mulVec_smul]
  rw [Matrix.mulVec_single_one] at e'
  exact ⟨by simpa using congrFun e' 0, by simpa using congrFun e' 1⟩

end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Rough -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

open scoped Matrix

private lemma wild_vec (r : LRes p p) :
    ∃ v : Vec p, v ≠ 0 ∧ ∀ g ∈ wild p, r.rho g *ᵥ v = v := by
  let f := r.rho.toHomUnits
  let H := (wild p).map f
  let : MulAction H (Vec p) :=
    { smul := fun h v => h.val.val *ᵥ v
      one_smul := fun v => Matrix.one_mulVec v
      mul_smul := fun g h v => (Matrix.mulVec_mulVec v g.val.val h.val.val).symm }
  have h0 : (0 : Vec p) ∈ MulAction.fixedPoints H (Vec p) :=
    fun h => Matrix.mulVec_zero _
  have hc : Continuous f := by
    exact Units.continuous_iff.mpr ⟨r.continuous,r.continuous.comp continuous_inv⟩
  have pgrp : IsPGroup p H := wild_image_pro_p f hc

  have hd : (p : ℕ) ∣ Nat.card (Vec p) := by
    rw [Vec,Nat.card_fun,Thin.card_p,Nat.card_fin,sq]
    exact dvd_mul_right _ _
  obtain ⟨v,hv,ne⟩ := pgrp.exists_fixed_point_of_prime_dvd_card_of_fixed_point _ hd h0
  exact ⟨v,ne.symm, fun g hg => hv ⟨f g,g,hg,rfl⟩⟩

private lemma wild_triang (r : LRes p p) (nt : ¬ r.Tame)
    (h : ∀ g ∈ wild p, r.rho g 0 0 = 1 ∧ r.rho g 1 0 = 0)
    (t : G p) : r.rho t 1 0 = 0 := by
  by_contra ne
  apply nt
  intro g hg
  obtain ⟨a,b⟩ := h g hg
  have d : r.rho g 1 1 = 1 := by
    have := pair_eq r b
    rwa [a,one_mul,ω_wild hg] at this
  let k := t⁻¹*g*t
  have hk : k ∈ wild p := by
    simpa only [k,inv_inv] using (inferInstance : (wild p).Normal).conj_mem g hg t⁻¹
  have eq : r.rho g * r.rho t = r.rho t * r.rho k := by
    rw [← map_mul,← map_mul]
    dsimp [k]
    rw [mul_assoc t⁻¹, mul_inv_cancel_left]

  have c : r.rho g 0 1 = 0 := by
    have := entry_eq eq 0 0
    rw [mm,mm,a,one_mul,(h k hk).1,(h k hk).2,mul_one,mul_zero,add_right_inj] at this
    exact (mul_eq_zero.mp this).resolve_right ne
  ext i j
  fin_cases i <;> fin_cases j
  · exact a
  · exact c
  · exact b
  · exact d

lemma done_wild (hp : 2 < (p : ℕ)) (goal : ∀ s : Face p, HasChart s.r)
    (r : LRes p p) (nt : ¬ r.Tame) : HasChart r := by
  obtain ⟨v,ne,hv⟩ := wild_vec r
  obtain ⟨u,hu⟩ := align r ne
  let s : LRes p p := r.tilt u
  have hun := wild_triang s (fun h => nt ((r.tilt_tame u).mp h))
    (fun g hg => hu g 1 (by rw [one_smul,hv g hg]))
  exact HasChart.of_tilt r u (done_upper hp goal s (fun g _ => hun g) (hun _))

end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Polished -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

open scoped Matrix

private lemma scalar {T S : Mat (F p)} (h : T*S = 1) :
    T + T.det • S = T.trace • 1 := by
  have e := congrArg (· * S) (Matrix.adjugate_mul T)
  change (_ * T) * S = (_ • (1 : Mat (F p))) * S at e
  rw [mul_assoc,h,mul_one,smul_mul_assoc,one_mul] at e
  rw [← e, Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [add_comm]

private lemma eigen (T S X : Mat (F p)) (h : T*S = 1) (h' : S*T = 1)
    (w : F p) (hd : T.det = w) (hw : w ≠ 1) (ne : X ≠ 0)
    (eq : T * X = w • (X * T)) :
    ∃ (v : Vec p) (a : F p), v ≠ 0 ∧ T *ᵥ v = a • v := by
  have s : w • (S * X) = X * S := by
    have := congrArg (fun z => S * z * S) eq
    rw [← mul_assoc S T, h', one_mul, mul_smul_comm, smul_mul_assoc,
        mul_assoc, mul_assoc X, h, mul_one] at this
    exact this.symm
  have e : w • (X*T) + X*S = X*T + w • (X*S) := by
    have c := scalar h
    rw [hd] at c
    have central : (T+w • S)*X = X*(T+w • S) := by
      rw [c,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
    rwa [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,eq,s] at central

  have xt : X*T = X*S := by
    refine smul_right_injective _ (sub_ne_zero.mpr hw) ?_
    beta_reduce
    rw [sub_smul,sub_smul,one_smul,one_smul, sub_eq_sub_iff_add_eq_add]
    exact e.trans (add_comm _ _)
  have tm : X * ((T-1) * (T+1)) = 0 := by
    have sq : (T-1) * (T+1) = T*T - 1 := by
      rw [sub_mul, mul_add, mul_one, one_mul]
      abel
    rw [sq,mul_sub, ← mul_assoc,xt,mul_assoc,h',sub_self]
  have det0 : ((T-1) * (T+1)).det = 0 := by
    by_contra hz
    exact ne (((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz)).mul_left_eq_zero.mp tm)
  rw [Matrix.det_mul,mul_eq_zero] at det0
  rcases det0 with z | z
  · obtain ⟨v,hv,e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr z
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at e
    exact ⟨v,1,hv,by rw [e,one_smul]⟩
  · obtain ⟨v,hv,e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr z
    rw [Matrix.add_mulVec, Matrix.one_mulVec, ← eq_neg_iff_add_eq_zero] at e
    exact ⟨v,-1,hv,by rw [e,neg_one_smul]⟩

theorem suffice_face (hp : 2 < (p : ℕ)) (goal : ∀ s : Face p, HasChart s.r)
    (r : LRes p p) : HasChart r := by
  by_cases ht : r.Tame
  swap
  · exact done_wild hp goal r ht
  have hw : ∀ g ∈ wild p, r.adj g = 1 := by
    intro g hg
    refine LinearMap.ext fun x => Subtype.ext ?_
    rw [r.adj_val,ht g hg,ht _ (inv_mem hg),one_mul,mul_one]
    rfl
  obtain ⟨D,hD⟩ := Dust.find r.adj
    (fun v s => (isOpen_discrete s).preimage (r.adj_continuous v)) hw
  by_cases top : ∀ x, D.Top x → x = 0
  · apply HasChart.of_cocycles
    have count := D.count_no_top top
    rw [finrank_sl] at count
    have ok (x : r.cocycles) : D.Fleck x.val := by
      have hx := r.mem_cocycles.mp x.property
      exact ⟨fun s => (isOpen_discrete s).preimage hx.1, fun g h => by rw [hD]; exact hx.2 _ _⟩
    exact count.inj (fun x => ⟨_,ok x⟩)
      (fun _ _ e => Subtype.ext (congrArg (fun v : Subtype D.Fleck => v.val) e))

  push Not at top
  obtain ⟨X,hx,ne⟩ := top
  let t := tau p
  have eq : r.rho t * X.val = ω p t • (X.val * r.rho t) := by
    rw [← r.adj_val_mul, ← hD, hx, Submodule.coe_smul_of_tower, smul_mul_assoc]
  have mul : r.rho t * r.rho t⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have mul' : r.rho t⁻¹ * r.rho t = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  obtain ⟨v,a,hv,he⟩ := eigen _ _ X.val mul mul' _ (det_eq r t) (ω_tau hp)
    (fun e => ne (Subtype.ext e)) eq
  obtain ⟨u,hu⟩ := align r hv
  apply HasChart.of_tilt r u
  exact done_upper hp goal (r.tilt u)
    (fun g hg => (hu g 1 (by rw [ht g hg, Matrix.one_mulVec, one_smul])).2)
    (hu t a he).2

end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Pit.Chart -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

theorem Face.hasChart (E : Face p) : HasChart E.r := by
  obtain ⟨R⟩ := rotor E
  obtain ⟨b,S,hS⟩ := R.crew
  obtain ⟨c,hc⟩ := R.floor.page R.weight _ R.space
  refine ⟨b, ⟨{
    Index := R.Slot
    Labels := Fin (E.r.h0 + 3)
    finiteIndex := inferInstance
    finiteLabels := inferInstance
    dim := by rw [Nat.card_fin,ite_eq_left rfl]
    tone := ⟨R.weight,c⟩
    clear := fun ne => (ne rfl).elim
    coord := S.coord
    small := fun _ i => S.coord_small i _
    generation := ?_
    ties := ?_
  }⟩⟩
  · intro ι _ z _ P
    rw [← hS]
    have eq (i) : S.coord i ∘ z = (S.pull z).coord i := congrFun (S.pull_coord z) i
    simp only [eq]
    exact (S.pull z).generation P
  · intro ι _ z _
    rw [S.pull_coord]
    exact hc (S.pull z).sticks

theorem odd_hasChart (hp : 2 < (p : ℕ)) (r : LRes p p) : HasChart r :=
  suffice_face hp Face.hasChart r

theorem atP : AtP where
  chart hp r := odd_hasChart (by omega) r

end OAI.NumberTheory.RankCircuits.XL.Pit
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Quasi.Weights -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open UpperHalfPlane Filter Topology

open Poch

private lemma cancel {f g : ℂ → ℂ} {a} (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a)
    (eq : ∀ᶠ z in 𝓝 a, z*f z = z*g z) : f a = g a := by
  have neq : ∀ᶠ z in 𝓝[≠] a, z ≠ 0 := by
    by_cases h : a = 0
    · subst a; exact self_mem_nhdsWithin
    exact (eventually_ne_nhds h).filter_mono nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_eventuallyEq
    (hf.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] a ≤ _))
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [neq, eq.filter_mono nhdsWithin_le_nhds] with z h e
  exact mul_left_cancel₀ h e

private def slopes : LambertData where
  R q := deriv (H q)
  S q := deriv (R q)
  analytic_R hu := (H_joint hu.1 (P_ne hu.1 hu.2)).deriv
  analytic_S hu := (R_joint hu.1 (P_ne hu.1 hu.2)).deriv
  recur_R {q u} hu := by
    have ne := P_ne hu.1 hu.2
    obtain ⟨h1, h2⟩ := ne_next hu.1 ne
    refine cancel (g := fun z ↦ 1/(1-z)^2 + q * deriv (H q) (z*q))
      (H_joint hu.1 ne).deriv.slice
      ?_ ?_
    · apply AnalyticAt.add
      · have ha : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) u := analyticAt_const
        have hb : AnalyticAt ℂ (fun z : ℂ => (1 : ℂ) - z) u := ha.sub analyticAt_id
        have hc : AnalyticAt ℂ (fun z : ℂ => ((1 : ℂ) - z) ^ 2) u := hb.pow 2
        exact ha.div hc (pow_ne_zero 2 h1)
      · have hq : AnalyticAt ℂ (fun z : ℂ => z * q) u := analyticAt_id.mul analyticAt_const
        exact analyticAt_const.mul ((H_joint hu.1 h2).deriv.slice.comp (f := fun z => z * q) hq)
    filter_upwards [(P_joint hu.1 u).slice.continuousAt.eventually_ne ne] with z hz
    calc
      _ = _ := R_rec hu.1 hz
      _ = _ := by rw [r, R]; ring
  recur_S {q u} hu := by
    have ne := P_ne hu.1 hu.2
    obtain ⟨h1, h2⟩ := ne_next hu.1 ne
    refine cancel (g := fun z ↦ (1+z)/(1-z)^3 + q * deriv (R q) (z*q))
      (R_joint hu.1 ne).deriv.slice
      ?_ ?_
    · apply AnalyticAt.add
      · have ha : AnalyticAt ℂ (fun z : ℂ => (1 : ℂ) + z) u := analyticAt_const.add analyticAt_id
        have hb : AnalyticAt ℂ (fun z : ℂ => (1 : ℂ) - z) u := analyticAt_const.sub analyticAt_id
        have hc : AnalyticAt ℂ (fun z : ℂ => ((1 : ℂ) - z) ^ 3) u := hb.pow 3
        exact ha.div hc (pow_ne_zero 3 h1)
      · have hq : AnalyticAt ℂ (fun z : ℂ => z * q) u := analyticAt_id.mul analyticAt_const
        exact analyticAt_const.mul ((R_joint hu.1 h2).deriv.slice.comp (f := fun z => z * q) hq)
    filter_upwards [(P_joint hu.1 u).slice.continuousAt.eventually_ne ne] with z hz
    calc
      _ = _ := S_rec hu.1 hz
      _ = _ := by rw [s, S]; ring

theorem weighted : Weighted where
  analytic_X h := (X_joint h).ana.div_const
  analytic_Y h := (Y_joint h).ana.div_const
  lambert := by
    refine ⟨slopes, ?_⟩
    intro τ t q u v hq hu e huv hv
    change ex τ = q at hq
    change ex t = u at hu
    subst hq; subst hu
    have eh : v = ex (τ-t) := by rw [ex_sub, eq_div_iff (ex_ne _), mul_comm, e]
    subst v
    have h : t ∉ lat τ := by
      rw [← theta_zero_iff]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (ex_ne _) (P_ne huv.1 huv.2))
        (P_ne hv.1 hv.2)) (theta_den τ)
    refine ⟨h, ?_, ?_⟩
    · rw [weierX, X_formula h, eta_diag, div_eq_iff (pow_ne_zero _ tatePeriod_ne_zero)]
      simp only [R, LambertData.X, slopes]
      ring
    · rw [weierY, Y_formula h, mul_div_cancel_left₀ _ (pow_ne_zero _ tatePeriod_ne_zero)]
      rfl

end OAI.NumberTheory.RankCircuits.XL.Quasi
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Quasi.Glint -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open UpperHalfPlane Filter Topology
open scoped MatrixGroups

variable {τ : ℍ} {z : ℂ}

private lemma shift (f : ℂ → ℂ) (w c : ℂ) (hw : w ∈ lat τ)
    (h : ∀ z, z ∉ lat τ → f (z+w) = f z + c) (a : ℤ) (hz : z ∉ lat τ) :
    f (z + a*w) = f z + a*c := by
  have off (a : ℤ) : z + a*w ∉ lat τ :=
    off_add hz (by simpa using (lat τ).smul_mem a hw)
  induction a using Int.induction_on with
  | zero => simp
  | succ i ih =>
    simp only [Int.cast_add, Int.cast_one]
    rw [add_mul, one_mul, ← add_assoc, h _ (off i), ih]; ring
  | pred i ih =>
    have h := h _ (off (-(i:ℤ)-1))
    rw [show z + ((-(i:ℤ)-1:ℤ):ℂ)*w + w = z + ((-(i:ℤ):ℤ):ℂ)*w by push_cast; ring, ih] at h
    push_cast at *
    linear_combination -h

lemma L_add (hz : z ∉ lat τ) (a b : ℤ) :
    L τ (z + (a*(τ:ℂ) + b)) = L τ z - a*(tatePeriod) := by
  have u := shift (L τ) τ (-(tatePeriod)) (tau_mem τ) (fun z hz => by rw [L_tau hz]; ring) a hz
  have v := shift (L τ) 1 0 (one_lat τ) (fun z hz => by rw [L_one hz, add_zero]) b
    (off_add hz (by simpa using (lat τ).smul_mem a (tau_mem τ)))
  rw [u, mul_one] at v
  rw [← add_assoc, v]; ring

lemma denom_identity (γ : SL(2,ℤ)) (τ : ℍ) :
    denom γ τ * (γ 0 0 : ℂ) - (γ 1 0 : ℂ) * denom γ τ * ((γ • τ : ℍ):ℂ) = 1 := by
  rw [mul_assoc, MixedTate.Elliptic.denom_mul, denom_SL]
  have h := γ.property
  rw [Matrix.det_fin_two] at h
  have h := congrArg (Int.cast : ℤ → ℂ) h
  push_cast at h
  linear_combination h

lemma L_covary (γ : SL(2,ℤ)) (hz : z ∉ lat (γ • τ)) :
    L (γ • τ : ℍ) z = denom γ τ * L τ (denom γ τ * z) + (tatePeriod) * γ 1 0 * denom γ τ * z := by
  let v := γ • τ
  let d := denom γ τ
  let f x := L v x - d * L τ (d*x) - (tatePeriod) * γ 1 0 * d * x
  have off (x : ℂ) (hx : x ∉ lat v) : d*x ∉ lat τ := mt ((std_scale γ τ).mem x).mp hx
  have τp : Per f v := by
    intro y
    filter_upwards [punct_off (stdPair v) y] with x hx
    unfold f
    rw [L_tau hx, mul_add d, show d*(v:ℂ) = _ from MixedTate.Elliptic.denom_mul γ τ,
      L_add (off x hx)]
    unfold v d
    linear_combination (tatePeriod) * denom_identity γ τ
  have one : Per f 1 := by
    intro y
    filter_upwards [punct_off (stdPair v) y] with x hx
    unfold f
    rw [L_one hx, mul_add d, show d*1 = _ from (mul_one d).trans (denom_SL γ τ),
      L_add (off x hx)]
    ring
  have an (x : ℂ) (hx : x ∉ lat v) : AnalyticAt ℂ f x :=
    (((L_joint hx).slice).sub (analyticAt_const.mul
      ((L_joint (off x hx)).slice.comp (f := fun x => d*x) (by fun_prop)))).sub (by fun_prop)
  let g x := L0 v x - d * L0 τ (d*x) - (tatePeriod) * γ 1 0 * d * x
  have ag : AnalyticAt ℂ g 0 := by
    have : AnalyticAt ℂ (L0 τ) (d*0) := by simpa using (L0_joint τ).slice
    exact (((L0_joint v).slice).sub (analyticAt_const.mul
      (this.comp (f := fun x => d*x) (by fun_prop)))).sub (by fun_prop)
  have eq : f =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [punct_off (stdPair v) 0] with x hx
    have dn : d ≠ 0 := denom_ne_zero _ _
    unfold f g
    rw [L_regular hx, L_regular (off x hx), mul_add d, ← mul_div_assoc, mul_div_mul_left _ _ dn]
    ring
  have h := elliptic_const (stdPair v) τp one (ext_lattice (L := stdPair v) τp one ⟨g,ag,eq⟩
    (fun x hx => .analytic (an x hx))) z 0
  rw [fill_apply (an z hz).continuousAt, fill_of_eq ag.continuousAt eq] at h
  unfold f g v d at h
  rw [mul_zero, L0_zero, L0_zero] at h
  linear_combination h

variable {N : ℕ} {s : ZMod N}

def knot (s b : ZMod N) (τ : ℍ) : ℂ :=
  (s.val*(τ:ℂ) + b.val)/N

def flick (s b : ZMod N) (τ : ℍ) (z : ℂ) : ℂ :=
  -(L τ (knot s b τ + z/(tatePeriod))/(tatePeriod)) - s.val/(N:ℂ)

def glint (s b : ZMod N) (τ : ℍ) : ℂ → ℂ :=
  flick s b (times N τ)

variable [NeZero N]

lemma knot_off (hs : s ≠ 0) (b) (τ : ℍ) : knot s b τ ∉ lat τ := by
  have h := tors_mem τ s.val b.val N (by exact_mod_cast NeZero.ne N)
  push_cast at h
  intro e
  apply hs
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd s.val N).mpr (h.mp e).1

lemma nearby_knot (hs : s ≠ 0) (b) (τ : ℍ) (d : ℂ) :
    ∀ᶠ z in 𝓝 (0 : ℂ), knot s b τ + d*z/(tatePeriod) ∉ lat τ := by
  have h : Continuous (fun z => knot s b τ + d*z/(tatePeriod)) := by fun_prop
  exact (h.continuousAt (x:=0)).eventually (by simpa using off_lat (knot_off hs b τ))

lemma glint_analytic (hs : s ≠ 0) (b) (τ : ℍ) : AnalyticAt ℂ (glint s b τ) 0 := by
  unfold glint flick
  exact ((((L_joint (by simpa using knot_off hs b (times N τ))).slice.comp
    (f := fun z => knot s b (times N τ) + z/(tatePeriod)) (by fun_prop)).div_const).neg).sub
      analyticAt_const

private lemma carry (s b t : ZMod N) (a c : ℤ) (h : s*a + b*c = t) :
    ∃ m : ℤ, (s.val : ℂ)*a + b.val*c = t.val + (N : ℂ)*m := by
  obtain ⟨m,e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd
    (s.val*a + b.val*c - t.val) N).mp (by simp [h])
  exact ⟨m, by exact_mod_cast show (s.val:ℤ)*a + b.val*c = t.val + (N:ℤ)*m by omega⟩

lemma flick_covary (γ : SL(2,ℤ)) (τ : ℍ) (hs : s ≠ 0) (b t k : ZMod N) (ht : t ≠ 0)
    (e : s * γ 0 0 + b * γ 1 0 = t) (g : s * γ 0 1 + b * γ 1 1 = k) :
    flick s b (γ • τ) =ᶠ[𝓝 0] fun z =>
      denom γ τ * flick t k τ (denom γ τ * z) - γ 1 0 * denom γ τ * z / (tatePeriod) := by
  obtain ⟨m,hm⟩ := carry _ _ _ _ _ e
  obtain ⟨n,hn⟩ := carry _ _ _ _ _ g
  let d := denom γ τ
  have nz : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have map : d * knot s b (γ • τ) = knot t k τ + (m*(τ:ℂ)+n) := by
    unfold knot d
    field_simp
    linear_combination s.val * MixedTate.Elliptic.denom_mul γ τ + b.val * denom_SL γ τ + (τ:ℂ)*hm + hn
  have anomaly :
      d * m + d * t.val / N - s.val / (N:ℂ) = γ 1 0 * d * knot s b (γ • τ) := by
    unfold knot d
    field_simp
    linear_combination -denom γ τ * hm + s.val * denom_identity γ τ
  filter_upwards [nearby_knot hs b (γ • τ) 1, nearby_knot ht k τ d] with z hz hz'
  rw [one_mul] at hz
  have v : denom γ τ * (knot s b (γ • τ) + z / (tatePeriod)) =
      knot t k τ + d*z/(tatePeriod) + (m*(τ:ℂ)+n) := by
    rw [mul_add, map]; unfold d; ring
  unfold flick
  rw [L_covary γ hz, v, L_add hz', add_div]
  rw [mul_assoc (tatePeriod), mul_assoc (tatePeriod), mul_div_cancel_left₀ _ tatePeriod_ne_zero]
  rw [mul_sub _ _ ((m:ℂ)*(tatePeriod)), ← mul_assoc _ (m:ℂ), sub_div, mul_div_cancel_right₀ _ tatePeriod_ne_zero]
  unfold d at *
  linear_combination anomaly

lemma glint_covary (γ : SL(2,ℤ)) (τ : ℍ) (c : ℤ) (hc : γ 1 0 = N*c)
    (hs : s ≠ 0) (b t k : ZMod N) (ht : t ≠ 0)
    (e : s * γ 0 0 + b * c = t) (g : b * γ 1 1 = k) :
    glint s b (γ • τ) =ᶠ[𝓝 0] fun z =>
      denom γ τ * glint t k τ (denom γ τ * z) - c * denom γ τ * z / (tatePeriod) := by
  let A : SL(2,ℤ) := ⟨!![γ 0 0, N * γ 0 1; c, γ 1 1], by
    have h := γ.property
    rw [Matrix.det_fin_two, hc] at h
    rw [Matrix.det_fin_two]
    change γ 0 0 * γ 1 1 - (N:ℤ)*γ 0 1*c = _
    linear_combination h⟩
  have de : denom A (times N τ) = denom γ τ := by
    rw [denom_SL, denom_SL, coe_times (NeZero.pos N), hc]
    change (c:ℂ) * _ + γ 1 1 = _
    push_cast; ring
  have z : times N (γ • τ) = A • times N τ := by
    apply UpperHalfPlane.ext
    apply mul_left_cancel₀ (denom_ne_zero A (times N τ))
    rw [MixedTate.Elliptic.denom_mul, de, coe_times (NeZero.pos N), mul_left_comm,
      MixedTate.Elliptic.denom_mul, coe_times (NeZero.pos N)]
    change _ = (γ 0 0 : ℂ) * _ + ((N * γ 0 1 : ℤ) : ℂ)
    push_cast; ring
  unfold glint
  rw [z, ← de]
  refine flick_covary A _ hs b t k ht e ?_
  change s * ((N * γ 0 1 : ℤ) : ZMod N) + b * γ 1 1 = k
  simp [g]

lemma jet_rescale {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (c : ℂ) (i : ℕ) :
    iteratedDeriv i (fun z => f (c*z)) 0 = c^i * iteratedDeriv i f 0 := by
  induction i generalizing f with
  | zero => simp
  | succ i ih =>
    have e : deriv (fun z => f (c*z)) =ᶠ[𝓝 0] fun z => c * deriv f (c*z) := by
      have hc : Tendsto (c * ·) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id (α := ℂ) (x := 𝓝 0)).const_mul c
      filter_upwards [hc.eventually hf.eventually_analyticAt] with z hz
      rw [mul_comm]
      simpa using! (hz.differentiableAt.hasDerivAt.comp z ((hasDerivAt_id' z).const_mul c)).deriv
    rw [iteratedDeriv_succ', iteratedDeriv_succ', e.iteratedDeriv_eq,
      iteratedDeriv_const_mul_field, ih hf.deriv, pow_succ', mul_assoc]

open CongruenceSubgroup

def gleam (s b : ZMod N) (i : ℕ) (τ : ℍ) := iteratedDeriv i (glint s b τ) 0

omit [NeZero N] in
lemma top_ne (γ : SL(2,ℤ)) (h : γ ∈ Gamma0 N) (hs : s ≠ 0) :
    (γ 0 0 : ZMod N) * s ≠ 0 := by
  have d := congrArg (Int.cast : ℤ → ZMod N) γ.property
  rw [Matrix.det_fin_two] at d
  push_cast at d
  rw [Gamma0_mem.mp h, mul_zero, sub_zero, mul_comm] at d
  intro e
  exact hs (by rw [← one_mul s, ← d, mul_assoc, e, mul_zero])

lemma gleam_zero (γ : SL(2,ℤ)) (τ : ℍ) (h : γ ∈ Gamma0 N) (hs : s ≠ 0) :
    gleam s 0 0 (γ • τ) = denom γ τ * gleam ((γ 0 0 : ZMod N) * s) 0 0 τ := by
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (Gamma0_mem.mp h)
  simpa [gleam] using (glint_covary γ τ c hc hs 0 _ 0 (top_ne γ h hs)
    (by ring) (zero_mul _)).self_of_nhds

lemma gleam_diff (γ : SL(2,ℤ)) (τ : ℍ) (h : γ ∈ Gamma1 (N^2)) (hs : s ≠ 0)
    (b : ZMod N) (i : ℕ) :
    gleam s b i (γ • τ) - gleam s 0 i (γ • τ) =
      (denom γ τ)^(i+1) * (gleam s b i τ - gleam s 0 i τ) := by
  obtain ⟨a,d,e⟩ := (Gamma1_mem ..).mp h
  let x := ZMod.castHom (show N ∣ N^2 by exact dvd_pow_self _ (by decide)) (ZMod N)
  have a := congrArg x a
  have d := congrArg x d
  rw [map_intCast, map_one] at a d
  obtain ⟨r,hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e
  have hc : γ 1 0 = N*(N*r) := by rw [hr]; push_cast; ring
  have cov (b) := glint_covary γ τ _ hc hs b s b hs (by simp [a]) (by rw [d, mul_one])
  let f τ := glint s b τ - glint s 0 τ
  have g (τ) : gleam s b i τ - gleam s 0 i τ = iteratedDeriv i (f τ) 0 :=
    (iteratedDeriv_sub ((glint_analytic hs b τ).contDiffAt)
      (glint_analytic hs 0 τ).contDiffAt).symm
  have e' : f (γ • τ) =ᶠ[𝓝 0] fun z => denom γ τ * f τ (denom γ τ * z) := by
    filter_upwards [cov b, cov 0] with z v w
    simp only [f, Pi.sub_apply, v, w]
    ring
  have an : AnalyticAt ℂ (f τ) 0 := (glint_analytic hs b τ).sub (glint_analytic hs 0 τ)
  rw [g, g, e'.iteratedDeriv_eq, iteratedDeriv_const_mul_field, jet_rescale an,
    pow_succ', mul_assoc]

end OAI.NumberTheory.RankCircuits.XL.Quasi
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Quasi.Moderate -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi


open UpperHalfPlane hiding I
open CongruenceSubgroup PowerSeries Complex ModularForm
open scoped MatrixGroups Real Manifold Topology


open Filter Function Asymptotics

def Moderate (f : ℍ → ℂ) : Prop :=
  ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (z : ℍ) (Y : ℝ), 1 ≤ Y → z.im⁻¹ ≤ Y → ‖f z‖ ≤ C * Y^d

namespace Moderate

variable {f g : ℍ → ℂ}

lemma sub (hf : Moderate f) (hg : Moderate g) : Moderate (f-g) := by
  obtain ⟨d,C,hC,b⟩ := hf
  obtain ⟨e,D,hD,c⟩ := hg
  refine ⟨d+e,C+D,add_nonneg hC hD,fun z Y h k => ?_⟩
  rw [add_mul]
  exact (norm_sub_le ..).trans (add_le_add ((b z Y h k).trans (by gcongr; omega))
    ((c z Y h k).trans (by gcongr; omega)))

lemma smul (hf : Moderate f) (a : ℂ) : Moderate (a • f) := by
  obtain ⟨d,C,hC,b⟩ := hf
  exact ⟨d,‖a‖*C,by positivity,fun z Y h k => by
    rw [Pi.smul_apply,norm_smul,mul_assoc]; gcongr; exact b z Y h k⟩

lemma pre (hf : Moderate f) (t : ℍ → ℍ) (ht : ∀ z, z.im ≤ (t z).im) :
    Moderate (f ∘ t) :=
  let ⟨d,C,hC,b⟩ := hf
  ⟨d,C,hC,fun z Y h k => b _ Y h ((inv_anti₀ z.im_pos (ht z)).trans k)⟩


private lemma term (s : PowerSeries ℂ) (d : ℕ) (z : ℍ) (Y : ℝ)
    (h : 1 ≤ Y) (k : z.im⁻¹ ≤ Y) (n : ℕ) (hs : ‖coeff n s‖ ≤ ((n:ℝ)+2)^d) :
    ‖coeff n s * (Periodic.qParam) 1 z ^ n‖ ≤
      ((d+2).factorial * Real.exp 2 * Y^(d+2)) * (1/((n:ℝ)+2)^2) := by
  rw [norm_mul,norm_pow,Periodic.norm_qParam,div_one,neg_mul,neg_mul,
    ← Real.exp_nat_mul,mul_neg,Real.exp_neg]
  let t := n * (2 * π * z.im)
  have zpos := z.im_pos
  rw [← div_eq_mul_inv,mul_one_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
  rw [← pow_add]
  have tpos : 0 ≤ t := by unfold t; positivity
  have fac := (div_le_iff₀ (by positivity)).mp
    (Real.pow_div_factorial_le_exp (t+2) (by positivity) (d+2))
  have nle : (n:ℝ)+2 ≤ (t+2)*Y := by
    rw [add_mul]
    have y := (inv_le_iff_one_le_mul₀ zpos).mp k
    unfold t
    rw [mul_assoc,mul_assoc (2*π)]
    exact add_le_add (le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (by linarith [Real.two_le_pi]) (by nlinarith))) (by linarith)
  refine (pow_le_pow_left₀ (by positivity) nle _).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_right fac (pow_nonneg (by linarith) _)).trans_eq ?_
  rw [Real.exp_add]
  change _ = _ * Real.exp t
  ring

lemma expansion (s : PowerSeries ℂ) (d : ℕ)
    (hs : ∀ n, ‖coeff n s‖ ≤ ((n:ℝ)+2)^d) :
    ∃ f, Shows 1 s f ∧ Moderate f := by
  let c (n : ℕ) := 1/((n:ℝ)+2)^2
  have hc : Summable c := by
    simpa [c] using (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr
      (show 1 < 2 by decide))
  let B : ℝ := (d+2).factorial * Real.exp 2
  refine ⟨fun z => ∑' n, coeff n s * (Periodic.qParam) 1 z ^ n, fun z => ?_,
    d+2, B * ∑' n, c n, mul_nonneg (by unfold B; positivity)
      (tsum_nonneg fun _ => by unfold c; positivity), fun z Y h k => ?_⟩
  · exact ((hc.mul_left _).of_norm_bounded (fun n => term s d z _ (le_max_left ..)
      (le_max_right ..) n (hs n))).hasSum
  · rw [mul_right_comm]
    exact tsum_of_norm_bounded (hc.hasSum.mul_left _) (fun n => term s d z Y h k n (hs n))

private lemma denom_one (γ : SL(2,ℤ)) (z : ℍ) (hz : 1 ≤ z.im) :
    1 ≤ ‖denom γ z‖ := by
  have unit (i : ℤ) (h : i ≠ 0) : (1:ℝ) ≤ |(i:ℝ)| := by
    exact_mod_cast (Int.one_le_abs h)
  by_cases e : γ 1 0 = 0
  · have ne := denom_ne_zero γ z
    simp [ModularGroup.denom_apply, e] at ne ⊢
    exact unit _ ne
  · refine le_trans ?_ (abs_im_le_norm _)
    simpa [ModularGroup.denom_apply, abs_mul, abs_of_pos z.im_pos]
      using one_le_mul_of_one_le_of_one_le (unit _ e) hz

private lemma strip (γ : SL(2,ℤ)) {h : ℝ} (hh : 0 < h) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ z : ℍ, 1 ≤ z.im → |z.re| ≤ h →
      (γ • z).im⁻¹ ≤ K * z.im := by
  let c : ℝ := |(γ 1 0:ℝ)|
  let d : ℝ := |(γ 1 1:ℝ)|
  let B := c*(h+1) + d
  refine ⟨max 1 (B^2),le_max_left ..,fun z hz hr => ?_⟩
  have zn : ‖(z:ℂ)‖ ≤ (h+1)*z.im := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    change |z.re| + |z.im| ≤ _
    rw [abs_of_pos z.im_pos]
    nlinarith
  have de : ‖denom γ z‖ ≤ B*z.im := by
    unfold B c d
    rw [add_mul,mul_assoc,ModularGroup.denom_apply]
    refine (norm_add_le ..).trans ?_
    simp
    exact add_le_add (by gcongr) (le_mul_of_one_le_right (by positivity) hz)
  rw [ModularGroup.im_smul_eq_div_normSq, inv_div, normSq_eq_norm_sq,
    div_le_iff₀ z.im_pos, mul_assoc, ← sq]
  refine (pow_le_pow_left₀ (norm_nonneg _) de 2).trans ?_
  rw [mul_pow]
  gcongr
  exact le_max_right ..

lemma periodic_of_shift (f : ℍ → ℂ) (h : ℝ)
    (hs : ∀ z w : ℍ, (z:ℂ) = w + h → f z = f w) :
    Periodic (f ∘ ofComplex) (h:ℂ) := by
  intro w
  rw [comp_apply,comp_apply]
  by_cases hw : 0 < w.im
  · rw [ofComplex_apply_of_im_pos (by simpa using hw),ofComplex_apply_of_im_pos hw]
    exact hs _ _ rfl
  · push Not at hw
    rw [ofComplex_apply_of_im_nonpos (by simpa using hw),ofComplex_apply_of_im_nonpos hw]

lemma exists_strip {h : ℝ} (hh : 0 < h)
    (hp : Periodic (f ∘ ofComplex) (h:ℂ)) (z : ℍ) :
    ∃ w : ℍ, w.im = z.im ∧ |w.re| ≤ h ∧ f w = f z := by
  obtain ⟨m,⟨hm,hm'⟩,_⟩ := existsUnique_sub_zsmul_mem_Ico hh z.re 0
  let w := (z:ℂ) - m • (h:ℂ)
  have e : w.im = z.im := by simp [w]
  have p : 0 < w.im := e.symm ▸ z.im_pos
  refine ⟨⟨w,p⟩,e,?_,?_⟩
  · rw [zero_add] at hm'
    change |w.re| ≤ h
    simpa [w] using (abs_of_nonneg hm).trans_le hm'.le
  have : f (ofComplex w) = f (ofComplex z) := hp.sub_zsmul_eq m
  rwa [ofComplex_apply_of_im_pos p, ofComplex_apply_of_im_pos z.im_pos] at this

lemma periodic_bounded (hd : MDiff f) {h : ℝ} (hh : 0 < h)
    (hp : Periodic (f ∘ ofComplex) (h:ℂ)) (C : ℝ) (d : ℕ)
    (bd : ∀ z : ℍ, 1 ≤ z.im → |z.re| ≤ h → ‖f z‖ ≤ C*z.im^d) :
    IsBoundedAtImInfty f := by
  let Q (z : ℍ) := (Periodic.qParam) h z
  have hpq : Periodic (Q ∘ ofComplex) (h:ℂ) := by
    refine periodic_of_shift _ _ (fun z w e => ?_)
    unfold Q Periodic.qParam
    rw [e,mul_add,add_div,mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr hh.ne'),exp_add,
      exp_two_pi_mul_I,mul_one]
  have diff : MDiff Q := by
    have t : Differentiable ℂ ((Periodic.qParam) h) := by unfold Periodic.qParam; fun_prop
    exact t.mdifferentiable.comp mdifferentiable_coe
  have qn (z : ℍ) : ‖Q z‖ = Real.exp (-2*π*z.im/h) := Periodic.norm_qParam ..
  have high : Tendsto UpperHalfPlane.im atImInfty atTop := tendsto_comap
  have hz : IsZeroAtImInfty (f*Q) := by
    have lim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero d (2*π/h) (by positivity)).comp high).const_mul C
    rw [mul_zero] at lim
    refine squeeze_zero_norm' ?_ lim
    filter_upwards [high.eventually (eventually_ge_atTop 1)] with z hz
    obtain ⟨w,e,r,s⟩ := exists_strip hh hp z
    rw [Pi.mul_apply,norm_mul,← s,comp_apply,Real.rpow_natCast,← mul_assoc,
      show -(2*π/h)*z.im = -2*π*z.im/h by ring, ← qn]
    exact mul_le_mul_of_nonneg_right ((bd w (by rwa [e]) r).trans_eq (by rw [e])) (norm_nonneg _)
  obtain ⟨b,hb⟩ := (hz.exp_decay_atImInfty hh (hp.mul hpq) (hd.mul diff)
    (ZeroAtFilter.boundedAtFilter hz)).isBigOWith
  refine isBigO_iff.mpr ⟨b, ?_⟩
  filter_upwards [hb.bound] with z h
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    ← qn] at h
  simpa using le_of_mul_le_mul_right h (norm_pos_iff.mpr (Periodic.qParam_ne_zero _))

lemma slash_bounded (hf : Moderate f) (hd : MDiff f) (w : ℕ) (γ : SL(2,ℤ))
    {h : ℝ} (hh : 0 < h) (hp : Periodic ((f ∣[(w:ℤ)] γ) ∘ ofComplex) (h:ℂ)) :
    IsBoundedAtImInfty (f ∣[(w:ℤ)] γ) := by
  obtain ⟨d,C,hC,b⟩ := hf
  obtain ⟨K,hK,s⟩ := strip γ hh
  refine periodic_bounded (hd.slash _ _) hh hp (C*K^d) d (fun z hz hr => ?_)
  rw [SL_slash_apply,zpow_neg,zpow_natCast,norm_mul,norm_inv,norm_pow,mul_assoc,← mul_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀
    (denom_one γ z hz)))).trans (b _ _ (one_le_mul_of_one_le_of_one_le hK hz) (s z hz hr))

lemma hol_of_slash (hf : Moderate f) {s : PowerSeries ℂ} (hs : Shows 1 s f)
    {N w : ℕ} (hN : 0 < N) (h : ∀ γ ∈ Γ(N), f ∣[(w:ℤ)] γ = f) :
    s ∈ hol N w := by
  have hd := hs.holomorphic one_pos
  refine ⟨{ toFun := f
            slash_action_eq' := by rintro _ ⟨γ,hγ,rfl⟩; exact h γ hγ
            holo' := hd
            bdd_at_cusps' := ?_ }, hs⟩
  intro c hc
  apply (OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range ..))).mpr
  intro γ _
  refine hf.slash_bounded hd w γ (Nat.cast_pos.mpr hN) ?_
  let F : SlashInvariantForm Γ(N) w :=
    ⟨f ∣[(w:ℤ)] γ, by
      rintro _ ⟨x,hx,rfl⟩
      change (f ∣[(w:ℤ)] γ) ∣[(w:ℤ)] x = _
      rw [← SlashAction.slash_mul, ← show (γ*x*γ⁻¹)*γ = γ*x by simp, SlashAction.slash_mul,
        h _ ((Gamma_normal N).conj_mem x hx γ)]⟩
  exact SlashInvariantFormClass.periodic_comp_ofComplex F (by simp)

end Moderate
end OAI.NumberTheory.RankCircuits.XL.Quasi
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Quasi.Gleam -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open UpperHalfPlane Filter Topology
open scoped MatrixGroups

open Poch

def streak (q u : ℂ) (i : ℕ) := iteratedDeriv i (fun z => H q (u * Complex.exp z)) 0

private def bead (q u : ℂ) (i : ℕ) (p : ℕ × ℕ) : ℂ :=
  (p.2 + 1 : ℂ)^i * (u*q^p.1)^(p.2+1)

private def cap (q : ℂ) (R : ℝ) (i : ℕ) (p : ℕ × ℕ) : ℝ :=
  ‖q‖^p.1 * ((p.2 + 1 : ℝ)^i * R^(p.2+1))

variable {q u : ℂ}

private lemma cap_sum (hq : ‖q‖ < 1) {R : ℝ} (h : 0 ≤ R) (r : R < 1) (i : ℕ) :
    Summable (cap q R i) := by
  have d0 : Summable (fun n : ℕ => (n:ℝ)^i * R^n) := by
    apply summable_pow_mul_geometric_of_norm_lt_one
    simpa [abs_of_nonneg h]
  have d := (summable_nat_add_iff 1).mpr d0
  push_cast at d
  have s := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_of_nonneg d
    (fun n => by dsimp; positivity) (fun n => by dsimp; positivity)
  exact s

private lemma bead_le (hq : ‖q‖ < 1) {R : ℝ} (r : ‖u‖ ≤ R) (i : ℕ) (p) :
    ‖bead q u i p‖ ≤ cap q R i p := by
  rw [bead, cap, norm_mul, norm_pow, norm_pow, norm_mul, norm_pow, mul_pow,
    mul_comm (‖u‖^_), mul_left_comm]
  have h := (norm_nonneg u).trans r
  gcongr
  · exact pow_le_of_le_one (by positivity) (pow_le_one₀ (norm_nonneg _) hq.le) (by omega)
  · exact (norm_add_le ..).trans (by simp)

private lemma bead_zero (hq : ‖q‖ < 1) (hu : ‖u‖ < 1) :
    HasSum (bead q u 0) (H q u) := by
  let f (n : ℕ) := H q (u*q^n)
  have fiber (n : ℕ) : HasSum (fun j => bead q u 0 (n,j)) (f n - f (n+1)) := by
    have h : ‖u*q^n‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)).trans_lt hu
    rw [show f n - f (n+1) = (u*q^n)*(1-u*q^n)⁻¹ by
      unfold f
      rw [pow_succ, ← mul_assoc, H_rec hq (unit_ne hq h), add_sub_cancel_right, div_eq_mul_inv]]
    exact ((hasSum_geometric_of_norm_lt_one h).mul_left _).congr_fun (by simp [bead, pow_succ'])
  have hs := (cap_sum hq (norm_nonneg _) hu 0).of_norm_bounded (bead_le hq le_rfl 0)
  have lim : Tendsto f atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => u*q^n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul u
    rw [← show H q 0 = 0 by simp [H]]
    exact (H_joint (a:=0) hq (by simp)).slice.continuousAt.tendsto.comp this
  refine hs.hasSum_iff.mpr (tendsto_nhds_unique
    (hs.hasSum.prod_fiberwise (g := fun n => f n - f (n+1)) fiber).tendsto_sum_nat ?_)
  simpa only [Finset.sum_range_sub', sub_zero, show f 0 = H q u by simp [f]] using lim.const_sub (f 0)

private lemma bead_series (hq : ‖q‖ < 1) (i : ℕ) {z : ℂ} (hz : ‖u*Complex.exp z‖ < 1) :
    HasSum (bead q (u*Complex.exp z) i) (iteratedDeriv i (fun w => H q (u*Complex.exp w)) z) := by
  induction i generalizing z with
  | zero => simpa using bead_zero hq hz
  | succ i ih =>
    obtain ⟨R,hR,r⟩ := exists_between hz
    let U := {w | ‖u*Complex.exp w‖ < R}
    have op : IsOpen U := isOpen_lt (by fun_prop) continuous_const
    let f p w := bead q (u*Complex.exp w) i p
    have e : iteratedDeriv i (fun w => H q (u*Complex.exp w)) =ᶠ[𝓝 z] fun w => ∑' p, f p w := by
      filter_upwards [op.mem_nhds hR] with w hw
      exact (ih (lt_trans hw r)).tsum_eq.symm
    rw [iteratedDeriv_succ, e.deriv_eq]
    refine (Complex.hasSum_deriv_of_summable_norm (F := f)
      (cap_sum hq ((norm_nonneg _).trans hR.le) r i)
      (by intro p; unfold f bead; fun_prop) op
      (fun p w hw => bead_le hq (le_of_lt hw) i p) hR).congr_fun ?_
    intro p
    unfold f bead
    rw [((((Complex.hasDerivAt_exp z).const_mul u).mul_const _).fun_pow _ |>.const_mul _).deriv]
    rw [Nat.add_sub_cancel]; push_cast; rw [pow_succ, pow_succ]; ring

variable {N : ℕ} [NeZero N] {s : ZMod N}


def ray (s b : ZMod N) (q : ℂ) := (ZMod.stdAddChar) b * q^s.val

private lemma ray_lt (hs : s ≠ 0) (b) (hq : ‖q‖ < 1) : ‖ray s b q‖ < 1 := by
  rw [ray, norm_mul, AddChar.norm_apply, one_mul, norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hq (by simpa)

private lemma ray_knot (s b : ZMod N) (τ : ℍ) :
    ex (knot s b (times N τ)) = ray s b (ex τ) := by
  have ne : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h : ex (b.val/(N:ℂ)) = (ZMod.stdAddChar) b := by
    simpa [ex, tatePeriod, ← mul_div_assoc] using
      (ZMod.stdAddChar_coe (N:=N) b.val).symm
  rw [knot, coe_times (NeZero.pos N), add_div,
    show s.val * ((N:ℂ)*τ) / N = s.val * (τ:ℂ) by field_simp,
    ex_add, h, ex_nat, mul_comm]
  rfl

private lemma ray_pair (hs : s ≠ 0) (b) (q : ℂ) :
    ray s b q * ray (-s) (-b) q = q^N := by
  have : NeZero s := ⟨hs⟩
  rw [ray, ray, mul_mul_mul_comm, ← AddChar.map_add_eq_mul, add_neg_cancel,
    AddChar.map_zero_eq_one, one_mul, ← pow_add, ZMod.val_neg_of_ne_zero,
    Nat.add_sub_of_le (ZMod.val_lt s).le]

def floorGlow (s : ZMod N) (i : ℕ) :=
  if i=0 then 1/2 - s.val/(N:ℂ) else 0

lemma gleam_Lambert (hs : s ≠ 0) (b) (i) (τ : ℍ) :
    gleam s b i τ = floorGlow s i +
      (streak ((ex τ)^N) (ray s b (ex τ)) i -
        (-1)^i * streak ((ex τ)^N) (ray (-s) (-b) (ex τ)) i) := by
  let q := ex τ
  let t := times N τ
  have et : ex t = q^N := by rw [coe_times (NeZero.pos N), ex_nat]
  let f (s b : ZMod N) z := H (q^N) (ray s b q * Complex.exp z)
  let g z := f (-s) (-b) (-1*z)
  let C (_ : ℂ) := 1/2 - s.val/(N:ℂ)
  have ev : glint s b τ =ᶠ[𝓝 0] C + (f s b - g) := by
    filter_upwards [nearby_knot hs b t 1] with z hz
    rw [one_mul] at hz
    have u : ex (knot s b t + z/(tatePeriod)) = ray s b q * Complex.exp z := by
      rw [ex_add, ray_knot, show ex (z/(tatePeriod)) = Complex.exp _ from rfl, mul_div_cancel₀ _ tatePeriod_ne_zero]
    have v : ex (t - (knot s b t + z/(tatePeriod))) = ray (-s) (-b) q * Complex.exp (-1*z) := by
      rw [ex_sub, div_eq_iff (ex_ne _), et, u, mul_mul_mul_comm,
        mul_comm (ray _ _ _), ray_pair hs, ← Complex.exp_add]
      ring_nf; simp
    rw [glint, flick, L_formula hz, mul_div_cancel_left₀ _ tatePeriod_ne_zero, et, u, v,
      Pi.add_apply, Pi.sub_apply]
    unfold C g f
    ring
  have hq : ‖q^N‖ < 1 := by rw [← et]; exact ex_lt t
  have an {s : ZMod N} (hs : s ≠ 0) (b) : AnalyticAt ℂ (f s b) 0 :=
    (H_joint hq (unit_ne hq (by simpa using ray_lt hs b (ex_lt τ)))).slice.comp
      (f := fun z => ray s b q * Complex.exp z) (by fun_prop)
  have ag : AnalyticAt ℂ g 0 :=
    AnalyticAt.comp (f := fun z => -1*z) (g := f (-s) (-b))
      (by simpa using an (neg_ne_zero.mpr hs) (-b)) (by fun_prop)
  rw [gleam, ev.iteratedDeriv_eq,
    iteratedDeriv_add (f := C) (analyticAt_const.contDiffAt)
      (((an hs b).sub ag).contDiffAt),
    iteratedDeriv_sub (an hs b).contDiffAt ag.contDiffAt]
  unfold C g
  rw [iteratedDeriv_const, jet_rescale (an (neg_ne_zero.mpr hs) (-b))]
  rfl

def spark (s b : ZMod N) (i : ℕ) (p : ℤ × ℤ) : ℂ :=
  if 0 < p.1 * p.2 ∧ (p.2 : ZMod N) = s then
    Int.sign p.1 * (p.1 : ℂ)^i * (ZMod.stdAddChar) ((p.1 : ZMod N)*b)
  else 0

def degreeSpark (p : ℤ × ℤ) := (p.1 * p.2).toNat

private lemma positive_sum (hs : s ≠ 0) (b) (i : ℕ) (hq : ‖q‖ < 1) :
    HasSum (fun p => if 0 < p.1 then spark s b i p * q^degreeSpark p else 0)
      (streak (q^N) (ray s b q) i) := by
  let index (p : ℕ × ℕ) : ℤ × ℤ := (p.2+1, s.val + N*p.1)
  have inj : Function.Injective index := by
    rintro ⟨k,a⟩ ⟨l,d⟩ h
    simp [index, NeZero.ne N] at h
    simp [h]
  refine (inj.hasSum_iff ?_).mp ?_
  · rintro ⟨a,j⟩ h
    dsimp
    split
    · rename_i hp
      rw [spark, ite_eq_right, zero_mul]
      rintro ⟨p,e⟩
      have jp : 0 < j := pos_of_mul_pos_right p hp.le
      have e : (j.toNat : ZMod N) = s := by simpa [jp.le] using e
      apply h
      refine ⟨(j.toNat / N, (a-1).toNat), Prod.ext (by simp [index]; omega) ?_⟩
      simp only [index, ← e, ZMod.val_natCast]
      have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.mod_add_div j.toNat N)
      push_cast at h
      exact h.trans (Int.toNat_of_nonneg jp.le)
    · rfl
  · have hv := bead_series (q := q^N)
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (NeZero.ne N))
      (u := ray s b q) i (z := 0) (by simpa using ray_lt hs b hq)
    rw [Complex.exp_zero, mul_one] at hv
    refine hv.congr_fun ?_
    rintro ⟨k,a⟩
    have hp : (0 : ℤ) < a+1 := by omega
    have hs' : s.val ≠ 0 := by simpa
    have j : (0 : ℤ) < s.val + N*k := by positivity
    simp only [Function.comp_apply, spark, index, bead, ray, degreeSpark]
    rw [ite_eq_left hp, ite_eq_left ⟨mul_pos hp j, by simp⟩, Int.sign_eq_one_of_pos hp,
      show (((a:ℤ)+1)*(s.val + N*k)).toNat = (s.val+N*k)*(a+1) by
        rw [mul_comm]
        exact_mod_cast (Int.toNat_natCast ((s.val+N*k)*(a+1))) ]
    push_cast
    rw [show ((a:ZMod N)+1) * b = (a+1) • b by simp [nsmul_eq_mul], AddChar.map_nsmul_eq_pow,
      pow_mul, pow_add q, pow_mul q, mul_assoc ((ZMod.stdAddChar) b), mul_pow ((ZMod.stdAddChar) b)]
    ring

private lemma negSpark (s b : ZMod N) (i : ℕ) (p : ℤ × ℤ) :
    (-1)^i * spark (-s) (-b) i (-p) = -spark s b i p := by
  simp only [spark, Prod.fst_neg, Prod.snd_neg, neg_mul_neg, Int.cast_neg, neg_inj]
  split
  · rw [Int.sign_neg, Int.cast_neg]
    rw [← mul_assoc, mul_left_comm, ← mul_pow]
    ring
  · ring

lemma spark_sum (hs : s ≠ 0) (b) (i : ℕ) (τ : ℍ) :
    HasSum (fun p => spark s b i p * (ex τ)^degreeSpark p)
      (gleam s b i τ - floorGlow s i) := by
  rw [gleam_Lambert hs, add_sub_cancel_left]
  have hn := (Equiv.neg (ℤ × ℤ)).hasSum_iff.mpr
    (positive_sum (neg_ne_zero.mpr hs) (-b) i (ex_lt τ))
  refine ((positive_sum hs b i (ex_lt τ)).sub (hn.mul_left ((-1)^i))).congr_fun ?_
  intro p
  simp only [Function.comp_apply, show Equiv.neg _ p = -p from rfl, Prod.fst_neg]
  rcases lt_trichotomy 0 p.1 with h|h|h
  · rw [ite_eq_left h, ite_eq_right (by omega), mul_zero, sub_zero]
  · simp [spark, ← h]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ← mul_assoc, negSpark,
      show degreeSpark (-p) = degreeSpark p by simp [degreeSpark]]
    ring

end OAI.NumberTheory.RankCircuits.XL.Quasi
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Quasi.Spectrum -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi

open UpperHalfPlane PowerSeries CongruenceSubgroup ModularForm
open scoped MatrixGroups Manifold

variable {N : ℕ} [NeZero N] {s : ZMod N}


def matchesN (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(n:ℤ)) n) ×ˢ Finset.Icc (-(n:ℤ)) n).filter
    fun p => 0 < n ∧ p.1 * p.2 = n

private lemma mem_matchesN (n : ℕ) (p) :
    p ∈ matchesN n ↔ 0 < n ∧ p.1 * p.2 = n := by
  rw [matchesN, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨And.right, fun ⟨hn,h⟩ => ⟨?_,hn,h⟩⟩
  have a := Int.natAbs_le_of_dvd_ne_zero (dvd_mul_right p.1 p.2) (by omega)
  have b := Int.natAbs_le_of_dvd_ne_zero (dvd_mul_left p.2 p.1) (by omega)
  omega

private lemma matchesN_zero : matchesN 0 = ∅ := by ext p; simp [mem_matchesN]

def spectrum (s b : ZMod N) (i : ℕ) : PowerSeries ℂ :=
  C (floorGlow s i) + mk (fun n => ∑ p ∈ matchesN n, spark s b i p)

lemma shows_gleam (hs : s ≠ 0) (b) (i) :
    Shows 1 (spectrum s b i) (gleam s b i) := by
  intro τ
  have h := (spark_sum hs b i τ).tsum_fiberwise degreeSpark
  rw [show gleam s b i τ = floorGlow s i + (gleam s b i τ - floorGlow s i) by ring]
  refine ((hasSum_single (0:ℕ) (f := fun n => if n=0 then floorGlow s i else 0)
    (fun n hn => ite_eq_right hn)).add h).congr_fun ?_
  intro n
  rw [spectrum, map_add, add_mul, coeff_C, coeff_mk]
  congr 1
  · cases n <;> simp
  rw [tsum_subtype _ (fun p => spark s b i p * OAI.NumberTheory.Transcendence.MixedTate.Elliptic.ex τ ^ degreeSpark p), Finset.sum_mul, tsum_eq_sum (s := matchesN n)]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have e : degreeSpark p = n := by simp [degreeSpark, ((mem_matchesN _ _).mp hp).2]
    rw [Set.indicator_of_mem (show p ∈ degreeSpark ⁻¹' {n} from e), e]
    simp [Function.Periodic.qParam, OAI.NumberTheory.Transcendence.MixedTate.Elliptic.ex, OAI.NumberTheory.Transcendence.tatePeriod]
  · intro p hp
    unfold Set.indicator
    split
    · rename_i e
      change degreeSpark p = n at e
      rw [degreeSpark] at e
      dsimp
      rw [spark, ite_eq_right, zero_mul]
      rintro ⟨pos,_⟩
      exact hp ((mem_matchesN _ _).mpr (by omega))
    · rfl

lemma moderate_gleam (hs : s ≠ 0) (b) (i) : Moderate (gleam s b i) := by
  suffices bd : ∀ n, ‖coeff n (spectrum s b i)‖ ≤ ((n:ℝ)+2)^(4+i) by
    obtain ⟨f,e,m⟩ := Moderate.expansion _ _ bd
    rwa [(shows_gleam hs b i).unique e]
  intro n
  rw [spectrum, map_add, coeff_C, coeff_mk]
  by_cases hz : n=0
  · subst n
    simp only [↓reduceIte, matchesN_zero, Finset.sum_empty, add_zero, Nat.cast_zero,
      zero_add, floorGlow]
    split
    · refine (norm_sub_le ..).trans ?_
      have t : (s.val : ℝ) / N ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast (ZMod.val_lt s).le) (by positivity)
      rw [norm_div, norm_one, Complex.norm_ofNat, norm_div, Complex.norm_natCast, Complex.norm_natCast]
      exact (show 1/2 + (s.val : ℝ)/N ≤ 2 by linarith).trans
        (le_self_pow₀ (n:=4+i) (by norm_num) (by omega))
    · rw [norm_zero]; positivity
  rw [ite_eq_right hz, zero_add]
  refine (norm_sum_le_of_le (n := fun _ => ((n:ℝ)+2)^i) _ ?_).trans ?_
  · intro p hp
    have ⟨_,e⟩ := (mem_matchesN _ _).mp hp
    have a := Int.natAbs_le_of_dvd_ne_zero (dvd_mul_right p.1 p.2) (by omega)
    rw [spark]
    split
    · rw [norm_mul, AddChar.norm_apply, mul_one, norm_mul, norm_pow]
      refine (mul_le_of_le_one_left (by positivity) ?_).trans
        (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
      · rw [Complex.norm_intCast]
        exact_mod_cast show |Int.sign p.1| ≤ 1 by
          rcases lt_or_gt_of_ne (show p.1 ≠ 0 by intro h; rw [h, zero_mul] at e; omega) with h|h
          · simp [Int.sign_eq_neg_one_of_neg h]
          · simp [Int.sign_eq_one_of_pos h]
      · rw [Complex.norm_intCast]
        exact_mod_cast show |p.1| ≤ (n:ℤ)+2 by rw [abs_le]; omega
    · rw [norm_zero]; positivity
  · rw [Finset.sum_const, nsmul_eq_mul, pow_add]
    gcongr
    norm_cast
    unfold matchesN
    refine (Finset.card_filter_le ..).trans ?_
    rw [Finset.card_product, Int.card_Icc, show ((n:ℤ)+1 - -n).toNat = n+n+1 by omega,
      show (n+2)^4 = (n+2)^2 * (n+2)^2 by ring]
    gcongr <;> nlinarith

lemma seed_coeff (s : ZMod N) (n : ℕ) :
    ∃ z : ℤ, 2*(coeff n ((-(N:ℂ)) • spectrum s 0 0) - if n = 0 then (s.val:ℂ) else 0)
      = (N:ℂ) * z := by
  rw [spectrum, map_smul, smul_eq_mul, map_add, coeff_C, coeff_mk, floorGlow, ite_eq_left rfl]
  by_cases h : n = 0
  · refine ⟨-1, ?_⟩
    subst n
    rw [matchesN_zero, Finset.sum_empty, add_zero, ite_eq_left rfl, ite_eq_left rfl]
    push_cast
    have : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    field_simp; ring
  · let f (p : ℤ × ℤ) := if 0 < p.1*p.2 ∧ (p.2 : ZMod N) = s then Int.sign p.1 else 0
    have sf (p) : spark s 0 0 p = f p := by simp [spark, f, AddChar.map_zero_eq_one]
    refine ⟨-2 * ∑ p ∈ matchesN n, f p, ?_⟩
    rw [ite_eq_right h, ite_eq_right h]
    simp_rw [sf]
    push_cast
    ring

def wick (r b : ZMod N) := (ZMod.stdAddChar) (b * -r)/N

private lemma wick_ζ (r a : ZMod N) :
    ∑ b, wick r b * (ZMod.stdAddChar) (a*b) = if a = r then 1 else 0 := by
  have per b : wick r b * (ZMod.stdAddChar) (a*b) = (ZMod.stdAddChar) (b*(a-r))/N := by
    rw [wick, div_mul_eq_mul_div, ← AddChar.map_add_eq_mul,
      show b * -r + a*b = b*(a-r) by ring]
  simp_rw [per]
  rw [← Finset.sum_div, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _),
    ZMod.card]
  simp only [sub_eq_zero]
  have : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  split <;> simp [this]

open Analytic

lemma torch_spectrum (s r : ZMod N) (hr : r ≠ 0) (i) :
    torch N r s i 0 = ∑ b, wick r b • (spectrum s b i - spectrum s 0 i) := by
  have m : ∑ b, wick r b = 0 := by
    simpa [Ne.symm hr, AddChar.map_zero_eq_one] using wick_ζ r 0
  simp only [spectrum, add_sub_add_left_eq_sub, smul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_smul, m, zero_smul, sub_zero]
  ext n
  rw [coeff_torch, map_sum]
  simp only [map_smul, coeff_mk, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm, finsum_eq_sum_of_support_subset (s := matchesN n)]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have ⟨hn,he⟩ := (mem_matchesN _ _).mp hp
    by_cases e : (p.2 : ZMod N) = s
    · simp only [torchTerm, hn, he, e, true_and, and_true, pow_zero, mul_one, spark]
      simp_rw [ite_eq_left (show 0 < (n:ℤ) by omega),
        mul_left_comm (wick r _) ((Int.sign p.1:ℂ)*_)]
      rw [← Finset.mul_sum, wick_ζ]
      split <;> simp
    · simp [torchTerm, spark, e]
  · intro p hp
    rw [Function.mem_support, torchTerm] at hp
    rw [Finset.mem_coe, mem_matchesN]
    split at hp <;> simp_all

end OAI.NumberTheory.RankCircuits.XL.Quasi
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Quasi.Library -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi

open UpperHalfPlane PowerSeries CongruenceSubgroup ModularForm
open scoped MatrixGroups Manifold

variable {N : ℕ} [NeZero N] {s : ZMod N}


open Analytic

private lemma make (N : ℕ) [NeZero N] (w : ℕ)
    {s : PowerSeries ℂ} {f : ℍ → ℂ} (hs : Shows 1 s f) (m : Moderate f)
    (h : ∀ (γ : SL(2,ℤ)), γ ∈ Gamma1 N →
      ∀ τ, f (γ • τ) = (denom γ τ)^w * f τ) :
    ∃ F : ModularForm (Gamma1 N) w, ⇑F = f ∧ qExpansion 1 F = s := by
  have slash (γ : SL(2,ℤ)) (e : γ ∈ Gamma1 N) : f ∣[(w:ℤ)] γ = f := by
    ext τ
    rw [SL_slash_apply, h γ e, zpow_neg, zpow_natCast]
    have := denom_ne_zero γ τ
    field_simp
  have le : Γ(N) ≤ Gamma1 N := by intro; simp only [Gamma_mem, Gamma1_mem]; tauto
  obtain ⟨G,g⟩ := mem_hol.mp (m.hol_of_slash hs (NeZero.pos N)
    (fun γ e => slash γ (le e)))
  let F : ModularForm (Gamma1 N) w := {
    toFun := f
    slash_action_eq' := by rintro _ ⟨γ,e,rfl⟩; exact slash γ e
    holo' := hs.holomorphic one_pos
    bdd_at_cusps' := by
      intro c hc
      rw [hs.unique g]
      apply ModularFormClass.bdd_at_cusps
      rwa [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
  }
  exact ⟨F, rfl, (shows_qExpansion F one_pos (by simp)).series_unique hs one_pos⟩

private def seedFunc (s : ZMod N) : ℍ → ℂ :=
  if s = 0 then 0 else (-(N:ℂ)) • gleam s 0 0

private lemma seed_covary (s : ZMod N) (γ : SL(2,ℤ)) (e : γ ∈ Gamma0 N) (τ : ℍ) :
    seedFunc s (γ • τ) = denom γ τ * seedFunc ((γ 0 0 : ZMod N)*s) τ := by
  by_cases h : s = 0
  · simp [h, seedFunc]
  rw [seedFunc, seedFunc, ite_eq_right h, ite_eq_right (top_ne γ e h), Pi.smul_apply, Pi.smul_apply,
    gleam_zero γ τ e h, smul_eq_mul, smul_eq_mul, mul_left_comm]

private lemma seed_make (s : ZMod N) :
    ∃ F : ModularForm (Gamma1 N) 1, ⇑F = seedFunc s ∧ ∀ n,
      ∃ z : ℤ, 2*(coeff n (qExpansion 1 F) - if n = 0 then (s.val:ℂ) else 0) = N * (z:ℂ) := by
  by_cases h : s = 0
  · subst s
    exact ⟨0, by simp [seedFunc], fun n => ⟨0, by simp [qExpansion_zero]⟩⟩
  have v (γ : SL(2,ℤ)) (e : γ ∈ Gamma1 N) (τ : ℍ) :
      seedFunc s (γ • τ) = denom γ τ ^ 1 * seedFunc s τ := by
    obtain ⟨a,_,c⟩ := (Gamma1_mem ..).mp e
    rw [seed_covary s γ (Gamma0_mem.mpr c), a, one_mul, pow_one]
  rw [seedFunc, ite_eq_right h] at v ⊢
  obtain ⟨F,e,f⟩ := make N 1 ((shows_gleam h 0 0).smul _)
    ((moderate_gleam h 0 0).smul _) v
  exact ⟨F,e,fun n => f.symm ▸ seed_coeff s n⟩

theorem lantern : Lantern where
  form N _ r s hr hs i := by
    rw [torch_spectrum s r hr, ← Nat.cast_add_one]
    apply AddSubgroup.sum_mem (qExpansionAddHom (Γ := Gamma1 (N^2))
      one_pos (by simp) ((i+1:ℕ):ℤ)).range
    intro b _
    refine Exists.imp (fun F ⟨_,e⟩ => e) (make _ _
      (((shows_gleam hs b i).sub (shows_gleam hs 0 i)).smul (wick r b))
      (((moderate_gleam hs b i).sub (moderate_gleam hs 0 i)).smul _)
      (fun γ e τ => ?_))
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [gleam_diff γ τ e hs b i, mul_left_comm]
  seed N _ := by
    choose H f g using seed_make (N:=N)
    refine ⟨H, fun s γ e => ?_, g⟩
    rw [f, f]
    funext τ
    rw [SL_slash_apply, seed_covary s γ e, zpow_neg, zpow_one]
    have := denom_ne_zero γ τ
    field_simp

end OAI.NumberTheory.RankCircuits.XL.Quasi
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Quasi.Jet -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi


variable {K : Type} [Field K] [CharZero K]

private lemma smooth_field (F : Type) [Field F] [Algebra F K] :
    Algebra.FormallySmooth F K := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis F K
  have := hs.isAlgebraic_field
  exact .of_algebraicIndependent_of_isSeparable hs.1

private lemma smooth_injection (R : Type) [CommRing R] [Algebra R K]
    (h : Function.Injective (algebraMap R K)) : Algebra.FormallySmooth R K := by
  have : IsDomain R := h.isDomain _
  let : Algebra (FractionRing R) K := (IsFractionRing.lift h).toAlgebra
  have : IsScalarTower R (FractionRing R) K :=
    .of_algebraMap_eq (fun x => (IsFractionRing.lift_algebraMap h x).symm)
  have : Algebra.FormallySmooth R (FractionRing R) :=
    .of_isLocalization (nonZeroDivisors R)
  have := smooth_field (K := K) (FractionRing R)
  exact .comp _ (FractionRing R) _



private lemma section_over
    {A : Type} [CommRing A] (p : A →+* K)
    (hp : Function.Surjective p) (hn : IsNilpotent (RingHom.ker p))
    (R : Subring A) (hi : Function.Injective (fun x : R => p x)) :
    ∃ s : K →+* A, (∀ x, p (s x) = x) ∧ ∀ y ∈ R, s (p y) = y := by
  let : Algebra R K := (p.comp R.subtype).toAlgebra
  have : Algebra.FormallySmooth R K := smooth_injection _ hi
  let f : A →ₐ[R] K := {p with commutes' := fun _ => rfl}
  let g := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R K) f hp hn
  exact ⟨g.toRingHom, Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id R K) f hp hn,
    fun y hy => g.commutes ⟨y,hy⟩⟩

open TrivSqZeroExt

theorem extend_jet {B : Type} [CommRing B]
    (j : B →+* K) (hj : Function.Injective j) (Jet : B → B → Prop)
    (zero : Jet 0 0) (one : Jet 1 0)
    (add : ∀ {x y a b}, Jet x a → Jet y b → Jet (x+y) (a+b))
    (neg : ∀ {x a}, Jet x a → Jet (-x) (-a))
    (mul : ∀ {x y a b}, Jet x a → Jet y b → Jet (x*y) (x*b + a*y))
    (uniq : ∀ {a}, Jet 0 a → a = 0) :
    ∃ δ : Derivation ℤ K K, ∀ {x a}, Jet x a → δ (j x) = j a := by
  let R : Subring (DualNumber K) :=
    { carrier := {u | ∃ x a, Jet x a ∧ fst u = j x ∧ snd u = j a}
      zero_mem' := ⟨_,_,zero,(map_zero j).symm,(map_zero j).symm⟩
      one_mem' := ⟨_,_,one,(map_one j).symm,(map_zero j).symm⟩
/- -/ add_mem' := by
        rintro _ _ ⟨x,a,h,hu,hv⟩ ⟨y,b,k,iu,iv⟩
        exact ⟨_,_,add h k, by rw [fst_add,hu,iu,map_add],
          by rw [snd_add,hv,iv,map_add]⟩
      neg_mem' := by
        rintro _ ⟨x,a,h,hu,hv⟩
        exact ⟨_,_,neg h, by rw [fst_neg,hu,map_neg], by rw [snd_neg,hv,map_neg]⟩
      mul_mem' := by
        rintro _ _ ⟨x,a,h,hu,hv⟩ ⟨y,b,k,iu,iv⟩
        exact ⟨_,_,mul h k, by rw [fst_mul,hu,iu,map_mul], by
          rw [DualNumber.snd_mul,hu,iu,hv,iv,map_add,map_mul,map_mul]⟩ }
  let p := (fstHom K K K).toRingHom
  have hp : Function.Surjective p := fun x => ⟨⟨x,0⟩, rfl⟩
  have hn : IsNilpotent (RingHom.ker p) := by
    refine ⟨2, ?_⟩
    refine (pow_two (RingHom.ker p)).trans ?_
    apply bot_unique
    apply Ideal.mul_le.mpr
    intro x hx y hy
    change fst x = 0 at hx
    change fst y = 0 at hy
    change x*y = 0
    exact TrivSqZeroExt.ext (by rw [fst_mul,hx,zero_mul,fst_zero]) (by
      rw [DualNumber.snd_mul,hx,hy,zero_mul,mul_zero,add_zero,snd_zero])
  have hi : Function.Injective ((p.comp R.subtype) : R → K) := by
    rintro ⟨u₁, x₁, a₁, h₁, hu₁, hv₁⟩ ⟨u₂, x₂, a₂, h₂, hu₂, hv₂⟩ he
    change fst u₁ = fst u₂ at he
    have hx : x₁ - x₂ = 0 := hj (by rw [map_sub, ← hu₁, ← hu₂, he, sub_self, map_zero])
    have hsub : Jet 0 (a₁ - a₂) := by rw [← hx]; simpa only [sub_eq_add_neg] using add h₁ (neg h₂)
    have ha : a₁ - a₂ = 0 := uniq hsub
    exact Subtype.ext (TrivSqZeroExt.ext he (by rw [hv₁, hv₂, sub_eq_zero.mp ha]))
  obtain ⟨s,sp,sr⟩ := section_over p hp hn R hi
  change ∀ x, fst (s x) = x at sp
  let d : K →+ K :=
    { toFun := fun x => snd (s x)
      map_zero' := by rw [map_zero,snd_zero]
      map_add' := fun x y => by rw [map_add,snd_add] }
  let δ : Derivation ℤ K K :=
    { toLinearMap := d.toIntLinearMap
      map_one_eq_zero' := by
        change snd (s 1) = 0
        rw [map_one,snd_one]
      leibniz' := fun x y => by
        change snd (s (x*y)) = x * snd (s y) + y * snd (s x)
        rw [map_mul,DualNumber.snd_mul,sp,sp,mul_comm _ y] }
  exact ⟨δ, fun {x a} h => congrArg snd (sr ⟨j x,j a⟩ ⟨x,a,h,rfl,rfl⟩)⟩

end OAI.NumberTheory.RankCircuits.XL.Quasi
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Quasi.Vertical -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi

open UpperHalfPlane hiding I
open CongruenceSubgroup Complex ModularForm
open scoped MatrixGroups Real Manifold Topology

open OAI.NumberTheory.Transcendence.Exponential.ME.Modular

def QField := FractionRing (PowerSeries ℂ)
instance : Field QField := inferInstanceAs (Field (FractionRing (PowerSeries ℂ)))
noncomputable def incl : PowerSeries ℂ →+* QField := algebraMap _ (FractionRing (PowerSeries ℂ))
lemma incl_injective : Function.Injective incl :=
  IsFractionRing.injective _ (FractionRing (PowerSeries ℂ))

structure Vertical (δ : Derivation ℤ QField QField) : Prop where
  vanish : ∀ {N w : ℕ} {s}, 0 < N → s ∈ hol N w → δ (incl s) = 0
  rise : δ (incl e2) = 1

namespace Vertical
open Polynomial
open Matrix in
private def route (a b : ℤ) : SL(2,ℤ) :=
  ⟨!![1, b; a, 1 + a*b], by simp [det_fin_two]; ring⟩

private lemma route_mem (N : ℕ) (a b : ℤ) (ha : (N:ℤ) ∣ a) (hb : (N:ℤ) ∣ b) :
    route a b ∈ Γ(N) := by
  rw [Gamma_mem]
  simp [route, (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hb]

private def factor : ℂ := 12 * (2*π*I)⁻¹

private def Interp (f g : ℍ → ℂ) : Prop :=
  ∃ N : ℤ, N ≠ 0 ∧ ∀ z, ∃ P : ℂ[X],
    P.eval 0 = f z ∧ (derivative P).eval 0 = factor * g z ∧
    ∀ a : ℤ, N ∣ a → ∃ Q : ℂ[X], Q.eval (-(z:ℂ)) = P.eval (a:ℂ) ∧
      ∀ b : ℤ, N ∣ b → Q.eval (b:ℂ) = f (route a b • z)

private lemma interp_const (c : ℂ) : Interp (fun _ => c) 0 :=
  ⟨1, one_ne_zero, fun _ => ⟨C c, by simp, by simp,
    fun _ _ => ⟨C c, by simp, fun _ _ => by simp⟩⟩⟩

variable {f g h k : ℍ → ℂ}

private lemma Interp.neg (hf : Interp f g) : Interp (-f) (-g) := by
  obtain ⟨N,n,r⟩ := hf
  refine ⟨N,n,fun z => ?_⟩
  obtain ⟨P,p,d,t⟩ := r z
  refine ⟨-P, by simp [p], by simp [d], fun a ha => ?_⟩
  obtain ⟨Q,q,e⟩ := t a ha
  exact ⟨-Q, by simp [q], fun b hb => by simp [e b hb]⟩

private lemma Interp.add (hf : Interp f g) (hh : Interp h k) :
    Interp (f + h) (g + k) := by
  obtain ⟨N,n,r⟩ := hf
  obtain ⟨M,m,s⟩ := hh
  have l := dvd_mul_right N M
  have u := dvd_mul_left M N
  refine ⟨N*M, mul_ne_zero n m,fun z => ?_⟩
  obtain ⟨P,p,d,t⟩ := r z
  obtain ⟨P',p',d',t'⟩ := s z
  refine ⟨P + P', by simp [p,p'], ?_, fun a ha => ?_⟩
  · simp [d,d',mul_add]
  obtain ⟨Q,q,e⟩ := t a (l.trans ha)
  obtain ⟨Q',q',e'⟩ := t' a (u.trans ha)
  exact ⟨Q + Q', by simp [q,q'], fun b hb => by
    simp [e b (l.trans hb), e' b (u.trans hb)]⟩

private lemma Interp.mul (hf : Interp f g) (hh : Interp h k) :
    Interp (f * h) (f*k + g*h) := by
  obtain ⟨N,n,r⟩ := hf
  obtain ⟨M,m,s⟩ := hh
  have l := dvd_mul_right N M
  have u := dvd_mul_left M N
  refine ⟨N*M, mul_ne_zero n m,fun z => ?_⟩
  obtain ⟨P,p,d,t⟩ := r z
  obtain ⟨P',p',d',t'⟩ := s z
  refine ⟨P * P', by simp [p,p'], ?_, fun a ha => ?_⟩
  · simp [d,d',p,p',derivative_mul]; ring
  obtain ⟨Q,q,e⟩ := t a (l.trans ha)
  obtain ⟨Q',q',e'⟩ := t' a (u.trans ha)
  exact ⟨Q * Q', by simp [q,q'], fun b hb => by
    simp [e b (l.trans hb), e' b (u.trans hb)]⟩

private lemma Interp.of_zero (hg : Interp 0 g) : g = 0 := by
  obtain ⟨N,n,r⟩ := hg
  have zeros (P : ℂ[X]) (h : ∀ a : ℤ, N ∣ a → P.eval (a:ℂ) = 0) : P = 0 := by
    have inj : Function.Injective (fun a : ℤ => (↑(N*a):ℂ)) := fun _ _ e =>
      mul_left_cancel₀ n (Int.cast_injective e)
    refine eq_zero_of_infinite_isRoot P ((Set.infinite_range_of_injective inj).mono ?_)
    rintro _ ⟨a,rfl⟩
    exact h _ (dvd_mul_right ..)
  funext z
  obtain ⟨P,-,d,t⟩ := r z
  have hp : P = 0 := by
    refine zeros P (fun a ha => ?_)
    obtain ⟨Q,q,e⟩ := t a ha
    rw [← q, zeros Q e, eval_zero]
  rw [hp, map_zero, eval_zero] at d
  have hn : factor ≠ 0 := mul_ne_zero (by norm_num) (inv_ne_zero two_pi_I_ne_zero)
  exact (mul_eq_zero.mp d.symm).resolve_left hn

private def dpoly (a : ℤ) (z : ℍ) : ℂ[X] := 1 + C (a:ℂ) * (C (z:ℂ) + X)
private lemma eval_shift (a : ℤ) (z : ℍ) : (dpoly a z).eval (-(z:ℂ)) = 1 := by
  simp [dpoly]
private lemma eval_int (a b : ℤ) (z : ℍ) :
    (dpoly a z).eval (b:ℂ) = denom (route a b) z := by
  rw [denom_SL]
  simp [dpoly, route]
  ring

private lemma interp_hol {N w : ℕ} (hn : 0 < N) (f : ModularForm Γ(N) w) :
    Interp f 0 := by
  refine ⟨N, by omega, fun z => ⟨C (f z), by simp, by simp, fun a ha => ?_⟩⟩
  refine ⟨(dpoly a z)^w * C (f z), by simp [eval_shift], fun b hb => ?_⟩
  rw [eval_mul, eval_pow, eval_int, eval_C]
  have s : (⇑f ∣[(w:ℤ)] route a b) z = f z := congrFun
    (SlashInvariantForm.slash_action_eqn f _ ⟨_,route_mem _ a b ha hb,rfl⟩) z
  rw [SL_slash_apply, zpow_neg, zpow_natCast] at s
  rw [mul_comm, ← s, inv_mul_cancel_right₀ (pow_ne_zero _ (denom_ne_zero _ _))]

open EisensteinSeries

private lemma interp_e2 : Interp E2 1 := by
  refine ⟨1, one_ne_zero, fun z =>
    ⟨C (E2 z) + C factor * X, by simp, by simp, fun a _ => ?_⟩⟩
  refine ⟨(dpoly a z)^2 * C (E2 z) +
    C factor * C (a:ℂ) * dpoly a z, by simp [eval_shift], fun b _ => ?_⟩
  have h := E2_slash (route a b) z
  rw [SL_slash_apply, zpow_neg, zpow_ofNat,
    show route a b 1 0 = a by simp [route]] at h
  rw [eval_add, eval_mul, eval_pow, eval_mul, eval_mul, eval_C, eval_C, eval_C, eval_int]
  have hn := denom_ne_zero (route a b) z
  rw [← inv_mul_cancel_right₀ (pow_ne_zero 2 hn) (E2 (route a b • z)), h]
  unfold factor
  field_simp

lemma qchar : CharZero QField := by
  let c := incl.comp (algebraMap ℂ (PowerSeries ℂ))
  constructor
  intro m n h
  exact Nat.cast_injective (c.injective (by rw [map_natCast, map_natCast]; exact h))

theorem exists_vertical : ∃ δ, Vertical δ := by
  let J (s t : PowerSeries ℂ) := ∃ f g : ℍ → ℂ, Shows 1 s f ∧ Shows 1 t g ∧ Interp f g
  have z := Shows.zero 1
  have := qchar
  obtain ⟨δ,hδ⟩ := extend_jet incl incl_injective J ⟨_,_,z,z,interp_const 0⟩
    ⟨_,_,Shows.one _,z,interp_const 1⟩
    (fun ⟨_,_,s,t,i⟩ ⟨_,_,s',t',i'⟩ => ⟨_,_,s.add s',t.add t',i.add i'⟩)
    (fun ⟨_,_,s,t,i⟩ => ⟨_,_,s.neg,t.neg,i.neg⟩)
    (fun ⟨_,_,s,t,i⟩ ⟨_,_,s',t',i'⟩ => ⟨_,_,s.mul s',(s.mul t').add (t.mul s'),i.mul i'⟩)
    (fun ⟨f,g,s,t,i⟩ => by
      obtain rfl := s.unique z
      obtain rfl := i.of_zero
      exact t.series_unique z one_pos)
  exact ⟨δ,
    (fun hn ⟨f,hf⟩ => (hδ ⟨_,_,hf,z,interp_hol hn f⟩).trans (map_zero incl)),
    (hδ ⟨_,_,shows_e2, Shows.one _, interp_e2⟩).trans (map_one incl)⟩

end Vertical
end OAI.NumberTheory.RankCircuits.XL.Quasi
end
end
end

