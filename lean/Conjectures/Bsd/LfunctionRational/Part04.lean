import Conjectures.Bsd.LfunctionRational.Part02
import Conjectures.Bsd.LfunctionRational.Part03
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.Order.Filter.Curry
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Adeles -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


abbrev KA := ∀ q : Primes, Kq q

def integral (q : Primes) : Subgroup (Gq q) := (kin q).range

lemma isOpen_integral (q : Primes) : IsOpen (integral q : Set (Gq q)) :=
  (isOpenEmbedding_kin q).isOpen_range

abbrev Restricted :=
  RestrictedProduct Gq (fun q => integral q) cofinite


def GA := Restricted

instance : Group GA := inferInstanceAs (Group Restricted)
instance : TopologicalSpace GA := inferInstanceAs (TopologicalSpace Restricted)
instance : T2Space GA := inferInstanceAs (T2Space Restricted)

instance : IsTopologicalGroup GA := by
  have : Fact (∀ q, IsOpen (integral q : Set (Gq q))) := ⟨isOpen_integral⟩
  exact inferInstanceAs (IsTopologicalGroup Restricted)



def evG (q : Primes) : GA →* Gq q :=
  RestrictedProduct.evalMonoidHom (B := integral) Gq q

lemma continuous_evG (q : Primes) : Continuous (evG q) :=
  RestrictedProduct.continuous_eval _

lemma GA.ext {x y : GA} (h : ∀ q, evG q x = evG q y) :
    x = y := RestrictedProduct.ext _ _ h

lemma GA.eventually_integral (x : GA) :
    ∀ᶠ q in cofinite, evG q x ∈ integral q :=
  x.2

def GA.of (f : ∀ q, Gq q) (h : ∀ᶠ q in cofinite, f q ∈ integral q) : GA := ⟨f,h⟩

@[simp] lemma evG_of (f : ∀ q, Gq q) (h) (q) :
    evG q (GA.of f h) = f q := rfl


def ig : KA →* GA where
  toFun k := GA.of (fun q => kin q (k q)) (Eventually.of_forall fun _ => ⟨_,rfl⟩)
  map_one' := GA.ext fun q => map_one (kin q)
  map_mul' x y := GA.ext fun q => map_mul (kin q) (x q) (y q)

@[simp] lemma evG_ig (q : Primes) (k : KA) : evG q (ig k) = kin q (k q) := rfl

lemma isOpenEmbedding_ig : Topology.IsOpenEmbedding ig := by
  let e : KA ≃ₜ (∀ q, integral q) :=
    Homeomorph.piCongrRight fun q => (isOpenEmbedding_kin q).isEmbedding.toHomeomorph
  exact (RestrictedProduct.isOpenEmbedding_structureMap isOpen_integral).comp
    e.isOpenEmbedding

lemma ig_injective : Function.Injective ig := isOpenEmbedding_ig.injective

lemma continuous_ig : Continuous ig := isOpenEmbedding_ig.continuous

lemma mem_range_ig (g : GA) :
    g ∈ ig.range ↔ ∀ q, evG q g ∈ integral q := by
  constructor
  · rintro ⟨k,rfl⟩ q
    exact ⟨_,rfl⟩
  · intro h
    change ∀ q, ∃ x, kin q x = _ at h
    choose k hk using h
    exact ⟨k, GA.ext hk⟩

instance : LocallyCompactSpace GA :=
  (isCompact_range continuous_ig).locallyCompactSpace_of_mem_nhds_of_group
    (isOpenEmbedding_ig.isOpen_range.mem_nhds ⟨1,map_one _⟩)



namespace KA

def single (q : Primes) : Kq q →* KA where
  toFun := Pi.mulSingle q
  map_one' := Pi.mulSingle_one _
  map_mul' _ _ := Pi.mulSingle_mul ..

lemma continuous_single (q : Primes) : Continuous (single q) :=
  continuous_mulSingle _

@[simp] lemma single_self (q : Primes) (k : Kq q) : single q k q = k :=
  Pi.mulSingle_eq_same _ _

@[simp] lemma single_ne {q l : Primes} (h : l ≠ q) (k : Kq q) : single q k l = 1 :=
  Pi.mulSingle_eq_of_ne h _

end KA


def hereG (q : Primes) : Gq q →* GA where
  toFun := RestrictedProduct.mulSingle integral q
  map_one' := RestrictedProduct.mulSingle_one _ _
  map_mul' _ _ := RestrictedProduct.mulSingle_mul ..

@[simp] lemma evG_hereG (q : Primes) (g : Gq q) : evG q (hereG q g) = g :=
  Pi.mulSingle_eq_same (M := Gq) _ _

@[simp] lemma evG_hereG_ne {q l : Primes} (h : l ≠ q) (g : Gq q) :
    evG l (hereG q g) = 1 :=
  Pi.mulSingle_eq_of_ne (M := Gq) h _


def hereK (q : Primes) : Kq q →* GA :=
  (hereG q).comp (kin q)

@[simp] lemma hereG_kin (q : Primes) (k : Kq q) :
    hereG q (kin q k) = hereK q k := rfl

@[simp] lemma evG_hereK (q : Primes) (k : Kq q) : evG q (hereK q k) = kin q k :=
  evG_hereG ..

@[simp] lemma evG_hereK_ne {q l : Primes} (h : l ≠ q) (k : Kq q) :
    evG l (hereK q k) = 1 :=
  evG_hereG_ne h _

@[simp] lemma ig_single (q : Primes) (k : Kq q) :
    ig (KA.single q k) = hereK q k := by
  apply GA.ext
  intro l
  rcases eq_or_ne l q with rfl|h
  · simp
  · simp [h]

lemma continuous_hereK (q : Primes) : Continuous (hereK q) := by
  simpa [Function.comp_def] using continuous_ig.comp (KA.continuous_single q)

lemma continuous_hereG (q : Primes) : Continuous (hereG q) := by
  apply continuous_of_continuousAt_one
  rw [← map_one (kin q), ContinuousAt, ← (isOpenEmbedding_kin q).map_nhds_eq,
    tendsto_map'_iff]
  exact (continuous_hereK q).continuousAt

lemma GA.semiconj_iff (a x y : GA) :
    SemiconjBy a x y ↔ ∀ q, SemiconjBy (evG q a) (evG q x) (evG q y) :=
  ⟨fun h q => h.map _, fun h => GA.ext (by intro q; rw [map_mul, map_mul]; exact h q)⟩

lemma semiconj_hereG (q : Primes) {a : GA} {x y : Gq q}
    (h : SemiconjBy (evG q a) x y) :
    SemiconjBy a (hereG q x) (hereG q y) := by
  rw [GA.semiconj_iff]
  intro l
  rcases eq_or_ne l q with rfl|n
  · simpa using h
  · simp [n, SemiconjBy]

lemma commute_hereG (q : Primes) {a : GA} {x : Gq q}
    (h : Commute (evG q a) x) : Commute a (hereG q x) :=
  semiconj_hereG q h

lemma conjugate_hereG (q : Primes) (a : GA) (x : Gq q) :
    a * hereG q x * a⁻¹ = hereG q (evG q a * x * (evG q a)⁻¹) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply semiconj_hereG
  simp [SemiconjBy]

lemma commute_hereG_ne {q l : Primes} (h : q ≠ l) (x : Gq q) (y : Gq l) :
    Commute (hereG q x) (hereG l y) := by
  apply commute_hereG
  rw [evG_hereG_ne h.symm]
  exact Commute.one_left _

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Compact -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

namespace KA

def det : KA →* UnitHat where
  toFun k := fun q => GL2.det (k q)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul ..

@[simp] lemma det_apply (k : KA) (q : Primes) : det k q = (k q).det := rfl

lemma continuous_det : Continuous det :=
  continuous_pi fun q => GL2.continuous_det.comp (continuous_apply q)


def scalar : UnitHat →* KA where
  toFun u := fun q => GL2.scalar (u q)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul ..

@[simp] lemma scalar_apply (u : UnitHat) (q : Primes) :
    scalar u q = GL2.scalar (u q) := rfl

lemma continuous_scalar : Continuous scalar :=
  continuous_pi fun q => GL2.continuous_scalar.comp (continuous_apply q)

@[simp] lemma det_scalar (u : UnitHat) : det (scalar u) = u ^ 2 :=
  funext fun _ => GL2.det_scalar _

def diagA : UnitHat →* KA where
  toFun u := fun q => GL2.diagA (u q)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul ..

@[simp] lemma diagA_apply (u : UnitHat) (q : Primes) :
    diagA u q = GL2.diagA (u q) := rfl

lemma continuous_diagA : Continuous diagA :=
  continuous_pi fun q => GL2.continuous_diagA.comp (continuous_apply q)

@[simp] lemma det_diagA (u : UnitHat) : det (diagA u) = u :=
  funext fun _ => GL2.det_diagA _

def diagD : UnitHat →* KA where
  toFun u := fun q => GL2.diagD (u q)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul ..

@[simp] lemma diagD_apply (u : UnitHat) (q : Primes) :
    diagD u q = GL2.diagD (u q) := rfl

lemma continuous_diagD : Continuous diagD :=
  continuous_pi fun q => GL2.continuous_diagD.comp (continuous_apply q)

@[simp] lemma det_diagD (u : UnitHat) : det (diagD u) = u :=
  funext fun _ => GL2.det_diagD _


def pack : KA →* GL2 ZHat where
  toFun k := ⟨fun q => (k q).a, fun q => (k q).b, fun q => (k q).c, fun q => (k q).d,
    (UnitHat.val.toHomUnits (det k)).isUnit⟩
  map_one' := by apply GL2.ext <;> rfl
  map_mul' _ _ := by apply GL2.ext <;> ext q <;> simp

@[simp] lemma pack_a (k : KA) (q : Primes) : (pack k).a q = (k q).a := rfl
@[simp] lemma pack_b (k : KA) (q : Primes) : (pack k).b q = (k q).b := rfl
@[simp] lemma pack_c (k : KA) (q : Primes) : (pack k).c q = (k q).c := rfl
@[simp] lemma pack_d (k : KA) (q : Primes) : (pack k).d q = (k q).d := rfl

lemma continuous_pack : Continuous pack := by
  apply GL2.continuous_hom
  · exact continuous_pi fun q => GL2.continuous_a.comp (continuous_apply q)
  · exact continuous_pi fun q => GL2.continuous_b.comp (continuous_apply q)
  · exact continuous_pi fun q => GL2.continuous_c.comp (continuous_apply q)
  · exact continuous_pi fun q => GL2.continuous_d.comp (continuous_apply q)

variable (N : ℕ) [NeZero N]


def res : KA →* GL2 (ZMod N) :=
  (GL2.map (ZHat.res N)).comp pack

lemma continuous_res : Continuous (res N) :=
  (GL2.continuous_map (ZHat.continuous_res N)).comp continuous_pack

lemma res_a (k : KA) : (res N k).a = ZHat.res N (pack k).a := rfl
lemma res_b (k : KA) : (res N k).b = ZHat.res N (pack k).b := rfl
lemma res_c (k : KA) : (res N k).c = ZHat.res N (pack k).c := rfl
lemma res_d (k : KA) : (res N k).d = ZHat.res N (pack k).d := rfl

@[simp] lemma det_res (k : KA) :
    (res N k).det = UnitHat.res N (det k) :=
  Units.ext (by
    change (GL2.det (GL2.map (ZHat.res N) (pack k)) : ZMod N) = _
    rw [GL2.det_map]
    rfl)

lemma cast_res {N M : ℕ} [NeZero N] [NeZero M] (h : M ∣ N) (k : KA) :
    GL2.map (ZMod.castHom h (ZMod M)) (res N k) = res M k := by
  apply GL2.ext <;> simp only [GL2.map_a, GL2.map_b, GL2.map_c, GL2.map_d,
    res_a, res_b, res_c, res_d, ZHat.cast_res h]

lemma res_prime_power (q : Primes) (n : ℕ) (k : KA) :
    res (q.val ^ n) k = Kq.res q n (k q) := by
  apply GL2.ext <;> simp [res_a, res_b, res_c, res_d, ZHat.res_prime_power]

lemma res_prime (q : Primes) (k : KA) :
    res q.val k = GL2.map PadicInt.toZMod (k q) := by
  apply GL2.ext <;> simp [res_a, res_b, res_c, res_d, ZHat.res_prime]

@[simp] lemma cut_res (q : Primes) (k : KA) :
    GL2.map (ZHat.cut N q) (res N k) = Kq.res q (N.factorization q.val) (k q) :=
  (cast_res (Nat.ordProj_dvd _ _) k).trans (res_prime_power q _ k)

lemma cut_ext {x y : GL2 (ZMod N)}
    (h : ∀ q, GL2.map (ZHat.cut N q) x = GL2.map (ZHat.cut N q) y) :
    x = y :=
  GL2.ext
    (ZHat.cut_ext _ fun q => congrArg GL2.a (h q))
    (ZHat.cut_ext _ fun q => congrArg GL2.b (h q))
    (ZHat.cut_ext _ fun q => congrArg GL2.c (h q))
    (ZHat.cut_ext _ fun q => congrArg GL2.d (h q))

lemma res_eq_iff (k j : KA) :
    res N k = res N j ↔ ∀ q, Kq.res q (N.factorization q.val) (k q)
      = Kq.res q (N.factorization q.val) (j q) := by
  simp_rw [← cut_res]
  exact ⟨fun h => by rw [h]; exact fun _ => rfl, cut_ext N⟩

lemma res_surjective : Function.Surjective (res N) := by
  intro x
  choose k hk using fun q => Kq.res_surjective q _ (GL2.map (ZHat.cut N q) x)
  refine ⟨k, cut_ext N fun q => ?_⟩
  rw [cut_res, hk]

lemma ext_res {k j : KA} (h : ∀ (N : ℕ) [NeZero N], res N k = res N j) : k = j :=
  funext fun q => Kq.ext_res q fun n => by rw [← res_prime_power, ← res_prime_power, h]

end KA

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Center -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

namespace GL2

variable {R : Type*} [CommRing R]

lemma mem_center (x : GL2 R) :
    x ∈ Subgroup.center (GL2 R) ↔ ∃ u, scalar u = x := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    have hd : x.d = x.a := by
      have e := congrArg b (h (upper 1))
      simpa [add_comm x.a] using e
    have hc : x.c = 0 := by simpa using congrArg a (h (upper 1))
    have hb : x.b = 0 := by simpa using congrArg d (h (lower 1))
    have u : IsUnit x.a := by simpa [hb,hd] using x.unit
    exact ⟨u.unit, GL2.ext rfl hb.symm hc.symm hd.symm⟩
  · rintro ⟨u,rfl⟩ y
    exact (scalar_commute ..).symm.eq

lemma scalar_mem_center (u : Rˣ) : scalar u ∈ Subgroup.center (GL2 R) :=
  (mem_center _).mpr ⟨u,rfl⟩

lemma map_mem_center {S : Type*} [CommRing S] (f : R →+* S) {x : GL2 R}
    (h : x ∈ Subgroup.center _) :
    map f x ∈ Subgroup.center _ := by
  obtain ⟨u,rfl⟩ := (mem_center x).mp h
  rw [map_scalar]
  exact scalar_mem_center _

end GL2


lemma KA.mem_center (k : KA) :
    k ∈ Subgroup.center KA ↔ ∀ q, k q ∈ Subgroup.center (Kq q) := by
  unfold KA
  rw [Subgroup.center_pi]
  simp [Subgroup.mem_pi]

lemma KA.mem_center_iff (k : KA) :
    k ∈ Subgroup.center KA ↔ ∃ u, KA.scalar u = k := by
  rw [KA.mem_center]
  simp_rw [GL2.mem_center]
  constructor
  · intro h
    choose u hu using h
    exact ⟨u, funext hu⟩
  · rintro ⟨u,rfl⟩ q
    exact ⟨_,rfl⟩

lemma GA.mem_center (g : GA) :
    g ∈ Subgroup.center GA ↔ ∀ q, evG q g ∈ Subgroup.center (Gq q) := by
  simp_rw [Subgroup.mem_center_iff]
  constructor
  · intro h q x
    simpa using congrArg (evG q) (h (hereG q x))
  · intro h x
    apply GA.ext
    intro q
    rw [map_mul, map_mul]
    exact h q _

lemma ig_mem_center (k : KA) :
    ig k ∈ Subgroup.center GA ↔ k ∈ Subgroup.center KA := by
  constructor
  · rw [Subgroup.mem_center_iff, Subgroup.mem_center_iff]
    intro h x
    apply ig_injective
    rw [map_mul,map_mul]
    exact h _
  · rw [GA.mem_center, KA.mem_center]
    intro h q
    exact GL2.map_mem_center _ (h q)

lemma hereG_mem_center (q : Primes) {x : Gq q} (h : x ∈ Subgroup.center _) :
    hereG q x ∈ Subgroup.center GA := by
  rw [GA.mem_center]
  intro l
  rcases eq_or_ne l q with rfl|n
  · rwa [evG_hereG]
  · rw [evG_hereG_ne n]
    exact Subgroup.one_mem _

lemma hereK_mem_center (q : Primes) {x : Kq q} (h : x ∈ Subgroup.center _) :
    hereK q x ∈ Subgroup.center GA :=
  hereG_mem_center q (GL2.map_mem_center _ h)

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Level -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


abbrev Level := ∀ q : Primes, Subgroup (Kq q)

namespace Level

variable (L : Level)


structure Good : Prop where
  isOpen : ∀ q, IsOpen (L q : Set (Kq q))
  eventually_top : ∀ᶠ q in cofinite, L q = ⊤


def Central : Prop :=
  ∀ q, Subgroup.center (Kq q) ≤ L q


def ka : Subgroup KA := Subgroup.pi Set.univ L


def ga : Subgroup GA := L.ka.map ig

lemma mem_ka (k : KA) :
    k ∈ L.ka ↔ ∀ q, k q ∈ L q := by simp [ka, Subgroup.mem_pi]

lemma mem_ga (g : GA) :
    g ∈ L.ga ↔ ∃ k ∈ L.ka, ig k = g := Iff.rfl

@[simp] lemma ig_mem_ga (k : KA) : ig k ∈ L.ga ↔ k ∈ L.ka := by
  simp [mem_ga, ig_injective.eq_iff]

@[simp] lemma single_mem_ka (q : Primes) (x : Kq q) :
    KA.single q x ∈ L.ka ↔ x ∈ L q := by
  rw [mem_ka]
  constructor
  · intro h
    simpa using h q
  · intro h l
    rcases eq_or_ne l q with rfl|n
    · simpa
    · simp [n]

@[simp] lemma hereK_mem_ga (q : Primes) (x : Kq q) :
    hereK q x ∈ L.ga ↔ x ∈ L q := by
  rw [← ig_single, ig_mem_ga, single_mem_ka]


lemma mem_ga_iff (g : GA) :
    g ∈ L.ga ↔ ∀ q, evG q g ∈ (L q).map (kin q) := by
  constructor
  · rintro ⟨k,h,rfl⟩ q
    exact ⟨_, (mem_ka ..).mp h q, rfl⟩
  · intro h
    simp only [Subgroup.mem_map] at h
    choose k hk e using h
    exact ⟨k, (mem_ka ..).mpr hk, GA.ext e⟩

lemma ka_mono : Monotone ka :=
  fun _ _ h _ hk => (mem_ka ..).mpr fun q => h q ((mem_ka ..).mp hk q)

lemma ga_mono : Monotone ga :=
  fun _ _ h => Subgroup.map_mono (ka_mono h)

lemma central_iff :
    L.Central ↔ ∀ q u, GL2.scalar u ∈ L q := by
  constructor
  · exact fun h q u => h q (GL2.scalar_mem_center u)
  · intro h q x hx
    obtain ⟨u,rfl⟩ := (GL2.mem_center _).mp hx
    exact h ..

variable {L} {M : Level}

lemma Good.mono (h : L.Good) (e : L ≤ M) : M.Good where
  isOpen q := Subgroup.isOpen_mono (e q) (h.isOpen q)
  eventually_top := h.eventually_top.mono fun q hq => top_unique (hq ▸ e q)

lemma Central.mono (h : L.Central) (e : L ≤ M) : M.Central :=
  fun q => (h q).trans (e q)

lemma Central.le_ka (h : L.Central) : Subgroup.center KA ≤ L.ka :=
  fun _ hk => (mem_ka ..).mpr fun q => h q ((KA.mem_center _).mp hk q)

lemma good_top : Good ⊤ where
  isOpen _ := isOpen_univ
  eventually_top := Eventually.of_forall fun _ => rfl

lemma central_top : Central ⊤ := fun _ => le_top

lemma Good.inf (h : L.Good) (h' : M.Good) : Good (L ⊓ M) where
  isOpen q := (h.isOpen q).inter (h'.isOpen q)
  eventually_top := by
    filter_upwards [h.eventually_top, h'.eventually_top] with q h1 h2
    change L q ⊓ M q = _
    simp [h1,h2]

lemma Central.inf (h : L.Central) (h' : M.Central) : Central (L ⊓ M) :=
  fun q => le_inf (h q) (h' q)


def plus (L : Level) : Level :=
  fun q => L q ⊔ Subgroup.center _

lemma le_plus (L : Level) : L ≤ L.plus :=
  fun _ => le_sup_left

lemma central_plus (L : Level) : L.plus.Central :=
  fun _ => le_sup_right

lemma Good.plus (h : L.Good) : L.plus.Good := h.mono (le_plus _)

lemma plus_mono : Monotone plus :=
  fun _ _ h q => sup_le_sup (h q) le_rfl

lemma plus_le (h : L ≤ M) (c : M.Central) : L.plus ≤ M :=
  fun q => sup_le (h q) (c q)

section Set

variable (L) (q : Primes) (U : Subgroup (Kq q))


def set : Level := Function.update L q U

@[simp] lemma set_self : L.set q U q = U := Function.update_self ..

@[simp] lemma set_ne {l : Primes} (h : l ≠ q) : L.set q U l = L l :=
  Function.update_of_ne h ..

@[simp] lemma set_same : L.set q (L q) = L := by simp [set]

@[simp] lemma set_set (V : Subgroup (Kq q)) :
    (L.set q U).set q V = L.set q V := by simp [set]

variable {L q U}

lemma Good.set (h : L.Good) (u : IsOpen (U : Set (Kq q))) :
    (L.set q U).Good where
  isOpen l := by
    rcases eq_or_ne l q with rfl|n
    · rwa [set_self]
    · rw [set_ne _ _ _ n]
      exact h.isOpen _
  eventually_top := by
    filter_upwards [h.eventually_top, eventually_cofinite_ne q] with l hl n
    rwa [set_ne _ _ _ n]

lemma Central.set (h : L.Central) (u : Subgroup.center _ ≤ U) :
    (L.set q U).Central := by
  intro l
  rcases eq_or_ne l q with rfl|n
  · rwa [set_self]
  · rw [set_ne _ _ _ n]
    exact h l

lemma set_mono {V : Subgroup (Kq q)} (h : L ≤ M) (u : U ≤ V) :
    L.set q U ≤ M.set q V := by
  intro l
  rcases eq_or_ne l q with rfl|n
  · simpa
  · simpa [n] using h l

lemma set_le (h : U ≤ L q) : L.set q U ≤ L := by
  simpa using set_mono (le_refl L) h

lemma le_set (h : L q ≤ U) : L ≤ L.set q U := by
  simpa using set_mono (le_refl L) h

end Set

lemma Good.isOpen_ka (h : L.Good) : IsOpen (L.ka : Set KA) := by
  have e : (L.ka : Set KA) =
      {q | L q ≠ ⊤}.pi (fun q => (L q : Set (Kq q))) := by
    ext k
    simp only [SetLike.mem_coe, mem_ka, Set.mem_pi, Set.mem_ofPred_eq]
    exact ⟨fun e q _ => e q, fun e q => by
      by_cases u : L q = ⊤
      · simp [u]
      · exact e q u⟩
  rw [e]
  exact isOpen_set_pi h.eventually_top (fun q _ => h.isOpen q)

lemma Good.isOpen_ga (h : L.Good) : IsOpen (L.ga : Set GA) :=
  isOpenEmbedding_ig.isOpenMap _ h.isOpen_ka

lemma Good.isClosed_ka (h : L.Good) : IsClosed (L.ka : Set KA) :=
  Subgroup.isClosed_of_isOpen _ h.isOpen_ka

lemma Good.compact_ka (h : L.Good) : IsCompact (L.ka : Set KA) :=
  h.isClosed_ka.isCompact

lemma Good.compact_ga (h : L.Good) : IsCompact (L.ga : Set GA) :=
  h.compact_ka.image continuous_ig

end Level

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Principal -/
section
section
noncomputable section


namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

namespace Level



def full (N : ℕ) : Level :=
  fun q => ball q (N.factorization q.val)

lemma full_apply (N : ℕ) (q : Primes) :
    full N q = ball q (N.factorization q.val) := rfl

lemma full_of_not_dvd {N : ℕ} {q : Primes} (h : ¬ q.val ∣ N) :
    full N q = ⊤ := by
  simp [full, Nat.factorization_eq_zero_of_not_dvd h]

lemma good_full (N : ℕ) : (full N).Good where
  isOpen _ := isOpen_ball ..
  eventually_top := by
    by_cases h : N = 0
    · exact Eventually.of_forall fun q => by simp [full, h]
    exact (large_not_dvd h).mono fun _ d => full_of_not_dvd d

lemma full_anti {N M : ℕ} (hN : N ≠ 0) (h : M ∣ N) :
    full N ≤ full M :=
  fun q => ball_anti q
    ((Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hN h) hN).mpr h _)

@[simp] lemma full_prime_power (q : Primes) (n : ℕ) :
    full (q.val ^ n) q = ball q n := by
  simp [full, q.property.factorization_pow]


def gamma0 (N : ℕ) : Level :=
  fun q => flag q (N.factorization q.val)

lemma gamma0_apply (N : ℕ) (q : Primes) :
    gamma0 N q = flag q (N.factorization q.val) := rfl

lemma gamma0_of_not_dvd {N : ℕ} {q : Primes} (h : ¬ q.val ∣ N) :
    gamma0 N q = ⊤ := by
  simp [gamma0, Nat.factorization_eq_zero_of_not_dvd h]

lemma good_gamma0 (N : ℕ) : (gamma0 N).Good where
  isOpen _ := isOpen_flag ..
  eventually_top := by
    by_cases h : N = 0
    · exact Eventually.of_forall fun q => by simp [gamma0, h]
    exact (large_not_dvd h).mono fun _ d => gamma0_of_not_dvd d

lemma gamma0_anti {N M : ℕ} (hN : N ≠ 0) (h : M ∣ N) :
    gamma0 N ≤ gamma0 M :=
  fun q => flag_anti q
    ((Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hN h) hN).mpr h _)

@[simp] lemma gamma0_prime_power (q : Primes) (n : ℕ) :
    gamma0 (q.val ^ n) q = flag q n := by
  simp [gamma0, q.property.factorization_pow]


def gamma1 (N : ℕ) : Level :=
  fun q => flagOne q (N.factorization q.val)

lemma gamma1_apply (N : ℕ) (q : Primes) :
    gamma1 N q = flagOne q (N.factorization q.val) := rfl

lemma gamma1_of_not_dvd {N : ℕ} {q : Primes} (h : ¬ q.val ∣ N) :
    gamma1 N q = ⊤ := by
  simp [gamma1, Nat.factorization_eq_zero_of_not_dvd h]

lemma good_gamma1 (N : ℕ) : (gamma1 N).Good where
  isOpen _ := isOpen_flagOne ..
  eventually_top := by
    by_cases h : N = 0
    · exact Eventually.of_forall fun q => by simp [gamma1, h]
    exact (large_not_dvd h).mono fun _ d => gamma1_of_not_dvd d

lemma gamma1_anti {N M : ℕ} (hN : N ≠ 0) (h : M ∣ N) :
    gamma1 N ≤ gamma1 M :=
  fun q => flagOne_anti q
    ((Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hN h) hN).mpr h _)

@[simp] lemma gamma1_prime_power (q : Primes) (n : ℕ) :
    gamma1 (q.val ^ n) q = flagOne q n := by
  simp [gamma1, q.property.factorization_pow]

lemma full_le_gamma1 (N : ℕ) : full N ≤ gamma1 N := fun _ => ball_le_flagOne ..

lemma gamma1_le_gamma0 (N : ℕ) : gamma1 N ≤ gamma0 N := fun _ => flagOne_le_flag ..

lemma central_gamma0 (N : ℕ) : (gamma0 N).Central :=
  (central_iff _).mpr fun _ _ => scalar_mem_flag ..

lemma mem_full (N : ℕ) [NeZero N] (k : KA) :
    k ∈ (full N).ka ↔ KA.res N k = 1 := by
  rw [mem_ka, ← map_one (KA.res N), KA.res_eq_iff]
  simp [full, mem_ball]

lemma full_ka (N : ℕ) [NeZero N] :
    (full N).ka = (KA.res N).ker :=
  SetLike.ext fun k => mem_full N k

instance (N : ℕ) : (full N).ka.Normal where
  conj_mem _ hx k :=
    (mem_ka ..).mpr fun q =>
      (inferInstance : (ball q (N.factorization q.val)).Normal).conj_mem _
        ((mem_ka ..).mp hx q) (k q)

lemma mem_gamma0 (N : ℕ) [NeZero N] (k : KA) :
    k ∈ (gamma0 N).ka ↔ (KA.res N k).c = 0 := by
  rw [mem_ka, KA.res_c, ← map_zero (ZHat.res N), ZHat.res_eq_iff]
  simp [gamma0, mem_flag]

lemma mem_gamma1 (N : ℕ) [NeZero N] (k : KA) :
    k ∈ (gamma1 N).ka ↔ (KA.res N k).c = 0 ∧ (KA.res N k).d = 1 := by
  rw [mem_ka, KA.res_c, KA.res_d, ← map_zero (ZHat.res N), ← map_one (ZHat.res N)]
  simp_rw [ZHat.res_eq_iff]
  simp [gamma1, mem_flagOne, forall_and]

lemma directed_contains {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {ι : Type*} [Nonempty ι] (s : ι → Set X) (sc : ∀ i, IsClosed (s i))
    (sd : Directed (· ⊇ ·) s) {U : Set X} (h : ∀ x, (∀ i, x ∈ s i) → U ∈ 𝓝 x) :
    ∃ i, s i ⊆ U := by
  obtain ⟨i,hi⟩ := isOpen_interior (s := U) |>.isClosed_compl.isCompact
    |>.elim_directed_family_closed s sc (by
      apply Set.disjoint_left.mpr
      intro x hn hx
      exact hn (mem_interior_iff_mem_nhds.mpr (h x (Set.mem_iInter.mp hx)))) sd
  refine ⟨i, fun x hx => interior_subset ?_⟩
  by_contra hn
  exact (Set.disjoint_left.mp hi hn) hx

lemma full_basis_ka :
    (𝓝 (1 : KA)).HasBasis (fun N => N ≠ 0) (fun N => ((full N).ka : Set KA)) := by
  constructor
  intro U
  constructor
  · intro h
    have : Nonempty {N : ℕ // N ≠ 0} := ⟨1, one_ne_zero⟩
    refine Exists.elim (directed_contains
      (fun N : {N : ℕ // N ≠ 0} => ((full N.val).ka : Set KA))
      (fun _ => (good_full _).isClosed_ka) ?_ (U := U) ?_) (fun N e => ⟨N.val,N.property,e⟩)
    · rintro ⟨N,hN⟩ ⟨M,hM⟩
      have hn := mul_ne_zero hN hM
      exact ⟨⟨N*M,hn⟩, ka_mono (full_anti hn (dvd_mul_right ..)),
        ka_mono (full_anti hn (dvd_mul_left ..))⟩
    · intro k hk
      have e : k = 1 := KA.ext_res fun N _ => by
        rw [map_one, ← mem_full]
        exact hk ⟨N,NeZero.ne N⟩
      rwa [e]
  · rintro ⟨N,_,h⟩
    exact mem_of_superset ((good_full N).isOpen_ka.mem_nhds (Subgroup.one_mem _)) h

lemma full_basis_ga :
    (𝓝 (1 : GA)).HasBasis (fun N => N ≠ 0) (fun N => ((full N).ga : Set GA)) := by
  rw [← map_one ig, ← isOpenEmbedding_ig.map_nhds_eq]
  exact full_basis_ka.map ig

lemma ka_le_iff {L M : Level} : L.ka ≤ M.ka ↔ L ≤ M :=
  ⟨fun h q x hx => (single_mem_ka ..).mp (h ((single_mem_ka L q x).mpr hx)), fun h => ka_mono h⟩

lemma ga_le_iff {L M : Level} : L.ga ≤ M.ga ↔ L ≤ M :=
  ⟨fun h q x hx => (hereK_mem_ga ..).mp (h ((hereK_mem_ga L q x).mpr hx)), fun h => ga_mono h⟩

lemma Good.exists_full {L : Level} (h : L.Good) :
    ∃ N, N ≠ 0 ∧ full N ≤ L := by
  obtain ⟨N,e,h⟩ := full_basis_ka.mem_iff.mp (h.isOpen_ka.mem_nhds (Subgroup.one_mem _))
  exact ⟨N,e,ka_le_iff.mp h⟩


def tiny (q : Primes) := full (q.val ^ 2)


def neat (q : Primes) := (tiny q).plus

lemma tiny_le_neat (q : Primes) : tiny q ≤ neat q := le_plus _

@[simp] lemma tiny_self (q : Primes) : tiny q q = ball q 2 :=
  full_prime_power ..

lemma full_prime_power_ne {q l : Primes} (n : ℕ) (h : l ≠ q) :
    full (q.val ^ n) l = ⊤ := by
  apply full_of_not_dvd
  intro d
  exact h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq l.property q.property).mp
    (l.property.dvd_of_dvd_pow d)))

@[simp] lemma tiny_ne {q l : Primes} (h : l ≠ q) : tiny q l = ⊤ :=
  full_prime_power_ne _ h

@[simp] lemma neat_ne {q l : Primes} (h : l ≠ q) : neat q l = ⊤ :=
  top_unique (by simpa [h] using tiny_le_neat q l)

lemma good_tiny (q : Primes) : (tiny q).Good := good_full _

lemma good_neat (q : Primes) : (neat q).Good := (good_tiny q).plus

lemma central_neat (q : Primes) : (neat q).Central := central_plus _

end Level

lemma ball_basis (q : Primes) :
    (𝓝 (1 : Kq q)).HasBasis (fun _ => True) (fun n => (ball q n : Set (Kq q))) := by
  constructor
  intro U
  constructor
  · intro h
    have e : (fun k : KA => k q) ⁻¹' U ∈ 𝓝 (1 : KA) :=
      (continuous_apply q).continuousAt h
    obtain ⟨N,_,d⟩ := Level.full_basis_ka.mem_iff.mp e
    refine ⟨N.factorization q.val, trivial, fun x hx => ?_⟩
    have : KA.single q x q ∈ U := d ((Level.single_mem_ka (Level.full N) q x).mpr hx)
    rwa [KA.single_self] at this
  · rintro ⟨n,_,h⟩
    exact mem_of_superset ((isOpen_ball q n).mem_nhds (Subgroup.one_mem _)) h

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Rational -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

lemma rat_integer (x : ℚ) (h : ∀ q : Primes, ‖(x : ℚ_[q])‖ ≤ 1) :
    ∃ a : ℤ, ↑a = x := by
  have e : x.den = 1 := by
    by_contra hn
    obtain ⟨q,p,d⟩ := Nat.exists_prime_and_dvd hn
    have : Fact (Nat.Prime q) := ⟨p⟩
    exact (padic_isUnit_natCast ⟨q,p⟩ _).mp (PadicInt.isUnit_den x (h _)) d
  exact ⟨x.num, by simpa [e] using x.num_div_den⟩

lemma pos_rat_unit (x : ℚ) (hx : 0 < x)
    (h : ∀ q : Primes, ‖(x : ℚ_[q])‖ = 1) : x = 1 := by
  obtain ⟨a,ha⟩ := rat_integer x fun q => (h q).le
  obtain ⟨b,hb⟩ := rat_integer x⁻¹ fun q => by simp [h]
  have e : (a : ℚ) * b = 1 := by rw [ha,hb,mul_inv_cancel₀ hx.ne']
  have u := IsUnit.of_mul_eq_one (a := a) b (by exact_mod_cast e)
  rcases Int.isUnit_iff.mp u with rfl|rfl <;> norm_num at ha <;> linarith

lemma rat_eventually_integral (x : ℚ) :
    ∀ᶠ q : Primes in cofinite, ‖(x : ℚ_[q])‖ ≤ 1 :=
  (large_not_dvd x.den_nz).mono fun _ d => Padic.norm_rat_le_one d


lemma rat_eventually_unit (x : ℚ) (h : x ≠ 0) :
    ∀ᶠ q : Primes in cofinite, ‖(x : ℚ_[q])‖ = 1 := by
  filter_upwards [rat_eventually_integral x, rat_eventually_integral x⁻¹] with q hx hy
  have p : 0 < ‖(x : ℚ_[q])‖ := norm_pos_iff.mpr (by exact_mod_cast h)
  rw [Rat.cast_inv, norm_inv, inv_le_one₀ p] at hy
  exact hx.antisymm hy


def qrat (q : Primes) : QG →* Gq q :=
  (GL2.map (Rat.castHom _)).comp QG.toGL2

section

variable (q : Primes) (x : QG)

@[simp] lemma qrat_a : (qrat q x).a = x.m.a := rfl
@[simp] lemma qrat_b : (qrat q x).b = x.m.b := rfl
@[simp] lemma qrat_c : (qrat q x).c = x.m.c := rfl
@[simp] lemma qrat_d : (qrat q x).d = x.m.d := rfl

@[simp] lemma det_qrat :
    (qrat q x).det = Units.map (Rat.castHom ℚ_[q]) x.m.det :=
  GL2.det_map _ _

lemma qrat_injective : Function.Injective (qrat q) :=
  fun _ _ h => QG.ext (GL2.map_injective _ (Rat.castHom ℚ_[q]).injective h)

lemma qrat_eventually_integral : ∀ᶠ q in cofinite, qrat q x ∈ integral q := by
  filter_upwards [rat_eventually_integral x.m.a, rat_eventually_integral x.m.b,
    rat_eventually_integral x.m.c, rat_eventually_integral x.m.d,
    rat_eventually_unit _ x.m.det.ne_zero] with q a b c d h
  rw [integral, mem_kin_range, det_qrat]
  exact ⟨a,b,c,d,h⟩

end


def irat : QG →* GA where
  toFun x := GA.of (fun q => qrat q x) (qrat_eventually_integral x)
  map_one' := GA.ext fun q => map_one (qrat q)
  map_mul' x y := GA.ext fun q => map_mul (qrat q) x y

@[simp] lemma evG_irat (q : Primes) (x : QG) : evG q (irat x) = qrat q x := rfl

lemma irat_injective : Function.Injective irat :=
  fun _ _ h => qrat_injective default (congrArg (evG _) h)


def sgK : SG →* KA where
  toFun x := fun q => sg ℤ_[q] x
  map_one' := funext fun _ => map_one _
  map_mul' x y := funext fun _ => map_mul _ x y

@[simp] lemma sgK_apply (γ : SG) (q : Primes) :
    sgK γ q = sg ℤ_[q] γ := rfl

@[simp] lemma kin_sg (γ : SG) (q : Primes) :
    kin q (sg _ γ) = sg _ γ := map_sg ..

@[simp] lemma qrat_sgQ (q : Primes) (γ : SG) :
    qrat q (sgQ γ) = sg _ γ := map_sg ..

@[simp] lemma irat_sgQ (γ : SG) :
    irat (sgQ γ) = ig (sgK γ) := by
  apply GA.ext
  intro q
  simp

lemma sgK_injective : Function.Injective sgK :=
  fun _ _ h => sg_injective _ (congrFun h default)

@[simp] lemma det_sgK (γ : SG) : KA.det (sgK γ) = 1 := by
  funext q
  simp

@[simp] lemma res_sgK (N : ℕ) [NeZero N] (γ : SG) :
    KA.res N (sgK γ) = sg _ γ := by
  apply KA.cut_ext
  intro q
  simp [Kq.res]


lemma irat_mem_range_ig (x : QG) :
    irat x ∈ ig.range ↔ ∃ γ, sgQ γ = x := by
  constructor
  · intro h
    have h' (q : Primes) := (mem_kin_range q (qrat q x)).mp ((mem_range_ig _).mp h q)
    obtain ⟨a,ha⟩ := rat_integer x.m.a (fun q => (h' q).1)
    obtain ⟨b,hb⟩ := rat_integer x.m.b (fun q => (h' q).2.1)
    obtain ⟨c,hc⟩ := rat_integer x.m.c (fun q => (h' q).2.2.1)
    obtain ⟨d,hd⟩ := rat_integer x.m.d (fun q => (h' q).2.2.2.1)
    have e := pos_rat_unit _ x.pos (fun q => by
      have := (h' q).2.2.2.2
      rw [det_qrat] at this
      exact this)
    rw [GL2.val_det, ← ha, ← hb, ← hc, ← hd] at e
    exact ⟨⟨!![a,b;c,d], by rw [Matrix.det_fin_two_of]; exact_mod_cast e⟩,
      QG.ext (GL2.ext ha hb hc hd)⟩
  · rintro ⟨γ,rfl⟩
    exact ⟨_, (irat_sgQ γ).symm⟩

lemma exists_sg_of_irat_eq_ig {x : QG} {k : KA} (h : irat x = ig k) :
    ∃ γ, sgQ γ = x ∧ sgK γ = k := by
  obtain ⟨γ,rfl⟩ := (irat_mem_range_ig x).mp ⟨_,h.symm⟩
  rw [irat_sgQ] at h
  exact ⟨γ,rfl,ig_injective h⟩

variable (q : Primes)

@[simp] lemma qrat_turn : qrat q QG.turn = GL2.turn := GL2.map_turn _

@[simp] lemma qrat_upper (x : ℚ) :
    qrat q (QG.upper x) = GL2.upper ↑x := GL2.map_upper _ _

@[simp] lemma qrat_lower (x : ℚ) :
    qrat q (QG.lower x) = GL2.lower ↑x := GL2.map_lower _ _

@[simp] lemma qrat_scalar (u : ℚˣ) :
    qrat q (QG.scalar u) = GL2.scalar (Units.map (Rat.castHom ℚ_[q]) u) :=
  GL2.map_scalar _ _

@[simp] lemma qrat_diagA (x : ℚ) (hx : 0 < x) :
    qrat q (QG.diagA x hx) =
      GL2.diagA (Units.map (Rat.castHom ℚ_[q]) (Units.mk0 _ hx.ne')) :=
  GL2.map_diagA _ _

@[simp] lemma qrat_diagD (x : ℚ) (hx : 0 < x) :
    qrat q (QG.diagD x hx) =
      GL2.diagD (Units.map (Rat.castHom ℚ_[q]) (Units.mk0 _ hx.ne')) :=
  GL2.map_diagD _ _

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Gamma -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology



def GammaQ (N : ℕ) : Subgroup QG :=
  (Level.full N).ga.comap irat

lemma mem_GammaQ (N : ℕ) (x : QG) :
    x ∈ GammaQ N ↔ irat x ∈ (Level.full N).ga := Iff.rfl

lemma GammaQ_anti {N M : ℕ} (hN : N ≠ 0) (h : M ∣ N) : GammaQ N ≤ GammaQ M :=
  Subgroup.comap_mono (Level.ga_mono (Level.full_anti hN h))

lemma Level.exists_sgQ {L : Level} {x : QG} (h : irat x ∈ L.ga) :
    ∃ γ, sgQ γ = x := by
  obtain ⟨_,_,e⟩ := h
  exact (irat_mem_range_ig _).mp ⟨_,e⟩

lemma GammaQ.exists_sgQ {N : ℕ} {x : QG} (h : x ∈ GammaQ N) :
    ∃ γ, sgQ γ = x :=
  Level.exists_sgQ ((mem_GammaQ ..).mp h)

lemma sgQ_mem_GammaQ (N : ℕ) [NeZero N] (γ : SG) :
    sgQ γ ∈ GammaQ N ↔ sg (ZMod N) γ = 1 := by
  rw [mem_GammaQ, irat_sgQ, Level.ig_mem_ga, Level.mem_full, res_sgK]


lemma Level.full_conj (N : ℕ) (k : KA) {x : GA}
    (h : x ∈ (Level.full N).ga) :
    ig k * x * (ig k)⁻¹ ∈ (Level.full N).ga := by
  obtain ⟨u,hu,rfl⟩ := h
  rw [← map_inv, ← map_mul, ← map_mul, Level.ig_mem_ga]
  exact (inferInstance : (Level.full N).ka.Normal).conj_mem u hu k

lemma mem_GammaQ_iff_conj (N : ℕ) (k : KA) (x : QG) :
    x ∈ GammaQ N ↔ (ig k)⁻¹ * irat x * ig k ∈ (Level.full N).ga := by
  rw [mem_GammaQ]
  constructor
  · intro h
    simpa using Level.full_conj N k⁻¹ h
  · intro h
    simpa [mul_assoc] using Level.full_conj N k h

lemma GammaQ.conj_sgQ (γ : SG) {x : QG} {N : ℕ} (h : x ∈ GammaQ N) :
    sgQ γ * x * (sgQ γ)⁻¹ ∈ GammaQ N := by
  rw [mem_GammaQ, map_mul, map_mul, map_inv, irat_sgQ]
  exact Level.full_conj _ _ h

lemma exists_GammaQ {P : GA → Prop} (h : ∀ᶠ g in 𝓝 1, P g) :
    ∃ N, N ≠ 0 ∧ ∀ x ∈ GammaQ N, P (irat x) := by
  obtain ⟨N,hN,e⟩ := Level.full_basis_ga.mem_iff.mp h
  exact ⟨N,hN,fun _ hx => e hx⟩


def congrFilter : Filter QG :=
  Filter.comap irat (𝓝 1)

lemma congrFilter_basis :
    congrFilter.HasBasis (fun N => N ≠ 0) (fun N => (GammaQ N : Set QG)) :=
  Level.full_basis_ga.comap irat

lemma congrFilter_iff {P : QG → Prop} :
    (∀ᶠ x in congrFilter, P x) ↔ ∃ N, N ≠ 0 ∧ ∀ x ∈ GammaQ N, P x := by
  rw [congrFilter_basis.eventually_iff]
  rfl

lemma tendsto_irat : Tendsto irat congrFilter (𝓝 1) :=
  tendsto_comap

lemma eventually_GammaQ (N : ℕ) : ∀ᶠ x in congrFilter, x ∈ GammaQ N :=
  tendsto_irat.eventually ((Level.good_full N).isOpen_ga.mem_nhds (Subgroup.one_mem _))

lemma tendsto_conj_congr (x : QG) :
    Tendsto (fun y => x * y * x⁻¹) congrFilter congrFilter := by
  apply tendsto_comap_iff.mpr
  simp only [Function.comp_def, map_mul, map_inv]
  simpa using (tendsto_irat.const_mul (irat x)).mul_const (irat x)⁻¹

lemma GammaQ.exists_conj (x : QG) (N : ℕ) :
    ∃ M, M ≠ 0 ∧ ∀ y ∈ GammaQ M, x * y * x⁻¹ ∈ GammaQ N :=
  congrFilter_iff.mp ((tendsto_conj_congr x).eventually (eventually_GammaQ N))

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.GammaCompat -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open CongruenceSubgroup

variable (N : ℕ) [NeZero N] (γ : SG)

lemma sgK_mem_full :
    sgK γ ∈ (Level.full N).ka ↔ γ ∈ Gamma N := by
  simp [Level.mem_full, GL2.ext_iff]

lemma GammaQ_compat : sgQ γ ∈ GammaQ N ↔ γ ∈ Gamma N := by
  rw [mem_GammaQ, irat_sgQ, Level.ig_mem_ga, sgK_mem_full]

lemma GammaQ_eq : GammaQ N = (Gamma N).map sgQ := by
  ext x
  constructor
  · intro h
    obtain ⟨γ,rfl⟩ := GammaQ.exists_sgQ h
    exact ⟨_,(GammaQ_compat ..).mp h,rfl⟩
  · rintro ⟨γ,h,rfl⟩
    exact (GammaQ_compat ..).mpr h

lemma sgK_mem_gamma0 :
    sgK γ ∈ (Level.gamma0 N).ka ↔ γ ∈ Gamma0 N := by
  simp [Level.mem_gamma0]


lemma sgK_mem_gamma1 :
    sgK γ ∈ (Level.gamma1 N).ka ↔ γ ∈ Gamma1 N := by
  rw [Level.mem_gamma1, res_sgK, sg_c, sg_d, Gamma1_mem]
  constructor
  · rintro ⟨c,d⟩
    have e := congrArg Units.val (det_sg (ZMod N) γ)
    rw [GL2.val_det] at e
    exact ⟨by simpa [c,d] using e, d, c⟩
  · exact fun h => ⟨h.2.2,h.2.1⟩

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Line -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open scoped OnePoint


abbrev P := OnePoint ℚ


section

variable {K : Type*} [Field K]

open scoped Classical in

def ratio (a c : K) : OnePoint K :=
  if c = 0 then ∞ else ↑(a/c)

lemma ratio_eq [DecidableEq K] (a c : K) :
    ratio a c = if c = 0 then ∞ else ↑(a/c) := by
  by_cases h : c = 0 <;> simp [ratio,h]

@[simp] lemma ratio_zero (a : K) : ratio a 0 = ∞ := by simp [ratio]

lemma ratio_ne_zero (a : K) {c : K} (h : c ≠ 0) : ratio a c = ↑(a/c) := by
  simp [ratio,h]

@[simp] lemma ratio_one (a : K) : ratio a 1 = ↑a := by simp [ratio]

@[simp] lemma ratio_eq_infty (a c : K) : ratio a c = ∞ ↔ c = 0 := by
  by_cases h : c = 0 <;> simp [ratio,h]

lemma ratio_mul (a c : K) {t : K} (h : t ≠ 0) :
    ratio (a * t) (c * t) = ratio a c := by
  rcases eq_or_ne c 0 with rfl|hc
  · simp
  rw [ratio_ne_zero _ (mul_ne_zero hc h), ratio_ne_zero _ hc, mul_div_mul_right _ _ h]

namespace GL2

open scoped Classical in
instance lineAction : MulAction (GL2 K) (OnePoint K) :=
  curtain (MulAction.compHom _ toGL.toMonoidHom)

variable (g : GL2 K)

lemma smul_infty : g • (∞ : OnePoint K) = ratio g.a g.c := by
  classical
  rw [ratio_eq, lineAction, curtain_eq]
  exact OnePoint.smul_infty_eq_ite (toGL g)

lemma smul_coe (x : K) :
    g • (x : OnePoint K) = ratio (g.a * x + g.b) (g.c * x + g.d) := by
  classical
  rw [ratio_eq, lineAction, curtain_eq]
  exact OnePoint.smul_some_eq_ite (g := toGL g)

lemma toGL_smul [DecidableEq K] (x : OnePoint K) : toGL g • x = g • x := by
  cases x
  · rw [OnePoint.smul_infty_eq_ite, smul_infty, ratio_eq]; rfl
  · rw [OnePoint.smul_some_eq_ite, smul_coe, ratio_eq]; rfl

lemma smul_ratio (x y : K) (h : x ≠ 0 ∨ y ≠ 0) :
    g • ratio x y = ratio (g.a * x + g.b * y) (g.c * x + g.d * y) := by
  rcases eq_or_ne y 0 with rfl|hy
  · have hx : x ≠ 0 := h.resolve_right (not_not.mpr rfl)
    simp [smul_infty, ratio_mul _ _ hx]
  rw [ratio_ne_zero _ hy, smul_coe, ← ratio_mul _ _ hy]
  simp [add_mul, mul_assoc, hy]

@[simp] lemma scalar_smul (u : Kˣ) (x : OnePoint K) : scalar u • x = x := by
  cases x <;> simp [smul_infty, smul_coe, ratio]

lemma map_smul_line {L : Type*} [Field L] (f : K →+* L) (x : OnePoint K) :
    OnePoint.map f (g • x) = map f g • OnePoint.map f x := by
  classical
  rw [← toGL_smul, OnePoint.map_smul, ← toGL_smul]
  have h : Matrix.GeneralLinearGroup.map f (toGL g) = toGL (map f g) := by
    apply Units.ext
    exact (mat_map g f).symm
  rw [h]

end GL2

end

namespace QG

instance : MulAction QG P := MulAction.compHom _ toGL2

variable (g : QG)

lemma smul_def (x : P) : g • x = g.m • x := rfl

lemma smul_infty : g • (∞ : P) = ratio g.m.a g.m.c := GL2.smul_infty _

@[simp] lemma smul_infty_eq : g • (∞ : P) = ∞ ↔ g.m.c = 0 := by
  rw [smul_infty, ratio_eq_infty]

lemma smul_coe (x : ℚ) :
    g • (x : P) = ratio (g.m.a * x + g.m.b) (g.m.c * x + g.m.d) :=
  GL2.smul_coe _ _

lemma smul_zero :
    g • ((0 : ℚ) : P) = ratio g.m.b g.m.d := by simp [smul_coe]

lemma smul_ratio (x y : ℚ) (h : x ≠ 0 ∨ y ≠ 0) :
    g • ratio x y = ratio (g.m.a * x + g.m.b * y) (g.m.c * x + g.m.d * y) :=
  GL2.smul_ratio _ _ _ h

@[simp] lemma scalar_smul (u : ℚˣ) (x : P) : scalar u • x = x := GL2.scalar_smul _ _

end QG

open scoped Matrix

lemma exists_SG_col (a c : ℤ) (h : IsCoprime a c) :
    ∃ γ : SG, γ 0 0 = a ∧ γ 1 0 = c := by
  obtain ⟨d,b,h⟩ := h
  exact ⟨⟨!![a, -b; c, d], by rw [Matrix.det_fin_two_of]; linear_combination h⟩,
    rfl, rfl⟩

lemma exists_sgQ_infty (x : P) : ∃ γ : SG, sgQ γ • (∞ : P) = x := by
  cases x using OnePoint.rec with
  | infty => exact ⟨1, by simp⟩
  | coe x =>
    obtain ⟨γ,h,k⟩ := exists_SG_col _ _ x.isCoprime_num_den
    use γ
    rw [QG.smul_infty, sgQ_m, sg_a, sg_c, h, k, Int.cast_natCast,
      ratio_ne_zero _ (by exact_mod_cast x.den_nz), Rat.num_div_den]

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Rational -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart
open UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped LaurentSeries

open Auto Filter


structure Line (u : QG) (a b : ℚ) : Prop where
  pos : 0 < a
  upper : u.m.c = 0
  act (τ : ℍ) : ((u • τ : ℍ) : ℂ) = a * (τ : ℂ) + b

lemma line_of_upper (u : QG) (h : u.m.c = 0) : Line u (u.m.a / u.m.d) (u.m.b / u.m.d) := by
  have hp := u.pos
  rw [GL2.val_det, h, mul_zero, sub_zero] at hp
  refine ⟨div_pos_iff.mpr (mul_pos_iff.mp hp), h, fun τ => ?_⟩
  rw [coe_QG_smul, h]
  push_cast
  ring


def phase (b : ℚ) (N : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * b / N)) (Complex.exp_ne_zero _)

variable {N M : ℕ} {u : QG} {a b : ℚ}

lemma Line.param (h : Line u a b) (d : ℕ)
    (hd : a / (N : ℚ) = (d : ℚ) / M) (τ : ℍ) :
    q N (u • τ) = phase b N * q M τ ^ d := by
  have h' : (a : ℂ) / N = (d : ℂ) / M := by
    simpa using congrArg (fun r : ℚ => (r : ℂ)) hd
  simp only [q, Function.Periodic.qParam, h.act, phase, Units.val_mk0,
    Complex.ofReal_natCast, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  linear_combination 2 * Real.pi * Complex.I * (τ : ℂ) * h'

variable {f : ℍ → ℂ}

lemma Line.expansion (h : Line u a b) (d : ℕ+)
    (hd : a / (N : ℚ) = (d : ℚ) / M)
    {s} (hs : HasExpansion N f s) :
    HasExpansion M (fun τ => f (u • τ))
      (LaurentSeries.expand d (LaurentSeries.rescale (phase b N) s)) := by
  filter_upwards [(tendsto_QG_smul h.upper).eventually hs] with τ ht
  rw [LaurentSeries.hasSumAt_expand, LaurentSeries.hasSumAt_rescale, ← h.param d hd]
  exact ht

lemma positive_ratio {r : ℚ} (hr : 0 < r) : ∃ d m : ℕ+, r = (d : ℚ) / m := by
  have hn := Rat.num_pos.mpr hr
  refine ⟨⟨r.num.toNat, by omega⟩, ⟨r.den, r.den_pos⟩, ?_⟩
  change r = (r.num.toNat : ℚ) / r.den
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hn.le, Rat.num_div_den]

variable [NeZero N] [NeZero M]

lemma Line.slow (h : Line u a b) (hf : Expands N f) :
    Slow (fun τ => f (u • τ)) := by
  obtain ⟨d, m, e⟩ := positive_ratio
    (div_pos h.pos (Nat.cast_pos.mpr (NeZero.pos N)))
  exact (h.expansion d e hf.has).expands.slow

open scoped OnePoint in
lemma factor_sg (g : QG) : ∃ γ u, sgQ γ * u = g ∧ u.m.c = 0 := by
  obtain ⟨γ, h⟩ := exists_sgQ_infty (g • (∞ : Auto.P))
  exact ⟨γ, _, mul_inv_cancel_left .., (QG.smul_infty_eq _).mp
    (by rw [mul_smul, ← h, inv_smul_smul])⟩

lemma weak_fixed (hf : Weak N 0 f) {g : QG} (hg : g ∈ GammaQ N) (τ : ℍ) :
    f (g • τ) = f τ := by
  rw [GammaQ_eq] at hg
  obtain ⟨γ, hγ, rfl⟩ := hg
  rw [sgQ_smul, ← slash_weight_zero f, hf.fixed γ hγ]

lemma weak_slow (hf : Weak N 0 f) (g : QG) : Slow (fun τ => f (g • τ)) := by
  obtain ⟨γ, u, rfl, hu⟩ := factor_sg g
  simpa only [mul_smul, sgQ_smul, slash_weight_zero] using
    (line_of_upper u hu).slow (hf.expansions γ)

lemma weak_pre (hf : Weak N 0 f) (g : QG)
    (hg : ∀ y ∈ GammaQ M, g * y * g⁻¹ ∈ GammaQ N) :
    Weak M 0 (fun τ => f (g • τ)) := by
  refine .mkSlow ?_ (hf.holo.comp (mdiff_QG_smul g)) (fun γ => ?_)
  · intro γ hγ
    funext τ
    rw [slash_weight_zero]
    simpa only [mul_smul, inv_smul_smul, sgQ_smul] using
      weak_fixed hf (hg _ ((GammaQ_compat ..).mpr hγ)) (g • τ)
  · convert weak_slow hf (g * sgQ γ) using 1
    ext τ
    rw [slash_weight_zero, mul_smul, sgQ_smul]

lemma Works.pre (h : Works f) (g : QG) : Works (fun τ => f (g • τ)) := by
  obtain ⟨m, _, hf⟩ := h.level
  obtain ⟨n, hn, hg⟩ := GammaQ.exists_conj g m
  have : NeZero n := ⟨hn⟩
  exact works (weak_pre hf g hg)

lemma exists_pre (g : QG) :
    ∃ φ : X →+* X, ∀ x, Light x → φ x = shape (fun τ => face x (g • τ)) := by
  let pre : (ℍ → ℂ) →+* (ℍ → ℂ) :=
    { toFun := fun f τ => f (g • τ)
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  let F := pre.comp animate.toRingHom
  have works (x : lightAlg) : Works (F x) := (Light.works x.prop).pre _
  let ψ : lightAlg →+* X :=
    { toFun := fun x => shape (F x)
      map_zero' := by rw [map_zero, shape_zero]
      map_one' := by rw [map_one, shape_one]
      map_add' := fun x y => by rw [map_add, (works x).shape_add (works y)]
      map_mul' := fun x y => by rw [map_mul, (works x).shape_mul (works y)] }
  have inj : Function.Injective ψ := by
    intro x y e
    have h := (works x).eq (works y) e
    apply Subtype.ext
    apply Light.eq x.prop y.prop
    funext τ
    have hz : face x (g • g⁻¹ • τ) = face y (g • g⁻¹ • τ) := congrFun h _
    rwa [smul_inv_smul] at hz
  obtain ⟨φ, hφ⟩ := lift_map ψ inj
  exact ⟨φ, fun x h => hφ ⟨x, h⟩⟩


def ratAct (g : QG) : X →+* X := (exists_pre g⁻¹).choose

lemma ratAct_shape (g : QG) (hf : Works f) :
    ratAct g (shape f) = shape (fun τ => f (g⁻¹ • τ)) := by
  rw [ratAct, (exists_pre _).choose_spec _ hf.light, hf.face_shape]

lemma Light.rat {x} (hx : Light x) (g : QG) : Light (ratAct g x) := by
  obtain ⟨f, hf, rfl⟩ := hx
  rw [ratAct_shape g hf]
  exact (hf.pre _).light

lemma Light.face_rat {x} (hx : Light x) (g : QG) :
    face (ratAct g x) = fun τ => face x (g⁻¹ • τ) := by
  obtain ⟨f, hf, rfl⟩ := hx
  rw [ratAct_shape g hf, hf.face_shape]
  exact (hf.pre _).face_shape

lemma ratAct_const (g : QG) (c : ℂ) : ratAct g (constX c) = constX c := by
  rw [← shape_const, ratAct_shape g (.const _)]

lemma hom_induction (x : X) {P : X → Prop}
    (sh : ∀ f, Works f → P (shape f))
    (div : ∀ a b, P a → P b → P (a/b)) : P x := by
  obtain ⟨_, _, ⟨_, ha, rfl⟩, ⟨_, hb, rfl⟩, _, rfl⟩ := light_surj x
  exact div _ _ (sh _ ha) (sh _ hb)

lemma ratAct_mul (g h : QG) (x : X) : ratAct (g*h) x = ratAct g (ratAct h x) := by
  induction x using hom_induction with
  | sh f hf =>
      rw [ratAct_shape _ hf, ratAct_shape _ hf, ratAct_shape _ (hf.pre _)]
      simp only [mul_inv_rev, mul_smul]
  | div a b ha hb => rw [map_div₀, ha, hb, map_div₀, map_div₀]

lemma ratAct_one (x : X) : ratAct 1 x = x := by
  induction x using hom_induction with
  | sh f hf => rw [ratAct_shape _ hf]; simp
  | div a b ha hb => rw [map_div₀, ha, hb]

lemma ratAct_scalar (u : ℚˣ) (x : X) : ratAct (QG.scalar u) x = x := by
  induction x using hom_induction with
  | sh f hf =>
      rw [ratAct_shape _ hf]
      simp only [← map_inv, scalar_QG_smul]
  | div a b ha hb => rw [map_div₀, ha, hb]

lemma ratAct_fixed {x : X} (hx : x ∈ full N) {g : QG} (hg : g ∈ GammaQ N) :
    ratAct g x = x := by
  refine full_induction hx (P := fun x => ratAct g x = x) ?_ ?_ ?_ ?_
  · intro f hf
    rw [ratAct_shape _ (works hf), show (fun τ => f (g⁻¹ • τ)) = f from
      funext (weak_fixed hf (inv_mem hg))]
  · intro _ _ h h'; rw [map_add, h, h']
  · intro _ _ h h'; rw [map_mul, h, h']
  · intro _ h; rw [map_inv₀, h]


def Reads (N : ℕ) [NeZero N] (x : X) (s : ℂ⸨X⸩) : Prop :=
  qxp x = widen N s

namespace Reads

variable {x y : X} {s t : ℂ⸨X⸩}

lemma unique (h : Reads N x s) (h' : Reads N x t) : s = t :=
  widen_inj N (h.symm.trans h')

lemma eq (h : Reads N x s) (h' : Reads N y s) : x = y :=
  qxp_inj (h.trans h'.symm)

lemma const (c : ℂ) : Reads N (constX c) (HahnSeries.C c) := by
  rw [Reads, qxp_constX, widen_C]

lemma add (h : Reads N x s) (h' : Reads N y t) : Reads N (x+y) (s+t) := by
  rw [Reads, map_add, map_add, h, h']

lemma mul (h : Reads N x s) (h' : Reads N y t) : Reads N (x*y) (s*t) := by
  rw [Reads, map_mul, map_mul, h, h']

lemma pow (h : Reads N x s) (n : ℕ) : Reads N (x^n) (s^n) := by
  rw [Reads, map_pow, map_pow, h]

lemma inv (h : Reads N x s) : Reads N x⁻¹ s⁻¹ := by
  rw [Reads, map_inv₀, map_inv₀, h]

lemma div (h : Reads N x s) (h' : Reads N y t) : Reads N (x/y) (s/t) := by
  rw [Reads, map_div₀, map_div₀, h, h']

lemma expand (h : Reads N x s) (d : ℕ+) :
    Reads (N * d) x (LaurentSeries.expand d s) := by
  rw [Reads, widen_expand, h]

lemma coeff (h : Reads N x s) (i : ℤ) :
    (qxp x).coeff (expn N i) = s.coeff i := by
  rw [h, widen_coeff]

lemma ne (h : Reads N x s) : s ≠ 0 ↔ x ≠ 0 := by
  rw [← map_ne_zero (widen N), ← h, map_ne_zero]

lemma based_iff (h : Reads N x s) (K) : x ∈ based K ↔ ∀ i, s.coeff i ∈ K := by
  rw [mem_based, h]
  constructor
  · exact fun hk i => by rw [← widen_coeff (N := N)]; exact hk _
  · intro hk r
    by_cases hr : r ∈ Set.range (expn N)
    · obtain ⟨i, rfl⟩ := hr
      rw [widen_coeff]
      exact hk i
    rw [widen_out _ hr]
    exact zero_mem _

lemma of_shape (hf : Weak N 0 f) : Reads N (shape f) (expansion N f) :=
  shape_qxp hf

lemma of_has (hf : Works f) (hs : HasExpansion N f s) :
    Reads N (shape f) s := by
  obtain ⟨m, _, hw⟩ := hf.level
  exact (shape_qxp hw).trans (widen_eq hw.has hs)

end Reads

lemma reads {x : X} (hx : x ∈ full N) : ∃ s, Reads N x s :=
  full_induction hx (P := fun x => ∃ s, Reads N x s)
    (fun _ hf => ⟨_, .of_shape hf⟩)
    (by rintro _ _ ⟨_, h⟩ ⟨_, h'⟩; exact ⟨_, h.add h'⟩)
    (by rintro _ _ ⟨_, h⟩ ⟨_, h'⟩; exact ⟨_, h.mul h'⟩)
    (by rintro _ ⟨_, h⟩; exact ⟨_, h.inv⟩)

lemma Line.reads (h : Line u⁻¹ a b) (d : ℕ+)
    (hd : a / (N : ℚ) = (d : ℚ) / M)
    {x} (hx : x ∈ full N) {s} (hs : Reads N x s) :
    Reads M (ratAct u x) (LaurentSeries.expand d (LaurentSeries.rescale (phase b N) s)) := by
  let φ : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩ := (LaurentSeries.expand d).comp (LaurentSeries.rescale (phase b N))
  suffices hh : ∃ s, Reads N x s ∧ Reads M (ratAct u x) (φ s) by
    obtain ⟨t, ht, ht'⟩ := hh
    exact hs.unique ht ▸ ht'
  refine full_induction hx (P := fun x => ∃ s, Reads N x s ∧ Reads M (ratAct u x) (φ s))
    ?_ ?_ ?_ ?_
  · intro f hf
    rw [ratAct_shape _ (works hf)]
    exact ⟨_, .of_shape hf, .of_has ((works hf).pre _) (h.expansion d hd hf.has)⟩
  · rintro _ _ ⟨_, h₁, h₂⟩ ⟨_, h₃, h₄⟩
    exact ⟨_, h₁.add h₃, by rw [map_add, map_add]; exact h₂.add h₄⟩
  · rintro _ _ ⟨_, h₁, h₂⟩ ⟨_, h₃, h₄⟩
    exact ⟨_, h₁.mul h₃, by rw [map_mul, map_mul]; exact h₂.mul h₄⟩
  · rintro _ ⟨_, h₁, h₂⟩
    exact ⟨_, h₁.inv, by rw [map_inv₀, map_inv₀]; exact h₂.inv⟩

lemma ex_expn (x : X) (r : ℚ) :
    ∃ N, ∃ _ : NeZero N, x ∈ full N ∧ ∃ i, expn N i = r := by
  obtain ⟨m, hm, hx⟩ := full_cover x
  refine ⟨r.den * m, ⟨(Nat.mul_pos r.den_pos hm).ne'⟩, full_mono (dvd_mul_left ..) hx,
    r.num * m, ?_⟩
  rw [expn_apply, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_div_mul_right _ _
    (by positivity), Rat.num_div_den]

lemma Line.coeff (h : Line u⁻¹ a b) (x : X) (r : ℚ) :
    (qxp (ratAct u x)).coeff (a*r) =
      Complex.exp (2 * Real.pi * Complex.I * b * r) * (qxp x).coeff r := by
  obtain ⟨n, _, hx, i, rfl⟩ := ex_expn x r
  obtain ⟨d, m, hd⟩ := positive_ratio
    (div_pos h.pos (Nat.cast_pos.mpr (NeZero.pos n)))
  obtain ⟨s, hs⟩ := FieldChart.reads hx
  have e : a * expn n i = expn m ((d : ℤ) * i) := by
    rw [expn_apply, expn_apply, Int.cast_mul, Int.cast_natCast]
    linear_combination (i : ℚ) * hd
  rw [e, (h.reads d hd hx hs).coeff, LaurentSeries.coeff_expand_mul,
    LaurentSeries.coeff_rescale, Units.val_zpow_eq_zpow_val, phase, Units.val_mk0,
    ← Complex.exp_int_mul, hs.coeff, expn_apply, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  ring_nf

lemma Line.coeff_b0 (h : Line u⁻¹ a 0) (x : X) (r : ℚ) :
    (qxp (ratAct u x)).coeff (a*r) = (qxp x).coeff r := by
  rw [h.coeff]
  simp

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Orbit -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart
open UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped LaurentSeries

open Auto

variable {N : ℕ} [NeZero N] {x : X}

lemma Light.weak_of_fixed (hx : Light x)
    (h : ∀ g ∈ GammaQ N, ratAct g x = x) : Weak N 0 (face x) := by
  obtain ⟨m, _, hw⟩ := hx.works.level
  apply hw.level
  intro γ hγ
  have e := hx.face_rat (sgQ γ)⁻¹
  rw [h _ (inv_mem ((GammaQ_compat ..).mpr hγ)), inv_inv] at e
  funext τ
  rw [slash_weight_zero, ← sgQ_smul]
  exact (congrFun e τ).symm

lemma Light.full_of_fixed (hx : Light x)
    (h : ∀ g ∈ GammaQ N, ratAct g x = x) : x ∈ full N :=
  hx.shape_face ▸ shape_full (hx.weak_of_fixed h)

lemma Light.weak (hx : Light x) (hm : x ∈ full N) : Weak N 0 (face x) :=
  hx.weak_of_fixed (fun _ => ratAct_fixed hm)


abbrev sgAct (γ : SG) := ratAct (sgQ γ)

lemma sgAct_mul (γ δ : SG) (x : X) :
    sgAct (γ*δ) x = sgAct γ (sgAct δ x) := by
  rw [sgAct, map_mul, ratAct_mul]

lemma sgAct_one (x : X) : sgAct 1 x = x := by rw [sgAct, map_one, ratAct_one]

lemma sgAct_congr (hx : x ∈ full N) {γ δ}
    (h : sg (ZMod N) γ = sg (ZMod N) δ) : sgAct γ x = sgAct δ x := by
  have e : sgAct (γ⁻¹ * δ) x = x := by
    apply ratAct_fixed hx
    rw [sgQ_mem_GammaQ, map_mul, map_inv, h, inv_mul_cancel]
  calc
    _ = sgAct γ (sgAct (γ⁻¹ * δ) x) := by rw [e]
    _ = _ := by rw [← sgAct_mul, mul_inv_cancel_left]

lemma finite_sg (N : ℕ) [NeZero N] : ∃ s : Finset SG,
    ∀ γ, ∃ δ ∈ s, ∀ x ∈ full N, sgAct γ x = sgAct δ x := by
  classical
  let r := sg (ZMod N)
  let f : GL2 (ZMod N) → SG := Function.invFun r
  have h := Set.finite_range f
  refine ⟨h.toFinset, fun γ => ⟨f (r γ), h.mem_toFinset.mpr ⟨_, rfl⟩, fun x hx =>
    sgAct_congr hx (Function.invFun_eq ⟨γ, rfl⟩).symm⟩⟩

lemma finite_sg_orbit (x : X) : (Set.range (fun γ => sgAct γ x)).Finite := by
  obtain ⟨n, hn, hx⟩ := full_cover x
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨s, hs⟩ := finite_sg n
  refine (s.finite_toSet.image (fun γ => sgAct γ x)).subset ?_
  rintro _ ⟨γ, rfl⟩
  obtain ⟨δ, hm, he⟩ := hs γ
  exact ⟨δ, hm, (he x hx).symm⟩

def shell (x : X) := (finite_sg_orbit x).toFinset

lemma mem_shell {y} : y ∈ shell x ↔ ∃ γ, sgAct γ x = y :=
  Set.Finite.mem_toFinset _

lemma mem_shell_self (x : X) : x ∈ shell x :=
  mem_shell.mpr ⟨1, sgAct_one _⟩

omit [NeZero N] in
lemma shell_subset (hx : x ∈ full N) {s : Finset SG}
    (hs : ∀ γ, ∃ δ ∈ s, ∀ y ∈ full N, sgAct γ y = sgAct δ y) :
    (shell x : Set X) ⊆ (fun γ => sgAct γ x) '' (s : Set SG) := by
  intro y hy
  obtain ⟨γ, rfl⟩ := mem_shell.mp hy
  obtain ⟨δ, hm, he⟩ := hs γ
  exact ⟨δ, hm, (he x hx).symm⟩

lemma prod_shell {A : Type*} [CommMonoid A] (f : X → A) (x) (γ : SG) :
    ∏ y ∈ shell x, f (sgAct γ y) = ∏ y ∈ shell x, f y := by
  refine Finset.prod_bij (fun y _ => sgAct γ y) ?_
    (fun _ _ _ _ h => (sgAct γ).injective h) ?_ (fun _ _ => rfl)
  · intro y hy
    obtain ⟨δ, rfl⟩ := mem_shell.mp hy
    exact mem_shell.mpr ⟨_, sgAct_mul ..⟩
  · intro y hy
    obtain ⟨δ, rfl⟩ := mem_shell.mp hy
    exact ⟨sgAct (γ⁻¹ * δ) x, mem_shell.mpr ⟨_, rfl⟩,
      by rw [← sgAct_mul, mul_inv_cancel_left]⟩

lemma denominator_one (x : X) : ∃ d ∈ full 1, Light d ∧ d ≠ 0 ∧ Light (x*d) := by
  classical
  obtain ⟨a, b, ha, hb, hn, e⟩ := light_surj x
  let d := ∏ y ∈ shell b, y
  have l (y) (hy : y ∈ shell b) : Light y := by
    obtain ⟨γ, rfl⟩ := mem_shell.mp hy
    exact hb.rat _
  have hd : Light d := lightAlg.prod_mem l
  refine ⟨d, hd.full_of_fixed ?_, hd, Finset.prod_ne_zero_iff.mpr ?_, ?_⟩
  · intro g hg
    obtain ⟨γ, rfl⟩ := GammaQ.exists_sgQ hg
    unfold d; rw [map_prod]
    exact prod_shell id b γ
  · intro y hy
    obtain ⟨γ, rfl⟩ := mem_shell.mp hy
    exact (map_ne_zero _).mpr hn
  · have e' : x*b = a := ((div_eq_iff hn).mp e).symm
    unfold d
    rw [← Finset.mul_prod_erase (shell b) (fun y => y) (mem_shell_self b), ← mul_assoc, e']
    exact ha.mul (lightAlg.prod_mem (fun y hy => l y (Finset.mem_of_mem_erase hy)))

lemma full_of_fixed (h : ∀ g ∈ GammaQ N, ratAct g x = x) : x ∈ full N := by
  obtain ⟨d, hd, _, dn, hxd⟩ := denominator_one x
  have hm := full_mono (one_dvd N) hd
  have hx : x*d ∈ full N := hxd.full_of_fixed fun g hg => by
    rw [map_mul, h g hg, ratAct_fixed hm hg]
  simpa only [mul_div_cancel_right₀ _ dn] using div_mem hx hm

lemma full_one_iff : x ∈ full 1 ↔ ∀ γ, sgAct γ x = x := by
  constructor
  · intro h γ
    apply ratAct_fixed h
    rw [GammaQ_compat, CongruenceSubgroup.Gamma_one_top]
    exact Subgroup.mem_top _
  · intro h
    apply full_of_fixed
    intro g hg
    obtain ⟨γ, rfl⟩ := GammaQ.exists_sgQ hg
    exact h γ

lemma sgAct_full (hx : x ∈ full N) (γ : SG) : sgAct γ x ∈ full N := by
  apply full_of_fixed
  intro g hg
  apply (ratAct (sgQ γ⁻¹)).injective
  rw [sgAct, ← ratAct_mul, ← ratAct_mul, ← ratAct_mul]
  have h := ratAct_fixed hx (GammaQ.conj_sgQ γ⁻¹ hg)
  simpa only [map_inv, inv_inv, mul_assoc, inv_mul_cancel, ratAct_one] using h

open Polynomial hiding X


def conjugates (x : X) : Polynomial X :=
  ∏ y ∈ shell x, (Polynomial.X - C y)

lemma monic_conjugates (x : X) : (conjugates x).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

lemma natDegree_conjugates (x : X) : (conjugates x).natDegree = (shell x).card := by
  rw [conjugates, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

lemma eval_conjugates (x : X) : (conjugates x).eval x = 0 := by
  rw [conjugates, eval_prod]
  exact Finset.prod_eq_zero (mem_shell_self x) (by simp)

lemma conjugates_full (x : X) (i : ℕ) : (conjugates x).coeff i ∈ full 1 := by
  rw [full_one_iff]
  intro γ
  have e : (conjugates x).map (sgAct γ) = conjugates x := by
    unfold conjugates
    rw [Polynomial.map_prod]
    simpa only [Polynomial.map_sub, map_X, map_C] using
      prod_shell (fun z => Polynomial.X - C z) x γ
  rw [← coeff_map, e]

lemma conjugates_mem (R : Subring X) (h : ∀ γ, sgAct γ x ∈ R) (i : ℕ) :
    (conjugates x).coeff i ∈ R := by
  have he : conjugates x ∈ lifts R.subtype := by
    refine prod_mem (fun y hy => (mem_lifts _).mpr ?_)
    obtain ⟨γ, rfl⟩ := mem_shell.mp hy
    exact ⟨Polynomial.X - C ⟨_, h γ⟩, by rw [Polynomial.map_sub, map_X, map_C]; rfl⟩
  obtain ⟨p, hp⟩ := (mem_lifts _).mp he
  rw [← hp, coeff_map]
  exact (p.coeff i).prop

lemma conjugates_degree (N : ℕ) [NeZero N] :
    ∃ D : ℕ, ∀ x ∈ full N, (conjugates x).natDegree ≤ D := by
  classical
  obtain ⟨s, hs⟩ := finite_sg N
  refine ⟨s.card, fun x hx => ?_⟩
  rw [natDegree_conjugates]
  have sub : shell x ⊆ s.image (fun γ => sgAct γ x) := by
    rw [← Finset.coe_subset, Finset.coe_image]
    exact shell_subset hx hs
  exact (Finset.card_le_card sub).trans Finset.card_image_le

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.Transcendence.Shared.TatePeriod -/
section
section
noncomputable section

open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence


def tatePeriod : ℂ := 2 * (Real.pi : ℂ) * Complex.I

@[simp]
lemma tatePeriod_ne_zero : tatePeriod ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

def tatePeriodUnit : ℂˣ := Units.mk0 _ tatePeriod_ne_zero

@[simp]
lemma val_tatePeriodUnit : (tatePeriodUnit : ℂ) = tatePeriod := rfl

@[simp]
lemma conj_tatePeriod : conj tatePeriod = -tatePeriod := by
  simp [tatePeriod, map_ofNat]

@[simp]
lemma exp_tatePeriod : Complex.exp tatePeriod = 1 := Complex.exp_two_pi_mul_I

end OAI.NumberTheory.Transcendence
end
end
end

/- @MOD OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weierstrass -/
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open Filter Topology PeriodPair

variable {f g : ℂ → ℂ} {x y z : ℂ} {L M : PeriodPair}


def ExtHol (f : ℂ → ℂ) (x : ℂ) : Prop :=
  ∃ g, AnalyticAt ℂ g x ∧ f =ᶠ[𝓝[≠] x] g

def fill (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  limUnder (𝓝[≠] x) f

lemma fill_of_eq (hg : ContinuousAt g x) (h : f =ᶠ[𝓝[≠] x] g) :
    fill f x = g x :=
  ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' h.symm).limUnder_eq

lemma fill_apply (h : ContinuousAt f x) : fill f x = f x :=
  fill_of_eq h .rfl

namespace ExtHol

lemma analytic (h : AnalyticAt ℂ f x) : ExtHol f x := ⟨_, h, .rfl⟩

lemma congr (hf : ExtHol f x) (h : f =ᶠ[𝓝[≠] x] g) : ExtHol g x :=
  let ⟨_, ha, he⟩ := hf; ⟨_, ha, h.symm.trans he⟩

lemma fill_eq (hf : ExtHol f x) : fill f =ᶠ[𝓝[≠] x] f := by
  obtain ⟨g, hg, e⟩ := hf
  filter_upwards [eventually_nhdsNE_eventually_nhds_iff.mpr e, e,
    hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with y ey hy hay
  rw [hy]
  exact fill_of_eq hay.continuousAt (ey.filter_mono nhdsWithin_le_nhds)

lemma hol (hf : ExtHol f x) : AnalyticAt ℂ (fill f) x := by
  obtain ⟨g, hg, e⟩ := id hf
  exact hg.congr (eventuallyEq_nhds_of_eventuallyEq_nhdsNE (hf.fill_eq.trans e)
    (fill_of_eq hg.continuousAt e)).symm

lemma add (hf : ExtHol f x) (hg : ExtHol g x) : ExtHol (fun t => f t + g t) x :=
  ⟨_, hf.hol.add hg.hol, hf.fill_eq.symm.add hg.fill_eq.symm⟩

lemma sub (hf : ExtHol f x) (hg : ExtHol g x) : ExtHol (fun t => f t - g t) x :=
  ⟨_, hf.hol.sub hg.hol, hf.fill_eq.symm.sub hg.fill_eq.symm⟩

lemma mul (hf : ExtHol f x) (hg : ExtHol g x) : ExtHol (fun t => f t * g t) x :=
  ⟨_, hf.hol.mul hg.hol, hf.fill_eq.symm.mul hg.fill_eq.symm⟩

lemma comp (hf : ExtHol f (g x)) (hg : AnalyticAt ℂ g x)
    (h : Tendsto g (𝓝[≠] x) (𝓝[≠] g x)) :
    ExtHol (fun t => f (g t)) x :=
  ⟨_, hf.hol.comp hg, hf.fill_eq.symm.comp_tendsto h⟩

end ExtHol

lemma punct_inj (hf : ContinuousAt f x) (hi : Function.Injective f) :
    Tendsto f (𝓝[≠] x) (𝓝[≠] f x) :=
  hf.continuousWithinAt.tendsto_nhdsWithin fun _ h => hi.ne h

lemma punct_add (x y : ℂ) : Tendsto (· + y) (𝓝[≠] x) (𝓝[≠] (x+y)) :=
  punct_inj (by fun_prop) (add_left_injective y)

lemma punct_sub (x y : ℂ) : Tendsto (· - y) (𝓝[≠] x) (𝓝[≠] (x-y)) :=
  punct_add x (-y)


def Per (f : ℂ → ℂ) (z : ℂ) : Prop :=
  ∀ x, (fun y => f (y + z)) =ᶠ[𝓝[≠] x] f

namespace Per

lemma of_periodic (h : Function.Periodic f z) : Per f z := fun _ => .of_forall h

lemma add (hx : Per f x) (hy : Per f y) : Per f (x+y) := by
  intro t
  simp_rw [← add_assoc]
  exact ((hy _).comp_tendsto (punct_add t x)).trans (hx t)

lemma neg (hz : Per f z) : Per f (-z) := by
  intro t
  filter_upwards [(punct_add t (-z)).eventually (hz _)] with u hu
  simpa using hu.symm

lemma lattice (h₁ : Per f L.ω₁) (h₂ : Per f L.ω₂) {w} (hw : w ∈ L.lattice) : Per f w :=
        let S : AddSubgroup ℂ := {
          carrier := {w | Per f w}
          zero_mem' := of_periodic (by simp [Function.Periodic])
    /- -/ add_mem' := add
          neg_mem' := neg
        }
        have h : L.lattice ≤ S.toIntSubmodule :=
          Submodule.span_le.mpr (Set.pair_subset_iff.mpr ⟨h₁,h₂⟩)
        h hw

lemma translate (h : Per f z) (hx : ExtHol f (x+z)) : ExtHol f x :=
  (hx.comp (g := (· + z)) (by fun_prop) (punct_add x z)).congr (h x)

lemma fill_periodic (h : Per f z) (hf : ∀ x, ExtHol f x) : Function.Periodic (fill f) z :=
  fun t => (fill_of_eq ((hf _).hol.continuousAt.comp (by fun_prop))
    ((h t).symm.trans ((hf _).fill_eq.symm.comp_tendsto (punct_add t z)))).symm

end Per


lemma elliptic_const (L : PeriodPair) (h₁ : Per f L.ω₁) (h₂ : Per f L.ω₂)
    (hf : ∀ x, ExtHol f x) (x y) : fill f x = fill f y := by
  have hd : Differentiable ℂ (fill f) := fun z => (hf z).hol.differentiableAt
  exact hd.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic L.lattice _ hd.continuous fun t _ hz =>
      (Per.lattice h₁ h₂ hz).fill_periodic hf t).isBounded x y

lemma ext_lattice (h₁ : Per f L.ω₁) (h₂ : Per f L.ω₂) (h0 : ExtHol f 0)
    (h : ∀ x, x ∉ L.lattice → ExtHol f x) (x) : ExtHol f x := by
  by_cases hx : x ∈ L.lattice
  · exact (Per.lattice h₁ h₂ hx).neg.translate (by simpa using h0)
  · exact h x hx



lemma off_lat (h : x ∉ L.lattice) : ∀ᶠ t in 𝓝 x, t ∉ L.lattice :=
  L.isClosed_lattice.isOpen_compl.mem_nhds h

lemma punct_off (L : PeriodPair) (x : ℂ) : ∀ᶠ t in 𝓝[≠] x, t ∉ L.lattice := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds x] with y hy hne hmem
  exact hy ⟨hmem,hne⟩

lemma ana_X (h : x ∉ L.lattice) : AnalyticAt ℂ ℘[L] x :=
  L.analyticOnNhd_weierstrassP x h

lemma ana_Y (h : x ∉ L.lattice) : AnalyticAt ℂ ℘'[L] x :=
  L.analyticOnNhd_derivWeierstrassP x h

lemma deriv_X (h : x ∉ L.lattice) : HasDerivAt ℘[L] (℘'[L] x) x := by
  simpa using (ana_X h).differentiableAt.hasDerivAt

lemma expand_X (L : PeriodPair) (z : ℂ) : ℘[L] z = L.weierstrassPExcept 0 z + 1 / z^2 := by
  simpa using (L.weierstrassPExcept_add 0 z).symm

lemma expand_Y (L : PeriodPair) (z : ℂ) : ℘'[L] z = L.derivWeierstrassPExcept 0 z - 2 / z^3 := by
  simpa using (L.derivWeierstrassPExcept_sub 0 z).symm

lemma per_X (h : z ∈ L.lattice) : Function.Periodic ℘[L] z :=
  L.periodic_weierstrassP ⟨_, h⟩

lemma per_Y (h : z ∈ L.lattice) : Function.Periodic ℘'[L] z :=
  L.periodic_derivWeierstrassP ⟨_, h⟩

lemma meromorphic_id (hf : Meromorphic f) (hg : Meromorphic g)
    (h : f =ᶠ[𝓝[≠] x] g) (z) : f =ᶠ[𝓝[≠] z] g := by
  rw [eventuallyEq_iff_sub] at h ⊢
  have h := (meromorphicOrderAt_eq_top_iff (f := f - g)).mpr h
  exact (meromorphicOrderAt_eq_top_iff (f := f - g)).mp <|
    not_not.mp fun hn => (hf.sub hg).meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ z) (Set.mem_univ x) hn h

lemma pole_X (h : x ∈ L.lattice) : ¬ ExtHol ℘[L] x := by
  rintro ⟨g,hg,e⟩
  have : 0 ≤ meromorphicOrderAt ℘[L] x := by
    rw [meromorphicOrderAt_congr e]
    exact hg.meromorphicOrderAt_nonneg
  rw [L.order_weierstrassP x h] at this
  exact (by decide : ¬ (0 : WithTop ℤ) ≤ -2) this

set_option maxHeartbeats 800000 in
lemma surj_X (L : PeriodPair) (c : ℂ) : ∃ z, z ∉ L.lattice ∧ ℘[L] z = c := by
  by_contra! h
  let f z := 1 / (℘[L] z - c)
  have hp z (hz : z ∈ L.lattice) : Per f z :=
    .of_periodic fun t => by simp only [f, per_X hz t]
  have h₁ := hp _ L.ω₁_mem_lattice
  have h₂ := hp _ L.ω₂_mem_lattice
  have hf z (hz : z ∉ L.lattice) : AnalyticAt ℂ f z :=
    analyticAt_const.div ((ana_X hz).sub analyticAt_const) (sub_ne_zero.mpr (h z hz))
  let g z := z^2 / (1 + z^2 * (L.weierstrassPExcept 0 z - c))
  have hg : AnalyticAt ℂ g 0 := by
    unfold g
    have := L.analyticAt_weierstrassPExcept 0
    fun_prop (disch := simp)
  have e : f =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [eventually_mem_nhdsWithin] with z hz
    change z ≠ 0 at hz
    have he : 1 + z^2 * (L.weierstrassPExcept 0 z - c) = z^2 * (℘[L] z - c) := by
      rw [expand_X]; field_simp; ring
    rw [show f z = 1 / (℘[L] z - c) from rfl,
      ← mul_div_mul_left _ _ (pow_ne_zero 2 hz), ← he, mul_one]
  obtain ⟨z,hz⟩ := (punct_off L 0).exists
  have he := elliptic_const L h₁ h₂
    (ext_lattice (L:=L) h₁ h₂ ⟨g,hg,e⟩ fun t ht => .analytic (hf t ht)) z 0
  rw [fill_of_eq hg.continuousAt e, fill_apply (hf z hz).continuousAt] at he
  simp [f,g,sub_ne_zero.mpr (h z hz)] at he

lemma cubic_surj (L : PeriodPair) (h : y^2 = 4*x^3 - L.g₂*x - L.g₃) :
    ∃ z, z ∉ L.lattice ∧ ℘[L] z = x ∧ ℘'[L] z = y := by
  obtain ⟨z,hz,rfl⟩ := surj_X L x
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((L.derivWeierstrassP_sq z hz).trans h.symm)
      with he | he
  · exact ⟨z, hz, rfl, he⟩
  · exact ⟨-z, by simpa, L.weierstrassP_neg z, by rw [derivWeierstrassP_neg, he, neg_neg]⟩

lemma punct_Y (L : PeriodPair) (x : ℂ) : ∀ᶠ t in 𝓝[≠] x, ℘'[L] t ≠ 0 := by
  refine (L.meromorphic_derivWeierstrassP x).eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
  intro h
  have hc c : 0 = 4*c^3 - L.g₂*c - L.g₃ := by
    obtain ⟨z,hz,rfl⟩ := surj_X L c
    rw [← L.derivWeierstrassP_sq z hz, ← fill_apply (ana_Y hz).continuousAt]
    have e := meromorphic_id L.meromorphic_derivWeierstrassP
      (hg := show Meromorphic (fun _ => (0 : ℂ)) from fun _ => analyticAt_const.meromorphicAt) h z
    rw [fill_of_eq continuousAt_const e]; norm_num
  have : (0 : ℂ) = 24 := by linear_combination hc 2 - 2 * hc 1 + hc 0
  norm_num at this

lemma deriv_Y (h : x ∉ L.lattice) :
    HasDerivAt ℘'[L] (6 * ℘[L] x ^ 2 - L.g₂ / 2) x := by
  suffices e : deriv ℘'[L] x = 6 * ℘[L] x ^ 2 - L.g₂ / 2 by
    rw [← e]
    exact (ana_Y h).differentiableAt.hasDerivAt
  rw [← fill_apply (ana_Y h).deriv.continuousAt]
  refine fill_of_eq (g := fun z => 6 * ℘[L] z ^ 2 - L.g₂ / 2) ?_ ?_
  · have := (ana_X h).continuousAt; fun_prop
  filter_upwards [punct_off L x, punct_Y L x] with z hz hn
  have dx := deriv_X hz
  have hc := (((dx.pow 3).const_mul 4).sub (dx.const_mul L.g₂)).sub_const L.g₃
  have e := ((ana_Y hz).differentiableAt.hasDerivAt.pow 2).unique
    (hc.congr_of_eventuallyEq ((off_lat hz).mono (fun t ht => L.derivWeierstrassP_sq t ht)))
  norm_num at e
  apply mul_left_cancel₀ hn
  linear_combination e / 2

private lemma linear_ode {h : ℂ → ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (hh : AnalyticAt ℂ h x) (ef : f x = 0) (eg : g x = 0)
    (hd : ∀ᶠ t in 𝓝 x, HasDerivAt f (g t) t ∧ HasDerivAt g (f t * h t) t) :
    f =ᶠ[𝓝 x] 0 := by
  have df : deriv f =ᶠ[𝓝 x] g := hd.mono fun _ ht => ht.1.deriv
  have dg : deriv g =ᶠ[𝓝 x] f * h := hd.mono fun _ ht => ht.2.deriv
  have af := hf.analyticOrderAt_deriv_add_one
  have ag := hg.analyticOrderAt_deriv_add_one
  simp only [ef, eg, sub_zero] at af ag
  rw [analyticOrderAt_congr df] at af
  rw [analyticOrderAt_congr dg, analyticOrderAt_mul hf hh] at ag
  have e : analyticOrderAt f x + (analyticOrderAt h x + 1 + 1) =
      analyticOrderAt f x + 0 := by rw [← add_assoc, ← add_assoc, ag, af, add_zero]
  apply analyticOrderAt_eq_top.mp
  by_contra hn
  have := ENat.add_right_injective_of_ne_top hn e
  simp at this

private lemma compare_lat (he : L.g₂ = M.g₂) (hx : x ∉ L.lattice) (hy : y ∉ M.lattice)
    (e : ℘[L] x = ℘[M] y) (d : ℘'[L] x = ℘'[M] y)
    (hz : z ∈ L.lattice) : z + (y-x) ∈ M.lattice := by
  obtain ⟨a,rfl⟩ : ∃ a, y = x+a := ⟨y-x, by abel⟩
  rw [add_sub_cancel_left]
  have add (t : ℂ) : AnalyticAt ℂ (· + a) t := by fun_prop
  have eq : ℘[L] =ᶠ[𝓝 x] fun t => ℘[M] (t+a) := by
    rw [eventuallyEq_iff_sub]
    have h := (ana_X hy).fun_comp (f := (· + a)) (add x)
    refine linear_ode ((ana_X hx).sub h)
      ((ana_Y hx).sub ((ana_Y hy).fun_comp (f := (· + a)) (add x)))
      (((ana_X hx).add h).mul (analyticAt_const (v := (6 : ℂ))))
      (sub_eq_zero.mpr e) (sub_eq_zero.mpr d) ?_
    filter_upwards [off_lat hx, (add x).continuousAt.eventually (off_lat hy)] with t ht ha
    refine ⟨(deriv_X ht).sub ((deriv_X ha).comp_add_const t a), ?_⟩
    convert! (deriv_Y ht).sub ((deriv_Y ha).comp_add_const t a) using 1
    simp [he]
    ring
  have hm : Meromorphic (fun t => ℘[M] (t+a)) :=
    fun _ => (M.meromorphic_weierstrassP _).comp_analyticAt (add _)
  by_contra hn
  exact pole_X hz ⟨_, (ana_X hn).fun_comp (f := (· + a)) (add z),
    meromorphic_id L.meromorphic_weierstrassP hm (eq.filter_mono nhdsWithin_le_nhds) z⟩

lemma lattice_ext (he : L.g₂ = M.g₂) (hd : L.g₃ = M.g₃) : L.lattice = M.lattice := by
  suffices ∀ {L M : PeriodPair}, L.g₂ = M.g₂ → L.g₃ = M.g₃ → L.lattice ≤ M.lattice from
    le_antisymm (this he hd) (this he.symm hd.symm)
  intro L M he hd z hz
  obtain ⟨x,hx⟩ := (punct_off L 0).exists
  have h := L.derivWeierstrassP_sq _ hx
  rw [he, hd] at h
  obtain ⟨y,hy,e,d⟩ := cubic_surj M h
  simpa using M.lattice.sub_mem (compare_lat he hx hy e.symm d.symm hz)
    (compare_lat he hx hy e.symm d.symm L.lattice.zero_mem)

lemma cubic_inj (hx : x ∉ L.lattice) (hy : y ∉ L.lattice)
    (e : ℘[L] x = ℘[L] y) (d : ℘'[L] x = ℘'[L] y) :
    x - y ∈ L.lattice := by
  simpa using compare_lat rfl hy hx e.symm d.symm L.lattice.zero_mem

lemma X_eq (h : x-y ∈ L.lattice) : ℘[L] x = ℘[L] y := by
  simpa using (per_X h).sub_eq x |>.symm

lemma Y_eq (h : x-y ∈ L.lattice) : ℘'[L] x = ℘'[L] y := by
  simpa using (per_Y h).sub_eq x |>.symm

lemma X_eq_iff (hx : x ∉ L.lattice) (hy : y ∉ L.lattice) :
    ℘[L] x = ℘[L] y ↔ x-y ∈ L.lattice ∨ x+y ∈ L.lattice := by
  refine ⟨fun e => ?_, ?_⟩
  · have he : ℘'[L] x ^ 2 = ℘'[L] y ^ 2 := by
      rw [L.derivWeierstrassP_sq _ hx, L.derivWeierstrassP_sq _ hy, e]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with d | d
    · exact .inl (cubic_inj hx hy e d)
    · right
      rw [← sub_neg_eq_add]
      exact cubic_inj hx (by simpa) (by rw [L.weierstrassP_neg, e])
        (by rw [L.derivWeierstrassP_neg, d])
  · rintro (h | h)
    · exact X_eq h
    · rw [← L.weierstrassP_neg y]
      exact X_eq (by simpa)

lemma Y_zero (L : PeriodPair) (z : ℂ) : ℘'[L] z = 0 ↔ 2*z ∈ L.lattice := by
  rw [two_mul, ← sub_neg_eq_add, ← CharZero.eq_neg_self_iff, ← L.derivWeierstrassP_neg]
  refine ⟨fun d => ?_, Y_eq⟩
  by_cases h : z ∈ L.lattice
  · exact sub_mem h (neg_mem h)
  · exact cubic_inj h (by simpa) (L.weierstrassP_neg z).symm d




structure LatticeScale (L M : PeriodPair) (a : ℂ) : Prop where
  ne : a ≠ 0
  mem (z : ℂ) : a*z ∈ M.lattice ↔ z ∈ L.lattice

variable {a : ℂ}

def scalePair (L : PeriodPair) (a : ℂ) (ha : a ≠ 0) : PeriodPair where
  ω₁ := a*L.ω₁
  ω₂ := a*L.ω₂
  indep := by
    rw [LinearIndependent.pair_iff]
    intro r s h
    refine LinearIndependent.pair_iff.mp L.indep r s ?_
    simp only [Complex.real_smul] at h ⊢
    apply mul_left_cancel₀ ha
    linear_combination h

lemma scalePair_scale (L : PeriodPair) (a : ℂ) (ha : a ≠ 0) :
    LatticeScale L (scalePair L a ha) a where
  ne := ha
  mem z := by
    rw [mem_lattice, mem_lattice]
    refine exists_congr fun m => exists_congr fun n => ?_
    simpa only [scalePair, mul_add, mul_left_comm a] using
      (mul_right_inj' ha (b := (m:ℂ)*L.ω₁ + n*L.ω₂) (c := z))

namespace LatticeScale

lemma of_eq (h : L.lattice = M.lattice) : LatticeScale L M 1 :=
  ⟨one_ne_zero, fun _ => by rw [one_mul,h]⟩

lemma inv (s : LatticeScale L M a) : LatticeScale M L a⁻¹ :=
  ⟨inv_ne_zero s.ne, fun z => by rw [← s.mem, mul_inv_cancel_left₀ s.ne]⟩

lemma trans {N b} (s : LatticeScale L M a) (t : LatticeScale M N b) :
    LatticeScale L N (b*a) :=
  ⟨mul_ne_zero t.ne s.ne, fun z => by rw [mul_assoc, t.mem, s.mem]⟩

def equiv (s : LatticeScale L M a) : L.lattice ≃ M.lattice :=
  (Equiv.mulLeft₀ a s.ne).subtypeEquiv (fun z => (s.mem z).symm)

lemma equiv_coe (s : LatticeScale L M a) (z : L.lattice) :
    (s.equiv z : ℂ) = a*z := rfl

lemma X (s : LatticeScale L M a) (z : ℂ) : ℘[M] (a*z) = ℘[L] z / a^2 := by
  unfold weierstrassP
  rw [← s.equiv.tsum_eq, ← tsum_div_const]
  refine tsum_congr fun w => ?_
  rw [s.equiv_coe, ← mul_sub]
  simp only [mul_pow, div_eq_mul_inv, mul_inv_rev]
  ring

lemma Y (s : LatticeScale L M a) (z : ℂ) : ℘'[M] (a*z) = ℘'[L] z / a^3 := by
  unfold derivWeierstrassP
  rw [← s.equiv.tsum_eq, neg_div, ← tsum_div_const]
  refine congrArg Neg.neg (tsum_congr fun w => ?_)
  rw [s.equiv_coe, ← mul_sub, mul_pow]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]

lemma G (s : LatticeScale L M a) (n : ℕ) : M.G n = L.G n / a^n := by
  unfold PeriodPair.G
  rw [← s.equiv.tsum_eq, ← tsum_div_const]
  refine tsum_congr fun w => ?_
  rw [s.equiv_coe, mul_pow, mul_inv_rev, div_eq_mul_inv]

lemma g₂ (s : LatticeScale L M a) : M.g₂ = L.g₂ / a^4 := by
  rw [PeriodPair.g₂, s.G, PeriodPair.g₂, mul_div_assoc]

lemma g₃ (s : LatticeScale L M a) : M.g₃ = L.g₃ / a^6 := by
  rw [PeriodPair.g₃, s.G, PeriodPair.g₃, mul_div_assoc]

lemma of_coeffs (ha : a ≠ 0) (h₂ : M.g₂ = L.g₂ / a^4) (h₃ : M.g₃ = L.g₃ / a^6) :
    LatticeScale L M a := by
  have s := scalePair_scale L a ha
  simpa using s.trans (of_eq (lattice_ext (s.g₂.trans h₂.symm) (s.g₃.trans h₃.symm)))

end LatticeScale



variable {K : Type*} [Field K]


def disc (p q : K) : K := p^3 - 27*q^2

def invariant (p q : K) : K := 1728 * p^3 / disc p q

def pairJ (L : PeriodPair) : ℂ := invariant L.g₂ L.g₃

variable {p q r s : K}

lemma disc_scale (t : K) : disc (p / t^4) (q / t^6) = disc p q / t^12 := by
  unfold disc; ring

lemma invariant_scale {t : K} (ht : t ≠ 0) :
    invariant (p / t^4) (q / t^6) = invariant p q := by
  rw [invariant, disc_scale, invariant, div_pow, ← pow_mul, ← mul_div_assoc]
  exact div_div_div_cancel_right₀ (pow_ne_zero 12 ht) _ _

variable [CharZero K]

lemma nonsingular (h : disc p q ≠ 0) {u : K} (hu : 4*u^3 - p*u - q = 0) :
    6*u^2 - p / 2 ≠ 0 := by
  intro e
  have hp : p = 12*u^2 := by linear_combination -2*e
  rw [hp] at h hu
  have hq : q = -8*u^3 := by linear_combination -hu
  exact h (by rw [hq, disc]; ring)

lemma singular (h : disc p q = 0) :
    ∃ u : K, 4*u^3 - p*u - q = 0 ∧ 6*u^2 - p / 2 = 0 := by
  unfold disc at h
  by_cases hp : p = 0
  · simp [hp] at h
    exact ⟨0, by simp [h], by simp [hp]⟩
  let u := -(3*q)/(2*p)
  have hu : (2*p)*u = -(3*q) := by unfold u; field_simp
  have e : 6*u^2 - p / 2 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hp)
    linear_combination 3/2 * (2*p*u - 3*q) * hu - h/2
  refine ⟨u, ?_, e⟩
  linear_combination (2*u/3)*e - hu/3

lemma disc_ne (L : PeriodPair) : disc L.g₂ L.g₃ ≠ 0 := by
  intro h
  obtain ⟨u, hu,e⟩ := singular h
  obtain ⟨z,hz,rfl,d⟩ := cubic_surj L (x := u) (y := 0) (by rw [hu]; norm_num)
  have he : ℘[L] =ᶠ[𝓝 z] fun _ => ℘[L] z := by
    rw [eventuallyEq_iff_sub]
    refine linear_ode ((ana_X hz).sub analyticAt_const) (ana_Y hz)
      (((ana_X hz).add (analyticAt_const (v := ℘[L] z))).mul
        (analyticAt_const (v := (6 : ℂ)))) (sub_self _) d ?_
    filter_upwards [off_lat hz] with t ht
    refine ⟨(deriv_X ht).sub_const _, ?_⟩
    convert! deriv_Y ht using 1
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
    linear_combination -e
  exact pole_X L.lattice.zero_mem ⟨_, analyticAt_const,
    meromorphic_id L.meromorphic_weierstrassP (fun _ => analyticAt_const.meromorphicAt)
      (he.filter_mono nhdsWithin_le_nhds) 0⟩

lemma invariant_zero (h : disc p q ≠ 0) : invariant p q = 0 ↔ p = 0 := by
  simp [invariant, h]

lemma invariant_special (h : disc p q ≠ 0) : invariant p q = 1728 ↔ q = 0 := by
  rw [invariant, div_eq_iff h, mul_right_inj' (by norm_num : (1728:K) ≠ 0)]
  simp [disc, sub_eq_add_neg]

lemma inv_inj_right (hp : p ≠ 0) (h : invariant p q = invariant p s) : q^2 = s^2 := by
  have hd : disc p q = disc p s := by
    rw [invariant, invariant, div_eq_mul_inv, div_eq_mul_inv] at h
    exact inv_injective (mul_left_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 3 hp)) h)
  rw [disc, disc] at hd
  linear_combination -hd/27

variable [IsAlgClosed K]

lemma invariant_surj (c : K) : ∃ p q, disc p q ≠ 0 ∧ invariant p q = c := by
  obtain ⟨p,hp⟩ := IsAlgClosed.exists_pow_nat_eq (c / 1728) (by decide : 0 < 3)
  obtain ⟨q,hq⟩ := IsAlgClosed.exists_pow_nat_eq ((p^3-1) / 27) (by decide : 0 < 2)
  have h : disc p q = 1 := by rw [disc,hq]; ring
  exact ⟨p,q,by rw [h]; simp,by rw [invariant,h,hp]; ring⟩

lemma scale_of_invariant (hpq : disc p q ≠ 0) (hrs : disc r s ≠ 0)
    (h : invariant p q = invariant r s) :
    ∃ t : K, t ≠ 0 ∧ r = p / t^4 ∧ s = q / t^6 := by
  have step {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) {n : ℕ} (hn : 0 < n) :
      ∃ t, t ≠ 0 ∧ y = x / t^n := by
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (x / y) hn
    refine ⟨t,fun e => div_ne_zero hx hy ?_, ?_⟩
    · rw [← ht, e, zero_pow hn.ne']
    · rw [ht]; field_simp
  have iff : p = 0 ↔ r = 0 := by rw [← invariant_zero hpq, h, invariant_zero hrs]
  by_cases hp : p = 0
  · subst p
    obtain rfl := iff.mp rfl
    simp [disc] at hpq hrs
    obtain ⟨t,ht,e⟩ := step hpq hrs (by decide : 0 < 6)
    exact ⟨t,ht,by simp,e⟩
  have hr := iff.not.mp hp
  obtain ⟨t,ht,rfl⟩ := step hp hr (by decide : 0 < 4)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (inv_inj_right hr
    (h.symm.trans (invariant_scale ht).symm)) with e | e
  · exact ⟨t,ht,rfl,e⟩
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by decide : 0 < 2)
  have i4 : i^4 = 1 := by rw [show 4 = 2*2 from rfl, pow_mul, hi]; ring
  have i6 : i^6 = -1 := by rw [show 6 = 4+2 from rfl, pow_add, i4, hi, one_mul]
  exact ⟨t*i, mul_ne_zero ht (by rintro rfl; simp at i4),
    by rw [mul_pow, i4, mul_one], by rw [mul_pow, i6, mul_neg_one, div_neg, ← e]⟩

lemma LatticeScale.pairJ_eq (s : LatticeScale L M a) : pairJ M = pairJ L := by
  rw [pairJ, s.g₂, s.g₃, invariant_scale s.ne, pairJ]

lemma pairJ_eq : pairJ L = pairJ M ↔ ∃ a, LatticeScale L M a := by
  refine ⟨fun e => ?_, fun ⟨_,s⟩ => s.pairJ_eq.symm⟩
  obtain ⟨a,ha,hp,hq⟩ := scale_of_invariant (disc_ne L) (disc_ne M) e
  exact ⟨a,.of_coeffs ha hp hq⟩

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
end
end
end

/- @MOD OAI.NumberTheory.Transcendence.MixedTate.Elliptic.J -/
section
open UpperHalfPlane ModularForm MatrixGroups

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic


def j (τ : ℍ) : ℂ :=
  E₄ τ ^ 3 / ModularForm.discriminant τ

def j' (τ : ℍ) : ℂ := deriv (j ∘ ofComplex) τ
def j'' (τ : ℍ) : ℂ := deriv (j' ∘ ofComplex) τ

open scoped Manifold in

class JTheory : Prop where
  holomorphic : MDiff j
  eq_iff {τ τ' : ℍ} : j τ = j τ' ↔ ∃ γ : SL(2, ℤ), γ • τ = τ'
  surjective : Function.Surjective j

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
end
end
end

/- @MOD OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Upper -/
section
section
noncomputable section

open UpperHalfPlane MatrixGroups PeriodPair Filter Topology

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic


variable {τ τ' : ℍ} {z t : ℂ}

lemma indep_real (τ : ℍ) {a b c d : ℝ}
    (e : a*(τ:ℂ) + b = c*(τ:ℂ) + d) : a = c ∧ b = d := by
  have e₁ := congrArg Complex.im e
  simp [τ.im_ne_zero] at e₁
  subst c
  simpa using e

def stdPair (τ : ℍ) : PeriodPair where
  ω₁ := τ
  ω₂ := 1
  indep := by
    rw [LinearIndependent.pair_iff]
    intro a b e
    exact indep_real τ (by simpa [Complex.real_smul] using e)

@[simp] lemma std_fst (τ : ℍ) : (stdPair τ).ω₁ = τ := rfl
@[simp] lemma std_snd (τ : ℍ) : (stdPair τ).ω₂ = 1 := rfl


abbrev lat (τ : ℍ) : Submodule ℤ ℂ := (stdPair τ).lattice

lemma mem_lat : z ∈ lat τ ↔ ∃ a b : ℤ, a*(τ:ℂ) + b = z := by
  simp [lat, mem_lattice]

lemma tau_mem (τ : ℍ) : (τ : ℂ) ∈ lat τ := (stdPair τ).ω₁_mem_lattice

lemma one_lat (τ : ℍ) : (1 : ℂ) ∈ lat τ := (stdPair τ).ω₂_mem_lattice

lemma indep_int (τ : ℍ) {a b c d : ℤ}
    (e : a*(τ:ℂ) + b = c*(τ:ℂ) + d) : a = c ∧ b = d := by
  have h : (a : ℝ) = c ∧ (b : ℝ) = d := indep_real τ (by simpa)
  exact_mod_cast h

lemma indep_rat (τ : ℍ) {a b c d : ℚ}
    (e : a*(τ:ℂ) + b = c*(τ:ℂ) + d) : a = c ∧ b = d := by
  have h : (a : ℝ) = c ∧ (b : ℝ) = d := indep_real τ (by simpa)
  exact_mod_cast h

def latEquiv (τ : ℍ) : (Fin 2 → ℤ) ≃ lat τ :=
  (finTwoArrowEquiv ℤ).trans (stdPair τ).latticeEquivProd.symm.toEquiv

lemma latEquiv_apply (τ : ℍ) (v : Fin 2 → ℤ) :
    (latEquiv τ v : ℂ) = v 0 * (τ:ℂ) + v 1 := by
  simpa using! (stdPair τ).latticeEquiv_symm_apply (v 0, v 1)

lemma tors_mem (τ : ℍ) (a b n : ℤ) (hn : n ≠ 0) :
    (a*(τ:ℂ) + b) / n ∈ lat τ ↔ n ∣ a ∧ n ∣ b := by
  have h : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [mem_lat]
  constructor
  · rintro ⟨u,v,e⟩
    have : a = n*u ∧ b = n*v := by
      apply indep_int τ
      push_cast
      linear_combination (div_eq_iff h).mp e.symm
    exact ⟨⟨_,this.1⟩,⟨_,this.2⟩⟩
  · rintro ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩
    exact ⟨u,v,(eq_div_iff h).mpr (by push_cast; ring)⟩

variable (γ : SL(2, ℤ))

lemma denom_SL (τ : ℍ) : denom γ τ = (γ 1 0 : ℂ)*τ + γ 1 1 := by
  simpa using ModularGroup.denom_apply γ τ

lemma denom_mul (τ : ℍ) :
    denom γ τ * ((γ • τ : ℍ):ℂ) = (γ 0 0 : ℂ)*τ + γ 0 1 := by
  rw [coe_specialLinearGroup_apply]
  have e : _ := mul_div_cancel₀ ((γ 0 0 : ℂ)*τ + γ 0 1) (denom_ne_zero γ τ)
  simpa [denom_SL] using e

open Matrix in
lemma denom_linv (τ : ℍ) (v : Fin 2 → ℤ) :
    denom γ τ * (v 0 * ((γ • τ : ℍ):ℂ) + v 1) =
      (v ᵥ* γ.val) 0 * (τ:ℂ) + (v ᵥ* γ.val) 1 := by
  rw [mul_add, mul_left_comm _ (v 0 : ℂ), denom_mul, denom_SL]
  simp only [vecMul, dotProduct, Fin.sum_univ_two]
  push_cast
  ring

open Matrix in
lemma denom_latEquiv (τ : ℍ) (v : Fin 2 → ℤ) :
    denom γ τ * (latEquiv (γ • τ) v : ℂ) = (latEquiv τ (v ᵥ* γ.val) : ℂ) := by
  rw [latEquiv_apply, denom_linv, latEquiv_apply]

open Matrix in
lemma std_scale (τ : ℍ) :
    LatticeScale (stdPair (γ • τ)) (stdPair τ) (denom γ τ) where
  ne := denom_ne_zero _ _
  mem z := by
    constructor
    · intro h
      obtain ⟨v,hv⟩ := (latEquiv τ).surjective ⟨_,h⟩
      have e : (latEquiv (γ • τ) (v ᵥ* γ⁻¹.val) : ℂ) = z := by
        apply mul_left_cancel₀ (denom_ne_zero γ τ)
        rw [denom_latEquiv, vecMul_vecMul]
        have hi : γ⁻¹.val * γ.val = 1 :=
          congrArg (fun δ : SL(2, ℤ) => δ.val) (inv_mul_cancel γ)
        rw [hi, vecMul_one, hv]
      exact e ▸ (latEquiv _ _).property
    · intro h
      obtain ⟨v,hv⟩ := (latEquiv (γ • τ)).surjective ⟨_,h⟩
      have e : (latEquiv (γ • τ) v : ℂ) = z := congrArg Subtype.val hv
      rw [← e, denom_latEquiv]
      exact (latEquiv _ _).property

private lemma det_scale {a b c d : ℤ}
    (h : a*(τ:ℂ) + b = t*τ') (j : c*(τ:ℂ) + d = t) :
    ((a*d - b*c : ℤ):ℝ) * τ.im = Complex.normSq t * τ'.im := by
  have e : (a*(τ:ℂ) + b) * starRingEnd ℂ (c*(τ:ℂ) + d) =
      (Complex.normSq t:ℂ) * τ' := by
    rw [h, j, mul_right_comm, Complex.mul_conj]
  have g := congrArg Complex.im e
  simp [-map_add, -map_mul] at g
  push_cast
  linear_combination g

private lemma scale_im_le (s : LatticeScale (stdPair τ') (stdPair τ) t) :
    τ.im ≤ Complex.normSq t * τ'.im := by
  obtain ⟨a,b,h⟩ := mem_lat.mp ((s.mem _).mpr (tau_mem τ'))
  obtain ⟨c,d,j⟩ := mem_lat.mp ((s.mem _).mpr (one_lat τ'))
  rw [mul_one] at j
  have e := det_scale h j
  have hpos : 0 < ((a*d - b*c : ℤ):ℝ) :=
    pos_of_mul_pos_left (e.symm ▸ mul_pos (Complex.normSq_pos.mpr s.ne) τ'.im_pos)
      τ.im_pos.le
  have hp : 0 < a*d - b*c := by exact_mod_cast hpos
  rw [← e]
  exact le_mul_of_one_le_left τ.im_pos.le (by exact_mod_cast (show 1 ≤ a*d - b*c by omega))

lemma LatticeScale.im_eq (s : LatticeScale (stdPair τ') (stdPair τ) t) :
    τ.im = Complex.normSq t * τ'.im := by
  refine le_antisymm (scale_im_le s) ?_
  have h := scale_im_le s.inv
  rwa [map_inv₀, le_inv_mul_iff₀ (Complex.normSq_pos.mpr s.ne)] at h

lemma LatticeScale.modular (s : LatticeScale (stdPair τ') (stdPair τ) t) :
    ∃ γ : SL(2, ℤ), γ • τ = τ' ∧ denom γ τ = t := by
  obtain ⟨a,b,h⟩ := mem_lat.mp ((s.mem _).mpr (tau_mem τ'))
  obtain ⟨c,d,j⟩ := mem_lat.mp ((s.mem _).mpr (one_lat τ'))
  rw [mul_one] at j
  have e := det_scale h j
  have ed : ((a*d - b*c : ℤ):ℝ) = 1 :=
    mul_right_cancel₀ τ.im_ne_zero (by rw [e, one_mul, ← s.im_eq])
  have ed' : a*d - b*c = 1 := by exact_mod_cast ed
  let γ : SL(2, ℤ) := ⟨!![a,b;c,d], by simpa [Matrix.det_fin_two]⟩
  have hd : denom γ τ = t := by rw [denom_SL]; exact j
  refine ⟨γ, UpperHalfPlane.ext (mul_left_cancel₀ (denom_ne_zero γ τ) ?_), hd⟩
  rw [denom_mul, hd]
  exact h



open ModularForm EisensteinSeries

lemma std_G (τ : ℍ) {k : ℕ} (hk : 3 ≤ k) :
    (stdPair τ).G k = 2 * riemannZeta k * E hk τ := by
  calc
    _ = ∑' v, eisSummand k v τ := by
      unfold PeriodPair.G
      rw [← (latEquiv τ).tsum_eq]
      refine tsum_congr fun v => ?_
      rw [latEquiv_apply, eisSummand, zpow_neg, zpow_natCast]
    _ = _ := by
      rw [tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk,
        show E hk τ = 1/2 * eisensteinSeries (N:=1) 0 k τ from rfl]
      ring

lemma tate_sq : (tatePeriod)^2 = -4*(Real.pi:ℂ)^2 := by
  rw [tatePeriod, mul_pow, Complex.I_sq]
  ring

lemma std_g₂ (τ : ℍ) : (stdPair τ).g₂ = (tatePeriod)^4 * E₄ τ / 12 := by
  rw [g₂, std_G τ (by decide), show (tatePeriod)^4 = ((tatePeriod)^2)^2 from by ring, tate_sq]
  norm_num [riemannZeta_four, E₄]; ring

lemma zeta_six : riemannZeta 6 = (Real.pi:ℂ)^6 / 945 := by
  have h := riemannZeta_two_mul_nat (by decide : 3 ≠ 0)
  norm_num [show bernoulli 6 = 1/42 by decide +kernel] at h
  rw [h]; ring

lemma std_g₃ (τ : ℍ) : (stdPair τ).g₃ = -((tatePeriod)^6) * E₆ τ / 216 := by
  rw [g₃, std_G τ (by decide), show (tatePeriod)^6 = ((tatePeriod)^2)^3 from by ring, tate_sq]
  norm_num [zeta_six, E₆]; ring

lemma std_disc (τ : ℍ) :
    disc (stdPair τ).g₂ (stdPair τ).g₃ = (tatePeriod)^12 * ModularForm.discriminant τ := by
  rw [disc, std_g₂, std_g₃, discriminant_eq_E₄_cube_sub_E₆_sq]; ring

lemma j_pairJ (τ : ℍ) : j τ = pairJ (stdPair τ) := by
  rw [j, pairJ, invariant, std_disc, std_g₂,
    show 1728 * ((tatePeriod)^4 * E₄ τ / 12)^3 = (tatePeriod)^12 * (E₄ τ)^3 by ring,
    mul_div_mul_left _ _ (pow_ne_zero 12 tatePeriod_ne_zero)]

lemma j_eq_iff : j τ = j τ' ↔ ∃ γ : SL(2, ℤ), γ • τ = τ' := by
  rw [j_pairJ, j_pairJ, eq_comm, pairJ_eq]
  constructor
  · rintro ⟨_,s⟩; obtain ⟨g,h,_⟩ := s.modular; exact ⟨g,h⟩
  · rintro ⟨g,rfl⟩; exact ⟨_,std_scale g τ⟩

lemma j_smul (τ : ℍ) : j (γ • τ) = j τ := (j_eq_iff.mpr ⟨γ,rfl⟩).symm

open scoped Manifold

lemma holo_j : MDiff j :=
  (E₄.holo'.pow _).div CuspForm.discriminant.holo' discriminant_ne_zero

lemma limit_q {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} {F : Type*} [FunLike F ℍ ℂ]
    [ModularFormClass F Γ k] (f : F) {h : ℝ} (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) :
    Tendsto (⇑f) atImInfty (𝓝 ((qExpansion h f).coeff 0)) := by
  simpa [qExpansion_coeff] using
    (((ModularFormClass.analyticAt_cuspFunction_zero f hh hΓ).continuousAt.tendsto.comp
      (qParam_tendsto_atImInfty hh)).congr
        (fun z => SlashInvariantFormClass.eq_cuspFunction f z hΓ hh.ne'))

lemma limit_E₄ : Tendsto (⇑E₄) atImInfty (𝓝 1) := by
  simpa only [E₄, E_qExpansion_coeff_zero _ (by decide : Even 4)] using
    limit_q E₄ one_pos one_mem_strictPeriods_SL

lemma limit_E₆ : Tendsto (⇑E₆) atImInfty (𝓝 1) := by
  simpa only [E₆, E_qExpansion_coeff_zero _ (by decide : Even 6)] using
    limit_q E₆ one_pos one_mem_strictPeriods_SL


lemma limit_j_inv (c : ℂ) : Tendsto (fun z => 1 / (j z - c)) atImInfty (𝓝 0) := by
  have d : Tendsto (ModularForm.discriminant) atImInfty (𝓝 0) := discriminant_isZeroAtImInfty
  have h : Tendsto (fun z => (ModularForm.discriminant) z / (E₄ z ^ 3 - c * (ModularForm.discriminant) z)) atImInfty (𝓝 0) := by
    simpa using! d.div ((limit_E₄.pow 3).sub (d.const_mul c)) (by simp)
  refine h.congr fun z => ?_
  rw [j, div_sub' (discriminant_ne_zero z), mul_comm c]
  simp

open scoped ModularForm

lemma surj_j : Function.Surjective j := by
  intro c
  by_contra! h
  let f z := 1 / (j z - c)
  have hs (γ : SL(2, ℤ)) : f ∣[(0 : ℤ)] γ = f := by
    funext z
    rw [SL_slash_apply, show f (γ • z) = f z by simp only [f,j_smul]]
    simp
  let F : CuspForm 𝒮ℒ 0 := {
    toFun := f
    holo' := mdifferentiable_const.div (holo_j.sub mdifferentiable_const)
      (fun z => sub_ne_zero.mpr (h z))
    slash_action_eq' := by rintro _ ⟨γ,rfl⟩; exact hs γ
    zero_at_cusps' := by
      intro c' hc
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
      rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
      intro γ _
      change IsZeroAtImInfty (f ∣[(0:ℤ)] γ)
      rw [hs]
      exact limit_j_inv c
  }
  obtain ⟨a,ha⟩ := ModularFormClass.levelOne_weight_zero_const F
  change f = _ at ha
  have : a = 0 := tendsto_nhds_unique (show Tendsto f atImInfty (𝓝 a) by
    rw [ha]; exact tendsto_const_nhds) (limit_j_inv c)
  exact div_ne_zero one_ne_zero (sub_ne_zero.mpr (h UpperHalfPlane.I))
    ((congrFun ha _).trans this)

theorem JTheory.assemblyStep : JTheory := ⟨holo_j, j_eq_iff, surj_j⟩

lemma exists_scale_of_j {L : PeriodPair} (h : j τ = pairJ L) :
    ∃ a, LatticeScale (stdPair τ) L a :=
  pairJ_eq.mp ((j_pairJ _).symm.trans h)

lemma exists_scale_std (L : PeriodPair) : ∃ τ a, LatticeScale (stdPair τ) L a := by
  obtain ⟨τ,h⟩ := surj_j (pairJ L)
  exact ⟨τ,exists_scale_of_j h⟩

lemma uniformizing_pair (p q : ℂ) (h : disc p q ≠ 0) :
    ∃ L : PeriodPair, L.g₂ = p ∧ L.g₃ = q := by
  obtain ⟨τ,hτ⟩ := surj_j (invariant p q)
  rw [j_pairJ] at hτ
  obtain ⟨t,ht,hp,hq⟩ := scale_of_invariant (disc_ne _) h hτ
  have s := scalePair_scale (stdPair τ) t ht
  exact ⟨_,s.g₂.trans hp.symm,s.g₃.trans hq.symm⟩



def ex (z : ℂ) : ℂ := Complex.exp ((tatePeriod)*z)

lemma ex_add (z t : ℂ) : ex (z+t) = ex z * ex t := by
  rw [ex, mul_add, Complex.exp_add]; rfl

lemma ex_sub (z t : ℂ) : ex (z-t) = ex z / ex t := by
  rw [ex, mul_sub, Complex.exp_sub]; rfl

@[simp] lemma ex_neg (z : ℂ) : ex (-z) = (ex z)⁻¹ := by simp [ex, Complex.exp_neg]
@[simp] lemma ex_zero : ex 0 = 1 := by simp [ex]
@[simp] lemma ex_one : ex 1 = 1 := by simp [ex]
@[simp] lemma ex_ne (z : ℂ) : ex z ≠ 0 := Complex.exp_ne_zero _

lemma ex_nat (n : ℕ) (z : ℂ) : ex (n*z) = ex z ^ n := by
  simp [ex, mul_left_comm (tatePeriod), Complex.exp_nat_mul]

lemma ex_int (n : ℤ) (z : ℂ) : ex (n*z) = ex z ^ n := by
  simp [ex, mul_left_comm (tatePeriod), Complex.exp_int_mul]

@[simp] lemma ex_ic (n : ℤ) : ex n = 1 := by simpa using ex_int n 1
@[simp] lemma ex_nc (n : ℕ) : ex n = 1 := by simpa using ex_nat n 1

lemma ex_eq_one : ex z = 1 ↔ ∃ n : ℤ, z = n := by
  rw [ex, Complex.exp_eq_one_iff]
  refine exists_congr fun n => ?_
  rw [mul_comm (tatePeriod)]
  exact mul_left_inj' tatePeriod_ne_zero

lemma ex_half : ex (1/2) = -1 := by
  rw [ex, tatePeriod, show 2*(Real.pi:ℂ)*Complex.I*(1/2)=Real.pi*Complex.I by ring,
    Complex.exp_pi_mul_I]

lemma ex_q (h : ℝ) (z : ℂ) : ex (z/h) = Function.Periodic.qParam h z := by
  rw [ex, tatePeriod, Function.Periodic.qParam, ← mul_div_assoc]

lemma ex_lt (τ : ℍ) : ‖ex τ‖ < 1 := norm_exp_two_pi_I_lt_one τ

lemma ex_lt' (h : 0 < z.im) : ‖ex z‖ < 1 := ex_lt ⟨_,h⟩

lemma ex_deriv (z : ℂ) : HasDerivAt ex ((tatePeriod) * ex z) z := by
  rw [mul_comm]
  simpa [ex] using! ((hasDerivAt_id' z).const_mul (tatePeriod)).cexp

lemma ex_ana (z : ℂ) : AnalyticAt ℂ ex z := by unfold ex; fun_prop

lemma ex_ana_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x} (h : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun t => ex (f t)) x := (ex_ana _).comp h

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
end
end
end

/- @MOD OAI.NumberTheory.Transcendence.MixedTate.Elliptic.LambertData -/
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic


def LambertDomain (q u : ℂ) : Prop :=
  ‖q‖ < 1 ∧ ∀ n : ℕ, u * q^n ≠ 1

structure LambertData where
  R : ℂ → ℂ → ℂ
  S : ℂ → ℂ → ℂ
  analytic_R {q u} : LambertDomain q u → AnalyticAt ℂ (Function.uncurry R) (q,u)
  analytic_S {q u} : LambertDomain q u → AnalyticAt ℂ (Function.uncurry S) (q,u)
  recur_R {q u} : LambertDomain q u → R q u = 1 / (1-u)^2 + q * R q (u*q)
  recur_S {q u} : LambertDomain q u → S q u = (1+u) / (1-u)^3 + q * S q (u*q)

def LambertData.X (L : LambertData) (q u v : ℂ) : ℂ :=
  1/12 + u * L.R q u + v * L.R q v - 2 * q * L.R q q

def LambertData.Y (L : LambertData) (q u v : ℂ) : ℂ :=
  u * L.S q u - v * L.S q v

variable {q u : ℂ}

lemma LambertDomain.next (h : LambertDomain q u) : LambertDomain q (u*q) := by
  refine ⟨h.1, fun n => ?_⟩
  rw [mul_assoc, ← pow_succ']
  exact h.2 _

lemma lambertDomain_ball (hq : ‖q‖ < 1) (hu : ‖u‖ < 1) : LambertDomain q u := by
  refine ⟨hq, fun n e => ?_⟩
  have : ‖u * q^n‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)).trans_lt hu
  simp [e] at this

lemma lambertDomain_unit (hq : ‖q‖ < 1) (hu : ‖u‖ ≤ 1) (hu' : u ≠ 1) :
    LambertDomain q u := by
  refine ⟨hq, ?_⟩
  rintro (_ | n)
  · simpa
  rw [pow_succ', ← mul_assoc]
  exact (lambertDomain_ball hq (by rw [norm_mul]
                                   exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans_lt hq)).2 n

lemma lambertDomain_zero (hu : u ≠ 1) : LambertDomain 0 u := by
  refine ⟨by simp, ?_⟩
  rintro (_ | n) <;> simp [hu]

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
end
end
end

/- @MOD OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weighted -/
section
section
noncomputable section

open UpperHalfPlane CongruenceSubgroup PeriodPair
open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic


def weierX (τ : ℍ) (t : ℂ) : ℂ := (stdPair τ).weierstrassP t / (tatePeriod) ^ 2

def weierY (τ : ℍ) (t : ℂ) : ℂ := (stdPair τ).derivWeierstrassP t / (tatePeriod) ^ 3


def times (M : ℕ) (τ : ℍ) : ℍ := ofComplex (M * (τ : ℂ))

lemma coe_times {M : ℕ} (hM : 0 < M) (τ : ℍ) :
    (times M τ : ℂ) = M * (τ : ℂ) := by
  rw [times, ofComplex_apply_of_im_pos]
  simpa using mul_pos (Nat.cast_pos.mpr hM) τ.im_pos


class Weighted : Prop where
  analytic_X {τ : ℍ} {t : ℂ} (ht : t ∉ lat τ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => weierX (ofComplex p.1) p.2) ((τ : ℂ), t)
  analytic_Y {τ : ℍ} {t : ℂ} (ht : t ∉ lat τ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => weierY (ofComplex p.1) p.2) ((τ : ℂ), t)
  lambert : ∃ L : LambertData,
    ∀ (τ : ℍ) (t q u v : ℂ),
      Complex.exp ((tatePeriod) * (τ : ℂ)) = q → Complex.exp ((tatePeriod) * t) = u → u * v = q →
      LambertDomain q u → LambertDomain q v →
      t ∉ lat τ ∧ weierX τ t = L.X q u v ∧ weierY τ t = L.Y q u v

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
end
end
end

/- @MOD OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveTaylor -/
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

open Filter Topology

variable {ι : Type*}



structure TaylorOver (T : Subring (ι → ℂ)) (f : ι → ℂ → ℂ) : Prop where
  analytic (i : ι) : AnalyticAt ℂ (f i) 0
  mem (n : ℕ) : (fun i => (taylorSeries 0 (f i)).coeff n) ∈ T

variable {T : Subring (ι → ℂ)} {f g : ι → ℂ → ℂ}

namespace TaylorOver

lemma congr (hf : TaylorOver T f) (e : ∀ i, f i =ᶠ[𝓝 0] g i) : TaylorOver T g where
  analytic i := (hf.analytic i).congr (e i)
  mem n := by simp_rw [← taylorSeries_congr (e _)]; exact hf.mem n

lemma C {c : ι → ℂ} (hc : c ∈ T) : TaylorOver T (fun i _ => c i) where
  analytic _ := analyticAt_const
  mem n := by
    simp only [taylorSeries_const, PowerSeries.coeff_C]
    split
    · exact hc
    · exact T.zero_mem

lemma one : TaylorOver T 1 := C T.one_mem

lemma zero : TaylorOver T 0 := C T.zero_mem

lemma nat (n : ℕ) : TaylorOver T (fun _ _ => n) :=
  C (show (fun _ => (n : ℂ)) ∈ T from natCast_mem T n)

lemma X : TaylorOver T (fun _ z => z) where
  analytic _ := analyticAt_id
  mem n := by
    rw [show (fun z : ℂ => z) = id from rfl, taylorSeries_id, map_zero, add_zero, PowerSeries.coeff_X]
    split
    · exact T.one_mem
    · exact T.zero_mem

lemma add (hf : TaylorOver T f) (hg : TaylorOver T g) : TaylorOver T (f + g) where
  analytic i := (hf.analytic i).add (hg.analytic i)
  mem n := by
    simp_rw [Pi.add_apply, taylorSeries_add (hf.analytic _) (hg.analytic _), map_add]
    exact T.add_mem (hf.mem n) (hg.mem n)

lemma sub (hf : TaylorOver T f) (hg : TaylorOver T g) : TaylorOver T (f - g) where
  analytic i := (hf.analytic i).sub (hg.analytic i)
  mem n := by
    simp_rw [Pi.sub_apply, taylorSeries_sub (hf.analytic _) (hg.analytic _), map_sub]
    exact T.sub_mem (hf.mem n) (hg.mem n)

private lemma mul_coeff (hf : TaylorOver T f) (hg : ∀ i, AnalyticAt ℂ (g i) 0)
    (n : ℕ) (hm : ∀ m, m ≤ n → ((∀ i, f i 0 = 0) → m < n) →
      (fun i => (taylorSeries 0 (g i)).coeff m) ∈ T) :
    (fun i => (taylorSeries 0 (f i * g i)).coeff n) ∈ T := by
  simp_rw [taylorSeries_mul (hf.analytic _) (hg _), PowerSeries.coeff_mul]
  let A (p : ℕ × ℕ) (i : ι) := (taylorSeries 0 (f i)).coeff p.1 * (taylorSeries 0 (g i)).coeff p.2
  suffices ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, A p ∈ T by
    convert! this using 1
    ext i; rw [Finset.sum_apply]
  apply T.sum_mem
  rintro ⟨a,b⟩ hab
  obtain rfl := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  by_cases h : a = 0 ∧ ∀ i, f i 0 = 0
  · convert! T.zero_mem
    ext
    simp [A, h.1, coeff_taylorSeries, h.2]
  · exact T.mul_mem (hf.mem a) (hm b (by omega) (fun hz => by
      have : a ≠ 0 := fun e => h ⟨e, hz⟩
      omega))

lemma mul (hf : TaylorOver T f) (hg : TaylorOver T g) : TaylorOver T (f * g) where
  analytic i := (hf.analytic i).mul (hg.analytic i)
  mem n := hf.mul_coeff hg.analytic n fun m _ _ => hg.mem m

lemma pow (hf : TaylorOver T f) (n : ℕ) : TaylorOver T (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ _ ih => rw [pow_succ]; exact ih.mul hf

lemma recursive (P : (ι → ℂ → ℂ) → Prop)
    (an : ∀ f, P f → ∀ i, AnalyticAt ℂ (f i) 0)
    (eq : ∀ f, P f → ∃ a q g,
      TaylorOver T a ∧ TaylorOver T q ∧ (∀ i, q i 0 = 0) ∧ P g ∧
      ∀ i, f i =ᶠ[𝓝 0] a i + q i * g i)
    (hf : P f) : TaylorOver T f where
  analytic := an f hf
  mem n := by
    induction n using Nat.strong_induction_on generalizing f with
    | ind n ih =>
      obtain ⟨a, q, g, ha, hq, hz, hg, e⟩ := eq f hf
      simp_rw [taylorSeries_congr (e _),
        taylorSeries_add (ha.analytic _) ((hq.analytic _).mul (an g hg _)), map_add]
      exact T.add_mem (ha.mem n) <| hq.mul_coeff (an g hg) n fun m _ h => ih m (h hz) hg

lemma inv_one (hf : TaylorOver T f) (h : ∀ i, f i 0 = 1) : TaylorOver T f⁻¹ := by
  have hn (i) : f i 0 ≠ 0 := by simp [h]
  refine recursive (fun g => g = f⁻¹) ?_ ?_ rfl
  · rintro _ rfl i
    exact (hf.analytic i).inv (hn i)
  · rintro _ rfl
    refine ⟨_, _, _, one, one.sub hf, fun i => by simp [h], rfl, fun i => ?_⟩
    filter_upwards [(hf.analytic i).continuousAt.eventually_ne (hn i)] with z hz
    simp [sub_mul, hz]

lemma div_one (hf : TaylorOver T f) (hg : TaylorOver T g) (h : ∀ i, g i 0 = 1) :
    TaylorOver T (f / g) := by
  rw [div_eq_mul_inv]
  exact hf.mul (hg.inv_one h)



variable {q u v : ι → ℂ → ℂ}

lemma small (hf : TaylorOver T f) (h : ∀ i, f i 0 = 0) (i) :
    ∀ᶠ z in 𝓝 0, ‖f i z‖ < 1 :=
  (hf.analytic i).continuousAt.norm.eventually (gt_mem_nhds (by simp [h]))

private lemma lambert
    (F : ℂ → ℂ → ℂ) (A : ℂ → ℂ)
    (an : AnalyticAt ℂ (Function.uncurry F) (0,0))
    (recurrence : ∀ q u, LambertDomain q u → F q u = A u + q * F q (u*q))
    (int : ∀ u, TaylorOver T u → (∀ i, u i 0 = 0) → TaylorOver T (fun i z => A (u i z)))
    (hq : TaylorOver T q) (hu : TaylorOver T u) (q₀ : ∀ i, q i 0 = 0) (u₀ : ∀ i, u i 0 = 0) :
    TaylorOver T (fun i z => F (q i z) (u i z)) := by
  refine recursive (fun f => ∃ u, TaylorOver T u ∧ (∀ i, u i 0 = 0) ∧
    f = fun i z => F (q i z) (u i z)) ?_ ?_ ⟨_, hu, u₀, rfl⟩
  · rintro _ ⟨v, hv, v₀, rfl⟩ i
    have hp := (hq.analytic i).prod (hv.analytic i)
    exact AnalyticAt.comp (g := Function.uncurry F) (by simpa [q₀, v₀]) hp
  · rintro _ ⟨v, hv, v₀, rfl⟩
    refine ⟨_, _, _, int v hv v₀, hq, q₀, ⟨_, hv.mul hq, fun i => by simp [v₀], rfl⟩, fun i => ?_⟩
    filter_upwards [hq.small q₀ i, hv.small v₀ i] with z h h'
    exact recurrence _ _ (lambertDomain_ball h h')

lemma R (L : LambertData) (hq : TaylorOver T q) (hu : TaylorOver T u)
    (q₀ : ∀ i, q i 0 = 0) (u₀ : ∀ i, u i 0 = 0) :
    TaylorOver T (fun i z => L.R (q i z) (u i z)) := by
  refine lambert _ (fun u => 1 / (1-u)^2)
    (L.analytic_R (lambertDomain_zero zero_ne_one)) (fun _ _ => L.recur_R) ?_ hq hu q₀ u₀
  intro v hv v₀
  exact one.div_one ((one.sub hv).pow 2) (fun i => by simp [v₀])

lemma S (L : LambertData) (hq : TaylorOver T q) (hu : TaylorOver T u)
    (q₀ : ∀ i, q i 0 = 0) (u₀ : ∀ i, u i 0 = 0) :
    TaylorOver T (fun i z => L.S (q i z) (u i z)) := by
  refine lambert _ (fun u => (1+u) / (1-u)^3)
    (L.analytic_S (lambertDomain_zero zero_ne_one)) (fun _ _ => L.recur_S) ?_ hq hu q₀ u₀
  intro v hv v₀
  exact (one.add hv).div_one ((one.sub hv).pow 3) (fun i => by simp [v₀])

end TaylorOver



def coord (k : ℕ) (x y : ℂ) : ℂ := if k = 2 then x else y

variable (L : LambertData)

def regularized (k : ℕ) (q u v : ℂ) : ℂ :=
  if k = 2 then
    12 * u + (1-u)^2 *
      (1 + 12 * ((u*q) * L.R q (u*q) + v * L.R q v - 2 * q * L.R q q))
  else
    12 * u * (1+u) + (1-u)^3 * (12 * ((u*q) * L.S q (u*q) - v * L.S q v))

lemma regularized_eq {k} (hk : k = 2 ∨ k = 3) {q u v} (h : LambertDomain q u) :
    regularized L k q u v = (1-u)^k * 12 * coord k (L.X q u v) (L.Y q u v) := by
  have hn : 1-u ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simpa using h.2 0))
  rcases hk with rfl | rfl
  · simp only [regularized, ↓reduceIte, coord, LambertData.X]
    rw [L.recur_R h]
    field_simp
    ring
  · simp only [regularized, show (3:ℕ) ≠ 2 by decide, ↓reduceIte, coord, LambertData.Y]
    rw [L.recur_S h]
    field_simp
    ring

namespace TaylorOver

lemma regularized_integral (k : ℕ) {q u v : ι → ℂ → ℂ}
    (hq : TaylorOver T q) (hu : TaylorOver T u) (hv : TaylorOver T v)
    (q₀ : ∀ i, q i 0 = 0) (v₀ : ∀ i, v i 0 = 0) :
    TaylorOver T (fun i z => regularized L k (q i z) (u i z) (v i z)) := by
  have h12 : TaylorOver T (fun _ _ => 12) := by simpa using nat (T := T) 12
  have h2 : TaylorOver T (fun _ _ => 2) := by simpa using nat (T := T) 2
  have h := hu.mul hq
  have h₀ : ∀ i, (u*q : ι → ℂ → ℂ) i 0 = 0 := fun i => by simp [q₀]
  unfold regularized
  by_cases hk : k = 2
  · simp only [ite_eq_left hk]
    exact (h12.mul hu).add (((one.sub hu).pow 2).mul <| one.add <| h12.mul <|
      ((h.mul (R L hq h q₀ h₀)).add (hv.mul (R L hq hv q₀ v₀))).sub <|
      (h2.mul hq).mul (R L hq hq q₀ q₀))
  · simp only [ite_eq_right hk]
    exact ((h12.mul hu).mul (one.add hu)).add (((one.sub hu).pow 3).mul <| h12.mul <|
      (h.mul (S L hq h q₀ h₀)).sub (hv.mul (S L hq hv q₀ v₀)))

end TaylorOver






def padDisk (N k m : ℕ) (A t : ℂ) : ℂ :=
  regularized L k (t^N) (A*t^m) (A^(N-1)*t^(N-m)) /
    (if m = 0 then 1 else (1-A*t^m)^k)

def padFactor (k m : ℕ) (A : ℂ) : ℂ :=
  (if m = 0 then (1-A)^k else 1) * 12

lemma padDisk_eq {N k m} (hk : k = 2 ∨ k = 3) (A t : ℂ) :
    let q := t^N
    let u := A*t^m
    let v := A^(N-1)*t^(N-m)
    LambertDomain q u →
    padDisk L N k m A t = padFactor k m A * coord k (L.X q u v) (L.Y q u v) := by
  dsimp
  intro hu
  rw [padDisk, regularized_eq L hk hu, padFactor]
  split
  · rename_i e; simp [e]
  · rw [one_mul, mul_assoc, mul_div_cancel_left₀]
    exact pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm (by simpa using hu.2 0)))


def polyEval : Polynomial ℤ →+* (ℂ → ℂ) :=
  RingHom.pi fun z => (Polynomial.aeval z).toRingHom

lemma pad_integral {N m : ℕ} (hm : m < N) (k : ℕ) :
    TaylorOver polyEval.range (padDisk L N k m) := by
  have ha : TaylorOver polyEval.range (fun A _ => A) :=
    TaylorOver.C ⟨Polynomial.X, funext fun _ => Polynomial.aeval_X _⟩
  have hu := ha.mul (TaylorOver.X.pow m)
  have hv := (ha.pow (N-1)).mul (TaylorOver.X.pow (N-m))
  have hr := TaylorOver.regularized_integral L k (TaylorOver.X.pow N) hu hv
    (fun _ => zero_pow (by omega)) (fun i => by simp [zero_pow, show N - m ≠ 0 by omega])
  unfold padDisk
  by_cases e : m = 0
  · simp only [ite_eq_left e, div_one]
    exact hr
  · simp only [ite_eq_right e]
    exact hr.div_one ((TaylorOver.one.sub hu).pow k) (fun i => by simp [e])

lemma pad_poly {N m : ℕ} (hm : m < N) (k n : ℕ) :
    ∃ p : Polynomial ℤ, ∀ A, Polynomial.aeval A p =
      (taylorSeries 0 (padDisk L N k m A)).coeff n := by
  obtain ⟨p, hp⟩ := (pad_integral L hm k).mem n
  exact ⟨p, fun A => congrFun hp A⟩

lemma pad_one (N k n : ℕ) :
    (taylorSeries 0 (padDisk L N k 0 1)).coeff n =
      if n = 0 then if k = 2 then 12 else 24 else 0 := by
  have : padDisk L N k 0 1 = (fun _ => if k = 2 then 12 else 24) := by
    funext t
    norm_num [padDisk, regularized]
  rw [this, taylorSeries_const, PowerSeries.coeff_C]

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
end
end
end

/- @MOD OAI.NumberTheory.Transcendence.Exponential.ME.Columns -/
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME


def eisCoeff (p : ℕ) (c : ℤ) (n : ℕ) : ℤ :=
  if n = 0 then 1 else c * ArithmeticFunction.sigma p n

def eis (p : ℕ) (c : ℤ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, eisCoeff p c n * q ^ n

abbrev eq2 := eis 1 (-24)
abbrev eq4 := eis 3 240
abbrev eq6 := eis 5 (-504)



abbrev Col (k d : ℕ) := Fin d × Fin d × Fin k

section

variable {k d L : ℕ}


def total (d : ℕ) := 8 * d

def fiberDegree (i : Fin d) := 4 * (d + i.val)
def frequency (i : Fin d) := total d - fiberDegree i

lemma fiber_degree_add (i : Fin d) :
    fiberDegree i + frequency i = total d := by
  unfold frequency total fiberDegree
  omega

lemma frequency_injective : Function.Injective (frequency (d := d)) := by
  intro i j h
  have hi := fiber_degree_add i
  have hj := fiber_degree_add j
  unfold fiberDegree at hi hj
  exact Fin.ext (by omega)

namespace Col

variable (c : Col k d)

def e := 2 * c.2.1.val
def x := fiberDegree c.1 - c.e
def a := 2 * c.2.2.val
def b := 3 * (k - c.2.2.val) + (d + c.1.val - c.2.1.val)

lemma fiber_degree : c.x + c.e = fiberDegree c.1 := by
  unfold x e fiberDegree
  omega


lemma weight : 4 * c.b + 6 * c.a + c.e = 12 * k + c.x := by
  have := c.fiber_degree
  unfold fiberDegree e at this
  unfold b a e
  omega


def val {R : Type*} [CommSemiring R] (E4 E6 X B : R) : R :=
  E4 ^ c.b * E6 ^ c.a * X ^ c.x * B ^ c.e

def cusp (q X Y : ℂ) : ℂ :=
  c.val (eq4 q) (eq6 q) X (eq2 q * X + 12 * Y)

end Col


def jet (r n i : ℕ) : ℕ :=
  r.descFactorial i * n ^ (r - i)


abbrev ArrayCoeff (k d L : ℕ) := (Col k d × Fin L) → ℤ

namespace ArrayCoeff


def test (P : ArrayCoeff k d L) (r : ℕ) (c : Col k d) : ℤ :=
  ∑ i : Fin L, P (c, i) * (jet r (frequency c.1) i.val : ℤ)

def testCusp (P : ArrayCoeff k d L) (r : ℕ) (q X Y : ℂ) : ℂ :=
  ∑ c : Col k d, (P.test r c : ℂ) * c.cusp q X Y

end ArrayCoeff

end

open Filter




abbrev Param := ℕ × ℕ
abbrev large : Filter Param := atTop.curry atTop

namespace Param

variable (p : Param)

def depth : ℕ := p.1 ^ 40
def d : ℕ := p.1 ^ 53

def L : ℕ := 2 ^ p.2
def k : ℕ := p.2 * p.L


def tests : ℕ := p.depth * p.L

abbrev ArrayCoeff := ME.ArrayCoeff p.k p.d p.L


structure Deep (c V : ℝ) (θ : ℂ) (P : p.ArrayCoeff) : Prop where
  nz : P ≠ 0
  coefficients (r : ℕ) (hr : r < p.tests) (j : Col p.k p.d) :
    |(P.test r j : ℝ)| ≤ Real.exp ((p.1 : ℝ) ^ 2 * p.k)
  small (r : ℕ) (hr : r < p.tests) (q X : ℂ)
    (hq : ‖q‖ ≤ Real.exp (-c * p.depth)) (hX : ‖X‖ ≤ V) :
    ‖P.testCusp r q X θ‖ ≤ Real.exp (-((p.1 : ℝ) ^ 43 * p.k))

end Param



def Obstruction (θ : ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ V : ℕ → ℝ,
    ∀ᶠ p : Param in large, ∀ P : p.ArrayCoeff, ¬ p.Deep c (V p.1) θ P

end OAI.NumberTheory.Transcendence.Exponential.ME
end
end
end

