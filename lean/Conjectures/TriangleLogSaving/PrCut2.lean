import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Function
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace Pr2
theorem recover (R : Finset ℕ) (m : ℕ) (b : ℕ → ℕ → ℕ) :
    (∀ (x y : Fin m → ZMod 2),
      (∀ q ∈ R,
        (∑ j : Fin m, (b q j.val : ZMod 2) * x j) =
        (∑ j : Fin m, (b q j.val : ZMod 2) * y j)) →
      (∑ j : Fin m, x j) = (∑ j : Fin m, y j)) ↔
    (∀ v : Fin m → ZMod 2,
      Matrix.mulVec (fun (i : ↥R) (j : Fin m) => (b i.val j.val : ZMod 2)) v = 0 →
        (∑ j, v j) = 0) := by
  constructor
  · intro h v hv
    have h0 := h v 0 (fun q hq => by
      simpa [Matrix.mulVec, dotProduct] using congrFun hv (⟨q,hq⟩ : ↥R))
    simpa using h0
  · intro h x y he
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib]
    apply h (x-y)
    funext i
    change (∑ j : Fin m, (b i.val j.val : ZMod 2) * (x j - y j)) = 0
    simp only [mul_sub, Finset.sum_sub_distrib, he i.val i.property, sub_self]
end Pr2

namespace Pr2

noncomputable def chi (C V : Finset ℕ) : (↥C → ZMod 2) :=
  fun j => if j.val ∈ V then 1 else 0

theorem bij (C : Finset ℕ) :
    Set.BijOn (chi C) (↑C.powerset : Set (Finset ℕ)) Set.univ := by
  classical
  refine ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · intro U hU V hV he
    have hu : U ⊆ C := Finset.mem_powerset.mp hU
    have hv : V ⊆ C := Finset.mem_powerset.mp hV
    ext j
    constructor
    · intro hj
      have eq := congrFun he ⟨j, hu hj⟩
      by_contra hn
      simp [chi, hj, hn] at eq
    · intro hj
      have eq := congrFun he ⟨j, hv hj⟩
      by_contra hn
      simp [chi, hj, hn] at eq
  · intro f _
    let V := C.filter (fun j => ∃ hj : j ∈ C, f ⟨j, hj⟩ = 1)
    refine ⟨V, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    funext j
    have hm : j.val ∈ V ↔ f j = 1 := by
      constructor
      · intro hj
        obtain ⟨_, h⟩ := (Finset.mem_filter.mp hj).2
        exact h
      · intro hj
        exact Finset.mem_filter.mpr ⟨j.property, j.property, hj⟩
    have ht : ∀ z : ZMod 2, (if z = 1 then 1 else 0) = z := by decide
    unfold chi
    simp only [hm]
    exact ht _

theorem oddRow (R : Finset ℕ) (m : ℕ) (b : ℕ → ℕ → ℕ) :
    (∃ u : ↥R → ZMod 2, ∀ j : Fin m, (∑ i : ↥R, u i * (b i.val j.val : ZMod 2)) = 1) ↔
      (∃ U ∈ R.powerset, ∀ j ∈ Finset.range m, (∑ q ∈ U, b q j) % 2 = 1) := by
  have calcRow (U : Finset ℕ) (hU : U ∈ R.powerset) (j : ℕ) :
      (∑ i : ↥R, chi R U i * (b i.val j : ZMod 2)) = ↑(∑ q ∈ U, b q j) := by
    have hv := Finset.mem_powerset.mp hU
    unfold chi
    rw [Finset.sum_coe_sort R (fun q => (if q ∈ U then 1 else 0) * (b q j : ZMod 2))]
    rw [Nat.cast_sum, ← Finset.sum_subset hv (f := fun q =>
      (if q ∈ U then 1 else 0) * (b q j : ZMod 2)) (by
        intro q _ hq
        simp [hq])]
    exact Finset.sum_congr rfl fun q hq => by simp [hq]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨U,hU,rfl⟩ := (bij R).2.2 (Set.mem_univ u)
    refine ⟨U,hU,?_⟩
    intro j hj
    have e := hu ⟨j,Finset.mem_range.mp hj⟩
    rw [calcRow U hU] at e
    exact (ZMod.val_natCast 2 _).symm.trans ((congrArg ZMod.val e).trans (ZMod.val_one 2))
  · rintro ⟨U,hU,h⟩
    refine ⟨chi R U,?_⟩
    intro j
    rw [calcRow U hU]
    apply ZMod.val_injective 2
    rw [ZMod.val_natCast,ZMod.val_one]
    exact h j.val (Finset.mem_range.mpr j.isLt)

end Pr2

namespace Pr2

private def evenVec (m : ℕ) (V : Finset ℕ) (j : Fin m) : ZMod 2 :=
  if j.val ∈ V then 1 else 0

private theorem evenVec_sum {m : ℕ} {V : Finset ℕ} (hV : V ⊆ Finset.range m)
    (f : ℕ → ZMod 2) :
    (∑ j : Fin m, f j.val * evenVec m V j) = ∑ i ∈ V, f i := by
  simp only [evenVec, mul_ite, mul_one, mul_zero]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ∈ V then f i else 0) m,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hV]

private theorem evenVec_total {m : ℕ} {V : Finset ℕ} (hV : V ⊆ Finset.range m) :
    (∑ j : Fin m, evenVec m V j) = (V.card : ZMod 2) := by
  simpa using evenVec_sum hV (fun _ => 1)

private theorem evenVec_mul {m : ℕ} {V : Finset ℕ} (hV : V ⊆ Finset.range m)
    (R : Finset ℕ) (b : ℕ → ℕ → ℕ) :
    Matrix.mulVec (fun (i : ↥R) (j : Fin m) => (b i.val j.val : ZMod 2))
      (evenVec m V) = 0 ↔ ∀ q ∈ R, (∑ j ∈ V, b q j) % 2 = 0 := by
  have he (q : ℕ) :
      (∑ j : Fin m, (b q j.val : ZMod 2) * evenVec m V j) = 0 ↔
      (∑ j ∈ V, b q j) % 2 = 0 := by
    rw [evenVec_sum hV (fun j => (b q j : ZMod 2)), ← Nat.cast_sum,
      ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h q hq
    exact (he q).mp (congrFun h ⟨q,hq⟩)
  · intro h
    funext i
    exact (he i.val).mpr (h i.val i.property)

theorem evenCol (R : Finset ℕ) (m : ℕ) (b : ℕ → ℕ → ℕ) :
    (∀ v : Fin m → ZMod 2,
      Matrix.mulVec (fun (i : ↥R) (j : Fin m) => (b i.val j.val : ZMod 2)) v = 0 →
      (∑ j, v j) = 0) ↔
    (∀ V ∈ (Finset.range m).powerset.filter
        (fun V => ∀ q ∈ R, (∑ j ∈ V, b q j) % 2 = 0), Even V.card) := by
  classical
  constructor
  · intro h V hV
    obtain ⟨hsub,hker⟩ := Finset.mem_filter.mp hV
    have hs := Finset.mem_powerset.mp hsub
    have he := h _ ((evenVec_mul hs R b).mpr hker)
    rwa [evenVec_total hs, ZMod.natCast_eq_zero_iff_even] at he
  · intro h v hv
    let V := (Finset.univ.filter (fun i : Fin m => v i ≠ 0)).image Fin.val
    have hs : V ⊆ Finset.range m := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr j.isLt
    have hmem (j : Fin m) : j.val ∈ V ↔ v j ≠ 0 := by
      constructor
      · intro hj
        obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hj
        have hij : i = j := Fin.ext he
        subst i
        exact (Finset.mem_filter.mp hi).2
      · exact fun hj => Finset.mem_image.mpr
          ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
    have hvv : v = evenVec m V := by
      funext j
      have ht : ∀ z : ZMod 2, z = (if z ≠ 0 then 1 else 0) := by decide
      simp only [evenVec, hmem]
      exact ht _
    rw [hvv] at hv ⊢
    rw [evenVec_total hs, ZMod.natCast_eq_zero_iff_even]
    exact h V (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hs, (evenVec_mul hs R b).mp hv⟩)

end Pr2


namespace Pr2

theorem dual (R : Finset ℕ) (m : ℕ) (A : Matrix (↥R) (Fin m) (ZMod 2)) :
    (∀ v : Fin m → ZMod 2, A.mulVec v = 0 → (∑ j, v j) = 0) ↔
      ∃ u : ↥R → ZMod 2, ∀ j : Fin m, (∑ i : ↥R, u i * A i j) = 1 := by
  constructor
  · intro h
    let φ : Module.Dual (ZMod 2) (Fin m → ZMod 2) :=
      { toFun := fun v => ∑ j, v j
        map_add' := by intro a b; simp [Finset.sum_add_distrib]
        map_smul' := by intro c v; simp [Finset.mul_sum] }
    have hr : φ ∈ LinearMap.range A.mulVecLin.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      exact fun v hv => h v (LinearMap.mem_ker.mp hv)
    obtain ⟨ψ,hψ⟩ := hr
    refine ⟨fun i => ψ (Pi.single i 1),fun j => ?_⟩
    have he := LinearMap.congr_fun hψ (Pi.single j 1)
    rw [LinearMap.dualMap_apply,Matrix.mulVecLin_apply,Matrix.mulVec_single_one] at he
    have hc : (∑ i : ↥R, A i j • (Pi.single i 1 : ↥R → ZMod 2)) = A.col j := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply, Matrix.col]
    calc
      _ = ψ (∑ i : ↥R, A i j • (Pi.single i 1 : ↥R → ZMod 2)) := by
        rw [map_sum]
        simp only [map_smul, smul_eq_mul, mul_comm]
      _ = 1 := by rw [hc, he]; simp [φ, Pi.single_apply]
  · rintro ⟨u,hu⟩ v hv
    have he := congrArg (dotProduct u) hv
    rw [Matrix.dotProduct_mulVec, show Matrix.vecMul u A = fun _ => 1 from funext hu] at he
    simpa [dotProduct] using he

end Pr2

theorem Conjectures.TriangleLogSaving.PrCut2 : (
open scoped Classical in
let rows := fun n : ℕ => (Finset.range n).filter fun q =>
  n < 2 * q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (n - q) ∧ Odd (n - q)
let bit := fun q j : ℕ =>
  if ∃ x : ℕ, x < q ∧ (x * x) % q = (Nat.nth Nat.Prime j) % q then (0 : ℕ) else 1
let m := fun n => (rows n).card
let K := fun n => (Finset.range (m n)).powerset.filter fun V =>
  ∀ q ∈ rows n, (∑ j ∈ V, bit q j) % 2 = 0
∀ n : ℕ,
  let recover0 : Prop :=
    ∀ (x y : Fin (m n) → ZMod 2),
      (∀ q ∈ rows n,
        (∑ j : Fin (m n), (bit q j.val : ZMod 2) * x j) =
        (∑ j : Fin (m n), (bit q j.val : ZMod 2) * y j)) →
      (∑ j : Fin (m n), x j) = (∑ j : Fin (m n), y j)
  let allEven : Prop := ∀ V ∈ K n, Even V.card
  let onesInRow : Prop :=
    ∃ U ∈ (rows n).powerset, ∀ j ∈ Finset.range (m n), (∑ q ∈ U, bit q j) % 2 = 1
  (recover0 ↔ allEven) ∧ (allEven ↔ onesInRow)) := by
  intro rows bit m K n recover0 allEven onesInRow
  have h := Pr2.evenCol (rows n) (m n) bit
  exact ⟨(Pr2.recover (rows n) (m n) bit).trans h,
    h.symm.trans ((Pr2.dual (rows n) (m n)
      (fun i j => (bit i.val j.val : ZMod 2))).trans (Pr2.oddRow (rows n) (m n) bit))⟩
