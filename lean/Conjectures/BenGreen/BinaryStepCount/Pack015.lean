import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/ReducingPrefix.lean
section
open scoped InnerProductSpace
namespace Green17
namespace ReducingPrefix

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

 
noncomputable def evalLinear (A : Subalgebra ℝ (H →L[ℝ] H)) (v : H) : A →ₗ[ℝ] H where
  toFun T := (T : H →L[ℝ] H) v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def orbit (A : Subalgebra ℝ (H →L[ℝ] H)) (v : H) : Submodule ℝ H :=
  LinearMap.range (evalLinear A v)

noncomputable def orbitPrefix (A : Subalgebra ℝ (H →L[ℝ] H)) (v : ℕ → H) (n : ℕ) : Submodule ℝ H :=
  ⨆ i : Fin n, orbit A (v i.val)

noncomputable def generated (A : Subalgebra ℝ (H →L[ℝ] H)) (v : ℕ → H) : Submodule ℝ H :=
  ⨆ i : ℕ, orbit A (v i)

theorem orbit_finite (A : Subalgebra ℝ (H →L[ℝ] H)) [FiniteDimensional ℝ A] (v : H) :
    FiniteDimensional ℝ (orbit A v) := by
  unfold orbit
  infer_instance

theorem prefix_finite (A : Subalgebra ℝ (H →L[ℝ] H)) [FiniteDimensional ℝ A] (v : ℕ → H)
    (n : ℕ) : FiniteDimensional ℝ (orbitPrefix A v n) := by
  let : ∀ i : Fin n, FiniteDimensional ℝ (orbit A (v i.val)) :=
    fun i => orbit_finite A (v i.val)
  unfold orbitPrefix
  infer_instance

theorem mem_orbit_self (A : Subalgebra ℝ (H →L[ℝ] H)) (v : H) : v ∈ orbit A v :=
  ⟨1,rfl⟩

theorem orbit_invariant (A : Subalgebra ℝ (H →L[ℝ] H)) (T : H →L[ℝ] H)
    (hT : T ∈ A) (v x : H) (hx : x ∈ orbit A v) : T x ∈ orbit A v := by
  obtain ⟨P,hP⟩ := hx
  refine ⟨⟨T,hT⟩ * P,?_⟩
  rw [← hP]
  rfl

 
theorem invariant_iSup {ι : Type*} (M : ι → Submodule ℝ H) (T : H →L[ℝ] H)
    (hT : ∀ i x, x ∈ M i → T x ∈ M i) (x : H) (hx : x ∈ ⨆ i, M i) :
    T x ∈ ⨆ i, M i := by
  refine Submodule.iSup_induction M (motive := fun x => T x ∈ ⨆ i, M i) hx ?_ ?_ ?_
  · exact fun i x h => Submodule.mem_iSup_of_mem i (hT i x h)
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro u v hu hv
    rw [map_add]
    exact Submodule.add_mem _ hu hv

theorem prefix_invariant (A : Subalgebra ℝ (H →L[ℝ] H)) (T : H →L[ℝ] H)
    (hT : T ∈ A) (v : ℕ → H) (n : ℕ) (x : H) (hx : x ∈ orbitPrefix A v n) :
    T x ∈ orbitPrefix A v n :=
  invariant_iSup _ T (fun i => orbit_invariant A T hT (v i.val)) x hx

theorem generated_invariant (A : Subalgebra ℝ (H →L[ℝ] H)) (T : H →L[ℝ] H)
    (hT : T ∈ A) (v : ℕ → H) (x : H) (hx : x ∈ generated A v) :
    T x ∈ generated A v :=
  invariant_iSup _ T (fun i => orbit_invariant A T hT (v i)) x hx

theorem prefix_mono (A : Subalgebra ℝ (H →L[ℝ] H)) (v : ℕ → H) :
    Monotone (orbitPrefix A v) := by
  intro n m h
  apply iSup_le
  intro i
  exact le_iSup (fun j : Fin m => orbit A (v j.val)) ⟨i.val, i.isLt.trans_le h⟩

theorem mem_prefix_of_lt (A : Subalgebra ℝ (H →L[ℝ] H)) (v : ℕ → H) {i n : ℕ}
    (hi : i < n) :
    v i ∈ orbitPrefix A v n :=
  Submodule.mem_iSup_of_mem ⟨i,hi⟩ (mem_orbit_self A (v i))

theorem iSup_prefix_eq_generated (A : Subalgebra ℝ (H →L[ℝ] H)) (v : ℕ → H) :
    (⨆ n, orbitPrefix A v n) = generated A v := by
  apply le_antisymm
  · apply iSup_le
    intro n
    apply iSup_le
    intro i
    exact le_iSup (fun j : ℕ => orbit A (v j)) i.val
  · apply iSup_le
    intro i
    exact (le_iSup (fun j : Fin (i + 1) => orbit A (v j.val)) ⟨i, Nat.lt_succ_self i⟩).trans
      (le_iSup (orbitPrefix A v) (i+1))

 
theorem mem_generated_iff_prefix (A : Subalgebra ℝ (H →L[ℝ] H)) (v : ℕ → H)
    (x : H) : x ∈ generated A v ↔ ∃ n, x ∈ orbitPrefix A v n := by
  rw [← iSup_prefix_eq_generated]
  exact Submodule.mem_iSup_of_directed _ (prefix_mono A v).directed_le

 
theorem closure_prefix_union (A : Subalgebra ℝ (H →L[ℝ] H)) (v : ℕ → H) :
    closure (⋃ n, (orbitPrefix A v n : Set H)) = (generated A v).topologicalClosure := by
  change closure (⋃ n, (orbitPrefix A v n : Set H)) = closure (generated A v : Set H)
  congr 1
  ext x
  exact Set.mem_iUnion.trans (mem_generated_iff_prefix A v x).symm

theorem closure_generated_invariant (A : Subalgebra ℝ (H →L[ℝ] H)) (T : H →L[ℝ] H)
    (hT : T ∈ A) (v : ℕ → H) (x : H) (hx : x ∈ (generated A v).topologicalClosure) :
    T x ∈ (generated A v).topologicalClosure := by
  have h : Set.MapsTo T (generated A v : Set H) (generated A v : Set H) :=
    fun y hy => generated_invariant A T hT v y hy
  exact h.closure T.continuous hx

section Adjoint

variable [CompleteSpace H]

theorem orthogonal_invariant_of_adjoint (M : Submodule ℝ H) (T : H →L[ℝ] H)
    (hT : ∀ x ∈ M, T.adjoint x ∈ M) (y : H) (hy : y ∈ Mᗮ) :
    T y ∈ Mᗮ := by
  apply (M.mem_orthogonal (T y)).mpr
  intro x hx
  rw [← T.adjoint_inner_left]
  exact (M.mem_orthogonal y).mp hy _ (hT x hx)

theorem prefix_reduces (A : Subalgebra ℝ (H →L[ℝ] H))
    (hstar : ∀ T : H →L[ℝ] H, T ∈ A → T.adjoint ∈ A)
    (T : H →L[ℝ] H) (hT : T ∈ A) (v : ℕ → H) (n : ℕ) :
    (∀ x ∈ orbitPrefix A v n, T x ∈ orbitPrefix A v n) ∧
    (∀ x ∈ orbitPrefix A v n, T.adjoint x ∈ orbitPrefix A v n) ∧
    (∀ y ∈ (orbitPrefix A v n)ᗮ, T y ∈ (orbitPrefix A v n)ᗮ) ∧
    (∀ y ∈ (orbitPrefix A v n)ᗮ, T.adjoint y ∈ (orbitPrefix A v n)ᗮ) := by
  have ha := prefix_invariant A T hT v n
  have hb := prefix_invariant A T.adjoint (hstar T hT) v n
  refine ⟨ha,hb,orthogonal_invariant_of_adjoint _ T hb,?_⟩
  apply orthogonal_invariant_of_adjoint
  intro x hx
  rw [ContinuousLinearMap.adjoint_adjoint]
  exact ha x hx

theorem prefix_tail_cross_zero (A : Subalgebra ℝ (H →L[ℝ] H))
    (hstar : ∀ T : H →L[ℝ] H, T ∈ A → T.adjoint ∈ A)
    (T : H →L[ℝ] H) (hT : T ∈ A) (v : ℕ → H) (n : ℕ)
    (x y : H) (hx : x ∈ orbitPrefix A v n) (hy : y ∈ (orbitPrefix A v n)ᗮ) :
    inner ℝ x (T y) = 0 ∧ inner ℝ y (T x) = 0 := by
  have h := prefix_reduces A hstar T hT v n
  exact ⟨((orbitPrefix A v n).mem_orthogonal _).mp (h.2.2.1 y hy) x hx,
    ((orbitPrefix A v n).mem_orthogonal' _).mp hy _ (h.1 x hx)⟩

end Adjoint

 
theorem exists_prefix_tail (A : Subalgebra ℝ (H →L[ℝ] H)) [FiniteDimensional ℝ A]
    (v : ℕ → H) (n : ℕ) (z : H) (hz : z ∈ (generated A v).topologicalClosure) :
    ∃ x ∈ orbitPrefix A v n,
      ∃ y ∈ (orbitPrefix A v n)ᗮ, y ∈ (generated A v).topologicalClosure ∧ z = x + y := by
  let M := orbitPrefix A v n
  let : FiniteDimensional ℝ M := prefix_finite A v n
  obtain ⟨x,hx,y,hy,hxy⟩ := M.exists_add_mem_mem_orthogonal z
  have hM : M ≤ (generated A v).topologicalClosure := by
    apply le_trans _ (Submodule.le_topologicalClosure _)
    rw [← iSup_prefix_eq_generated]
    exact le_iSup (orbitPrefix A v) n
  have hz' : y ∈ (generated A v).topologicalClosure := by
    have h := Submodule.sub_mem (generated A v).topologicalClosure hz (hM hx)
    have he : z - x = y := by rw [hxy]; abel
    exact he ▸ h
  exact ⟨x,hx,y,hy,hz',hxy⟩

end ReducingPrefix
end Green17
end

-- Green17/SixOrbitPrefix.lean
section
open Set
open scoped InnerProductSpace
namespace Green17.ReducingPrefix

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

noncomputable def sixOrbitPrefix (T : H →L[ℝ] H) (v : ℕ → H) (n : ℕ) :
    Submodule ℝ H :=
  Submodule.span ℝ (Set.range fun a : Fin n × Fin 6 => (T ^ a.2.val) (v a.1.val))

theorem sixOrbitPrefix_finite (T : H →L[ℝ] H) (v : ℕ → H) (n : ℕ) :
    FiniteDimensional ℝ (sixOrbitPrefix T v n) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

theorem sixOrbitPrefix_mem_base (T : H →L[ℝ] H) (v : ℕ → H) (n : ℕ)
    (i : Fin n) : v i.val ∈ sixOrbitPrefix T v n := by
  unfold sixOrbitPrefix
  apply Submodule.subset_span
  exact ⟨(i,0),by simp⟩

theorem sixOrbitPrefix_invariant (T : H →L[ℝ] H) (hT : T^6 = 1)
    (v : ℕ → H) (n : ℕ) (x : H) (hx : x ∈ sixOrbitPrefix T v n) :
    T x ∈ sixOrbitPrefix T v n := by
  unfold sixOrbitPrefix at hx ⊢
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨i,k⟩,rfl⟩ := hz
    apply Submodule.subset_span
    have he : T ((T ^ k.val) (v i.val)) = (T^(k.val+1)) (v i.val) := by
      rw [pow_succ']
      rfl
    by_cases h : k.val+1 < 6
    · exact ⟨(i,⟨k.val+1,h⟩),he.symm⟩
    · have hk : k.val+1=6 := by omega
      refine ⟨(i,0),?_⟩
      rw [he,hk,hT]
      simp
  | zero => simpa only [map_zero] using (Submodule.zero_mem _)
  | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  | smul a x _ hx => simpa only [map_smul] using Submodule.smul_mem _ a hx

theorem sixOrbitPrefix_pow_invariant (T : H →L[ℝ] H) (hT : T^6 = 1)
    (v : ℕ → H) (n k : ℕ) (x : H) (hx : x ∈ sixOrbitPrefix T v n) :
    (T^k) x ∈ sixOrbitPrefix T v n := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ']
    exact sixOrbitPrefix_invariant T hT v n _ ih

 
theorem sixOrbitPrefix_cross_zero (T : H →L[ℝ] H) (hT : T^6 = 1) (hAdj : T.adjoint = T^5)
    (v : ℕ → H) (n k : ℕ) (x y : H)
    (hx : x ∈ sixOrbitPrefix T v n) (hy : y ∈ (sixOrbitPrefix T v n)ᗮ) :
    ⟪x,(T^k) y⟫_ℝ = 0 ∧ ⟪y,(T^k) x⟫_ℝ = 0 := by
  let P := sixOrbitPrefix T v n
  have hadj (z : H) (hz : z ∈ P) : (T^k).adjoint z ∈ P := by
    rw [show (T^k).adjoint = (T.adjoint)^k by
      change star (T^k) = (star T)^k
      exact star_pow T k,
      hAdj, ← pow_mul]
    exact sixOrbitPrefix_pow_invariant T hT v n _ z hz
  exact ⟨(P.mem_orthogonal _).1 (orthogonal_invariant_of_adjoint P _ hadj y hy) x hx,
    (P.mem_orthogonal' _).1 hy _ (sixOrbitPrefix_pow_invariant T hT v n k x hx)⟩

end Green17.ReducingPrefix
end
