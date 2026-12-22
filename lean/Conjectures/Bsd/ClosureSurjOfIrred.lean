import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.Irreducible
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Normed.Module.Basic

theorem Conjectures.Bsd.ClosureSurjOfIrred : (by classical exact ∀ {G E : Type*} [AddCommGroup G] [TopologicalSpace G] [IrreducibleSpace G] [AddCommGroup E] [Module ℝ E], (∀ (n : ℕ) (z : G), IsClosed (Set.range (fun x : G => z + n • x))) → ∀ (e : E →+ G), Finite (G ⧸ e.range) → Function.Surjective e) := by
  classical
  intro G E _ _ _ _ _ hc e hfin
  let q := QuotientAddGroup.mk' e.range
  let n := e.range.index
  have hn : 0 < n := Nat.card_pos (α := G ⧸ e.range)
  have hz (x : G) : q x = 0 ↔ x ∈ e.range := by
    change x ∈ (QuotientAddGroup.mk' e.range).ker ↔ x ∈ e.range
    rw [QuotientAddGroup.ker_mk']
  have hcl (a : G ⧸ e.range) : IsClosed {x : G | q x = a} := by
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective e.range a
    have h : {x : G | q x = q z} = Set.range (fun x : G => z + n • x) := by
      ext x
      change q x = q z ↔ ∃ t : G, z + n • t = x
      rw [← sub_eq_zero, ← map_sub, hz]
      constructor
      · rintro ⟨y,hy⟩
        refine ⟨e ((n:ℝ)⁻¹ • y), ?_⟩
        rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀
          (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0), hy, add_sub_cancel]
      · rintro ⟨t,rfl⟩
        rw [add_sub_cancel_left]
        exact e.range.nsmul_index_mem t
    rw [show QuotientAddGroup.mk' e.range z = q z from rfl,h]
    exact hc n z
  have hop : IsOpen {x : G | q x = 0} := by
    rw [← isClosed_compl_iff]
    have he : {x : G | q x = 0}ᶜ = ⋃ a : {a : G ⧸ e.range // a ≠ 0}, {x : G | q x = a.val} := by
      ext x
      simp only [Set.mem_compl_iff,Set.mem_setOf_eq,Set.mem_iUnion]
      exact ⟨fun h => ⟨⟨q x,h⟩,rfl⟩,fun ⟨a,h⟩ => h.symm ▸ a.property⟩
    rw [he]
    exact isClosed_iUnion_of_finite fun a => hcl a.val
  have hfull := IsClopen.eq_univ ⟨hcl 0,hop⟩ ⟨0,map_zero q⟩
  intro x
  apply (hz x).mp
  exact Set.eq_univ_iff_forall.mp hfull x
