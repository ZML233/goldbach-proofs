import Conjectures.Goldbach.Ogp16Subquotient.Realize
import Conjectures.Goldbach.Ogp16Subquotient.Hom

noncomputable section
namespace Subq
open Cyc AbelianVariety Module
open scoped Classical

variable {K : Type} [Field K] [Algebra K ℂ] {A B : AbelianVariety K} {p : ℕ}

structure Link (A B : AbelianVariety K) (p : ℕ) where
  D : AddSubgroup (CP A × CP B)
  killed : ∀ x y, (x,y) ∈ D → p • x = 0 ∧ p • y = 0
  stable : ∀ (σ : Gal(ℂ/K)) x y, (x,y) ∈ D → (σ • x, σ • y) ∈ D
  nontriv : ∃ x y, (x,y) ∈ D ∧ (x,0) ∉ D

def threshold (a b : ℕ) := 32 ^ (4 * a ^ 2) * 32 ^ (4 * b ^ 2)

def subgroup (A B : AbelianVariety K) : Subgroup Gal(ℂ/K) :=
  (A.torsionField 32).fixingSubgroup ⊓ (B.torsionField 32).fixingSubgroup

theorem subgroup_index (A B : AbelianVariety K) :
    (subgroup A B).index ∈ Set.Icc 1 (threshold A.dim B.dim) := by
  have h (X : AbelianVariety K) :
      (X.torsionField 32).fixingSubgroup.index ∈ Set.Icc 1 (32 ^ (4 * X.dim ^ 2)) := by
    have t := X.finrank_torsionField_mem_Icc (N := 32)
    rw [IntermediateField.finrank_eq_index_fixingSubgroup Gal(ℂ/K)] at t
    exact t
  exact Subgroup.index_inf_mem_Icc (h A) (h B)

variable (H : Subgroup Gal(ℂ/K)) [Fintype (Gal(ℂ/K) ⧸ H)]

def avg (e : CP A →+ CP B) : CP A →+ CP B :=
  ∑ q : Gal(ℂ/K) ⧸ H, conjHom q.out e

theorem avg_real {e : CP A →+ CP B} (he : Realized e) : Realized (avg H e) :=
  realized_sum _ fun _ ↦ he.conj _

theorem avg_eq {e : CP A →+ CP B} (he : Realized e) (sub : H ≤ subgroup A B) :
    Equiv (avg H e) := by
  intro σ x
  simp only [avg, AddMonoidHom.finsetSum_apply, Finset.smul_sum, conj_apply]
  refine Fintype.sum_equiv (MulAction.toPerm σ) _ _ fun q ↦ ?_
  change σ • q.out • e (q.out⁻¹ • x) = (σ • q).out • e ((σ • q).out⁻¹ • (σ • x))
  obtain ⟨h, eq⟩ := QuotientGroup.mk_out_eq_mul H (σ * q.out)
  have rep : (σ • q).out = σ * q.out * h.1 := by
    rw [← MulAction.Quotient.mk_smul_out]
    exact eq
  simp only [rep, mul_inv_rev, mul_smul, inv_smul_smul]
  rw [he.level _ (sub h.2).1 (sub h.2).2, smul_inv_smul]

theorem cancel_mem {M : Type} [AddCommGroup M] {D : AddSubgroup M} {x : M} {n : ℕ}
    (hp : p.Prime) (hn : n ∈ Set.Ico 1 p) (h : p • x = 0) (mem : n • x ∈ D) : x ∈ D := by
  have co := hp.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt hn.1 hn.2)
  obtain ⟨a,b,eq⟩ : IsCoprime (p : ℤ) (n : ℤ) := co.isCoprime
  have e := congrArg (fun k : ℤ ↦ k • x) eq
  simp only [add_smul, mul_smul, natCast_zsmul, h, smul_zero, zero_add, one_smul] at e
  exact e ▸ D.zsmul_mem mem b

theorem avg_nonzero (L : Link A B p) (hp : p.Prime) (few : H.index ∈ Set.Ico 1 p)
    {N : ℕ} (small : N ∈ Set.Ico 1 p)
    (e : CP A →+ CP B) (f : CP B →+ CP A)
    (rel : ∀ x y, (x,y) ∈ L.D → (N • x - f y, e x) ∈ L.D) :
    avg H e ≠ 0 ∨ avg H f ≠ 0 := by
  by_contra! h
  obtain ⟨x,y,hxy,bad⟩ := L.nontriv
  have each (q : Gal(ℂ/K) ⧸ H) :
      (N • x - conjHom q.out f y, conjHom q.out e x) ∈ L.D := by
    have keep := L.stable q.out _ _ (rel _ _ (L.stable q.out⁻¹ _ _ hxy))
    simpa only [smul_sub, smul_comm q.out N, smul_inv_smul, conj_apply] using keep
  have sum := L.D.sum_mem (t := Finset.univ) (fun q _ ↦ each q)
  have cnt : Fintype.card (Gal(ℂ/K) ⧸ H) = H.index := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have he : (∑ q : Gal(ℂ/K) ⧸ H, conjHom q.out e x) = 0 := by
    simpa only [avg, AddMonoidHom.finsetSum_apply, AddMonoidHom.zero_apply] using DFunLike.congr_fun h.1 x
  have hf : (∑ q : Gal(ℂ/K) ⧸ H, conjHom q.out f y) = 0 := by
    simpa only [avg, AddMonoidHom.finsetSum_apply, AddMonoidHom.zero_apply] using DFunLike.congr_fun h.2 y
  have mem : H.index • N • ((x,0) : CP A × CP B) ∈ L.D := by
    have eqq : (∑ q : Gal(ℂ/K) ⧸ H, (N • x - conjHom q.out f y, conjHom q.out e x)) =
        H.index • N • ((x,0) : CP A × CP B) := by
      apply Prod.ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, cnt, he, hf, sub_zero, Prod.smul_mk, smul_zero]
    exact eqq ▸ sum
  have kill : p • ((x,0) : CP A × CP B) = 0 := Prod.ext (L.killed x y hxy).1 (smul_zero p : p • (0 : CP B) = 0)
  exact bad (cancel_mem hp small kill (cancel_mem hp few
    (by rw [smul_comm, kill, smul_zero]) mem))

end Subq
end
