import Mathlib
import Conjectures.Goldbach.ExplorepCOddSquareRecovery
import Conjectures.Goldbach.ExplorepCOddPointDecoder

theorem Conjectures.Goldbach.ExplorepCOddTernaryClosure : (by
  classical
  exact
    ∀ (N : ℕ) [NeZero N], 8 ≤ N → Even N →
    let I := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N ∧ (N-m).Prime)
    let B := I.filter (fun m => m.Prime)
    let Q := I.filter (fun m => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b)
    let A := B ∪ Q
    let F := fun (S : Finset ℕ) (χ : DirichletCharacter ℂ N) => ∑ m ∈ S, χ m
    let d := (N.totient : ℝ)
    let D := fun χ : DirichletCharacter ℂ N => (1 - χ (-1)) * F A χ
    ∀ η : DirichletCharacter ℂ N,
      (∑ χ : DirichletCharacter ℂ N, ∑ ψ : DirichletCharacter ℂ N, D χ * D ψ * D ((χ*ψ)⁻¹*η)) = (d:ℂ)^2 * D η) := by
  classical
  intro N inst hN he I B Q A F d D η
  have sep : Disjoint B Q := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    obtain ⟨_,a,b,pa,pb,rfl⟩ := Finset.mem_filter.mp hi'
    have p := (Finset.mem_filter.mp hi).2
    have u' := p.eq_one_or_self_of_dvd a (dvd_mul_right _ _)
    have : a < a*b := by simpa using Nat.mul_lt_mul_of_pos_left pb.one_lt pa.pos
    exact u'.elim pa.ne_one this.ne
  have refl (m : ℕ) (hm : m ∈ B) : N-m ∈ B ∧ N-(N-m) = m ∧ ((N-m:ℕ) : ZMod N) = -m := by
    obtain ⟨hi,pm⟩ := Finset.mem_filter.mp hm
    obtain ⟨hl,h1,h2,h3,h4⟩ := Finset.mem_filter.mp hi
    have l := Finset.mem_range.mp hl
    have hsub : N-(N-m)=m := by omega
    have co : (N-m).Coprime N := by
      rw [← Nat.coprime_sub_self_right (by omega : N-m ≤ N), hsub]
      exact (Nat.coprime_sub_self_left l.le).mpr h3.symm
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      by omega, by omega, co, by rwa [hsub]⟩,h4⟩,hsub,?_⟩
    rw [Nat.cast_sub l.le,ZMod.natCast_self,zero_sub]
  have hD (χ : DirichletCharacter ℂ N) : D χ = (1-χ (-1)) * F Q χ := by
    have hB : χ (-1) * F B χ = F B χ := by
      unfold F
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun m => N-m) (fun m => N-m)
        (fun m hm => (refl m hm).1) (fun m hm => (refl m hm).1)
        (fun m hm => (refl m hm).2.1) (fun m hm => (refl m hm).2.1) ?_
      intro i hi
      rw [(refl i hi).2.2, ← map_mul, neg_one_mul]
    have hA : F A χ = F B χ + F Q χ := Finset.sum_union sep
    unfold D
    rw [hA,mul_add,sub_mul,one_mul,hB,sub_self,zero_add]
  have hs (θ : DirichletCharacter ℂ N) :
      (∑ ψ : DirichletCharacter ℂ N, D ψ * D (ψ⁻¹*θ)) = (d:ℂ) * (1 + θ (-1)) * F Q θ := by
    unfold d
    rw [Complex.ofReal_natCast]
    exact Conjectures.Goldbach.ExplorepCOddSquareRecovery N hN he θ
  have hp (m : ℕ) (hm : m ∈ Q) :
      (∑ χ : DirichletCharacter ℂ N, D χ * χ⁻¹ m) = (d:ℂ) := by
    simp_rw [← MulChar.star_apply']
    have hm' : (∑ χ : DirichletCharacter ℂ N, D χ * star (χ m)) =
        if m ∈ Q then (d:ℂ) else 0 := Conjectures.Goldbach.ExplorepCOddPointDecoder N hN he m (Finset.mem_filter.mp hm).1
    rwa [if_pos hm] at hm'
  have evalQ : (∑ χ : DirichletCharacter ℂ N, D χ * F Q (χ⁻¹ * η)) = (d:ℂ) * F Q η := by
    unfold F
    simp only [MulChar.mul_apply, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [← Finset.sum_mul, hp m hm]
  have row (χ : DirichletCharacter ℂ N) :
      (∑ ψ : DirichletCharacter ℂ N, D χ * D ψ * D ((χ*ψ)⁻¹*η)) =
      (d:ℂ)*(1-η (-1)) * (D χ * F Q (χ⁻¹*η)) := by
    simp_rw [mul_inv_rev, mul_assoc]
    rw [← Finset.mul_sum, hs, MulChar.mul_apply]
    have hi : χ⁻¹ (-1) = χ (-1) := by
      rw [MulChar.inv_apply]
      congr 1
      exact (isUnit_neg_one (α := ZMod N)).mul_left_inj.mp
        (by rw [Ring.inverse_mul_cancel _ isUnit_neg_one]; ring)
    rw [hi]
    have ii : χ (-1) ^ 2 = 1 := by rw [sq, ← map_mul, neg_mul_neg, one_mul, map_one]
    unfold D
    linear_combination (-(d:ℂ) * η (-1) * F A χ * F Q (χ⁻¹ * η)) * ii
  simp_rw [row]
  rw [← Finset.mul_sum, evalQ, hD η]
  ring
