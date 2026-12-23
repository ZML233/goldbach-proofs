import Mathlib
import Conjectures.Goldbach.ExplorepCOddDefectEnergy
namespace ShiftedWindow

open Finset

variable {N : ℕ} [NeZero N]

lemma orth {a : ZMod N} (ha : IsUnit a) (b : ZMod N) :
    (∑ χ : DirichletCharacter ℂ N, χ b * star (χ a)) = if a = b then (N.totient:ℂ) else 0 := by
  rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha b]
  have h : Ring.inverse a = a⁻¹ := by
    exact ha.mul_left_inj.mp ((Ring.inverse_mul_cancel _ ha).trans (ZMod.inv_mul_of_unit _ ha).symm)
  apply sum_congr rfl
  intro χ _
  rw [mul_comm, MulChar.star_apply', MulChar.inv_apply, h]

lemma mass (S : Finset ℕ) (hs : ∀ i ∈ S, i < N ∧ i.Coprime N) (v : ZMod N) :
    (∑ χ : DirichletCharacter ℂ N, χ v * ((∑ i ∈ S, χ i) * star (∑ i ∈ S, χ i))) =
      (N.totient:ℂ) * ((S.filter (fun i : ℕ => (v*i).val ∈ S)).card : ℂ) := by
  classical
  have H (i : ℕ) : (∑ χ : DirichletCharacter ℂ N, ∑ j ∈ S, χ (v*i) * star (χ j)) =
      if (v*i).val ∈ S then (N.totient:ℂ) else 0 := by
    rw [sum_comm]
    have aux (j : ℕ) (hj : j ∈ S) : (∑ χ : DirichletCharacter ℂ N, χ (v*i) * star (χ j)) =
        if j = (v*i).val then (N.totient:ℂ) else 0 := by
      rw [orth ((ZMod.isUnit_iff_coprime j N).mpr (hs j hj).2)]
      have hiff : (j : ZMod N) = (v*i) ↔ j = (v*i).val := by
        refine ⟨fun he => ?_, fun he => by rw [he,ZMod.natCast_zmod_val]⟩
        simpa only [ZMod.val_natCast_of_lt (hs j hj).1] using congrArg ZMod.val he
      simp only [hiff]
    rw [sum_congr rfl aux, sum_ite_eq']
  simp only [← mul_assoc, mul_sum, ← map_mul]
  simp only [sum_mul]
  simp only [star_sum,mul_sum]
  rw [sum_comm, sum_congr rfl (fun i _ => H i), ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

lemma unitabs (χ : DirichletCharacter ℂ N) (v : (ZMod N)ˣ) :
    χ (v : ZMod N) * star (χ v) = 1 := by
  rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ← map_mul, Units.mul_inv, map_one]

lemma negreal (χ : DirichletCharacter ℂ N) : star (χ (-1)) = χ (-1) := by
  rw [MulChar.star_apply', MulChar.inv_apply]
  have h : Ring.inverse (-1:ZMod N) = -1 :=
    (isUnit_neg_one (α := ZMod N)).mul_left_inj.mp (by rw [Ring.inverse_mul_cancel _ isUnit_neg_one]; ring)
  rw [h]

end ShiftedWindow

namespace ShiftedWindow

lemma loss {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (u : (ZMod N)ˣ) (D Z : ℂ) (h : D = (1 - χ (-1)) * Z) :
    ‖(1-χ (u : ZMod N))*D‖^2 =
      2 * ‖D‖^2 - 4 * (χ (u : ZMod N) * (Z * star Z) - χ (-(u : ZMod N)) * (Z * star Z)).re := by
  have hh : χ (-1) ^ 2 = 1 := by rw [sq, ← map_mul, neg_mul_neg, one_mul, map_one]
  have h0 : χ (-(u : ZMod N)) = χ (-1) * χ (u : ZMod N) := by rw [← map_mul,neg_one_mul]
  have cast (z : ℂ) : ((‖z‖^2 : ℝ):ℂ) = z * star z := by
    rw [Complex.ofReal_pow, Complex.star_def, Complex.mul_conj']
  have castre (z : ℂ) : (z.re:ℂ) = (z + star z)/2 := by
    rw [Complex.star_def, Complex.add_conj]
    push_cast
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul, cast, cast, castre, h, h0]
  norm_num only [Complex.ofReal_ofNat]
  simp only [star_sub,star_mul,star_one,star_star,negreal]
  linear_combination
    ((1-χ (-1))^2 * Z * star Z) * unitabs χ u -
      (Z * star Z * (χ u + star (χ u))) * hh

end ShiftedWindow

theorem Conjectures.Goldbach.ExplorepCOddTranslationLoss : (by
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
    ∀ u : (ZMod N)ˣ, (∑ χ : DirichletCharacter ℂ N, ‖(1-χ (u:ZMod N))*D χ‖^2) =
    4*d*((Q.card:ℝ) - ((Q.filter (fun m => ((u:ZMod N)*(m:ZMod N)).val ∈ Q)).card:ℝ) + ((Q.filter (fun m => (-((u:ZMod N)*(m:ZMod N))).val ∈ Q)).card:ℝ))) := by
  classical
  intro N inst hN he I B Q A F d D u
  have en : (∑ χ : DirichletCharacter ℂ N, ‖D χ‖^2) = 2*d*(Q.card : ℝ) :=
    Conjectures.Goldbach.ExplorepCOddDefectEnergy N hN he
  have qc (i : ℕ) (h : i ∈ Q) : i < N ∧ i.Coprime N := by
    have hI := Finset.mem_filter.mp (Finset.mem_filter.mp h).1
    exact ⟨Finset.mem_range.mp hI.1,hI.2.2.2.1⟩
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
  simp_rw [fun χ => ShiftedWindow.loss χ u (D χ) (F Q χ) (hD χ)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, en, ← Finset.mul_sum,
    ← Complex.re_sum, Finset.sum_sub_distrib]
  dsimp only [F]
  rw [ShiftedWindow.mass Q qc, ShiftedWindow.mass Q qc]
  simp only [Complex.sub_re, Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero,neg_mul]
  have zQ : (Q >>= (fun i : ℕ => pure (i : ZMod N))) = Q.image (fun i : ℕ => (i : ZMod N)) := by
    ext v
    simp
  have fQ (P : ZMod N → Prop) [DecidablePred P] :
      ((Q.image (fun i : ℕ => (i : ZMod N))).filter P).card = (Q.filter (fun i : ℕ => P i)).card := by
    rw [Finset.filter_image]
    apply Finset.card_image_of_injOn
    intro i hi j hj e
    simpa only [ZMod.val_natCast_of_lt (qc i (Finset.mem_filter.mp hi).1).1,
      ZMod.val_natCast_of_lt (qc j (Finset.mem_filter.mp hj).1).1] using congrArg ZMod.val e
  rw [zQ, fQ, fQ]
  unfold d
  ring
