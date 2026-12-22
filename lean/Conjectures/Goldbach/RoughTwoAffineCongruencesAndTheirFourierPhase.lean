import Mathlib

namespace Rg56

lemma crt (p r g u v : ℕ) (A B h : ℤ)
    (_hp : 0 < p) (hr : 0 < r) (hg : 0 < g) (_hu : 0 < u) (_hv : 0 < v)
    (hpu : p.Coprime (g*u)) (hrv : r.Coprime (g*v)) (hc : (u*r).Coprime (p*v))
    (he : (p:ℤ) * B - (r:ℤ) * A = (g:ℤ) * h) :
    let L := g*u*v
    let c := Int.gcdA ((p*v : ℕ) : ℤ) ((u*r : ℕ) : ℤ)
    let H := B - ((g*v : ℕ) : ℤ) * h * c
    let hit := fun s : ℤ =>
      Int.ModEq ((g*u : ℕ) : ℤ) ((p:ℤ)*s) A ∧
      Int.ModEq ((g*v : ℕ) : ℤ) ((r:ℤ)*s) B
    ∃ z : ℤ, (r:ℤ)*z = H ∧ (∀ s : ℤ, hit s ↔ Int.ModEq (L:ℤ) s z) := by
  intro L c H hit
  have cp := hc.isCoprime
  push_cast at cp
  have rp : IsCoprime (r:ℤ) p := cp.of_mul_left_right.of_mul_right_left
  have uv : IsCoprime (u:ℤ) v := cp.of_mul_left_left.of_mul_right_right
  let d := Int.gcdB ((p*v : ℕ) : ℤ) ((u*r : ℕ) : ℤ)
  have hbez : (1:ℤ) = (↑(p*v : ℕ) : ℤ) * c + (↑(u*r : ℕ) : ℤ) * d := by
    rw [← Int.gcd_eq_gcd_ab, (Int.isCoprime_iff_gcd_eq_one.mp hc.symm.isCoprime)]
    rfl
  have iden : (p:ℤ) * H = r * (A + (↑(g*u : ℕ) : ℤ) * h * d) := by
    unfold H
    push_cast at hbez ⊢
    linear_combination he + g * h * hbez
  obtain ⟨z,hz⟩ := rp.dvd_of_dvd_mul_left (show (r:ℤ) ∣ (p:ℤ)*H from ⟨_,iden⟩)
  have hzA : (p:ℤ)*z = A + (↑(g*u : ℕ) : ℤ)*h*d := by
    rw [hz,mul_left_comm] at iden
    exact mul_left_cancel₀ (show (r:ℤ) ≠ 0 by omega) iden
  have hpz : Int.ModEq ((g*u : ℕ) : ℤ) ((p:ℤ)*z) A := by
    rw [Int.modEq_iff_dvd,hzA]
    exact ⟨-h*d,by ring⟩
  have hrz : Int.ModEq ((g*v : ℕ) : ℤ) ((r:ℤ)*z) B := by
    rw [Int.modEq_iff_dvd,← hz]
    exact ⟨h*c,by unfold H; ring⟩
  refine ⟨z,hz.symm,fun s => ⟨?_,?_⟩⟩
  · rintro ⟨hs,ht⟩
    have hu₀ := Int.modEq_iff_dvd.mp (hs.trans hpz.symm)
    have hv₀ := Int.modEq_iff_dvd.mp (ht.trans hrz.symm)
    rw [← mul_sub] at hu₀ hv₀
    obtain ⟨i,hi⟩ := hpu.isCoprime.symm.dvd_of_dvd_mul_left hu₀
    obtain ⟨j,hj⟩ := hrv.isCoprime.symm.dvd_of_dvd_mul_left hv₀
    push_cast at hi hj
    rw [mul_assoc] at hi hj
    have eq : (u:ℤ)*i = v*j := mul_left_cancel₀ (show (g:ℤ) ≠ 0 by omega) (hi.symm.trans hj)
    obtain ⟨t,ht⟩ := uv.symm.dvd_of_dvd_mul_left (show (v:ℤ) ∣ (u:ℤ)*i from ⟨j,eq⟩)
    rw [Int.modEq_iff_dvd,hi,ht]
    refine ⟨t,?_⟩
    unfold L
    push_cast
    ring
  · intro hs
    have du : (↑(g*u : ℕ) : ℤ) ∣ (L : ℤ) := ⟨v,by unfold L; push_cast; ring⟩
    have dv : (↑(g*v : ℕ) : ℤ) ∣ (L : ℤ) := ⟨u,by unfold L; push_cast; ring⟩
    exact ⟨((hs.of_dvd du).mul_left _).trans hpz,((hs.of_dvd dv).mul_left _).trans hrz⟩

end Rg56


namespace Rg56
open Finset

lemma fourier (r L : ℕ) (hr : 0 < r) (hL : 0 < L) (H z : ℤ)
    (hit : ℤ → Prop) [DecidablePred hit] (S : Finset ℤ) (W : ℤ → ℂ)
    (hz : (r:ℤ)*z = H) (hh : ∀ s, hit s ↔ Int.ModEq (L:ℤ) s z) :
    let E := fun (q : ℕ) (a : ℤ) =>
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a:ℂ) / (q:ℂ))
    (L:ℂ) * (∑ s ∈ S.filter hit, W s) =
      ∑ j ∈ Finset.range L, E (r*L) ((j:ℤ)*H) *
        ∑ s ∈ S, W s * E L (-((j:ℤ)*s)) := by
  classical
  intro E
  have hl : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let t (s : ℤ) := 2*(Real.pi:ℂ)*Complex.I*((z-s:ℤ):ℂ)/(L:ℂ)
  have orth (s : ℤ) : ∑ j ∈ range L, Complex.exp (t s) ^ j =
      if hit s then (L:ℂ) else 0 := by
    have test : Complex.exp (t s) = 1 ↔ hit s := by
      rw [hh,Int.modEq_iff_dvd,Complex.exp_eq_one_iff]
      constructor
      · rintro ⟨n,hn⟩
        refine ⟨n,?_⟩
        have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        have hI := Complex.I_ne_zero
        apply Int.cast_injective (α := ℂ)
        push_cast
        unfold t at hn
        push_cast at hn
        field_simp at hn
        linear_combination hn
      · rintro ⟨n,hn⟩
        refine ⟨n,?_⟩
        unfold t
        rw [hn]
        push_cast
        field_simp
    split
    · rename_i h; simp [test.mpr h]
    · rename_i h
      have he : Complex.exp (t s) ^ L = 1 := by
        rw [← Complex.exp_nat_mul,Complex.exp_eq_one_iff]
        refine ⟨z-s,?_⟩
        unfold t
        field_simp
      exact (mul_eq_zero.mp ((geom_sum_mul (Complex.exp (t s)) L).trans
        (sub_eq_zero.mpr he))).resolve_right (sub_ne_zero.mpr (mt test.mp h))
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := range L),Finset.sum_filter]
  refine Finset.sum_congr rfl fun s hs => ?_
  calc
    _ = W s * ∑ j ∈ range L, Complex.exp (t s)^j := by
      rw [orth]; split <;> ring
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_left_comm (E _ _) (W s)]
      congr 1
      unfold E
      rw [← Complex.exp_nat_mul,← Complex.exp_add,← hz]
      congr 1
      unfold t
      push_cast
      field_simp
      ring
end Rg56



theorem Conjectures.Goldbach.RoughTwoAffineCongruencesAndTheirFourierPhase : (by
  classical
  exact
    ∀ (p r g u v : ℕ) (A B h : ℤ) (S : Finset ℤ) (W : ℤ → ℂ),
    0 < p → 0 < r → 0 < g → 0 < u → 0 < v →
    p.Coprime (g*u) → r.Coprime (g*v) → (u*r).Coprime (p*v) →
    (p:ℤ) * B - (r:ℤ) * A = (g:ℤ) * h →
    let L := g*u*v
    let c := Int.gcdA ((p*v : ℕ) : ℤ) ((u*r : ℕ) : ℤ)
    let H := B - ((g*v : ℕ) : ℤ) * h * c
    let hit := fun s : ℤ =>
      Int.ModEq ((g*u : ℕ) : ℤ) ((p:ℤ)*s) A ∧
      Int.ModEq ((g*v : ℕ) : ℤ) ((r:ℤ)*s) B
    let E := fun (q : ℕ) (a : ℤ) =>
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a:ℂ) / (q:ℂ))
    (∃ z : ℤ, (r:ℤ)*z = H ∧ (∀ s : ℤ, hit s ↔ Int.ModEq (L:ℤ) s z)) ∧
    (L:ℂ) * (∑ s ∈ S.filter hit, W s) =
      ∑ j ∈ Finset.range L, E (r*L) ((j:ℤ)*H) *
        ∑ s ∈ S, W s * E L (-((j:ℤ)*s))) := by
  classical
  intro p r g u v A B h S W hp hr hg hu hv hpu hrv hc he L c H hit E
  obtain ⟨z,hz,hmod⟩ := Rg56.crt p r g u v A B h hp hr hg hu hv hpu hrv hc he
  exact ⟨⟨z,hz,hmod⟩, Rg56.fourier r L hr (by unfold L; positivity) H z hit S W hz hmod⟩
