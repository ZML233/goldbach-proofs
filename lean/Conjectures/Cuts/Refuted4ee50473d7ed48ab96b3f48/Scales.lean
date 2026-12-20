import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.GeometryBase

/-!
A single top coordinate supplies all the prime windows. Going down one
level takes the floor of half the current coordinate. The rounding error
in the upward direction is therefore at most one.
-/

namespace Drift.Geom
open Finset Filter

namespace Scales

variable {t j M L T W : ℕ} {d : ℤ}

theorem costs (ht : 1000 ≤ t) : 2^20*(64*t^2+1) ≤ t^5 := by
  have h1 : 1 ≤ t^2 := (Nat.pow_le_pow_left ht 2).trans' (by decide)
  have h3 : 2^20*65 ≤ t^3 := (Nat.pow_le_pow_left ht 3).trans' (by decide)
  calc
    _ ≤ 2^20*(65*t^2) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ t^5 := by
      rw [← Nat.mul_assoc, show t^5 = t^3*t^2 by rw [← pow_add]]
      exact Nat.mul_le_mul_right _ h3

theorem count (W j : ℕ) : (shifts W j).card ≤ 147 := by
  unfold shifts
  apply (card_biUnion_le_card_mul _ _ 7 ?_).trans
  · rw [Int.card_Icc]
    decide
  · intro s _
    apply card_image_le.trans
    rw [Int.card_Icc]
    decide

theorem spread (hj : j ≤ L) (hd : d ∈ shifts W j) : d.natAbs ≤ 13*(2^L*W) := by
  obtain ⟨s,hs,h⟩ := mem_biUnion.mp hd
  obtain ⟨q,hq,rfl⟩ := mem_image.mp h
  have hs' : s.natAbs ≤ 10 := by rw [mem_Icc] at hs; omega
  have hq' : q.natAbs ≤ 3 := by rw [mem_Icc] at hq; omega
  apply (Int.natAbs_add_le _ _).trans
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
    show (2:ℤ).natAbs = 2 by decide]
  have h : 2^j*s.natAbs + q.natAbs ≤ 13*2^L := by
    have h1 := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hj) hs'
    have h2 : 0 < 2^L := Nat.pow_pos (by decide)
    omega
  rw [← Nat.add_mul, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h

theorem levels (j : ℕ) (ht : T ∈ Ico (M*2^L) (2*M*2^L)) :
    M ≤ T / 2^(L-j) ∧ T / 2^(L-j) < 2*(M*2^L) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp ht
  refine ⟨(Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr ?_,
    (Nat.div_le_self _ _).trans_lt (by rwa [← Nat.mul_assoc])⟩
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))).trans hl

theorem double (T : ℕ) (hj : j < L) :
    2*(T / 2^(L-j)) ≤ T / 2^(L-(j+1)) ∧
      T / 2^(L-(j+1)) ≤ 2*(T / 2^(L-j))+1 := by
  have hd : T / 2^(L-j) = T / 2^(L-(j+1)) / 2 := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ, show (L-(j+1)).succ = L-j by omega]
  rw [hd]
  omega

theorem powers {a : ℕ} (ha : 100*t ≤ a) (ha' : 10 ≤ a)
    (hM : M = 2^(256*a)) (hL : L = 64*a) (hW : W = 2^a) :
    100 ≤ W ∧ t^100 ≤ W ∧ 10000*(2^L*W) ≤ M ∧
    100*(M*2^L) ≤ 2^(400*a) ∧ 2*2^(400*a) ≤ M^2 := by
  subst M L W
  refine ⟨le_trans (show 100 ≤ 2^10 by decide)
    (Nat.pow_le_pow_right (by decide) ha'), ?_, ?_, ?_, ?_⟩
  · apply (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans
    rw [← Nat.pow_mul, Nat.mul_comm]
    exact Nat.pow_le_pow_right (by decide) ha
  · apply (Nat.mul_le_mul_right _ (show 10000 ≤ 2^14 by decide)).trans
    rw [← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · apply (Nat.mul_le_mul_right _ (show 100 ≤ 2^7 by decide)).trans
    rw [← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [← Nat.pow_succ', ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end Scales

theorem scales : ∀ᶠ t : ℕ in Filter.atTop,
    Windows.Family (2^(256*t^2)) (64*t^2) (2^(t^2)) (2^(t^2/16)) (2^(t^2-t^2/8)) →
    ∃ X C, Scale t X C := by
  refine (eventually_ge_atTop 1000).mono ?_
  intro t ht hF
  let W := 2^(t^2)
  let M := 2^(256*t^2)
  let L := 64*t^2
  have ha : 100*t ≤ t^2 := by rw [sq]; exact Nat.mul_le_mul_right t (by omega)
  have hL : 100 ≤ L := by unfold L; omega
  obtain ⟨hw,htw,hsmall,hbig,hbig'⟩ := Scales.powers ha (by omega)
    (show M = _ by rfl) (show L = _ by rfl) (show W = _ by rfl)
  have hwM : 10000*W ≤ M :=
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left W (Nat.pow_pos (by decide)))).trans hsmall
  have hm : M ≤ M*2^L := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have hs (j) (hj : j ≤ L) (d) (hd : d ∈ shifts W j) : 100*d.natAbs ≤ M := by
    have := Scales.spread hj hd
    omega
  obtain ⟨T,hT,hAP⟩ := hF (shifts W) (by
    intro j hj
    exact ⟨(Scales.count _ _).trans ((Nat.pow_le_pow_left hL 2).trans' (by decide)),
      fun d hd => by have := hs j hj d hd; omega⟩)
  let X := M^2 / 2
  let C := fun j => T / 2^(L-j)
  have hc (j : ℕ) : M ≤ C j ∧ C j < 2*(M*2^L) := Scales.levels j hT
  refine ⟨(X:ℤ),fun j => (C j : ℤ),ht,hw,by omega,Scales.costs ht,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast hwM
  · have h : 10*M ≤ X := by unfold X; omega
    exact_mod_cast h
  · have h : 2*X ≤ M^2 := by unfold X; omega
    exact_mod_cast h
  · intro j _
    exact_mod_cast (hc j).1
  · intro j _
    have := (hc j).2
    have h : 10*C j ≤ X := by unfold X; omega
    exact_mod_cast h
  · intro j hj
    exact_mod_cast Scales.double T (show j < L from hj)
  · intro j hj d hd
    rw [← Int.natCast_natAbs]
    exact_mod_cast hs j hj d hd
  · intro j hj d hd
    have h := hs j hj d hd
    have := hc j
    change t^100 < ((C j : ℤ)+d).toNat ∧ M/2 ≤ ((C j : ℤ)+d).toNat ∧
      ((C j : ℤ)+d).toNat+W ≤ M^2 ∧ ((C j : ℤ)+d).toNat ≤ 2^(400*t^2) ∧ _
    exact ⟨by omega,by omega,by omega,by omega,hAP j hj d hd⟩

end Drift.Geom
