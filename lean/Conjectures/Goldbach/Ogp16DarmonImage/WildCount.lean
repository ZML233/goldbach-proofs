import Mathlib

/-!
Weighted fixed point counts for a finite action on a possibly infinite set.
The projective orbit viewpoint follows Dickson, Linear Groups, §260.
See also Luke Sernau, Lib.Group.Dickson (abc-lean), on the prime-to-p case.
Here an element with a unique fixed point is counted with weight two.
-/

noncomputable section
namespace Large.Wild
open MulAction Finset
open scoped Classical

theorem arithmetic {q m l d : ℕ} (hq : 5 < q) (hm : 1 ≤ m) (hmq : m < q)
    (hl : 1 < l) (hd : q ∣ l - 1) (deg : d + 2 * l = l * q + 2)
    (dvd : d ∣ l * (q * m)) : l = q + 1 ∧ q ≤ 2 * m + 1 := by
  have bnd := Nat.mul_le_mul_left l (show 2 ≤ q by omega)
  have hq2 : l * (q - 2) = l * q - l * 2 := Nat.mul_sub ..
  have e : d = l * (q - 2) + 2 := by omega
  have hd2 : d ∣ 2 * (q * m) := by
    have eq : d * (q * m) = l * (q * m) * (q - 2) + 2 * (q * m) := by
      conv_lhs => rw [e]
      ring
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left dvd (q-2))).mpr
      (eq ▸ dvd_mul_right d (q * m))
  have le := Nat.le_of_dvd (by positivity : 0 < 2 * (q * m)) hd2
  obtain ⟨t,ht⟩ := hd
  have hlt : l = q * t + 1 := by omega
  have upper : t ≤ 2 := by
    by_contra! hi
    have lge : 3 * q + 1 ≤ l := by nlinarith
    have L := Nat.mul_le_mul_right (q-2) lge
    rw [Nat.mul_sub] at L
    nlinarith [Nat.mul_le_mul_left q (show m+1 ≤ q by omega),
      Nat.sub_add_cancel (show 2 ≤ q by omega)]
  have tt : t = 1 ∨ t = 2 := by
    have : t ≠ 0 := by rintro rfl; simp at hlt; omega
    omega
  rcases tt with rfl | rfl
  · simp at hlt
    refine ⟨hlt, ?_⟩
    by_contra! h
    nlinarith [Nat.mul_lt_mul_of_pos_left h (by omega : 0 < q)]
  · have D : d = q * (2*q-3) := by
      rw [Nat.mul_sub]
      have qp : 3 ≤ 2*q := by omega
      have ql := Nat.mul_le_mul_left q qp
      nlinarith [Nat.sub_add_cancel ql]
    have divides : 2*q-3 ∣ 2*m := by
      rw [D, mul_left_comm] at hd2
      exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < q) hd2
    have := Nat.eq_of_dvd_of_lt_two_mul (by omega : 2*m ≠ 0) divides (by omega)
    omega

variable {Γ X : Type} [Group Γ] [MulAction Γ X] (p : ℕ)

def wildSet (Γ : Type) [Group Γ] [MulAction Γ X] (x : X) : Set Γ :=
  {g | g • x = x ∧ g^p = 1}

def weight (g : Γ) : ℕ := if g^p = 1 then 2 else 1

variable (Γ) [Fintype Γ]

def mass (S : Set X) : ℕ :=
  ∑ g ∈ univ.erase (1 : Γ), weight p g * (S ∩ fixedBy X g).ncard

omit [Fintype Γ] in
theorem orbit_stab (x : X) : (orbit Γ x).ncard * Nat.card (stabilizer Γ x) = Nat.card Γ := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_prod]
  exact Nat.card_congr (orbitProdStabilizerEquivGroup Γ x)

private theorem orbit_incidence (x : X) (P : Γ → Prop)
    (conj : ∀ g u : Γ, P (MulAut.conj g u) ↔ P u) :
    (∑ g : Γ, if P g then (orbit Γ x ∩ fixedBy X g).ncard else 0) =
      (orbit Γ x).ncard * {u : Γ | u • x = x ∧ P u}.ncard := by
  have hx : (orbit Γ x).Finite := Set.finite_range _
  let s := hx.toFinset
  have point (y : X) (hy : y ∈ s) :
      (∑ g : Γ, if g • y = y ∧ P g then 1 else 0) = {u : Γ | u • x = x ∧ P u}.ncard := by
    obtain ⟨v, rfl⟩ := mem_orbit_iff.mp (hx.mem_toFinset.mp hy)
    rw [← Equiv.sum_comp (MulAut.conj v).toEquiv]
    have h (g : Γ) : (MulAut.conj v g) • v • x = v • x ↔ g • x = x := by
      simp [MulAut.conj_apply, mul_smul]
    simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, conj, h, Finset.sum_boole]
    rw [Set.ncard_eq_toFinset_card']
    apply congrArg Finset.card
    ext u
    simp
  have row (g : Γ) :
      (if P g then (orbit Γ x ∩ fixedBy X g).ncard else 0) =
        ∑ y ∈ s, if g • y = y ∧ P g then 1 else 0 := by
    by_cases hg : P g
    · simp only [hg, ite_true, and_true, Finset.sum_boole]
      rw [Set.ncard_eq_toFinset_card _ (hx.inter_of_left _)]
      congr 1
      ext y
      simp [s, mem_fixedBy]
    · simp [hg]
  simp_rw [row]
  rw [Finset.sum_comm, Finset.sum_congr rfl point, Finset.sum_const, smul_eq_mul]
  exact congrArg (· * _) (Set.ncard_eq_toFinset_card _ hx).symm

theorem orbit_mass (x : X) :
    mass Γ p (orbit Γ x) + 2 * (orbit Γ x).ncard =
      Nat.card Γ + (orbit Γ x).ncard * (wildSet p Γ x).ncard := by
  have a : (∑ g : Γ, (orbit Γ x ∩ fixedBy X g).ncard) = Nat.card Γ := by
    have eq := orbit_incidence Γ x (fun _ => True) (fun _ _ => Iff.rfl)
    simp only [ite_true, and_true] at eq
    exact eq.trans (orbit_stab Γ x)
  have b := orbit_incidence Γ x (fun g => g^p = 1)
    (fun g u => by rw [← map_pow, map_eq_one_iff _ (MulAut.conj g).injective])
  have e (g : Γ) : weight p g * (orbit Γ x ∩ fixedBy X g).ncard =
      (orbit Γ x ∩ fixedBy X g).ncard + (if g^p = 1 then (orbit Γ x ∩ fixedBy X g).ncard else 0) := by
    unfold weight
    split <;> omega
  have total := Finset.sum_erase_add _ (fun g : Γ => weight p g *
    (orbit Γ x ∩ fixedBy X g).ncard) (mem_univ 1)
  change mass Γ p (orbit Γ x) + _ = _ at total
  rw [fixedBy_one_eq_univ, Set.inter_univ, show weight p (1 : Γ) = 2 by simp [weight]] at total
  simp_rw [e] at total
  rw [Finset.sum_add_distrib, a, b] at total
  exact total

end Large.Wild
end
