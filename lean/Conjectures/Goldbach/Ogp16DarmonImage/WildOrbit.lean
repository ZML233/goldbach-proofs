import Conjectures.Goldbach.Ogp16DarmonImage.WildCount

noncomputable section
namespace Large.Wild
open MulAction Finset
open scoped Classical

variable {Γ X : Type} [Group Γ] [Fintype Γ] [MulAction Γ X] {p : ℕ}

/-- Every nonidentity transformation has two fixed points with multiplicity. -/
def Balanced (Γ X : Type) [Group Γ] [MulAction Γ X] (p : ℕ) : Prop :=
  ∀ g : Γ, g ≠ 1 → weight p g * (fixedBy X g).ncard = 2

def ramified (Γ : Type) [Group Γ] [MulAction Γ X] (x : X) : Prop :=
  ∃ g : Γ, g ≠ 1 ∧ g • x = x

variable (bal : Balanced Γ X p)

omit [Fintype Γ] in
include bal in
private theorem finite_fix {g : Γ} (hg : g ≠ 1) : (fixedBy X g).Finite := by
  by_contra inf
  have := bal g hg
  rw [Set.Infinite.ncard inf, mul_zero] at this
  contradiction

include bal in
private theorem mass_upper (S : Set X) : mass Γ p S + 2 ≤ 2 * Nat.card Γ := by
  have eq : mass Γ p S ≤ ∑ _g ∈ univ.erase (1 : Γ), 2 := by
    refine sum_le_sum fun g hg => ?_
    have gn := (mem_erase.mp hg).1
    rw [← bal g gn]
    exact Nat.mul_le_mul_left _ (Set.ncard_le_ncard Set.inter_subset_right (finite_fix bal gn))
  simp only [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ] at eq
  rw [Nat.card_eq_fintype_card]
  have : 0 < Fintype.card Γ := Fintype.card_pos
  omega

include bal in
private theorem mass_union {S T : Set X} (hd : Disjoint S T) :
    mass Γ p (S ∪ T) = mass Γ p S + mass Γ p T := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl fun g hg => ?_
  have hf := finite_fix bal (mem_erase.mp hg).1
  rw [Set.union_inter_distrib_right, ← mul_add,
    Set.ncard_union_eq (hd.mono Set.inter_subset_left Set.inter_subset_left)
      (hf.inter_of_right _) (hf.inter_of_right _)]

include bal in
private theorem mass_all {S : Set X} (hS : ∀ x, ramified Γ x → x ∈ S) :
    mass Γ p S + 2 = 2 * Nat.card Γ := by
  have eq : mass Γ p S = ∑ _g ∈ univ.erase (1 : Γ), 2 := by
    refine sum_congr rfl fun g hg => ?_
    have gn := (mem_erase.mp hg).1
    have sub : fixedBy X g ⊆ S := fun x hx => hS x ⟨g, gn, hx⟩
    rw [Set.inter_eq_self_of_subset_right sub, bal g gn]
  rw [eq, sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ,
    Nat.card_eq_fintype_card]
  have : 0 < Fintype.card Γ := Fintype.card_pos
  omega

private theorem mass_lower {y : X} (hr : ramified Γ y) :
    Nat.card Γ ≤ 2 * mass Γ p (orbit Γ y) := by
  obtain ⟨g,gn,gy⟩ := hr
  have htwo : 2 ≤ Nat.card (stabilizer Γ y) := by
    have : Nontrivial (stabilizer Γ y) :=
      ⟨⟨⟨g,gy⟩, 1, fun he => gn (congrArg Subtype.val he)⟩⟩
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have ht := Nat.mul_le_mul_left (orbit Γ y).ncard htwo
  rw [orbit_stab] at ht
  have ho : (orbit Γ y).ncard ≤ (orbit Γ y).ncard * (wildSet p Γ y).ncard :=
    Nat.le_mul_of_pos_right _ ((Set.ncard_pos (Set.toFinite _)).mpr ⟨1, by simp [wildSet]⟩)
  have eq := orbit_mass Γ p y
  omega

omit [Fintype Γ] in
private theorem disj {x y : X} (h : y ∉ orbit Γ x) :
    Disjoint (orbit Γ x) (orbit Γ y) :=
  (orbit.eq_or_disjoint (G := Γ) x y).resolve_left fun he => h (orbit_eq_iff.mp he.symm)

include bal in
/-- There is one further orbit of points with a nonidentity stabilizer.
Its cardinality is determined by the orbit carrying the translations. -/
theorem second_orbit (x : X) (hl : 1 < (orbit Γ x).ncard) {q : ℕ}
    (hq : 5 < q) (hq' : (wildSet p Γ x).ncard = q) :
    ∃ d : ℕ, d + 2 * (orbit Γ x).ncard = (orbit Γ x).ncard * q + 2 ∧
      d ∣ Nat.card Γ := by
  let l := (orbit Γ x).ncard
  have a := orbit_mass Γ p x
  rw [hq'] at a
  have ln : l * q ≤ Nat.card Γ := by
    rw [← orbit_stab Γ x, ← hq']
    apply Nat.mul_le_mul_left
    exact Set.ncard_le_ncard (t := (stabilizer Γ x : Set Γ)) (fun u hu => hu.1)
  have hi : Nat.card Γ < mass Γ p (orbit Γ x) := by
    have := Nat.mul_lt_mul_of_pos_left (show 2 < q by omega) (show 0 < l by omega)
    unfold l at this
    omega
  obtain ⟨y, hy, hr⟩ : ∃ y, y ∉ orbit Γ x ∧ ramified Γ y := by
    by_contra h
    have eq := mass_all bal (S := orbit Γ x) fun y hr =>
      Classical.byContradiction fun hy => h ⟨y, hy, hr⟩
    unfold l at ln
    omega
  have hd := disj hy
  have all : ∀ z, ramified Γ z → z ∈ orbit Γ x ∪ orbit Γ y := by
    intro z hz
    by_contra h
    have hd' : Disjoint (orbit Γ x ∪ orbit Γ y) (orbit Γ z) :=
      Disjoint.union_left (disj fun he => h (.inl he)) (disj fun he => h (.inr he))
    have u := mass_upper bal ((orbit Γ x ∪ orbit Γ y) ∪ orbit Γ z)
    rw [mass_union bal hd', mass_union bal hd] at u
    have := mass_lower (p := p) hz
    have := mass_lower (p := p) hr
    omega
  have total := mass_all bal all
  rw [mass_union bal hd] at total
  have b := orbit_mass Γ p y
  have c : (wildSet p Γ y).ncard = 1 := by
    have hl' := (Set.ncard_pos (Set.toFinite _)).mpr (show (wildSet p Γ y).Nonempty from ⟨1, by simp [wildSet]⟩)
    by_contra hn
    have := Nat.mul_le_mul_left (orbit Γ y).ncard (show 2 ≤ (wildSet p Γ y).ncard by omega)
    omega
  rw [c, mul_one] at b
  exact ⟨(orbit Γ y).ncard, by omega, ⟨_, (orbit_stab Γ y).symm⟩⟩

include bal in
theorem count (x : X) (hl : 1 < (orbit Γ x).ncard) {q m : ℕ}
    (hq : 5 < q) (hq' : (wildSet p Γ x).ncard = q)
    (stab : Nat.card (stabilizer Γ x) = q * m) (hm : m < q)
    (hd : q ∣ (orbit Γ x).ncard - 1) :
    (orbit Γ x).ncard = q + 1 ∧ q ≤ 2*m+1 := by
  have pos : 1 ≤ m := Nat.pos_of_mul_pos_left (stab ▸ Nat.card_pos : 0 < q * m)
  obtain ⟨d, deg, dvd⟩ := second_orbit bal x hl hq hq'
  rw [← orbit_stab Γ x, stab] at dvd
  exact arithmetic hq pos hm hl hd deg dvd

end Large.Wild
end
