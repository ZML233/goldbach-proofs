import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterInstances

/-!
For odd tournaments, the root count is a power of four. We bound
its fair moments using symmetric translations and compare probabilities
by interpolation. The final analytic premise is supplied in the entry.
-/

-- Base
noncomputable section
namespace BY
open scoped Classical
abbrev Edge := ℕ → ℕ → ℕ
def rows (n : ℕ) := (Finset.range n).filter fun q =>
  n < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (n-q) ∧ Odd (n-q)
def a (i j : ℕ) := if ∃ x : ℕ, x < j ∧ (x*x) % j = i % j then (0:ℕ) else 1
def mul (S : Finset ℕ) (e : Edge) (V : Finset ℕ) :=
  S.filter fun i =>
    Odd (∑ j ∈ S.erase i, e i j * (if (i ∈ V ↔ j ∈ V) then 0 else 1))
def roots (S : Finset ℕ) (e : Edge) :=
  S.powerset.filter fun V => ∀ i ∈ S,
    ¬ Odd ((if i ∈ mul S e (mul S e V) then 1 else 0) +
      (if i ∈ mul S e V then 1 else 0) + (if i ∈ V then 1 else 0) : ℕ)
def pass (S : Finset ℕ) (e : Edge) :=
  ∀ V ∈ S.powerset, V.Nonempty → ∃ i ∈ S,
    Odd ((if i ∈ mul S e (mul S e V) then 1 else 0) +
      (if i ∈ mul S e V then 1 else 0) + (if i ∈ V then 1 else 0) : ℕ)
def weight (S : Finset ℕ) (e : Edge) : ℝ := (roots S e).card
def tour (S : Finset ℕ) := ((S ×ˢ S).filter fun ij => ij.1 < ij.2).powerset
def orient (U : Finset (ℕ × ℕ)) (i j : ℕ) :=
  if i < j then (if (i,j) ∈ U then (1:ℕ) else 0) else (if (j,i) ∈ U then 0 else 1)
def fair (S : Finset ℕ) :=
  (((tour S).filter fun U => pass S (orient U)).card:ℝ)/(tour S).card
def Q (n : ℕ) := (rows n).filter fun q => q % 8 = 3
def F (n k : ℕ) := (Q n).powersetCard k
def arAvg (n k : ℕ) (f : ℝ → ℝ) :=
  (∑ S ∈ F n k, f (weight S a)) / ((F n k).card:ℝ)
def fairAvg (n k : ℕ) (f : ℝ → ℝ) :=
  (∑ S ∈ F n k, (∑ U ∈ tour S, f (weight S (orient U))) / ((tour S).card:ℝ)) /
    ((F n k).card:ℝ)
def valid (c η : ℝ) (n k : ℕ) :=
  Even n ∧ Odd k ∧ (k:ℝ) ≤ (n:ℝ)^(1/2-η) ∧
  c*n ≤ ((Q n).card:ℝ)*(Real.log n)^2 ∧ k ≤ (Q n).card
def MomentComparison : Prop :=
  ∀ c η : ℝ, 0 < c → 0 < η → η < 1/2 → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
  ∃ N K : ℕ, ∀ n k : ℕ, N ≤ n → K ≤ k → valid c η n k →
    |arAvg n k (fun x => x^r) - fairAvg n k (fun x => x^r)| < ε
def FairGrowth : Prop :=
  ∀ r : ℕ, ∀ S : Finset ℕ, Odd S.card →
   (∑ U ∈ tour S, (weight S (orient U))^r) / ((tour S).card:ℝ) ≤ 8*(2:ℝ)^(r*r)
def Goal : Prop :=
  ∀ c η ε : ℝ, 0 < c → 0 < η → η < 1/2 → 0 < ε →
  ∃ N K : ℕ, 3 ≤ N ∧ ∀ n k : ℕ, N ≤ n → K ≤ k → valid c η n k →
    |(((F n k).filter fun S => pass S a).card:ℝ) - ∑ S ∈ F n k, fair S| < ε*(F n k).card
def test (x : ℝ) : ℝ := if x = 1 then 1 else 0
def interp (r : ℕ) : Polynomial ℝ :=
  ∏ j ∈ Finset.Icc 1 r, Polynomial.C (1/((4:ℝ)^j-1)) *
    (Polynomial.C ((4:ℝ)^j) - Polynomial.X)
end BY
end

-- Matrix
noncomputable section
namespace BY
open scoped Classical

abbrev Vec (S : Finset ℕ) := ↥S → ZMod 2

/-- The diagonal correction is included in each summand. In characteristic two
the term with j = i vanishes independently of the value assigned to e i i. -/
def lap (S : Finset ℕ) (e : Edge) : Module.End (ZMod 2) (Vec S) where
  toFun x i := ∑ j : S, (e i j : ZMod 2) * (x i + x j)
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem lap_apply (S : Finset ℕ) (e : Edge) (x : Vec S) (i : S) :
    lap S e x i = ∑ j : S, (e i j : ZMod 2) * (x i + x j) := rfl

def ind (S V : Finset ℕ) : Vec S :=
  fun i => if i.val ∈ V then 1 else 0

def ones (S : Finset ℕ) (x : Vec S) :=
  S.filter fun i => ∃ hi : i ∈ S, x ⟨i,hi⟩ = 1

private lemma odd_bit (n : ℕ) :
    (if Odd n then (1:ZMod 2) else 0) = (n:ZMod 2) := by
  by_cases h : Odd n
  · rw [ite_eq_left h]
    apply ZMod.val_injective 2
    rw [ZMod.val_one, ZMod.val_natCast, Nat.odd_iff.mp h]
  rw [ite_eq_right h]
  exact ((ZMod.natCast_eq_zero_iff n 2).mpr
    (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp h))).symm

private lemma edge_bit (V : Finset ℕ) (i j : ℕ) :
    ((if (i ∈ V ↔ j ∈ V) then 0 else 1 : ℕ):ZMod 2) =
    (if i ∈ V then (1:ZMod 2) else 0) + (if j ∈ V then 1 else 0) := by
  have h : (1:ZMod 2)+1 = 0 := by decide
  by_cases hi : i ∈ V <;> by_cases hj : j ∈ V <;> simp [hi,hj,h]

theorem lap_ind (S : Finset ℕ) (e : Edge) (V : Finset ℕ) :
    lap S e (ind S V) = ind S (mul S e V) := by
  funext i
  rw [lap_apply]
  simp only [ind, mul, Finset.mem_filter, i.property, true_and]
  rw [odd_bit, Finset.sum_erase _ (by simp)]
  rw [Finset.sum_subtype S (p := fun j => j ∈ S) (fun _ => Iff.rfl), Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Nat.cast_mul, edge_bit]

theorem mem_roots_iff {S V : Finset ℕ} (e : Edge) (hv : V ⊆ S) :
    V ∈ roots S e ↔ ((lap S e)^2 + lap S e + 1 : Module.End (ZMod 2) (Vec S)) (ind S V) = 0 := by
  rw [roots, Finset.mem_filter, and_iff_right (Finset.mem_powerset.mpr hv),
    LinearMap.add_apply, LinearMap.add_apply, sq, mul_apply_eq_comp,
    lap_ind, lap_ind, one_apply_eq_self, funext_iff]
  simp only [Nat.not_odd_iff_even, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff,
    Nat.cast_add, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, Pi.add_apply, Pi.zero_apply, ind]
  exact ⟨fun h i => h i i.property, fun h i hi => h ⟨i,hi⟩⟩

theorem ind_ones (S : Finset ℕ) (x : Vec S) : ind S (ones S x) = x := by
  funext i
  have he : i.val ∈ ones S x ↔ x i = 1 := by
    rw [ones, Finset.mem_filter, and_iff_right i.property]
    exact ⟨fun ⟨_,h⟩ => h, fun h => ⟨i.property,h⟩⟩
  simp only [ind, he]
  have hbit : ∀ z : ZMod 2, (if z = 1 then 1 else 0) = z := by decide
  exact hbit _

theorem ones_ind {S V : Finset ℕ} (hV : V ⊆ S) : ones S (ind S V) = V := by
  ext i
  rw [ones, Finset.mem_filter]
  constructor
  · rintro ⟨_,hi,h⟩
    by_contra hn
    simp [ind, hn] at h
  · exact fun h => ⟨hV h,hV h,by simp [ind,h]⟩

def rootEquiv (S : Finset ℕ) (e : Edge) :
    ↥(roots S e) ≃ ↥(LinearMap.ker ((lap S e)^2 + lap S e + 1)) where
  toFun V := ⟨ind S V.val, LinearMap.mem_ker.mpr
    ((mem_roots_iff e (Finset.mem_powerset.mp (Finset.mem_filter.mp V.property).1)).mp V.property)⟩
  invFun x := ⟨ones S x.val, (mem_roots_iff (V := ones S x.val) e (Finset.filter_subset _ _)).mpr
    (by rw [ind_ones]; exact LinearMap.mem_ker.mp x.property)⟩
  left_inv V := Subtype.ext (ones_ind (Finset.mem_powerset.mp (Finset.mem_filter.mp V.property).1))
  right_inv x := Subtype.ext (ind_ones S x.val)

theorem roots_card (S : Finset ℕ) (e : Edge) :
    (roots S e).card = Nat.card (LinearMap.ker ((lap S e)^2 + lap S e + 1)) := by
  rw [← Nat.card_congr (rootEquiv S e), Nat.card_eq_fintype_card, Fintype.card_coe]

theorem weight_eq (S : Finset ℕ) (e : Edge) :
    weight S e = (Nat.card (LinearMap.ker ((lap S e)^2 + lap S e + 1)) : ℝ) := by
  rw [weight, roots_card]

theorem weight_card (S : Finset ℕ) (e : Edge) :
    ∃ L : Module.End (ZMod 2) (S → ZMod 2), weight S e = (Nat.card (LinearMap.ker (L^2 + L + 1)) : ℝ) :=
  ⟨lap S e, weight_eq S e⟩

end BY
end

-- Fam
noncomputable section
namespace BY
open scoped Classical
abbrev Bit := ZMod 2
abbrev Team := Finset (ℕ × ℕ)
abbrev Table (S : Finset ℕ) (t : ℕ) := Fin t → Vec S
variable {S : Finset ℕ} {t : ℕ}

def L (S : Finset ℕ) (U : Team) := lap S (orient U)
def root (S : Finset ℕ) (U : Team) (x : Vec S) : Prop :=
  L S U (L S U x) = x + L S U x
def evenVec (S : Finset ℕ) :=
  (Finset.univ : Finset (Vec S)).filter fun x => ∑ i, x i = 0
def fam (S : Finset ℕ) (X Y : Table S t) :=
  (tour S).filter fun U => ∀ i, L S U (X i) = Y i ∧ L S U (Y i) = X i + Y i
def history (S : Finset ℕ) (X Y : Table S t) : Submodule Bit (Vec S) :=
  Submodule.span Bit (insert 1 (Set.range X ∪ Set.range Y))
def domain (S : Finset ℕ) (X Y : Table S t) (x : Vec S) :=
  history S X Y ⊔ Submodule.span Bit {x}
def pair (S : Finset ℕ) (x y : Vec S) : Bit := ∑ i : S, x i * y i
def orth (S : Finset ℕ) (D : Submodule Bit (Vec S)) : Submodule Bit (Vec S) := {
  carrier := {z | ∀ x ∈ D, pair S z x = 0}, add_mem' := by
    intro z w hz hw x hx
    simpa only [pair, Pi.add_apply, add_mul, Finset.sum_add_distrib] using
      (show pair S z x + pair S w x = 0 by rw [hz x hx,hw x hx,add_zero])
  zero_mem' := by simp [pair]
  smul_mem' := by
    intro c z hz x hx
    simp only [pair, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [show (∑ i, z i * x i) = 0 from hz x hx,mul_zero]
}
def cost (r : ℕ) : ℝ := (3/2:ℝ)^r * (2:ℝ)^(r*r)
def Modest : Prop :=
  ∀ r : ℕ, ∀ S : Finset ℕ, Odd S.card →
   (∑ U ∈ tour S, (weight S (orient U))^r) / ((tour S).card:ℝ) ≤ cost r
end BY
end

-- Walsh
noncomputable section
namespace BY
open scoped Classical symmDiff

def ch (b : Bit) : ℝ := if b = 0 then 1 else -1

theorem ch_add (a b : Bit) : ch (a+b) = ch a * ch b := by
  have hb (x : Bit) : x = 0 ∨ x = 1 := by revert x; decide
  have h : (1:Bit) + 1 = 0 := by decide
  rcases hb a with rfl|rfl <;> rcases hb b with rfl|rfl <;> norm_num [ch,h]
  decide

abbrev Quad (S : Finset ℕ) (r : ℕ) := (Table S r × Table S r) × (Table S r × Table S r)
def phase {S : Finset ℕ} {r : ℕ} (Z : Quad S r) (e : Edge) : Bit :=
  ∑ j : Fin r,
   (pair S (Z.2.1 j) (lap S e (Z.1.1 j) + Z.1.2 j) +
   pair S (Z.2.2 j) (lap S e (Z.1.2 j) + Z.1.1 j + Z.1.2 j))
def link {S : Finset ℕ} {r : ℕ} (Z : Quad S r) (i j : S) : Bit :=
  ∑ t : Fin r, ((Z.2.1 t i + Z.2.1 t j) * (Z.1.1 t i + Z.1.1 t j) +
    (Z.2.2 t i + Z.2.2 t j) * (Z.1.2 t i + Z.1.2 t j))
def coupled {S : Finset ℕ} {r : ℕ} (Z : Quad S r) : Prop :=
  ∃ i j : S, i.val < j.val ∧ link Z i j ≠ 0
def vertices (S : Finset ℕ) := (S ×ˢ S).filter fun ij => ij.1 < ij.2
def residual (S : Finset ℕ) (r : ℕ) :=
  ∑ Z : Quad S r, if coupled Z then ch (phase Z a) else 0
def Oscillation : Prop :=
  ∀ c η : ℝ, 0 < c → 0 < η → η < 1/2 → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
  ∃ N K : ℕ, ∀ n k : ℕ, N ≤ n → K ≤ k → valid c η n k →
    |∑ S ∈ F n k, residual S r| < ε * (F n k).card * (4:ℝ)^(k*r)
end BY
end

-- Parity
noncomputable section
namespace BY
open scoped Classical

theorem lap_one (S : Finset ℕ) (U : Team) : L S U 1 = 0 := by
  funext i
  have h : (1:Bit) + 1 = 0 := by decide
  simp [L, lap_apply, h]

theorem orient_pair (U : Team) (i j : ℕ) :
    (orient U i j : Bit) + orient U j i = if i = j then 0 else 1 := by
  have h : (1:Bit) + 1 = 0 := by decide
  rcases lt_trichotomy i j with hl | rfl | hl
  · by_cases he : (i,j) ∈ U <;> simp [orient, hl, hl.not_gt, hl.ne, he]
  · by_cases he : (i,i) ∈ U <;> simp [orient, he, h]
  · by_cases he : (j,i) ∈ U <;> simp [orient, hl, hl.not_gt, hl.ne', he]

private lemma odd_cast_bit {n : ℕ} (hn : Odd n) : (n:Bit) = 1 := by
  apply ZMod.val_injective 2
  rw [ZMod.val_natCast, ZMod.val_one, Nat.odd_iff.mp hn]

private lemma parity_column {S : Finset ℕ} (hs : Odd S.card) (U : Team) (i : S) :
    (∑ j : S, ((orient U i j : Bit) + orient U j i)) = 0 := by
  calc
    _ = ∑ j : S, ((1:Bit) - if j = i then 1 else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [orient_pair]
      by_cases he : j = i
      · subst j
        simp
      have hne : i.val ≠ j.val := fun h => he (Subtype.ext h.symm)
      rw [ite_eq_right hne, ite_eq_right he, sub_zero]
    _ = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_univ, Fintype.card_coe, odd_cast_bit hs]
      simp

theorem sum_lap {S : Finset ℕ} (hs : Odd S.card) (U : Team) (x : Vec S) :
    (∑ i : S, L S U x i) = 0 := by
  simp only [L, lap_apply, mul_add, Finset.sum_add_distrib]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  simp_rw [← add_mul, ← Finset.sum_mul, parity_column hs, zero_mul]

theorem root_even {S : Finset ℕ} (hs : Odd S.card) {U : Team}
    (_hu : U ∈ tour S) {x : Vec S} (hx : root S U x) : x ∈ evenVec S := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have h := sum_lap hs U (L S U x)
  unfold root at hx
  rw [hx] at h
  simpa only [Pi.add_apply, Finset.sum_add_distrib, sum_lap hs, add_zero] using h

end BY
end

-- EvenCard
noncomputable section
namespace BY
open scoped Classical

/-- Translation by the all-ones vector interchanges the two parity classes. -/
private theorem half_even {S : Finset ℕ} (hs : Odd S.card) (D : Finset (Vec S))
    (hd : ∀ x ∈ D, x+1 ∈ D) :
    2 * (D.filter fun x => ∑ i, x i = 0).card = D.card := by
  have ho : (S.card:Bit) = 1 := by
    apply ZMod.val_injective 2
    rw [ZMod.val_natCast, ZMod.val_one, Nat.odd_iff.mp hs]
  have ht (x : Vec S) : (∑ i, (x+1) i) = (∑ i, x i) + 1 := by
    rw [show (∑ i, (x+1) i) = ∑ i, (x i + 1) by rfl, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_coe, ho]
  have hi (x : Vec S) : x + 1 + 1 = x := by
    funext i
    rw [Pi.add_apply, Pi.add_apply, Pi.one_apply, add_assoc,
      show (1:Bit)+1 = 0 by decide, add_zero]
  have he : (D.filter fun x => ∑ i, x i = 0).card =
      (D.filter fun x => ¬ (∑ i, x i) = 0).card := by
    refine Finset.card_bij' (fun x _ => x+1) (fun x _ => x+1) ?_ ?_
      (fun x _ => hi x) (fun x _ => hi x)
    · intro x hx
      obtain ⟨hD,hx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hd x hD, by rw [ht, hx, zero_add]; exact one_ne_zero⟩
    · intro x hx
      obtain ⟨hD,hx⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hd x hD, ?_⟩
      rw [ht]
      exact (show ∀ z : Bit, z ≠ 0 → z + 1 = 0 by decide) _ hx
  rw [two_mul]
  exact (congrArg ((D.filter fun x => ∑ i, x i = 0).card + ·) he).trans
    (Finset.card_filter_add_card_filter_not _)

theorem even_card {S : Finset ℕ} (hs : Odd S.card) : 2*(evenVec S).card = 2^S.card := by
  rw [evenVec, half_even hs _ (fun _ _ => Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fun, Fintype.card_coe, ZMod.card]

private theorem history_rank (S : Finset ℕ) {t : ℕ} (X Y : Table S t) :
    Module.finrank Bit (history S X Y) ≤ 2*t+1 := by
  have hr (Z : Table S t) : (Set.range Z).ncard ≤ t := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le (Set.finite_univ)).trans (by simp)
  rw [history]
  refine (finrank_span_le_ncard _ (Set.toFinite _)).trans ?_
  rw [two_mul]
  exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
    ((Set.ncard_union_le _ _).trans (add_le_add (hr X) (hr Y))) _)

theorem hist_even (S : Finset ℕ) {t : ℕ} (X Y : Table S t) (hs : Odd S.card) :
    ((evenVec S).filter fun x => x ∈ history S X Y).card ≤ 4^t := by
  let D := history S X Y
  have hd : (1:Vec S) ∈ D := Submodule.subset_span (Set.mem_insert _ _)
  have hc : ∀ x ∈ Finset.univ.filter (fun x => x ∈ D), x+1 ∈
      Finset.univ.filter (fun x => x ∈ D) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.add_mem (Finset.mem_filter.mp hx).2 hd⟩
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℕ) by decide)
  rw [evenVec, Finset.filter_comm, half_even hs _ hc,
    ← Fintype.card_subtype (fun x => x ∈ D)]
  change Fintype.card D ≤ 2 * 4^t
  rw [Module.card_eq_pow_finrank (K := Bit), ZMod.card, show (4:ℕ) = 2^2 by decide,
    ← pow_mul, ← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (history_rank S X Y)

end BY
end

-- Span
noncomputable section
namespace BY
open scoped Classical

variable {S : Finset ℕ} {t : ℕ} {X Y : Table S t} {U : Team} {x : Vec S}

/-- The previously exposed pairs and the constant vector span an invariant subspace. -/
private theorem history_stable (hu : U ∈ fam S X Y) :
    history S X Y ≤ (history S X Y).comap (L S U) := by
  have h := (Finset.mem_filter.mp hu).2
  have hx (i : Fin t) : X i ∈ history S X Y :=
    Submodule.subset_span (Set.mem_insert_iff.mpr (.inr (.inl (Set.mem_range_self i))))
  have hy (i : Fin t) : Y i ∈ history S X Y :=
    Submodule.subset_span (Set.mem_insert_iff.mpr (.inr (.inr (Set.mem_range_self i))))
  apply Submodule.span_le.mpr
  intro z hz
  change L S U z ∈ history S X Y
  rcases Set.mem_insert_iff.mp hz with rfl | (⟨i,rfl⟩ | ⟨i,rfl⟩)
  · rw [lap_one]
    exact Submodule.zero_mem _
  · rw [(h i).1]
    exact hy i
  · rw [(h i).2]
    exact Submodule.add_mem _ (hx i) (hy i)

theorem outside (hu : U ∈ fam S X Y) (hx : x ∉ history S X Y)
    (hr : root S U x) : L S U x ∉ domain S X Y x := by
  intro hm
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp hm
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hb
  have hw : L S U a ∈ history S X Y := history_stable hu ha
  unfold root at hr
  rcases (show ∀ d : Bit, d = 0 ∨ d = 1 by decide) c with rfl | rfl
  · rw [zero_smul, add_zero] at he
    rw [he, hr] at hw
    rw [he] at ha
    apply hx
    simpa only [add_sub_cancel_right] using (history S X Y).sub_mem hw ha
  · rw [one_smul] at he
    have h := congrArg (L S U) he
    rw [map_add, hr] at h
    exact hx ((add_right_cancel h) ▸ hw)

end BY
end

-- Shift
noncomputable section
namespace BY
open scoped Classical

private def shiftOuter {S : Finset ℕ} (v w : Vec S) : Module.End Bit (Vec S) where
  toFun x := pair S v x • w
  map_add' x y := by
    simp only [pair, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_smul]
  map_smul' c x := by
    rw [RingHom.id_apply, smul_smul]
    have he : pair S v (c • x) = c * pair S v x := by
      simp only [pair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [he]

private theorem shift_single {S : Finset ℕ} (v : Vec S) (i : S) :
    pair S v (Pi.single i 1) = v i := by
  simp [pair, Pi.single_apply]

/-- The last rank-one term cancels the unwanted component along h at y
without losing symmetry or changing the restriction to D. -/
theorem sym_shift {S : Finset ℕ} (D : Submodule Bit (Vec S))
    (y h : Vec S) (hh : h ∈ orth S D) (hy : pair S h y = 1)
    (z : Vec S) (hz : z ∈ orth S D) :
    ∃ A : Module.End Bit (Vec S),
      (∀ i j : S, A (Pi.single i 1) j = A (Pi.single j 1) i) ∧
      (∀ u ∈ D, A u = 0) ∧ A y = z := by
  let A := shiftOuter h z + shiftOuter z h + pair S z y • shiftOuter h h
  have ha (x : Vec S) : A x =
      pair S h x • z + pair S z x • h + pair S z y • (pair S h x • h) := rfl
  refine ⟨A, ?_, ?_, ?_⟩
  · intro i j
    simp only [ha, shift_single, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · intro u hu
    rw [ha, hh u hu, hz u hu, zero_smul, zero_smul, smul_zero, zero_add, zero_add]
  · have hcancel : ∀ t : Bit, t + t = 0 := by decide
    rw [ha, hy, one_smul, one_smul, add_assoc, ← add_smul, hcancel, zero_smul, add_zero]

end BY
end

-- Perturb
noncomputable section
namespace BY
open scoped Classical

variable {S : Finset ℕ}

/-- A basis vector reads off one off-diagonal entry of the directed Laplacian. -/
private theorem lap_off (U : Team) {i j : S} (h : i ≠ j) :
    L S U (Pi.single j 1) i = (orient U i j : Bit) := by
  rw [L, lap_apply, Finset.sum_eq_single j]
  · simp [Pi.single_eq_of_ne h]
  · intro k _ hk
    simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hk]
  · simp

private theorem lap_sub {U V : Team} (hu : U ∈ tour S) (he : L S U = L S V) : U ⊆ V := by
  rintro ⟨i,j⟩ h
  obtain ⟨hp,ht⟩ := Finset.mem_filter.mp (Finset.mem_powerset.mp hu h)
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hp
  change i < j at ht
  have hne : (⟨i,hi⟩ : S) ≠ ⟨j,hj⟩ := fun h' => ht.ne (congrArg Subtype.val h')
  have hz : (orient U i j : Bit) = (orient V i j : Bit) :=
    (lap_off U hne).symm.trans (he ▸ lap_off V hne)
  by_contra hv
  simp [orient, ht, h, hv] at hz

theorem lap_inj {S : Finset ℕ} {U V : Team} (hu : U ∈ tour S) (hv : V ∈ tour S)
    (he : L S U = L S V) : U = V :=
  Finset.Subset.antisymm (lap_sub hu he) (lap_sub hv he.symm)

private theorem perturb_row (A : Module.End Bit (Vec S)) (ha : A 1 = 0)
    (x : Vec S) (i : S) :
    A x i = ∑ j : S, A (Pi.single j 1) i * (x i + x j) := by
  have hsum : ∑ j : S, A (Pi.single j 1) i = 0 := by
    have he := congrFun ha i
    rw [← Finset.univ_sum_single (1 : Vec S), map_sum, Finset.sum_apply] at he
    exact he
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, zero_mul, zero_add]
  calc
    _ = ∑ j : S, A (Pi.single j (x j)) i := by
      rw [← Finset.sum_apply, ← map_sum, Finset.univ_sum_single]
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hs : (Pi.single j (x j) : Vec S) = x j • Pi.single j (1:Bit) := by
        rw [← Pi.single_smul', smul_eq_mul, mul_one]
      rw [hs, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

private def perturbed (S : Finset ℕ) (U : Team) (A : Module.End Bit (Vec S)) : Team :=
  ((S ×ˢ S).filter (fun ij => ij.1 < ij.2)).filter fun ij =>
    ∃ hi : ij.1 ∈ S, ∃ hj : ij.2 ∈ S,
      (orient U ij.1 ij.2 : Bit) + A (Pi.single ⟨ij.2,hj⟩ 1) ⟨ij.1,hi⟩ = 1

private theorem perturb_upper (U : Team) (A : Module.End Bit (Vec S)) (i j : S)
    (h : i.val < j.val) :
    (orient (perturbed S U A) i j : Bit) = (orient U i j : Bit) + A (Pi.single j 1) i := by
  have hmem : (i.val,j.val) ∈ perturbed S U A ↔
      (orient U i j : Bit) + A (Pi.single j 1) i = 1 := by
    simp [perturbed, h]
  have hbit : ∀ z : Bit, (if z = 1 then (1:Bit) else 0) = z := by decide
  rw [orient, ite_eq_left h, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]
  simp only [hmem, hbit]

private theorem perturb_flip (U : Team) {i j : ℕ} (h : i < j) :
    (orient U j i : Bit) = (orient U i j : Bit) + 1 := by
  have hbit : (1:Bit) + 1 = 0 := by decide
  by_cases he : (i,j) ∈ U <;> simp [orient, h, h.not_gt, he, hbit]

/-- A symmetric perturbation with zero row sums changes the orientation
of precisely those unordered pairs with nonzero off-diagonal entry. -/
theorem perturb {S : Finset ℕ} {U : Team} (hu : U ∈ tour S)
    (A : Module.End Bit (Vec S))
    (has : ∀ i j : S, A (Pi.single i 1) j = A (Pi.single j 1) i)
    (ha : A 1 = 0) : ∃ V ∈ tour S, L S V = L S U + A := by
  by_cases hz : A = 0
  · exact ⟨U, hu, by rw [hz, add_zero]⟩
  refine ⟨perturbed S U A, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
  apply LinearMap.ext
  intro x
  funext i
  rw [LinearMap.add_apply, Pi.add_apply, L, L, lap_apply, lap_apply, perturb_row A ha,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← add_mul]
  rcases lt_trichotomy i.val j.val with h | h | h
  · rw [perturb_upper U A i j h]
  · have he : i = j := Subtype.ext h
    have hz : ∀ b : Bit, b + b = 0 := by decide
    rw [he, hz, mul_zero, mul_zero]
  · rw [perturb_flip _ h, perturb_flip U h, perturb_upper U A j i h, has i j]
    ring

end BY
end

-- Orth
noncomputable section
namespace BY
open scoped Classical
open Module

theorem orth_exists {S : Finset ℕ} {D : Submodule Bit (Vec S)} {y : Vec S}
    (hy : y ∉ D) : ∃ h ∈ orth S D, pair S h y = 1 := by
  have hq : D.mkQ y ≠ 0 := by
    rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
    exact hy
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one Bit hq
  obtain ⟨h, hh⟩ := (dotProductEquiv Bit S).surjective (f.comp D.mkQ)
  refine ⟨h, ?_, ?_⟩
  · intro x hx
    change dotProductEquiv Bit S h x = 0
    have hx0 : D.mkQ x = 0 := by rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hx
    rw [hh, LinearMap.comp_apply, hx0, map_zero]
  · change dotProductEquiv Bit S h y = 1
    rw [hh, LinearMap.comp_apply, hf]

private theorem orth_rank {S : Finset ℕ} (D : Submodule Bit (Vec S)) :
    finrank Bit D + finrank Bit (orth S D) = S.card := by
  have he : orth S D = D.dualAnnihilator.comap (dotProductEquiv Bit S).toLinearMap := by
    ext h
    rw [Submodule.mem_comap, Submodule.mem_dualAnnihilator]
    rfl
  have he' := ((dotProductEquiv Bit S).ofSubmodule' D.dualAnnihilator).finrank_eq
  rw [he, he', Subspace.finrank_add_finrank_dualAnnihilator_eq]
  change finrank Bit (S → Bit) = S.card
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

private theorem orth_domain_rank (S : Finset ℕ) {t : ℕ}
    (X Y : Table S t) (x : Vec S) : finrank Bit (domain S X Y x) ≤ 2*t+2 := by
  have hs (v : Vec S) : finrank Bit (Submodule.span Bit {v}) ≤ 1 := by
    simpa using (finrank_span_le_card (R := Bit) ({v} : Set (Vec S)))
  have hr (V : Table S t) : finrank Bit (Submodule.span Bit (Set.range V)) ≤ t := by
    simpa only [Set.finrank, Fintype.card_fin] using (finrank_range_le_card (R := Bit) V)
  rw [domain, history, Submodule.span_insert, Submodule.span_union]
  refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
  rw [show 2*t+2 = 1+(t+t)+1 by omega]
  refine Nat.add_le_add ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_) (hs x)
  exact Nat.add_le_add (hs 1)
    ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add (hr X) (hr Y)))

theorem orth_large (S : Finset ℕ) {t : ℕ} (X Y : Table S t) (x : Vec S) :
    2^S.card ≤ 2^(2*t+2) * Nat.card (orth S (domain S X Y x)) := by
  let D := domain S X Y x
  let _ : Fintype (orth S D) := Fintype.ofFinite _
  have h : S.card ≤ 2*t+2 + finrank Bit (orth S D) := by
    exact (orth_rank D).symm.le.trans (Nat.add_le_add_right (orth_domain_rank S X Y x) _)
  change 2^S.card ≤ 2^(2*t+2) * Nat.card (orth S D)
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := Bit), ZMod.card, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) h

end BY
end

-- Orbit
noncomputable section
namespace BY
open scoped Classical

private theorem orbit_count (S : Finset ℕ) {t : ℕ} (X Y : Table S t) (x : Vec S)
    (A : Vec S → ↥(orth S (domain S X Y x)) → Module.End Bit (Vec S))
    (hlift : ∀ U ∈ fam S X Y, root S U x → ∀ z : ↥(orth S (domain S X Y x)),
      ∃ V : ↥(fam S X Y), L S V = L S U + A (L S U x) z ∧
        L S V x = L S U x ∧ L S V (L S V x) = x + L S V x + z.val)
    (hinj : ∀ {U V : Team}, U ∈ tour S → V ∈ tour S → L S U = L S V → U = V) :
    ((fam S X Y).filter fun U => root S U x).card * Nat.card (orth S (domain S X Y x)) ≤
      (fam S X Y).card := by
  let K := (fam S X Y).filter fun U => root S U x
  let Z := orth S (domain S X Y x)
  have hu (U : ↥K) : U.val ∈ fam S X Y := (Finset.mem_filter.mp U.prop).1
  have ht (U : ↥K) : U.val ∈ tour S := (Finset.mem_filter.mp (hu U)).1
  have lift (w : ↥K × ↥Z) :=
    hlift w.1.val (hu w.1) (Finset.mem_filter.mp w.1.prop).2 w.2
  choose V hV hY hZ using lift
  have hi : Function.Injective V := by
    intro a b e
    have he : L S a.1.val x = L S b.1.val x := by rw [← hY a, ← hY b, e]
    have hz : a.2 = b.2 := by
      apply Subtype.ext
      have h := hZ a
      rw [e] at h
      exact add_left_cancel (h.symm.trans (hZ b))
    have h := hV a
    rw [e, hV b, he, hz] at h
    exact Prod.ext (Subtype.ext (hinj (ht a.1) (ht b.1) (add_right_cancel h.symm))) hz
  have hc := Nat.card_le_card_of_injective V hi
  rw [Nat.card_prod] at hc
  have hK : Nat.card ↥K = K.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have hF : Nat.card ↥(fam S X Y) = (fam S X Y).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hK, hF] at hc
  exact hc

/-- Fix the perturbation as a function of the two recoverable vectors only. -/
private theorem orbit_shift (S : Finset ℕ) (D : Submodule Bit (Vec S)) :
    ∃ A : Vec S → ↥(orth S D) → Module.End Bit (Vec S),
      ∀ y : Vec S, ∀ z : ↥(orth S D), y ∉ D →
      (∀ i j : S, A y z (Pi.single i 1) j = A y z (Pi.single j 1) i) ∧
      (∀ u ∈ D, A y z u = 0) ∧ A y z y = z.val := by
  have hs (y : Vec S) (z : ↥(orth S D)) :
      ∃ A : Module.End Bit (Vec S), y ∉ D →
        (∀ i j : S, A (Pi.single i 1) j = A (Pi.single j 1) i) ∧
        (∀ u ∈ D, A u = 0) ∧ A y = z.val := by
    by_cases hy : y ∈ D
    · exact ⟨0, fun h => (h hy).elim⟩
    obtain ⟨h,hh,h₁⟩ := orth_exists hy
    obtain ⟨A,hA⟩ := sym_shift D y h hh h₁ z z.prop
    exact ⟨A, fun _ => hA⟩
  choose A hA using hs
  exact ⟨A,hA⟩

theorem new_bound (S : Finset ℕ) {t : ℕ} (X Y : Table S t) (x : Vec S)
    (hx : x ∉ history S X Y) :
    ((fam S X Y).filter fun U => root S U x).card * 2^S.card ≤
      (fam S X Y).card * 2^(2*t+2) := by
  let D := domain S X Y x
  have h1 : (1:Vec S) ∈ D := Submodule.mem_sup_left
    (Submodule.subset_span (Set.mem_insert _ _))
  have hX (i : Fin t) : X i ∈ D := Submodule.mem_sup_left
    (Submodule.subset_span (Set.mem_insert_iff.mpr (.inr (.inl (Set.mem_range_self i)))))
  have hY (i : Fin t) : Y i ∈ D := Submodule.mem_sup_left
    (Submodule.subset_span (Set.mem_insert_iff.mpr (.inr (.inr (Set.mem_range_self i)))))
  have hx' : x ∈ D := Submodule.mem_sup_right
    (Submodule.subset_span (Set.mem_singleton x))
  obtain ⟨A,hA⟩ := orbit_shift S D
  refine (Nat.mul_le_mul_left _ (orth_large S X Y x)).trans ?_
  rw [Nat.mul_comm (2^(2*t+2)), ← Nat.mul_assoc]
  refine Nat.mul_le_mul_right _ (orbit_count S X Y x A ?_ lap_inj)
  intro U hu hr z
  obtain ⟨hs,hzero,hy⟩ := hA (L S U x) z (outside hu hx hr)
  obtain ⟨ht,hxy⟩ := Finset.mem_filter.mp hu
  obtain ⟨V,hv,he⟩ := perturb ht _ hs (hzero _ h1)
  have hagree (u : Vec S) (h : u ∈ D) : L S V u = L S U u := by
    rw [he, LinearMap.add_apply, hzero _ h, add_zero]
  have hmem : V ∈ fam S X Y := by
    refine Finset.mem_filter.mpr ⟨hv, fun i => ?_⟩
    rw [hagree _ (hX i), hagree _ (hY i)]
    exact hxy i
  refine ⟨⟨V,hmem⟩, he, hagree _ hx', ?_⟩
  change L S V (L S V x) = x + L S V x + z.val
  unfold root at hr
  rw [hagree _ hx', he, LinearMap.add_apply, hr, hy]

end BY
end

-- FamilyCount
noncomputable section
namespace BY
open scoped Classical

private lemma fam_root_iff (S : Finset ℕ) (U : Team) (x : Vec S) :
    root S U x ↔ x ∈ LinearMap.ker ((lap S (orient U))^2 + lap S (orient U) + 1) := by
  rw [root, L, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.add_apply, sq,
    mul_apply_eq_comp, one_apply_eq_self]
  simp only [funext_iff, Pi.add_apply, Pi.zero_apply, add_assoc, CharTwo.add_eq_zero]
  exact forall_congr' fun i => by rw [add_comm (x i)]

theorem fam_single (S : Finset ℕ) (U : Team) :
    ((Finset.univ.filter (fun x : Vec S => root S U x)).card:ℝ) =
      weight S (orient U) := by
  let A := Finset.univ.filter (fun x : Vec S => root S U x)
  let e : ↥A ≃ ↥(LinearMap.ker ((lap S (orient U))^2 + lap S (orient U) + 1)) :=
    Equiv.subtypeEquivRight fun x => by
      rw [show x ∈ A ↔ root S U x from by simp [A]]
      exact fam_root_iff S U x
  rw [weight_eq, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma fam_pair_iff (S : Finset ℕ) (U : Team) {t : ℕ} (X Y : Table S t) :
    (∀ i, L S U (X i) = Y i ∧ L S U (Y i) = X i + Y i) ↔
    (∀ i, root S U (X i)) ∧ Y = (fun i => L S U (X i)) := by
  constructor
  · intro h
    refine ⟨fun i => ?_, funext fun i => (h i).1.symm⟩
    rw [root, (h i).1]
    exact (h i).2
  · rintro ⟨h,rfl⟩ i
    exact ⟨rfl,h i⟩

private lemma fam_sum_Y (S : Finset ℕ) {t : ℕ} (X : Table S t) (g : Team → ℝ) :
    (∑ Y : Table S t, ∑ U ∈ fam S X Y, g U) =
      ∑ U ∈ tour S, if ∀ i, root S U (X i) then g U else 0 := by
  simp only [fam, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ => ?_
  by_cases h : ∀ i, root S U (X i)
  · simp [fam_pair_iff, h]
  · simp [fam_pair_iff, h]

private lemma fam_table_card (S : Finset ℕ) (t : ℕ) (U : Team) :
    ((Finset.univ.filter (fun X : Table S t => ∀ i, root S U (X i))).card:ℝ) =
      (weight S (orient U))^t := by
  let A := Finset.univ.filter (fun x : Vec S => root S U x)
  have he : (Finset.univ.filter (fun X : Table S t => ∀ i, root S U (X i))) =
      Fintype.piFinset (fun _ : Fin t => A) := by
    ext X
    simp [A, Fintype.mem_piFinset]
  rw [he, Fintype.card_piFinset_const, Nat.cast_pow, fam_single]

theorem fam_count (S : Finset ℕ) (t : ℕ) (g : Team → ℝ) :
    (∑ X : Table S t, ∑ Y : Table S t, ∑ U ∈ fam S X Y, g U) =
      ∑ U ∈ tour S, (weight S (orient U))^t * g U := by
  simp_rw [fam_sum_Y]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, fam_table_card]

end BY
end

-- Conditional
noncomputable section
namespace BY
open scoped Classical

private theorem sum_by_vector {S : Finset ℕ} (hs : Odd S.card) {t : ℕ} (X Y : Table S t) :
    (∑ U ∈ fam S X Y, (Finset.univ.filter (fun x : Vec S => root S U x)).card) =
      ∑ x ∈ evenVec S, ((fam S X Y).filter fun U => root S U x).card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro x _ hx
  refine Finset.sum_eq_zero fun U hU => ?_
  exact ite_eq_right fun hr => hx (root_even hs (Finset.mem_filter.mp hU).1 hr)

private theorem conditioned_count {S : Finset ℕ} (hs : Odd S.card) {t : ℕ}
    (X Y : Table S t) :
    (∑ U ∈ fam S X Y, (Finset.univ.filter (fun x : Vec S => root S U x)).card) ≤
      3 * 4^t * (fam S X Y).card := by
  rw [sum_by_vector hs]
  let N := (fam S X Y).card
  let H := history S X Y
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2:ℕ)^S.card by positivity)
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ x ∈ evenVec S,
        ((if x ∈ H then N * 2^S.card else 0) + N * 2^(2*t+2)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : x ∈ H
      · rw [ite_eq_left hx]
        exact (Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)).trans (Nat.le_add_right _ _)
      · rw [ite_eq_right hx, zero_add]
        exact new_bound S X Y x hx
    _ = ((evenVec S).filter fun x => x ∈ H).card * (N * 2^S.card) +
        (evenVec S).card * (N * 2^(2*t+2)) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [Finset.sum_const]
    _ ≤ 4^t * (N * 2^S.card) + (evenVec S).card * (N * 2^(2*t+2)) :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (hist_even S X Y hs)) _
    _ = _ := by
      have hpow : (2:ℕ)^(2*t+2) = 4^t*4 := by rw [pow_add, pow_mul]; rfl
      rw [hpow, ← even_card hs]
      unfold N
      ring

theorem conditional_mean {S : Finset ℕ} (hs : Odd S.card) {t : ℕ}
    (X Y : Table S t) :
    (∑ U ∈ fam S X Y, weight S (orient U)) ≤ 3 * (4:ℝ)^t * (fam S X Y).card := by
  simp_rw [← fam_single S]
  exact_mod_cast conditioned_count hs X Y

end BY
end

-- Recursion
noncomputable section
namespace BY
open scoped Classical

theorem cost_step (r : ℕ) : cost (r+1) = 3 * (4:ℝ)^r * cost r := by
  unfold cost
  rw [show (r+1)*(r+1) = r*r + (2*r+1) by ring, pow_add (2:ℝ) (r*r),
    pow_succ (2:ℝ), pow_mul (2:ℝ) 2 r, show (2:ℝ)^2 = 4 by norm_num, pow_succ (3/2:ℝ)]
  norm_num
  ring

theorem moment_ceiling (h : ∀ {S : Finset ℕ}, Odd S.card →
    ∀ {t : ℕ} (X Y : Table S t),
    (∑ U ∈ fam S X Y, weight S (orient U)) ≤ 3 * (4:ℝ)^t * (fam S X Y).card) :
    Modest := by
  intro r S hs
  have ht : (0:ℝ) < (tour S).card := by
    exact_mod_cast Finset.card_pos.mpr (show (tour S).Nonempty from
      ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩)
  apply (div_le_iff₀ ht).mpr
  induction r with
  | zero => simp [cost]
  | succ t ih =>
    have heq := fam_count S t (fun U => weight S (orient U))
    simp only [← pow_succ] at heq
    have hone := fam_count S t (fun _ => (1:ℝ))
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hone
    rw [← heq, cost_step, mul_assoc (3 * (4:ℝ)^t)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity))
    rw [← hone, Finset.mul_sum]
    refine Finset.sum_le_sum fun X _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun Y _ => h hs X Y

end BY
end

-- Interp
noncomputable section
namespace BY
open Polynomial

private theorem interp_step {t : ℝ} (ht : 1 ≤ t) :
    (2/3 + 1/(3*(t*4))) * (t*4) ≤ (2/3 + 1/(3*t)) * (t*4 - 1) := by
  have h : 0 < t := by linarith
  field_simp
  linarith

private theorem interp_den (r : ℕ) :
    (2/3 + 1/(3*(4:ℝ)^r)) * (2:ℝ)^(r*(r+1)) ≤
      ∏ j ∈ Finset.Icc 1 r, ((4:ℝ)^j-1) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    have he : (2:ℝ)^((r+1)*(r+1+1)) = 2^(r*(r+1)) * 4^(r+1) := by
      rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_add]
      congr 1
      ring
    have h₄ := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := r)
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ r+1), he, pow_succ (4:ℝ) r]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by linarith))
    convert mul_le_mul_of_nonneg_right (interp_step h₄)
      (show 0 ≤ (2:ℝ)^(r*(r+1)) by positivity) using 1 <;> ring

private theorem interp_eval (r : ℕ) (x : ℝ) :
    (interp r).eval x = ∏ j ∈ Finset.Icc 1 r, (1/((4:ℝ)^j-1)) * (4^j-x) := by
  simp only [interp, eval_prod, eval_mul, eval_C, eval_sub, eval_X]

private theorem interp_tail {r d : ℕ} (h : r < d) :
    |(interp r).eval ((4:ℝ)^d)| ≤ 2 / (2:ℝ)^(r*(r+1)) * ((4:ℝ)^d)^r := by
  have hden : (2:ℝ)^(r*(r+1)) / 2 ≤ ∏ j ∈ Finset.Icc 1 r, ((4:ℝ)^j-1) := by
    refine le_trans ?_ (interp_den r)
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by
      linarith only [show (0:ℝ) ≤ 1/(3*(4:ℝ)^r) by positivity]) (by positivity)
  have hp := lt_of_lt_of_le (by positivity) hden
  rw [interp_eval, Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const_one,
    abs_mul, abs_div, abs_one, abs_of_pos hp]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
  · refine (one_div_le_one_div_of_le (by positivity) hden).trans_eq ?_
    rw [div_div_eq_mul_div, one_mul]
  · rw [Finset.abs_prod]
    calc
      _ ≤ ∏ _j ∈ Finset.Icc 1 r, (4:ℝ)^d := by
        refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j hj => ?_
        have hjd := (Finset.mem_Icc.mp hj).2.trans h.le
        have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hjd
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hpow)]
        exact sub_le_self _ (by positivity)
      _ = _ := by rw [Finset.prod_const, Nat.card_Icc]; simp

theorem interp_error (r d : ℕ) :
    |test ((4:ℝ)^d) - (interp r).eval ((4:ℝ)^d)| ≤
      2 / (2:ℝ)^(r*(r+1)) * ((4:ℝ)^d)^r := by
  by_cases hd : d = 0
  · have he : (interp r).eval 1 = 1 := by
      rw [interp_eval]
      refine Finset.prod_eq_one fun j hj => ?_
      have hj' : 0 < j := (Finset.mem_Icc.mp hj).1
      have hpow : (1:ℝ) < 4^j := one_lt_pow₀ (by norm_num) hj'.ne'
      exact div_mul_cancel₀ _ (sub_pos.mpr hpow).ne'
    rw [hd, pow_zero, he, test, ite_eq_left rfl, sub_self, abs_zero]
    positivity
  have hpow : (1:ℝ) < 4^d := one_lt_pow₀ (by norm_num) hd
  rw [test, ite_eq_right hpow.ne', zero_sub, abs_neg]
  rcases le_or_gt d r with h | h
  · rw [interp_eval, Finset.prod_eq_zero (Finset.mem_Icc.mpr
      (show 1 ≤ d ∧ d ≤ r from ⟨Nat.one_le_iff_ne_zero.mpr hd,h⟩)) (by simp), abs_zero]
    positivity
  · exact interp_tail h

end BY
end

-- Expect2
noncomputable section
namespace BY

theorem modest_avg (h : Modest) {c η : ℝ} {n k : ℕ} (hv : valid c η n k) (r : ℕ) :
    fairAvg n k (fun x => x^r) ≤ cost r := by
  have hF : (F n k).Nonempty := Finset.powersetCard_nonempty.mpr hv.2.2.2.2
  have hc : 0 < ((F n k).card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hF
  unfold fairAvg
  apply (div_le_iff₀ hc).mpr
  calc
    _ ≤ ∑ _S ∈ F n k, cost r := by
      refine Finset.sum_le_sum fun S hS => h r S ?_
      rw [(Finset.mem_powersetCard.mp hS).2]
      exact hv.2.1
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma avg_error {ι : Type} (s : Finset ι) (f g w : ι → ℝ) (C : ℝ)
    (h : ∀ i, |f i - g i| ≤ C * w i) :
    |(∑ i ∈ s, f i) / (s.card:ℝ) - (∑ i ∈ s, g i) / (s.card:ℝ)| ≤
      C * ((∑ i ∈ s, w i) / (s.card:ℝ)) := by
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) s.card),
    ← mul_div_assoc, Finset.mul_sum]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => h i)) (Nat.cast_nonneg _)

theorem ar_error (n k r : ℕ) (p : Polynomial ℝ) (C : ℝ)
    (h : ∀ (S : Finset ℕ) (e : Edge),
      |test (weight S e) - p.eval (weight S e)| ≤ C*(weight S e)^r) :
    |arAvg n k test - arAvg n k p.eval| ≤ C * arAvg n k (fun x => x^r) := by
  unfold arAvg
  exact avg_error _ _ _ _ _ fun S => h S a

theorem fair_error (n k r : ℕ) (p : Polynomial ℝ) (C : ℝ)
    (h : ∀ (S : Finset ℕ) (e : Edge),
      |test (weight S e) - p.eval (weight S e)| ≤ C*(weight S e)^r) :
    |fairAvg n k test - fairAvg n k p.eval| ≤ C * fairAvg n k (fun x => x^r) := by
  unfold fairAvg
  refine avg_error _ _ _ _ _ fun S => ?_
  exact avg_error _ _ _ _ _ fun U => h S (orient U)

end BY
end

-- Event
noncomputable section
namespace BY
open scoped Classical

private theorem event_empty_mem (S : Finset ℕ) (e : Edge) : ∅ ∈ roots S e := by
  have hz : mul S e ∅ = ∅ := by
    ext i
    simp [mul]
  simp [roots, hz]

private theorem event_one_iff (S : Finset ℕ) (e : Edge) :
    weight S e = 1 ↔ pass S e := by
  have h₀ := event_empty_mem S e
  rw [weight, Nat.cast_eq_one, Finset.card_eq_one]
  constructor
  · rintro ⟨U,hU⟩ V hV hn
    by_contra h
    have hm : V ∈ roots S e := Finset.mem_filter.mpr
      ⟨hV, fun i hi ho => h ⟨i,hi,ho⟩⟩
    rw [hU, Finset.mem_singleton] at h₀ hm
    exact hn.ne_empty (hm.trans h₀.symm)
  · intro hp
    refine ⟨∅, Finset.ext fun V => ?_⟩
    rw [Finset.mem_singleton]
    constructor
    · intro hV
      obtain ⟨hs,h⟩ := Finset.mem_filter.mp hV
      by_contra hn
      obtain ⟨i,hi,ho⟩ := hp V hs (Finset.nonempty_iff_ne_empty.mpr hn)
      exact h i hi ho
    · rintro rfl
      exact h₀

theorem pass_test (S : Finset ℕ) (e : Edge) :
    test (weight S e) = if pass S e then (1:ℝ) else 0 := by
  simp only [test, event_one_iff]

theorem goal_of_test (h : ∀ c η ε : ℝ, 0 < c → 0 < η → η < 1/2 → 0 < ε →
    ∃ N K : ℕ, ∀ n k : ℕ, N ≤ n → K ≤ k → valid c η n k →
      |arAvg n k test - fairAvg n k test| < ε) : Goal := by
  intro c η ε hc he hhalf hε
  obtain ⟨N,K,hNK⟩ := h c η ε hc he hhalf hε
  refine ⟨max 3 N, K, le_max_left _ _, ?_⟩
  intro n k hn hk hv
  have hpos : (0:ℝ) < (F n k).card := by
    exact_mod_cast Finset.card_pos.mpr (show (F n k).Nonempty from
      Finset.powersetCard_nonempty.mpr hv.2.2.2.2)
  have ht := hNK n k ((le_max_right _ _).trans hn) hk hv
  simp only [arAvg, fairAvg, pass_test, Finset.sum_boole] at ht
  rw [← sub_div, abs_div, abs_of_pos hpos] at ht
  exact (div_lt_iff₀ hpos).mp ht

end BY
end

-- Poly
namespace BY
open Polynomial

private theorem poly_diff_add (n k : ℕ) (p q : Polynomial ℝ) :
    arAvg n k (p+q).eval - fairAvg n k (p+q).eval =
      (arAvg n k p.eval - fairAvg n k p.eval) +
      (arAvg n k q.eval - fairAvg n k q.eval) := by
  simp only [arAvg, fairAvg, eval_add, Finset.sum_add_distrib, add_div]
  ring

private theorem poly_diff_monomial (n k r : ℕ) (b : ℝ) :
    arAvg n k (monomial r b).eval - fairAvg n k (monomial r b).eval =
      b * (arAvg n k (fun x => x^r) - fairAvg n k (fun x => x^r)) := by
  simp only [arAvg, fairAvg, eval_monomial, ← Finset.mul_sum, mul_div_assoc, mul_sub]

/-- Uniform comparison of every fixed polynomial statistic follows from
comparison of the individual moments. -/
theorem poly_compare (h : MomentComparison) (c η : ℝ) (hc : 0 < c) (he : 0 < η)
    (hh : η < 1/2) (p : Polynomial ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N K : ℕ, ∀ n k : ℕ, N ≤ n → K ≤ k → valid c η n k →
      |arAvg n k p.eval - fairAvg n k p.eval| < ε := by
  induction p using Polynomial.induction_on' generalizing ε with
  | add p q ihp ihq =>
    obtain ⟨Np,Kp,hp⟩ := ihp (ε/2) (half_pos hε)
    obtain ⟨Nq,Kq,hq⟩ := ihq (ε/2) (half_pos hε)
    refine ⟨max Np Nq, max Kp Kq, ?_⟩
    intro n k hn hk hv
    obtain ⟨hnp,hnq⟩ := max_le_iff.mp hn
    obtain ⟨hkp,hkq⟩ := max_le_iff.mp hk
    rw [poly_diff_add]
    exact (abs_add_le _ _).trans_lt
      ((add_lt_add (hp n k hnp hkp hv) (hq n k hnq hkq hv)).trans_eq (add_halves ε))
  | monomial r b =>
    have hb : 0 < |b| + 1 := by positivity
    obtain ⟨N,K,hNK⟩ := h c η hc he hh r (ε/(|b|+1)) (div_pos hε hb)
    refine ⟨N,K,?_⟩
    intro n k hn hk hv
    rw [poly_diff_monomial, abs_mul]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)).trans_lt
      ((lt_div_iff₀' hb).mp (hNK n k hn hk hv))

end BY

-- Four
noncomputable section
namespace BY
open scoped Classical

/-- A fixed-point-free permutation of exponent three partitions the set into triples. -/
private theorem triple_dvd {α : Type*} (f : α → α) (hf : ∀ x, f (f (f x)) = x)
    (S : Finset α) (hs : ∀ x ∈ S, f x ∈ S ∧ f x ≠ x) : 3 ∣ S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | ⟨x,hx⟩
    · rw [h, Finset.card_empty]
      exact dvd_zero _
    obtain ⟨h₁,hn₁⟩ := hs x hx
    obtain ⟨h₂,hn₂⟩ := hs (f x) h₁
    have hn₃ : x ≠ f (f x) := by
      intro h
      exact hn₁ ((congrArg f h).trans (hf x))
    let T : Finset α := {x, f x, f (f x)}
    have hT : T ⊆ S := by
      intro y hy
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact hx
      · exact h₁
      · exact h₂
    have hc : T.card = 3 := by
      simp [T, hn₁.symm, hn₂.symm, hn₃]
    have closed : ∀ y ∈ T, f y ∈ T := by
      intro y hy
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
      rcases hy with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (hf x)
    have hd : 3 ∣ (S \ T).card := by
      refine ih (S \ T) (Finset.sdiff_ssubset hT ⟨x,by simp [T]⟩) ?_
      intro y hy
      obtain ⟨hyS,hyT⟩ := Finset.mem_sdiff.mp hy
      refine ⟨Finset.mem_sdiff.mpr ⟨(hs y hyS).1,fun h => hyT ?_⟩,(hs y hyS).2⟩
      exact (hf y) ▸ closed _ (closed _ h)
    rw [← Finset.card_sdiff_add_card_eq_card hT, hc]
    exact dvd_add hd (dvd_refl _)

private theorem two_pow_four {n : ℕ} (hd : 3 ∣ 2^n - 1) : ∃ d : ℕ, 2^n = 4^d := by
  rcases Nat.even_or_odd n with ⟨d,rfl⟩ | ⟨d,rfl⟩
  · refine ⟨d, ?_⟩
    rw [← two_mul, pow_mul, show (2:ℕ)^2 = 4 by decide]
  · have h : 1 ≡ 2^(2*d+1) [MOD 3] :=
      (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr hd
    have h' : 2^(2*d+1) ≡ 2 [MOD 3] := by
      rw [pow_succ, pow_mul]
      simpa using (((show 2^2 ≡ 1 [MOD 3] by decide).pow d).mul_right 2)
    exact False.elim ((show ¬ 1 ≡ 2 [MOD 3] by decide) (h.trans h'))

theorem ker_four {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (L : Module.End (ZMod 2) V) :
    ∃ d : ℕ, Nat.card (LinearMap.ker (L^2 + L + 1)) = 4^d := by
  let K := LinearMap.ker (L^2 + L + 1)
  let _ : Fintype K := Fintype.ofFinite K
  have hker (x : V) : x ∈ K ↔ L (L x) + L x + x = 0 := by
    rw [LinearMap.mem_ker, sq]
    rfl
  have ht (x : K) : L (L (L x)) + L (L x) + L x = 0 := by
    simpa only [map_add, map_zero] using congrArg L ((hker x).mp x.property)
  let f : K → K := fun x => ⟨L x, (hker _).mpr (ht x)⟩
  have hf (x : K) : f (f (f x)) = x := by
    apply Subtype.ext
    change L (L (L x)) = (x:V)
    apply add_right_cancel (b := L (L x) + L x)
    rw [← add_assoc, ht, add_comm (x:V), (hker x).mp x.property]
  have hs : ∀ x ∈ (Finset.univ : Finset K).erase 0, f x ∈ Finset.univ.erase 0 ∧ f x ≠ x := by
    intro x hx
    have hn := (Finset.mem_erase.mp hx).1
    have h := (hker x).mp x.property
    constructor
    · refine Finset.mem_erase.mpr ⟨fun hz => hn ?_,Finset.mem_univ _⟩
      have hz' : L x.val = 0 := congrArg Subtype.val hz
      apply Subtype.ext
      change x.val = 0
      simpa only [hz', map_zero, add_zero, zero_add] using h
    · intro he
      have he' : L x.val = x.val := congrArg Subtype.val he
      have h2 : x.val + x.val = 0 := by
        rw [← two_smul (ZMod 2), show (2:ZMod 2) = 0 by decide, zero_smul]
      apply hn
      apply Subtype.ext
      change x.val = 0
      simpa only [he', h2, zero_add] using h
  have hd := triple_dvd f hf _ hs
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card] at hd
  change ∃ d : ℕ, Nat.card K = 4^d
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  exact two_pow_four hd

theorem four (S : Finset ℕ) (e : Edge) : ∃ d : ℕ, weight S e = (4:ℝ)^d := by
  obtain ⟨d,hd⟩ := ker_four (lap S e)
  refine ⟨d, ?_⟩
  rw [weight_eq, hd, Nat.cast_pow, Nat.cast_ofNat]

end BY
end

-- Reduction
noncomputable section
namespace BY

private theorem test_error {ε A B u v x y : ℝ} {r : ℕ}
    (he : 0 < ε) (hr : 12/ε < (4/3:ℝ)^r)
    (hb : B ≤ cost r) (hab : |A-B| < 1)
    (ha : |x-u| ≤ 2 / (2:ℝ)^(r*(r+1)) * A)
    (hf : |y-v| ≤ 2 / (2:ℝ)^(r*(r+1)) * B)
    (huv : |u-v| < ε/2) : |x-y| < ε := by
  have hab' : A+B ≤ 3 * cost r := by
    have hp : 1 ≤ cost r :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    linarith only [hp,hb,(abs_lt.mp hab).2]
  have htotal : |x-u| + |y-v| < ε/2 := by
    refine lt_of_le_of_lt (add_le_add ha hf) ?_
    rw [← mul_add]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hab' (by positivity)) ?_
    rw [Nat.mul_add,Nat.mul_one,pow_add]
    have h' := (div_lt_iff₀ he).mp hr
    calc
      _ = 6 / (4/3:ℝ)^r := by
        unfold cost
        rw [show (4/3:ℝ)^r = 2^r/(3/2:ℝ)^r from by rw [← div_pow]; norm_num]
        have calc_div (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
            2/(a*b) * (3*(c*a)) = 6/(b/c) := by field_simp; ring
        exact calc_div _ _ _ (by positivity) (by positivity) (by positivity)
      _ < ε/2 := (div_lt_iff₀ (by positivity)).mpr (by linarith [h'])
  calc
    _ = |(x-u) + (u-v) - (y-v)| := by congr 1; ring
    _ ≤ |(x-u)+(u-v)| + |y-v| := abs_sub _ _
    _ ≤ |x-u| + |u-v| + |y-v| := by gcongr; exact abs_add_le _ _
    _ < ε := by linarith

theorem comparison_implies (hm : MomentComparison) (hg : Modest) : Goal := by
  apply goal_of_test
  intro c η ε hc he hh hε
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (12/ε) (by norm_num : (1:ℝ) < 4/3)
  obtain ⟨N,K,h⟩ := hm c η hc he hh r 1 one_pos
  obtain ⟨N',K',h'⟩ := poly_compare hm c η hc he hh (interp r) (ε/2) (by positivity)
  refine ⟨max N N',max K K',?_⟩
  intro n k hn hk hv
  have ht (S : Finset ℕ) (e : Edge) :
      |test (weight S e) - (interp r).eval (weight S e)| ≤
        2/(2:ℝ)^(r*(r+1)) * (weight S e)^r := by
    obtain ⟨d,hd⟩ := four S e
    rw [hd]
    exact interp_error r d
  exact test_error hε hr (modest_avg hg hv r) (h n k (by omega) (by omega) hv)
    (ar_error n k r _ _ ht) (fair_error n k r _ _ ht) (h' n k (by omega) (by omega) hv)

end BY
end

-- Consequence
namespace BY

theorem fair_modest : Modest := moment_ceiling (by intro S hs t X Y; exact conditional_mean hs X Y)

theorem by12_of_moments (hm : MomentComparison) : (open scoped Classical in
let rows := fun n : ℕ => (Finset.range n).filter fun q =>
  n < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (n-q) ∧ Odd (n-q)
let a := fun i j : ℕ => if ∃ x : ℕ, x < j ∧ (x*x) % j = i % j then (0:ℕ) else 1
let pass := fun (S : Finset ℕ) (e : ℕ → ℕ → ℕ) =>
  let mul := fun (V : Finset ℕ) => S.filter fun i =>
    Odd (∑ j ∈ S.erase i, e i j * (if (i ∈ V ↔ j ∈ V) then 0 else 1))
  ∀ V ∈ S.powerset, V.Nonempty → ∃ i ∈ S,
    Odd ((if i ∈ mul (mul V) then 1 else 0) + (if i ∈ mul V then 1 else 0) + (if i ∈ V then 1 else 0) : ℕ)
let fair := fun (S : Finset ℕ) =>
  let F := ((S ×ˢ S).filter fun ij => ij.1 < ij.2).powerset
  let G := F.filter fun U => pass S (fun i j =>
    if i < j then (if (i,j) ∈ U then 1 else 0) else (if (j,i) ∈ U then 0 else 1))
  (G.card:ℝ)/F.card
∀ c η ε : ℝ, 0 < c → 0 < η → η < 1/2 → 0 < ε →
∃ N k₀ : ℕ, 3 ≤ N ∧ ∀ n k : ℕ, N ≤ n → Even n → k₀ ≤ k → Odd k →
  (k:ℝ) ≤ (n:ℝ)^(1/2-η) →
  let Q := (rows n).filter fun q => q % 8 = 3
  c*n ≤ (Q.card:ℝ)*(Real.log n)^2 → k ≤ Q.card →
  let F := Q.powersetCard k
  |(((F.filter fun S => pass S a).card:ℝ) - ∑ S ∈ F, fair S)| < ε*F.card) := by
  classical
  intro rows a pass fair c η ε hc he hh hε
  obtain ⟨N,K,hN,h⟩ := comparison_implies hm fair_modest c η ε hc he hh hε
  refine ⟨N,K,hN,?_⟩
  intro n k hn hn' hk hok hl Q hQ hcount F
  have hp : pass = BY.pass := by rfl
  have ha : a = BY.a := by rfl
  have hq : Q = BY.Q n := by rfl
  have hf : F = BY.F n k := by unfold F; rw [hq]; rfl
  have hfair : fair = BY.fair := by
    funext S
    dsimp only [fair, BY.fair, tour]
    congr 2
    apply congrArg Finset.card
    ext U
    simp only [Finset.mem_filter,hp]
    rfl
  have heq : (F.filter fun S => pass S a) = ((BY.F n k).filter fun S => BY.pass S BY.a) := by
    ext S
    simp only [Finset.mem_filter,hp,hf,ha]
  rw [heq,hf,hfair]
  rw [hq] at hQ hcount
  exact h n k hn hk ⟨hn',hok,hl,hQ,hcount⟩

end BY

-- Oscillation
noncomputable section
namespace BY
open scoped Classical

theorem cancel_local (S : Finset ℕ) (r : ℕ)
    (hw : ∀ e : Edge, (∑ Z : Quad S r, ch (phase Z e)) = (4:ℝ)^(S.card*r) * weight S e ^ r)
    (ho : ∃ U ∈ tour S, ∀ Z : Quad S r, phase Z a = phase Z (orient U))
    (hf : ∀ Z : Quad S r, ∀ U ∈ tour S, (∑ V ∈ tour S, ch (phase Z (orient V))) /
      ((tour S).card:ℝ) = if coupled Z then 0 else ch (phase Z (orient U))) :
    residual S r = (4:ℝ)^(S.card*r) *
      (weight S a^r - (∑ V ∈ tour S, weight S (orient V)^r) / ((tour S).card:ℝ)) := by
  obtain ⟨U,hU,hu⟩ := ho
  rw [mul_sub, ← hw, ← mul_div_assoc, Finset.mul_sum]
  simp_rw [← hw]
  rw [Finset.sum_comm (s := tour S), Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [hf Z U hU, hu Z]
  split <;> simp

theorem osc_moment (ho : Oscillation)
    (hres : ∀ (n k r : ℕ), ∀ S ∈ F n k,
      residual S r = (4:ℝ)^(S.card*r) *
        (weight S a^r - (∑ V ∈ tour S, weight S (orient V)^r) / ((tour S).card:ℝ))) :
    MomentComparison := by
  intro c η hc he hh r ε hε
  obtain ⟨N,K,h⟩ := ho c η hc he hh r ε hε
  refine ⟨N,K,?_⟩
  intro n k hn hk hv
  have ht := h n k hn hk hv
  have hcard : (0:ℝ) < (F n k).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.powersetCard_nonempty.mpr hv.2.2.2.2))
  have hi : (∑ S ∈ F n k, residual S r) = (4:ℝ)^(k*r) *
      (∑ S ∈ F n k,
        (weight S a^r - (∑ V ∈ tour S, weight S (orient V)^r) / ((tour S).card:ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [hres n k r S hS,(Finset.mem_powersetCard.mp hS).2]
  have hp : 0 < (4:ℝ)^(k*r) := by positivity
  rw [hi, abs_mul, abs_of_pos hp, mul_comm (ε * _)] at ht
  unfold arAvg fairAvg
  rw [← sub_div, abs_div, abs_of_pos hcard, div_lt_iff₀ hcard,
    ← Finset.sum_sub_distrib]
  exact lt_of_mul_lt_mul_left ht hp.le

end BY
end

-- Flip
noncomputable section
namespace BY
open scoped Classical symmDiff

variable {S : Finset ℕ}

private theorem orient_update (U : Team) (i j a b : S) (h : i.val < j.val) :
    (orient (U ∆ {(i.val,j.val)}) a b : Bit) =
      (orient U a b : Bit) + (if a = i ∧ b = j then 1 else 0) +
        (if a = j ∧ b = i then 1 else 0) := by
  have hne : i ≠ j := fun he => h.ne (congrArg Subtype.val he)
  have h₁ : (1:Bit) + 1 = 0 := by decide
  by_cases hab : a = i ∧ b = j
  · obtain ⟨rfl,rfl⟩ := hab
    by_cases hm : (a.val,b.val) ∈ U <;> simp [orient,h,Finset.mem_symmDiff,hm,hne,h₁]
  by_cases hba : a = j ∧ b = i
  · obtain ⟨rfl,rfl⟩ := hba
    by_cases hm : (b.val,a.val) ∈ U <;> simp [orient,h.not_gt,Finset.mem_symmDiff,hm,hne,h₁]
  have h₂ : (a.val,b.val) ≠ (i.val,j.val) := by
    intro he
    have h' := Prod.mk.inj he
    exact hab ⟨Subtype.ext h'.1,Subtype.ext h'.2⟩
  have h₃ : (b.val,a.val) ≠ (i.val,j.val) := by
    intro he
    have h' := Prod.mk.inj he
    exact hba ⟨Subtype.ext h'.2,Subtype.ext h'.1⟩
  simp only [orient, Finset.mem_symmDiff, Finset.mem_singleton, h₂, h₃,
    not_false_eq_true, and_true, false_and, or_false, hab, hba, ite_false, add_zero]

private theorem sum_marker (x : Vec S) (k i j : S) :
    (∑ a : S, (if k = i ∧ a = j then (1:Bit) else 0) * (x k + x a)) =
    if k = i then x i + x j else 0 := by
  by_cases h : k = i <;> simp [h]

theorem flip_lap (U : Team) (i j : S) (h : i.val < j.val) (x : Vec S) (k : S) :
    lap S (orient (U ∆ {(i.val,j.val)})) x k =
      lap S (orient U) x k + (if k = i then x i + x j else 0) +
        (if k = j then x i + x j else 0) := by
  rw [lap_apply, lap_apply]
  simp only [orient_update U i j _ _ h, add_mul, Finset.sum_add_distrib, sum_marker]
  rw [add_comm (x j) (x i)]

private theorem pair_marker (x : Vec S) (a : Bit) (i : S) :
    (∑ k : S, x k * (if k = i then a else 0)) = x i * a := by
  simp

theorem flip_pair (U : Team) (i j : S) (h : i.val < j.val) (x y : Vec S) :
    pair S y (lap S (orient (U ∆ {(i.val,j.val)})) x) =
      pair S y (lap S (orient U) x) + (y i + y j) * (x i + x j) := by
  simp only [pair, flip_lap U i j h, mul_add, Finset.sum_add_distrib, pair_marker]
  ring

private theorem pair_right_add (x y z : Vec S) :
    pair S x (y + z) = pair S x y + pair S x z := by
  simp only [pair, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem flip_phase {r : ℕ} (Z : Quad S r) (U : Team) (i j : S) (h : i.val < j.val) :
    phase Z (orient (U ∆ {(i.val,j.val)})) = phase Z (orient U) + link Z i j := by
  rw [phase, phase, link, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [pair_right_add, flip_pair U i j h]
  ring

end BY
end

-- Average
noncomputable section
namespace BY
open scoped Classical symmDiff

private theorem avg_flip_mem {S : Finset ℕ} {p : ℕ × ℕ} (hp : p ∈ vertices S)
    (V : Team) (hv : V ∈ tour S) : V ∆ {p} ∈ tour S := by
  exact Finset.mem_powerset.mpr (Finset.symmDiff_subset_union.trans
    (Finset.union_subset (Finset.mem_powerset.mp hv) (Finset.singleton_subset_iff.mpr hp)))

private theorem avg_empty {S : Finset ℕ} {r : ℕ} (Z : Quad S r) (hn : ¬coupled Z)
    (V : Team) (hv : V ∈ tour S) : phase Z (orient V) = phase Z (orient ∅) := by
  change V ∈ (vertices S).powerset at hv
  rw [Finset.mem_powerset] at hv
  induction V using Finset.induction_on with
  | empty => rfl
  | @insert p V hp ih =>
    obtain ⟨h,hs⟩ := Finset.insert_subset_iff.mp hv
    obtain ⟨hij,hlt⟩ := Finset.mem_filter.mp h
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    let i : S := ⟨p.1,hi⟩
    let j : S := ⟨p.2,hj⟩
    have hz : link Z i j = 0 := by
      by_contra hne
      exact hn ⟨i,j,hlt,hne⟩
    have hf : V ∆ {(i.val,j.val)} = insert p V := by
      change V ∆ {p} = insert p V
      rw [Finset.symmDiff_eq_union (Finset.disjoint_singleton_right.mpr hp),
        Finset.union_comm, Finset.singleton_union]
    rw [← hf, flip_phase Z _ _ _ hlt, hz, add_zero, ih hs]

theorem uniform_sign {S : Finset ℕ} {r : ℕ} (Z : Quad S r) (U : Team) (hu : U ∈ tour S) :
    (∑ V ∈ tour S, ch (phase Z (orient V))) / ((tour S).card:ℝ) =
      if coupled Z then 0 else ch (phase Z (orient U)) := by
  by_cases hc : coupled Z
  · rw [ite_eq_left hc]
    obtain ⟨i,j,hlt,hz⟩ := hc
    have hp : (i.val,j.val) ∈ vertices S :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨i.prop,j.prop⟩,hlt⟩
    let f := fun V : Team => V ∆ {(i.val,j.val)}
    have hi (V : Team) (_ : V ∈ tour S) : f (f V) = V := symmDiff_symmDiff_cancel_right _ _
    have hneg : (∑ V ∈ tour S, ch (phase Z (orient V))) =
        ∑ V ∈ tour S, -ch (phase Z (orient V)) := by
      refine Finset.sum_nbij' f f (avg_flip_mem hp) (avg_flip_mem hp) hi hi ?_
      intro V _
      have hch : ch (link Z i j) = -1 := ite_eq_right hz
      rw [show f V = V ∆ {(i.val,j.val)} from rfl, flip_phase Z _ _ _ hlt, ch_add, hch,
        mul_neg_one, neg_neg]
    rw [Finset.sum_neg_distrib] at hneg
    exact div_eq_zero_iff.mpr (Or.inl (by linarith only [hneg]))
  · rw [ite_eq_right hc]
    have hcard : ((tour S).card:ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr (show (tour S).Nonempty from ⟨U,hu⟩)).ne'
    have hval (V : Team) (hv : V ∈ tour S) : ch (phase Z (orient V)) =
        ch (phase Z (orient U)) := by
      rw [avg_empty Z hc V hv, avg_empty Z hc U hu]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard]

end BY
end

-- Arithmetic
noncomputable section
namespace BY
open scoped Classical

private theorem square_residue (i j : ℕ) [NeZero j] :
    (∃ x : ℕ, x < j ∧ (x*x) % j = i % j) ↔ IsSquare (i : ZMod j) := by
  constructor
  · rintro ⟨x,_,hx⟩
    refine ⟨x,?_⟩
    rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']
    exact hx.symm
  · rintro ⟨x,hx⟩
    refine ⟨x.val, x.val_lt, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, ZMod.natCast_zmod_val]
    exact hx.symm

/-- Distinct vertices are primes congruent to three modulo four. -/
theorem a_pair {n p q : ℕ} (hp : p ∈ Q n) (hq : q ∈ Q n) (hne : p ≠ q) :
    a p q + a q p = 1 := by
  obtain ⟨hpr,hp8⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqr,hq8⟩ := Finset.mem_filter.mp hq
  have fp : Fact p.Prime := ⟨(Finset.mem_filter.mp hpr).2.2.1⟩
  have fq : Fact q.Prime := ⟨(Finset.mem_filter.mp hqr).2.2.1⟩
  have hp4 : p % 4 = 3 := by omega
  have hq4 : q % 4 = 3 := by omega
  have hrec := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hq4 hp4 hne.symm
  have he := (square_residue p q).trans (hrec.trans (square_residue q p).symm.not)
  unfold a
  by_cases h : ∃ x : ℕ, x < p ∧ (x*x) % p = q % p
  · rw [ite_eq_right (fun h' => he.mp h' h), ite_eq_left h, add_zero]
  · rw [ite_eq_left (he.mpr h), ite_eq_right h, zero_add]

/-- Restrict the arithmetic orientation to the upper triangle. -/
theorem orient_lap {n : ℕ} (S : Finset ℕ) (hs : S ⊆ Q n) :
    ∃ U ∈ tour S, lap S a = lap S (orient U) := by
  let U := (vertices S).filter fun ij => a ij.1 ij.2 = 1
  have hm (i j : S) (h : i.val < j.val) : (i.val,j.val) ∈ U ↔ a i j = 1 := by
    simp [U, vertices, i.property, j.property, h]
  refine ⟨U, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
  apply LinearMap.ext
  intro x
  funext i
  rw [lap_apply, lap_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst j
    have h2 : x i + x i = 0 := by
      rw [← two_mul, show (2:ZMod 2) = 0 by decide, zero_mul]
    rw [h2,mul_zero,mul_zero]
  have hp : i.val ≠ j.val := fun he => hij (Subtype.ext he)
  have hr := a_pair (hs i.property) (hs j.property) hp
  have he : a i j = orient U i j := by
    rcases lt_or_gt_of_ne hp with h | h
    · simp only [orient, ite_eq_left h, hm i j h]
      split <;> omega
    · simp only [orient, ite_eq_right h.not_gt, hm j i h]
      split <;> omega
  rw [he]

theorem orient_ar {n : ℕ} (S : Finset ℕ) (hs : S ⊆ Q n) :
    ∃ U ∈ tour S, ∀ (r : ℕ) (Z : Quad S r), phase Z a = phase Z (orient U) := by
  obtain ⟨U,hU,hl⟩ := orient_lap S hs
  refine ⟨U,hU,fun r Z => ?_⟩
  unfold phase
  rw [hl]

end BY
end

-- FourierOrth
namespace BY
open scoped Classical
variable {S : Finset ℕ} {r : ℕ}

private theorem walsh_witness (A : Table S r) (hA : A ≠ 0) :
    ∃ W : Table S r, (∑ j : Fin r, pair S (W j) (A j)) = 1 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hA
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hj
  have ha : A j i = 1 := (show ∀ a : Bit, a ≠ 0 → a = 1 by decide) _ hi
  refine ⟨Pi.single j (Pi.single i 1), ?_⟩
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [pair, Pi.single_apply, ha]
  · intro k _ hk
    simp [pair, hk]

private theorem walsh_one (A : Table S r) :
    (∑ C : Table S r, ch (∑ j : Fin r, pair S (C j) (A j))) =
      if A = 0 then (2:ℝ)^(S.card*r) else 0 := by
  by_cases hA : A = 0
  · subst A
    simp only [Pi.zero_apply, pair, mul_zero, Finset.sum_const_zero, ch, ite_true,
      Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, ZMod.card,
      Fintype.card_fin, ← pow_mul]
    push_cast
    rfl
  rw [ite_eq_right hA]
  obtain ⟨W,hW⟩ := walsh_witness A hA
  let f (C : Table S r) := ch (∑ j : Fin r, pair S (C j) (A j))
  have hf (C : Table S r) : f (W+C) = -f C := by
    have he : (∑ j : Fin r, pair S ((W+C) j) (A j)) =
        (∑ j : Fin r, pair S (W j) (A j)) + ∑ j : Fin r, pair S (C j) (A j) := by
      simp only [pair, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    unfold f
    rw [he, hW, ch_add, show ch 1 = -1 by simp [ch], neg_one_mul]
  have h := Fintype.sum_bijective _ (AddGroup.addLeft_bijective W)
    (fun C => f (W+C)) f (fun _ => rfl)
  simp only [hf, Finset.sum_neg_distrib] at h
  change (∑ C, f C) = 0
  linarith only [h]

/-- The two independent table sums vanish unless both linear constraints
hold. A nonzero coordinate gives the required sign-reversing translation. -/
theorem walsh_orth (A B : Table S r) :
    (∑ Z : Table S r × Table S r,
      ch (∑ j : Fin r, (pair S (Z.1 j) (A j) + pair S (Z.2 j) (B j)))) =
      if A = 0 ∧ B = 0 then (4:ℝ)^(S.card*r) else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib, ch_add, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [walsh_one A, walsh_one B]
  by_cases ha : A = 0 <;> by_cases hb : B = 0 <;> simp [ha,hb]
  rw [← mul_pow, show (2:ℝ)*2 = 4 by norm_num]

end BY

-- WalshSum
noncomputable section
namespace BY
open scoped Classical

private def walshPairs (S : Finset ℕ) (r : ℕ) (e : Edge) :=
  (Finset.univ : Finset (Table S r × Table S r)).filter fun P =>
    (fun i => lap S e (P.1 i) + P.2 i) = 0 ∧
    (fun i => lap S e (P.2 i) + P.1 i + P.2 i) = 0

private lemma walsh_pair_iff {S : Finset ℕ} {r : ℕ} (e : Edge) (P : Table S r × Table S r) :
    P ∈ walshPairs S r e ↔
      (∀ i, P.1 i ∈ LinearMap.ker ((lap S e)^2 + lap S e + 1)) ∧
      P.2 = (fun i => lap S e (P.1 i)) := by
  obtain ⟨X,Y⟩ := P
  have h₁ : (fun i => lap S e (X i) + Y i) = 0 ↔ Y = (fun i => lap S e (X i)) := by
    simp only [funext_iff, Pi.add_apply, Pi.zero_apply, CharTwo.add_eq_zero]
    exact forall_congr' fun _ => forall_congr' fun _ => eq_comm
  simp only [walshPairs, Finset.mem_filter, Finset.mem_univ, true_and, h₁]
  rw [and_comm]
  refine and_congr_left fun h => ?_
  subst Y
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.add_apply,
    sq, mul_apply_eq_comp, one_apply_eq_self, add_right_comm, Pi.zero_apply]

private lemma walsh_pairs_card (S : Finset ℕ) (r : ℕ) (e : Edge) :
    ((walshPairs S r e).card:ℝ) = weight S e ^ r := by
  let K := LinearMap.ker ((lap S e)^2 + lap S e + 1)
  let E : ↥(walshPairs S r e) ≃ (Fin r → ↥K) :=
    { toFun := fun P i => ⟨P.val.1 i, ((walsh_pair_iff e P.val).mp P.property).1 i⟩
      invFun := fun X => ⟨(fun i => (X i).val, fun i => lap S e (X i).val),
        (walsh_pair_iff e _).mpr ⟨fun i => (X i).property, rfl⟩⟩
      left_inv := fun P => Subtype.ext (Prod.ext rfl
        ((walsh_pair_iff e P.val).mp P.property).2.symm)
      right_inv := fun _ => rfl }
  rw [weight_eq, ← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr E,
    Nat.card_fun, Nat.card_fin, Nat.cast_pow]

theorem walsh_sum_edge (S : Finset ℕ) (r : ℕ) (e : Edge) :
    (∑ Z : Quad S r, ch (phase Z e)) = (4:ℝ)^(S.card*r) * weight S e ^ r := by
  have h (P : Table S r × Table S r) :
      (∑ Z : Table S r × Table S r, ch (phase (P,Z) e)) =
      if (fun i => lap S e (P.1 i) + P.2 i) = 0 ∧
         (fun i => lap S e (P.2 i) + P.1 i + P.2 i) = 0
      then (4:ℝ)^(S.card*r) else 0 :=
    walsh_orth (fun i => lap S e (P.1 i) + P.2 i)
      (fun i => lap S e (P.2 i) + P.1 i + P.2 i)
  rw [Fintype.sum_prod_type]
  simp_rw [h]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact congrArg (fun z => (4:ℝ)^(S.card*r) * z) (walsh_pairs_card S r e)

theorem walsh_sum (S : Finset ℕ) (r : ℕ) (U : Team) :
    (∑ Z : Quad S r, ch (phase Z (orient U))) =
      (4:ℝ)^(S.card*r) * weight S (orient U)^r :=
  walsh_sum_edge S r (orient U)

end BY
end

-- Final
namespace BY

theorem raw_comparison (ho : Oscillation) : MomentComparison := by
  apply osc_moment ho
  intro n k r S hS
  obtain ⟨U,hU,hu⟩ := orient_ar S (Finset.mem_powersetCard.mp hS).1
  exact cancel_local S r (walsh_sum_edge S r) ⟨U,hU,hu r⟩ uniform_sign

theorem by12_of_oscillation (ho : Oscillation) : (open scoped Classical in
let rows := fun n : ℕ => (Finset.range n).filter fun q =>
  n < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (n-q) ∧ Odd (n-q)
let a := fun i j : ℕ => if ∃ x : ℕ, x < j ∧ (x*x) % j = i % j then (0:ℕ) else 1
let pass := fun (S : Finset ℕ) (e : ℕ → ℕ → ℕ) =>
  let mul := fun (V : Finset ℕ) => S.filter fun i =>
    Odd (∑ j ∈ S.erase i, e i j * (if (i ∈ V ↔ j ∈ V) then 0 else 1))
  ∀ V ∈ S.powerset, V.Nonempty → ∃ i ∈ S,
    Odd ((if i ∈ mul (mul V) then 1 else 0) + (if i ∈ mul V then 1 else 0) + (if i ∈ V then 1 else 0) : ℕ)
let fair := fun (S : Finset ℕ) =>
  let F := ((S ×ˢ S).filter fun ij => ij.1 < ij.2).powerset
  let G := F.filter fun U => pass S (fun i j =>
    if i < j then (if (i,j) ∈ U then 1 else 0) else (if (j,i) ∈ U then 0 else 1))
  (G.card:ℝ)/F.card
∀ c η ε : ℝ, 0 < c → 0 < η → η < 1/2 → 0 < ε →
∃ N k₀ : ℕ, 3 ≤ N ∧ ∀ n k : ℕ, N ≤ n → Even n → k₀ ≤ k → Odd k →
  (k:ℝ) ≤ (n:ℝ)^(1/2-η) →
  let Q := (rows n).filter fun q => q % 8 = 3
  c*n ≤ (Q.card:ℝ)*(Real.log n)^2 → k ≤ Q.card →
  let F := Q.powersetCard k
  |(((F.filter fun S => pass S a).card:ℝ) - ∑ S ∈ F, fair S)| < ε*F.card) :=
  by12_of_moments (raw_comparison ho)

end BY
