import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M050
import Conjectures.Erdos.MerelAllDimensions.M063

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.Seed.Uncrossing.PatchLemma
section
open Finset
open Fintype (card)
theorem Int.exists_modEq_sum_neg_two_pow (b : ℕ) (a : ℤ) : ∃ digit : Fin b → ℤ,
    (∀ i, digit i ∈ ({0, 1} : Set ℤ)) ∧ a ≡ ∑ d : Fin b, (-2) ^ d.1 * digit d [ZMOD 2 ^ b] := by
  induction b generalizing a with
  | zero => simp [Int.modEq_one]
  | succ b ih =>
    obtain ⟨digit, mem, rest⟩ := ih (-(a / 2))
    refine ⟨Fin.cons (a % 2) digit, Fin.cases a.emod_two_eq_zero_or_one mem, ?_⟩
    calc a = a % 2 - 2 * -(a / 2) := by omega
      _ ≡ a % 2 - 2 * ∑ d : Fin b, (-2) ^ d.1 * digit d [ZMOD 2 ^ (b + 1)] :=
          pow_succ' (2 : ℤ) b ▸ rest.mul_left'.sub_left _
      _ = _ := by simp [Fin.sum_univ_succ, pow_succ', mul_sum, mul_assoc, sub_eq_add_neg]
theorem Fintype.card_sigma_le {α : Type*} {β : α → Type*} [Fintype α] [∀ a, Fintype (β a)]
    {n : ℕ} (h : ∀ a, card (β a) ≤ n) : card (Sigma β) ≤ card α * n :=
  Fintype.card_sigma.trans_le (sum_le_card_nsmul _ _ _ fun a _ => h a)
namespace PlaneNet
variable {P a n q r : ℕ}
noncomputable def potential : Multiset (Sym2 (Fin P)) →+ ℕ :=
  ∑ I : Fin P × Fin P, cutSize (.Icc I.1 I.2)
theorem card_le_of_count_le {m : Multiset (Sym2 (Fin P))} {w : ℕ} (rare : ∀ e, m.count e ≤ w) :
    m.card ≤ (P + 1) ^ 2 * w := by
  grw [← Multiset.sum_count_eq_card fun e _ => mem_univ e, rare, sum_const, card_univ, Sym2.card,
    Nat.choose_le_pow, Fintype.card_fin, smul_eq_mul]
theorem potential_le {m : Multiset (Sym2 (Fin P))} {w : ℕ} (few : ∀ v, degree v m ≤ w) :
    potential m ≤ P ^ 3 * w := by
  have leave (S) : cutSize S m ≤ (∑ v, degree v) m := apply_le_of_chords fun u v _ => by
    grw [AddMonoidHom.finsetSum_apply, ← single_le_sum (by simp) (mem_univ u)]
    simp
    grind
  simp only [potential, AddMonoidHom.finsetSum_apply] at leave ⊢
  grw [leave, few]
  simp [pow_succ, mul_assoc]
section Cycle
variable {m₀ : Multiset (Sym2 (Fin 4))} (thin : m₀ ∈ thinCycles n) {c : Fin 4 → Fin P}
  (hc : StrictMono c)
include thin
theorem apply_add_le_of_mem_thinCycles (Φ : Multiset (Sym2 (Fin 4)) →+ ℕ) {δ : ℕ}
    (gap : ∀ p, Φ (sides p) + δ ≤ Φ diagonals) : Φ m₀ + n * δ ≤ Φ (n • diagonals) := by
  obtain ⟨κ, few : ∑ p, κ p ≤ n, rfl⟩ := thin
  obtain ⟨t, ht⟩ := exists_add_of_le (le_of_add_le_right (gap 0))
  have side (p) : Φ (sides p) ≤ t := by linarith [gap p]
  simp only [map_sum, map_nsmul, smul_eq_mul]
  grw [side, ← sum_mul, few, ht, mul_add, add_comm]
include hc
theorem degree_cycle_le (v) : degree v (mapEnds c m₀) ≤ degree v (mapEnds c (n • diagonals)) := by
  have order : c 0 < c 1 ∧ c 1 < c 2 ∧ c 2 < c 3 := by simp [hc.lt_iff_lt]
  have side (p) : degree v (mapEnds c (sides p)) ≤ degree v (mapEnds c diagonals) := by
    fin_cases p <;> simp [-Multiset.singleton_add] <;> grind
  exact apply_add_le_of_mem_thinCycles (δ := 0) thin ((degree v).comp (mapEnds c)) side
theorem potential_cycle_add_le :
    potential (mapEnds c m₀) + n ≤ potential (mapEnds c (n • diagonals)) := by
  have order : c 0 < c 1 ∧ c 1 < c 2 ∧ c 2 < c 3 := by simp [hc.lt_iff_lt]
  have le (p u v) :
      cutSize (.Icc u v) (mapEnds c (sides p)) ≤ cutSize (.Icc u v) (mapEnds c diagonals) := by
    fin_cases p <;> simp [-Multiset.singleton_add] <;> grind
  have gap (p : Fin 2) : potential (mapEnds c (sides p)) < potential (mapEnds c diagonals) := by
    simp only [potential, AddMonoidHom.finsetSum_apply]
    let I := (c p.castSucc.castSucc, c p.succ.castSucc)
    refine sum_lt_sum (fun _ _ => le ..) ⟨I, mem_univ _, ?_⟩
    fin_cases p <;> simp [I, hc.le_iff_le, -Multiset.singleton_add]
  simpa only [mul_one] using!
    apply_add_le_of_mem_thinCycles (δ := 1) thin (potential.comp (mapEnds c)) gap
end Cycle
theorem exists_diagonals_or_isNonCrossing (n : ℕ) (m : Multiset (Sym2 (Fin P))) :
    (∃ c, StrictMono c ∧ ∃ m', m = mapEnds c (n • diagonals) + m') ∨
      ∃ m₁ m₂, m = m₁ + m₂ ∧ IsNonCrossing m₁ ∧ m₂.card ≤ (P + 1) ^ 2 * n := by
  by_cases planar : IsNonCrossing (m.filter (n ≤ m.count ·))
  ·
    exact .inr ⟨_, _, (m.filter_add_not _).symm, planar,
      card_le_of_count_le (by grind [Multiset.count_filter])⟩
  obtain ⟨u, v, u', v', _, _, _, first, second⟩ : ∃ u v u' v', u < v ∧ v < u' ∧ u' < v' ∧
      n ≤ m.count s(u, u') ∧ n ≤ m.count s(v, v') := by
    grind [IsNonCrossing, Multiset.mem_filter]
  have contained : n • ({s(u, u')} + {s(v, v')}) ≤ m := Multiset.le_iff_count.2 fun e => by
    simp [Multiset.count_singleton, -Multiset.singleton_add]
    grind
  exact .inl ⟨![u, v, u', v'], by simp [Fin.strictMono_iff_lt_succ, Fin.forall_fin_succ, *],
    le_iff_exists_add.1 (by simpa [Multiset.map_nsmul] using contained)⟩
variable {D : Type} [Fintype D] {Q : ℤ} {N N' M b k t : ℕ} {F G g : (Fin q → D) → ℤ}
def IsSumOfPlanarCounts (Q : ℤ) (b N M q : ℕ) (F : (Fin q → D) → ℤ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (e : J → ℕ) (g : J → (Fin q → D) → ℤ), card J ≤ 2 ^ N ∧
    (∀ ν, e ν < b ∧ IsPlanarCount q q (g ν) ∨ e ν ≤ 1 ∧ IsPlanarCount M q (g ν)) ∧
      ∀ x, F x ≡ ∑ ν, (-2) ^ e ν * g ν x [ZMOD Q]
theorem IsSumOfPlanarCounts.sum {ι : Type} [Fintype ι] {F : ι → _}
    (h : ∀ i, IsSumOfPlanarCounts Q b N M q (F i)) (few : card ι ≤ 2 ^ k) (le : k + N ≤ N')
    (eq : ∀ x, G x ≡ ∑ i, F i x [ZMOD Q]) : IsSumOfPlanarCounts Q b N' M q G := by
  choose J _ e g (card_le : ∀ i, card (J i) ≤ 2 ^ N) fills sum_eq using h
  refine ⟨Sigma J, inferInstance, _, _, ?_, fun ν => fills ν.1 ν.2,
    fun x => by grw [eq, sum_eq, Fintype.sum_sigma]⟩
  grw [Fintype.card_sigma_le card_le, few, ← le, pow_add]
theorem IsPlanarCount.isSumOfPlanarCounts (h : IsPlanarCount M q g) {μ : ℤ} (small : |μ| ≤ 2 ^ k)
    (le : k + 2 ≤ N) : IsSumOfPlanarCounts Q b N M q (μ * g ·) := by
  obtain ⟨a, a_le, rfl⟩ : ∃ a : ℕ, a ≤ 3 * 2 ^ k ∧ μ = a + 2 ^ k * -2 :=
    ⟨(μ + 2 ^ k * 2).toNat, by zify; grind, by grind⟩
  have few : a + 2 ^ k ≤ 2 ^ N := by
    grw [← le]
    grind
  let e : Fin a ⊕ Fin (2 ^ k) → ℕ := Sum.elim 0 1
  have le_one (ν) : e ν ≤ 1 := by cases ν <;> simp [e]
  refine ⟨_, inferInstance, e, fun _ => g, by simpa, (.inr ⟨le_one ·, h⟩), fun x => ?_⟩
  simp [e, add_mul, mul_assoc]
open Classical in
theorem IsPlanarContraction.isSumOfPlanarCounts (h : IsPlanarContraction .univ q q F)
    (hb : b ≤ 2 ^ t) : IsSumOfPlanarCounts (2 ^ b) b (t * q) M q F := by
  obtain ⟨Γ, T, vertices, -, rfl⟩ := h
  choose digit mem expand using Int.exists_modEq_sum_neg_two_pow b
  let T' (d : Γ.Vertex → Fin b) (u l) := digit (T u l) (d u)
  let g (d) := Γ.signature (T' d)
  have filled (d) : IsPlanarCount q q (g d) := ⟨Γ, T' d, vertices, fun _ _ => mem .., rfl⟩
  let e (d : Γ.Vertex → Fin b) := ∑ u, (d u).1
  have few : card {d // e d < b} ≤ 2 ^ (t * q) := by
    grw [Fintype.card_subtype_le, Fintype.card_fun, Fintype.card_fin, hb, vertices, pow_mul]
  refine ⟨_, _, (e ·.1), (g ·.1), few, fun d => .inl ⟨d.2, filled d⟩, fun x => ?_⟩
  have vanishes (d : {d // ¬e d < b}) : 2 ^ b ∣ (-2) ^ e d * g d x :=
    .mul_right (pow_dvd_pow_of_dvd_of_le (by simp) (not_lt.1 d.2)) _
  calc Γ.signature T x
    _ ≡ Γ.signature (fun u l => ∑ i : Fin b, (-2) ^ i.1 * digit (T u l) i) x [ZMOD 2 ^ b] :=
        .sum fun _ _ => .prod fun _ _ => expand _
    _ = ∑ d, (-2) ^ e d * g d x := by
        simp [g, T', e, PlaneGraph.signature, prod_univ_sum, prod_mul_distrib, mul_sum,
          prod_pow_eq_pow_sum, sum_comm (γ := Γ.Edge → D)]
    _ ≡ _ [ZMOD 2 ^ b] := by
        grw [← Fintype.sum_subtype_add_sum_subtype (e · < b),
          (dvd_sum fun d _ => vanishes d).modEq_zero_int, add_zero]
theorem IsSumOfPlanarCounts.exists_add_mul {Q' : ℤ} (h : IsSumOfPlanarCounts Q b N M q G)
    (dvd : Q' ∣ Q) (le : N ≤ N') :
    ∃ y : _ → ℤ, IsSumOfPlanarCounts 0 b N' M q fun x => Q' * y x + G x := by
  obtain ⟨J, _, e, g, few, kinds, congruent⟩ := h
  choose y (eq : ∀ x, ∑ ν, (-2) ^ e ν * g ν x - G x = Q' * y x) using
    fun x => dvd.trans (congruent x).dvd
  exact ⟨y, J, _, e, g, by grw [few, le], kinds, fun x => by simp [← eq]⟩
theorem IsPlanarCount.exists_digits (grid : IsPlanarCount M q F) (hb : 0 < b)
    (sums : ∀ μ, IsSumOfPlanarCounts (2 ^ b) b N M q (μ * F ·)) :
    ∃ z : ℕ → _ → ℤ, (∀ j < b, IsSumOfPlanarCounts 0 b (N + 4) M q ((-2) ^ b * z j ·)) ∧
      ∀ x, F x = ∑ j ∈ range b, (-2) ^ j * z j x := by
  have round (j : ℕ) : ∃ y : _ → ℤ, (j = 0 → y = F) ∧ (j = b → y = 0) ∧
      IsSumOfPlanarCounts 0 b (N + 2) M q fun x => (-2) ^ b * y x + -(-2) ^ (b - j) * F x := by
    have small (μ) (le : |μ| ≤ 2 ^ 0) : IsSumOfPlanarCounts 0 b (N + 2) M q (μ * F ·) :=
      grid.isSumOfPlanarCounts le le_add_self
    obtain rfl | first := eq_or_ne j 0
    · exact ⟨F, by simpa [hb.ne] using small 0⟩
    obtain rfl | last := eq_or_ne j b
    · exact ⟨0, by simpa [first] using small (-1)⟩
    obtain ⟨y, exact⟩ := (sums (-(-2) ^ (b - j))).exists_add_mul (Q' := (-2) ^ b)
      (pow_dvd_pow_of_dvd (by simp) b) (N.le_add_right 2)
    exact ⟨y, by omega, by omega, exact⟩
  choose y first last short using round
  let error (j x) := (-2) ^ b * y j x + -(-2) ^ (b - j) * F x
  let z (j x) := y j x + 2 * y (j + 1) x
  refine ⟨z, fun j lt => ?_, fun x => ?_⟩
  ·
    have three (x) : (-2) ^ b * z j x = error j x + error (j + 1) x + error (j + 1) x := by
      simp only [z, error, show b - j = b - (j + 1) + 1 by omega]
      ring
    exact .sum (k := 2) (fun s => short (![j, j + 1, j + 1] s)) (by simp) (by omega)
      fun x => by simp [three, error, Fin.sum_univ_three]
  ·
    calc F x = ∑ j ∈ range b, ((-2) ^ j * y j x - (-2) ^ (j + 1) * y (j + 1) x) := by
          simp [sum_range_sub' fun j : ℕ => (-2) ^ j * y j x, first, last]
      _ = _ := sum_congr rfl fun j _ => by ring
section Uncrossing
variable {m m' : Multiset (Sym2 (Fin P))}
variable (D) in
def NetworksAreSumsOfPlanarCounts (b N q : ℕ) (m : Multiset (Sym2 (Fin P))) : Prop :=
  ∀ T : (Fin P → Option D) → ℤ, IsNetwork m T → ∀ μ : ℤ,
    IsSumOfPlanarCounts (2 ^ b) b N ((2 * P + 1) ^ 2) q fun x => μ * T (legInputs P x)
theorem NetworksAreSumsOfPlanarCounts.add (splits : NetworksAreSumsOfPlanarCounts D b N q m)
    (le : m'.card + N ≤ N') :
    NetworksAreSumsOfPlanarCounts D b N' q (m + m') := by
  classical
  intro T h μ
  obtain ⟨U, network, rfl⟩ := (isNetwork_add_iff codesBits_bitsAt).1 h
  have fixed (z) : IsNetwork m fun x => U fun v => (x v, bitsAt (endsOf m') v z) :=
    network.comp fun v a => (a, bitsAt (endsOf m') v z)
  exact .sum (fun z => splits _ (fixed z) μ) (few := by simp) le (by simp [mul_sum])
variable (hq : q ∈ Set.Ioc 0 P) (wide : 2 ^ n ≤ card D)
  (inputs : card (Fin 4 → Option D × Fin (2 ^ n)) ≤ 2 ^ k) (crossing : HasThinApproximation a r k b)
include hq wide inputs crossing
theorem networksAreSumsOfPlanarCounts_of_thinCycles {c : Fin 4 → Fin P} (hc : c.Injective)
    (few : ∀ v, degree v m ≤ n) (many : 4 * k + 3 ≤ N) (le : 3 * r + N ≤ N')
    (cycles : ∀ m₀ ∈ thinCycles (a + r), NetworksAreSumsOfPlanarCounts D b N q
      (mapEnds c m₀ + m)) :
    NetworksAreSumsOfPlanarCounts D b N' q (mapEnds c ((a + r) • diagonals) + m) := by
  rw [add_nsmul, map_add, add_right_comm]
  refine .add (N := r + N) ?_ (by simp; lia)
  classical
  intro T h μ
  obtain ⟨Φ, U, crossed, rfl : T = Φ U, plug⟩ := h.exists_exchange few hc
  obtain ⟨ι, _, Y, μ', X, Z, count, thin, small, eq⟩ := crossing crossed inputs μ
  let term : Option ι → (Fin q → D) → ℤ
    | none, x => Φ X (legInputs P x)
    | some i, x => μ' i * Φ (Y i) (legInputs P x)
  have rest (y) : IsSmallNetwork P n q (Φ (if y = · then 1 else 0) ∘ legInputs P) :=
    ⟨hq, m, few, _, by simpa [← funext_iff] using plug 0 _ (isNetwork_ite (y · = ·)), rfl⟩
  let M := (2 * P + 1) ^ 2
  have grid (y) : IsPlanarCount M q _ := (rest y).isPlanarCount wide
  have expand : Φ X = ∑ y, X y • Φ (if y = · then 1 else 0) :=
    Φ.toIntLinearMap.pi_apply_eq_sum_univ X
  have error : IsSumOfPlanarCounts (2 ^ b) b N M q (term none) :=
    .sum (fun y => (grid y).isSumOfPlanarCounts (small y) le_rfl) inputs (by lia)
      (by simp [term, expand])
  have cycle (i) : IsSumOfPlanarCounts (2 ^ b) b N M q (term (some i)) := by
    obtain ⟨m₀, thin, network⟩ := thin i
    exact cycles m₀ thin _ (plug m₀ (Y i) network) (μ' i)
  refine .sum (F := term) (k := r) (Option.rec error cycle) (by simpa using count) le_rfl
    fun x => ?_
  have mapped : μ * Φ U (legInputs P x) = ∑ s, term s x + 2 ^ b * Φ Z (legInputs P x) := by
    simpa [term, -zsmul_eq_mul, -nsmul_eq_mul] using congr(Φ $eq (legInputs P x))
  simp [mapped]
theorem networksAreSumsOfPlanarCounts_of_potential_lt (hb : b ≤ 2 ^ (r * 2))
    (narrow : (P + 1) ^ 2 * (a + r) ≤ k) (few : ∀ v, degree v m ≤ n) {J : ℕ}
    (low : potential m < (a + r) * J) (many : 3 * r * J + (4 * k + 3) ≤ N) :
    NetworksAreSumsOfPlanarCounts D b N q m := by
  induction J generalizing m N with
  | zero => simp at low
  | succ J ih =>
  obtain ⟨c, hc, m₁, rfl⟩ | ⟨m₁, m₂, rfl, planar, rare⟩ :=
    exists_diagonals_or_isNonCrossing (a + r) m
  ·
    have cycles (m₀) (thin : m₀ ∈ thinCycles (a + r)) :
        NetworksAreSumsOfPlanarCounts D b (3 * r * J + (4 * k + 3)) q (mapEnds c m₀ + m₁) :=
      ih (fun v => by grw [map_add, degree_cycle_le thin hc, ← map_add, few])
        (by grind [potential_cycle_add_le thin hc]) le_rfl
    have others (v) : degree v m₁ ≤ n := by grw [← few v, map_add, ← le_add_self]
    exact networksAreSumsOfPlanarCounts_of_thinCycles hq wide inputs crossing hc.injective others
      le_add_self (by lia) cycles
  ·
    have leaving (v) : cutSize {v} m₁ ≤ n := by
      grw [cutSize_le_degree, ← few v, map_add, ← le_self_add]
    have trees : NetworksAreSumsOfPlanarCounts D b (r * 2 * q) q m₁ := fun T h μ =>
      have tree := h.isPlanarContraction_of_isNonCrossing planar leaving wide hq
      (tree.const_mul μ).isSumOfPlanarCounts hb
    have digits : r * 2 * q ≤ k := by
      grw [hq.2, ← narrow]
      lia
    exact trees.add (by lia : m₂.card + r * 2 * q ≤ N)
end Uncrossing
theorem eventually_isSumOfPlanarCounts {K : Type} [Field K] [NumberField K]
    (h : ¬Tensor.HasNonTreeFunctional K) (P C : ℕ) :
    ∀ᶠ n in Filter.atTop, ∀ (D : Type) [Fintype D],
      card D ∈ Set.Icc (2 ^ n) (2 ^ (3 * n)) → ∀ q (f : (Fin q → D) → ℤ),
        IsSmallNetwork P n q f → ∀ b ≤ C * n, ∀ μ : ℤ,
          IsSumOfPlanarCounts (2 ^ b) b (100 * n) ((2 * P + 1) ^ 2) q (μ * f ·) := by
  let L := (P + 1) ^ 2 * (P ^ 3 + 1)
  have L_pos : 0 < L := by positivity
  filter_upwards [(Nat.tendsto_div_const_atTop L_pos.ne').eventually
    ((eventually_hasThinApproximation h ((20 + C) * (2 * L))).and
      (Filter.eventually_gt_atTop (C * (2 * L))))]
    with n ⟨crossings, large⟩
  rintro D _ ⟨wide, short⟩ q f ⟨hq, m, few, T, network, rfl⟩ b hb
  set r := n / L
  have le_n : L * r ≤ n := n.mul_div_le L
  replace large : C * (2 * L) < r := large
  have narrow : (P + 1) ^ 2 * (P ^ 3 * r + r) ≤ 20 * n := by lia
  have n_le : n ≤ 2 * L * r := by
    grw [show n < L * (r + 1) from Nat.lt_mul_div_succ n L_pos, show r + 1 ≤ 2 * r by omega]
    lia
  have n_pos : 0 < n := (Nat.mul_pos L_pos large.pos).trans_le le_n
  have inputs : card (Fin 4 → Option D × Fin (2 ^ n)) ≤ 2 ^ (20 * n) := by
    simp only [Fintype.card_pi_const, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    ((try simp only [← pow_add, ← pow_mul, one_mul, mul_one]); (with_reducible apply Cost.le_two_pow_of_exponent_le); (focus (repeat' (with_reducible (first | exact le_rfl | assumption | apply Cost.add_le_two_pow_max_add_one | apply Cost.log_mul | apply Cost.log_pow | exact Nat.lt_two_pow_self.le)))); lia)
  have bits : 20 * n + b ≤ (20 + C) * (2 * L) * r := by grw [hb, mul_assoc, ← n_le, add_mul]
  have crossing : HasThinApproximation (P ^ 3 * r) r (20 * n) b := crossings _ _ _ (by lia) bits
  have digits := calc b ≤ C * (2 * L) * r := by grw [hb, n_le, mul_assoc C]
    _ ≤ 2 ^ (r * 2) := by grw [large, pow_mul, ← r.lt_two_pow_self, sq]
  have low := calc potential m ≤ P ^ 3 * (2 * L * r) := by grw [potential_le few, n_le]
    _ < (P ^ 3 * r + r) * (2 * L) := by linarith [Nat.mul_pos L_pos large.pos]
  have many : 3 * r * (2 * L) + (4 * (20 * n) + 3) ≤ 100 * n := by linarith
  exact networksAreSumsOfPlanarCounts_of_potential_lt hq wide inputs crossing digits narrow few low
    many T network
end PlaneNet
end

-- New.Seed.VertexReduction.PatchReplacement
section
open Finset Circuit AddMonoidAlgebra
open Fintype (card)
open Matrix (vecCons)
namespace PlaneNet
open Weight
variable {A D : Type} {c e n m t h N V X Y M ℓ : ℕ}
abbrev labelAsName {Λ A D L : Type} : Dart (Λ ⊕ A) × D × L → Dart (Λ ⊕ L) :=
  fun (d, _, l) => renameEdges (fun _ => l) d
abbrev EdgeCertificate (N : ℕ) := Bool → Fin N × Fin N
section
open VertexModel
open Classical in
theorem FormsDiscs.exists_certified [NeZero N]
    {𝒮 : VertexModel (Fin (e + 1) ⊕ A) D} (discs : FormsDiscs 𝒮.darts)
    (small : ∀ x m, 𝒮.IsConfiguration x m → 4 * m.card + e + 1 < N)
    (deg : ∀ s, (𝒮.lettersAt s).length ≤ 4) {R : Type} [CommRing R] (entry : 𝒮.Site → R) :
    ∃ Valid : 𝒮.LabelledSite (EdgeCertificate N) Unit → Prop,
      FormsDiscs (fun u : Subtype Valid => u.1.letters.1.map labelAsName) ∧
      ∀ x, (𝒮.labelled _ Unit).partitionFunction (fun u => if Valid u then entry u.site else 0)
        (labelledLegs x) = 𝒮.partitionFunction entry x := by
  let read (d : Dart (EdgeCertificate N)) : ℕ × ℕ := (d.1 d.2).map (↑) (↑)
  let Valid (u : 𝒮.LabelledSite (EdgeCertificate N) Unit) :=
    PassesPlanarityTest read (u.letters.1.map labelAsName)
  refine ⟨Valid, formsDiscs_of_passes Subtype.prop, fun x => ?_⟩
  let Passes (K : Finset 𝒮.Site) (w : A → EdgeCertificate N) :=
    ∀ m ∈ K.1.map 𝒮.darts, PassesPlanarityTest (read ∘ Prod.map w id) m
  have certified (K : Finset _) (hK : 𝒮.IsConfiguration x K.1) : ∃ w, ∀ w', Passes K w' ↔
      AgreeOn (dartsOf (K.1.map 𝒮.darts)) (certifiedState (read ∘ Prod.map w' id))
        (certifiedState (read ∘ Prod.map w id)) := by
    obtain ⟨c, le, passes⟩ := discs.exists_passes_iff hK.closesInside
    have lt (d) : time (c d) < N := by
      grw [le, card_dartsOf_le (by simpa [darts]), small _ _ hK]
    let w (a) : EdgeCertificate N := fun b =>
      (⟨(c (a, b)).1, by grind⟩, ⟨(c (a, b)).2, by grind⟩)
    exact ⟨w, fun _ => passes _⟩
  choose! w passes using certified
  have valid_iff {K : Finset 𝒮.Site} (y : K → Unit) (w) :
      (∀ u ∈ univ.map (labelling deg y w), Valid u) ↔ Passes K w := by
    have renamed (s : K) : (labelling deg y w s).letters.1.map labelAsName =
        (𝒮.darts s).map (renameEdges w) := by simp [labelling, ShortList.map, darts]
    simp only [forall_mem_map, mem_univ, forall_const, Valid, renamed, passes_map, Passes,
      Multiset.forall_mem_map_iff]
    exact Subtype.forall
  have unique (K : Finset _) (hK : 𝒮.IsConfiguration x K.1) (y' : K → Unit) (w')
      (valid : ∀ u ∈ univ.map (labelling deg y' w'), Valid u) :
      labelling deg y' w' = labelling deg default (w K) := by
    refine labelling_congr deg _ fun s a b mem => funext fun b' => ?_
    have states : read (w' a, b') = read (w K a, b') :=
      (passes K hK w').1 ((valid_iff ..).1 valid) (.inr a, b) (by simpa using ⟨s, s.2, mem⟩) b'
    exact Fin.val_injective.prodMap Fin.val_injective states
  have bij := discs.formsMaps.bijOn_labelling deg (Θ := (∀ u ∈ ·, Valid u))
    (fun K hK => (valid_iff ..).2 ((passes K hK _).2 fun _ _ _ => rfl)) unique
  calc _ = ∑ J : Finset _ with (𝒮.labelled _ Unit).IsConfiguration (labelledLegs x) J.1 ∧
          ∀ u ∈ J, Valid u, ∏ u ∈ J, entry u.site := by
        simp only [partitionFunction, prod_ite_zero, ← sum_filter, filter_filter]
    _ = 𝒮.partitionFunction entry x := .symm <| bij.sum_filter_eq fun K _ => by
        rw [prod_map, ← prod_coe_sort K]
        rfl
theorem card_labelledSite_le {L : Type} [Fintype L] (𝒮 : VertexModel (Fin (e + 1) ⊕ A) D) :
    card (𝒮.LabelledSite L Unit) ≤ card 𝒮.Site * (card L + 1) ^ 4 :=
  calc _ ≤ card (𝒮.Site × ShortList L) :=
        Fintype.card_le_of_injective (fun u => (u.site, u.letters.map (·.2.2))) fun _ _ eq =>
          LabelledSite.eq_of_labels_eq (congrArg Prod.fst eq) rfl (congrArg Prod.snd eq)
    _ ≤ _ := by grw [Fintype.card_prod, card_subtype_length_le]
theorem FormsDiscs.exists_discModel_of_card_le [NeZero N] [Fintype A] [Fintype D]
    {𝒮 : VertexModel (Fin (e + 1) ⊕ A) D} (discs : FormsDiscs 𝒮.darts)
    (small : ∀ x m, 𝒮.IsConfiguration x m → 4 * m.card + e + 1 < N)
    (deg : ∀ s, (𝒮.lettersAt s).length ≤ 4) (names : e + 1 + N ^ 4 ≤ 2 ^ t)
    (data : (card A + 1) * (card D * N ^ 4) ≤ 2 ^ (t ^ 4 + 1))
    (sites : card 𝒮.Site * (N ^ 4 + 1) ^ 4 ≤ 2 ^ (t ^ 4 / 4))
    {a : 𝒮.Site → ℤ} (ha : ∀ s, a s ∈ ({0, 1} : Set ℤ)) {σ : 𝒮.Site → Exponent (c + 2)}
    (abs_le : ∀ s i, |σ s i| ≤ (2 ^ t : ℕ))
    (paid : ∀ s, (2 * t ^ 4 : ℕ) ≤ σ s 0 + σ s 1) (bit : Bool ↪ D) :
    ∃ 𝒟 : DiscModel e t c, ∀ x,
      𝒟.value x = 𝒮.partitionFunction (fun s => a s • term (σ s)) (bit ∘ x) := by
  classical
  let L := EdgeCertificate N
  have labels : card L = N ^ 4 := by simp [L, ← sq, ← pow_mul]
  let entry (s) := a s • term (σ s)
  obtain ⟨Valid, certified, value_eq⟩ := discs.exists_certified small deg entry
  let 𝒯 := 𝒮.labelled L Unit
  obtain ⟨write, bit_eq⟩ : ∃ write : Option A × D × L ↪ Bits (t ^ 4 + 1),
      ∀ b, write (none, bit b, Classical.arbitrary L) = constantString b := by
    obtain ⟨f⟩ : Nonempty (Option A × D × L ↪ Bits (t ^ 4 + 1)) :=
      Function.Embedding.nonempty_of_card_le (by simpa [labels])
    let old (b) := f (none, bit b, Classical.arbitrary L)
    obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm _, ∀ b, π (old b) = constantString b :=
      Equiv.Perm.exists_extending_pair old _ (fun _ => by simp [old]) constantString.injective
    exact ⟨f.trans π.toEmbedding, hπ⟩
  let f := fun ((d, a) : Dart (Fin (e + 1) ⊕ A) × D × L) =>
    (labelAsName (d, a), write (d.1.getRight?, a))
  have injective : f.Injective := by
    rintro ⟨⟨_ | _, _⟩, _⟩ ⟨⟨_ | _, _⟩, _⟩ <;> simp +contextual [f, labelAsName]
  let 𝒰 : VertexModel _ _ :=
    { Site := {s : 𝒯.Site // Valid s ∧ a s.site = 1}
      lettersAt s := (𝒯.lettersAt s).map f }
  let 𝒟 : DiscModel e t c :=
    { Name := L, vertexModel := 𝒰
      card_edge := by rwa [labels]
      card_site := by grw [Fintype.card_subtype_le, card_labelledSite_le, labels, sites]
      formsDiscs := certified.comp (.map id fun _ => And.left) fun _ => List.map_map
      length_le s := by simpa [𝒰, 𝒯] using s.1.letters.length_le
      exponent s := σ s.1.site
      abs_le _ := abs_le _
      cost_le _ := mod_cast paid _ }
  let entry' (u : 𝒯.Site) := if Valid u then entry u.site else 0
  have same (s : 𝒰.Site) : 𝒟.table s = entry' s.1 := by simp [𝒟, entry', entry, s.2]
  have kept (u) (ne : entry' u ≠ 0) : Valid u ∧ a u.site = 1 :=
    (ite_ne_right_iff.1 ne).imp_right fun ne => (ha _).resolve_left (left_ne_zero_of_smul ne)
  refine ⟨𝒟, fun x => ?_⟩
  calc 𝒟.value x
    _ = 𝒯.partitionFunction entry' (labelledLegs (bit ∘ x)) :=
        discs.formsMaps.labelled.partitionFunction_eq_of_injective Subtype.val injective
          (comm := fun _ => rfl) (legs := by simp [f, labelAsName, labelledLegs, bit_eq])
          (letters := fun _ => rfl) Subtype.val_injective same
          (dropped := fun _ _ u _ ne => ⟨⟨u, kept u ne⟩, rfl⟩)
    _ = 𝒮.partitionFunction entry (bit ∘ x) := value_eq _
end
section Contractions
variable [Fintype D]
open Classical in
theorem Exponent.exists_sum_eq {U : Type} [Fintype U] [Nonempty U] {τ : Exponent (c + 2)}
    (paid : h * card U ≤ τ 0 + τ 1) (bounded : ∀ i, |τ i| ≤ Y) :
    ∃ σ : U → Exponent (c + 2), ∑ u, σ u = τ ∧ ∀ u, (∀ i, |σ u i| ≤ 2 * Y) ∧ h ≤ σ u 0 + σ u 1 := by
  let u₀ := Classical.arbitrary U
  refine ⟨fun u => Pi.single 1 ↑h + if u = u₀ then τ - Pi.single 1 (card U * h : ℤ) else 0, ?_,
    fun u => ?_⟩
  · simp [sum_add_distrib, ← Pi.single_smul']
  · have one : h ≤ h * card U := Nat.le_mul_of_pos_right h Fintype.card_pos
    simp only [Pi.add_apply, ite_apply, Pi.sub_apply, Pi.zero_apply]
    grind [bounded 0, bounded 1, show (0 : Fin (c + 2)) ≠ 1 from Fin.zero_ne_one]
variable (h N V Y) in
def IsSumOfPlanarTerms (F : (Fin ℓ → D) → Weight (c + 2)) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (g : J → (Fin ℓ → D) → ℤ) (τ : J → Exponent (c + 2)),
    card J ≤ 2 ^ N ∧
      (∀ ν, ∃ i ≤ V, IsPlanarCount i ℓ (g ν) ∧ h * i ≤ τ ν 0 + τ ν 1 ∧ ∀ j, |τ ν j| ≤ Y) ∧
      ∀ δ, F δ = ∑ ν, g ν δ • term (τ ν)
open VertexModel in
theorem FormsDiscs.exists_discModel [Fintype A] (ht : 8 ≤ t) (hD : card D ≤ 2 ^ (3 * t ^ 4))
    {H : Type} [Fintype H] {shape : H → List (Dart (Fin (e + 1) ⊕ A))} (discs : FormsDiscs shape)
    {F : (ofShapes D shape).Site → Weight (c + 2)}
    (draws : ∀ p, IsSumOfPlanarTerms (2 * (16 * t) ^ 4) (120 * t ^ 4) (2 ^ t) (2 ^ (15 * t))
      (F ⟨p, ·⟩))
    (shapes : card H ≤ 2 ^ t ^ 4) (edges : e + 1 + card A ≤ 2 ^ t) (bit : Bool ↪ D) :
    ∃ 𝒟 : DiscModel e (16 * t) c, ∀ x,
      𝒟.value x = (ofShapes D shape).partitionFunction F (bit ∘ x) := by
  classical
  have := Nonempty.intro (bit true)
  choose T _ g τ (summands : ∀ p, card (T p) ≤ 2 ^ (120 * t ^ 4)) drawn sum_eq using draws
  choose i i_le counts cost bounded using fun ν : Sigma T => drawn ν.1 ν.2
  choose Γ table vertices_le mem count_eq using counts
  have paid (ν) : (2 * (16 * t) ^ 4 : ℕ) * card (Γ ν).Vertex ≤ τ ν.1 ν.2 0 + τ ν.1 ν.2 1 := by
    grw [vertices_le, cost]
  have card_le (ν) : card (Γ ν).Vertex ≤ 2 ^ t := (vertices_le ν).trans (i_le ν)
  have terms : card (Sigma T) ≤ 2 ^ (121 * t ^ 4) :=
    (Fintype.card_sigma_le summands).trans (by ((try simp only [← pow_add, ← pow_mul, one_mul, mul_one]); (with_reducible apply Cost.le_two_pow_of_exponent_le); (focus (repeat' (with_reducible (first | exact le_rfl | assumption | apply Cost.add_le_two_pow_max_add_one | apply Cost.log_mul | apply Cost.log_pow | exact Nat.lt_two_pow_self.le)))); lia))
  choose σ total abs_le shares using fun ν => Exponent.exists_sum_eq (paid ν) (bounded ν)
  have room : 2 * 2 ^ (15 * t) ≤ 2 ^ (16 * t) := by ((try simp only [← pow_add, ← pow_mul, one_mul, mul_one]); (with_reducible apply Cost.le_two_pow_of_exponent_le); (focus (repeat' (with_reducible (first | exact le_rfl | assumption | apply Cost.add_le_two_pow_max_add_one | apply Cost.log_mul | apply Cost.log_pow | exact Nat.lt_two_pow_self.le)))); lia)
  let weighted (ν v l) := table ν v l • term (σ ν v)
  have value (ν : Sigma T) (δ) :
      (Γ ν).signature (weighted ν) δ = g ν.1 ν.2 δ • term (τ ν.1 ν.2) := by
    rw [PlaneGraph.signature_smul, prod_term, total, count_eq]
  have copies : FormsDiscs fun ν : Sigma T => shape ν.1 := discs.comp _ fun _ => rfl
  let 𝒮 := ofShapes D (PlaneNet.substitute Γ)
  let entry (s : 𝒮.Site) := weighted s.1.1 s.1.2 (.ofFn s.2)
  have plane : FormsDiscs 𝒮.darts := (copies.substitute Γ).ofShapes
  have legs : e + 1 ≤ 2 ^ t := le_of_add_le_left edges
  have old_names : card A ≤ 2 ^ t := le_of_add_le_right edges
  have short : t ≤ t ^ 4 := Nat.le_self_pow four_ne_zero t
  let N := 2 ^ (2 * t + 7)
  have old : card (Dart (Fin (e + 1) ⊕ A)) ≤ 2 ^ (t + 1) := by simpa [pow_succ]
  have few (x m) (hm : 𝒮.IsConfiguration x m) : 4 * m.card + (e + 1) + 1 ≤ N := by
    have closes : ClosesInside ((m.map (·.1)).map (PlaneNet.substitute Γ)) := by
      simpa [𝒮] using hm.closesInside
    grw [← m.card_map (·.1), copies.card_le_of_substitute Γ card_le closes]
    ((try simp only [← pow_add, ← pow_mul, one_mul, mul_one]); (with_reducible apply Cost.le_two_pow_of_exponent_le); (focus (repeat' (with_reducible (first | exact le_rfl | assumption | apply Cost.add_le_two_pow_max_add_one | apply Cost.log_mul | apply Cost.log_pow | exact Nat.lt_two_pow_self.le)))); lia)
  have names : e + 1 + N ^ 4 ≤ 2 ^ (16 * t) := by ((try simp only [← pow_add, ← pow_mul, one_mul, mul_one]); (with_reducible apply Cost.le_two_pow_of_exponent_le); (focus (repeat' (with_reducible (first | exact le_rfl | assumption | apply Cost.add_le_two_pow_max_add_one | apply Cost.log_mul | apply Cost.log_pow | exact Nat.lt_two_pow_self.le)))); lia)
  have card_edge (ν) : card (Γ ν).Edge ≤ 2 * 2 ^ t := by grw [(Γ ν).card_edge_le, card_le]
  have data : (card (A ⊕ Σ ν, (Γ ν).Edge) + 1) * (card D * N ^ 4) ≤ 2 ^ ((16 * t) ^ 4 + 1) := by
    grw [Fintype.card_sum, Fintype.card_sigma_le card_edge]
    ((try simp only [← pow_add, ← pow_mul, one_mul, mul_one]); (with_reducible apply Cost.le_two_pow_of_exponent_le); (focus (repeat' (with_reducible (first | exact le_rfl | assumption | apply Cost.add_le_two_pow_max_add_one | apply Cost.log_mul | apply Cost.log_pow | exact Nat.lt_two_pow_self.le)))); lia)
  have fillings (v) : card (Fin (PlaneNet.substitute Γ v).length → D) ≤ card D ^ 4 := by
    grw [Fintype.card_pi_const, List.length_map, PlaneGraph.length_le]
  have sites : card 𝒮.Site * (N ^ 4 + 1) ^ 4 ≤ 2 ^ ((16 * t) ^ 4 / 4) := by
    grw [Fintype.card_sigma_le fillings, Fintype.card_sigma_le card_le]
    ((try simp only [← pow_add, ← pow_mul, one_mul, mul_one]); (with_reducible apply Cost.le_two_pow_of_exponent_le); (focus (repeat' (with_reducible (first | exact le_rfl | assumption | apply Cost.add_le_two_pow_max_add_one | apply Cost.log_mul | apply Cost.log_pow | exact Nat.lt_two_pow_self.le)))); lia)
  have deg (s) : (𝒮.lettersAt s).length ≤ 4 := by simp [𝒮, PlaneGraph.length_le]
  obtain ⟨𝒟, value_eq⟩ : ∃ 𝒟 : DiscModel e (16 * t) c, ∀ x,
      𝒟.value x = 𝒮.partitionFunction entry (bit ∘ x) :=
    plane.exists_discModel_of_card_le few deg names data sites (fun _ => mem ..)
      (σ := fun s => σ s.1.1 s.1.2) (fun _ j => (abs_le _ _ j).trans (mod_cast room))
      (fun _ => shares _ _) bit
  refine ⟨𝒟, fun x => (value_eq x).trans ?_⟩
  simpa only [value, ← sum_eq] using discs.partitionFunction_substitute weighted (bit ∘ x)
theorem IsPlanarCount.exists_isSumOfPlanarTerms {f : (Fin ℓ → D) → ℤ} {b N' : ℕ}
    (grid : IsPlanarCount M ℓ f) (sums : ∀ μ, IsSumOfPlanarCounts (2 ^ b) b N M ℓ (μ * f ·))
    (hb : h * M < b) (few : b * 2 ^ (N + 4) ≤ 2 ^ N') {τ : Exponent (c + 1)}
    (hτ : ∀ i, |τ i| ≤ X) (hY : X + b + h * ℓ ≤ Y) (hV : M + ℓ ≤ V) :
    ∃ F, IsSumOfPlanarTerms h N' V Y F ∧
      ∀ δ, forget (F δ) ∈ twoAdic ∧ forget (forget (F δ)) = f δ • portTerm (h * ℓ) τ := by
  obtain ⟨z, digits, f_eq⟩ := grid.exists_digits hb.pos sums
  choose J _ e g card_le kinds sum_eq using fun j : Fin b => digits j j.2
  let credit (j : ℕ) : Exponent (c + 3) := vecCons (h * ℓ - (τ 0 - j)) (vecCons ↑(h * ℓ) τ)
  let σ (ν : Sigma J) : Exponent (c + 4) := vecCons (τ 0 - ν.1 + b - e ν.1 ν.2) (credit ν.1)
  have total (δ) : forget (∑ ν : Sigma J, g ν.1 ν.2 δ • term (σ ν)) =
      ∑ j ∈ range b, z j δ • dyadic (τ 0 - j) (credit j) :=
    calc _ = ∑ j, (∑ ν, (-2) ^ e j ν * g j ν δ) • dyadic (τ 0 - j + b) (credit j) := by
          simp [σ, Fintype.sum_sigma, sum_smul, neg_two_pow_mul_smul_dyadic, -zsmul_eq_mul]
      _ = _ := by
          simp [← Int.modEq_zero_iff.1 (sum_eq _ δ), neg_two_pow_mul_smul_dyadic, sum_range,
            -zsmul_eq_mul]
  refine ⟨_, ⟨Sigma J, inferInstance, fun ν => g ν.1 ν.2, σ, ?_, ?_, fun _ => rfl⟩,
    fun δ => ⟨?_, ?_⟩⟩
  · grw [Fintype.card_sigma_le card_le, Fintype.card_fin, few]
  ·
    rintro ⟨j, ν⟩
    have paid : σ ⟨j, ν⟩ 0 + σ ⟨j, ν⟩ 1 = h * ℓ + (b - e j ν) := by
      simp [σ, credit]
      ring
    have small (low : e j ν ≤ b) : ∀ i, |σ ⟨j, ν⟩ i| ≤ Y := by
      simp only [σ, credit, Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
      grind [hτ 0]
    obtain ⟨low, main⟩ | ⟨low, error⟩ := kinds j ν
    · exact ⟨ℓ, by lia, main, by lia, small low.le⟩
    · exact ⟨M, by lia, error, by lia, small (by lia)⟩
  ·
    rw [total]
    refine sum_mem fun j _ => zsmul_mem (S := Subring _) (Subring.subset_closure ?_) _
    exact ⟨credit j, by simp [credit]⟩
  ·
    rw [total, f_eq]
    simp [credit, sum_smul, neg_two_pow_mul_smul_dyadic, -zsmul_eq_mul]
end Contractions
open VertexModel
variable {g : ℕ} (𝒟 : DiscModel e t c)
open Classical in
theorem DiscModel.card_endLabels_and_patch_le (hc : c < t)
    (large : 32 * ((massBound g) + 1) * (192 * g + 1) ≤ t) :
    card (EndLabels 𝒟.VertexName g) ≤ 2 ^ t ^ 4 ∧ card (Patch g 𝒟.vertexName) ≤ 2 ^ t ^ 4 := by
  let Λ := Fin (e + 1)
  let N := 𝒟.VertexName
  have ht : 32 ≤ t := by lia
  have darts : card (Dart (Λ ⊕ 𝒟.Name)) ≤ 2 ^ (t + 1) := by simpa [Λ, pow_succ] using 𝒟.card_edge
  have bits : (t + 2) * (t + 5) ≤ t ^ 3 := by nlinarith [Nat.mul_le_mul_right (t * t) ht]
  have values : 2 * 2 ^ t + 1 ≤ 2 ^ (t + 2) := by grind
  have exponents : c + 2 ≤ t + 1 := by lia
  have names : card N ≤ 2 ^ t ^ 3 := by
    grw [Fintype.card_prod, card_subtype_length_le, Fintype.card_coe, Exponent.card_Icc, exponents]
    ((try simp only [← pow_add, ← pow_mul, one_mul, mul_one]); (with_reducible apply Cost.le_two_pow_of_exponent_le); (focus (repeat' (with_reducible (first | exact le_rfl | assumption | apply Cost.add_le_two_pow_max_add_one | apply Cost.log_mul | apply Cost.log_pow | exact Nat.lt_two_pow_self.le)))); lia)
  let u := (192 * g + 1) * t ^ 3
  have room : 32 * ((massBound g) + 1) * u ≤ t ^ 4 := by grw [← mul_assoc, large, ← pow_succ']
  have labels : card (VertexLabel N g) ≤ 2 ^ u := by
    rw [Fintype.card_pi_const]
    ((try simp only [← pow_add, ← pow_mul, one_mul, mul_one]); (with_reducible apply Cost.le_two_pow_of_exponent_le); (focus (repeat' (with_reducible (first | exact le_rfl | assumption | apply Cost.add_le_two_pow_max_add_one | apply Cost.log_mul | apply Cost.log_pow | exact Nat.lt_two_pow_self.le)))); lia)
  have ends : card (EndLabels N g) ≤ 2 ^ (2 * u) := by
    rw [Fintype.card_fun, Fintype.card_bool]
    ((try simp only [← pow_add, ← pow_mul, one_mul, mul_one]); (with_reducible apply Cost.le_two_pow_of_exponent_le); (focus (repeat' (with_reducible (first | exact le_rfl | assumption | apply Cost.add_le_two_pow_max_add_one | apply Cost.log_mul | apply Cost.log_pow | exact Nat.lt_two_pow_self.le)))); lia)
  have long : t + 2 ≤ u := by lia
  have members : card (LabelledVertex Λ 𝒟.Name N g) + 1 ≤ 2 ^ (32 * u) := by
    grw [Fintype.card_prod, card_subtype_length_le, Fintype.card_prod (Dart _)]
    ((try simp only [← pow_add, ← pow_mul, one_mul, mul_one]); (with_reducible apply Cost.le_two_pow_of_exponent_le); (focus (repeat' (with_reducible (first | exact le_rfl | assumption | apply Cost.add_le_two_pow_max_add_one | apply Cost.log_mul | apply Cost.log_pow | exact Nat.lt_two_pow_self.le)))); lia)
  have short (P : Patch g 𝒟.vertexName) : P.vertices.toList.length ≤ (massBound g) := by simpa using P.card_le
  refine ⟨by ((try simp only [← pow_add, ← pow_mul, one_mul, mul_one]); (with_reducible apply Cost.le_two_pow_of_exponent_le); (focus (repeat' (with_reducible (first | exact le_rfl | assumption | apply Cost.add_le_two_pow_max_add_one | apply Cost.log_mul | apply Cost.log_pow | exact Nat.lt_two_pow_self.le)))); lia), ?_⟩
  calc _ ≤ card {l : List (LabelledVertex Λ 𝒟.Name N g) // l.length ≤ (massBound g)} :=
        Fintype.card_le_of_injective (fun P => ⟨_, short P⟩) fun P P' same => Patch.ext <| by
          rw [← toList_toFinset P.vertices, Subtype.mk.inj same, toList_toFinset]
    _ ≤ _ := by
        grw [card_subtype_length_le, members]
        ((try simp only [← pow_add, ← pow_mul, one_mul, mul_one]); (with_reducible apply Cost.le_two_pow_of_exponent_le); (focus (repeat' (with_reducible (first | exact le_rfl | assumption | apply Cost.add_le_two_pow_max_add_one | apply Cost.log_mul | apply Cost.log_pow | exact Nat.lt_two_pow_self.le)))); lia)
variable (g) in
theorem DiscModel.eventually_exists_rewrite {K : Type} [Field K] [NumberField K]
    (tree : ¬Tensor.HasNonTreeFunctional K) : ∀ᶠ t in Filter.atTop,
      ∀ {c e : ℕ} (𝒟 : DiscModel e t c), c < t → ∃ 𝒟' : DiscModel e (16 * t) (c + 3), ∀ x,
        forget (𝒟'.value x) ∈ twoAdic ∧
          forget (forget (𝒟'.value x)) = 𝒟.patchValue g (2 * (16 * t) ^ 4) x := by
  classical
  let M := (2 * ((massBound g) + (massBound g) ^ 2) + 1) ^ 2
  let C := 2 * 16 ^ 4 * (M + 1)
  filter_upwards [(Filter.tendsto_pow_atTop four_ne_zero).eventually
    (eventually_isSumOfPlanarCounts tree ((massBound g) + (massBound g) ^ 2) C),
    Filter.eventually_ge_atTop (32 * ((massBound g) + 1) * (192 * g + 1))] with t splits large c e 𝒟 hc
  let n := t ^ 4
  have mass : 32 * ((massBound g) + 1) ≤ t := by lia
  have short : t ≤ n := Nat.le_self_pow four_ne_zero t
  obtain ⟨ends, few⟩ : card (EndLabels 𝒟.VertexName g) ≤ 2 ^ n ∧
      card (Patch g 𝒟.vertexName) ≤ 2 ^ n := 𝒟.card_endLabels_and_patch_le hc large
  let D := Bits (n + 1) × EndLabels 𝒟.VertexName g
  have wide : 2 ^ n ≤ card D :=
    .trans (by simp [pow_succ]) (Fintype.card_le_of_surjective _ Prod.fst_surjective)
  have data : card D ≤ 2 ^ (3 * n) := by
    grw [Fintype.card_prod, ends, Fintype.card_pi_const, Fintype.card_bool]
    ((try simp only [← pow_add, ← pow_mul, one_mul, mul_one]); (with_reducible apply Cost.le_two_pow_of_exponent_le); (focus (repeat' (with_reducible (first | exact le_rfl | assumption | apply Cost.add_le_two_pow_max_add_one | apply Cost.log_mul | apply Cost.log_pow | exact Nat.lt_two_pow_self.le)))); lia)
  let h := 2 * (16 * t) ^ 4
  let b := C * n
  have pays : h * M < b := by grind
  have few_terms : b * 2 ^ (100 * n + 4) ≤ 2 ^ (120 * n) := by ((try simp only [← pow_add, ← pow_mul, one_mul, mul_one]); (with_reducible apply Cost.le_two_pow_of_exponent_le); (focus (repeat' (with_reducible (first | exact le_rfl | assumption | apply Cost.add_le_two_pow_max_add_one | apply Cost.log_mul | apply Cost.log_pow | exact Nat.lt_two_pow_self.le)))); lia)
  let bit : Bool ↪ D := constantString.trans (.sectL _ (Classical.arbitrary _))
  let τ (P : Patch g 𝒟.vertexName) : Exponent (c + 2) := ∑ v ∈ P.vertices, (v.1 0).2
  let f (P : Patch g 𝒟.vertexName) (δ : _ → D) : ℤ := card (PatchConfiguration P δ)
  suffices ∀ P, ∃ F, IsSumOfPlanarTerms h (120 * n) (2 ^ t) (2 ^ (15 * t)) F ∧ ∀ δ,
      forget (F δ) ∈ twoAdic ∧
        forget (forget (F δ)) = f P δ • portTerm (h * P.ports.length) (τ P) by
    choose F drawn counted forget_eq using this
    obtain ⟨𝒟', value_eq⟩ : ∃ 𝒟' : DiscModel e (16 * t) (c + 3), ∀ x, 𝒟'.value x =
        (ofShapes D Patch.ports).partitionFunction (fun r => F r.1 r.2) (bit ∘ x) :=
      (formsDiscs_ports 𝒟.formsDiscs).exists_discModel (by omega) data drawn few 𝒟.card_edge bit
    refine ⟨𝒟', fun x => ?_⟩
    simp only [value_eq, patchValue, partitionFunction, map_sum, map_prod, forget_eq]
    exact ⟨sum_mem fun _ _ => prod_mem fun _ _ => counted _ _, rfl⟩
  intro P
  let ℓ := P.ports.length
  have ports : 0 < ℓ := List.length_pos_iff.2 ((formsDiscs_ports 𝒟.formsDiscs).ne_nil P)
  have bounded (i) : |τ P i| ≤ ((massBound g) * 2 ^ t : ℕ) := by
    simp only [τ, Finset.sum_apply]
    grw [abs_sum_le_sum_abs, Exponent.mem_Icc.1 (Subtype.prop _), sum_const, P.card_le]
    simp
  have network : IsSmallNetwork ((massBound g) + (massBound g) ^ 2) n ℓ (f P) := P.isSmallNetwork 𝒟.card_site ports
  have grid : IsPlanarCount M ℓ (f P) := network.isPlanarCount wide
  have sums (μ) : IsSumOfPlanarCounts (2 ^ b) b (100 * n) M ℓ (μ * f P ·) :=
    splits D ⟨wide, data⟩ ℓ _ network b le_rfl μ
  have few_ports : ℓ ≤ (massBound g) := P.length_le
  have exponents : (massBound g) * 2 ^ t + b + h * ℓ ≤ 2 ^ (15 * t) := by ((try simp only [← pow_add, ← pow_mul, one_mul, mul_one]); (with_reducible apply Cost.le_two_pow_of_exponent_le); (focus (repeat' (with_reducible (first | exact le_rfl | assumption | apply Cost.add_le_two_pow_max_add_one | apply Cost.log_mul | apply Cost.log_pow | exact Nat.lt_two_pow_self.le)))); lia)
  have vertices : M + ℓ ≤ 2 ^ t := by ((try simp only [← pow_add, ← pow_mul, one_mul, mul_one]); (with_reducible apply Cost.le_two_pow_of_exponent_le); (focus (repeat' (with_reducible (first | exact le_rfl | assumption | apply Cost.add_le_two_pow_max_add_one | apply Cost.log_mul | apply Cost.log_pow | exact Nat.lt_two_pow_self.le)))); lia)
  exact grid.exists_isSumOfPlanarTerms sums pays few_terms bounded exponents vertices
end PlaneNet
end

-- New.Seed.Diagonalization.NodeSurface
section
open Finset Circuit
open Fintype (card)
open Matrix (vecCons)
namespace PlaneNet
open Weight
variable {k ρ e w : ℕ} {A : Type} [HasCode A]
theorem succ_eq_of_equiv_nodeBit (ε : Fin (e + 1) ≃ NodeBit ρ w) : e + 1 = ρ + ρ * w * 2 := by
  simpa using Fintype.card_congr ε
theorem exists_ribbons (hρ : 0 < ρ) :
    ∃ (e : ℕ) (ε : Fin (e + 1) ≃ NodeBit ρ w) (legs : List _), (ε 0).isLeft ∧
      ∀ (δ : _ → Node k) (wire : _ → Node k),
        GenusLE (univ.1.map fun j => .ofFn (nodeDart δ wire j ∘ ε)) (legs.map (.inl ·, false))
          (2 ^ k * ρ) := by
  obtain ⟨ρ, rfl⟩ := Nat.exists_eq_add_one.2 hρ
  let bits : List (Fin (ρ + 1)) := 0 :: .ofFn .succ
  let word : _ × Bool → List (NodeBit (ρ + 1) w) := fun (c, s) =>
    (if s then (List.finRange w).reverse else .finRange w).map fun l => .inr ((c, l), s)
  let order := bits.map .inl ++ univ.toList.flatMap word
  have length_eq : card (Fin order.length) = card (NodeBit (ρ + 1) w) := by
    simp [order, word, bits, apply_ite List.length]
    ring
  have mem_order (a) : a ∈ order := by
    rcases a with ⟨_ | _, _⟩ | ⟨_, _ | _⟩ <;> simp [order, word, bits, Prod.ext_iff]
  have enumerates : order.get.Bijective := (Fintype.bijective_iff_surjective_and_card _).2
    ⟨fun a => List.get_of_mem (mem_order a), length_eq⟩
  refine ⟨_, .ofBijective _ enumerates, univ.toList.flatMap fun j => bits.map (j, ·), rfl,
    fun δ wire G _ f odd => ?_⟩
  let g (j) := ((List.ofFn (nodeDart δ wire j ∘ order.get)).map f).prod
  let own (j) := ((bits.map .inl).map (f ∘ nodeDart δ wire j)).prod
  let h (j p) := ((word p).map (f ∘ nodeDart δ wire j)).prod
  have g_eq (j) : g j = own j * (univ.toList.map (h j)).prod := by
    simp only [g, ← List.map_ofFn (g := nodeDart δ wire j), List.ofFn_get]
    simp [order, own, h, List.flatMap_def, List.prod_flatten, Function.comp_def]
  have at_node (j) : conjClass (own j) ≤ conjClass (g j) * ∏ p, conjClass (h j p)⁻¹ := by
    grw [eq_mul_inv_of_mul_eq (g_eq j).symm, conjClass_mul_le, List.prod_inv_reverse,
      conjClass_prod_le (.reverse _)]
    simp
  have inverse (j c) : (h j (c, true))⁻¹ = h (j + δ c) (c, false) := by
    simp [h, word, nodeDart, Function.comp_def, List.prod_reverse_noncomm, ← odd.eq, Dart.flip]
  have received (c) : ∏ j, conjClass (h j (c, true))⁻¹ = ∏ j, conjClass (h j (c, false)) :=
    Fintype.prod_equiv (.addRight (δ c)) _ _ fun j => congrArg _ (inverse j c)
  rw [Multiset.map_map]
  calc _ = conjClass (univ.toList.map own).prod := by
        simp [own, nodeDart, List.flatMap_def, List.prod_flatten, Function.comp_def]
    _ ≤ ∏ j, conjClass (own j) := by simpa using conjClass_prod_le (univ.toList.map own)
    _ ≤ (∏ j, conjClass (g j)) *
          ∏ c, ∏ j, conjClass (h j (c, false)) * conjClass (h j (c, false))⁻¹ := by
        grw [at_node, prod_mul_distrib, prod_comm]
        simp only [Fintype.prod_prod_type, Fintype.prod_bool, prod_mul_distrib, received, le_rfl]
    _ ≤ (∏ j, conjClass (g j)) * commutators G ^ (2 ^ k * (ρ + 1)) := by
        grw [conjClass_mul_conjClass_inv_le]
        simp [pow_mul]
theorem exists_periodicVertexModel {n c : ℕ} {T : Type} [Fintype T] (few : card T ≤ 2 ^ n)
    (row : T → TileRow k ρ n c) (ne : ∀ u, (row u).1.val ≠ []) :
    ∃ (𝒬 : PeriodicVertexModel k ρ n c) (tile : 𝒬.Tile ≃ T), ∀ τ : 𝒬.Tile, 𝒬 τ = row (tile τ) := by
  obtain ⟨key⟩ : Nonempty (T ↪ Node n) := Function.Embedding.nonempty_of_card_le (by simpa)
  let 𝒬 : PeriodicVertexModel k ρ n c := Function.extend key row fun _ => (⟨[], by simp⟩, 0)
  have written (u) : 𝒬 (key u) = row u := key.injective.extend_apply ..
  have numbered (τ) : (𝒬 τ).1.val ≠ [] ↔ τ ∈ Set.range key := by
    refine ⟨fun used => by_contra fun absent => ?_, fun ⟨u, eq⟩ => by simp [← eq, written, ne]⟩
    simp [𝒬, Function.extend_apply' _ _ _ absent] at used
  exact ⟨𝒬, (Equiv.subtypeEquivRight numbered).trans (Equiv.ofInjective _ key.injective).symm,
    by simp [← written, Equiv.apply_ofInjective_symm]⟩
open Classical VertexModel DiscModel in
theorem exists_isSurface_of_discModel {t c v : ℕ} (hρ : 0 < ρ) (cap : Fin c → ℕ) (pos : 0 < t)
    (ht : t ^ 4 ≤ k) :
    ∃ (e : ℕ) (ε : Fin (e + 1) ≃ NodeBit ρ w), ∀ δ (𝒟 : DiscModel e t c),
      ∃ 𝒬 : PeriodicVertexModel k ρ (t ^ 4) (c + 1), 𝒬.IsSurface (caps t (2 ^ k * v) cap) v ∧
        ∀ x : Node k → A, 𝒬.valueModOne (caps t (2 ^ k * v) cap) x =
          ∑ u with AgreesOnWires δ (inputBits x) u, 𝒟.valueModOne cap (2 ^ k * v) (u · ∘ ε) := by
  obtain ⟨e, ε, _, input, genus⟩ := exists_ribbons (k := k) (w := w) hρ
  refine ⟨e, ε, fun δ 𝒟 => ?_⟩
  have short : t ≤ k := (Nat.le_self_pow four_ne_zero t).trans ht
  have few : ρ * w + card 𝒟.Name ≤ 2 ^ k := by
    grw [← short, ← 𝒟.card_edge, succ_eq_of_equiv_nodeBit ε]
    omega
  obtain ⟨number⟩ : Nonempty (Fin ρ × Fin w ⊕ 𝒟.Name ↪ Node k) :=
    Function.Embedding.nonempty_of_card_le (by simpa)
  have moved (j d) :
      (glue δ ε number 0 d).map (PeriodicEdge.translate j) id = glue δ ε number j d := by
    obtain ⟨i | a, b⟩ := d
    · cases input : ε i <;> simp [glue, graft, nodeDart, input, add_comm]
    · simp [glue, graft]
  let row (u : {s : 𝒟.vertexModel.Site // HasLegDataIn constantString s}) :
      TileRow k ρ (t ^ 4) (c + 1) :=
    (⟨(glued δ ε number 𝒟.vertexModel).lettersAt ⟨0, u.1⟩, by simp [𝒟.length_le]⟩,
      (𝒟.exponent u).code k)
  obtain ⟨𝒬, tile, tile_eq : ∀ τ : 𝒬.Tile, 𝒬 τ = row (tile τ)⟩ := exists_periodicVertexModel
    (by grw [Fintype.card_subtype_le, 𝒟.card_site, Nat.div_le_self]) row
    fun u => by simpa [row, darts] using 𝒟.formsDiscs.ne_nil u
  let 𝒯 : VertexModel _ _ := { Site := 𝒬.Tile, lettersAt τ := 𝒟.vertexModel.lettersAt (tile τ) }
  have discs : FormsDiscs 𝒯.darts := 𝒟.formsDiscs.comp (tile ·) fun _ => rfl
  let entry (τ) := 𝒟.table (tile τ)
  have kept (u) : 𝒯.partitionFunction entry (constantString ∘ u) = 𝒟.value u := by
    have maps : 𝒟.vertexModel.FormsMaps 0 := 𝒟.formsDiscs.formsMaps
    refine maps.partitionFunction_eq_of_injective (tile ·) (f := id) Function.injective_id
      (fun _ => rfl) (fun _ => rfl) (by simp [𝒯]) (Subtype.val_injective.comp tile.injective)
      (fun _ => rfl) fun K hK s hs _ => ?_
    have bits : HasLegDataIn constantString s :=
      fun i a mem => ⟨u i, (maps.eq_of_mem_lettersAt_leg hK hs mem).symm⟩
    exact ⟨tile.symm ⟨s, bits⟩, by simp⟩
  have model_eq : 𝒬.vertexModel = glued δ ε number 𝒯 := by
    refine congrArg (VertexModel.mk _) (funext fun s => ?_)
    simp [tile_eq, row, 𝒯, moved, ShortList.map]
  have read_eq (cap K) : 𝒬.weight cap K = read cap (∏ s ∈ K, entry s.2) := by
    have card_le : #K ≤ 2 ^ (2 * k) := by
      grw [card_le_univ, Fintype.card_sigma, Fintype.card_subtype_le, Fintype.card_fin, ht]
      simp [two_mul, pow_add]
    simp only [PeriodicVertexModel.weight, tile_eq]
    exact (read_prod_eq card_le fun s i => by grw [𝒟.abs_le, short]).symm
  set κ := caps t (2 ^ k * v) cap
  have surface : 𝒬.IsSurface κ v :=
    { formsMaps := model_eq ▸ formsMaps_glued input discs (genus ..)
      capped K counts := by
        rw [read_eq, prod_term, read_dyadic] at counts
        exact 𝒟.card_le_of_le_caps pos (ite_ne_right_iff.1 counts).1 }
  refine ⟨𝒬, surface, fun x => ?_⟩
  let Z := 𝒬.vertexModel.partitionFunction (entry ·.2) (constantString ∘ inputBits x)
  have independent : Z = ∑ u with AgreesOnWires δ (inputBits x) u,
      ∏ j, 𝒯.partitionFunction entry (constantString ∘ u j ∘ ε) := by
    convert! partitionFunction_glued (number := number) input discs (tile · |>.prop) entry
  calc 𝒬.valueModOne κ x
    _ = read κ Z := by
        unfold Z
        rw [partitionFunction, map_sum]
        exact sum_congr rfl fun K _ => read_eq κ K
    _ = read κ (∑ u with AgreesOnWires δ (inputBits x) u, ∏ j, 𝒟.value (u j ∘ ε)) := by
        simp only [independent, kept]
    _ = ∑ u with AgreesOnWires δ (inputBits x) u, read κ (∏ j, 𝒟.value (u j ∘ ε)) := map_sum ..
open Classical in
theorem exists_discModel_eq_sum {T : Type} [HasCode T] {n s t : ℕ} {σ : GrowthScale}
    {shown : T → Bits (e + 1)} {p : T → Prop} {a : T → Fin (2 ^ n)}
    (shows : ∀ i, HasCircuitOfLevel (t ^ 4) σ s (shown · i))
    (finds : HasCircuitOfLevel (t ^ 4) σ s fun r => (p r, a r))
    (legs : e + 1 ≤ σ s) (short : size T ≤ σ s) (small : 2 ^ n ≤ σ s)
    (m_le : σ (s + 40) ≤ 2 ^ t) :
    ∃ 𝒟 : DiscModel e (16 * t) 0, ∀ {I V : ℕ}, I ≤ V → ∀ u : Fin I → _,
      𝒟.valueModOne ![] (σ (s + 40) * V) u = (∑ r : Fin I → T with
        ∀ j, shown (r j) = u j ∧ p (r j), ∏ j, ((-2) ^ (a (r j)).1)⁻¹ : ℝ) := by
  have ht : 8 ≤ t := (Nat.pow_le_pow_iff_right one_lt_two).1 (m_le.trans' (by (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))))
  have digits : n ≤ σ s := n.lt_two_pow_self.le.trans small
  have tests (i) : HasCircuitOfLevel (t ^ 4) σ (s + 30) fun r => (shown r, p r ∧ a r = i) := by
    (have f4h0 := (HasCircuitOfLevel.pi shows (by simpa)).mono; have f4h1 := (finds.fst).mono; have f4h2 := (finds.snd).mono; (try simp +zetaDelta only [← not_and_not_right, or_iff_not_and_not, ← not_exists_not.{1}, ne_eq, not_not, ← List.head?_eq_none_iff, List.head?_eq_getElem?, exists_mem_iff_elim, optionMap_eq_elim, sumElim_eq_elim, Sum.map, Prod.map_def, Function.comp_def, id_eq, Multiset.count_eq_card_filter_eq, singleton_eq_items, map_univ_eq_items, ShortList.coe_eq_items, sum_items, map_items, filter_items, items_add_items, nsmul_items, optionElim_items, bind_items, mem_items, exists_entry_iff]); (refine (HasCircuitOfLevel.prodMk (f4h0 ?_) (HasCircuitOfLevel.comp HasCircuitOfLevel.and (HasCircuitOfLevel.prodMk (f4h1 ?_) (HasCircuitOfLevel.comp (HasCircuitOfLevel.eq ?_) (HasCircuitOfLevel.prodMk (f4h2 ?_) (HasCircuitOfLevel.const i)))))); all_goals (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))))
  let m := σ (s + 39)
  let G (i) (x : Fin (e + 1) → Bits (t ^ 4 + 8)) : ℤ :=
    #{r | constantString ∘ shown r = x ∧ p r ∧ a r = i}
  have fills (i) : IsPlanarCount m (e + 1) (G i) := by
    convert! (isPlanarCount_of_hasCircuitOfLevel e.succ_pos (tests i)).mono (k := m)
      (by grw [sq]; (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega))))
  let χ := (16 * t) ^ 4 * σ (s + 40)
  let τ (i : Fin (2 ^ n)) : Exponent 2 := ![i, χ]
  let F (x) := ∑ i, G i x • term (τ i)
  have paid : 2 * (16 * t) ^ 4 * m ≤ χ := by
    grw [mul_comm 2, mul_assoc, show 2 * m ≤ σ (s + 40) by (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))]
  have larger (i : Fin (2 ^ n)) : i ≤ χ :=
    i.2.le.trans (le_mul_of_one_le_of_le (by bound) (by (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))))
  let Y := 2 ^ (15 * t)
  have χ_le : χ ≤ Y := by ((try simp only [← pow_add, ← pow_mul, one_mul, mul_one]); (with_reducible apply Cost.le_two_pow_of_exponent_le); (focus (repeat' (with_reducible (first | exact le_rfl | assumption | apply Cost.add_le_two_pow_max_add_one | apply Cost.log_mul | apply Cost.log_pow | exact Nat.lt_two_pow_self.le)))); lia)
  have bounded (i : Fin (2 ^ n)) : ∀ j, |τ i j| ≤ Y := by
    simp [τ, (larger i).trans χ_le, χ_le]
  have wide : t ≤ t ^ 4 := Nat.le_self_pow four_ne_zero t
  have data : card (Bits (t ^ 4 + 8)) ≤ 2 ^ (3 * t ^ 4) := by
    rw [Fintype.card_pi_const, Fintype.card_bool]
    ((try simp only [← pow_add, ← pow_mul, one_mul, mul_one]); (with_reducible apply Cost.le_two_pow_of_exponent_le); (focus (repeat' (with_reducible (first | exact le_rfl | assumption | apply Cost.add_le_two_pow_max_add_one | apply Cost.log_mul | apply Cost.log_pow | exact Nat.lt_two_pow_self.le)))); lia)
  have vertices : m ≤ 2 ^ t := m_le.trans' (by (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega))))
  have edges : e + 1 ≤ 2 ^ t := m_le.trans' (by (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega))))
  have terms : card (Fin (2 ^ n)) ≤ 2 ^ (120 * t ^ 4) := by
    grw [Fintype.card_fin, show 2 ^ n ≤ σ (s + 40) by (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))]
    ((try simp only [← pow_add, ← pow_mul, one_mul, mul_one]); (with_reducible apply Cost.le_two_pow_of_exponent_le); (focus (repeat' (with_reducible (first | exact le_rfl | assumption | apply Cost.add_le_two_pow_max_add_one | apply Cost.log_mul | apply Cost.log_pow | exact Nat.lt_two_pow_self.le)))); lia)
  have draws {ℓ} (degree : e + 1 = ℓ) :
      IsSumOfPlanarTerms (2 * (16 * t) ^ 4) (120 * t ^ 4) (2 ^ t) Y (F <| · ∘ .cast degree) := by
    subst degree
    refine ⟨Fin (2 ^ n), inferInstance, G, τ, terms, fun i => ?_, fun _ => rfl⟩
    exact ⟨m, vertices, fills i, Int.ofNat_le.2 (le_add_left paid), bounded i⟩
  obtain ⟨𝒟, value_eq⟩ := formsDiscs_legDarts.exists_discModel ht data (F := (F <| ·.2 ∘ _))
    (fun _ => draws List.length_ofFn.symm) Nat.one_le_two_pow edges constantString
  have total (u) : 𝒟.value u = ∑ r with shown r = u ∧ p r, term (τ (a r)) :=
    calc 𝒟.value u = F (constantString ∘ u) := (value_eq _).trans (partitionFunction_legDarts ..)
      _ = ∑ i, ∑ r ∈ {r | shown r = u ∧ p r} with a r = i, term (τ i) := by
          simp [F, G, constantString.injective.comp_left.eq_iff, filter_filter, and_assoc]
      _ = ∑ r with shown r = u ∧ p r, term (τ (a r)) := sum_fiberwise' ..
  refine ⟨𝒟, fun {I V} few u => ?_⟩
  have within : I * χ ≤ (16 * t) ^ 4 * (σ (s + 40) * V) := by grw [few, mul_comm, mul_assoc]
  simp only [DiscModel.valueModOne, total, prod_univ_sum, map_sum, QuotientAddGroup.mk_sum]
  exact sum_congr (by ext; simp) fun r _ => read_prod_term (fun j => larger (a (r j))) within
open Classical in
theorem exists_eq_sum_valueModOne {t₀ V : ℕ} {σ : GrowthScale} {Φ : (Node k → A) → UnitAddCircle}
    (hΦ : IsLocalValue (t₀ ^ 4) σ w Φ) (hw : w ≤ σ 70) (top : σ 1100 ≤ 2 ^ t₀)
    (hV : 2 ^ k ≤ V) (short : size (Node k × A) ≤ σ 40) (ε : Fin (e + 1) ≃ NodeBit (σ 40) w) :
    ∃ (δ : _) (𝒟 : DiscModel e (16 * t₀) 0), ∀ α, Φ α =
      ∑ u with AgreesOnWires δ (inputBits α) u, 𝒟.valueModOne ![] (σ 1100 * V) (u · ∘ ε) := by
  obtain ⟨Ω, _, n, _, _, coded, small, decided, Φ_eq⟩ := hΦ
  obtain ⟨C⟩ := decided.exists_channels
  have ⟨hk, hA⟩ : k ≤ σ 40 ∧ size A ≤ σ 40 := by grind [size_prod, size_fin_two_pow (n := k)]
  let shown (t : C.State) : NodeBit (σ 40) w → Bool
    | .inl i => paddedCode _ ((C.own t).map id Prod.fst) i
    | .inr ((c, l), b) => C.word c b t l
  have legs : e + 1 ≤ σ 1060 := (succ_eq_of_equiv_nodeBit ε).trans_le (by (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega))))
  have bit : ∀ b, HasCircuitOfLevel (t₀ ^ 4) σ 1060 (shown · b)
    | .inl i => by (have f4h0 := (C.owns).mono; (try simp +zetaDelta only [← not_and_not_right, or_iff_not_and_not, ← not_exists_not.{1}, ne_eq, not_not, ← List.head?_eq_none_iff, List.head?_eq_getElem?, exists_mem_iff_elim, optionMap_eq_elim, sumElim_eq_elim, Sum.map, Prod.map_def, Function.comp_def, id_eq, Multiset.count_eq_card_filter_eq, singleton_eq_items, map_univ_eq_items, ShortList.coe_eq_items, sum_items, map_items, filter_items, items_add_items, nsmul_items, optionElim_items, bind_items, mem_items, exists_entry_iff]); (refine (HasCircuitOfLevel.comp (HasCircuitOfLevel.apply i) (HasCircuitOfLevel.comp HasCircuitOfLevel.paddedCode (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.fst (f4h0 ?_)) (HasCircuitOfLevel.fst (HasCircuitOfLevel.snd (f4h0 ?_)))))); all_goals (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))))
    | .inr ((c, l), b) => by (have f4h0 := (C.words c b).mono; (try simp +zetaDelta only [← not_and_not_right, or_iff_not_and_not, ← not_exists_not.{1}, ne_eq, not_not, ← List.head?_eq_none_iff, List.head?_eq_getElem?, exists_mem_iff_elim, optionMap_eq_elim, sumElim_eq_elim, Sum.map, Prod.map_def, Function.comp_def, id_eq, Multiset.count_eq_card_filter_eq, singleton_eq_items, map_univ_eq_items, ShortList.coe_eq_items, sum_items, map_items, filter_items, items_add_items, nsmul_items, optionElim_items, bind_items, mem_items, exists_entry_iff]); (refine (HasCircuitOfLevel.comp (HasCircuitOfLevel.apply l) (f4h0 ?_)); all_goals (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))))
  obtain ⟨𝒟, value_eq⟩ := exists_discModel_eq_sum (shown := (shown · ∘ ε)) (bit <| ε ·)
    (C.outs.mono (by omega)) legs (C.size_le.trans (by (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega))))) (by (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))) top
  refine ⟨C.δ, 𝒟, fun α => ?_⟩
  let state (ω : Node k → Ω) := C.run (Function.prod α ω)
  have solves (ω) := (C.unique _ (state ω)).2 rfl
  have agrees (ω) : AgreesOnWires C.δ (inputBits α) fun j => shown (state ω j) := by
    constructor <;> simp [shown, inputBits, solves]
  let guess (t : Node k → C.State) (j) := (C.own (t j)).2.2
  have guess_state (ω) : guess (state ω) = ω := by simp [guess, solves]
  have state_guess (t) (agrees : AgreesOnWires C.δ (inputBits α) fun j => shown (t j)) :
      state (guess t) = t := by
    have input (j) : (C.own (t j)).map id Prod.fst = (j, α j) :=
      paddedCode_injective short (funext (agrees.own j))
    have received (j c) : C.word c true (t j) = C.word c false (t (j + C.δ c)) :=
      funext fun l => agrees.received j (c, l)
    exact .symm ((C.unique ..).1 ⟨by simpa [Prod.ext_iff, guess] using input, received⟩)
  let weight (t : Node k → C.State) : UnitAddCircle :=
    if ∀ j, (C.out (t j)).1 then (∏ j, ((-2) ^ (C.out (t j)).2.1)⁻¹ : ℝ) else 0
  calc Φ α
    _ = ∑ ω, weight (state ω) := by simp [Φ_eq, weight, state, C.out_run, ← sum_filter]
    _ = ∑ t with AgreesOnWires C.δ (inputBits α) fun j => shown (t j), weight t :=
        sum_nbij' state guess (by simp [agrees]) (by simp) (fun ω _ => guess_state ω)
          (by simpa using state_guess) fun _ _ => rfl
    _ = ∑ u with AgreesOnWires C.δ (inputBits α) u,
          ∑ t with (fun j => shown (t j)) = u, weight t := by
        simp [sum_fiberwise_eq_sum_filter]
    _ = _ := by
        simp [value_eq hV, weight, ← sum_filter, filter_filter, forall_and,
          ε.surjective.right_cancellable, funext_iff (α := Node k)]
theorem exists_isSurface_of_isLocalValue {t₀ t b : ℕ} {σ : GrowthScale}
    (shrinks : ReducesVertices (σ 1100) (16 * t₀) t) (top : σ 1100 ≤ 2 ^ t₀)
    (k_mem : k ∈ Set.Icc (t ^ 4) (σ 0)) (b_mem : b ∈ Set.Ioc (σ 40) (σ 60)) :
    ∃ c ≤ t, ∃ cap : Fin (c + 1) → ℕ, cap 0 ≤ 2 ^ k * σ 70 ∧
      ∀ {A : Type} [HasCode A] {Φ : (Node k → A) → UnitAddCircle},
        size (Node k × A) ≤ σ 40 → IsLocalValue (t₀ ^ 4) σ (b * σ 40) Φ →
        ∃ 𝒬 : PeriodicVertexModel k (σ 40) (t ^ 4) c,
          𝒬.IsSurface cap (b * σ 43) ∧
          ∀ α, ‖𝒬.valueModOne cap α - Φ α‖ ≤ 1 / 8 := by
  classical
  obtain ⟨lt_b, b_le⟩ := b_mem
  let V := 2 ^ k * (b * σ 43)
  obtain ⟨c, hc, cap, discs⟩ := shrinks V
  have halves : t ^ 4 * V ≤ 2 ^ k * σ 70 := by
    grw [mul_left_comm, k_mem.1.trans k_mem.2]
    exact Nat.mul_le_mul_left _ (by (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega))))
  refine ⟨c + 1, hc, DiscModel.caps t V cap, halves, fun {A _ Φ} fits hΦ => ?_⟩
  obtain ⟨e, ε, glues⟩ :=
    exists_isSurface_of_discModel (w := b * σ 40) (A := A) (σ.one_le 40) cap hc.pos k_mem.1
  have legs : 4 * (e + 1) < b * σ 43 :=
    calc _ < b * (8 * σ 40 * σ 40 + 4) := by rw [succ_eq_of_equiv_nodeBit ε]; lia
      _ ≤ _ := Nat.mul_le_mul_left _ (by (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega))))
  let E := 2 ^ k * (e + 1)
  have many : 4 * E < V := by simpa [E, V, mul_left_comm 4]
  have nodes : 2 ^ k ≤ E := Nat.le_mul_of_pos_right _ e.succ_pos
  obtain ⟨δ, 𝒟₀, Φ_eq⟩ := exists_eq_sum_valueModOne (V := V) hΦ (by (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))) top (by omega) fits ε
  obtain ⟨𝒟, near⟩ : ∃ 𝒟 : DiscModel e t c, ∀ x : Node k → Bits (e + 1),
      ‖𝒟.valueModOne cap V x - 𝒟₀.valueModOne ![] (σ 1100 * V) x‖ ≤ (2 ^ V)⁻¹ :=
    discs (2 ^ k) 𝒟₀ many
  obtain ⟨𝒬, surface, value_eq⟩ := glues δ 𝒟
  refine ⟨𝒬, surface, fun α => ?_⟩
  have room : E + 3 ≤ V := by grind [k.two_pow_pos]
  rw [value_eq, Φ_eq, ← sum_sub_distrib]
  calc _ ≤ 2 ^ E * (2 ^ V : ℝ)⁻¹ := by
        grw [norm_sum_le_of_le _ fun u _ => near _, sum_const, card_le_univ]
        simp [E, ← Fintype.card_congr ε, pow_mul']
    _ ≤ 2 ^ E * (2 ^ (E + 3))⁻¹ := by gcongr; exact one_le_two
    _ = 1 / 8 := by field
end PlaneNet
end

-- New.Seed.Diagonalization.NoVertexReduction
section
open Circuit
namespace PlaneNet
theorem not_near_add_quarter {x y : UnitAddCircle} (near : ‖y - (x + (1 / 4 : ℝ))‖ ≤ 1 / 8) :
    ¬‖x - (y + (1 / 4 : ℝ))‖ ≤ 1 / 8 := by
  intro near'
  have sum : y - (x + (1 / 4 : ℝ)) + (x - (y + (1 / 4 : ℝ))) = -(1 / 2 : ℝ) := by
    rw [show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num, AddCircle.coe_add]
    abel
  have half := norm_add_le_of_le near near'
  rw [sum, norm_neg, AddCircle.norm_half_period_eq] at half
  norm_num at half
theorem not_reducesVertices_twice {σ : GrowthScale} {t₀ t₁ t₂ : ℕ} (le_t₁ : t₀ ≤ t₁)
    (le_t₂ : t₁ ≤ t₂) (bottom : t₂ ^ 4 ≤ σ 0) (top : σ 1100 ≤ 2 ^ t₀) (power : (σ 40).isPowerOfTwo)
    (reduces₁ : ReducesVertices (σ 1100) (16 * t₀) t₁) :
    ¬ReducesVertices (σ 1100) (16 * t₁) t₂ := by
  intro reduces₂
  set k := t₂ ^ 4
  have ⟨le_k, narrow⟩ : t₂ ≤ k ∧ t₁ ^ 4 ≤ k :=
    ⟨Nat.le_self_pow four_ne_zero _, Nat.pow_le_pow_left le_t₂ 4⟩
  have small {t : ℕ} (ht : t₀ ≤ t) : σ 1100 ≤ 2 ^ t := by grw [top, ht]
  have room : σ 70 ≤ 2 ^ k := (σ.mono (by omega)).trans (small (by omega))
  obtain ⟨_, leg⟩ : ∃ _ : HasCode (Fin (σ 40)), size (Fin (σ 40)) ≤ σ 0 := by
    obtain ⟨r, legs⟩ := power
    have r_le : r ≤ k := (Nat.pow_le_pow_iff_right one_lt_two).1 (legs ▸ room.trans' (by (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))))
    rw [legs]
    exact ⟨inferInstance, by grw [size_fin_two_pow, r_le, bottom]⟩
  let short := σ 52
  let long := σ 52 * σ 44
  have short_mem : short ∈ Set.Ioc (σ 40) (σ 60) :=
    ⟨show σ 40 + 1 ≤ σ 52 by (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega))), σ.mono (by omega)⟩
  have long_mem : long ∈ Set.Ioc (σ 40) (σ 60) :=
    ⟨short_mem.1.trans_le (Nat.le_mul_of_pos_right _ (σ.one_le _)), by (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))⟩
  have short_fits : short * σ 43 * 4 < long :=
    calc _ < short * (σ 43 * 5) := by grind [Nat.mul_pos (σ.one_le 52) (σ.one_le 43)]
      _ ≤ long := Nat.mul_le_mul_left _ (by (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega))))
  have long_fits : long * σ 43 ≤ short * σ 45 :=
    (mul_assoc ..).trans_le (Nat.mul_le_mul_left _ (by (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))))
  obtain ⟨c₁, few₁ : c₁ ≤ t₁, cap₁, halves₁, shrink₁⟩ :=
    exists_isSurface_of_isLocalValue reduces₁ top ⟨narrow, bottom⟩ long_mem
  obtain ⟨c₂, few₂ : c₂ ≤ t₂, cap₂, halves₂, shrink₂⟩ :=
    exists_isSurface_of_isLocalValue (k := k) reduces₂ (small le_t₁) ⟨le_rfl, bottom⟩ short_mem
  have sizes₁ : HasEvaluatorSizes k (t₁ ^ 4) short σ cap₁ :=
    ⟨by omega, leg, short_mem, halves₁, room⟩
  have sizes₂ : HasEvaluatorSizes k k long σ cap₂ :=
    ⟨by omega, leg, long_mem, halves₂, room⟩
  have record_fits : size (TileRecord k (σ 40) c₂) ≤ σ 40 :=
    sizes₂.size_tileRecord_le.trans (σ.mono (by omega))
  obtain ⟨Φ, evaluator : IsLocalValue _ σ (long * σ 40) Φ, universal⟩ :=
    exists_isLocalValue_add_quarter sizes₂ short_fits
  obtain ⟨𝒬₁, surface₁ : 𝒬₁.IsSurface cap₁ (long * σ 43), near₁⟩ := shrink₁ record_fits evaluator
  have evaluated : IsLocalValue _ σ (short * σ 40)
      fun α : PeriodicVertexModel k (σ 40) k c₂ => 𝒬₁.valueModOne cap₁ α + (1 / 4 : ℝ) :=
    𝒬₁.isLocalValue sizes₁ long_fits surface₁
  obtain ⟨𝒬₂, surface₂ : 𝒬₂.IsSurface cap₂ (short * σ 43), near₂⟩ := shrink₂ record_fits evaluated
  let x₁ := 𝒬₁.valueModOne cap₁ 𝒬₂
  let x₂ := 𝒬₂.valueModOne cap₂ 𝒬₂
  have first : ‖x₁ - (x₂ + (1 / 4 : ℝ))‖ ≤ 1 / 8 := universal 𝒬₂ surface₂ ▸ near₁ 𝒬₂
  have second : ‖x₂ - (x₁ + (1 / 4 : ℝ))‖ ≤ 1 / 8 := near₂ 𝒬₂
  exact not_near_add_quarter second first
open Filter in
theorem exists_not_reducesVertices :
    ∃ g ≥ 2, ¬∀ᶠ t in atTop, ∀ l : ℕ, ReducesVertices (g ^ l) t (16 ^ l * t) := by
  obtain ⟨τ⟩ : Nonempty GrowthScale := ⟨.slowest⟩
  let b := 96 * τ 1100
  have pos : 1 ≤ b := by grind [τ.one_le 1100]
  refine ⟨2 ^ b, Nat.one_lt_two_pow (by omega), fun shrinks => ?_⟩
  obtain ⟨T, shrinks⟩ := eventually_atTop.1 shrinks
  let l := b + T + 16
  let z := 16 ^ l
  have large : l < z := Nat.lt_pow_self (by omega)
  obtain ⟨X, base⟩ : ∃ X, z ^ 24 = X + 2 :=
    Nat.exists_eq_add_of_le' (Nat.one_lt_pow (by omega) (by omega))
  let σ := τ.exp (X + 2)
  have binary (s) : σ s = 2 ^ (96 * τ s * l) := by
    change (X + 2) ^ τ s = _
    rw [← base, show 96 * τ s * l = 4 * l * 24 * τ s by ring, pow_mul, pow_mul, pow_mul]
    rfl
  have grows (t) : t ≤ z * (16 * t) := le_mul_of_one_le_of_le (by omega) (by omega)
  have reduces {t} (ht : b * l ≤ t) : ReducesVertices (σ 1100) (16 * t) (z * (16 * t)) := by
    rw [binary, pow_mul]
    exact shrinks _ (by grw [← ht, ← pos]; omega) l
  refine not_reducesVertices_twice (grows _) (grows _) ?_ (binary 1100).le ⟨_, binary 40⟩
    (reduces le_rfl) (reduces (grows _))
  calc _ = (16 * 16 * b * l * z * z) ^ 4 := by ring
    _ ≤ (z * z * z * z * z * z) ^ 4 := by gcongr <;> omega
    _ = z ^ 24 := by ring
    _ ≤ σ 0 := base.trans_le (τ.add_two_le_pow 0 X)
end PlaneNet
end

-- New.Seed.VertexReduction.Main
section
open Finset Circuit
open Matrix (vecCons)
namespace PlaneNet
open Weight Tensor VertexModel
variable {I e c t g V : ℕ}
theorem DiscModel.read_patchValue_eq {r n : ℕ} (𝒟 : DiscModel e t c) (ht : 0 < t)
    (gain : 32 * g ≤ 2 ^ r) (legs : 4 * (I * (e + 1)) ≤ V) (cap) (x : Fin I → _) :
    read (vecCons (n * V) (caps t (g * V) cap)) (∏ i, 𝒟.patchValue r (2 * n) (x i)) =
      𝒟.valueModOne cap (g * V) x := by
  classical
  choose cut (cut_le : ∀ i, ∀ K ∈ 𝒟.configurations (x i),
    2 ^ r * cut i K ≤ 8 * #K + 2 ^ r * (e + 1)) divided using
    fun i => 𝒟.exists_patchValue_eq r (2 * n) (x i)
  have expand : ∏ i, 𝒟.patchValue r (2 * n) (x i) =
      ∑ K ∈ Fintype.piFinset (𝒟.configurations <| x ·),
        portTerm (2 * n * ∑ i, cut i (K i)) (∑ s ∈ univ.sigma K, 𝒟.exponent s.2) := by
    simp only [divided, prod_univ_sum, prod_portTerm, sum_sigma', ← mul_sum]
  rw [expand, valueModOne, 𝒟.prod_value, map_sum, map_sum]
  refine sum_congr rfl fun K hK => ?_
  set ℓ := ∑ i, cut i (K i)
  refine read_cons_dyadic fun within => Int.ofNat_le.2 (?_ : 2 * n * ℓ ≤ n * V)
  have few_sites : #(univ.sigma K) ≤ g * V := 𝒟.card_le_of_le_caps ht within
  have ports := calc 2 ^ r * (4 * ℓ)
    _ ≤ 4 * ∑ i, (8 * #(K i) + 2 ^ r * (e + 1)) := by
        grw [← sum_le_sum fun i _ => cut_le i _ (Fintype.mem_piFinset.1 hK i), ← mul_sum,
          mul_left_comm]
    _ = 32 * #(univ.sigma K) + 2 ^ r * (4 * (I * (e + 1))) := by
        simp [sum_add_distrib, ← mul_sum]
        ring
    _ ≤ 2 ^ r * (V + V) := by grw [few_sites, ← mul_assoc 32, gain, legs, mul_add]
  have few_ports : 4 * ℓ ≤ V + V := le_of_mul_le_mul_left ports r.two_pow_pos
  linarith [Nat.mul_le_mul_left n few_ports]
theorem eventually_reducesVertices_mul {K : Type} [Field K] [NumberField K]
    (h : ¬HasNonTreeFunctional K) (hg : 2 ≤ g) : ∀ᶠ t in Filter.atTop, ∀ {g₀ t₀ : ℕ},
      ReducesVertices g₀ t₀ t → ReducesVertices (g₀ * g) t₀ (16 * t) := by
  filter_upwards [DiscModel.eventually_exists_rewrite (32 * g) h] with t rewrite g₀ t₀ old V
  obtain ⟨c, hc, cap, old⟩ := old (g * V)
  let a := (16 * t) ^ 4 * V
  let cap' := vecCons a (DiscModel.caps t (g * V) cap)
  refine ⟨c + 3, by omega, cap', fun I e 𝒟₀ legs => ?_⟩
  have fewer : V < g * V := lt_mul_of_one_lt_left legs.pos hg
  obtain ⟨𝒟, near⟩ := old I 𝒟₀ (by omega)
  obtain ⟨𝒟', redrawn⟩ := rewrite 𝒟 hc
  refine ⟨𝒟', fun x => ?_⟩
  have same := calc read (vecCons a cap') (forget (∏ i, 𝒟'.value (x i)))
    _ = read cap' (forget (forget (∏ i, 𝒟'.value (x i)))) :=
        read_cons_of_mem_twoAdic (cap := cap') (by simp [prod_mem, redrawn])
    _ = read cap' (∏ i, 𝒟.patchValue (32 * g) (2 * (16 * t) ^ 4) (x i)) := by
        simp only [map_prod, redrawn]
    _ = 𝒟.valueModOne cap (g * V) x :=
        𝒟.read_patchValue_eq (by omega) Nat.lt_two_pow_self.le legs.le cap x
  let ε : ℝ := (2 ^ (V + 1))⁻¹
  have new_error : ‖𝒟'.valueModOne cap' V x - 𝒟.valueModOne cap (g * V) x‖ ≤ ε := by
    rw [← same]
    exact 𝒟'.norm_valueModOne_sub_le (by omega) (by nlinarith only [legs]) cap' x
  have old_error : ‖𝒟.valueModOne cap (g * V) x - 𝒟₀.valueModOne ![] (g₀ * g * V) x‖ ≤ ε := by
    rw [mul_assoc]
    exact (near x).trans (inv_pow_le_inv_pow_of_le one_le_two fewer)
  calc _ ≤ ε + ε := (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add new_error old_error)
    _ = (2 ^ V)⁻¹ := by ring
end PlaneNet
end

-- New.Seed.Main
section
namespace PlaneNet
open Tensor
variable {K : Type} [Field K] [NumberField K]
open Filter in
theorem reducesVertices_of_not_hasNonTreeFunctional (h : ¬HasNonTreeFunctional K) {g : ℕ}
    (hg : 2 ≤ g) :
    ∀ᶠ t in atTop, ∀ l : ℕ, ReducesVertices (g ^ l) t (16 ^ l * t) := by
  filter_upwards [eventually_forall_ge_atTop.2 (eventually_reducesVertices_mul h hg),
    eventually_gt_atTop 0] with t round pos l
  induction l with
  | zero =>
    rw [pow_zero, pow_zero, one_mul]
    exact fun V => ⟨0, pos, ![], fun I e 𝒟 _ => ⟨𝒟, fun x => by simp⟩⟩
  | succ l ih =>
    have wide : t ≤ 16 ^ l * t := Nat.le_mul_of_pos_left _ (by positivity)
    rw [pow_succ' 16, mul_assoc]
    exact round _ wide ih
variable (K) in
theorem hasNonTreeFunctional : HasNonTreeFunctional K := by
  by_contra h
  obtain ⟨g, hg, not_shrinks⟩ := exists_not_reducesVertices
  exact not_shrinks (reducesVertices_of_not_hasNonTreeFunctional h hg)
end PlaneNet
end

-- New.Model.Geodesic.Main
section
open Real NumberField
namespace Tensor
open TensorClass
variable {K : Type} [Field K] [NumberField K]
def GeodesicFunctional.ObeysLiouville (F : GeodesicFunctional (𝓞 K)) : Prop :=
  ∀ 𝒱 : WeightedValuedPoints K, F.adelicLogBounds 𝒱 ≤ F.logBounds
theorem Functional.IsMinimal.obeysLiouville {F : GeodesicFunctional (𝓞 K)} (hF : F.IsMinimal) :
    F.ObeysLiouville := by
  intro 𝒱
  obtain ⟨H, below, normed⟩ := F.isLong_adelicLogBounds.exists_dist_eq F.wire_mem_adelicLogBounds
  let G : GeodesicFunctional (𝓞 K) := { F with toFunctional := H, dist_eq_norm_sub := normed }
  have same : H.dist = F.dist := funext₂ fun p q => by rw [normed, F.dist_eq_norm_sub]
  have excess {a : TensorClass (𝓞 K) Plane} {h} (mass_le : a.mass ≤ exp h) :
      H a ≤ F a * exp (𝒱.massCoeff * h) := by
    refine le_mul_exp_of_forall_lt_exp (F.nonneg a) fun x lt => ?_
    rw [add_comm]
    have adelic : (a, x + 𝒱.massCoeff * h) ∈ F.adelicLogBounds 𝒱 :=
      𝒱.add_massCoeff_mul_mem_adelicLogBounds lt.le mass_le
    exact (below adelic :)
  suffices le : ⇑H ≤ F.toFunctional from fun q hq => (hF.le_of_le same le q.1).trans (below hq)
  intro a
  let h := log a.mass
  refine le_of_forall_pow_le_pow_mul_exp (c := 𝒱.massCoeff * h) (d := 0) (F.nonneg a)
    fun (n : ℕ) pos => ?_
  calc H a ^ n ≤ H.comap ((n : ℝ) • id) a := by
        simpa using G.rpow_le_comap_smul id a (Nat.one_le_cast.2 pos)
    _ ≤ F.comap ((n : ℝ) • id) a * exp (𝒱.massCoeff * h) := excess (by simp [h, le_exp_log])
    _ = _ := by simp [hF.isHomogeneous.comap_smul id a (Nat.cast_pos.2 pos)]
theorem exists_obeysLiouville (K : Type) [Field K] [NumberField K] :
    ∃ F : GeodesicFunctional (𝓞 K), F.IsCurved ∧ F.IsHomogeneous ∧ F.ObeysLiouville :=
  have ⟨F, curved, minimal⟩ := (PlaneNet.hasNonTreeFunctional K).exists_isCurved_isMinimal
  ⟨F, curved, minimal.isHomogeneous, minimal.obeysLiouville⟩
end Tensor
end

-- New.Model.Gaussian.Spreading.Basic
section
open Finset Tensor Real Classical TopologicalSpace Gaussian Layout NumberField
open Fintype (card)
noncomputable section
section
namespace Tensor
end Tensor
open Tensor
section
namespace Tensor.Partitions
end Tensor.Partitions
open Tensor.Partitions
variable {Θ : Type} {κ : Partitions Plane Θ} {Q : Finset Plane} {k : Plane → NonemptyCompacts Plane}
variable (Q k) in
abbrev Tensor.spreadSupport : NonemptyCompacts Plane :=
  (insert 0 Q).sup' (insert_nonempty ..) fun q => {q} + k q
variable (κ Q k) in
def Tensor.Partitions.spread : Layout Θ where
  support := spreadSupport Q k
  partitionAt p := ⟨fun s t => ∀ q : Q, p ∈ {q.1} + k q → κ q s t, fun _ _ _ => Setoid.refl' ..,
    fun h q hq => Setoid.symm' _ (h q hq), fun h h' q hq => Setoid.trans' _ (h q hq) (h' q hq)⟩
  partitionAt_of_notMem hp _ _ q hq :=
    absurd (le_sup' (fun q => {q} + k q) (mem_insert_of_mem q.2) hq) hp
@[simp] theorem Tensor.Partitions.partitionAt_spread {p : Plane} {s t : Θ} :
    (κ.spread Q k).partitionAt p s t ↔ ∀ q : Q, p ∈ {q.1} + k q → κ q s t := .rfl
theorem Tensor.Partitions.spread_le {p q} (hq : q ∈ Q) (hp : p ∈ {q} + k q) : (κ.spread Q k).partitionAt p ≤ κ q :=
  fun _ _ known => known ⟨q, hq⟩ hp
theorem Tensor.Partitions.size_spread_mono {K : Type} [Field K] [NumberField K] {F : GeodesicFunctional (𝓞 K)}
    {μ : Θ → 𝓞 K} [Fintype Θ] {Q' k'} (hQ : Q ⊆ Q') (hk : ∀ q ∈ Q, k q ≤ k' q) :
    (κ.spread Q k).size F μ ≤ (κ.spread Q' k').size F μ :=
  size_le_of_partitionAt F fun _ _ _ known q hq =>
    spread_le (hQ q.2) (add_le_add_right (hk q q.2) _ hq) known
theorem Tensor.Partitions.convexOn_size_spread {K : Type} [Field K] [NumberField K] (F : GeodesicFunctional (𝓞 K))
    (μ : Θ → 𝓞 K) [Fintype Θ] : ConvexOn ℝ .univ fun k => (κ.spread Q k).size F μ := by
  refine convexOn_size F fun k k' θ θ' add_eq p s t known q hq => ?_
  obtain ⟨x, hx, x', hx', eq⟩ : ∃ x ∈ k q, ∃ x' ∈ k' q, θ • x + θ' • x' = p - q := by
    simpa [NonemptyCompacts.mem_smul_add_smul] using hq
  have centre : θ • (q + x) + θ' • (q + x') = p := by
    linear_combination (norm := module) add_eq • q.1 + eq
  exact mean_le centre (spread_le q.2 (by simpa)) (spread_le q.2 (by simpa)) known
end
variable {K : Type} [Field K] [NumberField K] {F : GeodesicFunctional (𝓞 K)}
  {𝒱 : WeightedValuedPoints K}
namespace Tensor.WeightedValuedPoints
theorem single_mem_adelicLogBounds (U : Type) [Fintype U] (q : Plane) :
    (classOf (.single U q) 1, 𝒱.massCoeff * log (card U)) ∈ F.adelicLogBounds 𝒱 := by
  have free : (classOf (.single U q) 1, 0) ∈ F.logBounds :=
    F.isAsympMonotone.le_exp (single_isAsympRestriction_scalar_one (by simp) q) (by simp)
  simpa using! 𝒱.add_massCoeff_mul_mem_adelicLogBounds free (mass_one_le U)
end Tensor.WeightedValuedPoints
end
namespace Gaussian.Layout
variable {K : Type} [Field K] [NumberField K] {F : GeodesicFunctional (𝓞 K)}
  {𝒱 : WeightedValuedPoints K} {Q : Finset Plane} {k : Plane → NonemptyCompacts Plane} {q : Plane}
variable (F 𝒱 Q k) in
def SpreadSizeLE : Prop :=
  ∀ (T : WeightedSamples (𝓞 K) Plane) P,
    (classOf T.partitions T.weight, P) ∈ F.adelicLogBounds 𝒱 →
      (T.partitions.spread Q k).size F T.weight ≤ exp P
theorem spreadSizeLE_zero (hF : F.ObeysLiouville) : SpreadSizeLE F 𝒱 Q 0 := by
  refine fun T _ price => ciSup_le fun _ => .trans (F.isAsympMonotone.monotone ?_) (hF 𝒱 price :)
  exact IsSimulatedBy.of_le fun p _ _ known =>
    Partitions.restrict_apply.2 fun _ q same => (by simpa using same : p = q) ▸ known
theorem SpreadSizeLE.ghzRateOn_le [F.IsHomogeneous] (keeps : SpreadSizeLE F 𝒱 Q k) (hq : q ∈ Q) :
    F.ghzRateOn (k q) ≤ 𝒱.massCoeff := by
  have le := calc exp (F.ghzRateOn ({q} + k q) * log (card Bool))
    _ ≤ ((Partitions.single Bool q).spread Q k).size F 1 :=
        exp_le_size F fun _ mem _ _ known => by simpa using Partitions.spread_le hq mem known
    _ ≤ exp (𝒱.massCoeff * log (card Bool)) :=
        keeps ⟨.single Bool q, 1⟩ _ (𝒱.single_mem_adelicLogBounds ..)
  simpa [log_pos] using le
theorem isClosed_spreadSizeLE : IsClosed {k | SpreadSizeLE F 𝒱 Q k} := by
  have continuous (T : WeightedSamples (𝓞 K) Plane) :
      Continuous fun k => (T.partitions.spread Q k).size F T.weight :=
    NonemptyCompacts.continuous_pi_of_convexOn Q.finite_toSet (fun _ => size_nonneg ..)
      (fun _ _ => Partitions.size_spread_mono subset_rfl) (Partitions.convexOn_size_spread ..)
  simp only [SpreadSizeLE, Set.ofPred_forall]
  repeat refine isClosed_iInter fun _ => ?_
  exact isClosed_le (continuous _) continuous_const
end Gaussian.Layout
end
end

-- New.Model.Gaussian.Spreading.TightSets
section
open Finset Tensor Real TopologicalSpace NumberField
open Fintype (card)
noncomputable section
namespace Gaussian
open Layout Classical
variable {K : Type} [Field K] [NumberField K] {F : GeodesicFunctional (𝓞 K)}
variable (F) in
structure PointedSpread : Type 1 where
  {𝒱 : WeightedValuedPoints K}
  {Q : Finset Plane}
  {k : Plane → NonemptyCompacts Plane}
  keeps : SpreadSizeLE F 𝒱 Q k
  point : Plane
namespace PointedSpread
variable (𝒩 : PointedSpread F) (S : NonemptyCompacts Plane) {M M' : Type}
abbrev copies : NonemptyCompacts Plane := {𝒩.point} + 𝒩.k 𝒩.point
structure Message (M : Type) : Type 1 extends WeightedSamples (𝓞 K) Plane where
  {P : ℝ}
  hasLogBound : (classOf partitions weight, P) ∈ F.adelicLogBounds 𝒩.𝒱
  value : Ω → M
  knows : partitions 𝒩.point ≤ .ker value
variable {𝒩}
namespace Message
variable (σ : 𝒩.Message M) (σ' : 𝒩.Message M')
abbrev told : Layout σ.Ω := (σ.partitions.spread 𝒩.Q 𝒩.k).refineByFibres σ.value S
abbrev prod : 𝒩.Message (M × M') where
  toWeightedSamples := σ.kron σ'.toWeightedSamples
  hasLogBound := add_mem σ.hasLogBound σ'.hasLogBound
  value := Prod.map σ.value σ'.value
  knows _ _ same := Prod.ext (σ.knows same.1) (σ'.knows same.2)
variable (𝒩) in
abbrev bareIndex (U : Type) [Fintype U] : 𝒩.Message U where
  toWeightedSamples := ⟨.single U 𝒩.point, 1⟩
  hasLogBound := 𝒩.𝒱.single_mem_adelicLogBounds ..
  value := id
  knows _ _ same := by simpa using same
theorem partitionAt_spread_bareIndex {U : Type} [Fintype U] {p} {u u' : U} :
    (p ∈ 𝒩.copies → u = u') → ((bareIndex 𝒩 U).partitions.spread 𝒩.Q 𝒩.k).partitionAt p u u' := by
  simp +contextual [-Prod.forall]
abbrev map (f : M → M') : 𝒩.Message M' :=
  { σ with
    value := f ∘ σ.value
    knows := σ.knows.trans fun _ _ => congrArg f }
abbrev pow (n : ℕ) : 𝒩.Message (Fin n → M) where
  toWeightedSamples := ⟨.pi fun _ => σ.partitions, fun s => ∏ l, σ.weight (s l)⟩
  P := n • σ.P
  hasLogBound := by
    rw [classOf_pow]
    exact nsmul_mem σ.hasLogBound n
  value s := σ.value ∘ s
  knows _ _ same := funext fun l => σ.knows (same l)
end Message
open Message
variable (𝒩) in
def HasPrice (r : ℝ) : Prop :=
  ∀ (M : Type) [Fintype M] [Nonempty M] (σ : 𝒩.Message M),
    (σ.told S).size F σ.weight ≤ exp (σ.P + r * log (card M))
variable (𝒩) in
abbrev IsTight : Prop := 𝒩.HasPrice S (F.ghzRateOn S - 𝒩.𝒱.massCoeff)
variable {S} {r : ℝ}
theorem HasPrice.of_le_add (x : ℝ) (le : ∀ (M : Type) [Fintype M] [Nonempty M] (σ : 𝒩.Message M),
    (σ.told S).size F σ.weight ≤ exp (σ.P + r * log (card M) + x)) :
    𝒩.HasPrice S r := fun M _ _ σ => by
  refine le_of_forall_pow_le_pow_mul_exp (c := x) (d := 0) (exp_nonneg _) fun n _ => ?_
  have sizes : (σ.told S).size F σ.weight ^ n ≤ ((σ.pow n).told S).size F (σ.pow n).weight := by
    rw [← size_pow]
    exact size_le_of_partitionAt F fun _ _ _ ⟨old, new⟩ l =>
      ⟨fun q hq => old q hq l, fun hp => congrFun (new hp) l⟩
  simpa [← exp_nat_mul, ← exp_add, mul_add, mul_left_comm r] using
    sizes.trans (le _ (σ.pow n))
theorem HasPrice.nonneg (price : 𝒩.HasPrice S r) : 0 ≤ r := by
  simpa [size, log_pos] using price _ ((bareIndex 𝒩 Unit).map fun _ => true)
theorem isTight_of_support_le {E} (pos : 0 < 𝒩.𝒱.massCoeff) (wide : 𝒩.𝒱.massCoeff ≤ F.ghzRateOn E)
    (inside : spreadSupport 𝒩.Q 𝒩.k ≤ E) : 𝒩.IsTight E := by
  intro M _ _ σ
  set V := F.ghzRateOn E
  set l := 𝒩.𝒱.massCoeff
  have V_pos : 0 < V := pos.trans_le wide
  let ν (i ω) := if i = σ.value ω then σ.weight ω else 0
  let Z (i) := (σ.told E).size F (ν i)
  obtain ⟨h, mass_le : mass σ.weight ≤ exp h, u, implied, P_eq : _ = σ.P⟩ := σ.hasLogBound
  set c := ∑ j, 𝒩.𝒱.weight j * u j
  have part_le (i y) (small : mass (ν i) ≤ exp y) : Z i ≤ exp (c + l * y) := by
    have simulated : classOf σ.partitions (ν i) ≤ classOf σ.partitions σ.weight :=
      IsSimulatedBy.ite (σ.knows.trans fun _ _ => congrArg (i = ·))
    have bound : (classOf σ.partitions (ν i), c + l * y) ∈ F.adelicLogBounds 𝒩.𝒱 :=
      ⟨y, small, u, fun j => ValuedPoint.mem_localLogBounds_of_le (implied j) simulated, rfl⟩
    refine .trans (size_le_of_isSimulatedBy F ?_) (𝒩.keeps { σ with weight := ν i } _ bound)
    exact .of_le_on_support fun _ _ hs _ ht known =>
      ⟨known, fun _ => (ite_ne_right_iff.1 hs).1.symm.trans (ite_ne_right_iff.1 ht).1⟩
  have root_le (i) : Z i ^ l⁻¹ ≤ mass (ν i) * exp (c / l) :=
    le_mul_exp_of_forall_lt_exp mass_nonneg fun y lt => by
      grw [part_le i y lt.le, ← exp_mul]
      · exact exp_le_exp.2 (le_of_eq (by field))
      · exact size_nonneg ..
  have total : ∑ i, Z i ^ l⁻¹ ≤ exp h * exp (c / l) := by
    grw [root_le, ← sum_mul]
    simpa [ν, mass, sum_comm (γ := M), apply_ite norm, exp_pos] using mass_le
  have subadditive : (σ.told E).size F σ.weight ≤ (∑ i, Z i ^ V⁻¹) ^ V := by
    have support : (σ.told E).support = E := sup_eq_right.2 inside
    have parts : σ.weight = ∑ i, ν i := by simp [ν, sum_fn]
    simpa only [support, parts] using size_sum_le F (L := σ.told E) (by rwa [support]) ν
  have nonneg (i) (_ : i ∈ univ) : 0 ≤ Z i ^ V⁻¹ := rpow_nonneg (size_nonneg ..) _
  rw [← rpow_le_rpow_iff (size_nonneg ..) (exp_nonneg _) (inv_pos.2 pos)]
  calc (σ.told E).size F σ.weight ^ l⁻¹
    _ ≤ (∑ i, Z i ^ V⁻¹) ^ (V / l) := by
        grw [subadditive, ← rpow_mul (sum_nonneg nonneg), div_eq_mul_inv]
        exact size_nonneg ..
    _ ≤ card M ^ (V / l - 1) * ∑ i, Z i ^ l⁻¹ := by
        simpa [Z, ← rpow_mul, size_nonneg, V_pos.ne', div_eq_mul_inv] using
          rpow_sum_le_const_mul_sum_rpow_of_nonneg univ ((one_le_div pos).2 wide) nonneg
    _ ≤ _ := by
        grw [total, rpow_def_of_pos (by positivity), ← exp_add, ← exp_add, ← exp_mul, ← P_eq]
        exact exp_le_exp.2 (le_of_eq (by field))
theorem isClosed_hasPrice {r : NonemptyCompacts Plane → ℝ} (hr : Continuous r) :
    IsClosed {S | 𝒩.HasPrice S (r S)} := by
  simp only [HasPrice, Set.ofPred_forall]
  repeat refine isClosed_iInter fun _ => ?_
  exact isClosed_le (Layout.continuous_size_refineByFibres F) (by fun_prop)
end PointedSpread
end Gaussian
end
end
