import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M039
import Conjectures.Erdos.MerelAllDimensions.M049

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.Seed.Uncrossing.NonCrossing
section
open Finset Function Classical
open Fintype (card)
theorem Fin.val_predAbove {P : ℕ} (j : Fin P) (v : Fin (P + 1)) :
    (j.predAbove v).1 = if v.1 ≤ j then v.1 else v - 1 := by
  grind [Fin.predAbove, Fin.coe_castPred]
namespace PlaneNet
section Merge
variable {V V' X X' S : Type} [DecidableEq V] {m : Multiset (Sym2 V)} {w : ℕ}
  {T : (V → X) → ℤ}
theorem IsNetwork.merge [Fintype V] [Fintype V'] [DecidableEq V'] (h : IsNetwork m T)
    (f : V → V') (g : V → X' → X) : IsNetwork (mapEnds f m) fun x => T fun v => g v (x (f v)) := by
  obtain ⟨test, rfl⟩ := h
  let ends (e) := (endsOf m e).map f
  have sees (v z) : bitsAt (endsOf m) v (bitsAt ends (f v) z) = bitsAt (endsOf m) v z :=
    (codesBits_bitsAt ..).2 fun e mem => by grind [bitsAt, Sym2.mem_map]
  rw [isNetwork_iff (ends := ends) codesBits_bitsAt (sum_map_endsOf f m)]
  refine ⟨fun u a z => ∀ v, f v = u → test v (g v a) (bitsAt (endsOf m) v z), funext fun x => ?_⟩
  simp [acceptedCount, forall_comm (α := V'), sees]
noncomputable def cutSize (S : Set V) : Multiset (Sym2 V) →+ ℕ :=
  Multiset.countPAddMonoidHom fun e => ¬(e.map (· ∈ S)).IsDiag
omit [DecidableEq V] in
@[simp] theorem cutSize_singleton (S : Set V) (u v : V) :
    cutSize S {s(u, v)} = if u ∈ S ↔ v ∈ S then 0 else 1 := by
  simp [cutSize, ← Multiset.cons_zero, Multiset.countP_cons]
omit [DecidableEq V] in
theorem cutSize_mapEnds (f : V → V') (S : Set V') :
    cutSize S (mapEnds f m) = cutSize (f ⁻¹' S) m := by
  simp [cutSize, Sym2.map_map, Multiset.countP_eq_card_filter, Multiset.filter_map]
omit [DecidableEq V] in
theorem apply_le_of_chords {Φ Ψ : Multiset (Sym2 V) →+ ℕ}
    (le : ∀ u v, s(u, v) ∈ m → Φ {s(u, v)} ≤ Ψ {s(u, v)}) : Φ m ≤ Ψ m := by
  rw [← m.sum_map_singleton, map_multiset_sum, map_multiset_sum, m.map_map, m.map_map]
  exact Multiset.sum_map_le_sum_map _ _ (Sym2.ind le)
theorem cutSize_le_degree (v : V) : cutSize {v} m ≤ degree v m :=
  apply_le_of_chords (by simp; grind)
theorem IsNetwork.exists_eq_sum_mul [Fintype V] [Fintype S] {T : (V → List S) → ℤ}
    (h : IsNetwork m T) (hS : 2 ^ w ≤ card S) {v : V} (few : cutSize {v} m ≤ w) :
    ∃ (N : List S → S → ℤ) (U : _), IsNetwork m U ∧
      ∀ x, T x = ∑ s, N (x v) s * U (update x v [s]) := by
  obtain ⟨m', m₀, rfl, narrow⟩ :
      ∃ m' m₀, m = mapEnds (fun _ : Unit => v) m₀ + m' ∧ degree v m' ≤ w := by
    let m' := m.filter (· ≠ s(v, v))
    have loopless : cutSize {v} m = degree v m' :=
      (Multiset.countP_congr rfl (Sym2.ind (by simp; grind))).trans (m.countP_filter ..).symm
    refine ⟨m', .replicate (m.count s(v, v)) s((), ()), ?_, loopless.ge.trans few⟩
    simpa [Multiset.filter_eq'] using (m.filter_add_not (· = s(v, v))).symm
  obtain ⟨state, knows⟩ := exists_state hS narrow
  let see (u z) := if u = v then Sum.inl (state z) else .inr (bitsAt (endsOf m') u z)
  have coded : CodesBits (endsOf m') see := by grind [codesBits_bitsAt]
  have alone : Injective fun _ : Unit => v := injective_of_subsingleton _
  let View := S ⊕ (m' → Bool)
  obtain ⟨outer, N, T_eq⟩ : ∃ (outer : V → List S × View → Prop) (N : List S → S → ℤ), ∀ x, T x =
      ∑ z, if ∀ u ≠ v, outer u (x u, see u z) then N (x v) (state z) else 0 := by
    obtain ⟨_, placed, rfl⟩ := (isNetwork_add_iff coded).1 h
    obtain ⟨outer, N, -, rfl⟩ := (isNetwork_mapEnds_iff alone).1 placed
    exact ⟨outer, fun a s => N fun _ => (a, .inl s), by simp [see, comp_def, eq_comm]⟩
  let U (y : V → List S) : ℤ :=
    ∑ z, if y v = [state z] ∧ ∀ u ≠ v, outer u (y u, see u z) then 1 else 0
  have network : IsNetwork (mapEnds (fun _ => v) m₀ + m') U := by
    have test := isNetwork_ite (m := m₀) fun _ ((a, y) : List S × View) => a.map Sum.inl = [y]
    have placed := (isNetwork_mapEnds_iff alone).2 ⟨outer, _, test, rfl⟩
    exact (isNetwork_add_iff coded).2 ⟨_, placed, by simp [U, see, ← ite_and, and_comm]⟩
  refine ⟨N, U, network, fun x => ?_⟩
  have term (z) : (if ∀ u ≠ v, outer u (x u, see u z) then N (x v) (state z) else 0) =
      ∑ s, N (x v) s * if s = state z ∧ ∀ u ≠ v, outer u (x u, see u z) then 1 else 0 := by
    simp [ite_and]
  simp +contextual only [T_eq, term, U, mul_sum, sum_comm (γ := S), update_self, update_of_ne,
    List.cons.injEq, and_true, ne_eq, not_false_eq_true]
end Merge
variable {P q w : ℕ}
def IsNonCrossing (m : Multiset (Sym2 (Fin P))) : Prop :=
  ∀ u v u' v', u < v → v < u' → u' < v' → s(u, u') ∈ m → s(v, v') ∉ m
namespace IsNonCrossing
variable {m : Multiset (Sym2 (Fin (P + 1)))} (planar : IsNonCrossing m)
include planar
protected theorem mapEnds {f : Fin (P + 1) → Fin P} (hf : Monotone f) :
    IsNonCrossing (mapEnds f m) := by
  have lift {u v} (mem : s(u, v) ∈ mapEnds f m) :
      ∃ a b, s(a, b) ∈ m ∧ f a = u ∧ f b = v := by
    obtain ⟨⟨a, b⟩, mem, eq⟩ := Multiset.mem_map.1 mem
    grind [Sym2.eq_swap, Sym2.map_mk]
  intro u v u' v' _ _ _ mem mem'
  obtain ⟨a, a', first, rfl, rfl⟩ := lift mem
  obtain ⟨b, b', second, rfl, rfl⟩ := lift mem'
  refine planar a b a' b' ?_ ?_ ?_ first second <;> exact hf.reflect_lt ‹_›
theorem exists_ear (hP : 2 ≤ P) : ∃ i j : Fin P, i.succ = j.castSucc ∧
    ∀ v, s(i.succ, v) ∈ m → v ∈ Set.Icc i.castSucc j.succ := by
  let length : Fin (P + 1) × Fin (P + 1) → ℕ := fun (a, b) => b - a
  let long := {e | 2 ≤ length e ∧ (s(e.1, e.2) ∈ m ∨ e = (0, .last P))}
  obtain ⟨⟨a, b⟩, chord, least⟩ : ∃ e ∈ long, ∀ e' ∈ long, length e ≤ length e' :=
    long.exists_min_image length long.toFinite ⟨(0, .last P), hP, .inr rfl⟩
  let i : Fin P := ⟨a, by grind⟩
  refine ⟨i, ⟨a + 1, by grind⟩, rfl, fun v mem => ?_⟩
  have left : a ≤ v := by grind [planar v a i.succ b, Sym2.eq_swap]
  have right : v ≤ b := by grind [planar a i.succ b v]
  have short : v.1 ≤ a + 2 := by grind [least (i.succ, v)]
  exact ⟨left, short⟩
theorem exists_cutSize_pair_le (hP : 2 ≤ P) (few : ∀ v, cutSize {v} m ≤ w) :
    ∃ j : Fin P, cutSize {j.castSucc, j.succ} m ≤ w := by
  obtain ⟨i, j, middle, ear⟩ := planar.exists_ear hP
  have count : (cutSize {i.castSucc, i.succ} + cutSize {j.castSucc, j.succ} :) m ≤
      (cutSize {i.castSucc} + cutSize {j.succ} :) m := apply_le_of_chords fun a b mem => by
    simp
    grind [ear a, ear b, Sym2.eq_swap]
  grind [AddMonoidHom.add_apply, few i.castSucc, few j.succ]
theorem exists_merge (hP : 2 ≤ P) (few : ∀ v, cutSize {v} m ≤ w) :
    ∃ j : Fin P, ∀ v, cutSize {v} (mapEnds j.predAbove m) ≤ w := by
  obtain ⟨j, pair⟩ := planar.exists_cutSize_pair_le hP few
  refine ⟨j, fun v => ?_⟩
  have fibre : j.predAbove ⁻¹' {v} =
      if v = j then {j.castSucc, j.succ} else {j.succ.succAbove v} := by
    grind [Fin.val_predAbove, Fin.succAbove]
  rw [cutSize_mapEnds, fibre]
  split_ifs
  · exact pair
  · exact few _
end IsNonCrossing
theorem IsNetwork.isPlanarContraction_of_isNonCrossing {D : Type} [Fintype D]
    {m : Multiset (Sym2 (Fin P))} {T : (Fin P → Option D) → ℤ} (h : IsNetwork m T)
    (planar : IsNonCrossing m) (few : ∀ v, cutSize {v} m ≤ w) (hD : 2 ^ w ≤ card D)
    (hq : q ∈ Set.Ioc 0 P) : IsPlanarContraction .univ q q (T ∘ legInputs P) := by
  change IsPlanarContraction _ q q ((fun x : List D => T (x[·.1]?)) ∘ .ofFn)
  induction P generalizing q with | zero => simp at hq | succ P ih =>
  obtain ⟨q_pos, q_le⟩ := hq
  obtain hP | hP := lt_or_ge P 2
  · exact (IsPlanarContraction.single (by omega) fun _ => trivial).mono q_pos
  obtain ⟨j, few⟩ := planar.exists_merge hP few
  let read (y : Fin P → List D) (v : Fin (P + 1)) : Option D :=
    if v = j.succ then (y (j.predAbove v))[1]? else (y (j.predAbove v))[0]?
  have merged : IsNetwork (mapEnds j.predAbove m) fun y => T (read y) :=
    h.merge j.predAbove fun v a => if v = j.succ then a[1]? else a[0]?
  have tree {U} (network : IsNetwork (mapEnds j.predAbove m) U) {q} (hq : q ∈ Set.Ioc 0 P) :
      IsPlanarContraction .univ q q ((fun y : List D => U (y[·.1]?.toList)) ∘ .ofFn) :=
    ih (network.comp fun _ => Option.toList) (planar.mapEnds j.predAbove_right_monotone) few hq
  obtain short | long := le_or_gt q (j + 1)
  ·
    have same (x : List D) (hx : x.length = q) : (x[·.1]?) = read (x[·.1]?.toList) :=
      funext <| by grind [Fin.val_predAbove]
    convert tree merged ⟨q_pos, by omega⟩ using 1
    exact funext fun x => congrArg T (same _ List.length_ofFn)
  ·
    obtain ⟨l, rfl⟩ : ∃ l, q = j + 2 + l := ⟨q - (j + 2), by omega⟩
    obtain ⟨N, U, network,
        factor : ∀ y, T (read y) = ∑ d, N (y j) d * U (update y j [d])⟩ :=
      merged.exists_eq_sum_mul hD (few j)
    have joined (x a z : List D) (hx : x.length = j) (ha : a.length = 2) :
        T ((x ++ a ++ z)[·.1]?) = ∑ d, N a d * U ((x ++ d :: z)[·.1]?.toList) := by
      let y := update (fun v : Fin P => (x ++ a.tail ++ z)[v.1]?.toList) j a
      have before : ((x ++ a ++ z)[·.1]?) = read y := funext <| by grind [Fin.val_predAbove]
      have pair : y j = a := update_self ..
      have after (d) : update y j [d] = ((x ++ d :: z)[·.1]?.toList) := funext <| by grind
      simp only [before, factor, pair, after]
    have rest : IsPlanarContraction .univ (j + 1 + l) (j + 1 + l)
        ((fun y : List D => U (y[·.1]?.toList)) ∘ .ofFn) := tree network ⟨by omega, by omega⟩
    let table (a d : List D) := (d.map (N a)).sum
    have vertex (x a z : List D) (hx : x.length = j) (ha : a.length = 2) :
        T ((x ++ a ++ z)[·.1]?) =
          ∑ d : Fin 1 → D, table a (.ofFn d) * U ((x ++ .ofFn d ++ z)[·.1]?.toList) := by
      simp only [joined x a z hx ha]
      simp [← (Equiv.funUnique (Fin 1) D).symm.sum_comp, table]
    exact (rest.step (by omega) (by simp) fun x a z hx ha _ => vertex x a z hx ha).mono (by omega)
end PlaneNet
end

-- New.Seed.Uncrossing.ThinCycles
section
open Finset Filter Real Tensor TensorClass NumberField
open Fintype (card)
namespace PlaneNet
variable {K : Type} [Field K] [NumberField K]
abbrev diagonals : Multiset (Sym2 (Fin 4)) := {s(0, 2)} + {s(1, 3)}
abbrev sides : Fin 2 → Multiset (Sym2 (Fin 4)) := ![{s(0, 1)} + {s(2, 3)}, {s(0, 3)} + {s(1, 2)}]
def thinCycles (n : ℕ) : Set (Multiset (Sym2 (Fin 4))) :=
  (∑ p, · p • sides p) '' {k : Fin 2 → ℕ | ∑ p, k p ≤ n}
variable (h : ¬HasNonTreeFunctional K)
include h
theorem diagonals_isAsympRestriction_sides {ε : ℝ} (hε : 0 < ε) : (Tensor.IsAsympRestriction 0 {(wires (𝓞 K) diagonals, 1 + ε)} (AddSubmonoid.closure (.range fun p => (wires (𝓞 K) (sides p), (1 : ℝ))))) := by
  set U := AddSubmonoid.closure (.range fun p => (wires (𝓞 K) (sides p), (1 : ℝ)))
  have given (p) : (wires (𝓞 K) (sides p), 1) ∈ U := AddSubmonoid.subset_closure ⟨p, rfl⟩
  have wire_le (p) : wire (𝓞 K) 0 p ≤ wires (𝓞 K) (sides 0) + wires (𝓞 K) (sides 1) :=
    calc _ ≤ push id (ghz Bool) := by grw [wire, push_ghz_le, push_id]
      _ ≤ wires (𝓞 K) (∑ i, {s(i, i + 1)}) := push_ghz_le_wires id
      _ = _ := (congrArg _ (by decide)).trans (map_add ..)
  have finite (a : TensorClass (𝓞 K) (Fin 4)) : ∃ x, (Tensor.IsAsympRestriction 0 {(a, x)} U) :=
    exists_rel_of_wire_le 0 (fun p => ⟨_, add_mem (given 0) (given 1), wire_le p⟩) a
  have diagonals_le (F : Functional (𝓞 K) (Fin 4)) (obeys : U ≤ F.logBounds) :
      F (wires (𝓞 K) diagonals) ≤ exp 1 := by
    have pair (u v u' v') :
        F (wires (𝓞 K) ({s(u, v)} + {s(u', v')})) = exp ((F.dist u v + F.dist u' v') * log 2) := by
      simp [add_mul, exp_add, -Multiset.singleton_add]
    have sides_le (p) : F (wires (𝓞 K) (sides p)) ≤ exp 1 := by
      simpa only [Functional.mem_logBounds] using obeys (given p)
    have tree : F.dist 0 2 + F.dist 1 3 ≤ max (F.dist 0 1 + F.dist 2 3) (F.dist 0 3 + F.dist 1 2) :=
      le_of_not_gt fun lt => h ⟨F, lt⟩
    calc F (wires (𝓞 K) diagonals)
      _ ≤ max (F (wires (𝓞 K) ({s(0, 1)} + {s(2, 3)})))
          (F (wires (𝓞 K) ({s(0, 3)} + {s(1, 2)}))) := by
        simp only [pair]
        grw [tree, max_mul_of_nonneg _ _ (by positivity), exp_monotone.map_max]
      _ ≤ exp 1 := max_le (sides_le 0) (sides_le 1)
  exact rel_of_forall_lt finite fun F obeys => (diagonals_le F obeys).trans_lt (by simpa)
omit h in
theorem IsNetwork.exists_orthogonal_of_imagesInHull {V A : Type} [Fintype V] [DecidableEq V]
    [Fintype A] {m : Multiset (Sym2 V)} {U : (V → A) → ℤ} (network : IsNetwork m U)
    {δ e t : ℝ} {B : Set (TensorClass (𝓞 K) V × ℝ)} (hull : ImagesInHull δ e (wires (𝓞 K) m, t) B)
    {c : ℕ} {M : Set (Multiset (Sym2 V))}
    (cheap : ∀ q ∈ B, q.2 ≤ t + e + δ * c → ∃ m' ∈ M, q.1 = wires (𝓞 K) m') :
    ∃ (ι : Type) (_ : Fintype ι) (Y : ι → _), card ι ≤ exp e ∧
      (∀ i, ∃ m' ∈ M, IsNetwork m' (Y i)) ∧
        ∀ y : (V → A) → ℤ, mass y ≤ 2 ^ c → (∀ i, y ⬝ᵥ Y i = 0) → y ⬝ᵥ U = 0 := by
  have U_mem : (↑) ∘ U ∈ (wires (𝓞 K) m).images (knowing Function.eval) :=
    mem_images_wires_iff.2 ⟨U, network, rfl⟩
  obtain ⟨J, _, q, R, few, mem, image, bound⟩ := hull id _ _ (by simpa using U_mem)
  let ι := {j // (q j).2 ≤ t + e + δ * c}
  have span (φ) (light : mass φ ≤ exp c) (kills : ∀ j : ι, φ ⬝ᵥ R j = 0) :
      φ ⬝ᵥ (↑) ∘ U = 0 :=
    forall_abv_lt_exp_iff.1 (bound φ c light) fun j small => kills ⟨j, small⟩
  choose m' m'_mem wires_eq using fun j : ι => cheap (q j) (mem j) j.2
  have counts (j : ι) : ∃ Y, IsNetwork (m' j) Y ∧ (↑) ∘ Y = R j :=
    mem_images_wires_iff.1 (by simpa only [push_id, wires_eq] using image j)
  choose Y networks value_eq using counts
  refine ⟨ι, inferInstance, Y, by grw [Fintype.card_subtype_le, few],
    fun j => ⟨m' j, m'_mem j, networks j⟩, fun y short orthogonal => ?_⟩
  let φ : _ → 𝓞 K := (↑) ∘ y
  have vanishes_iff (T : _ → ℤ) : φ ⬝ᵥ (↑) ∘ T = 0 ↔ y ⬝ᵥ T = 0 := by
    simp [← Int.cast_eq_zero (α := 𝓞 K), φ, dotProduct]
  have entry (x) : ‖φ x‖ ≤ ‖y x‖ := by simp [φ, Int.norm_eq_abs]
  have light := calc mass φ
    _ ≤ mass y := sum_le_sum fun x _ => entry x
    _ ≤ 2 ^ c := short
    _ ≤ exp c := by grw [← exp_one_pow, ← add_one_le_exp, one_add_one_eq_two]
  have kills (j : ι) : φ ⬝ᵥ R j = 0 := by rw [← value_eq, vanishes_iff, orthogonal]
  exact (vanishes_iff U).1 (span φ light kills)
open scoped Pointwise in
theorem eventually_exists_thinCycles (C : ℕ) : ∀ᶠ r in atTop, ∀ n ≤ C * r,
    ∀ {A : Type} [Fintype A] {U : (Fin 4 → A) → ℤ}, IsNetwork (n • diagonals) U →
      ∃ (ι : Type) (_ : Fintype ι) (Y : ι → _), card ι < 2 ^ r ∧
        (∀ i, ∃ m ∈ thinCycles (n + r), IsNetwork m (Y i)) ∧
          ∀ y : (Fin 4 → A) → ℤ, mass y ≤ 2 ^ (C * r) → (∀ i, y ⬝ᵥ Y i = 0) → y ⬝ᵥ U = 0 := by
  obtain ⟨ε, ε_pos, small⟩ : ∃ ε > 0, C * ε < (1 / 4 : ℝ) := exists_pos_mul_lt (by norm_num) _
  obtain ⟨D, hull⟩ := (diagonals_isAsympRestriction_sides h ε_pos).exists_forall_imagesInHull ε_pos
  filter_upwards [(eventually_gt_atTop (4 * D)).natCast_atTop] with r large n hn A _ U network
  have quarter : ε * (C * r : ℕ) ≤ r / 4 := by
    grw [Nat.cast_mul, ← mul_assoc, mul_comm ε, small, mul_comm, mul_one_div]
  have share : ε * n ≤ r / 4 := by grw [hn, quarter]
  set S := AddSubmonoid.closure (.range fun p => (wires (𝓞 K) (sides p), (1 : ℝ)))
  have power : ImagesInHull ε (ε * n + D) (wires (𝓞 K) (n • diagonals), n + ε * n) (n • S) := by
    simpa [mul_add, mul_comm] using hull n _ (Set.nsmul_mem_nsmul rfl)
  have thin (q) (mem : q ∈ n • (S : Set (TensorClass (𝓞 K) _ × ℝ)))
      (cheap : q.2 ≤ n + ε * n + (ε * n + D) + ε * (C * r : ℕ)) :
      ∃ m ∈ thinCycles (n + r), q.1 = wires (𝓞 K) m := by
    obtain ⟨k, factors⟩ : ∃ k : Fin 2 → ℕ, q = ∑ p, k p • (wires (𝓞 K) (sides p), 1) :=
      AddSubmonoid.mem_closure_range_iff_of_fintype.1 (AddSubmonoid.nsmul_subset le_rfl mem)
    have number := calc ((∑ p, k p : ℕ) : ℝ)
      _ = q.2 := by simp [factors]
      _ ≤ n + r := by linarith only [cheap, quarter, share, large]
    refine ⟨∑ p, k p • sides p, ⟨k, mod_cast number, rfl⟩, ?_⟩
    simp [factors, -Multiset.singleton_add]
  obtain ⟨ι, _, Y, few, networks, span⟩ := network.exists_orthogonal_of_imagesInHull power thin
  refine ⟨ι, inferInstance, Y, ?_, networks, span⟩
  exact_mod_cast calc (card ι : ℝ)
    _ ≤ exp (ε * n + D) := few
    _ < exp (r * log 2) := exp_lt_exp.2 (by nlinarith [log_two_gt_d9, r.cast_nonneg (α := ℝ)])
    _ = 2 ^ r := by rw [exp_nat_mul, exp_log two_pos]
def HasThinApproximation (n r k b : ℕ) : Prop :=
  ∀ {A : Type} [Fintype A] {U : (Fin 4 → A) → ℤ},
    IsNetwork (n • diagonals) U → card (Fin 4 → A) ≤ 2 ^ k → ∀ μ : ℤ,
      ∃ (ι : Type) (_ : Fintype ι) (Y : ι → (Fin 4 → A) → ℤ) (μ' : ι → ℤ)
        (X Z : (Fin 4 → A) → ℤ),
        card ι < 2 ^ r ∧
        (∀ i, ∃ m ∈ thinCycles (n + r), IsNetwork m (Y i)) ∧
        (∀ x, |X x| ≤ 2 ^ (3 * k + 1)) ∧
        μ • U = X + ∑ i, μ' i • Y i + 2 ^ b • Z
theorem eventually_hasThinApproximation (C : ℕ) : ∀ᶠ r in atTop, ∀ n k b : ℕ,
    n + r ≤ k → k + b ≤ C * r → HasThinApproximation n r k b := by
  filter_upwards [eventually_exists_thinCycles h C]
    with r cycles n k b hk bits A _ U network inputs μ
  let I := Fin 4 → A
  obtain ⟨ι, _, Y, few, thin, orthogonal⟩ := cycles n (by omega) network
  have relations (y : I → ℤ) (hy : ∀ x, |y x| ≤ (2 ^ b : ℕ)) (zero : ∀ i, y ⬝ᵥ Y i = 0) :
      y ⬝ᵥ μ • U = 0 := by
    have short := calc mass y
      _ = (∑ x, |y x| : ℤ) := by simp [mass, Int.norm_eq_abs]
      _ ≤ (card I * 2 ^ b : ℕ) := by grw [hy]; simp
      _ ≤ (2 ^ (C * r) : ℕ) := by grw [inputs, ← pow_add, bits]
    rw [dotProduct_smul, orthogonal y (mod_cast short) zero, smul_zero]
  obtain ⟨μ', Z, small⟩ := exists_abs_sub_le_of_orthogonal b.two_pow_pos relations
  have value (i x) : |Y i x| ≤ 2 ^ (2 * k) := by
    obtain ⟨_, ⟨κ, le, rfl⟩, network⟩ := thin i
    exact (network.abs_le x).trans (pow_le_pow_right₀ one_le_two (by simp at le ⊢; omega))
  let X (x) := μ * U x - (∑ i, μ' i * Y i x + Z x * (2 ^ b : ℕ))
  have error (x) := calc |X x|
    _ ≤ card I ^ 3 + ∑ i, |Y i x| := small x
    _ ≤ (2 ^ k) ^ 3 + 2 ^ k * 2 ^ (2 * k) := by
      grw [value, sum_const, card_univ, nsmul_eq_mul, inputs, few, show r ≤ k by omega]
      simp
    _ = 2 ^ (3 * k + 1) := by ring
  exact ⟨ι, inferInstance, Y, μ', X, Z, few, thin, error, funext fun x => by simp [X]; ring⟩
end PlaneNet
end

-- New.Seed.VertexReduction.PatchNetwork
section
open Finset Circuit Classical Tensor TensorClass
open Fintype (card)
namespace PlaneNet
variable {V D : Type} [Fintype V] {q n : ℕ}
section
variable [DecidableEq V] {Y : V → Type} [∀ v, Fintype (Y v)]
theorem exists_isNetwork_of_readers {U X : Type} [Fintype U] [DecidableEq U] {l : ℕ}
    (values : ∀ v, card (Y v) ≤ 2 ^ l) {reads : U → Finset V} (read : ∀ v, ∃ u, v ∈ reads u)
    {test : U → X → (∀ v, Y v) → Prop} (depends : ∀ u a, DependsOn (test u a) (reads u)) :
    ∃ m, (∀ u, degree u m ≤ #(reads u) * (l * 2)) ∧
      IsNetwork m fun x => #{y | ∀ u, test u (x u) y} := by
  have listed (v) : ∃ (n : ℕ) (c : Fin (n + 1) ↪ U), ∀ u, (∃ i, c i = u) ↔ v ∈ reads u := by
    obtain ⟨n, eq⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos_iff.2 (nonempty_subtype.2 (read v)))
    let c := (Fintype.equivFinOfCardEq eq).symm
    exact ⟨n, c.asEmbedding, Set.ext_iff.1 c.asEmbedding_range⟩
  choose n c readers using listed
  let ring (v) : Multiset (Sym2 U) := ∑ i, {s(c v i, c v (i + 1))}
  have two (u v) : degree u (ring v) ≤ if v ∈ reads u then 2 else 0 := by
    simp only [ring, map_sum, degree_singleton, ← card_filter, ← readers]
    split_ifs with reader
    ·
      obtain ⟨i, rfl⟩ := reader
      exact (card_le_card fun j => by simp [eq_sub_iff_add_eq, @eq_comm _ i]).trans
        (card_le_two (a := i) (b := i - 1))
    · simp
      grind
  let κ (v) : Partitions U (Y v) := .push ⊥ (c v)
  have carried (v) := calc classOf (κ v) (1 : Y v → ℤ)
    _ ≤ l • push (c v) (ghz Bool) := push_ghz_le_nsmul _ (values v)
    _ ≤ wires ℤ (l • ring v) := by grw [push_ghz_le_wires, map_nsmul]
  refine ⟨∑ v, l • ring v, fun u => ?_, ?_⟩
  ·
    simp only [map_sum, map_nsmul]
    grw [two]
    simp
  ·
    let accepted (u y) := {a | test u a y}
    have knows : Partitions.pi κ ≤ knowing accepted := fun u y y' same =>
      Set.ext fun a => (depends u a (by simpa [κ, ← readers] using same)).to_iff
    refine isNetwork_acceptedCount (see := accepted) ?_ fun _ a s => a ∈ s
    calc classOf (knowing accepted) 1 ≤ classOf (.pi κ) 1 := (IsSimulatedBy.of_le knows).classOf_le
      _ = ∑ v, classOf (κ v) 1 := by simp [← classOf_pi, Pi.one_def]
      _ ≤ wires ℤ (∑ v, l • ring v) := by grw [carried, map_sum]
theorem isSmallNetwork_card_solutions {P : ℕ} (values : ∀ v, card (Y v) ≤ 2 ^ (n / 4)) (hq : 0 < q)
    (hP : q + card V ^ 2 ≤ P) (Agree : ∀ v w, Y v → Y w → Prop) (owner : Fin q → V)
    (Fits : ∀ i, D → Y (owner i) → Prop) :
    IsSmallNetwork P n q fun x =>
      #{y : ∀ v, Y v | (∀ v w, Agree v w (y v) (y w)) ∧ ∀ i, Fits i (x i) (y (owner i))} := by
  obtain ⟨k, rfl⟩ := exists_add_of_le (le_of_add_le_left hP)
  have : Nonempty V := ⟨owner ⟨0, hq⟩⟩
  obtain ⟨pair, onto⟩ : ∃ f : Fin k → V × V, f.Surjective := Function.exists_surjective_iff.2
    ⟨inferInstance, Function.Embedding.nonempty_of_card_le (by simpa [sq] using hP)⟩
  let reads : Fin (q + k) → Finset V := Fin.append ({owner ·}) fun u => {(pair u).1, (pair u).2}
  have two : ∀ u, #(reads u) ≤ 2 := Fin.addCases (by simp [reads]) (by simp [reads, card_le_two])
  have read (v) : ∃ u, v ∈ reads u :=
    (onto (v, v)).elim fun u eq => ⟨.natAdd q u, by simp [reads, eq]⟩
  let test : Fin (q + k) → Option D → (∀ v, Y v) → Prop := Fin.append
    (fun i a y => ∃ δ ∈ a, Fits i δ (y (owner i)))
    fun u _ y => Agree _ _ (y (pair u).1) (y (pair u).2)
  have depends : ∀ u a, DependsOn (test u a) (reads u) := by
    simp +contextual [Fin.forall_fin_add, test, reads, DependsOn]
  obtain ⟨m, few, network⟩ := exists_isNetwork_of_readers values read depends
  refine ⟨⟨hq, le_self_add⟩, m, fun u => by grw [few, two]; omega, _, network, funext fun x => ?_⟩
  simp only [← Prod.forall', onto.forall]
  simp [Fin.forall_fin_add, test, and_comm]
end
namespace VertexModel
theorem hasEdgeData_iff_pairwise [Nonempty D] {E : Type} {𝒮 : VertexModel E D}
    {site : V → 𝒮.Site} {port : Fin q → Dart E} {owner : Fin q → V} {δ : Fin q → D}
    (shows : ∀ i, port i ∈ 𝒮.darts (site (owner i))) : 𝒮.HasEdgeData port δ (univ.1.map site) ↔
      (∀ v w, ∀ c ∈ 𝒮.lettersAt (site v), ∀ c' ∈ 𝒮.lettersAt (site w),
        c.1.1 = c'.1.1 → c.2 = c'.2) ∧ ∀ i, (port i, δ i) ∈ 𝒮.lettersAt (site (owner i)) := by
  simp only [HasEdgeData, Multiset.forall_mem_map_iff, mem_univ_val, forall_const]
  constructor
  · rintro ⟨η, inside, outside⟩
    refine ⟨by grind, fun i => ?_⟩
    obtain ⟨c, mem, eq⟩ := List.mem_map.1 (shows i)
    rwa [← outside, ← eq, ← inside _ c mem]
  ·
    rintro ⟨agree, fits⟩
    choose! η shown using fun e (h : ∃ a v b, ((e, b), a) ∈ 𝒮.lettersAt (site v)) => h
    have inside (v c) (mem : c ∈ 𝒮.lettersAt (site v)) : c.2 = η c.1.1 := by
      obtain ⟨w, b, mem'⟩ := shown c.1.1 ⟨c.2, v, c.1.2, mem⟩
      exact agree v w c mem _ mem' rfl
    exact ⟨η, inside, fun i => (inside _ _ (fits i)).symm⟩
variable {Λ A N : Type} {g : ℕ} [Fintype N] [LinearOrder N] {𝒮 : VertexModel (Λ ⊕ A) D}
  {name : 𝒮.Site → N}
theorem Patch.isSmallNetwork [Nonempty N] [Nonempty D] (P : Patch g name)
    (sites : card 𝒮.Site ≤ 2 ^ (n / 4)) (ports : 0 < P.ports.length) :
    IsSmallNetwork ((massBound g) + (massBound g) ^ 2) n P.ports.length fun δ => card (PatchConfiguration P δ) := by
  let Y (v : P.vertices) := {u // LabelledSite.vertex name u = v.1}
  have few (v) : card (Y v) ≤ card 𝒮.Site := by
    refine Fintype.card_le_of_injective (·.1.site) fun ⟨u, hu⟩ ⟨u', hu'⟩ same => Subtype.ext ?_
    obtain ⟨own, edges⟩ := Prod.ext_iff.1 (hu.trans hu'.symm)
    have labels : u.letters.map (·.2.2) = u'.letters.map (·.2.2) := by
      simpa [LabelledSite.vertex, ShortList.map] using! congr(($edges).1.map Prod.snd)
    exact LabelledSite.eq_of_labels_eq same (congrArg Fin.tail own) labels
  have parties : P.ports.length + Fintype.card P.vertices ^ 2 ≤ (massBound g) + (massBound g) ^ 2 := by
    grw [Fintype.card_coe, P.card_le, P.length_le]
  have shows (i) : ∃ v, ∀ u : Y v, P.ports.get i ∈ darts _ u.1 := by
    obtain ⟨v, hv, mem⟩ : ∃ v ∈ P.vertices, P.ports.get i ∈ v.darts := by
      simpa only [Multiset.bind_map, Multiset.mem_bind, Multiset.mem_coe] using!
        ((P.contractsTo.mem_out _).1 (List.get_mem _ i)).1
    exact ⟨⟨v, hv⟩, fun u => by rwa [← LabelledSite.darts_vertex name u.1, u.2]⟩
  choose owner shows using shows
  let Agree (v w) (u : Y v) (u' : Y w) :=
    ∀ c ∈ u.1.letters.1, ∀ c' ∈ u'.1.letters.1, c.1.1 = c'.1.1 → c.2 = c'.2
  let Fits (i δ) (u : Y (owner i)) := (P.ports.get i, δ) ∈ u.1.letters.1
  have count (δ) := calc card (PatchConfiguration P δ)
    _ = #{y : ∀ v, Y v | HasEdgeData _ P.ports.get δ (univ.1.map (y · |>.1))} := by
        rw [Fintype.card_subtype, ← filter_filter, card_filter, card_filter]
        convert! (sum_sections (LabelledSite.vertex name) _
          fun m => if HasEdgeData _ P.ports.get δ m then 1 else 0).symm
    _ = #{y : ∀ v, Y v | (∀ v w, Agree v w (y v) (y w)) ∧ ∀ i, Fits i (δ i) (y (owner i))} :=
        congrArg _ (filter_congr fun y _ => hasEdgeData_iff_pairwise fun i => shows i (y _))
  simp only [count]
  convert! isSmallNetwork_card_solutions (fun v => (few v).trans sites) ports parties Agree owner
    Fits
end VertexModel
end PlaneNet
end

-- New.ModP.ParabolicBundle.Degree
section
open Filter Topology RankModule CatZeroCone CatZeroCone.Ultralimit MetricLatticeHom
open scoped NNReal
noncomputable section
namespace ParabolicBundle.LimitBundleFiltration
open WeightCone BundleFiltration
variable {K : Type} [Field K] [Infinite K] {M : RankModule K} {X : Type*} [CatZeroCone X]
  [WeightCone K M X] (ξ : LimitBundleFiltration X)
def DegreeLE (d : ℝ) : Prop := ∃ (ζ : ℕ → BundleFiltration M) (D : ℕ → ℝ),
  Represents ζ ξ ∧ Tendsto D (hyperfilter ℕ) (𝓝 d) ∧
    ∀ k, (ζ k).HasFiniteDegreeSteps ∧ (ζ k).quotientDegree / scale X k ≤ D k
def HasFiniteDegree : Prop := ∃ d, ξ.DegreeLE d
def degree : ℝ := sInf {d | ξ.DegreeLE d}
variable {ξ} {d d' : ℝ} (z : X)
theorem degreeLE_const : (const z).DegreeLE 0 :=
  let ⟨_, _, jumps, limit⟩ := exists_isIntegralApproximation z
  ⟨_, 0, represents_mapUltralimit _ limit, tendsto_const_nhds,
    fun k => ⟨.const ((jumps k).isFinite.smul _), by simp [quotientDegree_const]⟩⟩
variable (X) in
theorem isClosed_degreeLE : IsClosed {q : LimitBundleFiltration X × ℝ | q.1.DegreeLE q.2} :=
  isClosed_setOf_exists_represents Nat.hyperfilter_le_atTop
    (S := fun k (ζ : BundleFiltration M) D =>
      ζ.HasFiniteDegreeSteps ∧ ζ.quotientDegree / scale X k ≤ D)
namespace DegreeLE
variable (h : ξ.DegreeLE d)
include h
theorem nonneg : 0 ≤ d :=
  let ⟨_, _, _, limit, bound⟩ := h
  ge_of_tendsto' limit fun k =>
    (div_nonneg (quotientDegree_nonneg _) (by positivity)).trans (bound k).2
theorem mono (le : d ≤ d') : ξ.DegreeLE d' :=
  let ⟨ζ, D, hζ, limit, bound⟩ := h
  ⟨ζ, fun k => max (D k) d', hζ, by simpa [le] using limit.max (tendsto_const_nhds (x := d')),
    fun k => (bound k).imp_right le_max_of_le_left⟩
theorem smul (c : ℝ≥0) : DegreeLE (c • ξ) (c * d) :=
  let ⟨_, _, hζ, limit, bound⟩ := h
  ⟨_, _, hζ.smul c, limit.const_mul _, fun k =>
    ⟨(bound k).1.smul c, by grw [quotientDegree_smul, mul_div_assoc, (bound k).2]⟩⟩
theorem pullback (φ : RationalMap K) : (ξ.pullback φ).DegreeLE (φ.degree * d) :=
  let ⟨_, _, hζ, limit, bound⟩ := h
  ⟨_, _, represents_mapUltralimit _ hζ, limit.const_mul _,
    fun k => ⟨(bound k).1.pullback
      φ, by grw [(bound k).1.quotientDegree_pullback_le, mul_div_assoc, (bound k).2]⟩⟩
theorem degree_le : ξ.degree ≤ d := csInf_le ⟨0, fun _ => nonneg⟩ h
end DegreeLE
theorem degree_nonneg (ξ : LimitBundleFiltration X) : 0 ≤ ξ.degree :=
  Real.sInf_nonneg fun _ => DegreeLE.nonneg
theorem hasFiniteDegree_const : (const z).HasFiniteDegree := ⟨0, degreeLE_const z⟩
theorem degree_const : (const z).degree = 0 :=
  (degreeLE_const z).degree_le.antisymm (degree_nonneg _)
theorem HasFiniteDegree.degreeLE (hξ : ξ.HasFiniteDegree) : ξ.DegreeLE ξ.degree :=
  ((isClosed_degreeLE X).preimage (.prodMk_right ξ)).csInf_mem hξ ⟨0, fun _ => DegreeLE.nonneg⟩
theorem HasFiniteDegree.pullback (hξ : ξ.HasFiniteDegree) (φ : RationalMap K) :
    (ξ.pullback φ).HasFiniteDegree :=
  ⟨_, hξ.degreeLE.pullback φ⟩
theorem degreeLE_iff : ξ.DegreeLE d ↔ ξ.HasFiniteDegree ∧ ξ.degree ≤ d :=
  ⟨fun h => ⟨⟨d, h⟩, h.degree_le⟩, fun h => h.1.degreeLE.mono h.2⟩
end ParabolicBundle.LimitBundleFiltration
end
end

-- New.ModP.ParabolicBundle.LocalParabolicDegree
section
open Filter Topology RankModule CatZeroCone CatZeroCone.Ultralimit RealFiltration
  MetricLatticeHom
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace ParabolicBundle
open WeightCone LimitBundleFiltration BundleFiltration
variable {K : Type} [Field K] [Infinite K] {M : RankModule K} {X : Type*} [CatZeroCone X]
  [WeightCone K M X] (s : OnePoint K)
def localParabolicDegree (z : X) (ξ : LimitBundleFiltration X) : ℝ :=
  ((localPairing s).atScales (scale_pos X)).pair ξ (const z)
theorem tendsto_localDegree_div_scale {z : X} {ξ : LimitBundleFiltration X} {w : ℕ → M.Filtration}
    {ζ : ℕ → BundleFiltration M} (hw : Represents (fun k => (scale X k)⁻¹ • w k) (toUltralimit z))
    (hζ : Represents ζ ξ) : Tendsto (fun k => (ζ k).localDegree s (w k) / scale X k) (hyperfilter ℕ)
      (𝓝 (localParabolicDegree s z ξ)) := by
  simpa only [localParabolicDegree, localDegree, RealFiltration.map_smul,
    smul_inv_smul₀ (scale_pos X _).ne'] using!
    (localPairing s).tendsto_atScales (scale_pos X) hζ
      (represents_mapUltralimit (Subbundle.const M) hw)
variable (z z' : X) (ξ η : LimitBundleFiltration X)
theorem localParabolicDegree_zero_left : localParabolicDegree s (0 : X) ξ = 0 := by
  rw [localParabolicDegree, LimitBundleFiltration.const_zero, BusemannPairing.zero_right]
theorem localParabolicDegree_smul_right (c : ℝ≥0) :
    localParabolicDegree s z (c • ξ) = c * localParabolicDegree s z ξ := by
  simp only [localParabolicDegree, BusemannPairing.smul_left]
theorem localParabolicDegree_sub_sub_le :
    localParabolicDegree s z ξ - localParabolicDegree s z' ξ -
      (localParabolicDegree s z η - localParabolicDegree s z' η) ≤ dist z z' * dist ξ η := by
  unfold localParabolicDegree
  grw [sub_sub_sub_comm, BusemannPairing.sub_sub_le, (isConeEmbedding_const X).isometry.dist_eq,
    one_mul, mul_comm]
theorem localParabolicDegree_sub_le_norm_mul_dist :
    localParabolicDegree s z ξ - localParabolicDegree s z η ≤ ‖z‖ * dist ξ η := by
  simpa only [localParabolicDegree_zero_left, sub_zero, CatZeroCone.norm_def] using
    localParabolicDegree_sub_sub_le s z 0 ξ η
theorem localParabolicDegree_le_norm_mul_norm : localParabolicDegree s z ξ ≤ ‖z‖ * ‖ξ‖ := by
  grw [localParabolicDegree, le_of_abs_le (BusemannPairing.abs_pair_le ..),
    LimitBundleFiltration.norm_const, one_mul]
theorem continuous_localParabolicDegree :
    Continuous (localParabolicDegree s z : LimitBundleFiltration X → ℝ) := by
  unfold localParabolicDegree
  exact BusemannPairing.continuous_pair _ _
theorem mul_localParabolicDegree_le_pullback {φ : RationalMap K} {t : OnePoint K} {c : ℕ}
    (hc : c ≤ φ.multiplicity s t) : c * localParabolicDegree t z ξ ≤
      localParabolicDegree s ((c : ℝ≥0) • z) (ξ.pullback φ) := by
  obtain rfl | pos := eq_zero_or_pos c
  · simp [localParabolicDegree_zero_left]
  obtain rfl := RationalMap.apply_eq_of_le_multiplicity pos.ne' hc
  obtain ⟨w, R, model⟩ := exists_isIntegralApproximation z
  have scaled : Represents _ (toUltralimit ((c : ℝ≥0) • z)) :=
    (isConeEmbedding_toUltralimit X).map_smul c z ▸ (model.natCast_smul c).represents
  have stage (k) : c * (localDegree (φ s) (w k) (ξ.out k) / scale X k) ≤
      localDegree s ((c : ℝ≥0) • w k) ((ξ.out k).map (Subbundle.pullback φ)) / scale X k := by
    grw [← mul_div_assoc, mul_localDegree_le _ _ (model.hasIntegerJumps k) hc]
  exact le_of_tendsto_of_tendsto'
    ((tendsto_localDegree_div_scale _ model.represents ξ.represents_out).const_mul _)
    (tendsto_localDegree_div_scale s scaled (represents_mapUltralimit _ ξ.represents_out)) stage
theorem localParabolicDegree_le_inner_fibre : localParabolicDegree s z ξ ≤ ⟪ξ.fibre s, z⟫ := by
  obtain ⟨w, R, integral, hw⟩ := exists_isIntegralApproximation z
  have stage (k) : localDegree s (w k) (ξ.out k) / scale X k ≤
      ⟪BundleFiltration.fibre (ξ.out k) s, (scale X k)⁻¹ • w k⟫ := by
    grw [localDegree_le _ _ (integral k), CatZeroCone.inner_smul_right, NNReal.coe_inv,
      inv_mul_eq_div]
  calc _ ≤ ⟪ξ.limitFibre s, toUltralimit z⟫ :=
        le_of_tendsto_of_tendsto' (tendsto_localDegree_div_scale s hw ξ.represents_out)
          ((represents_mapUltralimit _ ξ.represents_out).tendsto_inner hw) stage
    _ ≤ _ := inner_limitFibre_le ..
variable {s z ξ} in
theorem fibre_eq_of_le_localParabolicDegree (short : ‖ξ‖ ≤ ‖z‖)
    (full : ‖z‖ ^ 2 ≤ localParabolicDegree s z ξ) : ξ.fibre s = z :=
  eq_of_norm_le_of_sq_le_inner ((norm_fibre_le ..).trans short) le_rfl
    (full.trans (localParabolicDegree_le_inner_fibre ..))
theorem localParabolicDegree_const : localParabolicDegree s z (const z') = ⟪z, z'⟫ := by
  rw [inner_comm]
  refine ((localParabolicDegree_le_inner_fibre s z _).trans_eq (by rw [fibre_const])).antisymm ?_
  grw [localParabolicDegree, ← BusemannPairing.inner_le, inner_const_const, one_mul]
theorem localParabolicDegree_add_inner_le :
    localParabolicDegree s z ξ + ⟪ξ, const z'⟫ ≤ localParabolicDegree s ((ConeAdd.coneAdd z z')) ξ := by
  let P := (localPairing (M := M) s).atScales (scale_pos X)
  have exact : P.pair (const z') (const z) ≤ 1 * ⟪const z', const z⟫ := by
    rw [← localParabolicDegree, localParabolicDegree_const, inner_const_const, inner_comm, one_mul]
  have ascent : P.pair ξ (const z) + 1 * ⟪const z', ξ⟫ ≤ P.pair ξ ((ConeAdd.coneAdd (const z) (const z'))) :=
    P.pair_add_inner_le_pair_coneAdd_of_pair_le ξ exact
  simpa [localParabolicDegree, const_coneAdd, inner_comm ξ] using ascent
end ParabolicBundle
end
end

-- New.ModP.ParabolicBundle.ParabolicDegree
section
open Filter Topology RankModule CatZeroCone CatZeroCone.Ultralimit RealFiltration
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace ParabolicBundle
open WeightCone LimitBundleFiltration
variable {K : Type} [Field K] {M : RankModule K} {X : Type*} [CatZeroCone X] [WeightCone K M X]
    {ι : Type}
variable [Infinite K] [Fintype ι]
def parabolicDegree (ν : ι ↪ OnePoint K) (z : ι → X)
    (ξ : LimitBundleFiltration X) : ℝ :=
  ∑ v, localParabolicDegree (ν v) (z v) ξ - ξ.degree
variable (ν : ι ↪ OnePoint K) (z : ι → X) {ξ : LimitBundleFiltration X}
theorem parabolicDegree_const (y : X) :
    parabolicDegree ν z (.const y) = ∑ v, ⟪z v, y⟫ := by
  simp [parabolicDegree, localParabolicDegree_const, degree_const]
variable {ν} in
theorem LimitBundleFiltration.HasFiniteDegree.sum_sub_le_parabolicDegree_pullback
    (h : ξ.HasFiniteDegree) {φ : RationalMap K} {t : ι → OnePoint K} {m : ι → ℕ}
    (ramified : ∀ v, m v ≤ φ.multiplicity (ν v) (t v)) :
    ∑ v, m v * localParabolicDegree (t v) (z v) ξ - φ.degree * ξ.degree ≤
      parabolicDegree ν (fun v => (m v : ℝ≥0) • z v) (ξ.pullback φ) :=
  sub_le_sub (Finset.sum_le_sum fun v _ => mul_localParabolicDegree_le_pullback _ _ _ (ramified v))
    (h.degreeLE.pullback φ).degree_le
theorem le_parabolicDegree_iff_degreeLE {c : ℝ} : ξ.HasFiniteDegree ∧ c ≤ parabolicDegree ν z ξ ↔
    ξ.DegreeLE (∑ v, localParabolicDegree (ν v) (z v) ξ - c) := by
  rw [parabolicDegree, le_sub_comm, degreeLE_iff]
theorem isClosed_le_parabolicDegree : IsClosed {p : LimitBundleFiltration X × ℝ |
    p.1.HasFiniteDegree ∧ p.2 ≤ parabolicDegree ν z p.1} := by
  have continuous : Continuous fun p : LimitBundleFiltration X × ℝ =>
      (p.1, ∑ v, localParabolicDegree (ν v) (z v) p.1 - p.2) :=
    continuous_fst.prodMk ((continuous_finsetSum _ fun v _ =>
      (continuous_localParabolicDegree (ν v) (z v)).comp continuous_fst).sub continuous_snd)
  simpa only [le_parabolicDegree_iff_degreeLE] using! (isClosed_degreeLE X).preimage continuous
variable {z} {w : ι → ℕ → M.Filtration} {R : ι → ℕ → ℕ}
  (h : ∀ v, RealFiltration.IsIntegralApproximation (scale X) (toUltralimit (z v)) (w v) (R v))
  {c : ℝ}
include h
theorem le_parabolicDegree_iff_exists_represents :
    ξ.HasFiniteDegree ∧ c ≤ parabolicDegree ν z ξ ↔
    ∃ (ζ : ℕ → BundleFiltration M) (C : ℕ → ℝ), Represents ζ ξ ∧ Tendsto C (hyperfilter ℕ) (𝓝 c) ∧
      ∀ k, (ζ k).HasFiniteDegreeSteps ∧ C k ≤ (ζ k).parabolicDegree ν (w · k) / (scale X) k := by
  let S (ζ : ℕ → BundleFiltration M) (k) :=
    (ζ k).parabolicDegree ν (w · k) / (scale X) k + (ζ k).quotientDegree / (scale X) k
  have contacts {ζ} (hζ : Represents ζ ξ) :
      Tendsto (S ζ) (hyperfilter ℕ) (𝓝 (∑ v, localParabolicDegree (ν v) (z v) ξ)) := by
    refine (tendsto_finsetSum .univ fun v _ =>
      tendsto_localDegree_div_scale (ν v) (h v).represents hζ).congr fun k => ?_
    simp [S, BundleFiltration.parabolicDegree, ← add_div, Finset.sum_div]
  rw [le_parabolicDegree_iff_degreeLE]
  constructor <;> rintro ⟨ζ, B, hζ, limit, bound⟩
  · refine ⟨ζ, S ζ - B, hζ, by simpa using! (contacts hζ).sub limit, fun k => ⟨(bound k).1, ?_⟩⟩
    grw [Pi.sub_apply, ← (bound k).2, add_sub_cancel_right]
  · refine ⟨ζ, S ζ - B, hζ, (contacts hζ).sub limit, fun k => ⟨(bound k).1, ?_⟩⟩
    grw [Pi.sub_apply, (bound k).2, add_sub_cancel_left]
theorem exists_isGradientOn_parabolicDegree :
    ∃ η, IsIntegralApproximation (scale X) η (fun k => harderNarasimhanFiltration ν (w · k)) (∑ v, R v ·) ∧
      IsGradientOn {ξ | ξ.HasFiniteDegree} (parabolicDegree ν z) η := by
  have jumps (k v) := (h v).hasIntegerJumps k
  let β (k) := ((scale X) k)⁻¹ • harderNarasimhanFiltration ν (w · k)
  have bounded : IsBoundedUnder (· ≤ ·) (hyperfilter ℕ) (‖β ·‖) := by
    refine (isBoundedUnder_le_sum .univ fun v _ => (h v).represents.bounded).mono_le
      (.of_forall fun k => ?_)
    simp only [β, Finset.sum_apply, CatZeroCone.norm_smul, ← Finset.mul_sum]
    grw [norm_harderNarasimhanFiltration_le (jumps k)]
  let η : LimitBundleFiltration X := ofFamily _ β
  have hη : Represents β η := ⟨bounded, rfl⟩
  have stage (k) : IsGradientOn {ζ | ζ.HasFiniteDegreeSteps}
      (fun ζ => ζ.parabolicDegree ν (w · k) / (scale X) k) (β k) := by
    have gradient := isGradientOn_harderNarasimhanFiltration (ν := ν) (jumps k)
    refine ⟨gradient.mem.smul _, fun ζ mem => ?_, ?_⟩
    · grw [gradient.le_inner ζ mem, CatZeroCone.inner_smul_left, NNReal.coe_inv, inv_mul_eq_div]
    · simp [β, parabolicDegree_smul, gradient.apply_self_eq_norm_sq, CatZeroCone.norm_smul, field]
  have attained : η.HasFiniteDegree ∧ ‖η‖ ^ 2 ≤ parabolicDegree ν z η :=
    (le_parabolicDegree_iff_exists_represents ν h).2 ⟨β, _, hη, hη.tendsto_norm.pow 2,
      fun k => ⟨(stage k).mem, (stage k).norm_sq_le⟩⟩
  have le_inner (ξ) (hξ : HasFiniteDegree ξ) : parabolicDegree ν z ξ ≤ ⟪η, ξ⟫ := by
    obtain ⟨ζ, C, hζ, limit, ge⟩ := (le_parabolicDegree_iff_exists_represents ν h).1 ⟨hξ, le_rfl⟩
    exact le_of_tendsto_of_tendsto' limit (hη.tendsto_inner hζ) fun k =>
      (ge k).2.trans ((stage k).le_inner _ (ge k).1)
  exact ⟨η, ⟨(hasIntegerJumps_harderNarasimhanFiltration <| jumps ·), hη⟩, attained.1,
    le_inner, attained.2⟩
end ParabolicBundle
end
end

-- New.ModP.ParabolicBundle.HNFiltration.Basic
section
open Filter Topology RankModule CatZeroCone CatZeroCone.Ultralimit MetricLatticeHom
open scoped NNReal RealInnerProductSpace
namespace ParabolicBundle
open WeightCone LimitBundleFiltration
open RealFiltration (IsIntegralApproximation)
variable {K : Type} [Field K] [Infinite K] {M : RankModule K} {X : Type*} [CatZeroCone X]
  [WeightCone K M X] {ι κ : Type} [Fintype ι] [Fintype κ]
noncomputable def hnFiltration (ν : ι ↪ OnePoint K) (z : ι → X) : LimitBundleFiltration X :=
  gradientOn {ξ | ξ.HasFiniteDegree} (parabolicDegree ν z)
variable (ν : ι ↪ OnePoint K) (z z' : ι → X) (s : OnePoint K)
theorem isGradientOn_hnFiltration :
    IsGradientOn {ξ | ξ.HasFiniteDegree} (parabolicDegree ν z) (hnFiltration ν z) := by
  choose w R model using fun v => exists_isIntegralApproximation (z v)
  obtain ⟨η, -, gradient⟩ := exists_isGradientOn_parabolicDegree ν model
  rwa [hnFiltration, gradient.gradientOn_eq]
variable {z} in
theorem isIntegralApproximation_limitFibre {w : ι → ℕ → M.Filtration} {R : ι → ℕ → ℕ}
    (h : ∀ v, IsIntegralApproximation (scale X) (toUltralimit (z v)) (w v) (R v)) :
    IsIntegralApproximation (scale X) ((hnFiltration ν z).limitFibre s)
      (fun k => (harderNarasimhanFiltration ν (w · k)).fibre s) (∑ v, R v ·) := by
  obtain ⟨η, approximation, gradient⟩ := exists_isGradientOn_parabolicDegree ν h
  rw [hnFiltration, gradient.gradientOn_eq]
  exact approximation.map (Subbundle.fibre s)
section Subcone
variable {Y : Type*} [CatZeroCone Y] {j : Y → X} (hj : IsConeEmbedding j) (y : ι → Y)
theorem hnFiltration_comap : letI := comap hj
    hnFiltration ν y = hnFiltration ν (j <| y ·) := by
  unfold hnFiltration parabolicDegree localParabolicDegree
  rfl
theorem fibre_hnFiltration_comap {w : Y} (eq : j w = (hnFiltration ν (j <| y ·)).fibre s) :
    letI := comap hj
    (hnFiltration ν y).fibre s = w := by
  let := comap hj
  refine ((isConeEmbedding_toUltralimit Y).eq_nearest_of_dist_le ?_).symm
  rw [hnFiltration_comap ν hj]
  exact (congrArg (dist _ <| toUltralimit ·) eq).trans_le
    ((isConeEmbedding_toUltralimit X).dist_apply_nearest_le ..)
end Subcone
section Naturality
variable {ν} {φ : RationalMap K} {ν' : κ ↪ OnePoint K} {j : κ → ι} {m : κ → ℕ}
  (cover : φ.HasFibres ν' ν j m) (f : M.Hom M) {g : X → X}
  (induced : ∀ u, toUltralimit (g u) = f.subspaceHom.mapUltralimit (toUltralimit u))
include cover induced in
theorem limitFibre_hnFiltration_naturality :
    (hnFiltration ν' fun w => (m w : ℝ≥0) • g (z (j w))).limitFibre s =
      (φ.degree : ℝ≥0) • f.subspaceHom.mapUltralimit ((hnFiltration ν z).limitFibre (φ s)) := by
  choose x R model using fun v => exists_isIntegralApproximation (z v)
  have weights (w) : IsIntegralApproximation (scale X) (toUltralimit ((m w : ℝ≥0) • g (z (j w))))
      (fun k => (m w : ℝ≥0) • (x (j w) k).map f.subspaceHom) (m w * R (j w) ·) := by
    rw [(isConeEmbedding_toUltralimit X).map_smul, induced]
    exact ((model (j w)).map _).natCast_smul (m w)
  have left := isIntegralApproximation_limitFibre ν' s weights
  have right :=
    ((isIntegralApproximation_limitFibre ν (φ s) model).map f.subspaceHom).natCast_smul φ.degree
  exact left.represents.unique right.represents fun k => by
    rw [fibre_harderNarasimhanFiltration_naturality (model · |>.hasIntegerJumps k) s f cover]
include cover in
theorem fibre_hnFiltration_pullback : (hnFiltration ν' fun w => (m w : ℝ≥0) • z (j w)).fibre s =
    (φ.degree : ℝ≥0) • (hnFiltration ν z).fibre (φ s) := by
  have same (ξ : Ultrapower M.Filtration) : (1 : M.Hom M).subspaceHom.mapUltralimit ξ = ξ :=
    (represents_mapUltralimit _ ξ.represents_out).unique ξ.represents_out fun _ => rfl
  have limit : (hnFiltration ν' fun w => (m w : ℝ≥0) • z (j w)).limitFibre s =
      (φ.degree : ℝ≥0) • (hnFiltration ν z).limitFibre (φ s) := by
    rw [limitFibre_hnFiltration_naturality z s cover 1 (g := (·)) (by simp [same]), same]
  rw [fibre, fibre, limit, IsConeEmbedding.nearest_smul]
include induced in
theorem fibre_hnFiltration_map
    (converges : (hnFiltration ν z).limitFibre s = toUltralimit ((hnFiltration ν z).fibre s)) :
    (hnFiltration ν (g <| z ·)).fibre s = g ((hnFiltration ν z).fibre s) := by
  classical
  have identity : (RationalMap.mobius 1).HasFibres ν ν id 1 :=
    RationalMap.hasFibres_mobius 1 fun _ => one_smul ..
  have limit : (hnFiltration ν (g <| z ·)).limitFibre s =
      f.subspaceHom.mapUltralimit ((hnFiltration ν z).limitFibre s) := by
    simpa using limitFibre_hnFiltration_naturality z s identity f induced
  rw [converges, ← induced] at limit
  exact fibre_eq_of_limitFibre_eq limit
end Naturality
theorem fibre_hnFiltration_mobius [DecidableEq K] (γ : GL (Fin 2) K) {ν' : ι ↪ OnePoint K}
    (hν : ∀ v, γ • ν' v = ν v) :
    (hnFiltration ν' z).fibre s = (hnFiltration ν z).fibre (γ • s) := by
  simpa using! fibre_hnFiltration_pullback z s (RationalMap.hasFibres_mobius γ hν)
theorem dist_hnFiltration_le :
    dist (hnFiltration ν z) (hnFiltration ν z') ≤ ∑ v, dist (z v) (z' v) := by
  refine (isGradientOn_hnFiltration ν z).dist_le_of_lipschitz_sub (isGradientOn_hnFiltration ν z')
    ?_ (by positivity)
  simp only [parabolicDegree, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_le_sum fun v _ => localParabolicDegree_sub_sub_le ..
theorem dist_fibre_hnFiltration_le :
    dist ((hnFiltration ν z).fibre s) ((hnFiltration ν z').fibre s) ≤ ∑ v, dist (z v) (z' v) :=
  (dist_fibre_le _ _ s).trans (dist_hnFiltration_le ν z z')
theorem continuous_hnFiltration : Continuous fun z : ι → X => hnFiltration ν z := by
  refine (LipschitzWith.of_dist_le_mul (K := Fintype.card ι) fun z z' => ?_).continuous
  grw [dist_hnFiltration_le, dist_le_pi_dist z z']
  simp
theorem parabolicDegree_le_inner_hnFiltration {ξ : LimitBundleFiltration X}
    (hξ : ξ.HasFiniteDegree) :
    parabolicDegree ν z ξ ≤ ⟪ξ, hnFiltration ν z⟫ :=
  ((isGradientOn_hnFiltration ν z).le_inner ξ hξ).trans_eq (inner_comm ..)
theorem sum_inner_le_inner_hnFiltration (u : X) :
    ∑ v, ⟪z v, u⟫ ≤ ⟪hnFiltration ν z, const u⟫ := by
  rw [← parabolicDegree_const ν]
  exact (isGradientOn_hnFiltration ν z).le_inner _ (hasFiniteDegree_const _)
theorem sum_inner_le_inner_fibre_hnFiltration (u : X) :
    ∑ v, ⟪z v, u⟫ ≤ ⟪(hnFiltration ν z).fibre s, u⟫ :=
  (sum_inner_le_inner_hnFiltration ν z u).trans (inner_const_le_inner_fibre _ s u)
theorem parabolicDegree_add_sum_inner_le {ξ : LimitBundleFiltration X} (hξ : ξ.HasFiniteDegree)
    (y : ι → X) : parabolicDegree ν z ξ + ∑ v, ⟪ξ, const (y v)⟫ ≤
      ⟪ξ, hnFiltration ν fun v => (ConeAdd.coneAdd (z v) (y v))⟫ := by
  grw [← parabolicDegree_le_inner_hnFiltration ν _ hξ, parabolicDegree, parabolicDegree,
    sub_add_eq_add_sub, ← Finset.sum_add_distrib, localParabolicDegree_add_inner_le]
variable {ν z z'} in
theorem parabolicDegree_add_mul_inner_le {c : ℝ≥0} {ξ ζ : LimitBundleFiltration X}
    (near : ∑ v, dist (z' v) (z v) ≤ c * ‖ξ‖)
    (rises : c * ‖ξ‖ ^ 2 ≤ parabolicDegree ν z' ξ - parabolicDegree ν z ξ)
    (finite : ζ.HasFiniteDegree) :
    parabolicDegree ν z ζ + c * ⟪ξ, ζ⟫ ≤ ⟪ζ, hnFiltration ν z'⟫ := by
  let rise (η) := ∑ v, (localParabolicDegree (ν v) (z' v) η - localParabolicDegree (ν v) (z v) η)
  have rise_eq (η) : parabolicDegree ν z' η - parabolicDegree ν z η = rise η := by
    simp [rise, parabolicDegree]
  have lipschitz (t : ℝ≥0) := calc rise ξ - t * rise ζ
    _ = rise ξ - rise (t • ζ) := by
        simp only [rise, localParabolicDegree_smul_right, Finset.mul_sum, mul_sub]
    _ ≤ dist ξ (t • ζ) * (c * ‖ξ‖) := by
        grw [← Finset.sum_sub_distrib, localParabolicDegree_sub_sub_le, ← Finset.sum_mul, near,
          mul_comm]
  have steepest : c * ⟪ξ, ζ⟫ ≤ rise ζ :=
    mul_inner_le_of_lipschitz ζ c.coe_nonneg lipschitz (rises.trans_eq (rise_eq ξ))
  linarith [rise_eq ζ, parabolicDegree_le_inner_hnFiltration ν z' finite]
theorem norm_hnFiltration_sumElim_sq_le (ν : ι ⊕ κ ↪ OnePoint K) (z : ι → X) (y : κ → X) :
    letI h := hnFiltration (.trans .inl ν) z
    ‖hnFiltration ν (Sum.elim z y)‖ ^ 2 ≤
      ‖h‖ ^ 2 + 2 * ∑ w, localParabolicDegree (ν (.inr w)) (y w) h + (∑ w, ‖y w‖) ^ 2 := by
  set h := hnFiltration (.trans .inl ν) z
  set h' := hnFiltration ν (Sum.elim z y)
  let c (ξ) := ∑ w, localParabolicDegree (ν (.inr w)) (y w) ξ
  have gradient := isGradientOn_hnFiltration ν (Sum.elim z y)
  have new : ‖h'‖ ^ 2 ≤ ⟪h', h⟫ + c h' := by
    grw [gradient.norm_sq_le, ← parabolicDegree_le_inner_hnFiltration _ z gradient.mem]
    simp [c, h', parabolicDegree, sub_add_eq_add_sub]
  have lipschitz : c h' - c h ≤ (∑ w, ‖y w‖) * dist h' h := by
    grw [← Finset.sum_sub_distrib, localParabolicDegree_sub_le_norm_mul_dist, Finset.sum_mul]
  linarith [two_mul_le_add_sq (∑ w, ‖y w‖) (dist h' h), dist_sq_eq h' h]
theorem norm_hnFiltration_sq_add_two_mul_degree_le :
    ‖hnFiltration ν z‖ ^ 2 + 2 * (hnFiltration ν z).degree ≤ (∑ v, ‖z v‖) ^ 2 := by
  set h := hnFiltration ν z
  have attained : ‖h‖ ^ 2 ≤ (∑ v, ‖z v‖) * ‖h‖ - h.degree := by
    grw [(isGradientOn_hnFiltration ν z).norm_sq_le, parabolicDegree,
      localParabolicDegree_le_norm_mul_norm, Finset.sum_mul]
  linarith [two_mul_le_add_sq (∑ v, ‖z v‖) ‖h‖]
theorem norm_hnFiltration_le : ‖hnFiltration ν z‖ ≤ ∑ v, ‖z v‖ := by
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ => dist_nonneg)
  linarith [norm_hnFiltration_sq_add_two_mul_degree_le ν z, (hnFiltration ν z).degree_nonneg]
theorem norm_fibre_hnFiltration_le : ‖(hnFiltration ν z).fibre s‖ ≤ ∑ v, ‖z v‖ :=
  (norm_fibre_le ..).trans (norm_hnFiltration_le ν z)
theorem hnFiltration_comp_of_eq_zero (e : κ ↪ ι) (zero : ∀ v ∉ Set.range e, z v = 0) :
    hnFiltration (e.trans ν) (fun k => z (e k)) = hnFiltration ν z := by
  have same : parabolicDegree (e.trans ν) (fun k => z (e k)) = parabolicDegree ν z :=
    funext fun ξ => congrArg (· - ξ.degree) <| Fintype.sum_of_injective e e.injective _ _
      (fun v off => by rw [zero v off, localParabolicDegree_zero_left]) fun _ => rfl
  rw [hnFiltration, same, hnFiltration]
theorem fibre_hnFiltration_mobius_equiv [DecidableEq K] (γ : GL (Fin 2) K) {ν' : κ ↪ OnePoint K}
    (e : κ ≃ ι) (hν : ∀ w, γ • ν' w = ν (e w)) :
    (hnFiltration ν' (z <| e ·)).fibre s = (hnFiltration ν z).fibre (γ • s) := calc
  _ = (hnFiltration (e.toEmbedding.trans ν) (z <| e ·)).fibre (γ • s) :=
      fibre_hnFiltration_mobius _ _ s γ hν
  _ = _ := congrArg (·.fibre (γ • s)) (hnFiltration_comp_of_eq_zero ν z e.toEmbedding (by simp))
theorem fibre_hnFiltration_comp_equiv {a : K} (ne : a ≠ 0) (b : K) (e : ι ≃ ι)
    (nodes : ∀ v, (ν v).map (a * · + b) = ν (e v)) (u : K) :
    (hnFiltration ν (z <| e ·)).fibre u = (hnFiltration ν z).fibre (a * u + b : K) := by
  classical
  let γ : GL (Fin 2) K := .mkOfDetNeZero !![a, b; 0, 1] (by simpa)
  have affine (s : OnePoint K) : γ • s = s.map (a * · + b) := by
    cases s <;> simp [γ, OnePoint.smul_some_eq_ite, OnePoint.smul_infty_eq_ite]
  rw [fibre_hnFiltration_mobius_equiv ν z _ γ e fun v => (affine _).trans (nodes v), affine]
  rfl
section Shift
variable {z} {n : X}
theorem fibre_hnFiltration_coneAdd_smul_of_inner_le
    (tight : ⟪(hnFiltration ν z).fibre s, n⟫ ≤ ∑ v, ⟪z v, n⟫) (a : ι → ℝ≥0) :
    (hnFiltration ν fun v => (ConeAdd.coneAdd (z v) (a v • n))).fibre s = (ConeAdd.coneAdd ((hnFiltration ν z).fibre s) ((∑ v, a v) • n)) :=
  eq_coneAdd_sum_smul rfl (dist_fibre_hnFiltration_le ..) tight
    (sum_inner_le_inner_fibre_hnFiltration ..)
theorem hnFiltration_coneAdd_smul_eq_const {m : X} (constant : hnFiltration ν z = const m)
    (tight : ⟪m, n⟫ ≤ ∑ v, ⟪z v, n⟫) (a : ι → ℝ≥0) :
    hnFiltration ν (fun v => (ConeAdd.coneAdd (z v) (a v • n))) = const ((ConeAdd.coneAdd m ((∑ v, a v) • n))) := by
  rw [← inner_const_const, ← constant] at tight
  rw [const_coneAdd, const_smul, ← constant]
  exact eq_coneAdd_sum_smul (norm_eq := norm_const n) (dist_le := dist_hnFiltration_le ..)
    (before := tight) (after := sum_inner_le_inner_hnFiltration ν _ n)
end Shift
variable {z} in
theorem hnFiltration_eq_const {m : X} (short : ‖hnFiltration ν z‖ ≤ ‖m‖)
    (sees : ‖m‖ ^ 2 ≤ ∑ v, ⟪z v, m⟫) : hnFiltration ν z = const m :=
  (isGradientOn_hnFiltration ν z).eq_of_norm_le (hasFiniteDegree_const m) (by rwa [norm_const])
    (by rwa [norm_const, parabolicDegree_const])
theorem hnFiltration_smul_eq_const_sum_smul (a : ι → ℝ≥0) (x : X) :
    hnFiltration ν (a · • x) = const ((∑ v, a v) • x) := by
  refine hnFiltration_eq_const ν ?_ ?_
  · simpa [CatZeroCone.norm_smul, Finset.sum_mul] using norm_hnFiltration_le ν (a · • x)
  · simp [← inner_self, CatZeroCone.inner_smul_left, Finset.sum_mul]
theorem hnFiltration_punit (ν : Unit ↪ OnePoint K) (z : Unit → X) :
    hnFiltration ν z = const (z ()) := by
  simpa using hnFiltration_smul_eq_const_sum_smul ν 1 (z ())
theorem LimitBundleFiltration.HasFiniteDegree.localParabolicDegree_le {ξ : LimitBundleFiltration X}
    (h : ξ.HasFiniteDegree) (s) (x : X) :
    localParabolicDegree s x ξ ≤ ⟪ξ, const x⟫ + ξ.degree := by
  simpa [parabolicDegree, hnFiltration_punit] using!
    parabolicDegree_le_inner_hnFiltration (.punit s) (fun _ : Unit => x) h
theorem hnFiltration_smul_coneAdd_smul (p q : ι → ℝ≥0) (x y : X) :
    hnFiltration ν (fun v => (ConeAdd.coneAdd (p v • x) (q v • y))) = const ((ConeAdd.coneAdd ((∑ v, p v) • x) ((∑ v, q v) • y))) :=
  hnFiltration_coneAdd_smul_eq_const ν (hnFiltration_smul_eq_const_sum_smul ν p x)
    (by simp [CatZeroCone.inner_smul_left, Finset.sum_mul]) q
theorem fibre_hnFiltration_elim_const {ν : OnePoint ι ↪ OnePoint K} {w u : X} :
    (hnFiltration ν (·.elim w fun _ => u)).fibre s = (ConeAdd.coneAdd w ((Fintype.card ι : ℝ≥0) • u)) := by
  have constant (ν : Option ι ↪ OnePoint K) :
      hnFiltration ν (·.elim w fun _ => u) = const ((ConeAdd.coneAdd w ((Fintype.card ι : ℝ≥0) • u))) := by
    convert hnFiltration_smul_coneAdd_smul ν (·.elim 1 0) (·.elim 0 1) w u with (_ | _) <;> simp
  exact (congrArg (fibre · s) (constant ν)).trans (fibre_const ..)
theorem dist_fibre_hnFiltration_elim_le (ν : Option ι ↪ OnePoint K) (w : X) :
    dist ((hnFiltration ν (·.elim w z)).fibre s) w ≤ ∑ i, ‖z i‖ := by
  have alone : (hnFiltration ν (·.elim w fun _ => 0)).fibre s = w := by
    simpa using! fibre_hnFiltration_elim_const (ν := ν) (w := w) (u := 0) s
  simpa [alone, ← CatZeroCone.norm_def] using
    dist_fibre_hnFiltration_le ν (·.elim w z) (·.elim w fun _ => 0) s
variable {ν z z'} in
theorem hnFiltration_eq_const_of_le_sub {c : ℝ≥0} {ξ : LimitBundleFiltration X} {n : X}
    (added : hnFiltration ν z' = (ConeAdd.coneAdd (c • ξ) (const n))) (near : ∑ v, dist (z' v) (z v) ≤ c * ‖ξ‖)
    (falls : c * ‖ξ‖ ^ 2 ≤ parabolicDegree ν z' ξ - parabolicDegree ν z ξ)
    (sees : ‖n‖ ^ 2 ≤ ∑ v, ⟪z v, n⟫) : hnFiltration ν z = const n := by
  have gradient := isGradientOn_hnFiltration ν z
  set h := hnFiltration ν z
  refine hnFiltration_eq_const ν (gradient.norm_le ?_ dist_nonneg) sees
  calc parabolicDegree ν z h
    _ ≤ ⟪h, (ConeAdd.coneAdd (c • ξ) (const n))⟫ - ⟪h, c • ξ⟫ := by
        rw [← added, CatZeroCone.inner_smul_right, inner_comm h ξ, le_sub_iff_add_le]
        exact parabolicDegree_add_mul_inner_le near falls gradient.mem
    _ ≤ ‖n‖ * ‖h‖ := by grw [inner_sub_inner_le, dist_comm, dist_self_coneAdd, norm_const, mul_comm]
variable {z} in
theorem hnFiltration_eq_const_of_coneAdd_smul {a : ι → ℝ≥0} {m n : X}
    (added : hnFiltration ν (fun v => (ConeAdd.coneAdd (z v) (a v • n))) = const ((ConeAdd.coneAdd m ((∑ v, a v) • n))))
    (sees : ‖m‖ ^ 2 ≤ ∑ v, ⟪z v, m⟫) : hnFiltration ν z = const m := by
  refine hnFiltration_eq_const_of_le_sub (c := ∑ v, a v) (ξ := const n)
    (by rw [added, const_coneAdd, const_smul, coneAdd_comm]) ?near ?falls sees
  case near =>
    simp [dist_comm _ (z _), dist_self_coneAdd, CatZeroCone.norm_smul, norm_const, Finset.sum_mul]
  case falls =>
    simp only [parabolicDegree_const, norm_const, inner_comm _ n]
    grw [← inner_add_inner_le]
    simp [CatZeroCone.inner_smul_right, inner_self, Finset.sum_add_distrib, Finset.sum_mul]
theorem hnFiltration_fin_two (ν : Fin 2 ↪ OnePoint K) (z : Fin 2 → X) :
    hnFiltration ν z = const ((ConeAdd.coneAdd (z 0) (z 1))) := by
  convert hnFiltration_smul_coneAdd_smul ν ![1, 0] ![0, 1] (z 0) (z 1) using 2 <;>
    simp [funext_iff]
theorem card_mul_norm_sq_add_sum_dist_sq_le (ν : Option ι ↪ OnePoint K) (z : Option ι → X) :
    letI m (a : ι) := (ConeAdd.coneAdd (z none) ((Fintype.card ι : ℝ≥0) • z a))
    Fintype.card ι * ‖hnFiltration ν z‖ ^ 2 +
      ∑ a : ι, dist ((hnFiltration ν z).fibre (ν a)) (m a) ^ 2 ≤ ∑ a, ‖m a‖ ^ 2 := by
  have gradient := isGradientOn_hnFiltration ν z
  set h := hnFiltration ν z
  set N := Fintype.card ι
  let c := ⟪h, const (z none)⟫
  let b (a : ι) := localParabolicDegree (ν a) (z a) h
  have le_sum_inner := calc (N * ‖h‖ ^ 2 : ℝ)
    _ ≤ N * (c + ∑ a, b a) := by
        grw [gradient.norm_sq_le, parabolicDegree, Fintype.sum_option,
          gradient.mem.localParabolicDegree_le (ν none), add_sub_right_comm, add_sub_cancel_right]
    _ = ∑ a, (c + N * b a) := by simp [N, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
    _ ≤ ∑ a : ι, ⟪h.fibre (ν a), (ConeAdd.coneAdd (z none) ((N : ℝ≥0) • z a))⟫ := Finset.sum_le_sum fun a _ => by
        grw [← inner_add_inner_le, CatZeroCone.inner_smul_right, NNReal.coe_natCast,
          ← localParabolicDegree_le_inner_fibre (ν a) (z a), ← inner_const_le_inner_fibre]
  have short : ∑ a : ι, ‖h.fibre (ν a)‖ ^ 2 ≤ N * ‖h‖ ^ 2 := by
    grw [norm_fibre_le] <;> simp [N, CatZeroCone.norm_nonneg]
  simp only [dist_sq_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith
theorem hnFiltration_eq_const_of_balanced [Nonempty ι] (ν : Option ι ↪ OnePoint K)
    {z : Option ι → X} {m : X}
    (balanced : ∀ a : ι, (ConeAdd.coneAdd (z none) ((Fintype.card ι : ℝ≥0) • z a)) = m) :
    hnFiltration ν z = const m := by
  have short : ‖hnFiltration ν z‖ ^ 2 ≤ ‖m‖ ^ 2 := by
    simpa [balanced, Fintype.card_pos] using
      (le_add_of_nonneg_right (by positivity)).trans (card_mul_norm_sq_add_sum_dist_sq_le ν z)
  have rest (a : ι) : ⟪z a, m⟫ = (‖m‖ ^ 2 - ⟪z none, m⟫) / Fintype.card ι := by
    simp [← balanced a, norm_coneAdd_sq_eq_inner_add_inner, CatZeroCone.inner_smul_left,
      inner_comm]
  exact hnFiltration_eq_const ν (le_of_sq_le_sq short dist_nonneg) (by simp [rest, field])
section Mean
variable [Nonempty ι] (x : ι → X) {t : ℝ≥0}
noncomputable def meanHNFiltration (ν : ι ↪ OnePoint K) (t : ℝ≥0) : LimitBundleFiltration X :=
  (Fintype.card ι * t)⁻¹ • hnFiltration ν fun i => t • x i
variable {x ν} {o : X} {r : ℝ} (ne : t ≠ 0)
include ne
theorem dist_meanHNFiltration_const_le (le : ∀ i, dist (x i) o ≤ r) :
    dist (meanHNFiltration x ν t) (const o) ≤ r := by
  have constant : meanHNFiltration (fun _ => o) ν t = const o := by
    simp [meanHNFiltration, hnFiltration_smul_eq_const_sum_smul, ← const_smul, smul_smul, ne,
      -mul_inv_rev]
  have weights (i) : dist (t • x i) (t • o) ≤ t * r := by grw [dist_smul_smul, le]
  rw [← constant, meanHNFiltration, meanHNFiltration, dist_smul_smul]
  grw [dist_hnFiltration_le, weights]
  simp [field]
theorem norm_meanHNFiltration_le (ν : ι ↪ OnePoint K) (le : ∀ i, ‖x i‖ ≤ r) :
    ‖meanHNFiltration x ν t‖ ≤ r := by
  simpa only [LimitBundleFiltration.const_zero, CatZeroCone.norm_def] using
    dist_meanHNFiltration_const_le (o := 0) ne le
theorem le_inner_meanHNFiltration (le : ∀ i, r ≤ ⟪x i, o⟫) :
    r ≤ ⟪meanHNFiltration x ν t, const o⟫ := by
  have weights (i) : t * r ≤ ⟪t • x i, o⟫ := by grw [CatZeroCone.inner_smul_left, ← le]
  rw [meanHNFiltration, CatZeroCone.inner_smul_left]
  grw [← sum_inner_le_inner_hnFiltration, ← weights]
  simp [field]
theorem dist_meanHNFiltration_sq_le {ξ : LimitBundleFiltration X} {e : ℝ}
    (finite : ξ.HasFiniteDegree) (short : ‖ξ‖ ≤ r) (le : ∀ i, ‖x i‖ ≤ r)
    (large : (Fintype.card ι * t : ℝ≥0) * r ^ 2 - e ≤ parabolicDegree ν (t • x ·) ξ) :
    dist ξ (meanHNFiltration x ν t) ^ 2 ≤ 2 * e / (Fintype.card ι * t : ℝ≥0) :=
  dist_inv_smul_sq_le (by positivity) short (norm_meanHNFiltration_le ne ν le)
    (large.trans (parabolicDegree_le_inner_hnFiltration ν _ finite))
theorem le_parabolicDegree_meanHNFiltration {ν : ι ⊕ κ ↪ OnePoint K} {z : κ → X} {b : ℝ}
    (least : ∀ i, r ≤ ‖x i‖)
    (long : ∑ i, t * ‖x i‖ ^ 2 + b ≤ r * ‖hnFiltration ν (Sum.elim (t • x ·) z)‖) :
    b - (∑ w, ‖z w‖) ^ 2 / (Fintype.card ι * t) ≤
      parabolicDegree (.trans .inr ν) z (meanHNFiltration x (.trans .inl ν) t) := by
  set y := (t • x ·)
  set h := hnFiltration ν (Sum.elim y z)
  have gradient := isGradientOn_hnFiltration (.trans .inl ν) y
  set g := hnFiltration (.trans .inl ν) y
  let M := Fintype.card ι * t
  let S := ∑ i, t * ‖x i‖
  let γ := ∑ w, localParabolicDegree (ν (.inr w)) (z w) g
  have total := calc M * r
    _ = ∑ _ : ι, t * r := by simp [M, mul_assoc]
    _ ≤ S := Finset.sum_le_sum fun i _ => by grw [least i]
  have exceeds := calc S ^ 2 + M * b
    _ ≤ M * (∑ i, t * ‖x i‖ ^ 2 + b) := by
        grw [sq_sum_le_card_mul_sum_sq]
        simp [M, mul_pow, ← Finset.mul_sum, sq (t : ℝ), mul_assoc, mul_add]
    _ ≤ S * ‖h‖ := by
        grw [long, ← mul_assoc, total]
        exact CatZeroCone.norm_nonneg _
    _ ≤ (S ^ 2 + ‖h‖ ^ 2) / 2 := by linarith [two_mul_le_add_sq S ‖h‖]
  have added : ‖h‖ ^ 2 ≤ ‖g‖ ^ 2 + 2 * γ + (∑ w, ‖z w‖) ^ 2 :=
    norm_hnFiltration_sumElim_sq_le ν y z
  have attained : ‖g‖ ^ 2 + 2 * g.degree ≤ S ^ 2 := by
    simpa only [y, CatZeroCone.norm_smul] using
      norm_hnFiltration_sq_add_two_mul_degree_le (.trans .inl ν) y
  calc b - (∑ w, ‖z w‖) ^ 2 / M
    _ = M⁻¹ * (M * b - (∑ w, ‖z w‖) ^ 2) := by simp [M, field]
    _ ≤ M⁻¹ * (γ - g.degree) := by
        gcongr _ * ?_
        linarith [sq_nonneg (∑ w, ‖z w‖)]
    _ ≤ parabolicDegree (.trans .inr ν) z (M⁻¹ • g) := by
        grw [parabolicDegree, (gradient.mem.degreeLE.smul M⁻¹).degree_le]
        simp [localParabolicDegree_smul_right, ← Finset.mul_sum, mul_sub, γ]
end Mean
section Scale
variable (h : ℝ≥0) (ν : ι ↪ OnePoint K) (z z' : ι → X) (s : OnePoint K)
noncomputable abbrev hnFibreInUnit : X := h⁻¹ • (hnFiltration ν (h • z ·)).fibre s
variable [NeZero h]
theorem dist_hnFibreInUnit_le :
    dist (hnFibreInUnit h ν z s) (hnFibreInUnit h ν z' s) ≤ ∑ i, dist (z i) (z' i) := by
  grw [dist_smul_smul, dist_fibre_hnFiltration_le]
  simp [dist_smul_smul, ← Finset.mul_sum, NeZero.ne]
theorem norm_hnFibreInUnit_le : ‖hnFibreInUnit h ν z s‖ ≤ ∑ i, ‖z i‖ := by
  grw [CatZeroCone.norm_smul, norm_fibre_hnFiltration_le]
  simp [CatZeroCone.norm_smul, ← Finset.mul_sum, NeZero.ne]
variable {h ν z s} {n : X}
theorem sum_inner_le_inner_hnFibreInUnit : ∑ i, ⟪z i, n⟫ ≤ ⟪hnFibreInUnit h ν z s, n⟫ := by
  grw [CatZeroCone.inner_smul_left, ← sum_inner_le_inner_fibre_hnFiltration]
  simp [CatZeroCone.inner_smul_left, ← Finset.mul_sum, NeZero.ne]
theorem hnFibreInUnit_coneAdd_smul (tight : ⟪hnFibreInUnit h ν z s, n⟫ ≤ ∑ i, ⟪z i, n⟫)
    (a : ι → ℝ≥0) :
    hnFibreInUnit h ν (fun i => (ConeAdd.coneAdd (z i) (a i • n))) s = (ConeAdd.coneAdd (hnFibreInUnit h ν z s) ((∑ i, a i) • n)) :=
  eq_coneAdd_sum_smul rfl (dist_hnFibreInUnit_le ..) tight sum_inner_le_inner_hnFibreInUnit
theorem hnFibreInUnit_eq_of_eq_const (const : hnFiltration ν (h • z ·) = .const (h • n)) :
    hnFibreInUnit h ν z s = n := by
  rw [hnFibreInUnit, const, LimitBundleFiltration.fibre_const, inv_smul_smul₀ (NeZero.ne h)]
end Scale
end ParabolicBundle
end

-- New.ModP.ParabolicBundle.HNFiltration.Frobenius
section
open Polynomial Filter Topology RankModule MetricLattice CatZeroCone
  CatZeroCone.Ultralimit RealFiltration
open scoped NNReal RealInnerProductSpace
namespace ParabolicBundle
open LimitBundleFiltration WeightCone OnePoint
variable {p : ℕ} [Fact p.Prime] {M : RankModule (AlgebraicClosure (ZMod p))} {ι : Type}
theorem tendsto_pow_factorial : Tendsto (fun k : ℕ => (p ^ k.factorial : ℝ≥0)) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (mod_cast (Fact.out : p.Prime).one_lt)).comp
    factorial_tendsto_atTop
noncomputable instance : WeightCone (AlgebraicClosure (ZMod p)) M M.Filtration where
  scale k := p ^ k.factorial
  scale_pos _ := NeZero.pos _
  tendsto_scale := tendsto_pow_factorial
  toUltralimit := ofConst _
  isConeEmbedding_toUltralimit := isConeEmbedding_ofConst
theorem represents_toUltralimit_iff_tendsto {x : ℕ → M.Filtration} {y : M.Filtration} :
    Represents x (toUltralimit y) ↔ Tendsto x (hyperfilter ℕ) (𝓝 y) := by
  have constant : Represents (fun _ => y) (toUltralimit y) := .const y
  rw [tendsto_iff_dist_tendsto_zero]
  exact ⟨fun h => by simpa using h.tendsto_dist constant,
    constant.congr_dist (.of_forall fun _ => (dist_comm ..).le)⟩
variable [Fintype ι] (ν : ι ↪ OnePoint (AlgebraicClosure (ZMod p))) (z z' : ι → M.Filtration) (s : OnePoint (AlgebraicClosure (ZMod p)))
theorem mean_fibre_hnFiltration : ((hnFiltration ν z).fibre s).mean = ∑ v, (z v).mean := by
  have mul_le (c : ℝ) : c * ∑ v, (z v).mean ≤ c * ((hnFiltration ν z).fibre s).mean := by
    simpa only [inner_const_right, Finset.mul_sum] using
      sum_inner_le_inner_fibre_hnFiltration ν z s (RealFiltration.const c)
  linarith [mul_le 1, mul_le (-1)]
variable {z} in
theorem fibre_hnFiltration_shift (c : ι → ℝ) :
    (hnFiltration ν fun v => (z v).shift (c v)).fibre s =
      ((hnFiltration ν z).fibre s).shift (∑ v, c v) := by
  have shift (z : ι → M.Filtration) (ε : ℝ) (a : ι → ℝ≥0) :
      (hnFiltration ν fun v => (z v).shift (a v * ε)).fibre s =
        ((hnFiltration ν z).fibre s).shift (∑ v, a v * ε) := by
    simpa [RealFiltration.smul_const, coneAdd_const, Finset.sum_mul] using
      fibre_hnFiltration_coneAdd_smul_of_inner_le ν s (z := z) (n := .const ε)
        (by simp [inner_const_right, mean_fibre_hnFiltration, Finset.mul_sum]) a
  have split (v) : c v = (c v).toNNReal * 1 + (-c v).toNNReal * -1 := by simp [← sub_eq_add_neg]
  rw [funext split]
  simp only [Finset.sum_add_distrib, ← RealFiltration.shift_shift, shift]
theorem eventually_hasFibres_pow_factorial : ∀ᶠ k : ℕ in atTop,
    (RationalMap.pow (AlgebraicClosure (ZMod p)) (p ^ k.factorial)).HasFibres ν ν id (fun _ => p ^ k.factorial) ∧
      RationalMap.pow (AlgebraicClosure (ZMod p)) (p ^ k.factorial) s = s := by
  filter_upwards [eventually_all.2 (eventually_map_pow_factorial_eq_self <| ν ·),
    eventually_map_pow_factorial_eq_self s] with k nodes fixed
  exact ⟨RationalMap.hasFibres_pow_char nodes, (RationalMap.pow_apply ..).trans fixed⟩
theorem eventually_fibre_hnFiltration_inv_smul :
    ∀ᶠ k in atTop, ∀ {M : RankModule (AlgebraicClosure (ZMod p))} (z : ι → M.Filtration),
      (hnFiltration ν ((((p : ℝ≥0) ^ Nat.factorial k))⁻¹ • z ·)).fibre s = (((p : ℝ≥0) ^ Nat.factorial k))⁻¹ • (hnFiltration ν z).fibre s := by
  filter_upwards [eventually_hasFibres_pow_factorial ν s] with k ⟨cover, fixed⟩ M z
  simpa [eq_inv_smul_iff₀, fixed, NeZero.ne p] using
    (fibre_hnFiltration_pullback ((((p : ℝ≥0) ^ Nat.factorial k))⁻¹ • z ·) s cover).symm
theorem induction_on_hasIntegerJumps {motive : (ι → M.Filtration) → Prop} (z : ι → M.Filtration)
    (integer : ∀ w (R : ℕ), (∀ v, (w v).HasIntegerJumps R) → motive w)
    (scale : ∀ᶠ k in atTop, ∀ w, motive w → motive ((((p : ℝ≥0) ^ Nat.factorial k))⁻¹ • w ·))
    (closed : IsClosed {z | motive z}) : motive z := by
  choose w R model using fun v => exists_isIntegralApproximation (z v)
  refine closed.mem_of_tendsto
    (tendsto_pi_nhds.2 fun v => represents_toUltralimit_iff_tendsto.1 (model v).represents) ?_
  filter_upwards [Nat.hyperfilter_le_atTop scale] with k divide
  exact divide _ (integer _ (⨆ v, R v k)
    fun v => ((model v).hasIntegerJumps k).mono (Finite.le_ciSup (R · k) v))
variable {z} in
theorem limitFibre_hnFiltration_of_tendsto {w R : ι → _} {y}
    (model : ∀ v, IsIntegralApproximation (scale M.Filtration) (toUltralimit (z v)) (w v) (R v))
    (fibres : Tendsto (fun k => (((p : ℝ≥0) ^ Nat.factorial k))⁻¹ • (harderNarasimhanFiltration ν (w · k)).fibre s)
      (hyperfilter ℕ) (𝓝 y)) : (hnFiltration ν z).limitFibre s = toUltralimit y :=
  (isIntegralApproximation_limitFibre ν s model).represents.unique
    (represents_toUltralimit_iff_tendsto.2 fibres) fun _ => rfl
section Integer
variable {z} {R : ι → ℕ} (hz : ∀ v, (z v).HasIntegerJumps (R v))
include hz
theorem fibre_hnFiltration_eq_fibre_harderNarasimhanFiltration :
    (hnFiltration ν z).fibre s = (harderNarasimhanFiltration ν z).fibre s := by
  have model (v) : IsIntegralApproximation (scale M.Filtration) (toUltralimit (z v)) ((fun ntIndexF2 => ((p : ℝ≥0) ^ Nat.factorial ntIndexF2) • z v))
      (p ^ ·.factorial * R v) :=
    { hasIntegerJumps k := mod_cast (hz v).natCast_smul (p ^ k.factorial)
      represents := represents_toUltralimit_iff_tendsto.2 (by simp [scale, NeZero.ne p]) }
  let y := (harderNarasimhanFiltration ν z).fibre s
  have constant : ∀ᶠ k in atTop,
      (((p : ℝ≥0) ^ Nat.factorial k))⁻¹ • (harderNarasimhanFiltration ν (((p : ℝ≥0) ^ Nat.factorial k) • z ·)).fibre s = y := by
    filter_upwards [eventually_hasFibres_pow_factorial ν s] with k ⟨cover, fixed⟩
    simpa [y, inv_smul_eq_iff₀, fixed, NeZero.ne p] using!
      fibre_harderNarasimhanFiltration_naturality hz s 1 cover
  have limit : (hnFiltration ν z).limitFibre s = toUltralimit y :=
    limitFibre_hnFiltration_of_tendsto ν s model
      (tendsto_nhds_of_eventually_eq (Nat.hyperfilter_le_atTop constant))
  exact fibre_eq_of_limitFibre_eq limit
theorem hasIntegerJumps_fibre_hnFiltration :
    ((hnFiltration ν z).fibre s).HasIntegerJumps (∑ v, R v) :=
  fibre_hnFiltration_eq_fibre_harderNarasimhanFiltration ν s hz ▸
    hasIntegerJumps_fibre_harderNarasimhanFiltration hz s
end Integer
theorem limitFibre_hnFiltration :
    (hnFiltration ν z).limitFibre s = toUltralimit ((hnFiltration ν z).fibre s) := by
  choose w R model using fun v => exists_isIntegralApproximation (z v)
  have weights : Tendsto (fun k v => (((p : ℝ≥0) ^ Nat.factorial k))⁻¹ • w v k) (hyperfilter ℕ) (𝓝 z) :=
    tendsto_pi_nhds.2 fun v => represents_toUltralimit_iff_tendsto.1 (model v).represents
  have fibres : ∀ᶠ k in atTop,
      (hnFiltration ν ((((p : ℝ≥0) ^ Nat.factorial k))⁻¹ • w · k)).fibre s =
        (((p : ℝ≥0) ^ Nat.factorial k))⁻¹ • (harderNarasimhanFiltration ν (w · k)).fibre s := by
    filter_upwards [eventually_fibre_hnFiltration_inv_smul ν s] with k scaled
    rw [scaled, fibre_hnFiltration_eq_fibre_harderNarasimhanFiltration ν s fun v =>
      (model v).hasIntegerJumps k]
  refine limitFibre_hnFiltration_of_tendsto ν s model ?_
  exact ((((continuous_hnFiltration ν).fibre s).tendsto z).comp weights).congr'
    (Nat.hyperfilter_le_atTop fibres)
theorem norm_fibre_hnFiltration : ‖(hnFiltration ν z).fibre s‖ = ‖hnFiltration ν z‖ := by
  rw [← (isConeEmbedding_toUltralimit _).norm_map, ← limitFibre_hnFiltration, norm_limitFibre]
theorem inner_hnFiltration_le_inner_fibre (ξ : LimitBundleFiltration M.Filtration) :
    ⟪ξ, hnFiltration ν z⟫ ≤ ⟪ξ.fibre s, (hnFiltration ν z).fibre s⟫ :=
  ξ.inner_le_inner_fibre (limitFibre_hnFiltration ν z s)
variable {z z'} in
theorem fibre_hnFiltration_mono (le : ∀ v, z v ≤ z' v) : (LimitBundleFiltration.fibre (hnFiltration ν z) s) ≤ (LimitBundleFiltration.fibre (hnFiltration ν z') s) := by
  suffices meet : ∀ w : ι ⊕ ι → M.Filtration,
      ((LimitBundleFiltration.fibre (hnFiltration ν (fun v => w (.inl v) ⊓ w (.inr v))) s)) ≤ (LimitBundleFiltration.fibre (hnFiltration ν (fun v => w (.inr v))) s) by
    simpa [inf_eq_left.2 (le _)] using meet (Sum.elim z z')
  intro w
  induction w using induction_on_hasIntegerJumps with
  | integer w R jumps =>
    have meet (v) := (jumps (.inl v)).inf (jumps (.inr v))
    have right (v) := jumps (.inr v)
    rw [fibre_hnFiltration_eq_fibre_harderNarasimhanFiltration ν s meet,
      fibre_hnFiltration_eq_fibre_harderNarasimhanFiltration ν s right]
    exact fibre_harderNarasimhanFiltration_mono meet s right fun _ => inf_le_right
  | scale =>
    filter_upwards [eventually_fibre_hnFiltration_inv_smul ν s] with k scaled w le
    simpa only [← RealFiltration.smul_inf, scaled] using smul_le_smul_of_le _ le
  | closed =>
    have ch := continuous_hnFiltration (X := M.Filtration) ν
    have ci : Continuous (fun y : ι ⊕ ι → M.Filtration => fun v : ι => y (Sum.inl v) ⊓ y (Sum.inr v)) :=
      continuous_pi fun v => (continuous_apply (Sum.inl v)).inf (continuous_apply (Sum.inr v))
    have cr : Continuous (fun y : ι ⊕ ι → M.Filtration => fun v : ι => y (Sum.inr v)) :=
      continuous_pi fun v => continuous_apply (Sum.inr v)
    exact isClosed_le ((ch.comp ci).fibre s) ((ch.comp cr).fibre s)
theorem map_parabolicSections_le_step_fibre_hnFiltration (r : ι → ℝ) (e : ℕ) :
    (parabolicSections ν z r (e + 1)).valuesAt s ≤ ((LimitBundleFiltration.fibre (hnFiltration ν z) s)).step (∑ v, r v - e) := by
  have fibres : Tendsto (fun R : ℕ => (LimitBundleFiltration.fibre (hnFiltration ν (fun v => (z v).truncate R)) s)) atTop (𝓝 ((LimitBundleFiltration.fibre (hnFiltration ν z) s))) :=
    (((continuous_hnFiltration _).fibre _).tendsto z).comp <|
      tendsto_pi_nhds.2 fun v => (z v).tendsto_truncate
  refine (isClosed_setOf_le_step _ _).mem_of_tendsto fibres ?_
  filter_upwards [eventually_all.2 fun v => tendsto_natCast_atTop_atTop.eventually_ge_atTop (r v)]
    with R large
  have bounded (v) : (((z v).shift (R - r v)).truncate R).IsBounded R := isBounded_truncate _ _
  choose w jumps step_eq _ using fun v => (bounded v).exists_rounding (↑) (by simp)
  have step_le (v) (j : ℕ) : (z v).step (r v - j) ≤ (w v).step (R - j) := by
    simp only [step_eq, step_truncate, step_shift]
    split_ifs <;> simp_all
  have weight_le (v) : w v ≤ ((z v).truncate R).shift (R - r v) := fun a => by
    grw [step_eq, antitone_step _ (Int.le_ceil a)]
    simp only [step_truncate, step_shift]
    grind [le_top, bot_le, NNReal.coe_natCast]
  calc _ ≤ (parabolicSections ν w (fun _ => R) (e + 1)).valuesAt s :=
        ValuedModule.Sub.map_mono _ (parabolicSections_mono step_le)
    _ ≤ ((LimitBundleFiltration.fibre (hnFiltration ν w) s)).step ((∑ _ : ι, R : ℕ) - e) := by
        rw [fibre_hnFiltration_eq_fibre_harderNarasimhanFiltration ν s jumps,
          step_fibre_harderNarasimhanFiltration jumps]
        exact Subbundle.valuesAt_le_fibre le_rfl
    _ ≤ ((LimitBundleFiltration.fibre (hnFiltration ν (fun v => ((z v).truncate R).shift (R - r v))) s)).step ((∑ _ : ι, R : ℕ) - e) :=
        fibre_hnFiltration_mono ν s weight_le _
    _ = ((LimitBundleFiltration.fibre (hnFiltration ν (fun v => (z v).truncate R)) s)).step (∑ v, r v - e) := by
        simp [fibre_hnFiltration_shift, step_shift]
open MvPolynomial (polar) in
variable {ν z s} in
theorem jet_mem_step_fibre_hnFiltration (off : s ∉ Set.range ν) {r : ι → ℝ} {e j k n : ℕ} {x}
    (degree : e + k + j = n) (hx : x ∈ parabolicSections ν z r (n + 1))
    (vanish : ∀ i < j, moduleJet s x i = 0) :
    moduleJet s x (k + j) ∈
      (((LimitBundleFiltration.fibre (hnFiltration ν z) s)).step (∑ v, r v - k * {v | ν v ≠ .infty}.ncard - e)).toSubmodule := by
  classical
  subst degree
  let A := parabolicSections ν z r (e + k + 1)
  obtain ⟨y, hy, shift⟩ : ∃ y ∈ A, ∀ i, moduleJet s x (i + j) = moduleJet s y i :=
    (isSaturatedAt_parabolicSections off).exists_moduleJet_add_eq hx vanish
  let D := polar (frame s · 0) k
  let T := formMatrix D (e + k + 1) (e + 1)
  have value : jetRow s (e + 1) 0 * T = jetRow s (e + k + 1) k := by
    have taylor (F) : (localExpansion s (D F)).coeff 0 = (localExpansion s F).coeff k :=
      (coeff_zero_localExpansion s).trans (MvPolynomial.aeval_polar _)
    exact (formRows_mul_formMatrix _ fun _ => .polar).trans (Matrix.ext fun _ _ => taylor _)
  let loss (v) := if ν v ≠ .infty then k else 0
  have order (v) (i : ℕ) (F) :
      localParameter (ν v) ^ (i - loss v) ∣ D (localParameter (ν v) ^ i * F) := by
    by_cases infinite : ν v = .infty
    ·
      have ne : s ≠ .infty := fun eq => off ⟨v, infinite.trans eq.symm⟩
      simp [D, loss, infinite, polar_localParameter_infty_pow_mul ne]
    · simpa [loss, infinite] using MvPolynomial.pow_sub_dvd_polar i
  have level (v) : ((jetFiltration (ν v) _ (z v)).step (r v)).map T ≤
      (jetFiltration (ν v) _ (z v)).step (r v - loss v) := by
    refine map_formMatrix_step_jetFiltration_le (f := (· - loss v)) (fun _ => .polar)
      (fun i F => ?order) fun i => antitone_step _ ?steps
    case order => simpa using map_dvd (localExpansion (ν v)) (order v i F)
    case steps => grw [sub_sub, ← Nat.cast_add, ← le_add_tsub]
  let B := parabolicSections ν z (fun v => r v - loss v) (e + 1)
  have lowers : A.map T ≤ B :=
    le_iInf fun v => (ValuedModule.Sub.map_mono _ (iInf_le _ v)).trans (level v)
  have jets := calc A.map (jetRow s (e + k + 1) k)
    _ = (A.map T).valuesAt s := by rw [← value, ← ValuedModule.Sub.map_map]
    _ ≤ B.valuesAt s := ValuedModule.Sub.map_mono _ lowers
    _ ≤ ((LimitBundleFiltration.fibre (hnFiltration ν z) s)).step (∑ v, (r v - loss v) - e) := map_parabolicSections_le_step_fibre_hnFiltration ..
    _ = ((LimitBundleFiltration.fibre (hnFiltration ν z) s)).step (∑ v, r v - k * {v | ν v ≠ .infty}.ncard - e) := by
        simp [loss, Finset.sum_ite, Set.ncard_eq_toFinset_card', mul_comm]
  rw [shift k]
  exact ValuedModule.Sub.map_le_iff_forall_onTuples_mem.1 jets y hy
end ParabolicBundle
end

-- New.ModP.ParabolicBundle.HNFiltration.FullContact
section
open Filter Topology RankModule CatZeroCone CatZeroCone.Ultralimit RealFiltration
open scoped NNReal RealInnerProductSpace
theorem Filter.Eventually.exists_embedding {α : Type*} [Infinite α] {P : α → Prop}
    (h : ∀ᶠ a in cofinite, P a) : ∃ t : ℕ ↪ α, ∀ i, P (t i) :=
  let t := (frequently_cofinite_iff_infinite.1 h.frequently).natEmbedding
  ⟨t.trans (.subtype _), fun i => (t i).2⟩
namespace ParabolicBundle
open LimitBundleFiltration
variable {p : ℕ} [Fact p.Prime] {M : RankModule (AlgebraicClosure (ZMod p))} {ι : Type} [Fintype ι]
variable {ν : ι ↪ OnePoint (AlgebraicClosure (ZMod p))} (z : ι → M.Filtration)
section
variable {s : OnePoint (AlgebraicClosure (ZMod p))} (off : s ∉ Set.range ν) {μ : ι ⊕ Unit ↪ OnePoint (AlgebraicClosure (ZMod p))}
  (hμ : ⇑μ = Sum.elim ν fun _ => s) {t : ℝ≥0}
  (le : t * {v | ν v ≠ .infty}.ncard ≤ 1 + t)
include off le
include hμ in
theorem fibre_hnFiltration_add_fibre_of_hasIntegerJumps {w : ι → M.Filtration} {R : ℕ}
    (jumps : ∀ v, (w v).HasIntegerJumps R) :
    (hnFiltration μ ((Sum.elim w fun _ : Unit => t • LimitBundleFiltration.fibre (hnFiltration ν w) s))).fibre s = (1 + t) • (hnFiltration ν w).fibre s := by
  refine (hasIntegerJumps_fibre_hnFiltration ν s jumps).eq_smul (by positivity)
    (by simp [mean_fibre_hnFiltration, mean_smul, add_mul, add_comm]) fun e => ?_
  set H := (hnFiltration ν w).fibre s
  set N := {v | ν v ≠ .infty}.ncard
  set a : ℝ := (∑ _ : ι, R : ℕ) - e
  let Γ := parabolicSections ν w (fun _ => R) (e + 1)
  have values : H.step a = Γ.valuesAt s := by
    simpa only [← fibre_hnFiltration_eq_fibre_harderNarasimhanFiltration ν s jumps] using
      step_fibre_harderNarasimhanFiltration_of_notMem jumps off e
  have jets {x} (hx : x ∈ Γ) {k : ℕ} (hk : k ≤ e) :
      moduleJet s x k ∈ (H.step (a - k * (N - 1))).toSubmodule := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have level : a - k * (N - 1) = ∑ _ : ι, (R : ℝ) - k * N - d := by
      simp [a]
      ring
    exact level ▸ jet_mem_step_fibre_hnFiltration off (j := 0) rfl hx nofun
  have steps (k : ℕ) : H.step (a - k * (N - 1)) ≤ (t • H).step (t * a - k) := by
    refine (step_le_step_smul t ..).trans ((t • H).antitone_step ?_)
    linear_combination (k : ℝ) * (mod_cast le : (t * N : ℝ) ≤ 1 + t)
  let r : ι ⊕ Unit → ℝ := Sum.elim (fun _ => R) fun _ => t * a
  have sections : Γ ≤ parabolicSections μ ((Sum.elim w fun _ : Unit => t • LimitBundleFiltration.fibre (hnFiltration ν w) s)) r (e + 1) := fun x hx => by
    refine mem_parabolicSections.2 ?_
    rw [hμ]
    exact Sum.rec (mem_parabolicSections.1 hx) fun _ k lt => steps k (jets hx (by omega))
  have level : ∑ v, r v - e = (1 + t : ℝ≥0) * a := by
    simp [r, a]
    ring
  rw [values]
  refine (valuesAt_mono sections s).trans ?_
  grw [map_parabolicSections_le_step_fibre_hnFiltration, level]
include hμ in
theorem fibre_hnFiltration_add_fibre :
    (hnFiltration μ ((Sum.elim z fun _ : Unit => t • LimitBundleFiltration.fibre (hnFiltration ν z) s))).fibre s = (1 + t) • ((hnFiltration ν z)).fibre s := by
  induction z using induction_on_hasIntegerJumps with
  | integer w R jumps => exact fibre_hnFiltration_add_fibre_of_hasIntegerJumps off hμ le jumps
  | scale =>
    filter_upwards [eventually_fibre_hnFiltration_inv_smul ν s,
      eventually_fibre_hnFiltration_inv_smul μ s] with k old new w eq
    let c := ((p : ℝ≥0) ^ k.factorial)⁻¹
    have data : (Sum.elim (c • w ·) fun _ : Unit => t • LimitBundleFiltration.fibre (hnFiltration ν (c • w ·)) s) = (c • ((Sum.elim w fun _ : Unit => t • LimitBundleFiltration.fibre (hnFiltration ν w) s)) ·) :=
      funext (Sum.rec (fun _ => rfl) (by simp [c, old, smul_comm t]))
    rw [data, new, old, eq, smul_comm]
  | closed =>
    have continuous : Continuous fun z : ι → M.Filtration => (Sum.elim z fun _ : Unit => t • LimitBundleFiltration.fibre (hnFiltration ν z) s) := continuous_pi <|
      Sum.rec continuous_apply fun _ => ((continuous_hnFiltration ν).fibre s).const_smul t
    have ch := continuous_hnFiltration (X := M.Filtration) ν
    have cm := continuous_hnFiltration (X := M.Filtration) μ
    exact isClosed_eq ((cm.comp continuous).fibre s) ((ch.fibre s).const_smul (1 + t))
theorem mul_norm_sq_le_localParabolicDegree :
    t * ‖(hnFiltration ν z)‖ ^ 2 ≤ localParabolicDegree s (t • ((hnFiltration ν z)).fibre s) (hnFiltration ν z) := by
  let μ : ι ⊕ Unit ↪ OnePoint (AlgebraicClosure (ZMod p)) := ⟨Sum.elim ν fun _ => s,
    ν.injective.sumElim (Function.injective_of_subsingleton _) fun v _ eq => off ⟨v, eq⟩⟩
  have norm_added : ‖hnFiltration μ ((Sum.elim z fun _ : Unit => t • LimitBundleFiltration.fibre (hnFiltration ν z) s))‖ = (1 + t) * ‖(hnFiltration ν z)‖ := by
    rw [← norm_fibre_hnFiltration μ _ s, fibre_hnFiltration_add_fibre z off rfl le]
    simp [CatZeroCone.norm_smul, norm_fibre_hnFiltration]
  have bound : ((1 + t) * ‖(hnFiltration ν z)‖) ^ 2 ≤
      ‖(hnFiltration ν z)‖ ^ 2 + 2 * localParabolicDegree s (t • ((hnFiltration ν z)).fibre s) (hnFiltration ν z) + (t * ‖(hnFiltration ν z)‖) ^ 2 := by
    simpa [norm_added, CatZeroCone.norm_smul, norm_fibre_hnFiltration] using!
      norm_hnFiltration_sumElim_sq_le μ z fun _ => t • ((hnFiltration ν z)).fibre s
  linarith
end
theorem tendsto_meanHNFiltration {t : ℕ ↪ OnePoint (AlgebraicClosure (ZMod p))} (off : ∀ i, t i ∉ Set.range ν) :
    Tendsto (fun n : ℕ => meanHNFiltration (fun i : Fin (n ^ 2) => ((hnFiltration ν z)).fibre (t i))
      (Fin.valEmbedding.trans t) (n : ℝ≥0)⁻¹) atTop (𝓝 (hnFiltration ν z)) := by
  refine Metric.tendsto_nhds.2 fun δ pos => ?_
  filter_upwards [eventually_gt_atTop (Fintype.card ι), (tendsto_const_div_atTop_nhds_zero_nat
    (2 * ((hnFiltration ν z)).degree)).eventually_lt_const (pow_pos pos 2)] with n large small
  have : NeZero n := ⟨large.ne_bot⟩
  let μ : Fin (n ^ 2) ↪ _ := Fin.valEmbedding.trans t
  let y (i) := ((hnFiltration ν z)).fibre (μ i)
  let c : ℝ≥0 := (n : ℝ≥0)⁻¹
  have few : {v | ν v ≠ .infty}.ncard ≤ n := (Set.ncard_le_card _).trans (by simpa using large.le)
  have node (i) : c * ‖(hnFiltration ν z)‖ ^ 2 ≤ localParabolicDegree (μ i) (c • y i) (hnFiltration ν z) :=
    mul_norm_sq_le_localParabolicDegree z (off i)
      (le_add_right (inv_mul_le_one_of_le₀ (mod_cast few) zero_le))
  have total : (Fintype.card (Fin (n ^ 2)) * c : ℝ≥0) = (n : ℝ) := by simp [c, field]
  have contact : n * ‖(hnFiltration ν z)‖ ^ 2 - ((hnFiltration ν z)).degree ≤ parabolicDegree μ (c • y ·) (hnFiltration ν z) := by
    grw [parabolicDegree, ← node, ← total]
    simp [mul_assoc]
  have near : dist (hnFiltration ν z) (meanHNFiltration y μ c) ^ 2 ≤ 2 * ((hnFiltration ν z)).degree / n := by
    rw [← total] at contact ⊢
    exact dist_meanHNFiltration_sq_le (by simp [c, NeZero.ne])
      (isGradientOn_hnFiltration ν z).mem le_rfl (fun _ => (norm_fibre_hnFiltration ..).le) contact
  rw [dist_comm]
  exact lt_of_pow_lt_pow_left₀ 2 pos.le (near.trans_lt small)
variable {z}
theorem hnFiltration_eq_of_eventually {κ : Type} [Fintype κ] {μ : κ ↪ OnePoint (AlgebraicClosure (ZMod p))}
    {y : κ → M.Filtration} (eq : ((hnFiltration ν z)).fibre =ᶠ[cofinite] (hnFiltration μ y).fibre) :
    (hnFiltration ν z) = hnFiltration μ y := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ ↪ _, ∀ i, ((hnFiltration ν z)).fibre (t i) = (hnFiltration μ y).fibre (t i) ∧
      t i ∉ Set.range ν ∧ t i ∉ Set.range μ :=
    (eq.and ((Set.finite_range ν).eventually_cofinite_notMem.and
      (Set.finite_range μ).eventually_cofinite_notMem)).exists_embedding
  obtain ⟨same, off_ν, off_μ⟩ := by simpa only [forall_and] using ht
  refine tendsto_nhds_unique (tendsto_meanHNFiltration z off_ν) ?_
  simpa only [same] using tendsto_meanHNFiltration y off_μ
end ParabolicBundle
end

-- New.Model.Gaussian.Rank.Existence
section
open Filter Finset Tensor Real Matrix Topology Discrete Discrete.PartitionProfile NumberField
open Fintype (card)
open scoped NNReal
noncomputable section
section
namespace Gaussian
end Gaussian
open Gaussian
open Layout
variable {K O κ κ' ι ι' J : Type} [Field K] [NumberField K] [CommRing O] [Algebra (𝓞 K) O]
  [Fintype κ] [Fintype κ'] [Fintype ι] [Fintype ι'] [Fintype J] {F : GeodesicFunctional (𝓞 K)}
  {σ : ValuedPoint O} (G : Stage → F.LocalFunctional σ) (b : κ → Label) (a : ι → Label)
  (m : Matrix κ ι O)
abbrev Gaussian.HasArrayRank (y : ℝ) : Prop := Tendsto (fun S => stageSize S b a m (G S)) lateStages (𝓝 y)
variable {G b a m} {y y' : ℝ}
theorem Gaussian.exists_hasArrayRank_of_le {f} (hf : Tendsto f lateStages (𝓝 y))
    (le : ∀ᶠ S in lateStages, stageSize S b a m (G S) ≤ f S) : ∃ z ≤ y, HasArrayRank G b a m z :=
  have bounded : ∀ᶠ S in lateStages, ‖stageSize S b a m (G S)‖ ≤ y + 1 := by
    filter_upwards [le, hf.eventually_le_const (lt_add_one y)] with S le near
    grw [norm_of_nonneg (stageSize_nonneg ..), le, near]
  have limit := Ultrafilter.tendsto_limUnder_of_norm_le _ bounded
  ⟨_, le_of_tendsto_of_tendsto limit hf le, limit⟩
theorem Gaussian.limUnder_le {f} : (∃ z ≤ y, Tendsto f lateStages (𝓝 z)) → limUnder lateStages f ≤ y
  | ⟨_, le, limit⟩ => limit.limUnder_eq.trans_le le
theorem Gaussian.HasArrayRank.convex [F.IsHomogeneous] {θ θ' : ℝ} {g g' b b' a a'}
    (h : HasArrayRank G (frames g b) (frames g' a) m y)
    (h' : HasArrayRank G (frames g b') (frames g' a') m y') (hθ : 0 ≤ θ) (hθ' : 0 ≤ θ')
    (add_eq : θ + θ' = 1) : ∃ z ≤ θ * y + θ' * y',
      HasArrayRank G (frames g (θ • b + θ' • b')) (frames g' (θ • a + θ' • a')) m z := by
  have weight := eventually_logWeight_smul_add_smul F add_eq
  refine exists_hasArrayRank_of_le ((h.const_mul θ).add (h'.const_mul θ')) ?_
  filter_upwards [eventually_mean_le g hθ hθ' add_eq b b',
    eventually_mean_le g' hθ hθ' add_eq a a',
    eventually_all.2 fun k => weight (g k) (b k) (b' k),
    eventually_all.2 fun i => weight (g' i) (a i) (a' i)] with S rows columns hb ha
  set b'' := θ • b + θ' • b'
  set a'' := θ • a + θ' • a'
  let Z (b a) := stageSize S (frames g b) (frames g' a) m (G S)
  have hZ (b a) : 0 ≤ Z b a := stageSize_nonneg ..
  suffices geometric : Z b'' a'' ≤ Z b a ^ θ * Z b' a' ^ θ' from
    geometric.trans (geom_mean_le_arith_mean2_weighted hθ hθ' (hZ b a) (hZ b' a') add_eq)
  refine stageSize_le_of_blockSize_le m _
    (mul_nonneg (rpow_nonneg (hZ b a) _) (rpow_nonneg (hZ b' a') _)) fun n x => ?_
  let w (b a) := blockWeight F (frames g b) (frames g' a) x
  let z (b a) := (blockLayout (frames g b) (frames g' a) x).size (G S).functional
      (algebraMap O σ.Ω ∘ blockCoeff x m)
  have hw (b a) : 0 ≤ w b a := (exp_pos _).le
  have hz (b a) : 0 ≤ z b a := size_nonneg ..
  have affine : w b'' a'' = w b a ^ θ * w b' a' ^ θ' := by
    simp only [w, blockWeight, ← exp_mul, ← exp_add, sum_mul, ← sum_add_distrib]
    congr! 2 with l
    simp only [frames, b'', a'', Pi.add_apply, Pi.smul_apply, hb, ha]
    ring
  have logConvex : z b'' a'' ≤ z b a ^ θ * z b' a' ^ θ' := by
    let L (b a) := arrayLayout S (frames g b) (frames g' a)
    have refines : (L b a).mean (L b' a') θ θ' ≤ (L b'' a'').partitionAt :=
      le_inf (mean_le_comap (rows _) _ inf_le_left inf_le_left)
        (mean_le_comap (columns _) _ inf_le_right inf_le_right)
    have position (b a l) : (blockLayout (frames g b) (frames g' a) x).partitionAt ≤
        ((L b a).comap fun y => y.1 l).partitionAt := fun _ _ _ known => known l
    exact size_le_rpow_mul_rpow _ hθ hθ' add_eq fun p _ _ known l =>
      mean_le_comap refines _ (position b a l) (position b' a' l) p known
  have block (b a) : w b a * z b a ≤ Z b a ^ n := blockSize_le_pow ..
  calc w b'' a'' * z b'' a'' ≤ w b a ^ θ * w b' a' ^ θ' * (z b a ^ θ * z b' a' ^ θ') := by
        grw [affine, logConvex]
    _ = (w b a * z b a) ^ θ * (w b' a' * z b' a') ^ θ' := by
        rw [mul_mul_mul_comm, ← mul_rpow (hw b a) (hz b a), ← mul_rpow (hw b' a') (hz b' a')]
    _ ≤ (Z b a ^ n) ^ θ * (Z b' a' ^ n) ^ θ' :=
        mul_le_mul
          (rpow_le_rpow (mul_nonneg (hw b a) (hz b a)) (block b a) hθ)
          (rpow_le_rpow (mul_nonneg (hw b' a') (hz b' a')) (block b' a') hθ')
          (rpow_nonneg (mul_nonneg (hw b' a') (hz b' a')) _)
          (rpow_nonneg (pow_nonneg (hZ b a) _) _)
    _ = (Z b a ^ θ * Z b' a' ^ θ') ^ n := by
        rw [mul_pow, rpow_pow_comm (hZ b a), rpow_pow_comm (hZ b' a')]
omit [Fintype κ] [Fintype ι] in
theorem Matrix.RespectsLabels.respectsLabelsAt (h : m.RespectsLabels a b) :
    m.RespectsLabelsAt σ a b := fun k i ne => (h k i ne).imp_right fun lower => by
  grw [σ.le_one, NNReal.coe_one, one_mul, lower]
theorem Gaussian.HasArrayRank.mul_mul (h : HasArrayRank G b a m y) {b' a'} {p : Matrix κ' κ O}
    {q : Matrix ι ι' O} (hp : pᵀ.RespectsLabelsAt σ b' b) (hq : q.RespectsLabelsAt σ a' a) :
    ∃ z ≤ y, HasArrayRank G b' a' (p * m * q) z := by
  have free {E o} (short : Tendsto E lateStages (𝓝 {o})) (d) :
      Tendsto (fun S => exp (F.ghzRateOn (E S) * d)) lateStages (𝓝 1) := by
    simpa using (((F.continuous_ghzRateOn.tendsto _).comp short).mul_const d).rexp
  refine exists_hasArrayRank_of_le ?_ (.of_forall fun _ => stageSize_mul_mul_le _ _ hp hq)
  simpa using (h.mul (free tendsto_fullEdges.snd_nhds _)).mul (free tendsto_fullEdges.fst_nhds _)
theorem Gaussian.tendsto_rpow_sum {f : J → Stage → ℝ} {y : J → ℝ} {V : Stage → ℝ}
    (h : ∀ j, Tendsto (f j) lateStages (𝓝 (y j))) (hV : Tendsto V lateStages (𝓝 1)) :
    Tendsto (fun S => (∑ j, f j S ^ (V S)⁻¹) ^ V S) lateStages (𝓝 (∑ j, y j)) := by
  simpa using (tendsto_finsetSum _ fun j _ => (h j).rpow (hV.inv₀ one_ne_zero) (by simp)).rpow hV
    (.inr one_pos)
variable [F.IsCurved]
variable (G) in
theorem Gaussian.tendsto_rate_fullEdges :
    Tendsto (fun S => (G S).functional.ghzRateOn S.fullEdges) lateStages (𝓝 1) := by
  have ends : F.ghzRateOn {rowStart, -rowStart} = 1 := by
    norm_num [F.ghzRateOn_pair, F.dist_eq_norm_sub, rowStart]
  simp only [GeodesicFunctional.LocalFunctional.ghzRateOn_eq]
  exact (F.continuous_ghzRateOn.tendsto' _ _ ends).comp
    (tendsto_fullEdges.fst_nhds.sup_nhds tendsto_fullEdges.snd_nhds)
theorem Gaussian.HasArrayRank.sum {m : J → Matrix κ ι O} {y : J → ℝ}
    (h : ∀ j, HasArrayRank G b a (m j) (y j)) :
    ∃ z ≤ ∑ j, y j, HasArrayRank G b a (∑ j, m j) z := by
  refine exists_hasArrayRank_of_le (tendsto_rpow_sum h (tendsto_rate_fullEdges G))
    (((tendsto_rate_fullEdges G).eventually_const_lt one_pos).mono fun S pos => ?_)
  have coeff : arrayCoeff S F σ b a (∑ j, m j) = ∑ j, arrayCoeff S F σ b a (m j) := by
    simp [funext_iff, arrayCoeff, Matrix.sum_apply, mul_sum]
  simpa [stageSize, coeff] using size_sum_le (G S).functional (L := arrayLayout S b a) pos _
variable [F.IsHomogeneous]
theorem Gaussian.hasArrayRank_frame (g η ξ β α) : HasArrayRank G (fun _ : Unit => frame g (η, β))
    (fun _ : Unit => frame g (ξ, α)) 1 (laplace (ξ - η, α + β)) := by
  have squares : siteVariance (ξ - η) / 2 = ∑ n ∈ (ξ - η).support, (η n - ξ n) ^ 2 / 2 * log n.1 :=
    (sum_div ..).trans (sum_congr rfl fun _ _ => by simp; ring)
  rw [laplace, squares]
  refine .congr' ?_
    ((tendsto_finsetSum _ fun _ _ => (tendsto_netRate F ..).mul_const _).const_add _).rexp
  filter_upwards [tendsto_sites.eventually_ge_atTop (ξ - η).support,
    eventually_entrySize_eq σ.Ω g η ξ, eventually_entrySize_eq (𝓞 K) g η η,
    eventually_entrySize_eq (𝓞 K) g ξ ξ] with S inside entry row column
  let E (η ξ : Site →₀ ℝ) :=
    S.count * ∑ n ∈ S.sites, F.ghzRateOn (S.edgesUntil (η n) (ξ n)) * log n.1
  calc _ = exp (α + β + ∑ n ∈ S.sites, S.netRate F (η n) (ξ n) * log n.1) := by
        rw [sum_subset inside (by simp +contextual [Stage.netRate, sub_eq_zero])]
    _ = exp (β - E η η / 2 + (α - E ξ ξ / 2) + E η ξ) := by
        simp only [E, Stage.netRate, mul_assoc, sub_mul, div_mul_eq_mul_div, add_mul, ← mul_sum,
          sum_sub_distrib, ← sum_div, sum_add_distrib]
        ring_nf
    _ = exp (logWeight S F (frame g (η, β)) + logWeight S F (frame g (ξ, α))) *
          entrySize S (G S).functional (g • ofCoeffs η) (g • ofCoeffs ξ) := by
        simp only [E, logWeight, frame, entry, row, column, (G S).ghzRateOn_eq, log_exp, exp_add]
    _ = _ := by
        rw [← size_realPower_smul, stageSize]
        exact congrArg _ (by simp [funext_iff, arrayCoeff])
theorem Gaussian.tendsto_stageSize :
    HasArrayRank G b a m (limUnder lateStages fun S => stageSize S b a m (G S)) := by
  classical
  let one : Matrix Unit Unit O := 1
  have pair (x y) : ∃ z, HasArrayRank G (fun _ => x) (fun _ => y) one z := by
    obtain ⟨g, ⟨η, β⟩, rfl⟩ := exists_frame x
    obtain ⟨g', ⟨ξ, α⟩, rfl⟩ := exists_frame y
    have left := hasArrayRank_frame (G := G) g ((2 : ℝ) • η) 0 β α
    have right := hasArrayRank_frame (G := G) g' 0 ((2 : ℝ) • ξ) β α
    rw [frame_zero, ← frame_zero g'] at left
    rw [frame_zero, ← frame_zero g] at right
    obtain ⟨z, -, limit⟩ := left.convex (g := fun _ => g) (g' := fun _ => g') right
      one_half_pos.le one_half_pos.le (add_halves 1)
    exact ⟨z, by simpa [frames.eq_unfold, ← two_mul] using limit⟩
  have entry (k i) :
      ∃ z, HasArrayRank G b a (single k () (1 : O) * one * single () i (m k i)) z := by
    obtain ⟨_, limit⟩ := pair (b k) (a i)
    refine (limit.mul_mul ?_ ?_).imp fun _ => And.right <;>
      exact RespectsLabels.respectsLabelsAt (by simp +contextual [RespectsLabels, single_apply])
  choose y entry using entry
  obtain ⟨z, -, limit⟩ := HasArrayRank.sum fun x : κ × ι => entry x.1 x.2
  exact tendsto_nhds_limUnder
    ⟨z, by simpa [one, Fintype.sum_prod_type, ← matrix_eq_sum_single] using limit⟩
variable (G)
def Gaussian.profileRank : GaussianRank O where
  rank b a m := limUnder lateStages fun S => stageSize S b a m (G S)
  rank_mul_mul_le _ _ _ hp hq :=
    limUnder_le (tendsto_stageSize.mul_mul hp.respectsLabelsAt hq.respectsLabelsAt)
  rank_sum_le _ _ _ := limUnder_le (HasArrayRank.sum fun _ => tendsto_stageSize)
  sum_le_rank b a m d d' triangular := by
    refine le_of_tendsto_of_tendsto
      (tendsto_rpow_sum (fun _ => tendsto_stageSize) (tendsto_rate_fullEdges G)) tendsto_stageSize
      (((tendsto_rate_fullEdges G).eventually_const_lt one_pos).mono fun S rate_pos => ?_)
    let L := arrayLayout S b a
    have rows (p) (hp : p ∈ S.fullEdge _) : L.partitionAt p ≤ .ker fun (k, _, _) => d k :=
      fun _ _ same => congrArg d (same.1 hp).1
    have columns (p) (hp : p ∈ S.fullEdge _) : L.partitionAt p ≤ .ker fun (_, i, _) => d' i :=
      fun _ _ same => congrArg d' (same.2 hp).1
    have scaled (s) (ne : arrayCoeff S F σ b a m s ≠ 0) : d' s.2.1 ≤ d s.1 :=
      triangular _ _ (ne_zero_of_map (right_ne_zero_of_mul ne))
    have stage := rpow_sum_le_size_of_triangular (G S).functional (rows _ start_mem_edge)
      (columns _ start_mem_edge) (fun p => .imp (rows p) (columns p)) scaled rate_pos
    unfold stageSize arrayCoeff at *
    simpa [apply_ite (algebraMap O σ.Ω), L, Stage.fullEdges] using stage
  convexOn_prod _ _ _ := ⟨convex_univ, fun _ _ _ _ _ _ hθ hθ' add_eq =>
    limUnder_le (tendsto_stageSize.convex tendsto_stageSize hθ hθ' add_eq)⟩
  rank_frame_one _ _ _ := (hasArrayRank_frame ..).limUnder_eq
  rank_localPerm_smul g _ _ _ := by
    refine (tendsto_stageSize.congr' ?_).limUnder_eq
    filter_upwards [tendsto_sites.eventually g.eventually_mem_localPermsOn] with _ hg
    exact (stageSize_smul _ _ hg).symm
theorem Gaussian.hasOrderGE_profileRank (t : ℝ≥0) {a : O} {e : ℝ}
    (size : a ≠ 0 → σ.val a ≤ exp (-(t * e))) :
    ((profileRank G).dilationSlope t).HasOrderGE a e := by
  let N := profileRank G
  let one : Matrix Unit Unit O := 1
  let v := (a • one).bordered
  let p : Unit → Label := fun _ => (0, -e)
  let p' : Unit ⊕ Unit → Label := Sum.elim 0 p
  suffices ranks : N.rank 0 (t • p') v = N.rank 0 (t • p) one from
    congrArg (fun r : ℝ => (r - Fintype.card Unit) / t) ranks
  have lower : N.rank 0 (t • p) one ≤ N.rank 0 (t • p') v :=
    N.rank_submatrix_le 0 (t • p') v id .inr (columns := by simp [p'])
  refine le_antisymm ?_ lower
  have rows : oneᵀ.RespectsLabelsAt σ 0 0 := RespectsLabels.respectsLabelsAt .const
  have columns : v.RespectsLabelsAt σ (t • p') (t • p) := by
    simpa [v, one, p, p', RespectsLabelsAt] using! size
  have limit : HasArrayRank G 0 (t • p) one (N.rank 0 (t • p) one) := tendsto_stageSize
  calc N.rank 0 (t • p') v = N.rank 0 (t • p') (one * one * v) := by simp [one]
    _ ≤ N.rank 0 (t • p) one := limUnder_le (limit.mul_mul rows columns)
end
end
end
