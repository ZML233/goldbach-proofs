import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M042
import Conjectures.Erdos.MerelAllDimensions.M050
import Conjectures.Erdos.MerelAllDimensions.M051

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.ModP.Plane.Inequality
section
abbrev sourceTypeUp0925.{u} {α : Sort u} (_ : α) : Sort u := α
open Function ParabolicBundle ValuedModule RankModule RealFiltration Filter Topology
  CatZeroCone Fintype MetricLattice Matrix OnePoint
namespace ModP.Plane
variable {p : ℕ} [Fact p.Prime] {M : RankModule (AlgebraicClosure (ZMod p))} {ι Λ : Type} [Fintype ι] [Fintype Λ]
  {n q R : ℕ}
variable (n R) in
noncomputable def conditionCount (z : M.Filtration) : ℝ :=
  ∑ j ∈ .range (n + 1), (n + 1 - j : ℕ) * (1 - dim (z.step (R - j)))
theorem eventually_two_mul_conditionCount {z : M.Filtration} (hz : z.HasIntegerJumps R) :
    ∀ᶠ n in atTop, 2 * conditionCount n R z =
      (2 * n + 3) * (R - z.mean) - (‖z‖ ^ 2 + R * (R - 2 * z.mean)) := by
  filter_upwards [eventually_ge_atTop (2 * R)] with n large
  obtain ⟨S, le, eq⟩ : ∃ S ≥ R, n + 1 = R + S := ⟨n + 1 - R, by omega⟩
  have bounds : z ∈ Set.Icc (const (-S)) (const R) := ⟨(hz.mono le).isBounded.1, hz.isBounded.2⟩
  let c (j : ℕ) := 1 - dim (z.step (R - j))
  have mean_eq : ∑ j ∈ .range (n + 1), c j = R - z.mean := by
    simp [c, eq, mean, lovasz_eq_sum_of_mem_Icc hz.step_ceil bounds dim_bot, dim_top]
    ring
  have norm_eq : ∑ j ∈ .range (n + 1), (2 * (R - j) - 1) * c j = R ^ 2 - ‖z‖ ^ 2 := by
    simp only [c, mul_one_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_range_two_mul_sub_sub_one, eq,
      norm_sq_eq_sum hz.step_ceil bounds]
    simp [dim_top]
    ring
  calc _ = (2 * n + 3 - 2 * R) * (R - z.mean) + (R ^ 2 - ‖z‖ ^ 2) := by
        simp only [← mean_eq, ← norm_eq, conditionCount, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j early => ?_
        simp [c, show j ≤ n + 1 by grind]
        ring
    _ = _ := by ring
variable (n R) in
noncomputable def saving (z : ι → M.Filtration) (h : M.Filtration) : ℝ :=
  ∑ v, conditionCount n R (z v) - conditionCount n (∑ _ : ι, R) h
theorem eventually_two_mul_saving {z : ι → M.Filtration}
    (hz : ∀ v, (z v).HasIntegerJumps R) {h : M.Filtration} (hh : h.HasIntegerJumps (∑ _ : ι, R))
    (mean : h.mean = ∑ v, (z v).mean) : ∀ᶠ n in atTop, 2 * saving n R z h =
      ‖h‖ ^ 2 - ∑ v, ‖z v‖ ^ 2 + (card ι - 1) * ∑ v, R * (R - 2 * (z v).mean) := by
  filter_upwards [eventually_all.2 fun v => eventually_two_mul_conditionCount (hz v),
    eventually_two_mul_conditionCount hh] with n members total
  rw [saving, mul_sub, Finset.mul_sum, total, mean]
  simp [members, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring
theorem sum_codim_eq_conditionCount (ν : ι ↪ OnePoint (AlgebraicClosure (ZMod p))) (s : OnePoint (AlgebraicClosure (ZMod p))) {z : ι → M.Filtration}
    (hz : ∀ v, (z v).HasIntegerJumps R) :
    ∑ d : Fin (q + 1), relVal ⊤ (parabolicSections ν z (fun _ => R) (d + 1)) =
      conditionCount q (∑ _ : ι, R) ((hnFiltration ν z).fibre s) := by
  let a (j : ℕ) := dim (((hnFiltration ν z).fibre s).step ((∑ _ : ι, R : ℕ) - j))
  have sections (e) : dim (parabolicSections ν z (fun _ => R) e) = ∑ j ∈ .range e, a j := by
    simp only [a, fibre_hnFiltration_eq_fibre_harderNarasimhanFiltration ν s hz,
      dim_parabolicSections_eq_sum hz s]
  calc _ = ∑ d ∈ .range (q + 1), ∑ j ∈ .range (d + 1), (1 - a j) := by
        simp [relVal, dim_top, sections, Finset.sum_range _ (n := q + 1)]
    _ = _ := by
        rw [Finset.sum_range_diag_flip _ fun j _ => 1 - a j]
        simp only [conditionCount, Finset.sum_const, Finset.card_range, nsmul_eq_mul, a]
theorem relVal_sub_le_sum {x y : M.Filtration} (hx : x.HasIntegerJumps R) (hy : y.HasIntegerJumps R)
    (c : ℕ) :
    relVal x y - c ≤ ∑ j ∈ .range (2 * R), relVal (x.step (R - j)) (y.step (R - c - j)) := by
  have le : y ≤ y.shift c := fun _ => y.antitone_step (by simp)
  have meet : (x ⊓ y.shift c).HasIntegerJumps R :=
    ⟨fun a => by simp [step_inf, step_shift, hx.step_ceil, ← hy.step_ceil (a - c)],
      le_inf hx.isBounded.1 (hy.isBounded.1.trans le), inf_le_of_left_le hx.isBounded.2⟩
  have raised : relVal (y.shift c) y = c := by simp [relVal, le, val_eq_mean, mean_shift]
  have sum_eq : relVal x (y.shift c) =
      ∑ j ∈ .range (2 * R), relVal (x.step (R - j)) (y.step (R - c - j)) := by
    simpa only [step_shift, sub_right_comm] using hx.relVal_eq_sum meet
  linarith [relVal_triangle x (y.shift c) y]
theorem eventually_relVal_sq_le_sum {x y : M.Filtration} (hx : x.HasIntegerJumps R)
    (hy : y.HasIntegerJumps R) (N : ℕ) : ∀ᶠ n in atTop, (relVal x y / (N + 1)) ^ 2 ≤
      ∑ d ∈ .range (n + 1), ∑ i ∈ .range (n + 1 - d),
        relVal (x.step (R - d)) (y.step (R - i * N - d)) := by
  let gap (d i : ℕ) := relVal (x.step (R - d)) (y.step (R - i * N - d))
  let δ := relVal x y / (N + 1)
  have column (i) (mem : i ∈ Finset.range ⌈δ⌉₊) : δ ≤ ∑ d ∈ .range (2 * R), gap d i := calc
    _ = relVal x y - δ * N := by grind
    _ ≤ relVal x y - i * N := by grw [Nat.lt_ceil.1 (Finset.mem_range.1 mem)]
    _ ≤ _ := by simpa only [Nat.cast_mul] using relVal_sub_le_sum hx hy (i * N)
  filter_upwards [eventually_ge_atTop (2 * R + ⌈δ⌉₊)] with n large
  calc _ = δ * δ := sq δ
    _ ≤ ⌈δ⌉₊ * δ :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil δ) (div_nonneg (relVal_nonneg ..) (by positivity))
    _ ≤ ∑ d ∈ .range (2 * R), ∑ i ∈ .range ⌈δ⌉₊, gap d i := by
        simpa [Finset.sum_comm (t := .range ⌈δ⌉₊)] using Finset.sum_le_sum column
    _ ≤ ∑ d ∈ .range (2 * R), ∑ i ∈ .range (n + 1 - d), gap d i := by
        gcongr <;> grind [relVal_nonneg]
    _ ≤ _ := by gcongr <;> grind [Finset.sum_nonneg, relVal_nonneg]
variable (n R) in
noncomputable def Line.sections (ℓ : Line (AlgebraicClosure (ZMod p))) (z : M.Filtration) : M.Sub (Exponent n) :=
  ⨅ j : Fin (n + 1), ((z.step (R - j)).pow _).comap (ℓ.frame.slice n (n - j))
theorem Line.relVal_sections_le_conditionCount_sub (ℓ : Line (AlgebraicClosure (ZMod p))) (ν : ι ↪ OnePoint (AlgebraicClosure (ZMod p)))
    (large : card ι * (q + 1) + q ≤ n) {z : M.Filtration} {C : M.Sub (Exponent n)}
    (jets : ∀ G ∈ C, ∀ v i j, i + j ≤ q →
      moduleJet (ν v) (ℓ.jet G j) i ∈ (z.step (R - j)).toSubmodule) :
    relVal C (ℓ.sections n R z) ≤ conditionCount n R z - card ι * conditionCount q R z := by
  let S (j : ℕ) := z.step (R - j)
  let A (j : ℕ) := ((S j).pow _).comap (jointJetMatrix ν (fun _ => q + 1 - j) (n - j + 1))
  have slice (j : Fin (n + 1)) : C.map (ℓ.frame.slice n (n - j)) ≤ A j :=
    Sub.map_le_iff_forall_onTuples_mem.2 fun G hG => Sub.mem_comap.2 <|
      Sub.mem_box.2 fun ⟨v, i⟩ => jets G hG v i j (by omega)
  have codim (j : Fin (n + 1)) : relVal (A j) ((S j).pow (Fin (n - j + 1))) =
      (n + 1 - j : ℕ) * (1 - dim (S j)) - card ι * ((q + 1 - j : ℕ) * (1 - dim (S j))) := by
    have few : ∑ _ : ι, (q + 1 - j) ≤ n - j + 1 := by
      obtain late | early := lt_or_ge q j
      · simp [Nat.sub_eq_zero_of_le late]
      · grw [Nat.sub_le (q + 1)]
        simp
        omega
    rw [relVal_of_ge (Sub.map_le_iff_le_comap.1 (Sub.map_pow_le ..))]
    simp [dim_comap_jointJetMatrix ν few, dim_pow, Nat.sub_add_comm j.is_le]
    ring
  calc _ ≤ ∑ j : Fin (n + 1), relVal (A j) ((S j).pow (Fin (n - j + 1))) :=
        relVal_iInf_comap_le slice
    _ = conditionCount n R z -
        card ι * ∑ j ∈ .range (n + 1), (q + 1 - j : ℕ) * (1 - dim (S j)) := by
        simp only [codim, conditionCount, Finset.sum_range, Finset.sum_sub_distrib,
          Finset.mul_sum, S]
    _ = _ := by
        congr 2
        exact Finset.eventually_constant_sum (fun j late => by simp [Nat.sub_eq_zero_of_le late])
          (by omega)
variable {s t : OnePoint (AlgebraicClosure (ZMod p))}
theorem eq_zero_of_jet_eq_zero {G : Exponent n → M.Carrier}
    (zero : ∀ j < n + 1, Line.jet (.inl t) G j = 0) : G = 0 := by
  ext1 ⟨k, i⟩
  have part : Point.part (∞ : Point (AlgebraicClosure (ZMod p))) G (n - k) = 0 :=
    eq_zero_of_moduleJet_eq_zero t fun _ _ => Point.moduleJet_part_eq_zero zero (by omega)
  simpa [Point.part, slice_origin] using congrFun part i
theorem sum_sub_dim_le_relVal_of_leading_mem {A : M.Sub (Exponent n)} {V : ℕ → ℕ → M.Sub Unit}
    (leading : ∀ G ∈ A, ∀ (d i j : ℕ) (_degree : d + i + j = n)
      (_across : ∀ j' < j, Line.jet (.inl t) G j' = 0)
      (_along : ∀ i' < i, moduleJet s (Line.jet (.inl t) G j) i' = 0),
      moduleJet s (Line.jet (.inl t) G j) i ∈ (V d i).toSubmodule) :
    ∑ d ∈ .range (n + 1), ∑ i ∈ .range (n + 1 - d), (1 - dim (V d i)) ≤ relVal ⊤ A := by
  let row (c : Exponent n) := jetRow s (n - c.1 + 1) c.2 * (Line.frame (.inl t)).slice n (n - c.1)
  have reads (G : _ → M.Carrier) (c) :
      (row c).onTuples G () = moduleJet s (Line.jet (.inl t) G c.1) c.2 := by
    simp [row, onTuples_mul]
  have dim_le : relVal A ⊥ ≤ ∑ c : Exponent n, relVal (V (n - c.1 - c.2) c.2) ⊥ := by
    refine relVal_le_sum _ (fun c => toLex (c.1.1, c.2.1)) row ?_ ?_ <;>
      simp only [Sub.mem_iff_toSubmodule, reads, Sub.toSubmodule_bot, Submodule.mem_bot,
        Finset.mem_univ, forall_const, Sub.mem_bot (ι := Exponent n)]
    ·
      rintro G hG ⟨⟨j, _⟩, ⟨i, _⟩⟩ earlier
      have across (j') (lt : j' < j) : Line.jet (.inl t) G j' = 0 :=
        eq_zero_of_moduleJet_eq_zero s fun i' le =>
          earlier ⟨⟨j', by omega⟩, ⟨i', le⟩⟩ (Prod.Lex.left _ _ lt)
      have along (i') (lt : i' < i) : moduleJet s (Line.jet (.inl t) G j) i' = 0 :=
        earlier ⟨⟨j, _⟩, ⟨i', by omega⟩⟩ (Prod.Lex.right _ lt)
      exact leading G hG _ i j (by grind) across along
    ·
      exact fun G _ zero => eq_zero_of_jet_eq_zero (t := t) fun j le =>
        eq_zero_of_moduleJet_eq_zero s fun i lt => zero ⟨⟨j, le⟩, ⟨i, lt⟩⟩
  calc _ = ∑ j ∈ .range (n + 1), ∑ i ∈ .range (n - j + 1), (1 - dim (V (n - j - i) i)) := by
        let flip (c : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ := ⟨n - c.1 - c.2, c.2⟩
        rw [Finset.sum_sigma', Finset.sum_sigma']
        apply Finset.sum_nbij' flip flip <;> grind
    _ = dim (⊤ : M.Sub (Exponent n)) - ∑ c : Exponent n, dim (V (n - c.1 - c.2) c.2) := by
        simp [dim_top, sum_sigma, Finset.sum_range]
    _ ≤ relVal ⊤ A := sub_le_sub_left (by simpa [relVal, dim_bot] using dim_le) _
structure Pencil (ℓ : Λ → Line (AlgebraicClosure (ZMod p))) where
  centre : Point (AlgebraicClosure (ZMod p))
  {ι : Type}
  [fintype : Fintype ι]
  line : ι → Λ
  direction : ι ↪ OnePoint (AlgebraicClosure (ZMod p))
  through_eq (v) : centre.through (direction v) = ℓ (line v)
instance srcUp09251 : sourceTypeUp0925 (@Pencil.fintype) := @Pencil.fintype
variable {ℓ : Λ → Line (AlgebraicClosure (ZMod p))} {z : Λ → M.Filtration} (hz : ∀ l, (z l).HasIntegerJumps R)
omit [Fintype Λ] in
theorem Pencil.injective_line (P : Pencil ℓ) : Injective P.line := fun v w eq =>
  P.direction.injective (P.centre.injective_through (by rw [P.through_eq, P.through_eq, eq]))
variable (z) in
noncomputable abbrev Pencil.hnFiltration (P : Pencil ℓ) : LimitBundleFiltration M.Filtration :=
  ParabolicBundle.hnFiltration P.direction (z ∘ P.line)
theorem Pencil.part_mem_parabolicSections (P : Pencil ℓ) {G} (hG : G ∈ (⨅ l, Line.sections n R (ℓ l) (z l))) {d : ℕ} (le : d ≤ n) :
    P.centre.part G d ∈ (parabolicSections (Pencil.direction P) (z ∘ Pencil.line P) fun _ => (R : ℝ)) (d + 1) := by
  refine mem_parabolicSections.2 fun v j _ => ?_
  have values : (ℓ (P.line v)).jet G j ∈ ((z (P.line v)).step (R - j)).pow _ :=
    Sub.mem_comap.1 (mem_iInf.1 (mem_iInf.1 hG _) ⟨j, by omega⟩)
  rw [jet_slice_point_eq_jet_slice_line _ G _ d (d - j) j, P.through_eq]
  exact Submodule.sum_smul_mem (t := .univ) _ _ fun k _ => Sub.mem_box.1 values k
theorem Pencil.moduleJet_jet_mem_step (P : Pencil ℓ) (off : s ∉ Set.range P.direction) {G}
    (hG : G ∈ (⨅ l, Line.sections n R (ℓ l) (z l))) {a j k : ℕ} (le : a + k + j ≤ n)
    (across : ∀ j' < j, (P.centre.through s).jet G j' = 0) :
    moduleJet (P.centre.position s) ((P.centre.through s).jet G (k + j)) a ∈
      (((P.hnFiltration z).fibre s).step ((R - k) * card P.ι - a)).toSubmodule := by
  let g := P.centre.part G (a + k + j)
  have g_mem : g ∈ (parabolicSections (Pencil.direction P) (z ∘ Pencil.line P) fun _ => (R : ℝ)) (a + k + j + 1) := P.part_mem_parabolicSections hG le
  have lower (b) (lt : b < j) : moduleJet s g b = 0 :=
    Point.moduleJet_part_eq_zero across (by omega)
  rw [← jet_slice_point_eq_jet_slice_line s G P.centre (a + k + j) a (k + j) (by omega)]
  refine ((P.hnFiltration z).fibre s).antitone_step ?_
    (jet_mem_step_fibre_hnFiltration off rfl g_mem lower :)
  change (R - k : ℝ) * card P.ι - a ≤ ∑ _ : P.ι, (R : ℝ) - k * {v | P.direction v ≠ ∞}.ncard - a
  grw [Set.ncard_le_card]
  simp [sub_mul, mul_comm]
variable (ℓ) in
structure Crossings where
  {ι : Type}
  [fintype : Fintype ι]
  pencil : ι → Pencil ℓ
  injective_centre : Injective fun x => (pencil x).centre
  meets : Pairwise fun l l' => ∃ x v v', (pencil x).line v = l ∧ (pencil x).line v' = l'
instance srcUp09252 : sourceTypeUp0925 (@Crossings.fintype) := @Crossings.fintype
variable (C : Crossings ℓ)
theorem Crossings.sum_card_sub_one_mul_sum (f : Λ → ℝ) :
    ∑ x, (card (C.pencil x).ι - 1) * ∑ v, f ((C.pencil x).line v) = (card Λ - 1) * ∑ l, f l := by
  classical
  have pairs {ι : Type} [Fintype ι] (g : ι → ℝ) :
      (card ι - 1) * ∑ v, g v = ∑ w : ι × ι with w.1 ≠ w.2, g w.1 := by
    simp [Finset.filter_not, Finset.sum_filter, sum_prod_type, sub_mul, Finset.mul_sum]
  simp only [pairs, Finset.sum_sigma']
  let lines (φ : Σ x, (C.pencil x).ι × (C.pencil x).ι) : Λ × Λ := ((C.pencil φ.1).line φ.2.1, (C.pencil φ.1).line φ.2.2)
  refine Finset.sum_bij (fun φ _ => lines φ) ?distinct ?injective ?surjective fun _ _ => rfl
  case distinct => simp [lines, (Pencil.injective_line _).eq_iff]
  case injective =>
    rintro ⟨x, v, w⟩ ne ⟨x', v', w'⟩ - eq
    obtain ⟨first, second⟩ : (C.pencil x).line v = (C.pencil x').line v' ∧ (C.pencil x).line w = (C.pencil x').line w' :=
      Prod.mk.inj eq
    have centre : (C.pencil x).centre = (C.pencil x').centre := Point.eq_of_through_eq
      ((C.pencil x).direction.injective.ne (by simpa using ne))
      (by rw [Pencil.through_eq, first, Pencil.through_eq])
      (by rw [Pencil.through_eq, second, Pencil.through_eq])
    obtain rfl : x = x' := C.injective_centre centre
    rw [(C.pencil x).injective_line first, (C.pencil x).injective_line second]
  case surjective =>
    rintro ⟨l, l'⟩ ne
    obtain ⟨x, v, v', rfl, rfl⟩ := C.meets (by simpa using ne)
    exact ⟨⟨x, v, v'⟩, by simpa [(C.pencil x).injective_line.eq_iff] using ne, rfl⟩
variable (q) in
include hz in
theorem Crossings.eventually_relVal_le_conditionCount : ∀ᶠ n in atTop, relVal ⊤ ((⨅ l, Line.sections n R (ℓ l) (z l))) ≤
    ∑ l, conditionCount n R (z l) -
      ∑ x, saving q R (z ∘ (C.pencil x).line) (((C.pencil x).hnFiltration z).fibre ∞) := by
  classical
  let On (l) := {φ : Σ x, (C.pencil x).ι // (C.pencil φ.1).line φ.2 = l}
  filter_upwards [eventually_all.2 fun l => eventually_ge_atTop (card (On l) * (q + 1) + q)]
    with n large
  let A := ⨅ c : C.ι × Fin (q + 1), ((parabolicSections (Pencil.direction (C.pencil c.1)) (z ∘ Pencil.line (C.pencil c.1)) fun _ => (R : ℝ)) (c.2 + 1)).comap ((C.pencil c.1).centre.frame.slice n c.2)
  have points : relVal ⊤ A ≤
      ∑ x, conditionCount q (∑ _ : (C.pencil x).ι, R) (((C.pencil x).hnFiltration z).fibre ∞) := calc
    _ ≤ ∑ x, ∑ d : Fin (q + 1), relVal ⊤ ((parabolicSections (Pencil.direction (C.pencil x)) (z ∘ Pencil.line (C.pencil x)) fun _ => (R : ℝ)) (d + 1)) := by
        grw [relVal_iInf_comap_le fun _ => le_top, sum_prod_type]
    _ = _ := Finset.sum_congr rfl fun x _ =>
        sum_codim_eq_conditionCount (C.pencil x).direction ∞ fun v => hz ((C.pencil x).line v)
  have lines (l) : relVal A ((ℓ l).sections n R (z l)) ≤
      conditionCount n R (z l) - card (On l) * conditionCount q R (z l) := by
    let position (φ : Σ x, (C.pencil x).ι) := (C.pencil φ.1).centre.position ((C.pencil φ.1).direction φ.2)
    have injective : Injective fun φ : On l => position φ := by
      rintro ⟨⟨x, v⟩, rfl⟩ ⟨⟨x', v'⟩, same⟩ eq
      have flag : ((C.pencil x).centre, (C.pencil x).direction v) = ((C.pencil x').centre, (C.pencil x').direction v') :=
        bijective_position_through.1 (Prod.ext eq (by simp only [Pencil.through_eq, same]))
      obtain ⟨centre, direction⟩ := Prod.mk.inj flag
      obtain rfl : x = x' := C.injective_centre centre
      obtain rfl : v = v' := (C.pencil x).direction.injective direction
      rfl
    refine (ℓ l).relVal_sections_le_conditionCount_sub ⟨_, injective⟩ (large l) ?_
    have low : q ≤ n := le_of_add_le_right (large l)
    rintro G hG ⟨⟨x, v⟩, rfl⟩ i j le
    have part : (C.pencil x).centre.part G (i + j) ∈ (parabolicSections (Pencil.direction (C.pencil x)) (z ∘ Pencil.line (C.pencil x)) fun _ => (R : ℝ)) (i + j + 1) :=
      Sub.mem_comap.1 (mem_iInf.1 hG (x, ⟨i + j, by omega⟩))
    have jet_eq : moduleJet ((C.pencil x).direction v) ((C.pencil x).centre.part G (i + j)) j =
        moduleJet (position ⟨x, v⟩) ((ℓ ((C.pencil x).line v)).jet G j) i := by
      rw [jet_slice_point_eq_jet_slice_line _ G _ (i + j) i j, Pencil.through_eq]
    exact jet_eq ▸ mem_parabolicSections.1 part v j (by omega)
  have flags : ∑ l, card (On l) * conditionCount q R (z l) =
      ∑ x, ∑ v, conditionCount q R (z ((C.pencil x).line v)) := by
    simpa [sum_sigma] using
      sum_fiberwise' (fun φ : Σ x, (C.pencil x).ι => (C.pencil φ.1).line φ.2) (conditionCount q R <| z ·)
  calc _ ≤ relVal ⊤ A + ∑ l, relVal A ((ℓ l).sections n R (z l)) := by
        grw [relVal_triangle _ A, ← Finset.inf_univ_eq_iInf, relVal_finset_inf_le_sum]
    _ ≤ _ := by
        grw [points, lines]
        simp only [saving, Function.comp_apply, Finset.sum_sub_distrib, flags]
        linarith
variable (ℓ) in
structure Transversal (t : OnePoint (AlgebraicClosure (ZMod p))) where
  {ι : Type}
  [fintype : Fintype ι]
  height : ι ↪ OnePoint (AlgebraicClosure (ZMod p))
  pencil : ι → Pencil ℓ
  notMem_range : .inl t ∉ Set.range ℓ
  centre_eq (y) : (pencil y).centre = (height y).map (t, ·)
  cover (l) : ∃ y v, (pencil y).line v = l
instance srcUp09253 : sourceTypeUp0925 (@Transversal.fintype) := @Transversal.fintype
variable {t' : OnePoint (AlgebraicClosure (ZMod p))} (L : Transversal ℓ t) (L' : Transversal ℓ t')
namespace Transversal
omit [Fintype Λ] in
theorem through_eq (y) :
    (L.pencil y).centre.through ((OnePoint.elim (L.height y) t fun _ => ∞)) = .inl t ∧ (L.pencil y).centre.position ((OnePoint.elim (L.height y) t fun _ => ∞)) = L.height y := by
  rw [L.centre_eq]
  exact (L.height y).rec ⟨rfl, rfl⟩ fun _ => ⟨rfl, rfl⟩
omit [Fintype Λ] in
theorem notMem_range_direction (y) : (OnePoint.elim (L.height y) t fun _ => ∞) ∉ Set.range (L.pencil y).direction := fun ⟨v, eq⟩ =>
  L.notMem_range ⟨_, by rw [← (L.pencil y).through_eq v, eq, (L.through_eq y).1]⟩
theorem sum_sum_line_eq {A : Type} [AddCommMonoid A] (f : Λ → A) :
    ∑ y, ∑ v, f ((L.pencil y).line v) = ∑ l, f l := by
  rw [← sum_sigma']
  refine Bijective.sum_comp (e := fun φ : Σ y, (L.pencil y).ι => (L.pencil φ.1).line φ.2) ⟨?_, ?_⟩ f
  · rintro ⟨y, v⟩ ⟨y', v'⟩ (eq : (L.pencil y).line v = (L.pencil y').line v')
    have centre : (L.pencil y).centre = (L.pencil y').centre := Point.eq_of_through_eq
      (fun eq => L.notMem_range_direction y ⟨v, eq⟩)
      (by rw [Pencil.through_eq, eq, Pencil.through_eq])
      ((L.through_eq y).1.trans (L.through_eq y').1.symm)
    rw [L.centre_eq, L.centre_eq] at centre
    obtain rfl : y = y' :=
      L.height.injective (Option.map_injective (Prod.mk_right_injective t) centre)
    rw [(L.pencil y).injective_line eq]
  · simpa [Surjective] using L.cover
variable (z) in
protected noncomputable abbrev hnFiltration : LimitBundleFiltration M.Filtration :=
  hnFiltration L.height fun y => ((L.pencil y).hnFiltration z).fibre ((OnePoint.elim (L.height y) t fun _ => ∞))
end Transversal
include hz in
theorem Transversal.hasIntegerJumps : ((LimitBundleFiltration.fibre (L.hnFiltration z) s)).HasIntegerJumps ((∑ _ : Λ, R : ℕ)) := by
  rw [← L.sum_sum_line_eq]
  exact hasIntegerJumps_fibre_hnFiltration _ _ fun _ =>
    hasIntegerJumps_fibre_hnFiltration _ _ fun _ => hz _
theorem Transversal.moduleJet_jet_mem_step (off : s ∉ Set.range L.height) {G} (hG : G ∈ (⨅ l, Line.sections n R (ℓ l) (z l)))
    {d i j k l : ℕ} (orders : k + j = l ∧ d + i + l = n)
    (across : ∀ j' < j, Line.jet (.inl t) G j' = 0)
    (along : ∀ i' < i, moduleJet s (Line.jet (.inl t) G l) i' = 0) :
    moduleJet s (Line.jet (.inl t) G l) i ∈ (((LimitBundleFiltration.fibre (L.hnFiltration z) s)).step ((∑ _ : Λ, R : ℕ) - k * card Λ - d)).toSubmodule := by
  obtain ⟨rfl, degree⟩ := orders
  let weight (y) := ((L.pencil y).hnFiltration z).fibre ((OnePoint.elim (L.height y) t fun _ => ∞))
  have parabolic : Line.jet (.inl t) G (k + j) ∈
      parabolicSections L.height weight (fun y => (R - k) * card (L.pencil y).ι) _ := by
    refine mem_parabolicSections.2 fun y a _ => ?_
    obtain ⟨ray, height⟩ := L.through_eq y
    simpa only [ray, height] using (L.pencil y).moduleJet_jet_mem_step (a := a) (j := j) (k := k)
      (L.notMem_range_direction y) hG (by omega) (by rwa [ray])
  have levels : ∑ y, (R - k : ℝ) * card (L.pencil y).ι = (∑ _ : Λ, R : ℕ) - k * card Λ := by
    simpa [mul_comm, sub_mul] using L.sum_sum_line_eq fun _ => (R - k : ℝ)
  simpa [levels] using!
    jet_mem_step_fibre_hnFiltration off (e := d) (k := 0) (by omega) parabolic along
variable (eq_or_axes : t = t' ∨ s = ∞ ∧ s(t, t') = s(.some 0, ∞)) (off : s ∉ Set.range L.height)
  (off' : s ∉ Set.range L'.height)
include eq_or_axes off off' in
theorem leading_jet_mem_inf {G : Exponent n → M.Carrier} (hG : G ∈ (⨅ l, Line.sections n R (ℓ l) (z l))) (d i j : ℕ)
    (degree : d + i + j = n) (across : ∀ j' < j, Line.jet (.inl t) G j' = 0)
    (along : ∀ i' < i, moduleJet s (Line.jet (.inl t) G j) i' = 0) :
    moduleJet s (Line.jet (.inl t) G j) i ∈
      (((LimitBundleFiltration.fibre (L.hnFiltration z) s)).step ((∑ _ : Λ, R : ℕ) - d) ⊓ ((LimitBundleFiltration.fibre (L'.hnFiltration z) s)).step ((∑ _ : Λ, R : ℕ) - i * card Λ - d)).toSubmodule := by
  refine Sub.mem_inf.2 ⟨by simpa using!
    L.moduleJet_jet_mem_step off hG (k := 0) ⟨j.zero_add, degree⟩ across along, ?_⟩
  change moduleJet s (Line.jet (.inl t) G j) i ∈ (((LimitBundleFiltration.fibre (L'.hnFiltration z) s)).step ((∑ _ : Λ, R : ℕ) - i * card Λ - d)).toSubmodule
  obtain rfl | ⟨rfl, axes⟩ := eq_or_axes
  ·
    exact ((L'.hnFiltration z).fibre s).antitone_step (by grw [← i.zero_le])
      (L'.moduleJet_jet_mem_step off' hG (k := 0) (by omega) across along)
  rw [moduleJet_jet_eq_of_axes G axes (by omega)]
  have lower (j') (lt : j' < j) : moduleJet (∞ : OnePoint (AlgebraicClosure (ZMod p))) (Line.jet (.inl t') G i) j' = 0 := by
    rw [← moduleJet_jet_eq_of_axes G axes (by omega), across j' lt]
    simp [moduleJet]
  exact L'.moduleJet_jet_mem_step off' hG (j := 0) (by omega) nofun lower
include hz eq_or_axes off off' in
theorem eventually_conditionCount_add_le_relVal : ∀ᶠ n in atTop,
    conditionCount n ((∑ _ : Λ, R : ℕ)) ((LimitBundleFiltration.fibre (L.hnFiltration z) s)) + (relVal ((LimitBundleFiltration.fibre (L.hnFiltration z) s)) ((LimitBundleFiltration.fibre (L'.hnFiltration z) s)) / (card Λ + 1)) ^ 2 ≤ relVal ⊤ ((⨅ l, Line.sections n R (ℓ l) (z l))) := by
  let S (d : ℕ) := ((LimitBundleFiltration.fibre (L.hnFiltration z) s)).step ((∑ _ : Λ, R : ℕ) - d)
  let S' (d i : ℕ) := ((LimitBundleFiltration.fibre (L'.hnFiltration z) s)).step ((∑ _ : Λ, R : ℕ) - i * card Λ - d)
  filter_upwards [eventually_relVal_sq_le_sum (L.hasIntegerJumps hz) (L'.hasIntegerJumps hz)
    (card Λ)] with n gaps
  calc _ ≤ ∑ d ∈ .range (n + 1), ∑ i ∈ .range (n + 1 - d), (1 - dim (S d ⊓ S' d i)) := by
        grw [gaps]
        simp [conditionCount, relVal, S, S', mul_sub]
    _ ≤ relVal ⊤ ((⨅ l, Line.sections n R (ℓ l) (z l))) := sum_sub_dim_le_relVal_of_leading_mem fun _ =>
        leading_jet_mem_inf L L' eq_or_axes off off'
variable (z)
noncomputable def Pencil.excess (A : Pencil ℓ) : ℝ :=
  ‖A.hnFiltration z‖ ^ 2 - ∑ v, ‖z (A.line v)‖ ^ 2
noncomputable def Crossings.chernNumber : ℝ := ∑ l, ‖z l‖ ^ 2 + ∑ x, (C.pencil x).excess z
theorem Transversal.mean_fibre_hnFiltration : ((LimitBundleFiltration.fibre (L.hnFiltration z) s)).mean = ∑ l, (z l).mean := by
  simpa only [Transversal.hnFiltration, ParabolicBundle.mean_fibre_hnFiltration] using!
    L.sum_sum_line_eq (z · |>.mean)
omit [Fintype Λ] in
variable (M s) in
theorem Transversal.eventually_inv_smul : ∀ᶠ k : ℕ in atTop, ∀ z : Λ → M.Filtration,
    letI c := (p ^ k.factorial : NNReal)⁻¹
    (LimitBundleFiltration.fibre (L.hnFiltration (c • z ·)) s) = c • (LimitBundleFiltration.fibre (L.hnFiltration z) s) := by
  filter_upwards [eventually_fibre_hnFiltration_inv_smul L.height s,
    eventually_all.2 fun y => eventually_fibre_hnFiltration_inv_smul (L.pencil y).direction ((OnePoint.elim (L.height y) t fun _ => ∞))]
    with k along across z
  simp only [Transversal.hnFiltration, Pencil.hnFiltration, comp_def, across, along]
namespace Crossings
include eq_or_axes off off'
variable {z} in
include hz in
theorem chernNumber_add_relVal_sq_le_of_hasIntegerJumps :
    C.chernNumber z + 2 * (relVal ((LimitBundleFiltration.fibre (L.hnFiltration z) s)) ((LimitBundleFiltration.fibre (L'.hnFiltration z) s)) / (card Λ + 1)) ^ 2 ≤ ‖(LimitBundleFiltration.fibre (L.hnFiltration z) s)‖ ^ 2 := by
  let b (l) := R * (R - 2 * (z l).mean)
  let H (x) := ((C.pencil x).hnFiltration z).fibre ∞
  have point (x) : ∀ᶠ q in atTop, 2 * saving q R (z ∘ (C.pencil x).line) (H x) =
      (C.pencil x).excess z + (card (C.pencil x).ι - 1) * ∑ v, b ((C.pencil x).line v) := by
    rw [Pencil.excess, ← norm_fibre_hnFiltration _ _ ∞]
    exact eventually_two_mul_saving (fun _ => hz _)
      (hasIntegerJumps_fibre_hnFiltration _ _ fun _ => hz _) (mean_fibre_hnFiltration ..)
  obtain ⟨q, point⟩ := (eventually_all.2 point).exists
  have points : 2 * ∑ x, saving q R (z ∘ (C.pencil x).line) (H x) =
      ∑ x, (C.pencil x).excess z + (card Λ - 1) * ∑ l, b l := by
    simp only [← C.sum_card_sub_one_mul_sum, Finset.mul_sum _ _ (2 : ℝ), point,
      Finset.sum_add_distrib]
  have lines : ∀ᶠ n in atTop, 2 * saving n R z ((LimitBundleFiltration.fibre (L.hnFiltration z) s)) =
      ‖(LimitBundleFiltration.fibre (L.hnFiltration z) s)‖ ^ 2 - ∑ l, ‖z l‖ ^ 2 + (card Λ - 1) * ∑ l, b l :=
    eventually_two_mul_saving hz (L.hasIntegerJumps hz) (L.mean_fibre_hnFiltration z)
  have counts : ∀ᶠ n in atTop, ∑ x, saving q R (z ∘ (C.pencil x).line) (H x) +
      (relVal ((LimitBundleFiltration.fibre (L.hnFiltration z) s)) ((LimitBundleFiltration.fibre (L'.hnFiltration z) s)) / (card Λ + 1)) ^ 2 ≤ saving n R z ((LimitBundleFiltration.fibre (L.hnFiltration z) s)) := by
    filter_upwards [eventually_conditionCount_add_le_relVal hz L L' eq_or_axes off off',
      C.eventually_relVal_le_conditionCount q hz] with n lower upper
    rw [saving]
    linarith
  obtain ⟨n, lines, counts⟩ := (lines.and counts).exists
  rw [chernNumber]
  linarith only [counts, points, lines]
set_option maxHeartbeats 600000 in
theorem chernNumber_add_relVal_sq_le :
    C.chernNumber z + 2 * (relVal ((LimitBundleFiltration.fibre (L.hnFiltration z) s)) ((LimitBundleFiltration.fibre (L'.hnFiltration z) s)) / (card Λ + 1)) ^ 2 ≤ ‖(LimitBundleFiltration.fibre (L.hnFiltration z) s)‖ ^ 2 := by
  induction z using induction_on_hasIntegerJumps with
  | integer w R jumps =>
    exact C.chernNumber_add_relVal_sq_le_of_hasIntegerJumps jumps L L' eq_or_axes off off'
  | scale =>
    filter_upwards [L.eventually_inv_smul M s, L'.eventually_inv_smul M s,
      eventually_all.2 fun x => eventually_fibre_hnFiltration_inv_smul (C.pencil x).direction s]
      with k ray ray' points w le
    set c := (p ^ k.factorial : NNReal)⁻¹
    have chern : C.chernNumber (c • w ·) = c ^ 2 * C.chernNumber w := by
      simp only [chernNumber, Pencil.excess, ← norm_fibre_hnFiltration _ _ s, comp_def, points,
        CatZeroCone.norm_smul, mul_pow, ← Finset.mul_sum, ← mul_sub, ← mul_add]
    rw [ray, ray', chern, relVal_smul, CatZeroCone.norm_smul]
    linear_combination (c : ℝ) ^ 2 * le
  | closed =>
    have pen (P : Pencil ℓ) : Continuous fun u : Λ → M.Filtration => P.hnFiltration u :=
      (continuous_hnFiltration (X := M.Filtration) P.direction).comp
        (continuous_pi fun v => continuous_apply (P.line v))
    have fibreC {r} (W : Transversal ℓ r) :
        Continuous fun u : Λ → M.Filtration => (W.hnFiltration u).fibre s :=
      ((continuous_hnFiltration (X := M.Filtration) W.height).comp
        (continuous_pi fun y => (pen (W.pencil y)).fibre
          (OnePoint.elim (W.height y) r fun _ => ∞))).fibre s
    have chern : Continuous fun u : Λ → M.Filtration => C.chernNumber u := by
      unfold chernNumber Pencil.excess
      refine Continuous.add (continuous_finsetSum _ fun i _ => ?_)
        (continuous_finsetSum _ fun i _ => ?_)
      · exact (continuous_apply i).coneNorm.pow 2
      · exact ((pen (C.pencil i)).coneNorm.pow 2).sub
          (continuous_finsetSum _ fun v _ => (continuous_apply ((C.pencil i).line v)).coneNorm.pow 2)
    have gap := (continuous_mean.comp (fibreC L)).sub
      (continuous_mean.comp ((fibreC L).inf (fibreC L')))
    simp only [relVal, val_eq_mean]
    exact isClosed_le
      (chern.add (continuous_const.mul ((gap.div_const _).pow 2)))
      ((fibreC L).coneNorm.pow 2)
omit eq_or_axes off off'
theorem chernNumber_le : C.chernNumber z ≤ ‖L.hnFiltration z‖ ^ 2 := by
  obtain ⟨s, off⟩ := (Set.finite_range L.height).exists_notMem
  have slack := C.chernNumber_add_relVal_sq_le z L L (.inl rfl) off off
  rw [norm_fibre_hnFiltration] at slack
  exact le_of_add_le_of_nonneg_left slack (by positivity)
theorem fibre_hnFiltration_eq_of_norm_sq_le_chernNumber (axes : s(t, t') = s(.some 0, ∞))
    (off : ∞ ∉ Set.range L.height) (off' : ∞ ∉ Set.range L'.height)
    (tight : ‖(L.hnFiltration z).fibre ∞‖ ^ 2 ≤ C.chernNumber z) :
    (L.hnFiltration z).fibre ∞ = (L'.hnFiltration z).fibre ∞ := by
  refine eq_of_le_of_mean_le (le_of_relVal_nonpos (le_of_eq ?_))
    (by simp [Transversal.mean_fibre_hnFiltration])
  have slack := C.chernNumber_add_relVal_sq_le z L L' (.inr ⟨rfl, axes⟩) off off'
  grw [tight] at slack
  simpa [mul_nonpos_iff_pos_imp_nonpos, Nat.cast_add_one_ne_zero] using slack
end Crossings
end ModP.Plane
end

-- New.ModP.Plane.Superadditivity
section
open Function ParabolicBundle RankModule RealFiltration CatZeroCone ModP Plane
  Polynomial OnePoint Fintype MetricLattice
open scoped NNReal RealInnerProductSpace
variable {p : ℕ} [Fact p.Prime] {M : RankModule (AlgebraicClosure (ZMod p))} {ι : Type} [Fintype ι]
section AtInfinity
variable {J I : Type} [Fintype J] [Fintype I] {μ : J ⊕ I ↪ OnePoint (AlgebraicClosure (ZMod p))} (c : I → (AlgebraicClosure (ZMod p)))
private noncomputable abbrev gridLine : J ⊕ Fin 2 × I → Line (AlgebraicClosure (ZMod p)) :=
  Sum.map (fun _ => ∞) (.map ![0, 1] c)
private noncomputable abbrev gridSlope : Fin 2 ↪ OnePoint (AlgebraicClosure (ZMod p)) := ⟨![(0 : (AlgebraicClosure (ZMod p))), (1 : (AlgebraicClosure (ZMod p)))], by simp⟩
variable (J) in
private noncomputable abbrev crossingPencil (a b : I) : Pencil (gridLine (J := J) c) where
  centre := .some (↑(c a - c b), c a)
  line i := .inr (i, ![a, b] i)
  direction := gridSlope
  through_eq := by simp [Point.through, linearFormThrough]
variable {c} (nodes : ∀ v, μ v = v.elim (fun _ => ∞) (c ·))
private noncomputable abbrev parallelPencil (i : Fin 2) : Pencil (gridLine (J := J) c) where
  centre := .some (∞, ![0, 1] i)
  line := Sum.map id (i, ·)
  direction := μ
  through_eq := by simp [Point.through, linearFormThrough, nodes]
private noncomputable abbrev gridCrossings : Crossings (gridLine (J := J) c) where
  pencil := Sum.elim (parallelPencil nodes) (uncurry (crossingPencil J c))
  injective_centre := by
    have injective : Injective c := fun a b eq => Sum.inr.inj (μ.injective (by simp [nodes, eq]))
    simp [Injective, ← injective.eq_iff]
    grind
  meets := by simp +instances [Pairwise]
variable (w : J → M.Filtration) (x x' : I → M.Filtration)
private abbrev gridWeight : J ⊕ Fin 2 × I → M.Filtration :=
  Sum.elim w fun l => ![x, x'] l.1 l.2
private theorem hnFiltration_parallelPencil (i : Fin 2) :
    (parallelPencil nodes i).hnFiltration (gridWeight w x x') = hnFiltration μ (Sum.elim w (![x, x'] i)) :=
  congrArg (hnFiltration μ) Sum.elim_comp_map
private theorem chernNumber_gridCrossings : (gridCrossings nodes).chernNumber (gridWeight w x x') =
    ‖(LimitBundleFiltration.fibre (hnFiltration μ (Sum.elim w x)) ∞)‖ ^ 2 + ‖(LimitBundleFiltration.fibre (hnFiltration μ (Sum.elim w x')) ∞)‖ ^ 2 + 2 * ∑ a, ∑ b, ⟪x a, x' b⟫ - ∑ j, ‖w j‖ ^ 2 := by
  have lines : ∑ l, ‖(gridWeight w x x') l‖ ^ 2 = ∑ j, ‖w j‖ ^ 2 + (∑ a, ‖x a‖ ^ 2 + ∑ a, ‖x' a‖ ^ 2) := by
    simp [sum_prod_type]
  have parallel (i) : (parallelPencil nodes i).excess (gridWeight w x x') =
      ‖(LimitBundleFiltration.fibre (hnFiltration μ (Sum.elim w (![x, x'] i))) ∞)‖ ^ 2 - (∑ j, ‖w j‖ ^ 2 + ∑ a, ‖![x, x'] i a‖ ^ 2) := by
    rw [Pencil.excess, hnFiltration_parallelPencil, norm_fibre_hnFiltration]
    simp
  have crossing (a b) : (crossingPencil J c a b).excess (gridWeight w x x') = 2 * ⟪x a, x' b⟫ := calc
    _ = ‖(ConeAdd.coneAdd (x a) (x' b))‖ ^ 2 - (‖x a‖ ^ 2 + ‖x' b‖ ^ 2) := by
      simp [Pencil.excess, Pencil.hnFiltration, hnFiltration_fin_two,
        LimitBundleFiltration.norm_const]
    _ = _ := by rw [norm_coneAdd_sq, add_sub_cancel_left]
  simp [Crossings.chernNumber, lines, parallel, crossing, sum_prod_type, ← Finset.mul_sum]
  ring
include nodes in
private theorem norm_fibre_hnFiltration_sq_superadditive_at_infty :
    letI bound := ‖(LimitBundleFiltration.fibre (hnFiltration μ (Sum.elim w x)) ∞)‖ ^ 2 + ‖(LimitBundleFiltration.fibre (hnFiltration μ (Sum.elim w x')) ∞)‖ ^ 2 + 2 * ∑ a, ∑ b, ⟪x a, x' b⟫ - ∑ j, ‖w j‖ ^ 2
    letI x'' (a : I) := (ConeAdd.coneAdd (x a) (x' a))
    bound ≤ ‖(LimitBundleFiltration.fibre (hnFiltration μ (Sum.elim w x'')) ∞)‖ ^ 2 ∧ (IsEmpty J →
      ‖(LimitBundleFiltration.fibre (hnFiltration μ (Sum.elim w x'')) ∞)‖ ^ 2 ≤ bound ∨ ‖(ConeAdd.coneAdd (LimitBundleFiltration.fibre (hnFiltration μ (Sum.elim w x)) ∞) (LimitBundleFiltration.fibre (hnFiltration μ (Sum.elim w x')) ∞))‖ ^ 2 ≤ bound → (LimitBundleFiltration.fibre (hnFiltration μ (Sum.elim w x'')) ∞) = (ConeAdd.coneAdd (LimitBundleFiltration.fibre (hnFiltration μ (Sum.elim w x)) ∞) (LimitBundleFiltration.fibre (hnFiltration μ (Sum.elim w x')) ∞))) := by
  let C := gridCrossings nodes
  rw [← chernNumber_gridCrossings nodes]
  let origin (j : J) : Pencil (gridLine c) :=
    { centre := ∞, line := fun _ => .inl j, direction := .punit ∞, through_eq _ := rfl }
  let L : Transversal (gridLine c) (.some 0) :=
    { height := μ
      pencil := Sum.elim origin fun a => crossingPencil J c a a
      notMem_range := by simp
      centre_eq := by simp [origin, nodes]
      cover := by simp +instances [origin] }
  have sums : L.hnFiltration (gridWeight w x x') = hnFiltration μ (Sum.elim w fun a => (ConeAdd.coneAdd (x a) (x' a))) := by
    refine congrArg (hnFiltration μ) (funext ?_)
    rintro (j | a)
    ·
      simp +instances [L, origin, Pencil.hnFiltration, hnFiltration_punit]
    ·
      simp +instances [L, Pencil.hnFiltration, hnFiltration_fin_two]
  refine ⟨by grw [C.chernNumber_le (gridWeight w x x') L, sums, norm_fibre_hnFiltration], fun empty => ?_⟩
  let L' : Transversal (gridLine c) ∞ :=
    { height := gridSlope
      pencil := parallelPencil nodes
      notMem_range := by simp
      centre_eq := Fin.forall_fin_two.2 ⟨rfl, rfl⟩
      cover := by simp +instances }
  have parallels : (L'.hnFiltration (gridWeight w x x')).fibre ∞ = (ConeAdd.coneAdd (LimitBundleFiltration.fibre (hnFiltration μ (Sum.elim w x)) ∞) (LimitBundleFiltration.fibre (hnFiltration μ (Sum.elim w x')) ∞)) := by
    simp +instances [L', Transversal.hnFiltration, hnFiltration_fin_two,
      hnFiltration_parallelPencil]
  let g := (L.hnFiltration (gridWeight w x x')).fibre ∞
  let g' := (L'.hnFiltration (gridWeight w x x')).fibre ∞
  have off : ∞ ∉ Set.range μ := by simp [nodes]
  have off' : ∞ ∉ Set.range (gridSlope (p := p)) := by simp
  have free : ‖g‖ ^ 2 ≤ C.chernNumber (gridWeight w x x') ∨ ‖g'‖ ^ 2 ≤ C.chernNumber (gridWeight w x x') → g = g' := by
    rintro (on_zero | on_infty)
    · exact C.fibre_hnFiltration_eq_of_norm_sq_le_chernNumber (gridWeight w x x') L L' rfl off off' on_zero
    · exact (C.fibre_hnFiltration_eq_of_norm_sq_le_chernNumber (gridWeight w x x') L' L
        Sym2.eq_swap off' off on_infty).symm
  simpa only [g, g', sums, parallels] using free
end AtInfinity
section Grid
variable {ν : ι ↪ OnePoint (AlgebraicClosure (ZMod p))} {s : OnePoint (AlgebraicClosure (ZMod p))} (x x' : ι → M.Filtration)
open Classical in
variable (ν s) in
private theorem exists_fibre_hnFiltration_eq_at_infty :
    ∃ (ν' : {v // ν v = s} ⊕ {v // ν v ≠ s} ↪ OnePoint (AlgebraicClosure (ZMod p))) (c : _ → (AlgebraicClosure (ZMod p))),
      (∀ v, ν' v = v.elim (fun _ => ∞) (c ·)) ∧
      ∀ z : ι → M.Filtration,
        (LimitBundleFiltration.fibre (hnFiltration ν z) s) = (hnFiltration ν' (Sum.elim (z ·) (z ·))).fibre ∞ := by
  obtain ⟨γ, rfl⟩ : ∃ γ : GL (Fin 2) (AlgebraicClosure (ZMod p)), γ • ∞ = s := ⟨_, (exists_mem_SL2 (AlgebraicClosure (ZMod p)) s).choose_spec⟩
  let e := Equiv.sumCompl (ν · = γ • ∞)
  let ν' := γ⁻¹ • e.toEmbedding.trans ν
  have infty (v) : ν' v = ∞ ↔ ν (e v) = γ • ∞ := inv_smul_eq_iff (g := γ)
  have finite (a : {v // ν v ≠ γ • ∞}) : ∃ c : (AlgebraicClosure (ZMod p)), ↑c = ν' (.inr a) :=
    ne_infty_iff_exists.1 ((infty (.inr a)).not.2 a.2)
  choose c nodes using finite
  refine ⟨ν', c, ?_, fun z => ?_⟩
  · rintro (j | a)
    · exact (infty _).2 j.2
    · exact (nodes a).symm
  ·
    rw [← fibre_hnFiltration_mobius_equiv ν z ∞ γ e (ν' := ν') (by simp [ν'])]
    congr! with (_ | _)
open Classical in
theorem ParabolicBundle.norm_fibre_hnFiltration_sq_superadditive (x'' : ι → M.Filtration)
    (common : ∀ v, ν v = s → x' v = x v ∧ x'' v = x v) (sum : ∀ v, ν v ≠ s → x'' v = (ConeAdd.coneAdd (x v) (x' v))) :
    letI bound := ‖(LimitBundleFiltration.fibre (hnFiltration ν x) s)‖ ^ 2 + ‖(LimitBundleFiltration.fibre (hnFiltration ν x') s)‖ ^ 2 +
      2 * ∑ a with ν a ≠ s, ∑ b with ν b ≠ s, ⟪x a, x' b⟫ - ∑ j with ν j = s, ‖x j‖ ^ 2
    bound ≤ ‖(LimitBundleFiltration.fibre (hnFiltration ν x'') s)‖ ^ 2 ∧ (s ∉ Set.range ν →
      ‖(LimitBundleFiltration.fibre (hnFiltration ν x'') s)‖ ^ 2 ≤ bound ∨ ‖(ConeAdd.coneAdd (LimitBundleFiltration.fibre (hnFiltration ν x) s) (LimitBundleFiltration.fibre (hnFiltration ν x') s))‖ ^ 2 ≤ bound → (LimitBundleFiltration.fibre (hnFiltration ν x'') s) = (ConeAdd.coneAdd (LimitBundleFiltration.fibre (hnFiltration ν x) s) (LimitBundleFiltration.fibre (hnFiltration ν x') s))) := by
  let J := {v // ν v = s}
  let I := {v // ν v ≠ s}
  obtain ⟨μ, c, nodes, moved⟩ := exists_fibre_hnFiltration_eq_at_infty (M := M) ν s
  have at_s (j : J) : x' j = x j ∧ x'' j = x j := common j j.2
  have off_s (a : I) : x'' a = (ConeAdd.coneAdd (x a) (x' a)) := sum a a.2
  simp only [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ, moved, at_s, off_s]
  obtain ⟨le, equality⟩ := norm_fibre_hnFiltration_sq_superadditive_at_infty nodes
    (fun j : J => x j) (fun a : I => x a) fun a : I => x' a
  exact ⟨le, fun unmarked => equality ⟨fun j => unmarked ⟨j, j.2⟩⟩⟩
theorem ParabolicBundle.norm_fibre_hnFiltration_sq_superadditive_of_notMem (off : s ∉ Set.range ν) :
    letI bound := ‖(LimitBundleFiltration.fibre (hnFiltration ν x) s)‖ ^ 2 + ‖(LimitBundleFiltration.fibre (hnFiltration ν x') s)‖ ^ 2 + 2 * ∑ a, ∑ b, ⟪x a, x' b⟫
    bound ≤ ‖(LimitBundleFiltration.fibre (hnFiltration ν (fun a => (ConeAdd.coneAdd (x a) (x' a)))) s)‖ ^ 2 ∧
      (‖(LimitBundleFiltration.fibre (hnFiltration ν (fun a => (ConeAdd.coneAdd (x a) (x' a)))) s)‖ ^ 2 ≤ bound ∨ ⟪(LimitBundleFiltration.fibre (hnFiltration ν x) s), (LimitBundleFiltration.fibre (hnFiltration ν x') s)⟫ ≤ ∑ a, ∑ b, ⟪x a, x' b⟫ →
        (LimitBundleFiltration.fibre (hnFiltration ν (fun a => (ConeAdd.coneAdd (x a) (x' a)))) s) = (ConeAdd.coneAdd (LimitBundleFiltration.fibre (hnFiltration ν x) s) (LimitBundleFiltration.fibre (hnFiltration ν x') s))) := by
  have ne (v) : ν v ≠ s := fun eq => off ⟨v, eq⟩
  simpa [ne, norm_coneAdd_sq] using norm_fibre_hnFiltration_sq_superadditive (ν := ν) (s := s)
    x x' (fun a => (ConeAdd.coneAdd (x a) (x' a))) (by simp [ne]) fun _ _ => rfl
theorem ParabolicBundle.fibre_hnFiltration_coneAdd_of_inner_eq_zero
    (weights : ∀ a b, ⟪x a, x' b⟫ = 0) (fibres : ∀ t, ⟪(LimitBundleFiltration.fibre (hnFiltration ν x) t), (LimitBundleFiltration.fibre (hnFiltration ν x') t)⟫ = 0) :
    (LimitBundleFiltration.fibre (hnFiltration ν (fun a => (ConeAdd.coneAdd (x a) (x' a)))) s) = (ConeAdd.coneAdd (LimitBundleFiltration.fibre (hnFiltration ν x) s) (LimitBundleFiltration.fibre (hnFiltration ν x') s)) := by
  obtain ⟨t, off⟩ := (Set.finite_range ν).exists_notMem
  have additive : (LimitBundleFiltration.fibre (hnFiltration ν (fun a => (ConeAdd.coneAdd (x a) (x' a)))) t) = (ConeAdd.coneAdd (LimitBundleFiltration.fibre (hnFiltration ν x) t) (LimitBundleFiltration.fibre (hnFiltration ν x') t)) :=
    (norm_fibre_hnFiltration_sq_superadditive_of_notMem x x' off).2
      (.inr (by simp [weights, fibres]))
  have pythagoras : ‖(LimitBundleFiltration.fibre (hnFiltration ν (fun a => (ConeAdd.coneAdd (x a) (x' a)))) s)‖ ^ 2 = ‖(LimitBundleFiltration.fibre (hnFiltration ν x) s)‖ ^ 2 + ‖(LimitBundleFiltration.fibre (hnFiltration ν x') s)‖ ^ 2 := by
    simpa [← additive, norm_fibre_hnFiltration, fibres] using norm_coneAdd_sq ((LimitBundleFiltration.fibre (hnFiltration ν x) t)) ((LimitBundleFiltration.fibre (hnFiltration ν x') t))
  have test (y y' : ι → M.Filtration) :
      ‖(LimitBundleFiltration.fibre (hnFiltration ν y) s)‖ ^ 2 + ∑ b, ∑ a, ⟪y a, y' b⟫ ≤ ⟪(LimitBundleFiltration.fibre (hnFiltration ν (fun a => (ConeAdd.coneAdd (y a) (y' a)))) s), (LimitBundleFiltration.fibre (hnFiltration ν y) s)⟫ := by
    refine .trans ?_ (inner_hnFiltration_le_inner_fibre ..)
    have gradient := isGradientOn_hnFiltration ν y
    grw [norm_fibre_hnFiltration, sum_inner_le_inner_hnFiltration ν, gradient.norm_sq_le,
      parabolicDegree_add_sum_inner_le _ _ gradient.mem, inner_comm]
  have first : ‖(LimitBundleFiltration.fibre (hnFiltration ν x) s)‖ ^ 2 ≤ ⟪(LimitBundleFiltration.fibre (hnFiltration ν (fun a => (ConeAdd.coneAdd (x a) (x' a)))) s), (LimitBundleFiltration.fibre (hnFiltration ν x) s)⟫ := by simpa [weights] using test x x'
  have second : ‖(LimitBundleFiltration.fibre (hnFiltration ν x') s)‖ ^ 2 ≤ ⟪(LimitBundleFiltration.fibre (hnFiltration ν (fun a => (ConeAdd.coneAdd (x a) (x' a)))) s), (LimitBundleFiltration.fibre (hnFiltration ν x') s)⟫ := by
    simpa [coneAdd_comm, inner_comm (x' _), weights] using test x' x
  exact eq_coneAdd_of_norm_sq_add_le_inner (by linarith [fibres s])
end Grid
namespace ModP
variable (p) in
theorem exists_pow_eq_add_one : ∃ t : (AlgebraicClosure (ZMod p)), t ^ p = t + 1 :=
  (IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C' p p (-1) 1 1 dvd_rfl
    (Fact.out : p.Prime).two_le one_ne_zero).imp fun _ root => by linear_combination -root
variable (p) in
noncomputable def artinSchreierRoot : (AlgebraicClosure (ZMod p)) := (exists_pow_eq_add_one p).choose
theorem artinSchreierRoot_pow : (artinSchreierRoot p) ^ p = (artinSchreierRoot p) + 1 := (exists_pow_eq_add_one p).choose_spec
theorem sum_through (f : Line (ZMod p) → ℝ) :
    ∑ Q : Point (ZMod p), ∑ s, f (Q.through s) = (p + 1) * ∑ l, f l := by
  simpa [sum_prod_type, OnePoint.card_eq, -sum_sum_type] using
    bijective_position_through.sum_comp (f ·.2)
theorem pow_sub_self (w : ZMod p × ZMod p) :
    ((ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p))) w.2 + (artinSchreierRoot p) * (ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p))) w.1) ^ p - ((ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p))) w.2 + (artinSchreierRoot p) * (ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p))) w.1) = (ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p))) w.1 := by
  simp only [add_pow_char, mul_pow, ← map_pow, ZMod.pow_card, artinSchreierRoot_pow]
  ring
variable (p) in
noncomputable def artinSchreierPoint : OnePoint (ZMod p × ZMod p) ↪ OnePoint (AlgebraicClosure (ZMod p)) where
  toFun := OnePoint.map fun w => (ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p))) w.2 + (artinSchreierRoot p) * (ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p))) w.1
  inj' := Option.map_injective fun w w' eq => by
    have first : w.1 = w'.1 := ((ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p)))).injective (by rw [← pow_sub_self w, ← pow_sub_self w', eq])
    exact Prod.ext first (((ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p)))).injective (by simpa only [first, add_left_inj] using eq))
theorem sum_norm_hnFiltration_sq_le (z : Line (ZMod p) → M.Filtration) :
    ∑ Q : Point (ZMod p), ‖hnFiltration (primeFieldPoint p) (z ∘ Q.through)‖ ^ 2 ≤
      ‖hnFiltration (artinSchreierPoint p)
      (·.elim ((hnFiltration (primeFieldPoint p) (z ∘ .inl)).fibre (artinSchreierRoot p)) (z ∘ .inr))‖ ^ 2 + p * ∑ l, ‖z l‖ ^ 2 := by
  let ℓ : Line (ZMod p) → Line (AlgebraicClosure (ZMod p)) := Sum.map (.map (ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p)))) (.map (ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p))) (ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p))))
  have rational : ∀ (Q : Point (ZMod p)) (s : OnePoint (ZMod p)),
      Point.through (Q.map (.map (.map (ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p)))) (ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p))))) (s.map (ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p)))) = ℓ (Q.through s) := by
    simp [OnePoint.forall, ℓ, Point.through, linearFormThrough, -ZMod.castHom_apply]
  let P (Q : Point (ZMod p)) : Pencil ℓ :=
    { centre := Q.map (.map (.map (ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p)))) (ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p)))), line := Q.through, direction := (primeFieldPoint p)
      through_eq := rational Q }
  let C : Crossings ℓ :=
    { pencil := P
      injective_centre := Option.map_injective (((primeFieldPoint p)).injective.prodMap ((ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p)))).injective)
      meets l l' _ := Point.exists_through_eq l l' }
  have irrational (s) (eq : (primeFieldPoint p) s = (artinSchreierRoot p)) : False := by
    have fixed : (artinSchreierRoot p) ^ p = (artinSchreierRoot p) := by simpa [eq] using map_pow_primeFieldPoint 1 s
    simp [artinSchreierRoot_pow] at fixed
  let onGraph (w : ZMod p × ZMod p) : Pencil ℓ :=
    { centre := .some ((artinSchreierRoot p), (ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p))) w.2 + (artinSchreierRoot p) * (ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p))) w.1)
      line := fun _ => .inr w
      direction := .punit ((ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p))) w.1)
      through_eq _ := by
        show .inr ((ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p))) w.1, (ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p))) w.2 + (artinSchreierRoot p) * (ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p))) w.1 - (artinSchreierRoot p) * (ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p))) w.1) = (.inr ((ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p))) w.1, (ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p))) w.2) : Line (AlgebraicClosure (ZMod p)))
        rw [add_sub_cancel_right] }
  let L : Transversal ℓ (artinSchreierRoot p) :=
    { height := artinSchreierPoint p
      pencil := (·.elim (P ∞) onGraph)
      notMem_range := by simpa [ℓ] using! irrational
      centre_eq := by rintro (_ | w) <;> rfl
      cover := by
        rintro (s | w)
        · exact ⟨∞, s, rfl⟩
        · exact ⟨w, (), rfl⟩ }
  have restricted : L.hnFiltration z = hnFiltration (artinSchreierPoint p)
      (·.elim ((hnFiltration (primeFieldPoint p) (z ∘ .inl)).fibre (artinSchreierRoot p)) (z ∘ .inr)) := by
    refine congrArg (hnFiltration _) (funext (OnePoint.rec rfl fun w => ?_))
    simp +instances [L, onGraph, Pencil.hnFiltration, hnFiltration_punit]
  let T (Q : Point (ZMod p)) := ‖hnFiltration (primeFieldPoint p) (z ∘ Q.through)‖ ^ 2
  calc ∑ Q, T Q
    _ = ∑ l, ‖z l‖ ^ 2 + ∑ Q, (T Q - ∑ s, ‖z (Q.through s)‖ ^ 2) + p * ∑ l, ‖z l‖ ^ 2 := by
        rw [Finset.sum_sub_distrib, sum_through (‖z ·‖ ^ 2)]
        ring
    _ = C.chernNumber z + p * ∑ l, ‖z l‖ ^ 2 := rfl
    _ ≤ _ := by grw [C.chernNumber_le z L, restricted]
theorem exists_hasFibres_artinSchreierPoint :
    ∃ φ : RationalMap (AlgebraicClosure (ZMod p)), φ.HasFibres (artinSchreierPoint p) (primeFieldPoint p) (OnePoint.map Prod.fst)
    (·.elim p fun _ => 1) := by
  have one_lt := (Fact.out : p.Prime).one_lt
  let f : (AlgebraicClosure (ZMod p))[X] := X ^ p - X
  have natDegree_eq : f.natDegree = p := natDegree_X_pow_sub_X one_lt
  obtain ⟨φ, degree_eq, ramified, maps, -⟩ := RationalMap.exists_of_eval_ne_zero
    (N := f) (D := 1) (by simp) one_lt.pos (by simp [natDegree_eq])
  have value (c : (AlgebraicClosure (ZMod p))) : φ c = ↑(f.eval c) := (maps ..).2 (by simp)
  refine ⟨φ, { eventually_notMem := ?finite, le_multiplicity := ?le, sum_fibre v := ?sum }⟩
  case finite =>
    have := f.tendstoCofinite_of_natDegree_ne_zero (by omega)
    have roots : {c | ↑(f.eval c) ∈ Set.range (primeFieldPoint p)}.Finite :=
      Filter.TendstoCofinite.finite_preimage (f.eval ·)
        ((Set.finite_range (primeFieldPoint p)).preimage coe_injective.injOn)
    exact ((roots.image (↑)).insert ∞).subset (OnePoint.rec (by simp) fun c => by simp [value])
  case le =>
    rintro (_ | ⟨a, b⟩)
    · show p ≤ φ.multiplicity ∞ ∞
      exact ramified
    · show 1 ≤ φ.multiplicity ↑((ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p))) b + (artinSchreierRoot p) * (ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p))) a) ↑((ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p))) a)
      rw [← RationalMap.apply_eq_iff_one_le_multiplicity, value]
      simp only [f, eval_sub, eval_pow, eval_X, pow_sub_self (a, b)]
  case sum =>
    rw [degree_eq, natDegree_eq, Finset.sum_filter, sum_eq_apply_infty_add_sum,
      Fintype.sum_prod_type]
    cases v with
    | infty => simp
    | coe a => simp
end ModP
end

-- New.ModP.CenteredPoint.SelfSimilar
section
open Filter Topology Function Discrete Discrete.PartitionProfile CatZeroCone
  ParabolicBundle ValuedModule GaussianModel OnePoint
open scoped NNReal RealInnerProductSpace
namespace ModP
section Generated
variable {K : Type} [Field K] [Infinite K] {M : RankModule K} {X : Type*} [CatZeroCone X]
  [WeightCone K M X] {F : PartitionProfile → X} {x y : ℝ≥0 → X}
variable (F) in
inductive IsGeneratedPath : (ℝ≥0 → X) → Prop
  | ray i : IsGeneratedPath (· • F i)
  | smul (b : ℝ≥0) {x} : IsGeneratedPath x → IsGeneratedPath (b • x)
  | fibre {ι : Type} [Fintype ι] {ν : ι ↪ OnePoint K} {s} {z : ι → ℝ≥0 → X} :
    s ∉ Set.range ν → (∀ v, IsGeneratedPath (z v)) →
      IsGeneratedPath fun c => (hnFiltration ν (z · c)).fibre s
theorem IsGeneratedPath.coneAdd (hx : IsGeneratedPath F x) (hy : IsGeneratedPath F y) :
    IsGeneratedPath F fun c => (ConeAdd.coneAdd (x c) (y c)) := by
  let ν : Fin 2 ↪ OnePoint K := ⟨![(0 : K), ∞], by simp⟩
  have off : ↑(1 : K) ∉ Set.range ν := by simp [ν]
  simpa [hnFiltration_fin_two] using fibre off (z := ![x, y]) (by simp [hx, hy])
variable (F) in
def centeredPoints : Set X := closure ((· 1) '' {x | IsGeneratedPath F x})
theorem fibre_hnFiltration_mem_centeredPoints_of_notMem {ι : Type} [Fintype ι] {ν : ι ↪ OnePoint K}
    {s} (off : s ∉ Set.range ν) {z : ι → X} (pure : ∀ v, z v ∈ centeredPoints F) :
    (hnFiltration ν z).fibre s ∈ centeredPoints F := by
  refine map_mem_closure (x := z) ((continuous_hnFiltration ν).fibre s)
    ((mem_closure_pi (I := .univ)).2 fun v _ => pure v) fun w mem => ?_
  choose x hx eq using Set.mem_univ_pi.1 mem
  exact ⟨_, IsGeneratedPath.fibre off hx, by simp only [eq]⟩
theorem isSubcone_centeredPoints : IsSubcone (centeredPoints F) where
  isClosed := isClosed_closure
  zero_mem := subset_closure ⟨_, .smul 0 (.ray 0), zero_smul ℝ≥0 _⟩
  smul_mem c _ hu := map_mem_closure (continuous_const_smul c) hu <|
    Set.forall_mem_image.2 fun _ hx => ⟨_, hx.smul c, rfl⟩
  coneAdd_mem _ hu _ hu' := map_mem_closure₂ (continuous_fst.coneAdd continuous_snd) hu hu' <|
    Set.forall_mem_image.2 fun _ hx => Set.forall_mem_image.2 fun _ hy => ⟨_, hx.coneAdd hy, rfl⟩
variable [MulAction Symmetry X] {a : Fin 2}
variable (F) in
structure IsSymmetryAction : Prop where
  ray (g : Symmetry) i : g • F i = F (g • i)
  fibre (g : Symmetry) {ι} [Fintype ι] (ν : ι ↪ _) (z : ι → X) s :
    g • (hnFiltration ν z).fibre s = (hnFiltration ν (g • z ·)).fibre s
variable [SMulCommClass Symmetry ℝ≥0 X] (acts : IsSymmetryAction F)
include acts
theorem IsGeneratedPath.map (hx : IsGeneratedPath F x) (g : Symmetry) (b : ℝ≥0) :
    IsGeneratedPath F fun c => g • x (c * b) := by
  induction hx with
  | ray i => simpa only [smul_comm g, acts.ray, mul_comm _ b, mul_smul] using! (ray _).smul b
  | smul a _ ih => simpa only [Pi.smul_apply, smul_comm g] using! ih.smul a
  | fibre off _ ih => simpa only [acts.fibre] using fibre off ih
variable (a) in
theorem IsGeneratedPath.eventually_smul_eq (hx : IsGeneratedPath F x) :
    ∀ᶠ D in atTop, relabelOn (indexCopy a) D • x 1 = Symmetry.copy a • x 1 := by
  simp only [← Symmetry.ofLocalPerm_smul]
  induction hx with
  | ray i =>
    filter_upwards [i.eventually_smul_eq_copy a] with D eq
    rw [one_smul, acts.ray, acts.ray]
    exact congrArg F eq
  | smul b _ ih =>
    filter_upwards [ih] with D eq
    simp only [Pi.smul_apply, smul_comm _ b, eq]
  | fibre _ _ ih =>
    filter_upwards [eventually_all.2 ih] with D eq
    simp only [acts.fibre, eq]
variable [IsIsometricSMul Symmetry X] {α β : Type} {Z : SampleSpace → α} {Z' : SampleSpace → β}
theorem IsSymmetryAction.smul_eq_copy (hZ : DependsOnFinite Z) {g : LocalPerm}
    (hg : g • Z = Z ∘ restrictCopy a) (u) (pure : u ∈ centeredPoints F) (hu : DependsOnVar u Z) :
    g • u = Symmetry.copy a • u := by
  have same : Set.EqOn (fun w => dist (g • u) (Symmetry.copy a • w)) (dist u)
      ((· 1) '' {x | IsGeneratedPath F x}) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨D, eq, hD⟩ :=
      ((hx.eventually_smul_eq a acts).and (hZ.eventually_smul_eq (indexCopy a))).exists
    simp only [← eq, hu.smul_eq_smul (hg.trans hD.symm), ← Symmetry.ofLocalPerm_smul, dist_smul]
  simpa using same.closure (by fun_prop) (by fun_prop) pure
theorem IsSymmetryAction.exists_smul_eq_copy (indep : Independent Z Z') : ∃ g : LocalPerm,
    (∀ u ∈ centeredPoints F, DependsOnVar u Z → g • u = Symmetry.copy 0 • u) ∧
      ∀ u ∈ centeredPoints F, DependsOnVar u Z' → g • u = Symmetry.copy 1 • u :=
  indep.exists_smul_eq_comp_restrictCopy.imp fun _ =>
    .imp (acts.smul_eq_copy indep.left) (acts.smul_eq_copy indep.right)
theorem IsSymmetryAction.fibre_hnFiltration_coneAdd {ι : Type} [Fintype ι] {ν : ι ↪ OnePoint K} {s}
    (indep : Independent Z Z') {z z' : ι → X}
    (hz : ∀ v, z v ∈ centeredPoints F ∧ DependsOnVar (z v) Z)
    (hz' : ∀ v, z' v ∈ centeredPoints F ∧ DependsOnVar (z' v) Z') :
    letI h (y : ι → X) := (hnFiltration ν y).fibre s
    letI adds (y y' : ι → X) := (h fun v => (ConeAdd.coneAdd (y v) (y' v))) = (ConeAdd.coneAdd (h y) (h y'))
    adds (Symmetry.copy 0 • z ·) (Symmetry.copy 1 • z' ·) → adds z z' := fun copies => by
  obtain ⟨g, left, right⟩ := acts.exists_smul_eq_copy indep
  simp only [← left _ (hz _).1 (hz _).2, ← right _ (hz' _).1 (hz' _).2] at copies
  refine smul_left_cancel g ?_
  simpa only [← Symmetry.ofLocalPerm_smul, acts.fibre, group_smul_coneAdd] using copies
variable (add : ∀ ξ η, F (ofCoeffs (ξ + η)) = (ConeAdd.coneAdd (F (ofCoeffs ξ)) (F (ofCoeffs η))))
include add
theorem IsSymmetryAction.centeredPoints_subset_closure_eventually_splits :
    centeredPoints F ⊆
      closure {t | ∀ᶠ I in atTop, Splits (F (block 1 I)) (F (block (-1) I)) t} := by
  refine closure_mono (Set.forall_mem_image.2 fun x hx => ?_)
  induction hx with
  | ray i =>
    obtain ⟨g, η, rfl⟩ := i.exists_eq
    filter_upwards [g.eventually_mem_localPermsOn] with I hg
    have moved : Splits (g • F (block 1 I)) (g • F (block (-1) I)) (g • F (ofCoeffs η)) := by
      simpa only [Splits, ← group_smul_coneAdd, inner_group_smul, block_neg] using!
        splits_map_neg (F <| ofCoeffs ·) add η _
    have ray (i) : g • F i = F (g • i) := acts.ray (.ofLocalPerm g) i
    simpa only [ray, smul_block hg, one_smul] using moved
  | smul c _ ih => exact ih.mono fun _ => (·.smul c)
  | @fibre _ _ _ _ z _ _ ih =>
    filter_upwards [eventually_all.2 ih] with I splits
    have opposite : IsOpposite (F (block 1 I)) (F (block (-1) I)) :=
      block_neg I ▸ isOpposite_map_neg (F <| ofCoeffs ·) add _
    refine opposite.splits_of_nonneg ?_
    calc 0 = ∑ v, ⟪z v 1, F (block 1 I)⟫ + ∑ v, ⟪z v 1, F (block (-1) I)⟫ := by
          simp [(splits _).inner_eq_neg opposite]
      _ ≤ _ := by gcongr <;> apply sum_inner_le_inner_fibre_hnFiltration
noncomputable abbrev IsSymmetryAction.entropyCone (bit : ‖F (block 1 {(2, 0)})‖ ^ 2 = Real.log 2)
    (copies : ∀ u ∈ centeredPoints F, ∀ v ∈ centeredPoints F,
      ⟪Symmetry.copy 0 • u, Symmetry.copy 1 • v⟫ = 0) : EntropyCone X where
  point := F
  smul_point g := acts.ray (.ofLocalPerm g)
  point_add := add
  norm_point_sq := bit
  centered := centeredPoints F
  isSubcone_centered := isSubcone_centeredPoints
  smul_mem_centered g _ pure := map_mem_closure (continuous_const_smul g) pure <|
    Set.forall_mem_image.2 fun _ hx =>
      ⟨_, hx.map acts (.ofLocalPerm g) 1, by simp [Symmetry.ofLocalPerm_smul]⟩
  point_mem_centered x := subset_closure ⟨_, .ray x, one_smul ..⟩
  centered_subset_closure := acts.centeredPoints_subset_closure_eventually_splits add
  inner_eq_zero h u hu v hv on_Z on_Z' := by
    obtain ⟨g, left, right⟩ := acts.exists_smul_eq_copy h
    rw [← inner_group_smul g, left u hu on_Z, right v hv on_Z', copies u hu v hv]
end Generated
variable {p : ℕ} [Fact p.Prime] {G : GaussianModel (AlgebraicClosure (ZMod p))} {x y : ℝ≥0 → G.M.Filtration}
theorem isSymmetryAction : IsSymmetryAction G.filtration where
  ray := symmetry_smul_filtration
  fibre g _ _ _ z s := .symm <| fibre_hnFiltration_map z s (G.action g)
    (induced := (Ultralimit.ofConst_group_smul · g)) (converges := limitFibre_hnFiltration ..)
namespace IsGeneratedPath
variable (hx : IsGeneratedPath G.filtration x)
include hx
theorem eventually_apply_pow_factorial_mul : ∀ᶠ n in atTop, ∀ c, x (((p : ℝ≥0) ^ Nat.factorial n) * c) = ((p : ℝ≥0) ^ Nat.factorial n) • x c := by
  induction hx with
  | ray => simp [mul_smul]
  | smul b _ ih => exact ih.mono fun n eq c => by simp [eq, smul_comm b]
  | @fibre _ _ ν s z _ _ ih =>
    filter_upwards [eventually_all.2 ih, eventually_fibre_hnFiltration_inv_smul ν s]
      with n data scaled c
    calc _ = ((p : ℝ≥0) ^ Nat.factorial n) • (hnFiltration ν ((((p : ℝ≥0) ^ Nat.factorial n))⁻¹ • z · (((p : ℝ≥0) ^ Nat.factorial n) * c))).fibre s := by
          rw [scaled, smul_inv_smul₀ (NeZero.ne _)]
      _ = _ := by simp [data, NeZero.ne p]
theorem norm_sq_eq_of_le
    (le : ∀ (a : UnitPair) c, ‖x (a 0 * c)‖ ^ 2 + ‖x (a 1 * c)‖ ^ 2 ≤ ‖x c‖ ^ 2) (c : ℝ≥0) :
    ‖x c‖ ^ 2 = c ^ 2 * ‖x 1‖ ^ 2 := by
  let g (v) := ‖x (.sqrt v)‖ ^ 2
  have superadditive (s t) : g s + g t ≤ g (s + t) := by
    obtain ⟨a, left, right⟩ := UnitPair.exists_mul_sqrt_eq s t
    simpa only [left, right] using le a (.sqrt (s + t))
  have homogeneous : ∃ᶠ r in atTop, ∀ v, g (r * v) ≤ r * g v :=
    ((tendsto_pow_atTop two_ne_zero).comp (tendsto_pow_factorial (p := p))).frequently <|
      hx.eventually_apply_pow_factorial_mul.frequently.mono fun n periodic v => by
        simp [g, NNReal.sqrt_mul, periodic, CatZeroCone.norm_smul, mul_pow]
  have linear : g (c ^ 2) = (c ^ 2 :) * g 1 :=
    Real.eq_mul_of_superadditive (fun _ => sq_nonneg _) superadditive homogeneous _
  simpa [g] using linear
theorem inner_nonneg (g : Symmetry) {u} (rays : ∀ i, 0 ≤ ⟪g • G.filtration i, u⟫) (c) :
    0 ≤ ⟪g • x c, u⟫ := by
  induction hx with
  | ray => simp only [← G.filtration_nnreal_smul, rays]
  | smul _ _ ih => grw [Pi.smul_apply, smul_comm, CatZeroCone.inner_smul_left, ← ih, mul_zero]
  | fibre _ _ ih =>
    grw [isSymmetryAction.fibre, ← sum_inner_le_inner_fibre_hnFiltration]
    exact Finset.sum_nonneg fun v _ => ih v
theorem inner_copy_nonneg (hy : IsGeneratedPath G.filtration y) (c c') :
    0 ≤ ⟪Symmetry.copy 0 • x c, Symmetry.copy 1 • y c'⟫ := by
  refine hx.inner_nonneg _ (fun i => ?_) c
  rw [inner_comm]
  exact hy.inner_nonneg _ (fun j => by rw [inner_comm, inner_copy_filtration]) c'
theorem isSelfSimilar : IsSelfSimilar x := by
  induction hx with
  | ray => exact G.isSelfSimilar_ray _
  | smul b _ ih =>
    exact ⟨fun a _ => by simp only [Pi.smul_apply, smul_comm _ b, ih.rotation_smul a, smul_coneAdd],
      fun c => by simp [CatZeroCone.norm_smul, mul_pow, ih.norm_sq_eq c, mul_left_comm]⟩
  | @fibre κ _ ν s z off hz ih =>
  let y (c) := (hnFiltration ν (z · c)).fibre s
  have amalgam (a : UnitPair) (c) :
      letI B := ‖y (a 0 * c)‖ ^ 2 + ‖y (a 1 * c)‖ ^ 2
      B ≤ ‖y c‖ ^ 2 ∧ (‖y c‖ ^ 2 ≤ B → Symmetry.rotation a • y c = (ConeAdd.coneAdd (Symmetry.copy 0 • y (a 0 * c)) (Symmetry.copy 1 • y (a 1 * c)))) := by
    let w (j v) := Symmetry.copy j • z v (a j * c)
    have copied (j) : (hnFiltration ν (w j)).fibre s = Symmetry.copy j • y (a j * c) :=
      (isSymmetryAction.fibre ..).symm
    have rotated : (hnFiltration ν fun v => (ConeAdd.coneAdd (w 0 v) (w 1 v))).fibre s = Symmetry.rotation a • y c := by
      simp only [w, y, ← (ih _).rotation_smul a, isSymmetryAction.fibre]
    have acute : 0 ≤ ∑ v, ∑ v', ⟪w 0 v, w 1 v'⟫ := by
      grw [← (hz _).inner_copy_nonneg (hz _)]
      simp
    obtain ⟨le, additive⟩ := norm_fibre_hnFiltration_sq_superadditive_of_notMem (w 0) (w 1) off
    simp only [copied, rotated, norm_group_smul] at le additive
    exact ⟨by linarith, fun tight => additive (.inl (by linarith))⟩
  have linear : ∀ c : ℝ≥0, ‖y c‖ ^ 2 = c ^ 2 * ‖y 1‖ ^ 2 :=
    (fibre off hz).norm_sq_eq_of_le (amalgam · · |>.1)
  refine ⟨fun a c => ?_, linear⟩
  have coe_unit : (a 0 : ℝ) ^ 2 + a 1 ^ 2 = 1 := mod_cast a.sq_add_sq
  have tight : ‖y c‖ ^ 2 = ‖y (a 0 * c)‖ ^ 2 + ‖y (a 1 * c)‖ ^ 2 := by
    simp [linear (_ * c), linear c, mul_pow, ← add_mul, coe_unit]
  exact (amalgam a c).2 tight.le
end IsGeneratedPath
variable (x) in
def IsCenteredPath : Prop := x ∈ closure {x | IsGeneratedPath G.filtration x}
namespace IsCenteredPath
variable (hx : IsCenteredPath x) (hy : IsCenteredPath y)
include hx
theorem nnreal_smul (b : ℝ≥0) : IsCenteredPath (b • x) :=
  map_mem_closure (continuous_const_smul b) hx fun _ => .smul b
theorem smul_comp (g : LocalPerm) (b : ℝ≥0) : IsCenteredPath fun c => g • x (c * b) :=
  map_mem_closure (f := fun x c => g • x (c * b)) (by fun_prop) hx
    fun _ => (·.map isSymmetryAction (.ofLocalPerm g) b)
omit hx in
theorem fibre {ι : Type} [Fintype ι] {ν : ι ↪ OnePoint (AlgebraicClosure (ZMod p))} {s} {z : ι → ℝ≥0 → G.M.Filtration}
    (off : s ∉ Set.range ν) (hz : ∀ v, IsCenteredPath (z v)) :
    IsCenteredPath fun c => (hnFiltration ν (z · c)).fibre s :=
  map_mem_closure (f := fun z c => (hnFiltration ν (z · c)).fibre s) (by
    refine continuous_pi fun c => ?_
    exact ((continuous_hnFiltration (X := G.M.Filtration) ν).comp
      (continuous_pi fun i => (continuous_apply c).comp (continuous_apply i))).fibre s)
    (mem_closure_pi.2 fun v _ => hz v) fun _ mem =>
      IsGeneratedPath.fibre off (Set.mem_univ_pi.1 mem)
include hy
theorem coneAdd : IsCenteredPath fun c => (ConeAdd.coneAdd (x c) (y c)) :=
  map_mem_closure₂ (f := fun x y c => (ConeAdd.coneAdd (x c) (y c))) (by
    exact continuous_pi fun c => ((continuous_apply c).comp continuous_fst).coneAdd
      ((continuous_apply c).comp continuous_snd)) hx hy fun _ hx _ => hx.coneAdd
omit hy in
theorem norm_sq_eq (c : ℝ≥0) : ‖x c‖ ^ 2 = c ^ 2 * ‖x 1‖ ^ 2 :=
  have generated (x) (hx : IsGeneratedPath G.filtration x) := hx.isSelfSimilar.norm_sq_eq c
  have normC (b : ℝ≥0) : Continuous fun w : ℝ≥0 → G.M.Filtration => ‖w b‖ ^ 2 :=
    (continuous_apply b).coneNorm.pow 2
  have scaled : Continuous fun w : ℝ≥0 → G.M.Filtration => (c : ℝ) ^ 2 * ‖w 1‖ ^ 2 :=
    (normC 1).const_mul _
  Set.EqOn.closure (s := {x | IsGeneratedPath _ x}) generated (normC c) scaled hx
theorem inner_eq (c : ℝ≥0) : ⟪x c, y c⟫ = c ^ 2 * ⟪x 1, y 1⟫ := by
  have sum : ‖(ConeAdd.coneAdd (x c) (y c))‖ ^ 2 = c ^ 2 * ‖(ConeAdd.coneAdd (x 1) (y 1))‖ ^ 2 := (hx.coneAdd hy).norm_sq_eq c
  rw [norm_coneAdd_sq, norm_coneAdd_sq, hx.norm_sq_eq, hy.norm_sq_eq] at sum
  linarith
theorem dist_eq (c : ℝ≥0) : dist (x c) (y c) = c * dist (x 1) (y 1) := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, dist_sq_eq, dist_sq_eq, hx.norm_sq_eq,
    hy.norm_sq_eq, hx.inner_eq hy]
  ring
theorem eq_of_apply_one_eq (h : x 1 = y 1) (c : ℝ≥0) : x c = y c := by
  simpa [h] using hx.dist_eq hy c
end IsCenteredPath
theorem mem_centeredPoints_iff {u} :
    u ∈ centeredPoints G.filtration ↔ ∃ x, IsCenteredPath x ∧ x 1 = u := by
  refine ⟨fun pure => ?_, fun ⟨x, hx, eq⟩ => eq ▸ mem_closure_image (continuousAt_apply ..) hx⟩
  obtain ⟨_, values, lim⟩ := mem_closure_iff_seq_limit.1 pure
  choose x hx eq using values
  have cauchy (c) : CauchySeq (x · c) := by
    simpa [cauchySeq_iff_tendsto_dist_atTop_0, eq,
      IsCenteredPath.dist_eq (subset_closure (hx _)) (subset_closure (hx _)) c] using
      (cauchySeq_iff_tendsto_dist_atTop_0.1 lim.cauchySeq).const_mul (c : ℝ)
  choose y hy using fun c => cauchySeq_tendsto_of_complete (cauchy c)
  exact ⟨y, mem_closure_of_tendsto (tendsto_pi_nhds.2 hy) (.of_forall hx),
    tendsto_nhds_unique (hy 1) (funext eq ▸ lim)⟩
end ModP
end

-- New.ModP.CenteredPoint.Main
section
open Filter Topology Discrete CatZeroCone ParabolicBundle RankModule GaussianModel
  ValuedModule RealFiltration MetricLattice
open scoped NNReal RealInnerProductSpace
namespace ModP
variable {p : ℕ} [Fact p.Prime] {G : GaussianModel (AlgebraicClosure (ZMod p))}
theorem inner_copy_zero_copy_one_eq_zero {u v} (hu : u ∈ centeredPoints G.filtration)
    (hv : v ∈ centeredPoints G.filtration) : ⟪PartitionProfile.Symmetry.copy 0 • u, PartitionProfile.Symmetry.copy 1 • v⟫ = 0 := by
  refine isClosed_singleton.closure_subset
    (map_mem_closure₂ (f := (⟪PartitionProfile.Symmetry.copy 0 • ·, PartitionProfile.Symmetry.copy 1 • ·⟫)) (by
      exact (continuous_fst.const_smul (PartitionProfile.Symmetry.copy 0)).coneInner
        (continuous_snd.const_smul (PartitionProfile.Symmetry.copy 1))) hu hv ?_)
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have cross : ⟪PartitionProfile.Symmetry.copy 0 • x 1, PartitionProfile.Symmetry.copy 1 • y 1⟫ + ⟪PartitionProfile.Symmetry.copy 0 • y 1, PartitionProfile.Symmetry.copy 1 • x 1⟫ ≤ 0 :=
    hx.isSelfSimilar.inner_copy_add_inner_copy_nonpos hy.isSelfSimilar
      (IsCenteredPath.inner_eq (subset_closure hx) (subset_closure hy))
  exact le_antisymm (by linarith [hy.inner_copy_nonneg hx 1 1]) (hx.inner_copy_nonneg hy 1 1)
noncomputable instance : EntropyCone G.M.Filtration :=
  isSymmetryAction.entropyCone G.filtration_ofCoeffs_add G.norm_sq_eq
    fun _ hu _ => inner_copy_zero_copy_one_eq_zero hu
theorem DependsOnVar.mean_eq_zero {α : Type} {Z : SampleSpace → α} {u : G.M.Filtration}
    [IsCentered u] (hu : DependsOnVar u Z) (hZ : DependsOnFinite Z) : u.mean = 0 := by
  have nonpos (c) : c * u.mean ≤ 0 := u.inner_const_right c ▸
    hZ.independent_unit.inner_nonpos hu fun _ _ => RealFiltration.map_const _ c
  linarith [nonpos 1, nonpos (-1)]
section Additivity
variable {κ : Type} [Fintype κ] (ν : κ ↪ OnePoint (AlgebraicClosure (ZMod p))) (s : OnePoint (AlgebraicClosure (ZMod p)))
  (z z' : κ → G.M.Filtration) [∀ v, IsCentered (z v)] [∀ v, IsCentered (z' v)]
instance : IsCentered ((hnFiltration ν z).fibre s) := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ ↪ OnePoint (AlgebraicClosure (ZMod p)), ∀ i, t i ≠ s ∧ t i ∉ Set.range ν :=
    ((eventually_cofinite_ne s).and
      (Set.finite_range ν).eventually_cofinite_notMem).exists_embedding
  have unmarked (i) : IsCentered ((hnFiltration ν z).fibre (t i)) :=
    ⟨fibre_hnFiltration_mem_centeredPoints_of_notMem (ht i).2 fun _ => IsCentered.mem⟩
  let η (n : ℕ) := meanHNFiltration (fun i : Fin (n ^ 2) => (hnFiltration ν z).fibre (t i))
    (Fin.valEmbedding.trans t) (n : ℝ≥0)⁻¹
  have interpolated (n) : (η n).fibre s ∈ centeredPoints G.filtration := by
    simp only [η, meanHNFiltration, LimitBundleFiltration.fibre_smul]
    exact isSubcone_centeredPoints.smul_mem _ _
      (fibre_hnFiltration_mem_centeredPoints_of_notMem (by simp [ht]) fun _ => IsCentered.mem)
  have limit : Tendsto (fun n => (η n).fibre s) atTop (𝓝 ((hnFiltration ν z).fibre s)) :=
    ((LimitBundleFiltration.continuous_fibre s).tendsto _).comp
      (tendsto_meanHNFiltration z (ht · |>.2))
  exact ⟨isClosed_closure.mem_of_tendsto limit (.of_forall interpolated)⟩
theorem fibre_hnFiltration_copy_coneAdd :
    letI h (y : κ → G.M.Filtration) := (hnFiltration ν y).fibre s
    (h fun v => (ConeAdd.coneAdd (PartitionProfile.Symmetry.copy 0 • z v) (PartitionProfile.Symmetry.copy 1 • z' v))) = (ConeAdd.coneAdd (h (PartitionProfile.Symmetry.copy 0 • z ·)) (h (PartitionProfile.Symmetry.copy 1 • z' ·))) :=
  have orthogonal (u v : G.M.Filtration) [hu : IsCentered u] [hv : IsCentered v] :
      ⟪PartitionProfile.Symmetry.copy 0 • u, PartitionProfile.Symmetry.copy 1 • v⟫ = 0 :=
    inner_copy_zero_copy_one_eq_zero hu.mem hv.mem
  fibre_hnFiltration_coneAdd_of_inner_eq_zero _ _ (by simp [orthogonal])
    (by simp [← isSymmetryAction.fibre, orthogonal])
end Additivity
namespace CenteredFamily
variable {Γ : Type} [Finite Γ] [Nonempty Γ] (c : ℝ≥0)
  (x y : CenteredFamily G.M.Filtration Γ) {E : SampleSpace → Γ}
theorem exists_isCenteredPath :
    ∃ z : ℝ≥0 → CenteredFamily G.M.Filtration Γ, z 1 = x ∧ ∀ E, IsCenteredPath (z · E) := by
  obtain ⟨u, fixed, pure⟩ := x
  obtain ⟨z, path, rfl⟩ := mem_centeredPoints_iff.1 pure
  have moved (g : LocalPerm) : IsCenteredPath (g • z ·) := by simpa using path.smul_comp g 1
  have depends (c) : DependsOnVar (z c) (uniformVariable Γ) :=
    fun g hg => (moved g).eq_of_apply_one_eq path (fixed g hg) c
  have isPure (c) : z c ∈ centeredPoints _ :=
    mem_centeredPoints_iff.2 ⟨_, path.smul_comp 1 c, by simp⟩
  refine ⟨fun c => ⟨z c, depends c, isPure c⟩, rfl, fun E => ?_⟩
  unfold toFun
  exact moved _
noncomputable def dilate : CenteredFamily G.M.Filtration Γ := x.exists_isCenteredPath.choose c
@[simp] theorem one_dilate : x.dilate 1 = x := x.exists_isCenteredPath.choose_spec.1
variable (E) in
theorem isCenteredPath_dilate :
    IsCenteredPath (x.dilate · E) := x.exists_isCenteredPath.choose_spec.2 E
variable {x} in
theorem dilate_apply {z} (path : IsCenteredPath z) (eq : x E = z 1) : x.dilate c E = z c :=
  (x.isCenteredPath_dilate E).eq_of_apply_one_eq path (by simpa) c
theorem dilate_one : (1 : CenteredFamily G.M.Filtration Γ).dilate c = c • 1 := ext fun E hE => by
  obtain ⟨g, I, reads⟩ := hE.exists_ker_eq_ker_smul
  have ray : IsCenteredPath (· • info G.M.Filtration E) := by
    rw [info_eq_point reads]
    exact subset_closure (.ray _)
  simpa [hE] using dilate_apply (x := 1) c ray (by simp [hE])
theorem dilate_smul (a : ℝ≥0) : (a • x).dilate c = a • x.dilate c := ext fun E _ => by
  simpa using dilate_apply c ((x.isCenteredPath_dilate E).nnreal_smul a) (by simp)
theorem dilate_dilate (a : ℝ≥0) : (x.dilate a).dilate c = x.dilate (c * a) := ext fun E _ => by
  simpa using dilate_apply c ((x.isCenteredPath_dilate E).smul_comp 1 a) (by simp)
theorem inner_dilate : ⟪x.dilate c, y.dilate c⟫ = c ^ 2 * ⟪x, y⟫ := by
  simpa using (x.isCenteredPath_dilate (uniformVariable Γ)).inner_eq
    (y.isCenteredPath_dilate (uniformVariable Γ)) c
theorem LeAlong.dilate {Γ : Type} [Finite Γ] [AddCommGroup Γ]
    {x y : CenteredFamily G.M.Filtration Γ} (h : x ≤ y) : x.dilate c ≤ y.dilate c := by
  intro E D hED
  have path (L) : IsCenteredPath fun c => (ConeAdd.coneAdd (x.dilate c L) (y.dilate c D)) :=
    (x.isCenteredPath_dilate L).coneAdd (y.isCenteredPath_dilate D)
  exact dist_le_zero.2 ((path (E + D)).eq_of_apply_one_eq (path E) (by simpa using h hED) c)
end CenteredFamily
end ModP
end


-- New.ModP.Saturation.HNFamily
section
open Discrete CatZeroCone ParabolicBundle RankModule
open scoped NNReal RealInnerProductSpace
namespace ModP.CenteredFamily
variable {ι Γ Δ : Type} [Fintype ι] [Finite Γ] [Finite Δ] [Nonempty Γ] [Nonempty Δ]
  {E : SampleSpace → Γ}
section Cone
variable {K : Type} [Field K] (ν : ι ↪ OnePoint K) {M : RankModule K} {X : Type*} [CatZeroCone X]
  [EntropyCone X] [WeightCone K M X]
noncomputable instance :
    WeightCone K M (CenteredFamily X Γ) := .comap (isConeEmbedding_apply (uniformVariable Γ))
theorem fibre_hnFiltration_apply_of_isCentered [Infinite K] {x : ι → CenteredFamily X Γ}
    {s : OnePoint K} (smul : ∀ (g : LocalPerm) (z : ι → X),
    g • (hnFiltration ν z).fibre s = (hnFiltration ν (g • z ·)).fibre s)
    [∀ E, IsCentered ((hnFiltration ν (x · E)).fibre s)] (hE : Uniform E) :
    (hnFiltration ν x).fibre s E = (hnFiltration ν (x · E)).fibre s := by
  let f E := (hnFiltration ν (x · E)).fibre s
  have equivariant (g : LocalPerm) {E} (hE : Uniform E) : g • f E = f (g • E) := by
    simp only [f, smul, smul_apply_eq_apply_smul _ g hE]
  let w := mk f equivariant
  have value : w (uniformVariable Γ) = f (uniformVariable Γ) := mk_apply (uniform_uniformVariable Γ)
  have eq : (hnFiltration ν x).fibre s = w :=
    fibre_hnFiltration_comap ν s (isConeEmbedding_apply _) x value
  rw [eq, mk_apply hE]
end Cone
variable {p : ℕ} [Fact p.Prime] (ν : ι ↪ OnePoint (AlgebraicClosure (ZMod p))) {G : GaussianModel (AlgebraicClosure (ZMod p))}
  (x : ι → CenteredFamily G.M.Filtration Γ) (s : OnePoint (AlgebraicClosure (ZMod p)))
theorem fibre_hnFiltration_apply (hE : Uniform E) :
    (hnFiltration ν x).fibre s E = (hnFiltration ν (x · E)).fibre s :=
  fibre_hnFiltration_apply_of_isCentered ν
    (fun g _ => isSymmetryAction.fibre (.ofLocalPerm g) ..) hE
set_option maxHeartbeats 650000 in
theorem inner_fibre_hnFiltration_one : ⟪(LimitBundleFiltration.fibre (hnFiltration ν x) s), 1⟫ = ∑ v, ⟪x v, 1⟫ :=
  inner_one_eq_sum (x := x) fun E hE u => by
    rw [fibre_hnFiltration_apply ν x s hE]
    exact sum_inner_le_inner_fibre_hnFiltration ν (fun i => x i E) s u
variable (z : ι → CenteredFamily G.M.Filtration Δ)
theorem fibre_hnFiltration_apply_coneAdd {D} (hED : Uniform (pair E D)) :
    (ConeAdd.coneAdd (((LimitBundleFiltration.fibre (hnFiltration ν x) s)) E) (((LimitBundleFiltration.fibre (hnFiltration ν z) s)) D)) = (LimitBundleFiltration.fibre (hnFiltration ν (fun v => (ConeAdd.coneAdd (x v E) (z v D)))) s) := by
  rw [fibre_hnFiltration_apply (hE := hED.fst), fibre_hnFiltration_apply (hE := hED.snd)]
  exact .symm <| isSymmetryAction.fibre_hnFiltration_coneAdd hED.independent
    (fun _ => ⟨IsCentered.mem, dependsOnVar _ hED.fst⟩)
    (fun _ => ⟨IsCentered.mem, dependsOnVar _ hED.snd⟩) (fibre_hnFiltration_copy_coneAdd ..)
variable {Γ : Type} [Finite Γ] [AddCommGroup Γ] {x : ι → CenteredFamily G.M.Filtration Γ} {z}
theorem LeAlong.fibre_hnFiltration {ψ : Δ → Γ} (le : ∀ v, LeAlong ψ (x v) (z v)) :
    LeAlong ψ ((LimitBundleFiltration.fibre (hnFiltration ν x) s)) ((LimitBundleFiltration.fibre (hnFiltration ν z) s)) := fun E D hED => by
  simp [fibre_hnFiltration_apply_coneAdd, hED, hED.shear ψ, (le _).eq hED]
theorem LeAlong.fibre_hnFiltration_of_embedding {κ : Type} [Fintype κ] (e : κ ↪ ι) {ψ : Δ → Γ}
    {x : κ → CenteredFamily G.M.Filtration Γ} (le : ∀ k, LeAlong ψ (x k) (z (e k))) :
    LeAlong ψ ((hnFiltration (e.trans ν) x).fibre s) ((LimitBundleFiltration.fibre (hnFiltration ν z) s)) := by
  let x' := Function.extend e x 0
  have zero (v) (off : v ∉ Set.range e) : x' v = 0 := Function.extend_apply' _ _ _ off
  have below (v) : LeAlong ψ (x' v) (z v) := by
    by_cases mem : v ∈ Set.range e
    · obtain ⟨k, rfl⟩ := mem
      simpa only [x', e.injective.extend_apply] using le k
    · exact zero v mem ▸ .zero_left
  simpa only [← hnFiltration_comp_of_eq_zero ν x' e zero, x',
    e.injective.extend_apply] using fibre_hnFiltration ν s below
theorem LeAlong.fibre_hnFiltration_right {ψ : Δ → Γ} {u : CenteredFamily G.M.Filtration Γ} (i : ι)
    (le : LeAlong ψ u (z i)) : LeAlong ψ u ((LimitBundleFiltration.fibre (hnFiltration ν z) s)) := by
  simpa [hnFiltration_punit] using fibre_hnFiltration_of_embedding ν s (.punit i) fun _ => le
instance [hx : ∀ v, (x v).IsSelfAbsorbing] : ((LimitBundleFiltration.fibre (hnFiltration ν x) s)).IsSelfAbsorbing where
  le_self := .fibre_hnFiltration ν s fun v => (hx v).le_self
  exists_le := by
    choose ϱ le using fun v => (hx v).exists_le
    exact ⟨∑ v, ϱ v, by simpa [hnFiltration_smul_eq_const_sum_smul] using!
      LeAlong.fibre_hnFiltration ν s le⟩
end ModP.CenteredFamily
end

-- New.ModP.Saturation.Basic
section
open Function Discrete CatZeroCone ParabolicBundle OnePoint
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace ModP.CenteredFamily
open IsSelfAbsorbing
variable {p : ℕ} [Fact p.Prime] {G : GaussianModel (AlgebraicClosure (ZMod p))}
  {ι Γ Γ' Δ Δ' : Type} [Fintype ι] [Fintype Γ] [Fintype Γ'] [Fintype Δ] [Fintype Δ']
  [AddCommGroup Γ] [AddCommGroup Γ'] [AddCommGroup Δ] [AddCommGroup Δ']
  {ν : OnePoint ι ↪ OnePoint (AlgebraicClosure (ZMod p))} {s : OnePoint (AlgebraicClosure (ZMod p))} {φ : ι → Δ →+ Γ} {ψ : ι → Δ' →+ Γ'}
  {f : CenteredFamily G.M.Filtration Γ} {f' : CenteredFamily G.M.Filtration Γ'}
  {u w : CenteredFamily G.M.Filtration Δ} {u' w' : CenteredFamily G.M.Filtration Δ'}
variable (φ f u w) in
def translates (v : OnePoint ι) : CenteredFamily G.M.Filtration (Γ × Δ) :=
  v.elim (.prod 0 w) ((fun ntIndexF2 => (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod f u) _ (ModP.CenteredFamily.isBalanced_shear (φ ntIndexF2)))))
theorem translates_infty_coneAdd (a : ι) :
    (ConeAdd.coneAdd (translates φ f 0 w ∞) ((Fintype.card ι : ℝ≥0) • translates φ f 0 w a)) = (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod ((Fintype.card ι : ℝ≥0) • f) w) _ (ModP.CenteredFamily.isBalanced_shear (φ a))) := by
  rw [coneAdd_comm]
  simp [translates, prod, comap_comap, comp_def]
theorem fibre_hnFiltration_translates_leAlong {π : Γ' →+ Γ} {χ : Δ' →+ Γ} {g : Δ' →+ Δ}
    (left : LeAlong π f f') (middle : LeAlong g u u') (right : LeAlong g w w')
    (comm : ∀ a d, φ a (g d) + χ d = π (ψ a d)) :
    LeAlong ((π.coprod χ).prod (g.comp (.snd ..))) ((LimitBundleFiltration.fibre (hnFiltration ν (translates φ f u w))) s) ((LimitBundleFiltration.fibre (hnFiltration ν (translates ψ f' u' w'))) s) :=
  .fibre_hnFiltration ν s <| OnePoint.rec (LeAlong.zero_left.prod_left right.prod_snd) fun a =>
    (left.prod middle).comap (shearHom (φ a)) (isBalanced_shear (φ a)) (isBalanced_shear (ψ a)) (funext (by simp [← comm, add_comm, add_assoc]))
section Kernel
variable [f.IsSelfAbsorbing] [u.IsSelfAbsorbing] [w.IsSelfAbsorbing]
instance : ∀ v, (translates φ f u w v).IsSelfAbsorbing :=
  OnePoint.rec .prod fun _ => .shear _
omit [f.IsSelfAbsorbing] in
theorem le_ker : (ConeAdd.coneAdd w ((Fintype.card ι : ℝ≥0) • u)) ≤ ker ((LimitBundleFiltration.fibre (hnFiltration ν (translates φ f u w))) s) := by
  have weights : ∀ v, LeAlong Prod.snd (v.elim w fun _ => u) (translates φ f u w v) :=
    OnePoint.rec (le_self (x := w)).prod_snd fun _ => LeAlong.zero.shear_right (le_self (x := u))
  have fibre : LeAlong Prod.snd ((ConeAdd.coneAdd w ((Fintype.card ι : ℝ≥0) • u))) ((LimitBundleFiltration.fibre (hnFiltration ν (translates φ f u w))) s) := by
    simpa [fibre_hnFiltration_elim_const] using LeAlong.fibre_hnFiltration ν s weights
  exact .map_right fibre
theorem im_le : im ((LimitBundleFiltration.fibre (hnFiltration ν (translates φ f u w))) s) ≤ (Fintype.card ι : ℝ≥0) • f := by
  have weights : ∀ v, LeAlong (·, 0) (translates φ f u w v) (v.elim 0 fun _ => f) :=
    OnePoint.rec (.prod_left .zero_left .zero) fun _ => le_self.shear_left .zero
  have fibre : LeAlong (·, 0) ((LimitBundleFiltration.fibre (hnFiltration ν (translates φ f u w))) s) ((Fintype.card ι : ℝ≥0) • f) := by
    simpa [fibre_hnFiltration_elim_const] using LeAlong.fibre_hnFiltration ν s weights
  exact restrict_leAlong_iff.2 fibre
theorem ker_le_iff_le_im : ker ((LimitBundleFiltration.fibre (hnFiltration ν (translates φ f u w))) s) ≤ (ConeAdd.coneAdd w ((Fintype.card ι : ℝ≥0) • u)) ↔ (Fintype.card ι : ℝ≥0) • f ≤ im ((LimitBundleFiltration.fibre (hnFiltration ν (translates φ f u w))) s) := by
  have mass := calc ⟪ker ((LimitBundleFiltration.fibre (hnFiltration ν (translates φ f u w))) s), 1⟫ + ⟪im ((LimitBundleFiltration.fibre (hnFiltration ν (translates φ f u w))) s), 1⟫
    _ = ⟪((LimitBundleFiltration.fibre (hnFiltration ν (translates φ f u w))) s), 1⟫ := by simpa [kernel_inl] using mass_meetAlong_add_mass_joinAlong ((LimitBundleFiltration.fibre (hnFiltration ν (translates φ f u w))) s) 0 (.inl Γ Δ)
    _ = ⟪(ConeAdd.coneAdd w ((Fintype.card ι : ℝ≥0) • u)), 1⟫ + ⟪(Fintype.card ι : ℝ≥0) • f, 1⟫ := by
      simp [inner_fibre_hnFiltration_one, sum_eq_apply_infty_add_sum, translates,
        inner_coneAdd_one, CatZeroCone.inner_smul_left, add_assoc, add_comm]
  constructor <;> intro le
  · rw [eq_of_le_of_inner_one_le im_le (by linarith [le.inner_one_le])]
    exact le_self
  · rw [← eq_of_le_of_inner_one_le le_ker (by linarith [le.inner_one_le])]
    exact le_self
end Kernel
theorem norm_fibre_hnFiltration_eq {ν : ι ↪ OnePoint (AlgebraicClosure (ZMod p))}
    {x : ι → CenteredFamily G.M.Filtration Γ} {E} (hE : Uniform E) :
    ‖(hnFiltration ν x).fibre s‖ = ‖hnFiltration ν (x · E)‖ := by
  rw [← norm_apply _ E, fibre_hnFiltration_apply _ _ _ hE, norm_fibre_hnFiltration]
variable (ν φ f w) in
def Saturates : Prop := ‖w‖ ^ 2 + ‖(Fintype.card ι : ℝ≥0) • f‖ ^ 2 ≤ ‖hnFiltration ν (translates φ f 0 w)‖ ^ 2
variable (s) in
theorem saturates_iff : Saturates ν φ f w ↔ ‖w‖ ^ 2 + ‖(Fintype.card ι : ℝ≥0) • f‖ ^ 2 ≤ ‖(LimitBundleFiltration.fibre (hnFiltration ν (translates φ f 0 w))) s‖ ^ 2 := by
  rw [norm_fibre_hnFiltration_eq (uniform_uniformVariable _), Saturates,
    hnFiltration_comap ν (isConeEmbedding_apply _)]
theorem saturates_iff_apply {E D} (hED : Uniform (pair E D)) : Saturates ν φ f w ↔
    ‖w‖ ^ 2 + ‖(Fintype.card ι : ℝ≥0) • f‖ ^ 2 ≤ ‖hnFiltration ν (·.elim (w D) fun a => f (E + φ a ∘ D))‖ ^ 2 := by
  rw [saturates_iff ∞, norm_fibre_hnFiltration_eq hED]
  congr! with v
  cases v <;> simp [-comap_apply, translates, prod_pair hED, shear_pair hED]
namespace Saturates
theorem of_leAlong [Nonempty ι] (le : ∀ a, LeAlong (φ a) f w) : Saturates ν φ f ((Fintype.card ι : ℝ≥0) • w) := by
  have balanced : hnFiltration ν (translates φ f 0 ((Fintype.card ι : ℝ≥0) • w)) = .const (((Fintype.card ι : ℝ≥0) • f).prod ((Fintype.card ι : ℝ≥0) • w)) :=
    hnFiltration_eq_const_of_balanced ν fun a => (translates_infty_coneAdd a).trans
      (leAlong_iff_comap_shear_prod_eq.1 ((le a).smul (Fintype.card ι : ℝ≥0)))
  rw [Saturates, balanced, LimitBundleFiltration.norm_const, norm_prod_sq, add_comm]
section Tests
variable [f.IsSelfAbsorbing] [w.IsSelfAbsorbing]
theorem of_le_im (le : (Fintype.card ι : ℝ≥0) • f ≤ ((LimitBundleFiltration.fibre (hnFiltration ν (translates φ f 0 w))) s).im) : Saturates ν φ f w := by
  set y := (LimitBundleFiltration.fibre (hnFiltration ν (translates φ f 0 w))) s
  have parts : ‖ker y‖ ^ 2 + ‖im y‖ ^ 2 = ‖y‖ ^ 2 := by
    simpa [kernel_inl, norm_prod_sq] using norm_meetAlong_sq_add y 0 (.inl Γ Δ)
  have kernel : w ≤ ker y := by simpa using le_ker (u := 0)
  grw [saturates_iff s, norm_sq_le le, norm_sq_le kernel, parts]
theorem of_ker_le (le : ((LimitBundleFiltration.fibre (hnFiltration ν (translates φ f 0 w))) s).ker ≤ w) : Saturates ν φ f w :=
  of_le_im (ker_le_iff_le_im.1 (by simpa))
end Tests
variable (h : Saturates ν φ f w)
include h
theorem fibre_hnFiltration_eq (a : ι) : (LimitBundleFiltration.fibre (hnFiltration ν (translates φ f 0 w))) (ν a) = (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod ((Fintype.card ι : ℝ≥0) • f) w) _ (ModP.CenteredFamily.isBalanced_shear (φ a))) := by
  let H := hnFiltration ν (translates φ f 0 w)
  let m (a) := (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod ((Fintype.card ι : ℝ≥0) • f) w) _ (ModP.CenteredFamily.isBalanced_shear (φ a)))
  have long (a) : ‖m a‖ ^ 2 ≤ ‖H‖ ^ 2 := by
    simpa [m, Saturates, norm_prod_sq, add_comm] using h
  have close : (Fintype.card ι : ℝ≥0) * ‖H‖ ^ 2 + ∑ a : ι, dist ((LimitBundleFiltration.fibre (hnFiltration ν (translates φ f 0 w))) (ν a)) (m a) ^ 2 ≤ ∑ a, ‖m a‖ ^ 2 := by
    simpa only [m, ← translates_infty_coneAdd] using! card_mul_norm_sq_add_sum_dist_sq_le ν _
  grw [long, ← Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)] at close
  simpa using close
theorem dilate (c : ℝ≥0) : Saturates ν φ (f.dilate c) (w.dilate c) := by
  obtain ⟨E, D, hED⟩ := exists_uniform_pair Γ Δ
  let z (v : OnePoint ι) (c) := v.elim (w.dilate c D) fun a => f.dilate c (E + φ a ∘ D)
  have data : ∀ v, IsCenteredPath (z v) :=
    OnePoint.rec (w.isCenteredPath_dilate D) fun _ => f.isCenteredPath_dilate _
  have scaled : ‖hnFiltration ν (z · c)‖ ^ 2 = c ^ 2 * ‖hnFiltration ν (z · 1)‖ ^ 2 := by
    obtain ⟨s, off⟩ := (Set.finite_range ν).exists_notMem
    simpa only [norm_fibre_hnFiltration] using (IsCenteredPath.fibre off data).norm_sq_eq c
  rw [saturates_iff_apply hED] at h ⊢
  calc _ = c ^ 2 * (‖w‖ ^ 2 + ‖(Fintype.card ι : ℝ≥0) • f‖ ^ 2) := by
        simp only [← dilate_smul, ← inner_self, inner_dilate, mul_add]
    _ ≤ c ^ 2 * ‖hnFiltration ν (z · 1)‖ ^ 2 := by
        simpa [z] using mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := scaled.symm
theorem mono_right [Nonempty ι] {ψ : ι → Δ' →+ Γ} {g : Δ' →+ Δ} [f.IsSelfAbsorbing]
    [w'.IsSelfAbsorbing] (le : LeAlong g w w') (χ : Δ' →+ Γ := 0)
    (comm : ∀ a d, φ a (g d) + χ d = ψ a d := by simp) : Saturates ν ψ f w' := by
  obtain ⟨a⟩ := ‹Nonempty ι›
  have first : LeAlong ((AddMonoidHom.id Γ).coprod (φ a)) ((Fintype.card ι : ℝ≥0) • f) ((LimitBundleFiltration.fibre (hnFiltration ν (translates φ f 0 w))) (ν a)) :=
    h.fibre_hnFiltration_eq a ▸ le_self.shear_right .zero
  have larger : LeAlong _ ((LimitBundleFiltration.fibre (hnFiltration ν (translates φ f 0 w))) (ν a)) ((LimitBundleFiltration.fibre (hnFiltration ν (translates ψ f 0 w'))) (ν a)) :=
    fibre_hnFiltration_translates_leAlong (π := .id Γ) le_self .zero_left le comm
  exact of_le_im ((first.trans (larger.trans leAlong_joinAlong_left)).congr (by simp))
theorem ker_leAlong {π : Γ →+ Γ'} {g : Δ →+ Δ'} (left : LeAlong π f' f) (right : LeAlong g w' w)
    (a : ι) (comm : ∀ a d, ψ a (g d) = π (φ a d) := by simp) :
    LeAlong g ((LimitBundleFiltration.fibre (hnFiltration ν (translates ψ f' 0 w'))) (ν a)).ker w := by
  have kernel : ((LimitBundleFiltration.fibre (hnFiltration ν (translates φ f 0 w))) (ν a)).ker = w := by
    rw [h.fibre_hnFiltration_eq]
    exact (map_comp_comap isBalanced_snd (isBalanced_shear _)).trans (map_snd_prod ..)
  rw [← kernel]
  exact .map (fibre_hnFiltration_translates_leAlong (χ := 0) left .zero_left right (by simpa))
    _ _ _ rfl
set_option maxHeartbeats 650000 in
theorem prod [Nonempty ι] {ψ : ι → Δ' →+ Γ} [f.IsSelfAbsorbing] [w.IsSelfAbsorbing]
    [w'.IsSelfAbsorbing] (h' : Saturates ν ψ f w') :
    Saturates ν (fun a => (φ a).coprod (ψ a)) f (w.prod w') := by
  obtain ⟨a⟩ := ‹Nonempty ι›
  let k := ((LimitBundleFiltration.fibre (hnFiltration ν (translates (fun a => (φ a).coprod (ψ a)) f 0 (w.prod w')))) (ν a)).ker
  have left : LeAlong (AddMonoidHom.inl Δ Δ') k w :=
    h.ker_leAlong (ψ := fun a => (φ a).coprod (ψ a)) (π := .id Γ) (g := .inl Δ Δ') le_self (le_self.prod_left .zero) a
  have right : LeAlong (AddMonoidHom.inr Δ Δ') k w' :=
    h'.ker_leAlong (ψ := fun a => (φ a).coprod (ψ a)) (π := .id Γ) (g := .inr Δ Δ') le_self (LeAlong.zero.prod_left le_self) a
  exact of_ker_le (s := ν a) ((left.prod_right right).congr (by simp))
end Saturates
theorem saturates_iff_of_hasFibres {κ : Type} [Fintype κ] {ν' : OnePoint κ ↪ OnePoint (AlgebraicClosure (ZMod p))}
    {j : κ → ι} {ρ : RationalMap (AlgebraicClosure (ZMod p))} {d m : ℕ}
    (cover : ρ.HasFibres ν' ν (OnePoint.map j) (·.elim d fun _ => m)) :
    Saturates ν' (φ ∘ j) ((m : ℝ≥0) • f) ((d : ℝ≥0) • w) ↔ Saturates ν φ f w := by
  have degree : d = ρ.degree := by
    simpa [sum_eq_apply_infty_add_sum] using cover.sum_eq (·.elim 1 0)
  have card : (Fintype.card κ * m : ℝ≥0) = d * (Fintype.card ι : ℝ≥0) :=
    NNReal.eq (by simpa [sum_eq_apply_infty_add_sum, degree] using cover.sum_eq (·.elim 0 1))
  let y := (LimitBundleFiltration.fibre (hnFiltration ν (translates φ f 0 w))) (ρ ∞)
  have fibre : (hnFiltration ν' (translates (φ ∘ j) ((m : ℝ≥0) • f) 0 ((d : ℝ≥0) • w))).fibre ∞ =
      (d : ℝ≥0) • y := by
    rw [degree, ← fibre_hnFiltration_pullback _ _ cover]
    congr! with v
    cases v <;> simp [translates, prod, degree]
  calc _ ↔ ‖(d : ℝ≥0) • w‖ ^ 2 + ‖(d : ℝ≥0) • (Fintype.card ι : ℝ≥0) • f‖ ^ 2 ≤ ‖(d : ℝ≥0) • y‖ ^ 2 := by
        rw [saturates_iff ∞, fibre, smul_smul, card, mul_smul]
    _ ↔ ‖w‖ ^ 2 + ‖(Fintype.card ι : ℝ≥0) • f‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        simp only [CatZeroCone.norm_smul (d : ℝ≥0), mul_pow, ← mul_add]
        exact mul_le_mul_iff_right₀ (by positivity [ρ.degree_pos.trans_eq degree.symm])
    _ ↔ _ := (saturates_iff (ρ ∞)).symm
theorem Saturates.fibre_hnFiltration {φ : ZMod p × ZMod p → Δ →+ Γ}
    {n : OnePoint (ZMod p) → CenteredFamily G.M.Filtration Δ}
    (h : ∀ s b, Saturates (primeFieldPoint p) (φ ∘ linearFormThrough s b) f (n s)) :
    Saturates (artinSchreierPoint p) φ f ((hnFiltration (primeFieldPoint p) n).fibre (artinSchreierRoot p)) := by
  obtain ⟨E, D, hED⟩ := exists_uniform_pair Γ Δ
  let z : Plane.Line (ZMod p) → _ := Sum.elim (n · D) fun v => f (E + φ v ∘ D)
  let T (Q : Plane.Point (ZMod p)) := ‖hnFiltration (primeFieldPoint p) (z ∘ Q.through)‖ ^ 2
  let H := hnFiltration (artinSchreierPoint p)
    (·.elim ((hnFiltration (primeFieldPoint p) (z ∘ .inl)).fibre (artinSchreierRoot p)) (z ∘ .inr))
  suffices T ∞ + p ^ 4 * ‖f‖ ^ 2 ≤ ‖H‖ ^ 2 by
    rw [saturates_iff_apply hED, norm_fibre_hnFiltration_eq hED.snd,
      fibre_hnFiltration_apply _ _ _ hED.snd]
    simpa [card_eq, CatZeroCone.norm_smul, mul_pow, ← sq, ← pow_mul] using! this
  have long (s b) : ‖n s‖ ^ 2 + p ^ 2 * ‖f‖ ^ 2 ≤ T (.some (s, b)) := by
    have pencil (a) : z (Plane.Point.through (.some (s, b)) a) =
        a.elim (n s D) fun a => f (E + φ (linearFormThrough s b a) ∘ D) := by
      cases a <;> rfl
    simpa [saturates_iff_apply hED, T, pencil, comp_def, CatZeroCone.norm_smul, mul_pow]
      using! h s b
  have points : T ∞ + p * ∑ s, ‖n s‖ ^ 2 + (p + 1) * p * (p ^ 2 * ‖f‖ ^ 2) ≤ ∑ Q, T Q := by
    grw [sum_eq_apply_infty_add_sum T, Fintype.sum_prod_type, ← long]
    simp [card_eq, Finset.sum_add_distrib, ← Finset.mul_sum, add_assoc, mul_assoc]
  have lines : ∑ l, ‖z l‖ ^ 2 = ∑ s, ‖n s‖ ^ 2 + p ^ 2 * ‖f‖ ^ 2 := by simp [z, sq (p : ℝ)]
  have plane : ∑ Q, T Q ≤ ‖H‖ ^ 2 + p * ∑ l, ‖z l‖ ^ 2 := sum_norm_hnFiltration_sq_le z
  linear_combination points + plane + p * lines
end ModP.CenteredFamily
end
end

-- New.ModP.Saturation.Least
section
open Discrete CatZeroCone ParabolicBundle
open scoped NNReal
noncomputable section
namespace ModP.CenteredFamily
open IsSelfAbsorbing
variable {p : ℕ} [Fact p.Prime] {G : GaussianModel (AlgebraicClosure (ZMod p))} {Γ Δ : Type}
  [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] {φ : Δ →+ Γ}
  {f x : CenteredFamily G.M.Filtration Γ} {f' : CenteredFamily G.M.Filtration Δ}
variable (p φ) in
def multiples (a : ZMod p) : Δ →+ Γ := a.val • φ
omit [Fact p.Prime] [Fintype Γ] [Fintype Δ] in
@[simp] theorem multiples_apply (a d) : multiples p φ a d = a.val • φ d := rfl
variable (f x) in
abbrev SaturatesMultiples : Prop := Saturates (OnePoint.primeFieldPoint p) (multiples p (.id Γ)) f x
theorem saturates_smul_self [f.IsSelfAbsorbing] : SaturatesMultiples f ((p : ℝ≥0) • f) := by
  simpa using Saturates.of_leAlong (ν := (OnePoint.primeFieldPoint p)) fun a => (le_self.zsmul a.val).congr (natCast_zsmul · _)
variable (f) in
def leastSaturating : CenteredFamily G.M.Filtration Γ := Classical.epsilon (IsLeast (Set.ofPred fun w => IsSelfAbsorbing w ∧ SaturatesMultiples f w))
variable [f.IsSelfAbsorbing]
theorem isLeast_leastSaturating : IsLeast (Set.ofPred fun w => IsSelfAbsorbing w ∧ SaturatesMultiples f w) f.leastSaturating := by
  obtain ⟨c, self, below, greatest⟩ :=
    exists_isGLB (S := (Set.ofPred fun w => IsSelfAbsorbing w ∧ SaturatesMultiples f w)) ⟨inferInstance, saturates_smul_self⟩ fun _ => And.left
  have saturates : SaturatesMultiples f c :=
    .of_ker_le (greatest fun w mem => mem.2.ker_leAlong le_self (below mem) 0)
  exact Classical.epsilon_spec ⟨c, ⟨self, saturates⟩, below⟩
instance : f.leastSaturating.IsSelfAbsorbing := isLeast_leastSaturating.left.left
theorem saturates_leastSaturating : SaturatesMultiples f f.leastSaturating :=
  isLeast_leastSaturating.left.right
theorem Saturates.leastSaturating_le [hx : x.IsSelfAbsorbing] (h : SaturatesMultiples f x) :
    f.leastSaturating ≤ x :=
  isLeast_leastSaturating.2 ⟨hx, h⟩
theorem leastSaturating_le : f.leastSaturating ≤ (p : ℝ≥0) • f :=
  saturates_smul_self.leastSaturating_le
theorem le_leastSaturating : f ≤ f.leastSaturating := by
  let z := translates (multiples p (.id Γ)) f 0 f.leastSaturating
  let y := (hnFiltration (OnePoint.primeFieldPoint p) z).fibre ((OnePoint.primeFieldPoint p) (.some 0))
  have absorbs (a : ZMod p) : LeAlong (fun (E, D) => E + a.val • D) f y :=
    .fibre_hnFiltration_right (OnePoint.primeFieldPoint p) _ (.some a) (le_self.shear_right .zero)
  have difference : LeAlong Prod.snd f y :=
    ((absorbs 1).sub (absorbs 0)).congr (by simp [ZMod.val_one])
  have le_ker : f ≤ y.ker := .map_right difference
  exact le_trans le_ker (saturates_leastSaturating.ker_leAlong le_self le_self 0)
theorem LeAlong.leastSaturating [f'.IsSelfAbsorbing] (le : LeAlong φ f f') :
    LeAlong φ f.leastSaturating f'.leastSaturating := by
  let m := f.leastSaturating.meetAlong f'.leastSaturating φ
  have right : LeAlong φ m f'.leastSaturating := meet_le_right
  have saturates : SaturatesMultiples f m :=
    .of_ker_le <| leAlong_meetAlong
      (saturates_leastSaturating.ker_leAlong le_self meet_le_left 0)
      (saturates_leastSaturating.ker_leAlong le right 0)
  exact .of_le_left saturates.leastSaturating_le right
theorem leastSaturating_pow_smul (k : ℕ) :
    ((p : ℝ≥0) ^ k • f).leastSaturating = (p : ℝ≥0) ^ k • f.leastSaturating := by
  rw [← Nat.cast_pow]
  set q : ℝ≥0 := ↑(p ^ k)
  set u := (q • f).leastSaturating
  have ne : q ≠ 0 := NeZero.ne _
  have frobenius {w} : SaturatesMultiples (q • f) (q • w) ↔ SaturatesMultiples f w := by
    refine saturates_iff_of_hasFibres (φ := multiples p (.id Γ)) (j := id) (ρ := .pow _ (p ^ k)) ?_
    convert RationalMap.hasFibres_pow_char (OnePoint.map_pow_primeFieldPoint (p := p) k) with v
    · exact OnePoint.map_id
    · cases v <;> simp
  have le : u ≤ q • f.leastSaturating :=
    (frobenius.2 saturates_leastSaturating).leastSaturating_le
  have down : SaturatesMultiples f (q⁻¹ • u) :=
    frobenius.1 (by simp [u, ne, saturates_leastSaturating])
  have ge : q • f.leastSaturating ≤ u := by
    simpa [ne] using! down.leastSaturating_le.smul q
  exact eq_of_le_of_ge le ge
instance (c : ℝ≥0) : (f.dilate c).IsSelfAbsorbing :=
  ⟨le_self.dilate c, (exists_le (x := f)).elim fun ϱ le =>
    ⟨ϱ * c, by simpa only [dilate_smul, dilate_one, mul_smul] using! le.dilate c⟩⟩
theorem dilate_leastSaturating_le {c : ℝ≥0} (ne : c ≠ 0) :
    f.leastSaturating.dilate c ≤ (f.dilate c).leastSaturating := by
  set u := (f.dilate c).leastSaturating
  have back : SaturatesMultiples f (u.dilate c⁻¹) := by
    simpa [dilate_dilate, ne] using (saturates_leastSaturating (f := f.dilate c)).dilate c⁻¹
  simpa [dilate_dilate, ne] using! back.leastSaturating_le.dilate c
end ModP.CenteredFamily
end
end

-- New.Model.Gaussian.ProductFormula.MeanSlope
section
open Matrix Filter Topology Discrete PartitionProfile ValuedModule
noncomputable section
namespace Gaussian.RankFamily
open GaussianRank
variable {K O : Type} [Field K] [CommRing O] (N : RankFamily K → GaussianRank O)
  {μ : (RankFamily K → ℝ) →ₗ[ℝ] ℝ}
theorem tendsto_of_forall_rank {α} {l : Filter α} {f : GaussianRank K → NNReal → α}
    (h : ∀ N, Tendsto (f N) (𝓝[>] 0) l) :
    Tendsto (fun i => f i.rank i.scale) (smallScaleFilter K) l :=
  (Tendsto.curry (.of_forall h)).comp tendsto_comap
theorem tendsto_scale : Tendsto scale (smallScaleFilter K) (𝓝[>] 0) :=
  tendsto_of_forall_rank fun _ => tendsto_id
theorem eventually_scale_mem_Ioc : ∀ᶠ i in smallScaleFilter K, i.scale ∈ Set.Ioc 0 1 :=
  tendsto_scale.eventually (Ioc_mem_nhdsGT one_pos)
theorem boundedAtFilter_dilationSlope ⦃ρ κ : Type⦄ [Fintype ρ] [Fintype κ] ⦃v : Matrix ρ κ O⦄
    (hv : v.mulVec.Surjective) (p) :
    (smallScaleFilter K).BoundedAtFilter fun i => (N i).dilationSlope i.scale v p := by
  obtain ⟨g, a, rfl⟩ := exists_frames p
  exact (eventually_scale_mem_Ioc.mono fun i => (N i).dilationSlope_mem_Icc g a hv).boundedAtFilter
variable (hμ : (smallScaleFilter K).IsGeneralizedLimit μ)
  (invariant : ∀ a f, (smallScaleFilter K).BoundedAtFilter f → μ (f ∘ rotate a) = μ f)
def meanDilationSlope (rotates : ∀ a i, N (rotate a i) = (N i).rotate a) : ConvexLogVolume O where
  vol _ _ _ _ v p := μ fun i => (N i).dilationSlope i.scale v p
  mul_mul_le L v θ p p' respects card_eq hv hLvθ :=
    hμ.mono (boundedAtFilter_dilationSlope N hLvθ _) (boundedAtFilter_dilationSlope N hv _)
      (.of_forall fun i => ((N i).dilationSlope _).mul_mul_le L θ respects card_eq hv hLvθ); add_le u v' p p' hv hv' :=
    have bounded := boundedAtFilter_dilationSlope N
    (map_add ..).ge.trans <| hμ.mono ((bounded hv _).add (bounded hv' _))
      (bounded (mulVec_surjective_fromBlocks_zero₂₁ hv hv') _)
      (.of_forall fun i => ((N i).dilationSlope _).add_le u p p' hv hv')
  fromBlocks_eq p p' := by simp [LogVolume.fromBlocks_eq, ← map_add, Pi.add_def]
  one p := by
    obtain ⟨g, a, rfl⟩ := exists_frames p
    have small : Tendsto (·.scale : RankFamily K → ℝ) (smallScaleFilter K) (𝓝[>] 0) :=
      .comp (NNReal.map_coe_nhdsGT 0).le tendsto_scale
    exact hμ.apply_eq_of_tendsto <| ((tendsto_slope_sum_laplace a).comp small).congr fun i => by
      simp [dilationSlope, ← frames_smul, rank_zero_one, NNReal.smul_def]
  invariant g _ _ _ _ v hv := by
    let r (p) (i : RankFamily K) := (N i).dilationSlope i.scale v p
    have renamed (g : LocalPerm) (p) : μ (r (g • p)) = μ (r p) :=
      congrArg μ (funext fun i => (N i).dilationSlope_localPerm_smul ..)
    refine g.induction_on (P := fun g => ∀ p, μ (r (g • p)) = μ (r p)) renamed (fun a p => ?_) fun _ g' left right p =>
      (left (g' • p)).trans (right p)
    have slopes : r (Symmetry.rotation a • p) = r p ∘ rotate a := by
      ext i
      simp only [r, Function.comp, rotates, dilationSlope_rotate]
      rfl
    exact (congrArg μ slopes).trans (invariant _ _ (boundedAtFilter_dilationSlope N hv p))
  convexOn hv g := hμ.convexOn (fun _ => boundedAtFilter_dilationSlope N hv _)
    fun i => (N i).convexOn_dilationSlope _ _ g
def gaussianMeanSlope : GaussianLogVolume K :=
  have bounded := boundedAtFilter_dilationSlope rank (bordered_mulVec_surjective 1)
  { meanDilationSlope rank hμ invariant fun _ _ => rfl with
    homogeneous hv c pos p := by
      refine .trans ?_ (map_smul μ (c : ℝ) _)
      refine sub_eq_zero.1 ((map_sub ..).symm.trans ?_)
      exact hμ.apply_eq_of_tendsto
        (tendsto_of_forall_rank (·.tendsto_dilationSlope_smul_sub p hv pos))
    pairLogVolume_zero_le g a := by
      refine (hμ.mono (bounded _) (const_boundedAtFilter ..) ?_).trans_eq (hμ.map_const _)
      filter_upwards [eventually_scale_mem_Ioc] with i hi
      simpa using! i.rank.pairLogVolume_le g a 0 hi
    le_pairLogVolume_sub g ξ variance := by
      refine (hμ.le_apply ((bounded _).sub (bounded _)) ?_).trans_eq (map_sub ..)
      exact eventually_scale_mem_Ioc.mono fun i => i.rank.le_pairLogVolume_sub g variance }
end Gaussian.RankFamily
end
end
