import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M028
import Conjectures.Erdos.MerelAllDimensions.M040
import Conjectures.Erdos.MerelAllDimensions.M049

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.Model.Adelic.Defs
section
open NumberField IsDedekindDomain ValuedModule RankModule Discrete
noncomputable section
variable (K : Type) [Field K] [NumberField K]
structure AdelicModel extends GaussianModel K where
  dense ι [Fintype ι] : Dense {A : M.Sub ι | IsDefinableFrom toGaussianModel.steps A}
  dist_truncate_sq_le x (r : NNReal) : dist (filtration x) ((filtration x).truncate r) ^ 2 ≤
    Real.exp (2 ^ 17 * ‖filtration x‖ ^ 2 + 5 - r)
  lattices : GlobalLattices toGaussianModel
  lattice_step_mem_uIcc : ∀ 𝔭 ξ η a b,
    letI V ζ c := (lattices 𝔭).lattice ((filtration (.ofCoeffs ζ)).step c) 1
    V (ξ + η) (a + b) ∈ Set.uIcc (V ξ a) (V η b)
  η : toGaussianModel.Definable → ℝ
  η_add : ∀ A B, η (A.directSum B) = η A + η B
  η_infKer_add_le : ∀ (A : toGaussianModel.Definable) {κ} [Fintype κ] (p : Matrix κ A.ι (𝓞 K)) s n,
    η (A.infKer p) + lattices.index s n p A.sub ≤ η A + p.hadamardSize
  η_smul : ∀ (g : LocalPerm) A, η (g • A) = η A
end
end

-- New.Model.Adelic.Degree.SlopeInequality
section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix PlaceModule MetricLattice Filter
  Topology Discrete
open Tensor (mass mass_nonneg)
open scoped House
noncomputable section
namespace AdelicModel
variable {K : Type} [Field K] [NumberField K] (𝒜 : AdelicModel K) {ι κ : Type} [Fintype ι]
  [Fintype κ] {s : Finset (HeightOneSpectrum (𝓞 K))}
theorem truncatedIndex_le (A : 𝒜.Definable) (p : Matrix κ A.ι (𝓞 K)) (𝔮 n) :
    (𝒜.lattices 𝔮).truncatedIndex p A.sub n ≤
      (𝒜.η A + p.hadamardSize - 𝒜.η (A.infKer p)) / 𝔮.normalizedLogNorm := by
  rw [le_div_iff₀' 𝔮.normalizedLogNorm_pos, le_sub_iff_add_le']
  simpa [GlobalLattices.index] using 𝒜.η_infKer_add_le A p {𝔮} n
structure Presentation (S : 𝒜.M.Sub ι) where
  A : 𝒜.Definable
  p : Matrix ι A.ι (𝓞 K)
  q : ℕ+
  map_eq : A.sub.map (p.mapAlgebraMap K) = S
namespace Presentation
variable {𝒜} {S : 𝒜.M.Sub ι} {U : 𝒜.M.Sub κ} (P : 𝒜.Presentation S) (t : Matrix κ ι (𝓞 K))
  (Q : 𝒜.Presentation U)
abbrev kernel : 𝒜.Definable := P.A.infKer P.p
def index : ℝ := ∑' 𝔮, 𝔮.normalizedLogNorm * (𝒜.lattices 𝔮).index P.p P.A.sub
def deg : ℝ := 𝒜.η P.kernel + P.index - 𝒜.η P.A - Real.log P.q * dim S
theorem hasFiniteIndex (𝔮) : (𝒜.lattices 𝔮).HasFiniteIndex P.p P.A.sub :=
  ⟨_, Set.forall_mem_range.2 (𝒜.truncatedIndex_le P.A P.p 𝔮)⟩
theorem mul_index_nonneg (𝔮) : 0 ≤ 𝔮.normalizedLogNorm * (𝒜.lattices 𝔮).index P.p P.A.sub :=
  mul_nonneg 𝔮.normalizedLogNorm_pos.le
    (Real.iSup_nonneg ((𝒜.lattices 𝔮).truncatedIndex_nonneg _ _))
theorem sum_mul_index_le (s : Finset _) :
    ∑ 𝔮 ∈ s, 𝔮.normalizedLogNorm * (𝒜.lattices 𝔮).index P.p P.A.sub ≤
      𝒜.η P.A + P.p.hadamardSize - 𝒜.η P.kernel :=
  le_of_tendsto' (tendsto_finsetSum s fun 𝔮 _ => (tendsto_atTop_ciSup
    ((𝒜.lattices 𝔮).truncatedIndex_mono ..) (P.hasFiniteIndex 𝔮)).const_mul _) fun n =>
      le_sub_iff_add_le'.2 (𝒜.η_infKer_add_le _ P.p s n)
theorem hasSum_index :
    HasSum (fun 𝔮 => 𝔮.normalizedLogNorm * (𝒜.lattices 𝔮).index P.p P.A.sub) P.index :=
  (summable_of_sum_le P.mul_index_nonneg P.sum_mul_index_le).hasSum
open Classical in
theorem hasSum_pair_indicator_add_index (x : _ → 𝒜.M.Filtration) :
    HasSum (fun 𝔮 => 𝔮.normalizedLogNorm *
      ((𝒜.lattices 𝔮).pairing.pair (.indicator (P.A.sub.map (P.p.mapAlgebraMap K)))
        (Filtration.pow (s.piecewise x 0 𝔮) ι) + (𝒜.lattices 𝔮).index P.p P.A.sub))
      (𝒜.lattices.pair s (.indicator S) x + P.index) := by
  have same : 𝒜.lattices.pair s (.indicator S) x =
      𝒜.lattices.pair s (.indicator S) (s.piecewise x 0) :=
    Finset.sum_congr rfl fun 𝔮 mem => by simp [mem]
  simp only [mul_add, map_eq, same]
  refine (hasSum_sum_of_ne_finset_zero fun 𝔮 notMem => ?_).add P.hasSum_index
  simp [notMem, Filtration.pi_zero, CatZeroCone.BusemannPairing.zero_right]
theorem deg_le : P.deg ≤ P.p.hadamardSize - Real.log P.q * dim S := by
  have index_le := hasSum_le_of_sum_le P.hasSum_index P.sum_mul_index_le
  unfold deg
  linarith
theorem deg_eq_zero (eq : S = ⊥) : P.deg = 0 := by
  have image : P.A.sub.map (P.p.mapAlgebraMap K) = ⊥ := P.map_eq.trans eq
  have kernel_eq : P.A.sub.infKer (P.p.mapAlgebraMap K) = P.A.sub :=
    Sub.infComap_eq_left (Sub.map_le_iff_mem_hom.1 image.le)
  have truncated (𝔮 n) : (𝒜.lattices 𝔮).truncatedIndex P.p P.A.sub n = 0 := by
    refine le_antisymm ?_ (IntegralStructure.truncatedIndex_nonneg ..)
    rw [IntegralStructure.truncatedIndex, image, IntegralStructure.lattice_bot]
    exact sub_nonpos.2 (val_mono (Sub.right_le_mapSup ..))
  have index_eq : P.index = 0 := by simp [index, IntegralStructure.index, truncated]
  simp [deg, kernel, GaussianModel.Definable.infKer, kernel_eq, index_eq, eq, dim_bot]
abbrev mapSup : 𝒜.Presentation (S.mapSup (t.mapAlgebraMap K) U) where
  A := P.A.directSum Q.A
  p := (t * P.p).fromCols Q.p
  q := Q.q
  map_eq := by simp [fromCols_map, Sub.map_directSum_mul_fromCols, map_eq]
abbrev infComap : 𝒜.Presentation (S.infComap (t.mapAlgebraMap K) U) where
  A := (P.mapSup t Q).kernel
  p := P.p.fromCols 0
  q := P.q
  map_eq := by simp [kernel, fromCols_map, Sub.map_infKer_directSum, map_eq]
theorem kernel_infComap : (P.infComap t Q).kernel = P.kernel.directSum Q.kernel := by
  refine GaussianModel.Definable.mk_congr (Sub.ext fun x => ?_)
  by_cases zero : (P.p.mapAlgebraMap K).onTuples (x ∘ .inl) = 0 <;>
    simp [fromCols_map, onTuples_fromCols, onTuples_mul, zero, and_assoc]
variable {t} in
theorem deg_add_deg_le {x z : _ → _}
    (maps : ∀ 𝔭 ∈ s, t ∈ (𝒜.lattices 𝔭).reesHom S (x 𝔭) (z 𝔭)) :
    letI j {ι} [Fintype ι] {S : 𝒜.M.Sub ι} (y) (R : 𝒜.Presentation S) :=
      R.deg + 𝒜.lattices.pair s (.indicator S) y
    j x P + j z Q ≤ j x (P.infComap t Q) + j z (P.mapSup t Q) +
      (Real.log Q.q - Real.log P.q) * (dim (S.mapSup (t.mapAlgebraMap K) U) - dim U) := by
  classical
  set Z := P.infComap t Q
  set V := P.mapSup t Q
  have everywhere (𝔮) : t ∈ (𝒜.lattices 𝔮).reesHom S (s.piecewise x 0 𝔮) (s.piecewise z 0 𝔮) := by
    by_cases mem : 𝔮 ∈ s <;> simp [mem, maps, (𝒜.lattices 𝔮).mem_reesHom_self]
  let i {ι} [Fintype ι] {S : 𝒜.M.Sub ι} (y) (R : 𝒜.Presentation S) :=
    𝒜.lattices.pair s (.indicator S) y + R.index
  have indices : i x P + i z Q ≤ i x Z + i z V := by
    refine hasSum_le (fun 𝔮 => ?_)
      ((P.hasSum_pair_indicator_add_index x).add (Q.hasSum_pair_indicator_add_index z))
      ((Z.hasSum_pair_indicator_add_index x).add (V.hasSum_pair_indicator_add_index z))
    rw [← mul_add, ← mul_add, mul_le_mul_iff_right₀ 𝔮.normalizedLogNorm_pos]
    exact (𝒜.lattices 𝔮).pair_indicator_add_index_le (by simp only [map_eq, everywhere])
      (P.hasFiniteIndex 𝔮) (Q.hasFiniteIndex 𝔮) (Z.hasFiniteIndex 𝔮) (V.hasFiniteIndex 𝔮)
  have source : 𝒜.η V.A = 𝒜.η P.A + 𝒜.η Q.A := 𝒜.η_add P.A Q.A
  have target : 𝒜.η Z.kernel = 𝒜.η P.kernel + 𝒜.η Q.kernel := by rw [kernel_infComap, 𝒜.η_add]
  simp only [deg, source, target, i] at indices ⊢
  linear_combination indices + Real.log P.q * val_mapSup_add_val_infComap S (t.mapAlgebraMap K) U
theorem deg_add_deg_le_smul {m : ℕ+} (hq : Q.q = P.q * m) :
    P.deg + Q.deg ≤ (P.infComap ((m : 𝓞 K) • t) Q).deg + (P.mapSup ((m : 𝓞 K) • t) Q).deg := by
  let e := divisor (m : 𝓞 K)
  have orders : ∑ 𝔭 ∈ e.support, 𝔭.normalizedLogNorm * e 𝔭 = Real.log Q.q - Real.log P.q := by
    simp [e, ← normalizedLogAbsNorm_eq_sum_of_subset, hq, Real.log_mul]
  have divisible (𝔭) (_ : 𝔭 ∈ e.support) :
      (m : 𝓞 K) • t ∈ (𝒜.lattices 𝔭).reesHom S 0 (.shift 0 (-e 𝔭)) := by
    simpa using (𝒜.lattices 𝔭).pow_smul_mem_reesHom (𝒜.lattices 𝔭).mem_reesHom_self m 1
  have unchanged {ι} [Fintype ι] (Y : 𝒜.M.Sub ι) :
      𝒜.lattices.pair e.support (.indicator Y) (fun _ => 0) = 0 := by
    simp [GlobalLattices.pair, Filtration.pi_zero,
      CatZeroCone.BusemannPairing.zero_right]
  have law := P.deg_add_deg_le Q divisible
  simp only [GlobalLattices.pair_indicator_shift_neg, orders, unchanged] at law
  linarith
def FitsIn (l : ι → ℝ) : Prop := ∀ j, mass (P.p j) ≤ P.q * (l j).exp
variable {P} {l : ι → ℝ}
theorem FitsIn.exists_expand (fits : P.FitsIn l) (k : ℕ+) :
    ∃ Q : 𝒜.Presentation S, Q.FitsIn l ∧ Q.q = P.q * k ∧ P.deg ≤ Q.deg := by
  classical
  let O : 𝒜.Presentation (⊥ : 𝒜.M.Sub ι) := ⟨.zero, 0, P.q * k, Sub.map_bot _⟩
  let t := (k : 𝓞 K) • (1 : Matrix ι ι (𝓞 K))
  let V := P.mapSup t O
  have law : P.deg + O.deg ≤ (P.infComap t O).deg + V.deg := P.deg_add_deg_le_smul 1 O rfl
  have zero : S.infComap (t.mapAlgebraMap K) ⊥ = ⊥ := by
    simp [t, Matrix.map_smul', Sub.infComap_smul_of_isUnit]
  have same : S.mapSup (t.mapAlgebraMap K) ⊥ = S := by
    simp [t, Matrix.map_smul', Sub.mapSup_smul_of_isUnit]
  rw [O.deg_eq_zero rfl, deg_eq_zero _ zero, add_zero, zero_add] at law
  have rows (j) : mass (V.p j) ≤ V.q * (l j).exp := calc
    mass (V.p j) = k * mass (P.p j) := by simp [V, O, t]
    _ ≤ k * (P.q * (l j).exp) := by grw [fits j]
    _ = V.q * (l j).exp := by simp [V, O, field]
  exact ⟨{ V with map_eq := V.map_eq.trans same }, rows, rfl,
    by simpa only [deg, index, same] using law⟩
variable (𝒜) in
abbrev self [DecidableEq ι] (hS : IsDefinableFrom 𝒜.steps S) (q : ℕ+) : 𝒜.Presentation S :=
  ⟨⟨S, hS⟩, 1, q, by simp⟩
open Classical in
theorem FitsIn.deg_le (fits : P.FitsIn l) :
    P.deg ≤ ∑ j, (Real.log 2 + Real.log (2 + (l j).exp)) - (self (ι := ι) 𝒜 .top 1).deg := by
  set T : 𝒜.Presentation (⊤ : 𝒜.M.Sub ι) := self 𝒜 .top 1
  let t := (P.q : 𝓞 K) • (1 : Matrix ι ι (𝓞 K))
  let Z := T.infComap t P
  let V := T.mapSup t P
  have law : T.deg + P.deg ≤ Z.deg + V.deg := T.deg_add_deg_le_smul 1 P (one_mul _).symm
  have whole : Sub.mapSup ⊤ (t.mapAlgebraMap K) S = ⊤ := by
    simp [t, Matrix.map_smul', Sub.mapSup_smul_of_isUnit]
  have rows (j) : mass (V.p j) = P.q + mass (P.p j) := by simp [V, T, t]
  have meet : Z.deg ≤ ∑ _ : ι, Real.log 2 := by
    simpa [Z, T, hadamardSize, one_add_one_eq_two] using Z.deg_le
  have join := calc V.deg
    _ ≤ ∑ j, (Real.log (P.q + mass (P.p j) + 1) - Real.log P.q) := by
        simpa [hadamardSize, rows, whole, mul_comm] using V.deg_le
    _ ≤ ∑ j, Real.log (2 + (l j).exp) := Finset.sum_le_sum fun j _ => by
        have one_le : (1 : ℝ) ≤ P.q := Nat.one_le_cast.2 P.q.pos
        have nonneg : 0 ≤ mass (P.p j) := mass_nonneg
        rw [sub_le_iff_le_add, ← Real.log_mul (by positivity) (by positivity)]
        exact Real.log_le_log (by positivity) (by linarith [fits j])
  rw [Finset.sum_add_distrib]
  linarith
end Presentation
open Presentation
variable {l : ι → ℝ} {S : 𝒜.M.Sub ι}
variable (l S) in
def boxDeg : ℝ := ⨆ P : {P : 𝒜.Presentation S // P.FitsIn l}, P.1.deg
variable {𝒜}
theorem Presentation.FitsIn.le_boxDeg {P : 𝒜.Presentation S} (fits : P.FitsIn l) :
    P.deg ≤ 𝒜.boxDeg l S :=
  le_ciSup (f := fun P : {P // FitsIn P l} => P.1.deg) ⟨_, Set.forall_mem_range.2 (·.2.deg_le)⟩
    ⟨P, fits⟩
theorem nonempty_fitsIn (hS : IsDefinableFrom 𝒜.steps S) (l : ι → ℝ) :
    Nonempty {P : 𝒜.Presentation S // P.FitsIn l} := by
  classical
  obtain ⟨q, large⟩ := Finite.exists_le fun j => ⌈(l j).exp⁻¹⌉₊
  refine ⟨self 𝒜 hS q.succPNat, fun j => ?_⟩
  rw [mass_one, ← inv_le_iff_one_le_mul₀ (l j).exp_pos]
  exact Nat.ceil_le.1 ((large j).trans q.le_succ)
theorem boxDeg_const (hS : IsDefinableFrom 𝒜.steps S) (c : ℝ) :
    𝒜.boxDeg (fun _ => c) S = 𝒜.boxDeg 0 S + c * dim S := by
  suffices le : ∀ a c, 𝒜.boxDeg (fun _ => a + c) S ≤ 𝒜.boxDeg (fun _ => a) S + c * dim S from
    le_antisymm (by simpa using! le 0 c) (by simpa using! le c (-c))
  intro a c
  have nonempty := nonempty_fitsIn hS fun _ => a + c
  refine ciSup_le fun ⟨P, fits⟩ => ?_
  let m (k : ℕ+) : ℕ+ := ⟨⌈c.exp * k⌉₊, by positivity⟩
  have ratio : Tendsto (fun k => Real.log (m k / k)) atTop (𝓝 c) := by
    simpa using! ((tendsto_nat_ceil_mul_div_atTop c.exp_pos.le).comp
      (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)).log c.exp_ne_zero
  refine ge_of_tendsto' ((ratio.mul_const _).const_add _) fun k => ?_
  obtain ⟨Q, fits, hq, le⟩ := fits.exists_expand k
  let R : 𝒜.Presentation S := { Q with q := P.q * m k }
  have smaller : R.FitsIn fun _ => a := fun j => calc mass (Q.p j)
    _ ≤ P.q * (c.exp * k) * a.exp := (fits j).trans_eq (by simp [hq, Real.exp_add, field])
    _ ≤ ↑(P.q * m k) * a.exp := by
        push_cast
        gcongr
        exact Nat.le_ceil _
  have scaled : Q.deg = R.deg + Real.log (m k / k) * dim S := by
    simp [deg, R, hq, index, Real.log_mul, Real.log_div]
    ring
  linarith [smaller.le_boxDeg]
variable (𝒜)
@[simp] theorem boxDeg_bot : 𝒜.boxDeg l ⊥ = 0 := by simp [boxDeg, deg_eq_zero]
theorem bddAbove_boxDeg : BddAbove (Set.range (𝒜.boxDeg l)) :=
  ⟨max _ 0, Set.forall_mem_range.2 fun _ =>
    Real.iSup_le (le_max_of_le_left ·.2.deg_le) (le_max_right ..)⟩
theorem boxDeg_action (g : LocalPerm) : 𝒜.boxDeg l (g • S) = 𝒜.boxDeg l S := by
  let D (S) := Set.range fun P : {P : 𝒜.Presentation S // P.FitsIn l} => P.1.deg
  have subset (g : LocalPerm) (S) : D S ⊆ D (g • S) := by
    rintro _ ⟨⟨P, fits⟩, rfl⟩
    let σ := 𝒜.action (.ofLocalPerm g)
    let Q : 𝒜.Presentation (g • S) :=
      ⟨g • P.A, P.p, P.q, (σ.app_map ..).symm.trans (congrArg _ P.map_eq)⟩
    have kernel_eq : Q.kernel = g • P.kernel := (P.A.smul_infKer g P.p).symm
    have index_eq : Q.index = P.index :=
      tsum_congr fun 𝔮 => congrArg (_ * iSup ·) (𝒜.lattices.truncatedIndex_app 𝔮 _)
    have dim_eq : dim (g • S) = dim S := σ.dim_app _
    exact ⟨⟨Q, fits⟩, by simp only [deg, kernel_eq, index_eq, dim_eq, Q, η_smul]⟩
  have back : D (g • S) ⊆ D S := by simpa using subset g⁻¹ (g • S)
  exact congrArg sSup (back.antisymm (subset g S))
def height (y : 𝒜.M.Filtration) : ℝ := -RealFiltration.lovasz (𝒜.boxDeg 0) y
variable (s) in
def adelicDeg (l : ι → ℝ) (x : HeightOneSpectrum (𝓞 K) → 𝒜.M.Filtration) (S : 𝒜.M.Sub ι) : ℝ :=
  𝒜.boxDeg l S + 𝒜.lattices.pair s (.indicator S) x
@[simp] theorem adelicDeg_bot (x) : 𝒜.adelicDeg s l x ⊥ = 0 := by
  simp [adelicDeg, GlobalLattices.pair]
theorem slope_inequality {U} (hS : IsDefinableFrom 𝒜.steps S) (hU : IsDefinableFrom 𝒜.steps U)
    {u v : κ → ℝ} {t : Matrix κ ι (𝓞 K)}
    (radii : ∀ j, ∑ i, house (t j i : K) * (l i).exp + (u j).exp ≤ (v j).exp) {x z : _ → _}
    (maps : ∀ 𝔭 ∈ s, t ∈ (𝒜.lattices 𝔭).reesHom S (x 𝔭) (z 𝔭)) :
    𝒜.adelicDeg s l x S + 𝒜.adelicDeg s u z U ≤
      𝒜.adelicDeg s l x (S.infComap (t.mapAlgebraMap K) U) +
        𝒜.adelicDeg s v z (S.mapSup (t.mapAlgebraMap K) U) := by
  have nonempty := nonempty_fitsIn hS l
  have nonempty' := nonempty_fitsIn hU u
  unfold adelicDeg
  rw [add_add_add_comm, ← le_sub_iff_add_le]
  refine ciSup_add_ciSup_le fun ⟨P₀, fitsP₀⟩ ⟨Q₀, fitsQ₀⟩ => ?_
  obtain ⟨P, fitsP, hP, P_le⟩ := fitsP₀.exists_expand Q₀.q
  obtain ⟨Q, fitsQ, hQ, Q_le⟩ := fitsQ₀.exists_expand P₀.q
  have common : Q.q = P.q := by rw [hP, hQ, mul_comm]
  have fitsZ : (P.infComap t Q).FitsIn l := by simpa [FitsIn] using fitsP
  have fitsV : (P.mapSup t Q).FitsIn v := fun j => by
    grw [mass_fromCols, t.mass_mul_le fitsP, fitsQ j, ← radii j]
    simp [common, mul_add, Finset.mul_sum, mul_left_comm]
  have law := P.deg_add_deg_le Q maps
  rw [common] at law
  linarith [fitsZ.le_boxDeg, fitsV.le_boxDeg]
end AdelicModel
end
end

-- New.Model.Adelic.Degree.Existence
section
open NumberField ValuedModule RankModule Matrix Discrete GaussianModel.Definable
noncomputable section
variable {K : Type} [Field K] [NumberField K] {G : GaussianModel K} {L : GlobalLattices G}
  {A : G.Definable}
namespace GlobalLattices
@[local simp] alias auxUp09461 := Sub.ext_iff
@[local simp] alias auxUp09462 := Sum.exists_fun_iff_exists_elim
@[local simp] alias auxUp09463 := Sub.mem_map_selectionMatrix
theorem builds_right {B : G.Definable} : L.Builds (A.directSum B) B 0 :=
  .map Sum.inr (by simpa using fun _ _ => ⟨0, zero_mem _⟩)
theorem exists_builds (A S : G.Definable) : ∃ c, L.Builds A S c := by
  classical
  obtain @⟨κ, _, S, definable⟩ := S
  obtain ⟨w, rfl⟩ : ∃ w : PPFormula (𝓞 K) G.steps κ, w.eval (algebraMap ..) (↑) = S :=
    PPFormula.exists_eval_eq (by rw [G.steps_union_bot_top, Subtype.range_coe]) definable
  let whole (_ : κ) : G.steps := ⟨⊤, G.steps_union_bot_top.le (by simp)⟩
  let Z := (box w.label).infKer w.eqn
  let graph := (Z.directSum (box whole)).infKer (w.out.fromCols (-1))
  have value : w.eval (algebraMap ..) (↑) = graph.sub.map (selectionMatrix K .inr) := by
    simp [graph, Z, whole, PPFormula.eval, Sub.mem_map, fromCols_map, onTuples_fromCols,
      Matrix.map_neg, add_neg_eq_zero]
  have kernel : L.Builds A Z _ := ((Builds.box _).trans builds_right).trans (.infKer _ ∅ 0)
  have both : L.Builds Z graph _ := (Builds.box whole).trans (.infKer _ ∅ 0)
  exact ⟨_, (kernel.trans both).trans (.map Sum.inr value)⟩
local instance : Zero G.Definable := ⟨zero⟩
local instance : Add G.Definable := ⟨directSum⟩
theorem isPriceList_builds (hadamard : ∀ x, L.Builds zero zero x → 0 ≤ x) :
    IsPriceList L.Builds where
  trans := .trans; add_right built E := built.directSum E; add_right_comm _ _ _ := .swap
  zero_add B := ⟨.map _ (zero_directSum_eq_map B), builds_right⟩
  exists_price := exists_builds
  bddBelow := ⟨0, hadamard⟩
theorem exists_invariant_height (hadamard : ∀ x, L.Builds zero zero x → 0 ≤ x) :
    ∃ η : G.Definable → ℝ, (∀ A B x, L.Builds A B x → η B ≤ η A + x) ∧
      (∀ A B, η (A.directSum B) = η A + η B) ∧ ∀ (g : LocalPerm) A, η (g • A) = η A := by
  have translate_mem (g : LocalPerm) φ (hφ : φ ∈ additiveValues L.Builds) :
      φ ∘ (g • ·) ∈ additiveValues L.Builds :=
    comp_mem_additiveValues hφ (zero := mk_congr (Reduction.app_bot _))
      (add := fun _ _ => smul_directSum ..) (keeps := fun _ _ _ built => built.smul g)
  have locallyFinite (s : Finset LocalPerm) :
      ∃ H : Subgroup LocalPerm, Finite H ∧ ∀ g ∈ s, g ∈ H := by
    obtain ⟨I, mem⟩ : ∃ I, ∀ g ∈ s, g.1 ∈ localPermsOn I :=
      (s.eventually_all.2 fun g _ => g.eventually_mem_localPermsOn).exists
    exact ⟨(localPermsOn I).subgroupOf localPerms, inferInstance, mem⟩
  have list := isPriceList_builds hadamard
  obtain ⟨η, ⟨⟨-, price⟩, additive⟩, invariant⟩ :
      ∃ η ∈ additiveValues L.Builds, ∀ g : LocalPerm, η ∘ (g • ·) = η :=
    list.isCompact_additiveValues.exists_forall_comp_smul_eq convex_additiveValues
      list.additiveValues_nonempty translate_mem locallyFinite
  exact ⟨η, price, additive, fun g => congrFun (invariant g)⟩
end GlobalLattices
end
end

-- New.Model.Adelic.LocalPairing
section
open NumberField IsDedekindDomain RankModule ValuedModule PlaceModule CatZeroCone
  RealFiltration
open scoped NNReal
noncomputable section
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  {s : Finset (HeightOneSpectrum (𝓞 K))}
namespace AdelicModel
variable (𝒜 : AdelicModel K)
theorem pair_sub_height {y : 𝒜.M.Filtration} (hy : y.IsFinite) (x) :
    𝒜.lattices.pair s y x - 𝒜.height y = lovasz (𝒜.adelicDeg s 0 x) y := by
  have pair : 𝒜.lattices.pair s y x = lovasz (fun S => 𝒜.lattices.pair s (indicator S) x) y := by
    simp only [GlobalLattices.pair, hy.lovasz_sum, lovasz_const_mul,
      ← FiltrationPairing.eq_lovasz _ hy]
  rw [pair, height, sub_neg_eq_add, add_comm]
  exact (hy.lovasz_add ..).symm
open Finset in
theorem sum_adelicDeg_step {q : 𝒜.M.Filtration} {R a : ℕ} (hq : q.HasIntegerJumps R) (le : R ≤ a)
    (x) (r : ℝ) : letI χ : 𝒜.M.Sub Unit → ℝ := 𝒜.adelicDeg s 0 x
    ∑ j ∈ range (a + R), (χ (q.step (a - j)) + (a - j - 1 / 2) * r * dim (q.step (a - j))) =
      𝒜.lattices.pair s (q.shift R) x - 𝒜.height q + R * 𝒜.boxDeg 0 (⊤ : 𝒜.M.Sub Unit) +
        r / 2 * (‖q‖ ^ 2 - R ^ 2) := by
  have bounds : q ∈ Set.Icc (const (-R)) (const a) := ⟨hq.isBounded.1, (hq.mono le).isBounded.2⟩
  have dimensions : r / 2 * (‖q‖ ^ 2 - R ^ 2) =
      ∑ j ∈ range (a + R), (a - j - 1 / 2) * r * dim (q.step (a - j)) := by
    simpa [norm_sq_eq_sum hq.step_ceil bounds, mul_sum] using! sum_congr rfl fun j _ => by ring!
  have degrees : 𝒜.lattices.pair s q x - 𝒜.height q = ∑ j ∈ range (a + R),
      𝒜.adelicDeg s 0 x (q.step (a - j)) - R * 𝒜.adelicDeg s 0 x (⊤ : 𝒜.M.Sub Unit) :=
    (𝒜.pair_sub_height hq.isFinite x).trans
      (lovasz_eq_sum_of_mem_Icc hq.step_ceil bounds (by simp))
  rw [sum_add_distrib, ← dimensions, GlobalLattices.pair_shift]
  unfold adelicDeg at degrees ⊢
  linear_combination -degrees
theorem slope_inequality_row {S : 𝒜.M.Sub ι} {U : 𝒜.M.Sub Unit}
    (hS : IsDefinableFrom 𝒜.steps S) (hU : IsDefinableFrom 𝒜.steps U)
    {l : ι → ℝ} {r : Matrix Unit ι (𝓞 K)} {b : ℝ}
    (norm_le : ∑ i, house (r () i : K) * (l i).exp ≤ b.exp) {x z : _ → _}
    (maps : ∀ 𝔭 ∈ s, r ∈ (𝒜.lattices 𝔭).reesHom S (x 𝔭) (z 𝔭)) :
    letI V := S.mapSup (r.mapAlgebraMap K) U
    letI Z := S.infComap (r.mapAlgebraMap K) U
    𝒜.adelicDeg s l x S + 𝒜.adelicDeg s 0 z U ≤
      𝒜.adelicDeg s l x Z + 𝒜.adelicDeg s 0 z V + b * (dim V - dim U) + 1 := by
  set V := S.mapSup (r.mapAlgebraMap K) U
  set Z := S.infComap (r.mapAlgebraMap K) U
  have radii : ∑ i, house (r () i : K) * (l i).exp + b.exp ≤ (b + 1).exp := by
    grw [norm_le, Real.exp_add, ← Real.exp_one_gt_two, mul_two]
  have exact : 𝒜.adelicDeg s l x S + 𝒜.adelicDeg s (fun _ => b) z U ≤
      𝒜.adelicDeg s l x Z + 𝒜.adelicDeg s (fun _ => b + 1) z V :=
    𝒜.slope_inequality hS hU (fun _ => radii) maps
  unfold adelicDeg at exact ⊢
  rw [boxDeg_const hU, boxDeg_const (hS.mapSup _ hU)] at exact
  have le_one : dim V ≤ 1 := by simpa [dim_top] using dim_mono (le_top (a := V))
  linear_combination exact + le_one
def pairing (u : 𝓞 K) : FiltrationPairing (𝒜.M.Sub Unit) (normalizedLogAbsNorm (u : K)) :=
  .sum (divisor u).support (fun 𝔭 => (𝒜.lattices 𝔭).pairing.scale (divisor u 𝔭)
    𝔭.normalizedLogNorm_pos.le (mul_one _).symm) (normalizedLogAbsNorm_eq_sum_of_subset subset_rfl)
theorem pair_eq_of_subset {u : 𝓞 K} (subset : (divisor u).support ⊆ s) (y x : 𝒜.M.Filtration) :
    (𝒜.pairing u).pair y x = 𝒜.lattices.pair s y (divisor u · • x) := by
  simp only [GlobalLattices.pair, Filtration.pow_unit]
  exact Finset.sum_subset subset fun 𝔭 _ notMem => mul_eq_zero_of_right _ <| by
    rw [Finsupp.notMem_support_iff.1 notMem, zero_smul, BusemannPairing.zero_right]
end AdelicModel
end
end

-- New.Model.Adelic.Reduction
section
open NumberField IsDedekindDomain ValuedModule RankModule PlaceModule IntegralStructure Discrete
variable {K : Type} [Field K] [NumberField K] (A : AdelicModel K) (v : HeightOneSpectrum (𝓞 K))
theorem LocalLattices.exists_ringHom_comp_eq_algebraMap
    (L : LocalLattices A.toGaussianModel v) :
    ∃ ℓ : _ →+* _ ⧸ (L.place.ballInterval 1).annihilator, ℓ.comp v.toResidue = algebraMap .. := by
  let I := (L.place.ballInterval 1).annihilator
  have above : RingHom.ker v.toResidue ≤ RingHom.ker ((Ideal.Quotient.mk I).comp (algebraMap ..)) :=
    fun c mem => Ideal.Quotient.eq_zero_iff_mem.2
      (L.pow_le_annihilator 1 (by simpa [← v.ker_toResidue]))
  exact RingHom.exists_extension_quotient_ringOfIntegers (.trans (ZMod v.p)) above
namespace AdelicModel
set_option maxHeartbeats 800000 in
noncomputable def fibre : GaussianModel (AlgebraicClosure (ZMod v.p)) where
  M := ((A.lattices v).place.ballInterval 1).rankModule
    (LocalLattices.exists_ringHom_comp_eq_algebraMap A v (A.lattices v)).choose
  action := (quotientAction (A.lattices v).place
    (LocalLattices.exists_ringHom_comp_eq_algebraMap A v (A.lattices v)).choose).comp
    (A.lattices v).placeAction
  filtration x := (A.filtration x).map ((reductionAlong (LocalLattices.toIntegralStructure (A.lattices v)) 1 (Exists.choose_spec (LocalLattices.exists_ringHom_comp_eq_algebraMap A v (A.lattices v))))).subspaceHom
  filtration_smul g x := by
    rw [A.filtration_smul,
      ((reductionAlong (LocalLattices.toIntegralStructure (A.lattices v)) 1 (Exists.choose_spec (LocalLattices.exists_ringHom_comp_eq_algebraMap A v (A.lattices v))))).map_action (isEquivariant_reductionAlong 1 _ ((A.lattices _).isEquivariant g))]
    rfl
  filtration_nnreal_smul c x := by rw [A.filtration_nnreal_smul, RealFiltration.map_smul]
  filtration_ofCoeffs_add ξ η := by
    refine RealFiltration.eq_coneAdd_of_step_mem_uIcc fun a b => ?_
    refine Set.mem_uIcc_of_apply (Subquotient.coe_le_coe
      (𝒲 := (A.lattices v).place.ballInterval 1)
      (ℓ := (LocalLattices.exists_ringHom_comp_eq_algebraMap A v (A.lattices v)).choose)
      (ι := Unit)) ?_
    exact A.lattice_step_mem_uIcc v ξ η a b
  norm_sq_eq := by rw [RealFiltration.norm_map, A.norm_sq_eq]
noncomputable def reductionAt : A.M.Reduction v.toResidue (A.fibre v).M := (reductionAlong (LocalLattices.toIntegralStructure (A.lattices v)) 1 (Exists.choose_spec (LocalLattices.exists_ringHom_comp_eq_algebraMap A v (A.lattices v))))
theorem dist_reductionAt_map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 K)) (S) :
    dist ((A.reductionAt v).app (S.map (t.mapAlgebraMap K)))
      (((A.reductionAt v).app S).map (t.map v.toResidue)) =
        (A.lattices v).truncatedIndex t S 1 := by
  simpa using! (A.lattices v).mul_dist_map_eq_truncatedIndex 1
    (LocalLattices.exists_ringHom_comp_eq_algebraMap A v (A.lattices v)).choose_spec t S
theorem map_filtration (x : PartitionProfile) :
    (A.filtration x).map (A.reductionAt v).subspaceHom = (A.fibre v).filtration x := rfl
theorem map_symmetry_smul (g : PartitionProfile.Symmetry) (y : A.M.Filtration) :
    (g • y).map (A.reductionAt v).subspaceHom = g • y.map (A.reductionAt v).subspaceHom :=
  (A.reductionAt v).map_action (isEquivariant_reductionAlong 1 _ ((A.lattices v).isEquivariant g)) y
end AdelicModel
end

-- New.Model.Adelic.Pencil.Capacity
section
open PowerSeries Finset NumberField IsDedekindDomain ParabolicBundle Matrix ValuedModule RankModule
  RealFiltration
open scoped NNReal House
noncomputable section
variable {K ι κ : Type} [Field K] [NumberField K] [Fintype ι] [Fintype κ] {M : RankModule K}
  {x : K} {e E n : ℕ}
namespace ParabolicBundle
omit [NumberField K] in
theorem IsSaturatedAt.jetRow_map_mulMatrix {Γ : ∀ e, M.Sub (Fin e)} (saturated : IsSaturatedAt Γ x)
    (he : e + 1 + n = E) : let S := (Γ _).map (mulMatrix (localParameter (.some x) ^ n) (e + 1) E)
    (∀ j < n, jetRow (.some x) E j ∈ S.hom ⊥) ∧
      S.mapSup (jetRow (.some x) E n) ⊥ = (Γ (e + 1)).valuesAt x ∧
      S.infComap (jetRow (.some x) E n) ⊥ =
        (Γ e).map (mulMatrix (localParameter (.some x) ^ (n + 1)) e E) := by
  let i := mulMatrix (localParameter (.some x) ^ n) (e + 1) E
  have value : jetRow (.some x) E n * i = jetRow (.some x) (e + 1) 0 := by
    simp [i, jetRow_mul_mulMatrix _ he]
  refine ⟨fun j lt => Sub.map_le_iff_mem_hom.1 ?_, ?_, ?_⟩
  · simp [Sub.map_map, jetRow_mul_mulMatrix _ he, lt.not_ge]
  · rw [← Sub.map, Sub.map_map, value]
  calc _ = ((Γ _).infKer (jetRow (.some x) (e + 1) 0)).map i :=
        value ▸ Sub.infComap_map ..
    _ = (Γ e).map (i * mulMatrix (localParameter (.some x)) e (e + 1)) := by
        rw [infKer_jetRow_zero_eq_map_comap, Sub.map_map, saturated]
    _ = _ := by rw [mulMatrix_mul_mulMatrix (isHomogeneous_localParameter _), pow_succ]
structure IsSmallOnDisc (b : κ → (MvPolynomial (Fin 2) (𝓞 K))) (p : OnePoint K) (r : ℝ≥0) (w : κ → ℝ)
    (g : κ → (𝓞 K)⟦X⟧) : Prop where
  pos : 0 < r
  exists_disc : ∃ (x : Fin 2 → K⟦X⟧) (V : K⟦X⟧), ((localParameter p).aeval x).order = 1 ∧
    constantCoeff (V * (localUnit p).aeval x) ≠ 0 ∧
      ∀ k, (b k).aeval x = V * (g k).map (algebraMap _ K)
  sizeLE k : SizeLE r (g k) (Real.exp (w k))
theorem IsSmallOnDisc.exists_sub_smul_jetRow_mem {b : κ → (MvPolynomial (Fin 2) (𝓞 K))} {p r w g}
    (small : IsSmallOnDisc b p r w g) (hb : ∀ k, IsSection E (b k)) {A : Matrix κ (Fin E) K}
    (right : (coeffMatrix E b).mapAlgebraMap K * A = 1) (lt : n < E)
    {H : Submodule K (Matrix Unit (Fin E) K)} (lower : ∀ i < n, jetRow p E i ∈ H) :
    ∃ τ ≠ (0 : K), (Matrix.of fun (_ : Unit) k => coeff n (g k)).mapAlgebraMap K * A - τ • jetRow p E n ∈ H := by
  obtain ⟨x, V, param, ne, eq⟩ := small.exists_disc
  set l := (localParameter p).aeval x
  set m := (localUnit p).aeval x
  simp only [map_mul, mul_ne_zero_iff] at ne
  let φ (_ : Unit) := coeff n ∘ₗ LinearMap.mulLeft K V⁻¹ ∘ₗ (MvPolynomial.aeval x).toLinearMap
  have row : (Matrix.of fun (_ : Unit) k => coeff n (g k)).mapAlgebraMap K = formRows φ E * (coeffMatrix E b).mapAlgebraMap K := by
    have coeffs : (coeffMatrix E b).mapAlgebraMap K =
        coeffMatrix E fun k => (b k).map (algebraMap _ K) :=
      Matrix.ext (by simp [coeffMatrix, map_jetAt])
    rw [coeffs, formRows_mul_coeffMatrix _ fun k => (hb k).imp fun _ => .imp_right (·.map _)]
    ext
    simp [φ, MvPolynomial.aeval_map_algebraMap, eq, ← mul_assoc, PowerSeries.inv_mul_cancel, ne]
  let τ (j : ℕ) := (V⁻¹ * l ^ j * m ^ (E - 1 - j)).coeff n
  have taylor : formRows φ E = ∑ j : Fin E, τ j • jetRow p E j := by
    simpa [φ, τ, l, mul_assoc] using formRows_eq_sum p (φ ())
  have order (j : ℕ) : (V⁻¹ * l ^ j * m ^ (E - 1 - j)).order = j := by
    simp [order_mul, order_pow, param, order_zero_of_isUnit, isUnit_iff_constantCoeff, ne]
  refine ⟨τ n, (order_eq_nat.1 (order n)).1, ?_⟩
  rw [row, Matrix.mul_assoc, right, Matrix.mul_one, taylor,
    ← sum_erase_add _ _ (mem_univ ⟨n, lt⟩), add_sub_cancel_right]
  refine sum_mem fun j hj => ?_
  obtain lt | gt := (Fin.val_ne_of_ne (ne_of_mem_erase hj)).lt_or_gt
  · exact H.smul_mem _ (lower j lt)
  · simp [τ, (order_eq_nat.1 (order j)).2 n gt]
omit [NumberField K] in
theorem exists_forall_jetRow_eq (ν : ι ↪ OnePoint K) {m : ι → ℕ} (few : ∑ v, m v ≤ E)
    (y : ι → ℕ → Unit → M.Carrier) :
    ∃ x, ∀ v, ∀ j < m v, (jetRow (ν v) E j).onTuples x = y v j := by
  classical
  obtain ⟨g, inverse⟩ := exists_jointJetMatrix_mul_eq_one ν few
  let x := g.onTuples fun c => y c.1 c.2 ()
  have jets : (jointJetMatrix ν m E).onTuples x = fun c => y c.1 c.2 () := by
    rw [← onTuples_mul, inverse, onTuples_one]
  exact ⟨x, fun v j lt => funext fun _ => congrFun jets ⟨v, j, lt⟩⟩
end ParabolicBundle
namespace AdelicModel
variable (𝒜 : AdelicModel K)
theorem sum_sub_le_adelicDeg_top (l : κ → ℝ) (s θ) :
    ∑ k, (𝒜.adelicDeg s 0 θ (⊤ : 𝒜.M.Sub Unit) + l k - 1) ≤ 𝒜.adelicDeg s l θ ⊤ := by
  classical
  let χ (u) := 𝒜.adelicDeg s u θ (⊤ : 𝒜.M.Sub Unit)
  let S (I : Finset κ) : 𝒜.M.Sub κ := .box fun k => if k ∈ I then ⊤ else ⊥
  have mem_S {I y} : y ∈ S I ↔ ∀ j ∉ I, y j = 0 :=
    Sub.mem_box.trans <| forall_congr' fun j => by split_ifs <;> simp [*]
  let σ (I : Finset κ) (k) := if k ∈ I then l k else l k - 1
  let f (I) := 𝒜.adelicDeg s (σ I) θ (S I)
  suffices ∀ I, ∑ k ∈ I, (χ 0 + l k - 1) ≤ f I by simpa [f, S, σ] using this univ
  refine Finset.induction (by simp [f, S]) fun k I hk ih => ?_
  let t := replicateCol Unit ((1 : Matrix κ κ (𝓞 K)) · k)
  have t_apply (x : Unit → 𝒜.M.Carrier) : (t.mapAlgebraMap K).onTuples x = Pi.single k (x ()) := by
    simp [t, funext_iff, onTuples_apply, Matrix.one_apply, Pi.single_apply]
  have image : Sub.mapSup ⊤ (t.mapAlgebraMap K) (S I) = S (insert k I) := by
    apply ValuedModule.Sub.ext
    intro y
    simp only [Sub.mem_mapSup, t_apply, mem_S]
    exact ⟨by aesop, fun _ =>
      ⟨fun _ => y k, by simp, y - Pi.single k (y k), by grind [Pi.sub_apply], by simp⟩⟩
  have preimage : Sub.infComap ⊤ (t.mapAlgebraMap K) (S I) = ⊥ := bot_unique fun x hx =>
    Sub.mem_bot.2 <| funext fun _ => by
      simpa [t_apply] using mem_S.1 (Sub.mem_infComap.1 hx).2 k hk
  have radii (j) :
      ∑ i, house (t j i : K) * (l k - 1).exp + (σ I j).exp ≤ (σ (insert k I) j).exp := by
    obtain rfl | ne := eq_or_ne j k
    · suffices (l j - 1).exp + (l j - 1).exp ≤ (l j).exp by simpa [t, σ, house, hk]
      grw [← mul_two, Real.exp_one_gt_two, ← Real.exp_add, sub_add_cancel]
    · simp [t, σ, house, ne]
  have mem : IsDefinableFrom 𝒜.steps (S I) :=
    .box fun k => iteInduction (fun _ => .top) fun _ => .bot
  have slope : χ (fun _ => l k - 1) + f I ≤ f (insert k I) := by
    simpa only [image, preimage, adelicDeg_bot, zero_add] using
      𝒜.slope_inequality .top mem radii fun i _ => (𝒜.lattices i).mem_reesHom_self
  have line : χ 0 + l k - 1 = χ fun _ => l k - 1 := by
    simp [χ, adelicDeg, boxDeg_const .top]
    ring
  grw [sum_insert hk, line, ih, slope]
variable {b : κ → (MvPolynomial (Fin 2) (𝓞 K))} (hb : ∀ k, IsSection E (b k)) (card : Fintype.card κ = E)
  {A : Matrix κ (Fin E) K} (right : (coeffMatrix E b).mapAlgebraMap K * A = 1) {w : κ → ℝ}
  {s : Finset (HeightOneSpectrum (𝓞 K))} {θ ζ : HeightOneSpectrum (𝓞 K) → 𝒜.M.Filtration}
include hb card right
theorem slope_inequality_jetRow {p g} {r : ℝ≥0} {β : ℝ} (small : IsSmallOnDisc b p r (w · + β) g)
    (lt : n < E) {S U} (hS : IsDefinableFrom 𝒜.steps S) (hU : IsDefinableFrom 𝒜.steps U)
    (lower : ∀ i < n, jetRow p E i ∈ S.hom U)
    (maps : ∀ i ∈ s, (Matrix.of fun (_ : Unit) k => coeff n (g k)) ∈ (𝒜.lattices i).reesHom (S.map A) (θ i) (ζ i)) :
    letI V := S.mapSup (jetRow p E n) U
    (AdelicModel.adelicDeg 𝒜 s (-w · - Real.log E) θ (Sub.map A S)) + 𝒜.adelicDeg s 0 ζ U ≤ (AdelicModel.adelicDeg 𝒜 s (-w · - Real.log E) θ (Sub.map A (S.infComap (jetRow p E n) U))) + 𝒜.adelicDeg s 0 ζ V +
      (β - n * Real.log r) * (dim V - dim U) + 1 := by
  let ℓ := (Matrix.of fun (_ : Unit) k => coeff n (g k)).mapAlgebraMap K
  obtain ⟨τ, ne, multiple⟩ := small.exists_sub_smul_jetRow_mem hb right lt lower
  have image : (S.map A).mapSup ℓ U = S.mapSup (jetRow p E n) U := by
    rw [Sub.mapSup_eq, Sub.map_map, ← Sub.mapSup_eq, Sub.mapSup_eq_of_sub_mem_hom multiple,
      Sub.mapSup_smul_of_isUnit ne.isUnit]
  have preimage : (S.map A).infComap ℓ U = (S.infComap (jetRow p E n) U).map A := by
    rw [Sub.infComap_map, Sub.infComap_eq_of_sub_mem_hom multiple,
      Sub.infComap_smul_of_isUnit ne.isUnit]
  let β' := β - n * Real.log r
  have r_pos : (0 : ℝ) < r := small.pos
  have E_pos : (0 : ℝ) < E := mod_cast n.zero_lt_of_lt lt
  have cauchy (k) : house ((g k).coeff n : K) ≤ Real.exp (w k + β') := by
    rw [← add_sub_assoc, Real.exp_sub, Real.exp_nat_mul, Real.exp_log r_pos,
      le_div_iff₀ (by positivity)]
    exact (small.sizeLE k).coeff_le n
  have norm_le := calc ∑ k, house ((g k).coeff n : K) * Real.exp (-w k - Real.log E)
    _ ≤ ∑ _ : κ, Real.exp β' / E := sum_le_sum fun k _ => by
        grw [cauchy]
        simp [Real.exp_add, Real.exp_sub, Real.exp_neg, Real.exp_log E_pos, field]
    _ = Real.exp β' := by simp [card, field]
  simpa only [image, preimage, ℓ] using
    𝒜.slope_inequality_row (hS.map _) hU (by simpa using norm_le) maps
theorem adelicDeg_top_add_sum_le {ν : ι ↪ OnePoint K} {r : ι → ℝ≥0} {β : ι → ℝ}
    (discs : ∀ v, ∃ g, IsSmallOnDisc b (ν v) (r v) (w · + β v) g) {U : ι → ℕ → 𝒜.M.Sub Unit}
    (hU : ∀ v j, IsDefinableFrom 𝒜.steps (U v j)) (mono : ∀ v, Monotone (U v)) {m : ι → ℕ}
    (few : ∑ v, m v ≤ E) :
    let χ : 𝒜.M.Sub Unit → ℝ := 𝒜.adelicDeg s 0 θ
    let gain (v) (j : ℕ) := χ (U v j) - (β v - j * Real.log (r v)) * (1 - dim (U v j))
    (AdelicModel.adelicDeg 𝒜 s (-w · - Real.log E) θ (Sub.map A (⊤))) + ∑ v, ∑ j ∈ range (m v), gain v j ≤
      (AdelicModel.adelicDeg 𝒜 s (-w · - Real.log E) θ (Sub.map A ((Sub.box fun c => U c.1 c.2).comap (jointJetMatrix ν m E)))) +
        (∑ v, m v :) * (χ ⊤ + 1) := by
  classical
  intro χ gain
  obtain ⟨D, rfl⟩ : ∃ D : Multiset ι, (D.count ·) = m :=
    ⟨∑ v, .replicate (m v) v, by simp [Multiset.count_sum', Multiset.count_replicate]⟩
  let S (D : Multiset ι) := (Sub.box fun c => U c.1 c.2).comap (jointJetMatrix ν (D.count ·) E)
  have mem_S {D x} : x ∈ S D ↔ ∀ v, ∀ j < D.count v, (jetRow (ν v) E j).onTuples x ∈ U v j := by
    simp only [S, Sub.mem_comap, Sub.mem_box, Sigma.forall, Fin.forall_iff]
    rfl
  rw [Multiset.sum_count_eq_card (by simp)]
  change _ ≤ (AdelicModel.adelicDeg 𝒜 s (-w · - Real.log E) θ (Sub.map A (S D))) + _
  induction D using Multiset.induction_on with
  | empty => simp [show S 0 = ⊤ from top_unique fun _ _ => mem_S.2 (by simp)]
  | cons v D ih =>
    let n := D.count v
    let jet := jetRow (ν v) E n
    have orders {u j} : j < (v ::ₘ D).count u ↔ j < D.count u ∨ u = v ∧ j = n := by
      grind [Multiset.count_cons]
    have preimage : (S D).infComap jet (U v n) = S (v ::ₘ D) := by
      simp [Sub.ext_iff, mem_S, orders, or_imp, forall_and, jet]
    have image : (S D).mapSup jet (U v n) = ⊤ := top_unique fun y _ => by
      obtain ⟨x, jets⟩ := exists_forall_jetRow_eq ν few fun u j => if j < D.count u then 0 else y
      have mem : x ∈ S D := mem_S.2 fun u j lt => by simp [jets, orders, lt]
      exact Sub.mem_mapSup.2 ⟨x, mem, 0, zero_mem _, by simp [jet, jets, n]⟩
    have lower (j) (lt : j < n) : jetRow (ν v) E j ∈ (S D).hom (U v n) :=
      Sub.mem_hom.2 fun x hx => mono v lt.le (mem_S.1 hx v j lt)
    have lt : D.card < E := by simpa using few
    obtain ⟨g, small⟩ := discs v
    have slope : (AdelicModel.adelicDeg 𝒜 s (-w · - Real.log E) θ (Sub.map A (S D))) + χ (U v n) ≤ (AdelicModel.adelicDeg 𝒜 s (-w · - Real.log E) θ (Sub.map A (S (v ::ₘ D)))) + χ ⊤ +
        (β v - n * Real.log (r v)) * (dim (⊤ : 𝒜.M.Sub Unit) - dim (U v n)) + 1 := by
      rw [← image, ← preimage]
      exact 𝒜.slope_inequality_jetRow hb card right small ((D.count_le_card v).trans_lt lt)
        (.comap (.box fun _ => hU ..) _) (hU v n) lower fun i _ => (𝒜.lattices i).mem_reesHom_self
    rw [dim, 𝒜.M.val_top_unit] at slope
    have next : ∑ u, ∑ j ∈ range ((v ::ₘ D).count u), gain u j =
        ∑ u, ∑ j ∈ range (D.count u), gain u j + gain v n := by
      simp [n, Multiset.count_cons, sum_range_add, sum_add_distrib, apply_ite range,
        apply_ite Finset.sum, ite_apply]
    rw [next, Multiset.card_cons, Nat.cast_succ]
    linear_combination ih (by simpa using lt.le) + slope
variable {ν : ι ↪ OnePoint K} {z : ι → 𝒜.M.Filtration} {R a : ι → ℕ}
  (jumps : ∀ v, (z v).HasIntegerJumps (R v))
  (stepsIn : ∀ v, (z v).StepsIn {U | IsDefinableFrom 𝒜.steps U})
  (le : ∀ v, R v ≤ a v) (hE : E = ∑ v, a v + ∑ v, R v) {r : ι → ℝ≥0}
  (nodes : ∀ v, ∃ g, IsSmallOnDisc b (ν v) (r v) (w · + (a v - 1 / 2) * Real.log (r v)) g)
include jumps stepsIn le hE nodes
theorem sub_adelicDeg_sections_le :
    ((∑ v, R v : ℕ) : ℝ) * 𝒜.boxDeg 0 (⊤ : 𝒜.M.Sub Unit) - (AdelicModel.adelicDeg 𝒜 s (-w · - Real.log E) θ (Sub.map A ((parabolicSections ν z (a ·)) E))) ≤
      ∑ v, (𝒜.height (z v) - 𝒜.lattices.pair s ((z v).shift (R v)) θ -
        Real.log (r v) / 2 * (‖z v‖ ^ 2 - a v ^ 2)) + ∑ k, w k + E * (2 + Real.log E) := by
  classical
  let χ : 𝒜.M.Sub Unit → ℝ := 𝒜.adelicDeg s 0 θ
  let U (v) (j : ℕ) := (z v).step (a v - j)
  let m (v) := a v + R v
  have sum_eq : ∑ v, m v = E := sum_add_distrib.trans hE.symm
  let rate (v) (j : ℕ) := (a v - 1 / 2) * Real.log (r v) - j * Real.log (r v)
  let gain (v j) := χ (U v j) - rate v j * (1 - dim (U v j))
  have imposed : (AdelicModel.adelicDeg 𝒜 s (-w · - Real.log E) θ (Sub.map A (⊤))) + ∑ v, ∑ j ∈ range (m v), gain v j ≤ (AdelicModel.adelicDeg 𝒜 s (-w · - Real.log E) θ (Sub.map A ((parabolicSections ν z (a ·)) E))) + E * (χ ⊤ + 1) := by
    rw [parabolicSections_eq_comap (m := m) fun v => (jumps v).isBounded.top _ (by simp [m])]
    simpa only [sum_eq] using 𝒜.adelicDeg_top_add_sum_le hb card right nodes (U := U)
      (fun _ _ => stepsIn _ _) (fun v _ _ _ => (z v).antitone_step (by gcongr)) sum_eq.le
  have onto : Sub.map A (⊤ : 𝒜.M.Sub _) = ⊤ := Sub.map_top_of_mul_eq_one <|
    (Matrix.mul_eq_one_comm_of_card_eq _ _ _ (by simp [card])).1 right
  have whole : E * χ ⊤ - ∑ k, w k - E * (1 + Real.log E) ≤ (AdelicModel.adelicDeg 𝒜 s (-w · - Real.log E) θ (Sub.map A (⊤))) := by
    grw [onto, ← 𝒜.sum_sub_le_adelicDeg_top]
    simp [card, sum_add_distrib]
    linarith
  let degW := 𝒜.boxDeg 0 (⊤ : 𝒜.M.Sub Unit)
  let term (v) := 𝒜.height (z v) - 𝒜.lattices.pair s ((z v).shift (R v)) θ -
    Real.log (r v) / 2 * (‖z v‖ ^ 2 - a v ^ 2)
  have node (v) : ∑ j ∈ range (m v), gain v j = R v * degW - term v := by
    have rates (n : ℕ) : ∑ j ∈ range n, rate v j = n * (a v - n / 2) * Real.log (r v) := by
      induction n <;> simp [sum_range_succ, *]
      ring
    have split (j) : gain v j =
        χ (U v j) + (a v - j - 1 / 2) * Real.log (r v) * dim (U v j) - rate v j := by ring
    rw [funext split, sum_sub_distrib, rates, 𝒜.sum_adelicDeg_step (jumps v) (le v), Nat.cast_add]
    ring
  have gains : ∑ v, ∑ j ∈ range (m v), gain v j = ((∑ v, R v : ℕ) : ℝ) * degW - ∑ v, term v := by
    simp [node, ← sum_mul]
  linear_combination whole + imposed - gains
theorem capacity_bound (off : ↑x ∉ Set.range ν)
    {r₀ : ℝ≥0} {d : _ → ℝ} {γ g} (capacity : γ = Real.log r₀ + ∑ i ∈ s, i.normalizedLogNorm * d i)
    (small : IsSmallOnDisc b x r₀ (w · + (((∑ v, R v : ℕ) : ℝ) - 1 / 2) * γ) g)
    (maps : ∀ e n : ℕ, e + 1 + n = E → ∀ i ∈ s, (Matrix.of fun (_ : Unit) k => coeff n (g k)) ∈ (𝒜.lattices i).reesHom
      ((((parabolicSections ν z (a ·)) _).map (mulMatrix (localParameter (.some x) ^ n) (e + 1) E)).map A) (θ i)
      ((ζ i).shift (-(n * d i)))) :
    letI β (q : 𝒜.M.Filtration) (c) := 𝒜.lattices.pair s (q.shift c)
    𝒜.height (BundleFiltration.fibre (harderNarasimhanFiltration ν z) x) - β (BundleFiltration.fibre (harderNarasimhanFiltration ν z) x) ((∑ v, R v : ℕ) : ℝ) ζ ≤
      ∑ v, (𝒜.height (z v) - β (z v) (R v) θ - Real.log (r v) / 2 * (‖z v‖ ^ 2 - a v ^ 2)) -
      γ / 2 * (‖(BundleFiltration.fibre (harderNarasimhanFiltration ν z) x)‖ ^ 2 - ((∑ v, R v : ℕ) : ℝ) ^ 2) + ∑ k, w k + E * (3 + Real.log E) := by
  have saturated : IsSaturatedAt (parabolicSections ν z (a ·)) x := isSaturatedAt_parabolicSections off
  let S (e) := ((parabolicSections ν z (a ·)) e).map (mulMatrix (localParameter (.some x) ^ (E - e)) e E)
  let δ (e) := (AdelicModel.adelicDeg 𝒜 s (-w · - Real.log E) θ (Sub.map A (S e)))
  let rate (e : ℕ) := ((∑ v, a v :) - e - 1 / 2) * -γ
  let V (e : ℕ) := ((BundleFiltration.fibre (harderNarasimhanFiltration ν z) x)).step ((∑ v, a v :) - e)
  let χ (e) := 𝒜.adelicDeg s 0 ζ (V e) + rate e * dim (V e)
  have step (e) (he : e ∈ range E) : δ (e + 1) - δ e ≤ χ e + 1 := by
    obtain ⟨n, he⟩ : ∃ n, e + 1 + n = E := Nat.le.dest (mem_range.1 he)
    have orders : E - (e + 1) = n ∧ E - e = n + 1 := by omega
    have values : V e = ((parabolicSections ν z (a ·)) (e + 1)).valuesAt x :=
      step_fibre_harderNarasimhanFiltration_of_notMem (fun v => (jumps v).mono (le v)) off e
    let jet := jetRow (.some x) E
    obtain ⟨lower, image, kernel⟩ : (∀ j < n, jet j ∈ (S (e + 1)).hom ⊥) ∧
        (S (e + 1)).mapSup (jet n) ⊥ = V e ∧ (S (e + 1)).infComap (jet n) ⊥ = S e := by
      simpa only [S, orders, values] using saturated.jetRow_map_mulMatrix he
    let ζ' (i) := (ζ i).shift (-(n * d i))
    have slope : δ (e + 1) ≤ (AdelicModel.adelicDeg 𝒜 s (-w · - Real.log E) θ (Sub.map A (S e))) + 𝒜.adelicDeg s 0 ζ' (V e) +
        ((((∑ v, R v : ℕ) : ℝ) - 1 / 2) * γ - n * Real.log r₀) * dim (V e) + 1 := by
      rw [← image, ← kernel]
      simpa only [adelicDeg_bot, dim_bot, add_zero, sub_zero] using
        𝒜.slope_inequality_jetRow hb card right small (by omega)
          ((isDefinableFrom_parabolicSections stepsIn).map _) .bot lower
          (by simpa only [S, orders] using maps e n he)
    have unshift : 𝒜.adelicDeg s 0 ζ' (V e) =
        𝒜.adelicDeg s 0 ζ (V e) - n * (γ - Real.log r₀) * dim (V e) := by
      simp [ζ', adelicDeg, GlobalLattices.pair_indicator_shift_neg, capacity, mul_sum,
        mul_left_comm, add_sub_assoc]
    have rate_eq : (((∑ v, R v : ℕ) : ℝ) - 1 / 2 - n) * γ = rate e := by
      linear_combination -γ * (mod_cast he.trans hE : (e + 1 + n : ℝ) = (∑ v, a v :) + ((∑ v, R v : ℕ) : ℝ))
    linear_combination slope + unshift + dim (V e) * rate_eq
  have at_point := calc (AdelicModel.adelicDeg 𝒜 s (-w · - Real.log E) θ (Sub.map A ((parabolicSections ν z (a ·)) E)))
    _ = δ E - δ 0 := by simp [δ, S, mulMatrix_one, Subsingleton.elim ((parabolicSections ν z (a ·)) 0) ⊥]
    _ = ∑ e ∈ range E, (δ (e + 1) - δ e) := (sum_range_sub δ E).symm
    _ ≤ ∑ e ∈ range E, χ e + E := by simpa [sum_add_distrib] using sum_le_sum step
  let degW := 𝒜.boxDeg 0 (⊤ : 𝒜.M.Sub Unit)
  have steps : ∑ e ∈ range E, χ e = 𝒜.lattices.pair s (((BundleFiltration.fibre (harderNarasimhanFiltration ν z) x)).shift ((∑ v, R v : ℕ) : ℝ)) ζ - 𝒜.height (BundleFiltration.fibre (harderNarasimhanFiltration ν z) x) +
      ((∑ v, R v : ℕ) : ℝ) * degW + -γ / 2 * (‖(BundleFiltration.fibre (harderNarasimhanFiltration ν z) x)‖ ^ 2 - ((∑ v, R v : ℕ) : ℝ) ^ 2) := by
    rw [← 𝒜.sum_adelicDeg_step (hasIntegerJumps_fibre_harderNarasimhanFiltration jumps x)
      (sum_le_sum fun v _ => le v), ← hE]
  have at_nodes : ((∑ v, R v : ℕ) : ℝ) * degW - (AdelicModel.adelicDeg 𝒜 s (-w · - Real.log E) θ (Sub.map A ((parabolicSections ν z (a ·)) E))) ≤
      ∑ v, (𝒜.height (z v) - 𝒜.lattices.pair s ((z v).shift (R v)) θ -
        Real.log (r v) / 2 * (‖z v‖ ^ 2 - a v ^ 2)) + ∑ k, w k + E * (2 + Real.log E) :=
    𝒜.sub_adelicDeg_sections_le hb card right jumps stepsIn le hE nodes
  linear_combination at_point + steps + at_nodes
end AdelicModel
end
end

-- New.Model.Adelic.Pencil.Law
section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix Finset RealFiltration
  ParabolicBundle PowerSeries DigitHeight
open MvPolynomial (isHomogeneous_C_mul_X)
open scoped NNReal House
noncomputable section
variable {K : Type} [Field K] [NumberField K]
theorem ParabolicBundle.isSmallOnDisc_monomials {p : OnePoint K} {x : Fin 2 → (𝓞 K)⟦X⟧} {R : ℝ≥0}
    (pos : 0 < R) {h : ℝ} (small : ∀ i, SizeLE R (x i) h.exp) (E : ℕ) :
    letI x' (i) := (x i).map (algebraMap _ K)
    (localParameter p).aeval x' = X → constantCoeff ((localUnit p).aeval x') ≠ 0 →
      IsSmallOnDisc (monomials E) p R (fun _ => (E - 1) * h)
        fun i => (monomials (A := 𝓞 K) E i).aeval x := by
  refine fun param ne => ⟨pos, ?disc, fun i : Fin E => ?_⟩
  case disc => exact ⟨_, 1, by rw [param, order_X], by rwa [one_mul], by simp [monomials]⟩
  have degree : Real.exp ((E - 1) * h) = h.exp ^ i.1 * h.exp ^ (E - 1 - i) := by
    rw [← Nat.cast_pred i.pos, Real.exp_nat_mul, pow_mul_pow_sub _ (by omega)]
  simpa [monomials, degree] using ((small 0).pow i).mul ((small 1).pow _)
theorem ParabolicBundle.isSmallOnDisc_monomials_div {a : 𝓞 K} {q : ℕ} (pos : 0 < q) {h : ℝ}
    (le : house (a : K) ≤ h * q) (E : ℕ) :
    IsSmallOnDisc (monomials E) (.some (a / q : K)) q (fun _ => (E - 1) * (h + .log q))
      fun i => (monomials (A := 𝓞 K) _ i).aeval ![C a + X, C (q : 𝓞 K)] := by
  have size : house (a : K) + q ≤ (h + .log q).exp := by
    grw [le, Real.exp_add, Real.exp_log (by positivity), ← Real.add_one_le_exp, add_one_mul]
  have small : ∀ i, SizeLE q (![C a + X, C (q : 𝓞 K)] i) (h + .log q).exp := Fin.forall_fin_two.2
    ⟨((sizeLE_C a).add (sizeLE_X q)).mono size,
      (sizeLE_C _).mono (.trans (by simp [house]) size)⟩
  have cancel : (a / q : K) * (q : 𝓞 K) = a := by simp [pos.ne']
  exact isSmallOnDisc_monomials (mod_cast pos) small E
    (by simp [localParameter, MvPolynomial.C_mul', smul_eq_C_mul, ← map_mul, -map_natCast, cancel])
    (by simp [localUnit, pos.ne'])
theorem ParabolicBundle.exists_isSmallOnDisc_negMarkedPoints {k : ℕ} (E : ℕ) : ∀ v : Option (Fin k),
    ∃ g, IsSmallOnDisc (monomials E) (negMarkedPoints K k v) 1 (fun _ => (E - 1) * (k + 1)) g
  | none => by
    have one_le : 1 ≤ Real.exp (k + 1) := Real.one_le_exp (by positivity)
    have small : ∀ i, SizeLE 1 (![C (1 : 𝓞 K), X] i) (.exp (k + 1)) := Fin.forall_fin_two.2
      ⟨(sizeLE_C 1).mono (norm_one.trans_le one_le), (sizeLE_X 1).mono one_le⟩
    exact ⟨_, isSmallOnDisc_monomials one_pos small E
      (by simp [negMarkedPoints_apply, localParameter])
      (by simp [negMarkedPoints_apply, localUnit])⟩
  | some i => by
    have le : house ((-((i : ℕ) + 1) : 𝓞 K) : K) ≤ (k + 1) * (1 : ℕ) := by
      simp [house, ← Nat.cast_succ, -Nat.cast_add, -neg_add_rev]
    exact ⟨_, by simpa [negMarkedPoints_apply] using isSmallOnDisc_monomials_div one_pos le E⟩
theorem LocalLattices.homogeneousEvalMatrix_mem_reesHom {G : GaussianModel K} {𝔭}
    (L : LocalLattices G 𝔭) {b : OnePoint (𝓞 K)} {x : G.M.Filtration} {r : ℝ} {n : ℕ}
    {S : G.M.Sub (Fin n)}
    (jets : S ≤ (jetFiltration (b.map (algebraMap _ K)) n x).step r) (t Q : 𝓞 K) (α : ℝ≥0) :
    letI e := divisor ((localParameter b).aeval ![t, Q]) 𝔭
    homogeneousEvalMatrix t Q n ∈
      L.reesHom S (α • x.shift (-r)) ((α + e) • x.shift (-r)) := by
  set x' := x.shift (-r)
  set u := (localParameter b).aeval ![t, Q]
  set e := divisor u 𝔭
  have term (i : ℕ) : u ^ i • jetRow b n i ∈ L.reesHom S (α • x') ((α + e) • x') := by
    have jet : S.map ((jetRow b n i).mapAlgebraMap K) ≤ (e • x').step (e * -i) := calc
      _ ≤ x.step (r - i) := by
          rw [Matrix.mapAlgebraMap, jetRow_map]
          exact (Sub.map_mono _ jets).trans (map_jetRow_step_jetFiltration_le i)
      _ = x'.step (-i) := congrArg x.step (by ring)
      _ ≤ _ := step_le_step_smul ..
    simpa [RealFiltration.shift_shift, RealFiltration.shift_zero, e, mul_comm (i : ℝ)]
      using L.pow_smul_mem_reesHom (L.mem_reesHom_of_map_le jet) u i
  rw [homogeneousEvalMatrix, formRows_eq_sum b]
  refine sum_mem fun i _ => ?_
  rw [AlgHom.toLinearMap_apply, map_mul, map_pow, mul_comm (u ^ i.1), mul_smul]
  exact Submodule.smul_mem _ _ (term i)
theorem LocalLattices.coeff_mem_reesHom {G : GaussianModel K} {𝔭} (L : LocalLattices G 𝔭)
    {t Q : 𝓞 K} (coprime : IsCoprime t Q) (ne : Q ≠ 0) {θ ζ : G.M.Filtration} {e E n : ℕ}
    (he : e + 1 + n = E) {Γ : G.M.Sub (Fin (e + 1))}
    (values : homogeneousEvalMatrix t Q (e + 1) ∈ L.reesHom Γ θ ζ) :
    letI ε := MvPolynomial.aeval ![C t + X, C Q]
    formRows (fun _ : Unit => coeff n ∘ₗ ε.toLinearMap) E ∈ L.reesHom
      (Γ.map (mulMatrix (localParameter (.some (t / Q : K)) ^ n) (e + 1) E)) θ
      (ζ.shift (-(n * divisor Q 𝔭))) := by
  set value := homogeneousEvalMatrix t Q (e + 1)
  set x : K := t / Q
  set S := Γ.map (mulMatrix (localParameter (.some x) ^ n) (e + 1) E)
  set ε : (MvPolynomial (Fin 2) (𝓞 K)) →ₐ[𝓞 K] _ := MvPolynomial.aeval ![C t + X, C Q]
  set r := formRows (fun _ : Unit => coeff n ∘ₗ ε.toLinearMap) E
  let ℓ : (MvPolynomial (Fin 2) (𝓞 K)) := .C Q * .X 0 - .C t * .X 1
  let i := mulMatrix (ℓ ^ n) (e + 1) E
  have hQ : (Q : K) ≠ 0 := mod_cast ne
  have i_eq : i.mapAlgebraMap K = (Q : K) ^ n • mulMatrix
      (localParameter (.some x) ^ n) (e + 1) E := by
    have t_eq : (t : K) = Q * x := (mul_div_cancel₀ _ hQ).symm
    simp [i, ℓ, mulMatrix_map, ← mulMatrix_C_mul, ← mul_pow, localParameter, mul_sub,
      mul_assoc, t_eq]
  have S_eq : S = Γ.map (i.mapAlgebraMap K) := by
    simp [S, i_eq, Sub.map_smul_of_isUnit, hQ]
  have jet_eq : r * i = Q ^ n • value := by
    have param : ε ℓ = X * C Q := by
      simp [ℓ, ε]
      ring
    have degree : (ℓ ^ n).IsHomogeneous (1 * n) :=
      .pow (.sub (isHomogeneous_C_mul_X ..) (isHomogeneous_C_mul_X ..)) n
    refine (formRows_mul_mulMatrix _ degree (by omega)).trans ?_
    ext1 _ j
    calc _ = Q ^ n * constantCoeff (ε (monomials (e + 1) j)) := by
          simp [formRows, param, mul_pow, mul_assoc, coeff_X_pow_mul']
      _ = _ := by simp [value, homogeneousEvalMatrix, formRows, monomials, ε]
  obtain ⟨g, divides : g * i = 1⟩ := exists_mul_mulMatrix_pow_eq_one_of_isCoprime coprime he
  rw [S_eq]
  refine L.mem_reesHom_map_of_mul_eq_one divides ?_
  rw [jet_eq]
  exact L.pow_smul_mem_reesHom values Q n
namespace AdelicModel
open CatZeroCone FiltrationPairing
variable {t : 𝓞 K} {Q a k : ℕ} {A : AdelicModel K}
  {y : Option (Fin k) → A.M.Filtration} {R : _ → ℕ} (far : HasDominantDenominator t Q)
  (jumps : ∀ v, (y v).HasIntegerJumps (R v))
  (stepsIn : ∀ v, (y v).StepsIn {U | IsDefinableFrom A.steps U})
include far jumps stepsIn
theorem height_fibre_harderNarasimhanFiltration_sub_pair_le {T}
    (primes : (divisor (Q : 𝓞 K)).support ⊆ T)
    {θ ζ : _ → A.M.Filtration}
    (values : ∀ 𝔭 e, homogeneousEvalMatrix t Q e ∈ (A.lattices 𝔭).reesHom ((parabolicSections (negMarkedPoints K k) y (R ·)) e) (θ 𝔭) (ζ 𝔭)) :
    A.height (BundleFiltration.fibre (harderNarasimhanFiltration (negMarkedPoints K k) y) ((t : K) / Q : K)) - A.lattices.pair T (RealFiltration.shift (BundleFiltration.fibre (harderNarasimhanFiltration (negMarkedPoints K k) y) ((t : K) / Q : K)) ((∑ v, R v : ℕ) : ℝ)) ζ ≤ ∑ v, (A.height (y v) - A.lattices.pair T ((RealFiltration.shift (y v) (R v))) θ) +
      Real.log Q * (((∑ v, R v : ℕ) : ℝ) ^ 2 - ‖(BundleFiltration.fibre (harderNarasimhanFiltration (negMarkedPoints K k) y) ((t : K) / Q : K))‖ ^ 2) + 40 * ((∑ v, R v : ℕ) : ℝ) ^ 2 * (k + 1) ^ 2 := by
  have one_le : (1 : ℝ) ≤ k + 1 := by simp
  let σ := (2 * ((∑ v, R v : ℕ) : ℝ) - 1) * (k + 1)
  let E := 2 * ∑ v, R v
  have basis (E) : coeffMatrix E (monomials (A := 𝓞 K) E) = 1 := by simpa using! substMatrix_one
  have discs (v) : ∃ g, IsSmallOnDisc (monomials E) (negMarkedPoints K k v) 1
      (fun _ => σ + (R v - 1 / 2) * Real.log (1 : ℝ≥0)) g := by
    simpa [σ, E] using exists_isSmallOnDisc_negMarkedPoints E v
  let x : OnePoint K := .some (t / Q)
  let ε : (MvPolynomial (Fin 2) (𝓞 K)) →ₐ[𝓞 K] _ := MvPolynomial.aeval ![C t + X, C (Q : 𝓞 K)]
  have centre : IsSmallOnDisc (monomials E) x Q (fun _ => σ + (((∑ v, R v : ℕ) : ℝ) - 1 / 2) * (2 * .log Q))
      fun i => ε (monomials E i) := by
    convert isSmallOnDisc_monomials_div far.pos
      (far.le.trans (le_mul_of_one_le_left Q.cast_nonneg one_le)) E using 2
    simp only [σ, E, Nat.cast_mul, Nat.cast_two]
    ring
  have divisible (e j) (he : e + 1 + j = E) (𝔭) (_ : 𝔭 ∈ T) :
      formRows (fun _ : Unit => coeff j ∘ₗ ε.toLinearMap) E ∈ (A.lattices 𝔭).reesHom
        (((parabolicSections (negMarkedPoints K k) y (R ·)) _).map (mulMatrix (localParameter x ^ j) (e + 1) E)) (θ 𝔭)
        ((ζ 𝔭).shift (-(j * divisor (Q : 𝓞 K) 𝔭))) :=
    (A.lattices 𝔭).coeff_mem_reesHom far.isCoprime (mod_cast far.pos.ne') he (values 𝔭 _)
  have orders : ∑ 𝔭 ∈ T, 𝔭.normalizedLogNorm * divisor (Q : 𝓞 K) 𝔭 = Real.log Q :=
    (normalizedLogAbsNorm_eq_sum_of_subset primes).symm.trans (normalizedLogAbsNorm_natCast Q)
  have capacity : A.height (BundleFiltration.fibre (harderNarasimhanFiltration (negMarkedPoints K k) y) ((t : K) / Q : K)) - A.lattices.pair T (RealFiltration.shift (BundleFiltration.fibre (harderNarasimhanFiltration (negMarkedPoints K k) y) ((t : K) / Q : K)) ((∑ v, R v : ℕ) : ℝ)) ζ ≤
      ∑ v, (A.height (y v) - A.lattices.pair T ((RealFiltration.shift (y v) (R v))) θ) -
      Real.log Q * (‖(BundleFiltration.fibre (harderNarasimhanFiltration (negMarkedPoints K k) y) ((t : K) / Q : K))‖ ^ 2 - ((∑ v, R v : ℕ) : ℝ) ^ 2) + 2 * ((∑ v, R v : ℕ) : ℝ) * σ + 2 * ((∑ v, R v : ℕ) : ℝ) * (3 + Real.log (2 * ((∑ v, R v : ℕ) : ℝ))) := by
    have law := A.capacity_bound isSection_monomials (card := by simp) (A := 1)
      (right := by simp [basis]) jumps stepsIn (le := fun _ => le_rfl) (hE := two_mul _)
      (nodes := discs) far.notMem_range_negMarkedPoints (s := T) (d := (divisor (Q : 𝓞 K) ·))
      (capacity := by simp [orders, two_mul]) (small := centre)
      (maps := by simpa only [Sub.map_one] using! divisible)
    simpa [E, -Fintype.sum_option, -Nat.cast_sum] using law
  have error : 2 * ((∑ v, R v : ℕ) : ℝ) * σ + 2 * ((∑ v, R v : ℕ) : ℝ) * (3 + Real.log (2 * ((∑ v, R v : ℕ) : ℝ))) ≤ 40 * ((∑ v, R v : ℕ) : ℝ) ^ 2 * (k + 1) ^ 2 := by
    grw [Real.log_le_self (by positivity), ← le_self_pow₀ one_le two_ne_zero]
    nlinarith [(mod_cast Nat.le_self_pow two_ne_zero _ : ((∑ v, R v : ℕ) : ℝ) ≤ ((∑ v, R v : ℕ) : ℝ) ^ 2), (by positivity : 0 ≤ ((∑ v, R v : ℕ) : ℝ))]
  linear_combination capacity + error
variable (dvd : ∃ m : ℕ, a ∣ Q ^ m)
include dvd
omit stepsIn in
theorem exists_mem_reesHom_and_pair_le (𝔭 : HeightOneSpectrum (𝓞 K)) :
    letI β := (A.lattices 𝔭).pairing.pair (RealFiltration.shift (BundleFiltration.fibre (harderNarasimhanFiltration (negMarkedPoints K k) y) ((t : K) / Q : K)) ((∑ v, R v : ℕ) : ℝ))
    ∃ ζ, (∀ n, homogeneousEvalMatrix t Q n ∈
        (A.lattices 𝔭).reesHom ((parabolicSections (negMarkedPoints K k) y (R ·)) n) (divisor a 𝔭 • (RealFiltration.shift (y none) (-R none))) ζ) ∧
      β ζ ≤ ∑ v, β (divisor ((markedPointModulus t Q a) v) 𝔭 • (RealFiltration.shift (y v) (-R v))) + divisor k.factorial 𝔭 * (4 * ((∑ v, R v : ℕ) : ℝ) ^ 2) := by
  set β := (A.lattices 𝔭).pairing.pair (RealFiltration.shift (BundleFiltration.fibre (harderNarasimhanFiltration (negMarkedPoints K k) y) ((t : K) / Q : K)) ((∑ v, R v : ℕ) : ℝ))
  let e (c : 𝓞 K) := divisor c 𝔭
  let z (v) := e ((markedPointModulus t Q a) v) • (RealFiltration.shift (y v) (-R v))
  have order : e (a * Q : ℕ) = e a + e Q := by
    simp [e, divisor_mul, (far.pos_of_dvd dvd).ne', far.pos.ne']
  obtain ⟨near, nearest⟩ := Finite.exists_max fun v : Option (Fin k) => e ((markedPointModulus t Q a) v)
  have below (v) {c} (ne : c ≠ 0) (mem : c ∈ Ideal.span {(markedPointModulus t Q a) v, (markedPointModulus t Q a) near}) : e ((markedPointModulus t Q a) v) ≤ e c :=
    (min_eq_left (nearest v)).ge.trans (min_divisor_le_of_mem_span ne mem)
  refine ⟨z near, fun n => ?values, ?bound⟩
  case values =>
    let ℓ (v) := (localParameter (negMarkedPoints (𝓞 K) k v)).aeval ![t, Q]
    have jets : (parabolicSections (negMarkedPoints K k) y (R ·)) n ≤ (jetFiltration _ n (y near)).step (R near) := iInf_le _ near
    rw [← map_negMarkedPoints (algebraMap (𝓞 K) K) near] at jets
    have taylor (α : ℝ≥0) : homogeneousEvalMatrix t Q n ∈
        (A.lattices 𝔭).reesHom ((parabolicSections (negMarkedPoints K k) y (R ·)) n) (α • (RealFiltration.shift (y near) (-R near))) ((α + e (ℓ near)) • (RealFiltration.shift (y near) (-R near))) :=
      (A.lattices 𝔭).homogeneousEvalMatrix_mem_reesHom jets t Q α
    obtain _ | j := near
    ·
      have param : ℓ none = Q := by simp [ℓ, localParameter, negMarkedPoints_apply]
      simpa only [param, ← order] using! taylor (e a)
    have param : ℓ (some j) = (markedPointModulus t Q a) (some j) := by
      simp [ℓ, localParameter, negMarkedPoints_apply, -neg_add_rev]
    have unit : divisor a 𝔭 = 0 := nonpos_iff_eq_zero.1 <| calc e a
      _ ≤ e (a * Q : ℕ) := le_self_add.trans order.ge
      _ ≤ e 1 := below none one_ne_zero ((far.span_eq_top dvd _).ge trivial)
      _ = 0 := by simp [e]
    simpa only [param, unit, zero_add, zero_smul] using taylor 0
  have short {q : A.M.Filtration} {n : ℕ} {c : ℝ} (hq : q.HasIntegerJumps n) (hc : |c| ≤ n) :
      ‖q.shift c‖ ≤ 2 * n := by
    grw [← coneAdd_const, CatZeroCone.norm_coneAdd_le, norm_const,
      hq.isBounded.norm_le n.cast_nonneg, hc]
    simp [two_mul]
  have others (v) (mem : v ∈ univ.erase near) : -β (z v) ≤ e k.factorial * (2 * R v) * (2 * ((∑ v, R v : ℕ) : ℝ)) := by
    have le : e ((markedPointModulus t Q a) v) ≤ e k.factorial :=
      below v (mod_cast k.factorial_ne_zero) (far.factorial_mem_span dvd (ne_of_mem_erase mem))
    have source : ‖(RealFiltration.shift (BundleFiltration.fibre (harderNarasimhanFiltration (negMarkedPoints K k) y) ((t : K) / Q : K)) ((∑ v, R v : ℕ) : ℝ))‖ ≤ 2 * ((∑ v, R v : ℕ) : ℝ) :=
      short (hasIntegerJumps_fibre_harderNarasimhanFiltration jumps _) (Nat.abs_cast _).le
    calc -β (z v) ≤ e ((markedPointModulus t Q a) v) * ‖(RealFiltration.shift (y v) (-R v))‖ * ‖(RealFiltration.shift (BundleFiltration.fibre (harderNarasimhanFiltration (negMarkedPoints K k) y) ((t : K) / Q : K)) ((∑ v, R v : ℕ) : ℝ))‖ := by
          grw [neg_le_abs, BusemannPairing.abs_pair_le, one_mul, CatZeroCone.norm_smul]
      _ ≤ _ := by
          grw [short (jumps v) (by simp), le, source] <;> exact norm_nonneg (RealFiltration.shift (BundleFiltration.fibre (harderNarasimhanFiltration (negMarkedPoints K k) y) ((t : K) / Q : K)) ((∑ v, R v : ℕ) : ℝ))
  calc β (z near) = ∑ v, β (z v) + ∑ v ∈ univ.erase near, -β (z v) := by simp
    _ ≤ ∑ v, β (z v) + ∑ v, e k.factorial * (2 * R v) * (2 * ((∑ v, R v : ℕ) : ℝ)) := by
        grw [sum_le_sum others, erase_subset]
    _ = _ := by
        rw [← sum_mul, ← mul_sum, ← mul_sum, ← Nat.cast_sum]
        ring
omit stepsIn in
theorem sum_pair_shift_le :
    ∑ v, ((BusemannPairing.pair (toBusemannPairing (pairing A ((markedPointModulus t Q a) v)))) (RealFiltration.shift (BundleFiltration.fibre (harderNarasimhanFiltration (negMarkedPoints K k) y) ((t : K) / Q : K)) ((∑ v, R v : ℕ) : ℝ)) ((RealFiltration.shift (y v) (-R v))) - (BusemannPairing.pair (toBusemannPairing (pairing A a))) ((RealFiltration.shift (y v) (R v))) ((RealFiltration.shift (y none) (-R none)))) + Real.log Q * ((∑ v, R v : ℕ) : ℝ) ^ 2 ≤
      ∑ v, ((BusemannPairing.pair (toBusemannPairing (pairing A ((markedPointModulus t Q a) v)))) (BundleFiltration.fibre (harderNarasimhanFiltration (negMarkedPoints K k) y) ((t : K) / Q : K)) (y v) - (BusemannPairing.pair (toBusemannPairing (pairing A a))) (y v) (y none)) + 3 * ((∑ v, R v : ℕ) : ℝ) ^ 2 * (k + 1) := by
  let ν (c : 𝓞 K) := normalizedLogAbsNorm (c : K)
  let g (v) := R v * mean (BundleFiltration.fibre (harderNarasimhanFiltration (negMarkedPoints K k) y) ((t : K) / Q : K)) + ((∑ v, R v : ℕ) : ℝ) * (R v - mean (y v))
  have targets (v) : (BusemannPairing.pair (toBusemannPairing (pairing A ((markedPointModulus t Q a) v)))) (RealFiltration.shift (BundleFiltration.fibre (harderNarasimhanFiltration (negMarkedPoints K k) y) ((t : K) / Q : K)) ((∑ v, R v : ℕ) : ℝ)) ((RealFiltration.shift (y v) (-R v))) = (BusemannPairing.pair (toBusemannPairing (pairing A ((markedPointModulus t Q a) v)))) (BundleFiltration.fibre (harderNarasimhanFiltration (negMarkedPoints K k) y) ((t : K) / Q : K)) (y v) - ν ((markedPointModulus t Q a) v) * g v := by
    simp [ν, g, shift_left, shift_right, mean_shift]
    ring
  let c (v : Option (Fin k)) := v.elim (Real.log a) (fun _ => 0) + Real.log Q
  have sources : ∑ v, (BusemannPairing.pair (toBusemannPairing (pairing A a))) ((RealFiltration.shift (y v) (R v))) ((RealFiltration.shift (y none) (-R none))) =
      ∑ v, (BusemannPairing.pair (toBusemannPairing (pairing A a))) (y v) (y none) + Real.log Q * ((∑ v, R v : ℕ) : ℝ) ^ 2 - ∑ v, c v * g v := by
    simp [c, g, shift_left, shift_right, mean_shift,
      mean_fibre_harderNarasimhanFiltration jumps, add_mul, sum_add_distrib, ← sum_mul, ← mul_sum]
    ring
  have near : ∀ v, |c v - ν ((markedPointModulus t Q a) v)| ≤ k + 1
    | none =>
      by simp [c, ν, normalizedLogAbsNorm_mul, (far.pos_of_dvd dvd).ne', far.pos.ne', add_nonneg]
    | some j => by
      obtain ⟨lower, upper⟩ := far.normalizedLogAbsNorm_mem_Icc j
      simp only [c, ν, Option.elim_some, abs_le]
      constructor <;> linarith [k.cast_nonneg (α := ℝ)]
  have small (v) : |g v| ≤ 3 * ((∑ v, R v : ℕ) : ℝ) * R v := by
    grw [abs_add_le, abs_mul, abs_mul, abs_sub, Nat.abs_cast, Nat.abs_cast,
      (hasIntegerJumps_fibre_harderNarasimhanFiltration jumps _).isBounded.abs_mean_le,
      (jumps v).isBounded.abs_mean_le, A.M.val_top_unit]
    exact le_of_eq (by ring)
  have error : ∑ v, (c v - ν ((markedPointModulus t Q a) v)) * g v ≤ ∑ v, (k + 1) * (3 * ((∑ v, R v : ℕ) : ℝ) * R v) :=
    sum_le_sum fun v _ => by grw [le_abs_self (_ * g v), abs_mul, near, small]
  simp only [sum_sub_distrib, targets, sources, sub_mul, ← mul_sum, ← Nat.cast_sum] at error ⊢
  linear_combination error
theorem height_fibre_harderNarasimhanFiltration_le :
    A.height (BundleFiltration.fibre (harderNarasimhanFiltration (negMarkedPoints K k) y) ((t : K) / Q : K)) + Real.log Q * ‖(BundleFiltration.fibre (harderNarasimhanFiltration (negMarkedPoints K k) y) ((t : K) / Q : K))‖ ^ 2 ≤ ∑ v, (A.height (y v) - (BusemannPairing.pair (toBusemannPairing (pairing A a))) (y v) (y none)) +
      ∑ v, (BusemannPairing.pair (toBusemannPairing (pairing A ((markedPointModulus t Q a) v)))) (BundleFiltration.fibre (harderNarasimhanFiltration (negMarkedPoints K k) y) ((t : K) / Q : K)) (y v) + 47 * ((∑ v, R v : ℕ) : ℝ) ^ 2 * (k + 1) ^ 2 := by
  classical
  set l : ℝ := k + 1
  let m : 𝓞 K := k.factorial
  let T := (divisor a).support ∪ (divisor Q).support ∪
    univ.biUnion fun v : Option (Fin k) => (divisor ((markedPointModulus t Q a) v)).support
  choose ζ values bound using exists_mem_reesHom_and_pair_le far jumps dvd
  have law : A.height (BundleFiltration.fibre (harderNarasimhanFiltration (negMarkedPoints K k) y) ((t : K) / Q : K)) - A.lattices.pair T (RealFiltration.shift (BundleFiltration.fibre (harderNarasimhanFiltration (negMarkedPoints K k) y) ((t : K) / Q : K)) ((∑ v, R v : ℕ) : ℝ)) ζ ≤ ∑ v, (A.height (y v) - (BusemannPairing.pair (toBusemannPairing (pairing A a))) ((RealFiltration.shift (y v) (R v))) ((RealFiltration.shift (y none) (-R none)))) +
      Real.log Q * (((∑ v, R v : ℕ) : ℝ) ^ 2 - ‖(BundleFiltration.fibre (harderNarasimhanFiltration (negMarkedPoints K k) y) ((t : K) / Q : K))‖ ^ 2) + 40 * ((∑ v, R v : ℕ) : ℝ) ^ 2 * l ^ 2 := by
    simpa only [A.pair_eq_of_subset (by grind : (divisor (a : 𝓞 K)).support ⊆ T)] using
      height_fibre_harderNarasimhanFiltration_sub_pair_le far jumps stepsIn (by grind) values
  have terms (v) : (BusemannPairing.pair (toBusemannPairing (pairing A ((markedPointModulus t Q a) v)))) (RealFiltration.shift (BundleFiltration.fibre (harderNarasimhanFiltration (negMarkedPoints K k) y) ((t : K) / Q : K)) ((∑ v, R v : ℕ) : ℝ)) ((RealFiltration.shift (y v) (-R v))) = A.lattices.pair T (RealFiltration.shift (BundleFiltration.fibre (harderNarasimhanFiltration (negMarkedPoints K k) y) ((t : K) / Q : K)) ((∑ v, R v : ℕ) : ℝ)) (divisor ((markedPointModulus t Q a) v) · • (RealFiltration.shift (y v) (-R v))) :=
    A.pair_eq_of_subset (by grind) ..
  have weight : ∑ 𝔭 ∈ T, 𝔭.normalizedLogNorm * divisor m 𝔭 ≤ l ^ 2 := by
    refine (sum_normalizedLogNorm_mul_divisor_le T m).trans
      ((normalizedLogAbsNorm_natCast _).trans_le ?_)
    grw [Nat.factorial_le_pow, Nat.cast_pow, Real.log_pow, Real.log_le_self k.cast_nonneg, ← sq,
      show (k : ℝ) ≤ l by simp [l]]
  have targets := calc A.lattices.pair T (RealFiltration.shift (BundleFiltration.fibre (harderNarasimhanFiltration (negMarkedPoints K k) y) ((t : K) / Q : K)) ((∑ v, R v : ℕ) : ℝ)) ζ
    _ ≤ ∑ v, (BusemannPairing.pair (toBusemannPairing (pairing A ((markedPointModulus t Q a) v)))) (RealFiltration.shift (BundleFiltration.fibre (harderNarasimhanFiltration (negMarkedPoints K k) y) ((t : K) / Q : K)) ((∑ v, R v : ℕ) : ℝ)) ((RealFiltration.shift (y v) (-R v))) + (∑ 𝔭 ∈ T, 𝔭.normalizedLogNorm * divisor m 𝔭) * (4 * ((∑ v, R v : ℕ) : ℝ) ^ 2) := by
        simpa only [terms, GlobalLattices.pair, Filtration.pow_unit, mul_add, mul_sum, sum_mul,
          sum_add_distrib, sum_comm (s := T), mul_assoc] using sum_le_sum fun 𝔭 (_ : 𝔭 ∈ T) =>
            mul_le_mul_of_nonneg_left (bound 𝔭) 𝔭.normalizedLogNorm_pos.le
    _ ≤ ∑ v, (BusemannPairing.pair (toBusemannPairing (pairing A ((markedPointModulus t Q a) v)))) (RealFiltration.shift (BundleFiltration.fibre (harderNarasimhanFiltration (negMarkedPoints K k) y) ((t : K) / Q : K)) ((∑ v, R v : ℕ) : ℝ)) ((RealFiltration.shift (y v) (-R v))) + l ^ 2 * (4 * ((∑ v, R v : ℕ) : ℝ) ^ 2) := by grw [weight]
  have gain := sum_pair_shift_le far jumps dvd
  simp only [sum_sub_distrib] at law gain ⊢
  linear_combination law + targets + gain +
    3 * ((∑ v, R v : ℕ) : ℝ) ^ 2 * le_self_pow₀ (by simp [l] : 1 ≤ l) two_ne_zero
end AdelicModel
end
end

-- New.Model.Gaussian.ProductFormula.Defs
section
open Real Topology NumberField IsDedekindDomain Discrete ValuedModule Tensor
open scoped House
noncomputable section
namespace Gaussian
variable {K : Type} [Field K]
variable (K) in
structure RankFamily : Type 1 where
  scale : NNReal
  rank : GaussianRank K
  rankAt (𝔭 : HeightOneSpectrum (𝓞 K)) : GaussianRank (𝓞 (AlgebraicClosure K))
  hasOrderGE (𝔭) (e : ℕ) : ∀ a ∈ 𝔭.asIdeal ^ e,
    ((rankAt 𝔭).dilationSlope scale).HasOrderGE (algebraMap _ _ a) e
  rank_le {ρ κ : Type} [Fintype ρ] [Fintype κ] (𝔭 b a) (v : Matrix ρ κ (𝓞 K)) :
    (rankAt 𝔭).rank b a (v.mapAlgebraMap _) ≤ rank.rank b a (v.mapAlgebraMap K)
theorem RankFamily.ext  {x y : RankFamily K}
    (hp0 : x.scale = y.scale) (hp1 : x.rank = y.rank) (hp2 : x.rankAt = y.rankAt) : x = y := by
  cases x
  cases y
  cases hp0
  cases hp1
  cases hp2
  rfl
open GaussianRank in
def RankFamily.rotate (a : UnitPair) (i : RankFamily K) : RankFamily K where
  scale := i.scale
  rank := i.rank.rotate a
  rankAt 𝔭 := (i.rankAt 𝔭).rotate a
  hasOrderGE 𝔭 e x mem := by
    have order := i.hasOrderGE 𝔭 e x mem
    simp only [LogVolume.HasOrderGE, dilationSlope_rotate] at order ⊢
    convert order <;> simp [funext_iff, Prod.zero_eq_mk]
  rank_le 𝔭 _ _ := i.rank_le 𝔭 _ _
theorem RankFamily.rotate_comm (a b) : (rotate (K := K) a).Commute (rotate b) := fun i =>
  RankFamily.ext rfl (i.rank.rotate_comm b a) (funext (i.rankAt · |>.rotate_comm b a))
namespace RankFamily
variable (K) in
def smallScaleFilter : Filter (RankFamily K) :=
  (Filter.curry ⊤ (𝓝[>] 0)).comap fun i => (i.rank, i.scale)
variable [NumberField K] {ρ κ : Type} [Fintype ρ] [Fintype κ] (𝔭 : HeightOneSpectrum (𝓞 K))
  (P : Finset (HeightOneSpectrum (𝓞 K))) (v : Matrix ρ κ (𝓞 K)) (p : κ → Label)
omit [NumberField K] in
theorem dilationSlope_le (i : RankFamily K) :
    (i.rankAt 𝔭).dilationSlope i.scale (v.mapAlgebraMap _) p ≤
      i.rank.dilationSlope i.scale (v.mapAlgebraMap K) p :=
  div_le_div_of_nonneg_right (sub_le_sub_right (i.rank_le ..) _) i.scale.2
def weightedLoss : RankFamily K → ℝ := ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm •
  ((fun i => i.rank.dilationSlope i.scale (v.mapAlgebraMap K) p) - fun i =>
    (i.rankAt 𝔭).dilationSlope i.scale (v.mapAlgebraMap _) p)
end RankFamily
variable (K) in
structure LocalLogVolumeFamily [NumberField K] extends GaussianLogVolume K where
  Δ (𝔭 : HeightOneSpectrum (𝓞 K)) : ConvexLogVolume (𝓞 (AlgebraicClosure K))
  hasOrderGE : ∀ 𝔭 (e : ℕ), ∀ a ∈ 𝔭.asIdeal ^ e, (Δ 𝔭).HasOrderGE (algebraMap _ _ a) e
  sum_loss_mem_Icc : ∀ (P : Finset _) {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ (𝓞 K)},
    v.mulVec.Surjective → ∀ p,
    ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm * (vol (v.mapAlgebraMap K) p - (Δ 𝔭).vol (v.mapAlgebraMap _) p) ∈
      Set.Icc 0 (∑ j, log (mass (v j)))
end Gaussian
end
end

-- Lib.NumberField.Adelic.Duality
section
open Module Real Function Submodule Finset IsDedekindDomain Fintype NumberField.ComplexEmbedding
open scoped ComplexConjugate RealInnerProductSpace
namespace NumberField
variable {K V κ : Type*} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
theorem sum_mul_embedding_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K)
    (x : (K →+* ℂ) → ℂ) (σ : K →+* ℂ) :
    ∑ i, (∑ τ, τ (b.traceDual i) * x τ) * σ (b i) = x σ := by
  classical
  simp_rw [sum_mul, ← mul_rotate (σ _)]
  simp [sum_comm (γ := ι), ← sum_mul, b.sum_apply_mul_apply_traceDual]
theorem sum_re_mul_embedding_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K)
    (x : (K →+* ℂ) → ℂ) (σ : K →+* ℂ) :
    ∑ i, (∑ τ, τ (b.traceDual i) * x τ).re * σ (b i) = (x σ + conj (x (conjugate σ))) / 2 := by
  rw [← sum_mul_embedding_eq b x σ, ← sum_mul_embedding_eq b x (conjugate σ)]
  simp [Complex.re_eq_add_conj, div_mul_eq_mul_div, ← sum_div, add_mul, sum_add_distrib,
    -Complex.re_sum]
namespace AdelicNorm
variable [Finite κ] (N : AdelicNorm K V κ) {x : V} {s t : ℝ}
def lattice : AddSubgroup V where
  carrier := {y | ∀ v, N (.finite v) y ≤ 1}; add_mem' ha hb v := by
    simp only [Set.mem_ofPred, N.le_iff zero_le_one, map_add] at ha hb ⊢
    exact fun i ↦ (Place.isNonarchimedean_abs_finite v).abs_add_le (ha v i) (hb v i)
  zero_mem' := by simp
  neg_mem' := by simp
variable {N} in
theorem IsShort.mem_lattice (short : N.IsShort t x) : x ∈ N.lattice :=
  fun v ↦ by simpa using short (.finite v)
theorem smul_mem_lattice (hx : x ∈ N.lattice) {a : K} (ha : IsIntegral ℤ a) :
    a • x ∈ N.lattice := fun v ↦ by
  grw [N.smul_eq, hx v, mul_one, Place.abs_finite_le_one_of_isIntegral v ha]
theorem exists_smul_mem_lattice (hx : x ≠ 0) (v : HeightOneSpectrum (𝓞 K)) :
    ∃ a ≠ (0 : K), a • x ∈ N.lattice ∧ N (.finite v) (a • x) = 1 := by
  obtain ⟨n, finite, log_eq⟩ :=
    exists_forall_eq_mul_valueGroupStep (N.hasFiniteSupport_log x) (N.log_mem_valueGroup · hx)
  obtain ⟨a, ne, ord_eq, le_ord⟩ := v.exists_ord_eq_and_forall_le_ord K finite
  have norm_eq (u) :
      N (.finite u) (a • x) = exp ((n u - u.ord a) * (Place.finite u).valueGroupStep) := by
    rw [N.smul_eq, ← exp_log (map_pos_of_ne_zero (N _) hx), log_eq, Place.abs_finite_eq_exp u ne,
      ← exp_add, sub_mul, neg_add_eq_sub]
  refine ⟨a, ne, fun u ↦ ?_, by simp [norm_eq, ord_eq]⟩
  grw [norm_eq, ← le_ord, sub_self, zero_mul, exp_zero]
  exact Place.valueGroupStep_nonneg _
theorem exists_zsmul_mem_lattice (x : V) : ∃ m ≠ (0 : ℤ), m • x ∈ N.lattice := by
  obtain rfl | hx := eq_or_ne x 0
  · exact ⟨1, by simp⟩
  obtain ⟨a, ne, mem, -⟩ := N.exists_smul_mem_lattice hx (Classical.arbitrary _)
  obtain ⟨m, hm, integral⟩ : ∃ m ≠ (0 : ℤ), IsIntegral ℤ (m • a⁻¹) := by
    simpa using exists_integral_multiples ℤ ℚ {a⁻¹}
  exact ⟨m, hm, by
    simpa [ne, smul_smul, Int.cast_smul_eq_zsmul] using N.smul_mem_lattice mem integral⟩
theorem abs_le_of_trace_eq_intCast {φ : Dual K V}
    (integer : ∀ x : N.lattice, ∃ k : ℤ, k = (Algebra.trace ℚ K) (φ x)) (v x) :
    (Place.finite v).abs (φ x) ≤ exp (Place.finite v).differentSize * N (.finite v) x := by
  obtain rfl | ne := eq_or_ne x 0
  · simp
  obtain ⟨a, ha, mem, norm_eq⟩ := N.exists_smul_mem_lattice ne v
  have dual : a * φ x ∈ inverseDifferent ℚ K := mem_inverseDifferent.2 fun b ↦ by
    simpa [mul_comm, eq_comm] using integer ⟨_, N.smul_mem_lattice mem b.isIntegral_coe⟩
  have value_le : v.valuation K (a * φ x) ≤ .exp (v.differentExponent ℚ : ℤ) :=
    mem_inverseDifferent_iff_valuation_le.1 dual v
  refine le_of_mul_le_mul_left ?_ ((Place.finite v).abs.pos ha)
  rw [← map_mul, mul_left_comm, ← N.smul_eq, norm_eq, mul_one]
  exact (Place.abs_finite_le_exp_mul_valueGroupStep_iff v).2 value_le
noncomputable def conjugates : V →+ (EuclideanSpace ℂ ((K →+* ℂ) × κ)) :=
  .mk' (fun x ↦ .toLp 2 fun (σ, i) ↦
      exp (-N.side (.infinite (.mk σ)) i) * σ (N.forms (.infinite (.mk σ)) x i))
    (by simp [PiLp.ext_iff, mul_add])
theorem le_iff_norm_conjugates_le {σ : K →+* ℂ} {r : ℝ} (hr : 0 ≤ r := by positivity) :
    N (.infinite (.mk σ)) x ≤ r ↔ ∀ i, ‖N.conjugates x (σ, i)‖ ≤ r := by
  simp [conjugates, N.le_iff hr, Complex.norm_exp, exp_neg, inv_mul_le_iff₀ (exp_pos _)]
variable [Fintype κ]
theorem isShort_of_norm_conjugates_le (hx : x ∈ N.lattice) (le : ‖N.conjugates x‖ ≤ exp t) :
    N.IsShort t x
  | .infinite w => by
    simpa using N.le_iff_norm_conjugates_le.2 fun i ↦
      (PiLp.norm_apply_le _ (w.embedding, i)).trans le
  | .finite v => by simpa using hx v
theorem exists_trace_eq_inner {c : (EuclideanSpace ℂ ((K →+* ℂ) × κ))} (rational : ∀ x, ∃ q : ℚ, q = ⟪c, N.conjugates x⟫) :
    ∃ φ : Dual K V, (∀ x, (Algebra.trace ℚ K) (φ x) = ⟪c, N.conjugates x⟫) ∧
      ∀ (w : InfinitePlace K) x, w (φ x) ≤ card κ * ‖c‖ * N (.infinite w) x := by
  let γ (x σ) := ∑ i, inner ℂ (c (σ, i)) (N.conjugates x (σ, i))
  have inner_eq (x) : ⟪c, N.conjugates x⟫ = (∑ σ, γ x σ).re := by
    simp [γ, PiLp.inner_apply, sum_prod_type]
  have smul (z : K) (x σ) : γ (z • x) σ = σ z * γ x σ := by
    simp [γ, conjugates, mul_sum, mul_left_comm, mul_assoc]
  have γ_le (x σ) : ‖γ x σ‖ ≤ card κ * ‖c‖ * N (.infinite (.mk σ)) x := by
    grw [norm_sum_le, norm_inner_le_norm, PiLp.norm_apply_le c,
      N.le_iff_norm_conjugates_le.1 le_rfl]
    simp [mul_assoc]
  choose q hq using rational
  let b := finBasis ℚ K
  let φ (x : V) := ∑ i, q (b.traceDual i • x) * b i
  have apply (σ x) : σ (φ x) = (γ x σ + conj (γ x (conjugate σ))) / 2 :=
    calc σ (φ x) = ∑ i, (∑ τ, τ (b.traceDual i) * γ x τ).re * σ (b i) := by
          simp [φ, ← smul, ← inner_eq, ← hq, -Complex.re_sum]
      _ = _ := sum_re_mul_embedding_eq ..
  obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
  let linear : Dual K V :=
    { toFun := φ
      map_add' x y := σ.injective <| by
        simp [apply, γ, add_mul, sum_add_distrib]
        ring
      map_smul' z x := σ.injective (by simp [apply, smul, ← mul_add, mul_div_assoc]) }
  refine ⟨linear, fun x ↦ Complex.ofReal_injective ?_, fun w x ↦ ?_⟩
  ·
    have swap : ∑ σ, conj (γ x (conjugate σ)) = ∑ σ, conj (γ x σ) :=
      (involutive_conjugate K).bijective.sum_comp fun σ ↦ conj (γ x σ)
    simp [linear, inner_eq, ratCast_trace_eq_sum, apply, Complex.re_eq_add_conj, ← sum_div,
      sum_add_distrib, swap]
  · change w (φ x) ≤ _
    grw [← w.norm_embedding_eq, apply, norm_div, norm_add_le, Complex.norm_conj, γ_le, γ_le]
    simp [InfinitePlace.mk_conjugate_eq]
theorem exists_isFormOfHeightLE_trace_eq_inner {c : (EuclideanSpace ℂ ((K →+* ℂ) × κ))}
    (integer : ∀ z : N.lattice, ⟪c, N.conjugates z⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ)))
    (small : card κ * ‖c‖ ≤ exp (s - log (rootDiscr K))) :
    ∃ φ, N.IsFormOfHeightLE ⊤ s φ ∧ ∀ x, (Algebra.trace ℚ K) (φ x) = ⟪c, N.conjugates x⟫ := by
  have rational (x) : ∃ q : ℚ, q = ⟪c, N.conjugates x⟫ := by
    obtain ⟨m, ne, mem⟩ := N.exists_zsmul_mem_lattice x
    obtain ⟨k, hk⟩ := integer ⟨_, mem⟩
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ m, inner_smul_right] at hk
    exact ⟨k / m, by simpa [div_eq_iff, ne, mul_comm] using hk⟩
  obtain ⟨φ, trace_eq, bounded⟩ := N.exists_trace_eq_inner rational
  let β (w : Place K) := w.differentSize + w.arch * (s - log (rootDiscr K))
  have hd : HasFiniteSupport (Place.differentSize (K := K)) :=
    Place.hasFiniteSupport_divisorSize
      (IsDedekindDomain.HeightOneSpectrum.hasFiniteSupport_differentExponent ℚ K)
  have ha := Place.hasFiniteSupport_arch (K := K)
  have average : placeAverage β = s := by
    rw [placeAverage_add, placeAverage_differentSize, placeAverage_arch_mul]
    ring
  have traces : ∀ z : N.lattice, ∃ k : ℤ, k = (Algebra.trace ℚ K) (φ z) := by
    simpa [AddSubgroup.mem_zmultiples_iff, ← trace_eq, ← Rat.cast_inj (α := ℝ)] using integer
  have le : ∀ (w : Place K) x, w.abs (φ x) ≤ exp (β w) * N w x
    | .finite v, x => by simpa [β] using N.abs_le_of_trace_eq_intCast traces v x
    | .infinite w, x => by
      grw [Place.abs_infinite, bounded, small]
      simp [β, Place.differentSize]
  exact ⟨φ, ⟨β, by unfold β; fun_prop, average.le, fun w x _ ↦ le w x⟩, trace_eq⟩
theorem mem_span_isShort_of_le (F : Type*) [Field F] [CharZero F] [Module F V]
    (killed : ∀ φ, N.IsFormOfHeightLE ⊤ s φ → φ x = 0)
    (ht : log (rootDiscr K) + 2 + 4 * (log (finrank ℚ K) + card κ) ≤ s + t) :
    x ∈ span F {u | N.IsShort t u} := by
  obtain ⟨m, ne, mem⟩ := N.exists_zsmul_mem_lattice x
  let g : N.lattice := ⟨m • x, mem⟩
  let D := exp (log (finrank ℚ K) + card κ)
  have rank : finrank ℝ (EuclideanSpace ℂ ((K →+* ℂ) × κ)) = finrank ℚ K * (2 * card κ) := by
    simpa [Embeddings.card, mul_left_comm] using (finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ ((K →+* ℂ) × κ))).symm
  have rank_le : finrank ℝ (EuclideanSpace ℂ ((K →+* ℂ) × κ)) ≤ D := by
    grw [rank, Nat.cast_mul, Nat.cast_mul, Nat.cast_two, two_mul_le_exp, le_exp_log (finrank ℚ K),
      ← exp_add]
  have card_le : card κ ≤ D :=
    rank_le.trans' (mod_cast by nlinarith [finrank_pos (R := ℚ) (M := K)])
  let f := N.conjugates.comp N.lattice.subtype
  let R := exp (s - log (rootDiscr K)) / D
  have dual (c) (small : ‖c‖ ≤ R) (integer : ∀ u, ⟪c, f u⟫ ∈ (AddSubgroup.zmultiples (1 : ℝ))) : ⟪c, f g⟫ = 0 := by
    have norm_le : card κ * ‖c‖ ≤ exp (s - log (rootDiscr K)) := by
      grw [card_le, small, mul_div_cancel₀ _ (by positivity)]
    obtain ⟨φ, short, trace_eq⟩ := N.exists_isFormOfHeightLE_trace_eq_inner integer norm_le
    calc ⟪c, f g⟫ = (Algebra.trace ℚ K) (φ (m • x)) := (trace_eq _).symm
      _ = 0 := by simp [killed φ short]
  have sum : g ∈ AddSubgroup.closure {u | ‖f u‖ ≤ 3 * (D ^ 3 / R)} :=
    f.mem_closure_of_dual rank_le (by positivity) (by positivity) dual
  have loss_le : 3 * (D ^ 3 / R) ≤ exp t := calc
    _ = (2 + 1) * exp (log (rootDiscr K) - s) * D ^ 4 := by
      rw [← neg_sub, exp_neg]
      simp [R, D, field]
      ring
    _ ≤ exp t := by
      grw [add_one_le_exp, ← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp, Nat.cast_ofNat]
      linarith
  let S := (span F {u | N.IsShort t u}).toAddSubgroup.comap N.lattice.subtype
  have short : {u | ‖f u‖ ≤ 3 * (D ^ 3 / R)} ⊆ S := fun u le ↦
    subset_span (N.isShort_of_norm_conjugates_le u.2 (le.trans loss_le))
  have multiple : m • x ∈ span F {u | N.IsShort t u} := S.closure_le.2 short sum
  rwa [← Int.cast_smul_eq_zsmul F, smul_mem_iff _ (mod_cast ne)] at multiple
theorem mem_span_isShort {W : Type*} [AddCommGroup W] [Module K W] (p : W →ₗ[K] V)
    {T : Submodule K W} {y : W} (hy : y ∈ T)
    (killed : ∀ φ, N.IsFormOfHeightLE (T.map p) s φ → φ (p y) = 0)
    (ht : (card κ + 1) * logDegreeRootDiscr K ≤ s + t) :
    y ∈ span K {u ∈ T | N.IsShort t (p u)} := by
  let q := p.submoduleMap T
  have image : q ⟨y, hy⟩ ∈ span K {u | (N.restrict (T.map p)).IsShort t u} := by
    refine mem_span_isShort_of_le _ K (s := s) (fun φ short ↦ ?_) ?_
    · obtain ⟨φ, rfl⟩ := φ.exists_extend
      exact killed φ (by simpa [IsFormOfHeightLE] using short)
    · grw [← ht, logDegreeRootDiscr]
      nlinarith [log_natCast_nonneg (finrank ℚ K), log_rootDiscr_nonneg K,
        (card κ).cast_nonneg (α := ℝ)]
  rw [← mem_comap, ← span_preimage_eq ⟨0, by simp [IsShort, exp_nonneg]⟩
    fun u _ ↦ p.submoduleMap_surjective T u] at image
  refine span_mono ?_ (apply_mem_span_image_of_mem_span T.subtype image)
  exact Set.image_subset_iff.2 fun u short ↦ ⟨u.2, short⟩
end AdelicNorm
end NumberField
end

-- Lib.Padic.Ring.WittValuation
section
open RingHom
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
  {O : ValuationSubring K}
instance {R : Type} [CommRing R] [CharP R p] :
    IsLocalHom (WittVector.constantCoeff (p := p) (R := R)) :=
  ⟨fun _ unit ↦ (WittVector.mkUnit unit.unit_spec.symm).isUnit⟩
instance {R S : Type} [CommRing R] [CommRing S] [CharP R p] (π : R →+* S) [IsLocalHom π] :
    IsLocalHom (WittVector.map (p := p) π) :=
  ⟨fun x unit ↦ isUnit_of_map_unit (π.comp WittVector.constantCoeff) x
    (unit.map WittVector.constantCoeff)⟩
instance : PerfectRing O p := .ofSurjective O p fun a ↦ by
  obtain ⟨b, hb⟩ := surjective_frobenius K p a
  refine ⟨⟨b, (O.valuation_le_one_iff b).1 ?_⟩, Subtype.ext hb⟩
  rw [← pow_le_one_iff (NeZero.ne p), ← map_pow, ← frobenius_def, hb]
  exact O.valuation_le_one a
instance {R : Type} [CommRing R] [IsDomain R] [CharP R p] [PerfectRing R p] :
    PerfectRing (FractionRing R) p := .ofSurjective _ p fun x ↦ by
  obtain ⟨a, b, -, rfl⟩ :=
    (surjective_frobenius R p).exists₂.1 (IsFractionRing.div_surjective (A := R) x)
  exact ⟨algebraMap R _ a / algebraMap R _ b, by simp [frobenius_def]⟩
namespace WittVector
variable {R n : Type} [CommRing R] [IsDomain R] [ValuationRing R] [Algebra R K] [IsFractionRing R K]
  [CharP R p] [PerfectRing R p] [Fintype n] [DecidableEq n]
omit [PerfectRing K p] in
theorem mem_range_of_map_frobenius_eq {c M M' : Matrix n n (WittVector p K)} (hM : M ∈ (Subring.matrix (n := n) (RingHom.range (map (p := p) (algebraMap R K)))))
    (hM' : M' ∈ (Subring.matrix (n := n) (RingHom.range (map (p := p) (algebraMap R K))))) (eq : c.map frobenius = M * c * M') : c ∈ (Subring.matrix (n := n) (RingHom.range (map (p := p) (algebraMap R K)))) := by
  let v := ValuationRing.valuation R K
  have integral {x} : v x ≤ 1 ↔ x ∈ (algebraMap R K).range := ValuationRing.mem_integer_iff ..
  suffices components : ∀ m i j, v ((c i j).coeff m) ≤ 1 from
    fun i j ↦ mem_range_map_iff.2 fun m ↦ integral.1 (components m i j)
  intro m i j
  induction m using Nat.strong_induction_on generalizing i j with | _ m ih
  have : Nonempty n := ⟨i⟩
  obtain ⟨⟨r, s⟩, largest⟩ := Finite.exists_max fun q : n × n ↦ v ((c q.1 q.2).coeff m)
  set x := (c r s).coeff m
  refine (largest (i, j)).trans (le_of_not_gt fun pole : 1 < v x ↦ ?_)
  let S := coeffSubring p (m + 1) (algebraMap R K).range
  have mem_iff {w} : w ∈ S ↔ ∀ d ≤ m, v (w.coeff d) ≤ 1 := by
    simp only [S, mem_coeffSubring, integral, Nat.lt_succ_iff]
  have constants {N} (mem : N ∈ (Subring.matrix (n := n) (RingHom.range (map (p := p) (algebraMap R K))))) : N ∈ S.matrix :=
    fun k l ↦ mem_coeffSubring.2 fun d _ ↦ mem_range_map_iff.1 (mem k l) d
  obtain ⟨t, small, ht⟩ : ∃ t, v t ≤ 1 ∧ t ^ p ^ m = x⁻¹ := by
    obtain ⟨t, ht⟩ := (iterateFrobeniusEquiv R p m).surjective.exists.1
      (integral.1 ((map_inv₀ v x).trans_le (inv_le_one_of_one_le₀ pole.le)))
    exact ⟨_, integral.2 ⟨t, rfl⟩, (map_pow ..).symm.trans ht⟩
  have scaled : teichmuller p t • c ∈ S.matrix := fun k l ↦ mem_iff.2 fun d le ↦ by
    rw [Matrix.smul_apply, smul_eq_mul, coeff_teichmuller_mul, map_mul]
    obtain lt | rfl := le.lt_or_eq
    · grw [map_pow, small, ih d lt, one_pow, one_mul]
    · grw [ht, map_inv₀, largest (k, l), inv_mul_le_one]
  have image : teichmuller p t • c.map frobenius ∈ S.matrix := by
    simpa [eq] using mul_mem (mul_mem (constants hM) scaled) (constants hM')
  have power : v x ^ p ≤ v x := by
    simpa [coeff_teichmuller_mul, coeff_frobenius_charP, ht, inv_mul_le_one₀ pole.pos] using
      mem_iff.1 (image r s) m le_rfl
  exact (lt_self_pow₀ pole (Fact.out : p.Prime).one_lt).not_ge power
theorem exists_eq_mul_of_frobenius_eq {ω a x w : WittVector p R} (ne : constantCoeff ω ≠ 0)
    (hω : frobenius ω = x * ω) (ha : frobenius a = w * x * a) :
    ∃ c, a = ω * c ∧ frobenius c = w * c := by
  let j := algebraMap R (FractionRing R)
  have unit : IsUnit (map j ω) := isUnit_of_coeff_zero_ne_zero _ (by simpa [j] using ne)
  obtain ⟨c, eq⟩ := unit.dvd (a := map j a)
  have eigen : frobenius c = map j w * c := (unit.map frobenius).mul_left_cancel <| by
    rw [← map_mul, ← eq, frobenius_map, frobenius_map, ha, hω, map_mul, map_mul, map_mul, eq]
    ring
  obtain ⟨c, rfl⟩ : c ∈ (map j).range :=
    mem_range_of_map_frobenius_eq (c := .of fun _ _ : Unit ↦ c) (M := .of fun _ _ ↦ map j w)
      (fun _ _ ↦ ⟨w, rfl⟩) (one_mem _) (Matrix.ext (by simp [eigen, Matrix.mul_apply])) () ()
  simp only [frobenius_map, ← map_mul, (map_injective j (IsFractionRing.injective ..)).eq_iff] at *
  exact ⟨c, eq, eigen⟩
end WittVector
end
end
