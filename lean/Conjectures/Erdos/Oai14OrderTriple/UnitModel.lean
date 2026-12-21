import Conjectures.Erdos.Oai14OrderTriple.Accounts3
import Conjectures.Erdos.Oai14OrderTriple.Residual2

/-
SPDX-License-Identifier: Apache-2.0
A finite mesh on the consecutive frequency intervals from one to the cutoff.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
def edge (i : ℕ) : ℝ := (i:ℝ)+1
lemma edge_pos (i : ℕ) : 0 < edge i := by unfold edge; positivity
lemma edge_add (i : ℕ) : edge (i+1) = edge i + 1 := by simp [edge]

def grid (N : ℕ) : Mesh (Fin N) where
  step i := log (edge (i.val+1)) - log (edge i.val)
  pos i := sub_pos.mpr (log_lt_log (edge_pos _) (by rw [edge_add]; linarith))

lemma prefix_formula (F : ℕ → ℝ) (i : Fin N) :
    ∑ j : Fin N with j < i, F j.val = ∑ j ∈ range i.val, F j := by
  apply sum_bij (fun j _ => j.val)
  · exact fun j hj => mem_range.mpr (mem_filter.mp hj).2
  · exact fun _ _ _ _ he => Fin.ext he
  · intro j hj
    have hj' := mem_range.mp hj
    exact ⟨⟨j,hj'.trans i.isLt⟩,mem_filter.mpr ⟨mem_univ _,hj'⟩,rfl⟩
  exact fun _ _ => rfl

lemma first_grid (i : Fin N) : (grid N).first i = log (edge i.val) := by
  rw [Mesh.first,frontSum]
  change ∑ j : Fin N with j < i, (log (edge (j.val+1))-log (edge j.val)) = _
  rw [prefix_formula (fun j => log (edge (j+1))-log (edge j)),
    sum_range_sub (fun j => log (edge j))]
  simp [edge]

def units (N : ℕ) := tile (grid N) 0

lemma units_lo (i : Fin N) : (units N i).lo = edge i.val := by
  change exp (0 + (grid N).first i) = _
  rw [zero_add,first_grid,exp_log (edge_pos _)]

lemma units_hi (i : Fin N) : (units N i).hi = edge (i.val+1) := by
  change exp ((0+(grid N).first i)+(log (edge (i.val+1))-log (edge i.val))) = _
  rw [zero_add,first_grid,add_sub_cancel,exp_log (edge_pos _)]

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
The finite unit mesh fills the complete half-open interval of interest.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
lemma edge_mono : StrictMono edge := by
  intro i j h
  exact add_lt_add_left (Nat.cast_lt.mpr h) _

lemma units_mem (i : Fin N) : t ∈ units N i ↔ edge i.val ≤ t ∧ t < edge (i.val+1) := by
  change (units N i).lo ≤ t ∧ t < (units N i).hi ↔ _
  rw [units_lo,units_hi]

lemma units_inside (hN : 0 < N) : Inside (units N) 1 (edge N) where
  start := one_pos
  edge := by simp [edge,hN]
  fit i t ht := by
    obtain ⟨h,k⟩ := (units_mem i).mp ht
    exact ⟨le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) h,
      k.trans_le (edge_mono.monotone i.isLt)⟩

lemma units_cover (h : 1 ≤ t) (ht : t < edge N) : ∃ i : Fin N, t ∈ units N i := by
  have h₀ : 0 ≤ t-1 := sub_nonneg.mpr h
  have h₁ : ⌊t-1⌋₊ < N := (Nat.floor_lt h₀).mpr (by unfold edge at ht; linarith)
  refine ⟨⟨_,h₁⟩,(units_mem _).mpr ?_⟩
  rw [edge_add]
  unfold edge
  constructor <;> linarith [Nat.floor_le h₀,Nat.lt_floor_add_one (t-1)]

lemma units_apart (N : ℕ) : Apart (units N) := tile_apart' _ _

lemma units_width :
    ∑ i, (units N i).width = 1 - 1/edge N := by
  simp only [Band.width,units_lo,units_hi]
  rw [Fin.sum_univ_eq_sum_range (fun j => 1/edge j - 1/edge (j+1)),
    sum_range_sub' (fun j => 1/edge j)]
  simp [edge]

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
The reciprocal-integer period condition that prevents a jump inside a unit band.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
def FixedJump (c a : ℝ) := ∃ m r : ℕ, 0 < m ∧ c = (m:ℝ)⁻¹ ∧ a = r*c

lemma fixed_stair {c a : ℝ} (h : FixedJump c a) {j : ℕ} (hj : (j:ℝ) ≤ t)
    (ht : t < j+1) : stair c a t = stair c a j := by
  obtain ⟨m,r,hm,rfl,rfl⟩ := h
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have he (x : ℝ) : (m:ℝ)⁻¹*x+r*(m:ℝ)⁻¹ = (x+r)/m := by rw [div_eq_inv_mul,mul_add,mul_comm _ (r:ℝ)]
  simp only [stair,he]
  congr 1
  apply le_antisymm
  · rw [Nat.le_floor_iff (by positivity : 0 ≤ ((j:ℝ)+r)/m)]
    have hh := (le_div_iff₀ hm').mp (Nat.floor_le (show 0 ≤ (t+r)/m by
      exact div_nonneg (add_nonneg ((Nat.cast_nonneg _).trans hj) (Nat.cast_nonneg _)) hm'.le))
    rw [le_div_iff₀ hm']
    have h' : ((⌊(t+r)/m⌋₊*m:ℕ):ℝ) < ((j+r+1:ℕ):ℝ) := by push_cast; linarith
    exact_mod_cast Nat.le_of_lt_succ (Nat.cast_lt.mp h')
  exact Nat.floor_mono (div_le_div_of_nonneg_right (by gcongr) hm'.le)

lemma fixed_zero {c a : ℝ} (h : FixedJump c a) (ha : a < 1)
    (ht : 0 ≤ t) (hu : t < 1) : stair c a t = 0 := by
  rw [fixed_stair h (j:=0) (by simpa) (by simpa),Nat.cast_zero,stair]
  simp [Nat.floor_eq_zero.mpr ha]

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Carry building blocks with exact discretization on the unit grid.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
structure Pulse (M : ℕ) [Fact M.Prime] where
  u : ℝ
  v : ℝ
  z : ZMod M
  hu : 0 < u
  hv : 0 < v
  plus : ∀ x : UnitsM M, FixedJump (u+v) (phase (z*x.val))
  left : ∀ x : UnitsM M, FixedJump u (phase (z*x.val))
  right : FixedJump v 0

namespace Pulse
variable (P : Pulse M) (x : UnitsM M)

def signal (t : ℝ) (x : UnitsM M) := Torus.pattern P.u P.v P.z t x

lemma binary (ht : 0 ≤ t) : P.signal t x = 0 ∨ P.signal t x = 1 :=
  digit_binary P.hu P.hv (phase_mem _).1 ht

lemma tested : Test (fun t => P.signal t x) := test_digit P.hu P.hv (phase_mem _)

lemma below (ht : 0 ≤ t) (hu : t < 1) : P.signal t x = 0 := by
  unfold signal Torus.pattern Carry.digit
  rw [fixed_zero (P.plus x) (phase_mem _).2 ht hu,
      fixed_zero (P.left x) (phase_mem _).2 ht hu,fixed_zero P.right zero_lt_one ht hu]
  ring

lemma constant (i : ℕ) (ht : edge i ≤ t) (hu : t < edge (i+1)) :
    P.signal t x = P.signal (edge i) x := by
  rw [edge_add] at hu
  rw [show edge i = ((i+1:ℕ):ℝ) from by simp [edge]] at ht hu ⊢
  unfold signal Torus.pattern Carry.digit
  rw [fixed_stair (P.plus x) ht hu,fixed_stair (P.left x) ht hu,fixed_stair P.right ht hu]

def count (i : ℕ) (x : UnitsM M) := if P.signal (edge i) x = 1 then 1 else 0

lemma count_le (i : ℕ) : P.count i x ≤ 1 := by unfold count; split <;> simp

lemma count_val (i : ℕ) : (P.count i x:ℝ) = P.signal (edge i) x := by
  rcases P.binary x (edge_pos i).le with h|h <;> simp [count,h]
end Pulse

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Changing a root label multiplies the phase coefficient and preserves the mesh.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
def Pulse.rotate (x : UnitsM M) : Pulse M where
  u := P.u
  v := P.v
  z := P.z*x.val
  hu := P.hu
  hv := P.hv
  plus y := by rw [mul_assoc]; exact P.plus (x*y)
  left y := by rw [mul_assoc]; exact P.left (x*y)
  right := P.right

lemma Pulse.rotate_count (x y : UnitsM M) (i : ℕ) :
    (P.rotate x).count i y = P.count i (x*y) := by
  simp only [Pulse.count,Pulse.signal,Torus.pattern,Pulse.rotate,mul_assoc,Units.val_mul]
  rfl

abbrev Stream (K : Type) [Field K] [NumberField K] := ℕ → Gal(K/ℚ) → ℝ

def cut (N : ℕ) (a : Stream K) : Profile K (Fin N) := fun i => a i.val
def Pulse.flow : Stream K := fun i σ => P.count i (Torus.shade hζ σ)
def Pulse.stream (t : ℝ) (σ : Gal(K/ℚ)) := P.signal t (Torus.shade hζ σ)

lemma Pulse.cut_rotate (g : Gal(K/ℚ)) :
    cut N ((P.rotate (Torus.shade hζ g)).flow hζ) = movedBy g (cut N (P.flow hζ)) := by
  ext i σ
  simp only [cut,flow,Pulse.rotate_count,movedBy,shade_mul]

lemma Pulse.encoded : Encoded (units N) hζ (cut N (P.flow hζ))
    (Torus.clip P.u P.v P.z (edge N)) where
  atBand i t ht := by
    obtain ⟨h₁,h₂⟩ := (units_mem i).mp ht
    have hd := h₂.trans_le (edge_mono.monotone i.isLt)
    funext σ
    rw [Torus.clip,ite_eq_left hd]
    exact (P.count_val _ _).trans (P.constant _ _ h₁ h₂).symm
  away t ht h := by
    rw [Torus.clip]
    split
    next hd =>
      have hu : t < 1 := lt_of_not_ge fun hu => (not_exists.mpr h) (units_cover hu hd)
      exact funext fun x => P.below x ht.le hu
    rfl

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Unit-step profiles with a global test function for the carry pairing.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
structure Reads (a : Stream K) (y : ℝ → Gal(K/ℚ) → ℝ) : Prop where
  tested : ∀ σ, Test (fun t => y t σ)
  recorded : ∀ i t, edge i ≤ t → t < edge (i+1) → a i = y t

def Probed (a : Stream K) := ∃ y, Reads a y

lemma Pulse.reads : Reads (P.flow hζ) (P.stream hζ) where
  tested _ := P.tested _
  recorded i _ hl hr :=
    funext fun _ => (P.count_val _ i).trans (P.constant _ _ hl hr).symm

lemma Pulse.probed : Probed (P.flow hζ) := ⟨_,P.reads hζ⟩

def truncate (N : ℕ) (y : ℝ → Gal(K/ℚ) → ℝ) (t : ℝ) :=
  if t ∈ Set.Ico 1 (edge N) then y t else 0

lemma Reads.records {a : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ} (h : Reads a y)
    (hn : 0 < N) : Records (units N) (cut N a) (truncate N y) where
  agree i t ht := by
    obtain ⟨h₁,h₂⟩ := (units_mem i).mp ht
    rw [truncate,ite_eq_left (show t ∈ Set.Ico 1 (edge N) from (units_inside hn).fit i t ht)]
    exact h.recorded i.val t h₁ h₂
  off t _ ht := by
    have he : t ∉ Set.Ico 1 (edge N) := fun h => (not_exists.mpr ht) (units_cover h.1 h.2)
    exact ite_eq_right he

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
First increase the common cutoff, then test every local model at sufficiently large prime sets.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
structure Trial (K : Type) [Field K] [NumberField K] where
  n : ℕ
  model : ∀ v : FinPlace K, Mosaic v.resPrime (units n)
  primes : Finset Nat.Primes

def trials (K : Type) [Field K] [NumberField K] : Filter (Trial K) where
  sets := {s | ∀ᶠ n in atTop, ∀ V : ∀ v : FinPlace K, Mosaic v.resPrime (units n),
    ∀ᶠ Q in atTop, (⟨n,V,Q⟩ : Trial K) ∈ s}
  univ_sets := Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => trivial
  sets_of_superset h h' :=
    h.mono fun _ a V => (a V).mono fun _ z => h' z
  inter_sets h h' :=
    (h.and h').mono fun _ a V => (a.1 V).and (a.2 V)

lemma test_trials {p : Trial K → Prop} :
    (∀ᶠ s in trials K, p s) ↔
      ∀ᶠ n in atTop, ∀ V : ∀ v : FinPlace K, Mosaic v.resPrime (units n),
      ∀ᶠ Q in atTop, p ⟨n,V,Q⟩ := Iff.rfl

lemma trial_size : Tendsto (fun s : Trial K => s.n) (trials K) atTop :=
  tendsto_atTop.2 fun n => test_trials.mpr
    ((eventually_ge_atTop n).mono fun _ h _ => Eventually.of_forall fun _ => h)

lemma edge_limit : Tendsto edge atTop atTop :=
  tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

variable [IsGalois ℚ K]
def energy (a b : Stream K) (s : Trial K) :=
  augmented s.model ground hζ s.primes (cut s.n a) (cut s.n b)

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Apply the exact null-pair formula on the common unit mesh and pass to the cutoff limit.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
variable [IsTotallyComplex K]

lemma read_pair (ha : Reads a y) (hn : 0 < N)
    (V : ∀ v : FinPlace K, Mosaic v.resPrime (units N)) :
    ∀ᶠ Q in atTop, energy hζ a (P.flow hζ) ⟨N,V,Q⟩ =
      pairLimit hζ y P.u P.v P.z 1 (edge N) := by
  change ∀ᶠ Q in atTop, augmented V ground hζ Q (cut N a) (cut N (P.flow hζ)) = _
  apply null_pair (a:=cut N a) (b:=cut N (P.flow hζ)) (w:=truncate N y)
    (y:=y) (u:=P.u) (s:=P.v) (z:=P.z) (hζ:=hζ) (units_inside hn) V ground (units_apart N)
    (ha.records hn) ha.tested _ P.hu P.hv (P.encoded hζ)
  exact fun _ ht => ite_eq_left ht

def Negligible (a b : Stream K) := Tendsto (energy hζ a b) (trials K) (𝓝 0)

lemma Probed.pair (ha : Probed a) : Negligible hζ a (P.flow hζ) := by
  obtain ⟨y,hy⟩ := ha
  have h := (pair_limit hζ hy.tested P.hu P.hv P.z one_pos).comp
    (edge_limit.comp (trial_size (K:=K)))
  apply h.congr'
  rw [EventuallyEq,test_trials]
  filter_upwards [eventually_gt_atTop 0] with n hn
  intro V
  filter_upwards [read_pair hζ P hy hn V] with Q hQ using hQ.symm

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
The bilinear and symmetric structure remains exact in every trial.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
lemma energy_law (s : Trial K) : Law (fun a b => energy hζ a b s) where
  symm a b := (law_augmented s.model ground hζ s.primes).symm (cut _ a) (cut _ b)
  lin a b c x := (law_augmented s.model ground hζ s.primes).lin (cut _ a) (cut _ b) (cut _ c) x

lemma energy_symm (a b : Stream K) : energy hζ a b = energy hζ b a :=
  funext fun s => (energy_law hζ s).symm a b

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Additive linearity of trial energies for families of profiles.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
variable {I : Type}
lemma energy_sum (s : Finset I) (f : I → Stream K) (b : Stream K) (x : Trial K) :
    energy hζ (∑ i ∈ s, f i) b x = ∑ i ∈ s, energy hζ (f i) b x :=
  (energy_law hζ x).sum s f b

lemma energy_scale (a b : Stream K) (r : ℝ) (s : Trial K) :
    energy hζ (r • a) b s = r*energy hζ a b s :=
  (energy_law hζ s).scale a b r

lemma energy_double (a b : Stream K) (s : Trial K) :
    energy hζ (a+b) (a+b) s = energy hζ a a s + 2*energy hζ a b s + energy hζ b b s :=
  (energy_law hζ s).double a b

lemma energy_square (a : Stream K) (r : ℝ) (s : Trial K) :
    energy hζ (r • a) (r • a) s = r^2 * energy hζ a a s :=
  (energy_law hζ s).square a r

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Close vanishing pairings under linear combinations at the common cutoff.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
variable {I : Type} {hζ : IsPrimitiveRoot ζ M}
lemma Negligible.symm (h : Negligible hζ a b) : Negligible hζ b a := by
  rwa [Negligible,energy_symm]

lemma Negligible.scale (r : ℝ) (h : Negligible hζ a b) : Negligible hζ (r • a) b := by
  unfold Negligible at *
  rw [show energy hζ (r • a) b = fun s => r*energy hζ a b s from funext (energy_scale hζ a b r)]
  simpa only [mul_zero] using h.const_mul r

lemma Negligible.sum (s : Finset I) {g : I → Stream K}
    (h : ∀ i ∈ s, Negligible hζ (g i) b) :
    Negligible hζ (∑ i ∈ s, g i) b := by
  have H := tendsto_finsetSum s (f:=fun i => energy hζ (g i) b)
    (a:=fun _ => (0:ℝ)) h
  unfold Negligible
  rw [show energy hζ (∑ i ∈ s, g i) b = fun x => ∑ i ∈ s, energy hζ (g i) b x from
    funext (energy_sum hζ s g b)]
  simpa using H

def Decays (hζ : IsPrimitiveRoot ζ M) (a : Stream K) :=
  ∀ b, Probed b → Negligible hζ a b

def Generated (hζ : IsPrimitiveRoot ζ M) (a : Stream K) :=
  ∀ b, Decays hζ b → Negligible hζ a b

lemma Probed.generated (h : Probed a) : Generated hζ a :=
  fun _ hb => (hb _ h).symm

lemma Pulse.decays [IsTotallyComplex K] (hζ : IsPrimitiveRoot ζ M) :
    Decays hζ (P.flow hζ) := fun _ hb => (hb.pair hζ P).symm

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Vanishing and admissibility are preserved by finite weighted sums.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
variable {I : Type} {hζ : IsPrimitiveRoot ζ M}

structure Faded (hζ : IsPrimitiveRoot ζ M) (a : Stream K) : Prop where
  decays : Decays hζ a
  generated : Generated hζ a

lemma Faded.sum (s : Finset I) {f : I → Stream K} (g : I → ℝ)
    (h : ∀ i, Faded hζ (f i)) :
    Faded hζ (∑ i ∈ s, g i • f i) :=
  ⟨fun b hb => Negligible.sum s fun i _ => ((h i).decays b hb).scale (g i),
   fun b hb => Negligible.sum s fun i _ => ((h i).generated b hb).scale (g i)⟩

lemma Pulse.faded [IsTotallyComplex K] (hζ : IsPrimitiveRoot ζ M) : Faded hζ (P.flow hζ) :=
  ⟨P.decays hζ,(P.probed hζ).generated⟩

lemma Faded.zero_energy (h : Faded hζ a) : Negligible hζ a a := h.generated _ h.decays

lemma Faded.perturb (h : Faded hζ a) (hb : Generated hζ b) :
    Tendsto (fun s => energy hζ (a+b) (a+b) s - energy hζ b b s) (trials K) (𝓝 0) := by
  have he := (hb a h.decays).symm
  have hh := h.zero_energy
  unfold Negligible at he hh
  simpa only [energy_double,add_sub_cancel_right,mul_zero,add_zero] using hh.add (he.const_mul 2)

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Discard the nonnegative raw term to get an upper bound independent of the local models.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {α : Type} [Fintype α] {f : α → Band} {Q R : Finset Nat.Primes}
open OrderTriple.Relief
def frameFee (hζ : IsPrimitiveRoot ζ M) (f : α → Band) (x y : Profile K α) (v : FinPlace K) :=
  v.place.weight*(2*levy v (ground v) * inner f x y + added (ground v) hζ f x y)

def majorant (hζ : IsPrimitiveRoot ζ M) (f : α → Band) (Q : Finset Nat.Primes)
    (x y : Profile K α) :=
  realForm f x y + Torus.joint f x y + ∑ v ∈ places K Q, frameFee hζ f x y v

lemma augmented_le (V : ∀ v : FinPlace K, Mosaic v.resPrime f)
    {x : Profile K α} (hx : 0 ≤ x) :
    augmented V ground hζ Q x x ≤ majorant hζ f Q x x := by
  refine add_le_add le_rfl (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ v.place.weight_pos.le)
  exact sub_le_self _ (raw_nn _ _ hx)

lemma law_majorant : Law (majorant hζ f Q) where
  symm x y := by
    simp only [majorant,real_sym f x y,(law_joint f).symm x y,frameFee,(law_inner f).symm x y,
      added_sym _ hζ f x y]
  lin x y z r := by
    simp only [majorant,real_lin,(law_joint f).lin,frameFee,(law_inner f).lin,added,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,add_mul,mul_assoc,sum_add_distrib,
      mul_left_comm r,mul_sum]
    ring

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Finite support for all positive local contributions, uniformly over all frequency grids.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {α : Type} [Fintype α] {f : α → Band} {Q R : Finset Nat.Primes}
open OrderTriple.Relief
def cleared (M : ℕ) (v : FinPlace K) :=
  v.resPrime.val ≠ M ∧ levy v (ground v) = 0 ∧
    ∀ σ τ, Torus.force v ((ground v).prism K) 0 0 σ τ = 0

lemma supporting_places (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (M : ℕ) [Fact M.Prime] :
    ∃ R : Finset Nat.Primes, ∀ v : FinPlace K, v ∉ places K R → cleared M v := by
  let A := fun v : FinPlace K => levy v (ground v) = 0 ∧
    ∀ σ τ, Torus.force v ((ground v).prism K) 0 0 σ τ = 0
  have h : ∀ᶠ v in cofinite, A v := by
    filter_upwards [levy_zero (K:=K),
      eventually_all.mpr fun σ => eventually_all.mpr fun τ => eventual_zero (K:=K) σ τ]
      with v hl hf
    exact ⟨hl _,fun σ τ => hf σ τ _⟩
  have hf : {v : FinPlace K | ¬A v}.Finite := h
  refine ⟨insert ⟨M,Fact.out⟩ (hf.toFinset.image FinPlace.resPrime),fun v hv => ?_⟩
  refine ⟨fun he => hv (mem_places.mpr ?_),of_not_not fun hn => hv (mem_places.mpr (mem_insert_of_mem (mem_image_of_mem _ (hf.mem_toFinset.mpr hn))))⟩
  rw [show v.resPrime = (⟨M,Fact.out⟩:Nat.Primes) from Subtype.ext he]
  exact mem_insert_self ..

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Truncate sums exactly to the core whenever the outer values vanish.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {α : Type} [Fintype α] {f : α → Band} {Q R : Finset Nat.Primes}
open OrderTriple.Relief
def OnCore (B : ℕ) (x : Stream K) := ∀ i : ℕ, B ≤ i → x i = 0

lemma to_core (hn : B ≤ N) (F : Fin N → ℝ) (hf : ∀ i, B ≤ i.val → F i = 0) :
    ∑ i, F i = ∑ i : Fin B, F (i.castLE hn) := by
  have he : ∑ i, F i = ∑ i with i.val < B, F i :=
    (sum_subset (filter_subset _ _) (fun i _ hi => hf i (le_of_not_gt fun h =>
      hi (mem_filter.mpr ⟨mem_univ _,h⟩)))).symm
  rw [he,eq_comm]
  refine sum_bij (fun i _ => i.castLE hn) (fun i _ => mem_filter.mpr ⟨mem_univ _,i.isLt⟩)
    (fun i _ j _ h => Fin.ext (congrArg (@Fin.val N) h)) ?_ (fun _ _ => rfl)
  exact fun i hi => ⟨⟨i.val,(mem_filter.mp hi).2⟩,mem_univ _,rfl⟩

lemma units_prefix (hn : B ≤ N) (i : Fin B) : units N (i.castLE hn) = units B i := by
  apply Band.ext <;> simp only [units_lo,units_hi,Fin.val_castLE]

omit [IsGalois ℚ K] in
lemma cut_prefix (hn : B ≤ N) (a : Stream K) (i : Fin B) :
    cut N a (i.castLE hn) = cut B a i := rfl

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
All parts of the majorant ignore zero rows beyond the fixed core.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {α : Type} [Fintype α] {f : α → Band} {Q R : Finset Nat.Primes}
open OrderTriple.Relief
omit [IsGalois ℚ K] in
lemma real_prefix (hn : B ≤ N) (ha : OnCore B a) :
    realForm (units N) (cut N a) (cut N a) = realForm (units B) (cut B a) (cut B a) := by
  refine expect_congr rfl fun φ _ => sum_congr rfl fun σ _ => ?_
  rw [to_core hn]
  · refine sum_congr rfl fun i _ => ?_
    rw [cut_prefix,units_prefix,bandBill,bandBill]
    congr 3
    refine sum_congr rfl fun ρ _ => ?_
    rw [to_core hn]
    · simp only [cut_prefix,units_prefix]
    exact fun j hj => by simp [cut,ha j.val hj]
  exact fun i hi => by simp [cut,ha i.val hi]

omit [IsGalois ℚ K] in
lemma joint_prefix (hn : B ≤ N) (ha : OnCore B a) :
    Torus.joint (units N) (cut N a) (cut N a) =
    Torus.joint (units B) (cut B a) (cut B a) := by
  have hm : Torus.mass (units N) (cut N a) = Torus.mass (units B) (cut B a) := by
    rw [Torus.mass,to_core hn]
    · simp only [cut_prefix,units_prefix,Torus.mass]
    exact fun i hi => by simp [cut,ha i.val hi]
  have hl : Torus.length (units N) (cut N a) = Torus.length (units B) (cut B a) := by
    rw [Torus.length,to_core hn]
    · simp only [cut_prefix,units_prefix,Torus.length]
    exact fun i hi => by simp [cut,ha i.val hi]
  rw [Torus.joint,hm,hl,Torus.joint]

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
The majorant is eventually constant in the prime cutoff.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {α : Type} [Fintype α] {f : α → Band} {Q R : Finset Nat.Primes}
open OrderTriple.Relief
lemma cleared_fee (v : FinPlace K) (hv : cleared M v) (x y : Profile K α) :
    frameFee hζ f x y v = 0 := by
  have hb (σ τ) : Torus.bump v (ground v) hζ σ (Torus.shade hζ τ) = 0 := by
    simp [Torus.bump,Torus.cap,hv.1,classMass,hv.2.2]
  simp [frameFee,hv.2.1,added,defect,hb]

lemma freeze_core (hR : ∀ v : FinPlace K, v ∉ places K R → cleared M v)
    (x y : Profile K α) (hq : R ⊆ Q) :
    majorant hζ f Q x y = majorant hζ f R x y := by
  unfold majorant
  congr 1
  refine (sum_subset ?_ (fun v _ hv => cleared_fee hζ v (hR v hv) x y)).symm
  intro v hv
  exact mem_places.mpr (hq (mem_places.mp hv))

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Reduce every core majorant to the same finite-dimensional form.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {α : Type} [Fintype α] {f : α → Band} {Q R : Finset Nat.Primes}
open OrderTriple.Relief
lemma fee_prefix (hn : B ≤ N) (ha : OnCore B a) (v : FinPlace K) :
    frameFee hζ (units N) (cut N a) (cut N a) v =
    frameFee hζ (units B) (cut B a) (cut B a) v := by
  have hi : Torus.inner (units N) (cut N a) (cut N a) =
      Torus.inner (units B) (cut B a) (cut B a) := by
    rw [Torus.inner,to_core hn]
    · simp only [cut_prefix,units_prefix,Torus.inner]
    exact fun i h => by simp [cut,ha i.val h]
  rw [frameFee,frameFee,hi,added,to_core hn]
  · simp only [cut_prefix,units_prefix,added]
  exact fun i h => by simp [cut,ha i.val h]

lemma major_prefix (hn : B ≤ N) (ha : OnCore B a) :
    majorant hζ (units N) Q (cut N a) (cut N a) =
    majorant hζ (units B) Q (cut B a) (cut B a) := by
  simp only [majorant,real_prefix hn ha,joint_prefix hn ha,fee_prefix hζ hn ha]

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
A uniform coefficient bound for a bilinear form on a fixed finite profile space.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {α : Type} [Fintype α] {f : α → Band} {Q R : Finset Nat.Primes}
open OrderTriple.Relief
def pin (j : α × Gal(K/ℚ)) : Profile K α := fun i σ => if j = (i,σ) then 1 else 0

omit [IsGalois ℚ K] in
lemma profile_pins (x : Profile K α) : (∑ j : α × Gal(K/ℚ), x j.1 j.2 • pin j) = x := by
  funext i σ
  simp [pin]

omit [IsGalois ℚ K] in
lemma pin_bound {W : Profile K α → Profile K α → ℝ} (hw : Law W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Profile K α) (s : ℝ), (∀ i σ, |x i σ| ≤ s) →
      W x x ≤ C*s^2 := by
  let U := fun i j : α × Gal(K/ℚ) => |W (pin i) (pin j)|
  refine ⟨∑ i, ∑ j, U i j,sum_nonneg fun i _ => sum_nonneg fun j _ => abs_nonneg _,?_⟩
  intro x s hx
  rw [← profile_pins x,hw.sum,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [hw.symm,hw.sum,sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [hw.scale,hw.symm,hw.scale]
  apply le_trans (le_abs_self _)
  rw [abs_mul,abs_mul,pow_two]
  unfold U
  have hs := (abs_nonneg _).trans (hx i.1 i.2)
  rw [mul_comm |W (pin i) (pin j)|,mul_assoc]
  gcongr <;> apply hx

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Every profile on the finite core pairs negligibly with a decaying stream.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {α : Type} [Fintype α] {f : α → Band} {Q R : Finset Nat.Primes}
open OrderTriple.Relief
def bead (i : ℕ) (σ : Gal(K/ℚ)) : Stream K :=
  fun j ρ => if j = i ∧ ρ = σ then 1 else 0

omit [IsGalois ℚ K] in
lemma bead_probed (i : ℕ) (σ : Gal(K/ℚ)) : Probed (bead i σ) := by
  let y := fun (t : ℝ) (ρ : Gal(K/ℚ)) =>
    if ρ = σ then Carry.block (edge i) (edge (i+1)) t else Carry.block 1 1 t
  refine ⟨y,?_,?_⟩
  · intro ρ
    by_cases h : ρ = σ
    · simp only [y,h,ite_true]; exact test_block (edge_pos _) (edge_pos _)
    simp only [y,h,ite_false]; exact test_block one_pos one_pos
  intro j t hl hr
  funext ρ
  by_cases h : ρ = σ
  · subst ρ
    rcases lt_trichotomy j i with hj|hj|hj
    · have ht := hr.trans_le (edge_mono.monotone hj)
      have ht' := ht.trans (edge_mono (Nat.lt_succ_self _))
      simp [bead,y,Carry.block,Carry.ray,hj.ne,ht.not_ge,ht'.not_ge]
    · subst j; simp [bead,y,Carry.block,Carry.ray,hl,hr.not_ge]
    have ht := (edge_mono.monotone hj).trans hl
    have ht' := (edge_mono hj).le.trans hl
    simp [bead,y,Carry.block,Carry.ray,hj.ne',ht,ht']
  simp [bead,y,h,Carry.block]

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
A uniform quadratic bound on nonnegative streams supported on a fixed core.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {α : Type} [Fintype α] {f : α → Band} {Q R : Finset Nat.Primes}
open OrderTriple.Relief
def Boxed (a : Stream K) (s : ℝ) := ∀ i σ, 0 ≤ a i σ ∧ a i σ ≤ s
def CoreBound (hζ : IsPrimitiveRoot ζ M) (B : ℕ) (C : ℝ) :=
  ∀ a : Stream K, OnCore B a → ∀ s, Boxed a s →
    ∀ᶠ x in trials K, energy hζ a a x ≤ C*s^2

lemma core_quadratic (B : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ CoreBound hζ B C := by
  obtain ⟨R,hR⟩ := supporting_places K M
  obtain ⟨C,hC,h⟩ := pin_bound (law_majorant (f:=units B) (Q:=R) hζ)
  refine ⟨C,hC,fun a ha s hs => test_trials.mpr ?_⟩
  filter_upwards [eventually_ge_atTop B] with N hn
  intro V
  filter_upwards [eventually_ge_atTop R] with Q hQ
  have hp : 0 ≤ cut N a := fun i σ => (hs i.val σ).1
  apply (augmented_le (Q:=Q) hζ V hp).trans
  rw [freeze_core hζ hR _ _ hQ,major_prefix hζ hn ha]
  exact h _ _ fun i σ => (abs_of_nonneg (hs i.val σ).1).trans_le (hs i.val σ).2

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Expand finite cores as linear combinations of single-interval tests.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {α : Type} [Fintype α] {f : α → Band} {Q R : Finset Nat.Primes}
open OrderTriple.Relief
omit [IsGalois ℚ K] in
lemma OnCore.expand (h : OnCore B a) :
    ∑ i ∈ range B, ∑ σ, a i σ • bead i σ = a := by
  funext j ρ
  by_cases he : j < B
  · simp [bead,ite_and,he]
  have he' : a j ρ = 0 := congrFun (h j (le_of_not_gt he)) ρ
  simp [bead,ite_and,he,he']

lemma OnCore.generated (h : OnCore B a) : Generated hζ a := by
  intro b hb
  rw [← h.expand]
  exact Negligible.sum _ fun i _ => Negligible.sum _ fun σ _ =>
    ((hb _ (bead_probed i σ)).symm.scale _)

end OrderTriple.Realization
end
