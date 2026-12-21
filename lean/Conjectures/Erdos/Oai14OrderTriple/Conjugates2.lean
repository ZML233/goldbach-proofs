import Conjectures.Erdos.Oai14OrderTriple.Conjugates
import Conjectures.Erdos.Oai14OrderTriple.Dyadic

/-
SPDX-License-Identifier: Apache-2.0
The single-band shifted carry is supported on the selected side up to the exterior threshold.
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
lemma width_zero (j : ℕ) (ht : t < (M:ℝ)-1) (hp : 0 ≤ t) :
    stair (widthRate M j) 0 t = 0 := by
  have h : widthRate M j ≤ stride M j := (le_add_of_nonneg_left (stride_pos _).le).trans_eq
    (stride_join _)
  rw [stair,Nat.floor_eq_zero.mpr, Nat.cast_zero]
  rw [add_zero]
  exact (mul_le_mul_of_nonneg_right h hp).trans_lt
    (by linarith [stride_small j ht,one_div_pos.mpr (aux_real M)])

lemma stripe_target (x : UnitsM M) (i j : ℕ) (ht : edge i < (M:ℝ)-1) :
    (stripe j x).count i x = if i = j then 1 else 0 := by
  have hz : -(x⁻¹).val*x.val = -1 := by rw [neg_mul,Units.inv_mul]
  have he := (stripe j x).count_val x i
  simp only [Pulse.signal,Torus.pattern,Carry.digit,stripe,hz,stride_join,
    width_zero j ht (edge_pos i).le,stair_first _ ht,edge_mono.le_iff_le] at he
  rcases lt_trichotomy i j with h|h|h
  · rw [ite_eq_right h.ne]
    simp only [ite_false,sub_zero,h.not_ge,show ¬ j+1 ≤ i by omega] at he
    exact_mod_cast he
  · subst i; rw [ite_eq_left rfl]; rw [ite_eq_left (le_refl j),ite_eq_right (Nat.not_succ_le_self j),sub_zero,sub_zero] at he; exact_mod_cast he
  rw [ite_eq_right h.ne']
  simp only [ite_true,sub_self,h.le,show j+1 ≤ i by omega] at he
  exact_mod_cast he

lemma stripe_opposite (x : UnitsM M) (i j : ℕ) (ht : edge i < (M:ℝ)-1) :
    (stripe j x).count i (-x) = 0 := by
  have hz : -(x⁻¹).val*(-x).val = 1 := by
    change -(x⁻¹).val*(-x.val) = 1
    rw [neg_mul_neg,Units.inv_mul]
  have h (k : ℕ) : stair (stride M k) (phase (1:ZMod M)) (edge i) = 0 := by
    rw [stair,phase_one,Nat.floor_eq_zero.mpr (stride_small k ht),Nat.cast_zero]
  have he := (stripe j x).count_val (-x) i
  simp only [sub_zero,Pulse.signal,Torus.pattern,Carry.digit,stripe,hz,stride_join,h,
    width_zero j ht (edge_pos i).le] at he
  exact_mod_cast he

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Two opposite cyclotomic sides and the finite core of prescribed bands.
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
variable {x y : UnitsM M}
abbrev Index (B : ℕ) := Bool × Fin B
abbrev Labels (B : ℕ) := Index B → ℕ
def side (x : UnitsM M) (p : Bool) := if p then x else -x
def paired (x y : UnitsM M) := y = x ∨ y = -x
def signOf (x y : UnitsM M) := decide (y = x)

omit [Fact M.Prime]
lemma side_true (x : UnitsM M) : side x true = x := rfl
lemma side_false (x : UnitsM M) : side x false = -x := rfl
lemma side_neg (x : UnitsM M) (p : Bool) : side x (!p) = -side x p := by
  cases p <;> simp [side]

lemma paired_same (h : paired x y) : side x (signOf x y) = y := by
  by_cases he : y = x
  · simp [signOf,he,side]
  simp [signOf,he,side,(h.resolve_left he).symm]

lemma paired_neg (h : paired x y) : paired x (-y) := by
  rcases h with rfl|rfl <;> simp [paired]

lemma sides_iff (x y : UnitsM M) : paired x y ↔ ∃ p, y = side x p := by
  simp [paired,side,or_comm]

def wide (M B : ℕ) := edge B ≤ (M:ℝ)-1
def localPulse (x : UnitsM M) (j : Index B) := stripe j.2.val (side x j.1)
def extValue (x : UnitsM M) (L : Labels B) (i : ℕ) (y : UnitsM M) :=
  ∑ j, L j * (localPulse x j).count i y

def extStream (x : UnitsM M) (L : Labels B) : Counts K :=
  fun i σ => extValue x L i (Torus.shade hζ σ)

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
The extension interpolates every prescribed core order and vanishes up to the first exterior frequencies.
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
variable {x y : UnitsM M}
lemma side_signal (x : UnitsM M) (j : Index B) (p : Bool) (i : ℕ)
    (ht : edge i < (M:ℝ)-1) :
    (localPulse x j).count i (side x p) = if p = j.1 ∧ i = j.2.val then 1 else 0 := by
  by_cases he : p = j.1
  · rw [he,localPulse,stripe_target _ _ _ ht]; simp
  have hn : p = !j.1 := by cases p <;> cases h : j.1 <;> simp_all
  rw [localPulse,hn,side_neg,stripe_opposite _ _ _ ht,← hn,ite_eq_right (by tauto)]

lemma extension_core (hw : wide M B) (L : Labels B) (i : Fin B) (hy : paired x y) :
    extValue x L i.val y = L (signOf x y,i) := by
  let p := signOf x y
  have ht : edge i.val < (M:ℝ)-1 := (edge_mono i.isLt).trans_le hw
  have hj (j : Index B) : (localPulse x j).count i.val y =
      if (p,i) = j then 1 else 0 := by
    conv_lhs => rw [← paired_same hy]
    rw [side_signal _ _ _ _ ht]
    simp [Prod.ext_iff,p,← Fin.ext_iff]
  simp only [extValue,hj,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true]
  rfl

lemma extension_gap (L : Labels B) (i : ℕ) (hy : paired x y)
    (hi : B ≤ i) (ht : edge i < (M:ℝ)-1) :
    extValue x L i y = 0 := by
  apply sum_eq_zero
  intro j _
  rw [← paired_same hy,side_signal _ _ _ _ ht,ite_eq_right (fun h => (hi.trans_eq h.2).not_gt j.2.isLt),
    mul_zero]

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
The extension is additive, monotone, and consists of a controlled number of binary carries.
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
variable {x y : UnitsM M}
lemma ext_zero (x : UnitsM M) (i : ℕ) (y : UnitsM M) :
    extValue x (0 : Labels B) i y = 0 := by simp [extValue]

lemma ext_add (x : UnitsM M) (L U : Labels B) (i : ℕ) (y : UnitsM M) :
    extValue x (L+U) i y = extValue x L i y + extValue x U i y := by
  simp [extValue,add_mul,sum_add_distrib]

lemma ext_mono (x : UnitsM M) {L U : Labels B} (h : L ≤ U) (i : ℕ) (y : UnitsM M) :
    extValue x L i y ≤ extValue x U i y :=
  sum_le_sum fun j _ => Nat.mul_le_mul_right _ (h j)

lemma ext_bound (x : UnitsM M) {L : Labels B} {q : ℕ} (h : limited L q)
    (i : ℕ) (y : UnitsM M) :
    extValue x L i y ≤ 2*B*q := by
  unfold extValue
  apply (sum_le_sum (s:=univ) (g:=fun _ => q) fun j _ => ?_).trans_eq
  · simp [Index]
  exact (Nat.mul_le_mul (h j) ((localPulse x j).count_le y i)).trans_eq (Nat.mul_one _)

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
The scalar exchange locality on any pair of opposite cyclotomic sides.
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
variable {x y : UnitsM M}
variable [NeZero B] (x : UnitsM M) (hw : wide M B)
def siteIndex (B : ℕ) [NeZero B] (x y : UnitsM M) (i : ℕ) : Index B :=
  (signOf x y, if h : i < B then ⟨i,h⟩ else 0)

def nearby (B : ℕ) (x y : UnitsM M) (i : ℕ) := i < B ∧ paired x y

def district (hw : wide M B) (N : ℕ) : Locality (Fin N × Gal(K/ℚ)) (Index B) where
  here ω := decide (nearby B x (Torus.shade hζ ω.2) ω.1.val)
  spot ω := siteIndex B x (Torus.shade hζ ω.2) ω.1.val
  far ω := ¬paired x (Torus.shade hζ ω.2) ∨ (M:ℝ)-1 ≤ edge ω.1.val
  extn L := selectN N (extStream hζ x L)
  zero := by funext ω; exact ext_zero _ _ _
  mono _ _ h ω := ext_mono _ h _ _
  core L ω h := by
    obtain ⟨hi,hy⟩ := of_decide_eq_true h
    exact (extension_core hw L ⟨ω.1.val,hi⟩ hy).trans (by rw [siteIndex,dite_eq_left hi])
  support L ω h h' := by
    by_cases hy : paired x (Torus.shade hζ ω.2)
    · right
      have hi : B ≤ ω.1.val := le_of_not_gt fun hi =>
        Bool.false_ne_true (h.symm.trans (decide_eq_true (show nearby B x _ ω.1.val from ⟨hi,hy⟩)))
      exact le_of_not_gt fun ht => h'.ne' (extension_gap L _ hy hi ht)
    exact Or.inl hy

omit [IsGalois ℚ K] in
lemma district_add (L U : Labels B) :
    (district hζ x hw N).extn (L+U) =
      (district hζ x hw N).extn L + (district hζ x hw N).extn U :=
  funext fun _ => ext_add _ _ _ _ _

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
The entire extension is a vanishing combination of shifted carries at every translate.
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
variable {x y : UnitsM M}
omit [IsGalois ℚ K] in
lemma ext_energy_eq (x : UnitsM M) (L : Labels B) (u : UnitsM M) :
    (fun i σ => (extValue x L i (u*Torus.shade hζ σ) : ℝ)) =
      ∑ j, (L j:ℝ) • ((localPulse x j).rotate u).flow hζ := by
  funext i σ
  simp [extValue,Pulse.flow,Pulse.rotate_count]

lemma ext_faded [IsTotallyComplex K] (x : UnitsM M) (L : Labels B) (u : UnitsM M) :
    Faded hζ (fun i σ => extValue x L i (u*Torus.shade hζ σ)) := by
  rw [ext_energy_eq]
  exact Faded.sum _ _ fun _ => Pulse.faded _ _

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Give each possible copy of each prescribed carry its own binary leaf.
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
variable {x y : UnitsM M}
variable {Z : ℕ} (x : UnitsM M) (L : Labels B)
abbrev Portions (B Z : ℕ) := Index B × Fin (2*Z)

def piece (k : Portions B Z) : Counts K := fun i σ =>
  if k.2.val < L k.1 then (localPulse x k.1).count i (Torus.shade hζ σ) else 0

omit [IsGalois ℚ K] in
lemma piece_binary (k : Portions B Z) : Binary (piece hζ x L k) := by
  intro i σ
  unfold piece
  split
  · exact Pulse.count_le _ _ _
  exact Nat.zero_le _

lemma piece_faded [IsTotallyComplex K] (g : Gal(K/ℚ)) (k : Portions B Z) :
    Faded hζ (numeric (spun g (piece hζ x L k))) := by
  let r : ℝ := if k.2.val < L k.1 then 1 else 0
  let A := ((localPulse x k.1).rotate (Torus.shade hζ g)).flow hζ
  have h : numeric (spun g (piece hζ x L k)) = r • A := by
    funext i σ
    by_cases h : k.2.val < L k.1 <;> simp [numeric,spun,piece,h,r,A,Pulse.flow,Pulse.rotate_count,shade_mul]
  rw [h]
  have ha : Faded hζ A := Pulse.faded _ _
  exact ⟨fun _ h => (ha.decays _ h).scale r,fun _ h => (ha.generated _ h).scale r⟩

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Realize the extension order as the precise sum over the reserved leaves.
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
variable {x y : UnitsM M}
variable {Z : ℕ} (x : UnitsM M) (L : Labels B)
lemma fin_indicator (m n d : ℕ) (h : m ≤ n) :
    (∑ k : Fin n, if k.val < m then d else 0) = m*d := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < m then d else 0),← sum_filter]
  have he : (range n).filter (fun k => k < m) = range m := by
    ext k; simp only [mem_filter,mem_range]
    exact and_iff_right_of_imp fun a => a.trans_le h
  rw [he,sum_const,card_range,smul_eq_mul]

omit [IsGalois ℚ K] in
lemma piece_count (h : limited L (2*Z)) :
    (∑ k : Portions B Z, piece hζ x L k) = extStream hζ x L := by
  funext i σ
  simp only [Finset.sum_apply,Fintype.sum_prod_type,piece,extStream,extValue]
  exact sum_congr rfl fun p _ => sum_congr rfl fun j _ => fin_indicator _ _ _ (h (p,j))

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Labels for a uniform prescription or a single exceptional automorphism on one side.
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
variable {x y : UnitsM M}
variable [NeZero B] (x : UnitsM M) (hw : wide M B)
variable (τ₀ : Gal(K/ℚ)) (m : Option Bool) (L U : Labels B) {Z k : ℕ}
def varying (m : Option Bool) (p : Bool) : Bool :=
  match m with
  | none => true
  | some _ => p

def lit (m : Option Bool) (e : Bool) : Bool :=
  match m with
  | none => true
  | some side => if e then side else !side

def colors (τ₀ : Gal(K/ℚ)) (m : Option Bool) (B N : ℕ) :
    Mask (Fin N × Gal(K/ℚ)) (Index B) where
  vary k := varying m k.1
  high ω := lit m (decide (ω.2 = τ₀))

def inRange (x : UnitsM M) (U : Labels B) (i : ℕ) (y : UnitsM M) :=
  if nearby B x y i then U (siteIndex B x y i) else 0

def litCore (U : Labels B) (e : Bool) (i : ℕ) (y : UnitsM M) :=
  if lit m e then inRange x U i y else 0

def litRow (U : Labels B) : Counts K := fun i τ =>
  litCore x m U (decide (τ = τ₀)) i (Torus.shade hζ τ)

omit [IsGalois ℚ K] in
lemma color_none (B N : ℕ) : colors τ₀ none B N = Mask.all _ _ := rfl

omit [IsGalois ℚ K] in
lemma marked_lit :
    (district hζ x hw N).marked (colors τ₀ m B N) U = selectN N (litRow hζ x τ₀ m U) := by
  funext ω
  simp [Locality.marked,Locality.coreLine,district,selectN,litRow,litCore,inRange,colors]

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Binary core rows for the boosted packets, independent of the final truncation.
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
variable {x y : UnitsM M}
variable [NeZero B] (x : UnitsM M) (hw : wide M B)
variable (τ₀ : Gal(K/ℚ)) (m : Option Bool) (L U : Labels B) {Z k : ℕ}
def flags (m : Option Bool) (B Z : ℕ) : Labels B := fun k => if varying m k.1 then Z else 0

def indicatorRow (B : ℕ) [NeZero B] := litRow hζ x τ₀ m (flags m B 1)

omit [IsGalois ℚ K] in
lemma indicator_binary : Binary (indicatorRow hζ x τ₀ m B) := by
  intro i σ
  simp only [indicatorRow,litRow,litCore,inRange,flags]
  split_ifs <;> simp

omit [IsGalois ℚ K] in
lemma indicator_core : OnCore B (numeric (indicatorRow hζ x τ₀ m B)) := by
  intro i hi
  funext σ
  simp [numeric,indicatorRow,litRow,litCore,inRange,nearby,hi.not_gt]

omit [IsGalois ℚ K] in
lemma indicator_many (Z : ℕ) : Z • indicatorRow hζ x τ₀ m B = litRow hζ x τ₀ m (flags m B Z) := by
  funext i σ
  simp only [Pi.smul_apply,smul_eq_mul,indicatorRow,litRow,litCore,inRange,flags]
  split_ifs <;> simp

omit [IsGalois ℚ K] in
lemma boost_exact (Z : ℕ) :
    (district hζ x hw N).extn L + (district hζ x hw N).marked (colors τ₀ m B N)
        (sides (colors τ₀ m B N) Z) =
      selectN N (extStream hζ x L + Z • indicatorRow hζ x τ₀ m B) := by
  rw [indicator_many,marked_lit]
  rfl

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Resolving one label into common and exceptional cyclotomic values.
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
variable {x y : UnitsM M}
variable [NeZero B] (x : UnitsM M) (hw : wide M B)
variable (τ₀ : Gal(K/ℚ)) (m : Option Bool) (L U : Labels B) {Z k : ℕ}
def Eligible (m : Option Bool) (V : Labels B) :=
  ∀ k, varying m k.1 = false → V k = 0

omit [Fact M.Prime] in
lemma lit_fixed (hU : Eligible m U) (i : ℕ) (hy : y ≠ x) :
    litCore x m U true i y = litCore x m U false i y := by
  cases m with
  | none => rfl
  | some p =>
    have he : U (siteIndex B x y i) = 0 := hU _ (by simp [varying,siteIndex,signOf,hy])
    simp [litCore,inRange,he]

def distinguished (hU : Eligible m U) : RareProfile (Fin N) hζ τ₀ where
  common i y := extValue (Torus.shade hζ τ₀) L i.val y +
    litCore (Torus.shade hζ τ₀) m U false i.val y
  special i y := extValue (Torus.shade hζ τ₀) L i.val y +
    litCore (Torus.shade hζ τ₀) m U true i.val y
  side := lit m true
  outside i y hy := by rw [lit_fixed _ _ _ hU _ hy]
  ordered i y := by
    cases m with
    | none => simp [litCore,lit]
    | some p => cases p <;> simp [litCore,lit]

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Every core prescription can be charged at the same linear rate.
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
variable {x y : UnitsM M}
variable [NeZero B] (x : UnitsM M) (hw : wide M B)
variable (τ₀ : Gal(K/ℚ)) (m : Option Bool) (L U : Labels B) {Z k : ℕ}
variable {C : ℝ} (T : LeafMap Z (Portions B Z))
variable [IsTotallyComplex K]
def sourceMenu (T : LeafMap Z (Portions B Z)) (N : ℕ) :=
  onMenu (units N) hζ T.tree (leafBudget K T.tree)

def Accepted (T : LeafMap Z (Portions B Z)) (C : ℝ) (x : Fin N × Gal(K/ℚ) → ℕ) :=
  sourceMenu hζ T N x (realCost (units N) x + ((Z:ℝ)*C+1))

omit [NeZero B] in
lemma one_input (hC : CoreBound hζ B C) (hl : limited L (2*Z))
    {b₀ : Counts K} (hb : Binary b₀) (h₀ : OnCore B (numeric b₀)) :
    ∀ᶠ N in atTop, Accepted hζ T C (selectN N (extStream hζ x L + Z • b₀)) := by
  have h := dyadic_input hζ T b₀ (piece hζ x L) hC hb h₀ (piece_binary hζ x L)
    (piece_faded hζ x L)
  rw [piece_count hζ x L hl] at h
  exact h

lemma base_input (hC : CoreBound hζ B C) (hl : limited L (2*Z)) :
    ∀ᶠ N in atTop, Accepted hζ T C ((district hζ x hw N).extn L) := by
  have h := one_input hζ x L T hC hl (b₀:=0) (fun _ _ => Nat.zero_le _)
    (by intro i _; funext σ; simp [numeric])
  rw [smul_zero,add_zero] at h
  exact h

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Split a resolved terminal profile into a translated extension and a small core.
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
variable {x y : UnitsM M}
variable [NeZero B] (x : UnitsM M) (hw : wide M B)
variable (τ₀ : Gal(K/ℚ)) (m : Option Bool) (L U : Labels B) {Z k : ℕ}
variable {C : ℝ} (hU : Eligible m U) (g : Gal(K/ℚ))
def trigger (g : Gal(K/ℚ)) := decide (g = (representative hζ (Torus.shade hζ g)).val)

def remainderRows (g : Gal(K/ℚ)) : Stream K :=
  fun i σ => litCore (Torus.shade hζ τ₀) m U (trigger hζ g) i (Torus.shade hζ g*Torus.shade hζ σ)

def principalRows (g : Gal(K/ℚ)) : Stream K :=
  fun i σ => extValue (Torus.shade hζ τ₀) L i (Torus.shade hζ g*Torus.shade hζ σ)

lemma resolve_profile (hU : Eligible m U) :
    terminalProfile hζ ((distinguished (N:=N) hζ τ₀ m L U hU).resolved hζ) g =
      cut N (principalRows hζ τ₀ L g + remainderRows hζ τ₀ m U g) := by
  funext i σ
  by_cases h : g = (representative hζ (Torus.shade hζ g)).val
  · simp only [terminalProfile,RareProfile.resolved,ite_eq_left h,distinguished,
      cut,principalRows,remainderRows,trigger,decide_eq_true h,Pi.add_apply,Nat.cast_add]
  simp only [terminalProfile,RareProfile.resolved,ite_eq_right h,distinguished,
    cut,principalRows,remainderRows,trigger,decide_eq_false h,Pi.add_apply,Nat.cast_add]

lemma remainder_core : OnCore B (remainderRows hζ τ₀ m U g) := by
  intro i hi
  funext σ
  simp [remainderRows,litCore,inRange,nearby,hi.not_gt]

lemma remainder_bound (hk : limited U k) : Boxed (remainderRows hζ τ₀ m U g) k := by
  intro i σ
  unfold remainderRows litCore inRange
  split_ifs <;> simp
  exact hk _

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
The sign packet and every boosted packet meet the charge used by the scalar line construction.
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
variable {x y : UnitsM M}
variable [NeZero B] (x : UnitsM M) (hw : wide M B)
variable (τ₀ : Gal(K/ℚ)) (m : Option Bool) (L U : Labels B) {Z k : ℕ}
variable {C : ℝ} (T : LeafMap Z (Portions B Z))
variable [IsTotallyComplex K]
lemma boosted_input (hC : CoreBound hζ B C) (hl : limited L Z) :
    ∀ᶠ N in atTop, Accepted hζ T C ((district hζ x hw N).extn L +
      (district hζ x hw N).marked (colors τ₀ m B N) (sides (colors τ₀ m B N) Z)) := by
  have h := one_input hζ x L T hC (fun i => (hl i).trans (by omega))
    (indicator_binary hζ x τ₀ m) (indicator_core hζ x τ₀ m)
  filter_upwards [h] with N hn
  rwa [boost_exact]

lemma sign_input (hC : CoreBound hζ B C) :
    ∀ᶠ N in atTop, Accepted hζ T C
      ((district hζ x hw N).coreLine (Exchange.cap (Index B) Z)) := by
  have h := boosted_input hζ x hw (1 : Gal(K/ℚ)) none 0 T hC (fun _ => Nat.zero_le _)
  filter_upwards [h] with N hn
  rw [Locality.zero,zero_add] at hn
  have he : (district hζ x hw N).marked (colors 1 none B N) (sides (colors (1:Gal(K/ℚ)) none B N) Z) =
      (district hζ x hw N).coreLine (Exchange.cap (Index B) Z) := by
    funext ω; simp [Locality.coreLine,Locality.marked,colors,lit,sides,varying,Exchange.cap]
  rwa [he] at hn

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
The realized scalar residue has uniformly bounded cost after sorting and truncation.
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
variable {x y : UnitsM M}
variable [NeZero B] (x : UnitsM M) (hw : wide M B)
variable (τ₀ : Gal(K/ℚ)) (m : Option Bool) (L U : Labels B) {Z k : ℕ}
variable {C : ℝ} (hU : Eligible m U) (g : Gal(K/ℚ))
omit [IsGalois ℚ K] in
lemma represented (hU : Eligible m U) :
    (district hζ (Torus.shade hζ τ₀) hw N).extn L +
      (district hζ (Torus.shade hζ τ₀) hw N).marked (colors τ₀ m B N) U =
      (distinguished hζ τ₀ m L U hU).source hζ := by
  rw [marked_lit]
  funext ω
  by_cases h : ω.2 = τ₀ <;>
    simp only [district,Pi.add_apply,extStream,selectN,litRow,RareProfile.source,distinguished,
      h,ite_true,ite_false,decide_true,decide_false]

variable [IsTotallyComplex K]
include hU in
lemma bound_exit (hM : 2 < M) (hC : CoreBound hζ B C) (hk : limited U k) :
    ∀ᶠ n in atTop, let P := distinguished (N:=n) hζ τ₀ m L U hU; mayExit (units n) hζ (sortSize K) (P.source hζ)
        (-realCost (units n) (P.source hζ)+(C*k^2+1)) := by
  have h (g : Gal(K/ℚ)) : ∀ᶠ n in atTop,
      cheap (units n) hζ (cut n (principalRows hζ τ₀ L g + remainderRows hζ τ₀ m U g))
        (C*k^2+1) :=
    perturb_cost hζ hC (remainder_core hζ τ₀ m U g) (remainder_bound hζ τ₀ m U g hk)
      (ext_faded hζ _ _ _)
  filter_upwards [eventually_all.mpr h] with n hn
  apply exit_by_energy hζ _ hM
  intro g
  rw [resolve_profile]
  exact hn g

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Choose a single cutoff for finitely many bounded natural labelings.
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
open OrderTriple.Tree Placement.Terrace
variable {I : Type} [Fintype I] {T : Layout} {Z : ℕ} 
lemma limited_atTop {p : ℕ → (I → ℕ) → Prop} {q : ℕ}
    (h : ∀ l, limited l q → ∀ᶠ n in atTop, p n l) :
    ∀ᶠ n in atTop, ∀ l, limited l q → p n l := by
  have hh : ∀ᶠ n in atTop, ∀ u : I → Fin (q+1), p n (fun i => (u i).val) :=
    eventually_all.mpr (fun u => h _ (fun i => Nat.le_of_lt_succ (u i).isLt))
  filter_upwards [hh] with n hn l hl
  exact hn (fun i => ⟨l i,Nat.lt_succ_of_le (hl i)⟩)

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
All required packets lie in one common catalogue for sufficiently large cutoffs.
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
variable {x y : UnitsM M}
variable [NeZero B] (x : UnitsM M) (hw : wide M B)
variable (τ₀ : Gal(K/ℚ)) (m : Option Bool) (L U : Labels B) {Z k : ℕ}
variable {C : ℝ} (T : LeafMap Z (Portions B Z))
variable [IsTotallyComplex K]
structure InputsReady (hζ : IsPrimitiveRoot ζ M) (x : UnitsM M) (hw : wide M B) (τ₀ : Gal(K/ℚ))
    (m : Option Bool) (T : LeafMap Z (Portions B Z)) (C : ℝ) (N : ℕ) : Prop where
  base : ∀ L, limited L (2*Z) → Accepted hζ T C ((district hζ x hw N).extn L)
  sign : Accepted hζ T C ((district hζ x hw N).coreLine (Exchange.cap (Index B) Z))
  boost : ∀ L, limited L Z → Accepted hζ T C ((district hζ x hw N).extn L +
    (district hζ x hw N).marked (colors τ₀ m B N) (sides (colors τ₀ m B N) Z))

lemma inputs_ready (hC : CoreBound hζ B C) :
    ∀ᶠ n in atTop, InputsReady hζ x hw τ₀ m T C n := by
  have h₁ : ∀ᶠ n in atTop, ∀ L, limited L (2*Z) →
      Accepted hζ T C ((district hζ x hw n).extn L) :=
    limited_atTop fun L => base_input hζ x hw L T hC
  have h₂ : ∀ᶠ n in atTop, ∀ L, limited L Z → Accepted hζ T C ((district hζ x hw n).extn L +
      (district hζ x hw n).marked (colors τ₀ m B n) (sides (colors τ₀ m B n) Z)) :=
    limited_atTop fun L => boosted_input hζ x hw τ₀ m L T hC
  filter_upwards [h₁,sign_input hζ x hw T hC,h₂] with n a b c using ⟨a,b,c⟩

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
All prescribed exits are affordable beyond one common cutoff.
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
variable {x y : UnitsM M}
variable [NeZero B] (x : UnitsM M) (hw : wide M B)
variable (τ₀ : Gal(K/ℚ)) (m : Option Bool) (L U : Labels B) {Z k : ℕ}
variable {C : ℝ}
variable [IsTotallyComplex K]
def Costed (N : ℕ) (C : ℝ) (k : ℕ) (x : Fin N × Gal(K/ℚ) → ℕ) :=
  mayExit (units N) hζ (sortSize K) x (-realCost (units N) x + (C*k^2+1))

def exitsReady (hw : wide M B) (τ₀ : Gal(K/ℚ)) (m : Option Bool) (C : ℝ) (Z k N : ℕ) :=
  ∀ L U, limited L (2*Z) → Active (colors τ₀ m B N) U → limited U k →
    Costed hζ N C k ((district hζ (Torus.shade hζ τ₀) hw N).extn L +
      (district hζ (Torus.shade hζ τ₀) hw N).marked (colors τ₀ m B N) U)

lemma exits_ready (hM : 2 < M) (hC : CoreBound hζ B C) (Z k : ℕ) :
    ∀ᶠ n in atTop, exitsReady hζ hw τ₀ m C Z k n := by
  let p := fun n L U => Eligible m U → Costed hζ n C k
    ((district hζ (Torus.shade hζ τ₀) hw n).extn L +
      (district hζ (Torus.shade hζ τ₀) hw n).marked (colors τ₀ m B n) U)
  have h : ∀ᶠ n in atTop, ∀ L, limited L (2*Z) → ∀ U, limited U k → p n L U := by
    refine limited_atTop fun L _ => limited_atTop fun U hu => ?_
    by_cases hU : Eligible m U
    · filter_upwards [bound_exit hζ τ₀ m L U hU hM hC hu] with n hn
      unfold p
      intro _
      rw [represented hζ hw τ₀ m L U hU]
      exact hn
    exact Eventually.of_forall fun _ h => (hU h).elim
  filter_upwards [h] with n hn
  exact fun L U hL hU hu => hn L hL U hu hU

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
The reciprocal endpoints of the unit mesh and the two possible nonzero kernel values.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Edges.Patch
variable {a b c p q r s : ℝ} {i j F : ℕ}
def anchor (i : ℕ) := (edge i)⁻¹

lemma anchor_pos (i : ℕ) : 0 < anchor i := inv_pos.mpr (edge_pos _)

lemma anchor_anti : Antitone anchor := fun _ _ h =>
  inv_anti₀ (edge_pos _) (edge_mono.monotone h)

lemma anchor_limit : Tendsto anchor atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp edge_limit

def rateEnd (k : Bool) (i : ℕ) := endValue k (anchor i) (anchor (i+1))

def inc (k : Bool) (i j : ℕ) := rateEnd k i (anchor j) - rateEnd k i (anchor (j+1))

lemma inc_nonneg (k : Bool) (h : i < j) : 0 ≤ inc k i j :=
  sub_nonneg.mpr (endValue_mono k (anchor_anti (Nat.le_succ i))
    (anchor_anti h) (anchor_anti (Nat.le_succ j)) (anchor_pos _).le)

def remFee (k : Bool) (i F : ℕ) := rateEnd k i (anchor F) - rateEnd k i 0

lemma remFee_pos (k : Bool) (h : i < F) : 0 ≤ remFee k i F :=
  sub_nonneg.mpr (endValue_mono k (anchor_anti (Nat.le_succ i))
    (anchor_anti h) (anchor_pos _).le (le_refl _))

lemma remFee_limit (k : Bool) (i : ℕ) : Tendsto (remFee k i) atTop (𝓝 0) := by
  have h : Continuous (rateEnd k i) := endValue_cont _ _ _
  unfold remFee
  simpa only [sub_self, Function.comp_apply] using ((h.tendsto 0).comp anchor_limit).sub_const (rateEnd k i 0)

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Evaluation of a pair of unit bands by their Galois relation.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Edges.Patch
variable {a b c p q r s : ℝ} {i j F : ℕ}
variable [IsGalois ℚ K] (φ : K →+* ℂ) (σ ρ : Gal(K/ℚ))
lemma unit_inc (i j : Fin N) :
    interaction φ σ ρ (units N i) (units N j) =
      if ρ = σ then inc true i.val j.val
      else if ρ = twin φ σ then inc false i.val j.val else 0 := by
  simp only [interaction,curl,units_lo,units_hi,kernel_eq,hinge_hook,
    inc,rateEnd,endValue,anchor,ite_true,Bool.false_eq_true,ite_false]
  by_cases h : ρ = σ
  · simp only [ite_eq_left h,← neg_sub (edge i.val)⁻¹,← neg_sub (edge (i.val+1))⁻¹,hook_neg]
    ring
  simp only [ite_eq_right h,add_comm (edge j.val)⁻¹,add_comm (edge (j.val+1))⁻¹]
  split <;> ring

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
A uniform majorant for a whole row of remote interactions.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Edges.Patch
variable {a b c p q r s : ℝ} {i j F : ℕ}
def farInc (k : Bool) (i F j : ℕ) := if F ≤ j then inc k i j else 0

lemma farInc_nonneg (k : Bool) (h : i < F) (j : ℕ) : 0 ≤ farInc k i F j := by
  unfold farInc
  split
  · exact inc_nonneg _ (by omega)
  exact le_rfl

lemma farInc_sum (k : Bool) (h : i < F) (N : ℕ) :
    ∑ j : Fin N, farInc k i F j.val ≤ remFee k i F := by
  let w := fun j => rateEnd k i (anchor (max F j))
  have eq (j : ℕ) : farInc k i F j = w j - w (j+1) := by
    unfold farInc w
    split
    · rename_i hj
      rw [max_eq_right hj,max_eq_right (hj.trans (Nat.le_succ _))]
      rfl
    · rw [max_eq_left (show j ≤ F by omega),max_eq_left (show j+1 ≤ F by omega),sub_self]
  simp only [eq]
  rw [Fin.sum_univ_eq_sum_range (fun j => w j - w (j+1)),sum_range_sub' w]
  unfold w remFee
  rw [Nat.max_zero]
  exact sub_le_sub_left (endValue_mono k (anchor_anti (Nat.le_succ i))
    (anchor_anti (show i + 1 ≤ max F N by omega))
    (anchor_pos _).le (le_refl _)) _

def tailFee (B F : ℕ) := ∑ i : Fin B, (remFee true i.val F + remFee false i.val F)

lemma tailFee_pos (h : B ≤ F) : 0 ≤ tailFee B F :=
  sum_nonneg fun i _ => add_nonneg (remFee_pos _ (i.isLt.trans_le h))
    (remFee_pos _ (i.isLt.trans_le h))

lemma tailFee_limit (B : ℕ) : Tendsto (tailFee B) atTop (𝓝 0) := by
  unfold tailFee
  simpa only [add_zero,sum_const_zero] using tendsto_finsetSum univ
    (fun (i : Fin B) _ => (remFee_limit true i.val).add (remFee_limit false i.val))

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Opposite scalar signs force the second band to be outside the cyclotomic cutoff.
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
variable {x y : UnitsM M}
variable [NeZero B] {hw : wide M B}
variable {τ₀ σ ρ : Gal(K/ℚ)} {m : Option Bool} {i j : Fin N}
variable {f g : Fin N × Gal(K/ℚ) → ℕ} {D₀ T : ℕ} {e : Bool}
variable (φ : K →+* ℂ)
variable {hζ : IsPrimitiveRoot ζ M}
variable (hg : (district hζ x hw N).Gaps (colors τ₀ m B N) f g T D₀ e)
lemma shade_twin (hζ : IsPrimitiveRoot ζ M) (σ : Gal(K/ℚ)) :
    Torus.shade hζ (twin φ σ) = -Torus.shade hζ σ :=
  Units.ext (twin_shade φ σ hζ)

lemma pair_link (h : paired x (Torus.shade hζ σ)) (hp : ρ = σ ∨ ρ = twin φ σ) :
    paired x (Torus.shade hζ ρ) := by
  rcases hp with rfl|rfl
  · exact h
  rw [shade_twin]
  exact paired_neg h

omit [IsGalois ℚ K] [NeZero B] [Fact M.Prime] in
lemma wide_nat (h : wide M B) : B + 2 ≤ M := by
  unfold wide edge at h
  have hp : (B:ℝ)+2 ≤ M := by linarith
  exact_mod_cast hp

omit [IsGalois ℚ K] [NeZero B] [Fact M.Prime] in
lemma edge_far (h : (M:ℝ)-1 ≤ edge i.val) : M-2 ≤ i.val := by
  have hp : (M:ℝ) ≤ i.val + (2:ℝ) := by unfold edge at h; linarith
  exact Nat.sub_le_iff_le_add.mpr (by exact_mod_cast hp)

include hg in
lemma remote (hp : ρ = σ ∨ ρ = twin φ σ) (hi : g (i,σ) < f (i,σ))
    (hj : f (j,ρ) < g (j,ρ)) : M-2 ≤ j.val ∧ g (j,ρ) ≤ D₀ := by
  obtain ⟨hc,ha,hh,_⟩ := hg.pos _ hi
  have hx := (of_decide_eq_true hc).2
  rcases hg.neg _ hj with ⟨_,ha',hh'⟩|⟨hf,hb⟩
  · exfalso
    rcases hp with rfl|rfl
    · exact hh' hh
    cases m with
    | none => exact hh' hh
    | some b =>
      have hM : 2 < M := by have := wide_nat hw; have := NeZero.ne B; omega
      exact opposite_labels hζ hM φ σ ((of_decide_eq_true ha').trans (of_decide_eq_true ha).symm)
  exact ⟨edge_far (hf.resolve_left (not_not.mpr (pair_link φ hx hp))),hb⟩

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Exact exchange cost from the positive and negative parts of the order difference.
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
variable {x y : UnitsM M}
variable [NeZero B] {hw : wide M B}
variable {τ₀ σ ρ : Gal(K/ℚ)} {m : Option Bool} {i j : Fin N}
variable {f g : Fin N × Gal(K/ℚ) → ℕ} {D₀ T : ℕ} {e : Bool}
variable (φ : K →+* ℂ)
variable {hζ : IsPrimitiveRoot ζ M}
variable (hg : (district hζ x hw N).Gaps (colors τ₀ m B N) f g T D₀ e)
omit [IsGalois ℚ K] in
lemma lattice_cost (f g : Fin N × Gal(K/ℚ) → ℕ) :
    realCost (units N) f + realCost (units N) g -
      (realCost (units N) (f ⊓ g) + realCost (units N) (f ⊔ g)) =
      -2 * realForm (units N) (asRow (f-g)) (asRow (g-f)) := by
  have h₁ : asRow f = asRow (f ⊓ g) + asRow (f-g) := by
    funext i σ
    simp only [asRow,Pi.add_apply,Pi.inf_apply,Pi.sub_apply]
    norm_cast
    omega
  have h₂ : asRow g = asRow (f ⊓ g) + asRow (g-f) := by
    funext i σ
    simp only [asRow,Pi.add_apply,Pi.inf_apply,Pi.sub_apply]
    norm_cast
    omega
  have h₃ : asRow (f ⊔ g) = asRow (f ⊓ g) + asRow (f-g) + asRow (g-f) := by
    funext i σ
    simp only [asRow,Pi.add_apply,Pi.inf_apply,Pi.sup_apply,Pi.sub_apply]
    norm_cast
    omega
  have h := law_real (K:=K) (units N)
  unfold realCost
  rw [h₁,h₂,h₃,h.double,h.double,h.double,h.double,h.add]
  ring

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform control of the number of conjugates on one pair of opposite sides.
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
variable {x y : UnitsM M}
variable [NeZero B] {hw : wide M B}
variable {τ₀ σ ρ : Gal(K/ℚ)} {m : Option Bool} {i j : Fin N}
variable {f g : Fin N × Gal(K/ℚ) → ℕ} {D₀ T : ℕ} {e : Bool}
variable (φ : K →+* ℂ)
variable {hζ : IsPrimitiveRoot ζ M}
variable (hg : (district hζ x hw N).Gaps (colors τ₀ m B N) f g T D₀ e)
def circlePair (hζ : IsPrimitiveRoot ζ M) (x : UnitsM M) :=
  univ.filter fun σ => paired x (Torus.shade hζ σ)

omit [IsGalois ℚ K] in
lemma in_circle : σ ∈ circlePair hζ x ↔ paired x (Torus.shade hζ σ) := by
  simp [circlePair]

lemma circle_size {d : ℕ} (hζ : IsPrimitiveRoot ζ M) (x : UnitsM M)
    (hd : Module.finrank ℚ K ≤ d*M) :
    ((circlePair hζ x).card:ℝ) ≤ 4*d := by
  have hm : (2:ℝ) ≤ M := by exact_mod_cast (Fact.out : M.Prime).two_le
  have h₁ : (Torus.multiplicity hζ 1:ℝ) ≤ 2*d := by
    have he : (Module.finrank ℚ K:ℝ) ≤ d*(M:ℝ) := by exact_mod_cast hd
    rw [degree_eq hζ] at he
    apply le_of_mul_le_mul_right _ (show 0 < (M:ℝ)-1 by linarith)
    nlinarith [(show (0:ℝ) ≤ d by positivity)]
  have hc : (circlePair hζ x).card ≤ Torus.multiplicity hζ x + Torus.multiplicity hζ (-x) := by
    unfold Torus.multiplicity
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro σ hs
    rcases in_circle.mp hs with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  rw [constant_fibres hζ x 1,constant_fibres hζ (-x) 1] at hc
  exact le_trans (by exact_mod_cast hc : ((circlePair hζ x).card:ℝ) ≤
    Torus.multiplicity hζ 1 + (Torus.multiplicity hζ 1:ℝ)) (by linarith)

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Bound a signed cross term against either remote side by one telescoping sum.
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
variable {x y : UnitsM M}
variable [NeZero B] {hw : wide M B}
variable {τ₀ σ ρ : Gal(K/ℚ)} {m : Option Bool} {i j : Fin N}
variable {f g : Fin N × Gal(K/ℚ) → ℕ} {D₀ T : ℕ} {e : Bool}
variable (φ : K →+* ℂ)
variable {hζ : IsPrimitiveRoot ζ M}
variable (hg : (district hζ x hw N).Gaps (colors τ₀ m B N) f g T D₀ e)
omit [IsGalois ℚ K] in
lemma asRow_zero (h : f (i,σ) ≤ g (i,σ)) :
    asRow (f-g) i σ = 0 := by
  simp [asRow,Nat.sub_eq_zero_of_le h]

include hg in
lemma remote_sum (hp : ρ = σ ∨ ρ = twin φ σ) (hi : g (i,σ) < f (i,σ)) (k : Bool) :
    ∑ j : Fin N, asRow (f-g) i σ * asRow (g-f) j ρ * inc k i.val j.val ≤
      T * (D₀:ℝ) * remFee k i.val (M-2) := by
  obtain ⟨hc,_,_,hb⟩ := hg.pos _ hi
  have hiB : i.val < B := (of_decide_eq_true hc).1
  have hiF : i.val < M-2 := by have := wide_nat hw; omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (farInc_sum k hiF N) (by positivity :
    0 ≤ (T:ℝ)*D₀))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : f (j,ρ) < g (j,ρ)
  · obtain ⟨hjF,hd⟩ := remote φ hg hp hi hj
    rw [farInc,ite_eq_left hjF]
    apply mul_le_mul_of_nonneg_right _ (inc_nonneg k (hiF.trans_le hjF))
    simp only [asRow,Pi.sub_apply]
    exact mul_le_mul (by exact_mod_cast (show f (i,σ)-g (i,σ) ≤ T by omega))
      (by exact_mod_cast (show g (j,ρ)-f (j,ρ) ≤ D₀ by omega)) (by positivity) (by positivity)
  rw [asRow_zero (le_of_not_gt hj),mul_zero,zero_mul]
  exact mul_nonneg (by positivity) (farInc_nonneg _ hiF _)

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
There are exactly two possible partners for a nonzero interaction.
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
variable {x y : UnitsM M}
variable [NeZero B] {hw : wide M B}
variable {τ₀ σ ρ : Gal(K/ℚ)} {m : Option Bool} {i j : Fin N}
variable {f g : Fin N × Gal(K/ℚ) → ℕ} {D₀ T : ℕ} {e : Bool}
variable (φ : K →+* ℂ)
variable {hζ : IsPrimitiveRoot ζ M}
variable (hg : (district hζ x hw N).Gaps (colors τ₀ m B N) f g T D₀ e)
lemma diff_twin (hζ : IsPrimitiveRoot ζ M) (hM : 2 < M) (σ : Gal(K/ℚ)) :
    twin φ σ ≠ σ := fun he => opposite_labels hζ hM φ σ (congrArg _ he)

lemma split_interaction (hne : twin φ σ ≠ σ) (i : Fin N)
    (a : Gal(K/ℚ) → Fin N → ℝ) :
    ∑ ρ, ∑ j, a ρ j * interaction φ σ ρ (units N i) (units N j) =
      (∑ j, a σ j * inc true i.val j.val) +
      (∑ j, a (twin φ σ) j * inc false i.val j.val) := by
  rw [sum_comm,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have he (ρ : Gal(K/ℚ)) :
      a ρ j * interaction φ σ ρ (units N i) (units N j) =
        (if ρ = σ then a ρ j * inc true i.val j.val else 0) +
        (if ρ = twin φ σ then a ρ j * inc false i.val j.val else 0) := by
    rw [unit_inc]
    by_cases h : ρ = σ
    · simp [h,Ne.symm hne]
    simp only [ite_eq_right h,zero_add,mul_ite,mul_zero]
  simp only [he,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Only the first B bands on the chosen pair of sides can make a positive contribution.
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
variable {x y : UnitsM M}
variable [NeZero B] {hw : wide M B}
variable {τ₀ σ ρ : Gal(K/ℚ)} {m : Option Bool} {i j : Fin N}
variable {f g : Fin N × Gal(K/ℚ) → ℕ} {D₀ T : ℕ} {e : Bool}
variable (φ : K →+* ℂ)
variable {hζ : IsPrimitiveRoot ζ M}
variable (hg : (district hζ x hw N).Gaps (colors τ₀ m B N) f g T D₀ e)
omit [NeZero B] in
lemma sum_first (h : B ≤ N) (w : ℕ → ℝ) :
    ∑ i : Fin N, (if i.val < B then w i.val else 0) = ∑ i : Fin B, w i.val := by
  rw [← sum_filter]
  refine sum_bij (fun i hi => (⟨i.val,(mem_filter.mp hi).2⟩ : Fin B)) ?_ ?_ ?_ ?_
  · exact fun _ _ => mem_univ _
  · exact fun _ _ _ _ he => Fin.ext (congrArg (@Fin.val B) he)
  · exact fun i _ => ⟨⟨i.val,i.isLt.trans_le h⟩,mem_filter.mpr ⟨mem_univ _,i.isLt⟩,rfl⟩
  exact fun _ _ => rfl

include hg in
lemma remote_band (σ : Gal(K/ℚ)) (i : Fin N) :
    ∑ ρ, ∑ j, asRow (f-g) i σ * asRow (g-f) j ρ * interaction φ σ ρ (units N i) (units N j) ≤
      if paired x (Torus.shade hζ σ) then
        if i.val < B then T * (D₀:ℝ) * (remFee true i.val (M-2)+remFee false i.val (M-2))
        else 0
      else 0 := by
  have hM := wide_nat hw
  by_cases hi : g (i,σ) < f (i,σ)
  · have hm : 2 < M := by have := NeZero.ne B; omega
    obtain ⟨hiB,hx⟩ := of_decide_eq_true (hg.pos _ hi).1
    rw [ite_eq_left hx,ite_eq_left hiB,mul_add,split_interaction φ (diff_twin φ hζ hm σ) i
      (fun ρ j => asRow (f-g) i σ * asRow (g-f) j ρ)]
    exact add_le_add (remote_sum φ hg (Or.inl rfl) hi _) (remote_sum φ hg (Or.inr rfl) hi _)
  simp only [asRow_zero (le_of_not_gt hi),zero_mul,sum_const_zero]
  split
  · split
    · rename_i hb
      have hF : i.val < M-2 := by omega
      exact mul_nonneg (by positivity) (add_nonneg (remFee_pos _ hF) (remFee_pos _ hF))
    exact le_rfl
  exact le_rfl

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Sum over intervals, then over the selected pair of fibres.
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
variable {x y : UnitsM M}
variable [NeZero B] {hw : wide M B}
variable {τ₀ σ ρ : Gal(K/ℚ)} {m : Option Bool} {i j : Fin N}
variable {f g : Fin N × Gal(K/ℚ) → ℕ} {D₀ T : ℕ} {e : Bool}
variable (φ : K →+* ℂ)
variable {hζ : IsPrimitiveRoot ζ M}
variable (hg : (district hζ x hw N).Gaps (colors τ₀ m B N) f g T D₀ e)
def toll (B M d D : ℕ) : ℝ := 4*d*D*tailFee B (M-2)

omit [NeZero B] [Fact M.Prime] in
lemma toll_pos {d D : ℕ} (h : wide M B) : 0 ≤ toll B M d D :=
  mul_nonneg (by positivity) (tailFee_pos (by have := wide_nat h; omega))

include hg in
lemma remote_total {d : ℕ} (hd : Module.finrank ℚ K ≤ d*M) (hn : B ≤ N) :
    ∑ σ, ∑ i, ∑ ρ, ∑ j, asRow (f-g) i σ * asRow (g-f) j ρ *
        interaction φ σ ρ (units N i) (units N j) ≤ toll B M d D₀*T := by
  have ha (σ : Gal(K/ℚ)) :
      ∑ i, ∑ ρ, ∑ j, asRow (f-g) i σ * asRow (g-f) j ρ *
        interaction φ σ ρ (units N i) (units N j) ≤
        if paired x (Torus.shade hζ σ) then T*(D₀:ℝ)*tailFee B (M-2) else 0 := by
    refine (sum_le_sum (fun i _ => remote_band φ hg σ i)).trans ?_
    split
    · rename_i hp
      simp only [tailFee,mul_sum]
      exact le_of_eq (sum_first hn (fun i =>
        T * (D₀:ℝ) * (remFee true i (M-2) + remFee false i (M-2))))
    · rename_i hp
      simp only [sum_const_zero,le_refl]
  refine (sum_le_sum (fun σ _ => ha σ)).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have ht := tailFee_pos (show B ≤ M-2 by have := wide_nat hw; omega)
  refine (mul_le_mul_of_nonneg_right (circle_size hζ x hd)
    (show 0 ≤ T * (D₀:ℝ) * tailFee B (M-2) by positivity)).trans ?_
  unfold toll
  exact le_of_eq (by ring)

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Average the signed cross term to bound the cost of an order exchange.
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
variable {x y : UnitsM M}
variable [NeZero B] {hw : wide M B}
variable {τ₀ σ ρ : Gal(K/ℚ)} {m : Option Bool} {i j : Fin N}
variable {f g : Fin N × Gal(K/ℚ) → ℕ} {D₀ T : ℕ} {e : Bool}
variable (φ : K →+* ℂ)
variable {hζ : IsPrimitiveRoot ζ M}
variable (hg : (district hζ x hw N).Gaps (colors τ₀ m B N) f g T D₀ e)
include hg in
lemma trade {d : ℕ} (hd : Module.finrank ℚ K ≤ d*M) (hn : B ≤ N) :
    realCost (units N) f + realCost (units N) g ≤
      realCost (units N) (f ⊓ g) + realCost (units N) (f ⊔ g) + toll B M d D₀*T := by
  rw [add_comm _ (toll _ _ _ _ * _),← sub_le_iff_le_add,lattice_cost,realForm,mul_expect]
  refine expect_le univ_nonempty fun φ _ => ?_
  have hz (σ : Gal(K/ℚ)) (i : Fin N) : asRow (f-g) i σ * asRow (g-f) i σ = 0 := by
    rcases le_total (f (i,σ)) (g (i,σ)) with h|h
    · rw [asRow_zero h,zero_mul]
    rw [asRow_zero h,mul_zero]
  rw [arch_terms]
  simp only [hz,zero_mul,sum_const_zero]
  linarith [remote_total φ hg hd hn]

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
A common scalar catalogue for every cluster and choice of high labels.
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
variable {x y : UnitsM M}
variable [NeZero B] (x : UnitsM M) (hw : wide M B)
variable (τ₀ : Gal(K/ℚ)) (m : Option Bool) (L U : Labels B) {Z k : ℕ}
variable [IsTotallyComplex K] {C : ℝ} {d H : ℕ} (T : LeafMap Z (Portions B Z))
    (h0 : 0 ≤ C) (hr : 2*Z ≤ k*H)
def charges {M B Z k H : ℕ} {C : ℝ} (hw : wide M B) (h0 : 0 ≤ C)
    (d : ℕ) (hr : 2*Z ≤ k*H) : Rates where
  Z := Z
  T := H
  k := k
  spread := 2*B*(2*Z)
  room := hr
  pay := Z*C+1
  result := C*H^2+1
  tail := toll B M d (2*B*(2*Z))
  pay0 := by positivity
  result0 := by positivity
  tail0 := toll_pos hw

def LocalBank (hζ : IsPrimitiveRoot ζ M) (hw : wide M B)
    (T : LeafMap Z (Portions B Z)) (s : Rates) (N : ℕ) (τ₀ : Gal(K/ℚ)) (m : Option Bool) :=
  Exchange.Bank (district hζ (Torus.shade hζ τ₀) hw N) (colors τ₀ m B N)
    (realCost (units N)) (sourceMenu hζ T N) (mayExit (units N) hζ (sortSize K)) s

lemma local_bank (hd : Module.finrank ℚ K ≤ d*M) (hC : CoreBound hζ B C) :
    ∀ᶠ n in atTop, LocalBank hζ hw T (charges hw h0 d hr) n τ₀ m := by
  have hM : 2 < M := by have := wide_nat hw; have := NeZero.ne B; omega
  filter_upwards [inputs_ready hζ (Torus.shade hζ τ₀) hw τ₀ m T hC,
    exits_ready hζ hw τ₀ m hM hC Z H,eventually_ge_atTop B] with n hi he hn
  refine ⟨?_,hi.base,hi.sign,hi.boost,he,fun _ _ _ _ h => trade h hd hn⟩
  exact fun _ hl ω => ext_bound _ hl ω.1.val (Torus.shade hζ ω.2)

def AllBanks (hζ : IsPrimitiveRoot ζ M) (hw : wide M B)
    (T : LeafMap Z (Portions B Z)) (s : Rates) (N : ℕ) :=
  ∀ τ₀ m, LocalBank hζ hw T s N τ₀ m

lemma all_banks (hd : Module.finrank ℚ K ≤ d*M) (hC : CoreBound hζ B C) :
    ∀ᶠ n in atTop, AllBanks hζ hw T (charges hw h0 d hr) n :=
  eventually_all.mpr fun τ => eventually_all.mpr fun m =>
    local_bank hζ hw τ m T h0 hr hd hC

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Disjoint families of the target order, indexed by the two signs of a single shade.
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
variable {x y : UnitsM M}
variable {τ σ ρ : Gal(K/ℚ)} {Z l k m : ℕ}
structure Recipe (B l Z : ℕ) where
  base : ℕ → ℕ
  shift : ℕ → ℕ
  away : ∀ i, B ≤ i → base i = 0 ∧ shift i = 0
  size : ∀ i, shift i + base i * (2*l) ≤ Z

def Recipe.atLevel (a : Recipe B l Z) (k i : ℕ) := a.shift i + a.base i*k

lemma Recipe.le (a : Recipe B l Z) (i : ℕ) (h : k ≤ m) :
    a.atLevel k i ≤ a.atLevel m i := by unfold atLevel; gcongr

lemma Recipe.limit (a : Recipe B l Z) (i : ℕ) (h : k ≤ 2*l) : a.atLevel k i ≤ Z :=
  (a.le i h).trans (a.size i)

lemma Recipe.outside (a : Recipe B l Z) (i : ℕ) (h : B ≤ i) : a.atLevel k i = 0 := by
  simp [atLevel,(a.away i h).1,(a.away i h).2]

omit [Fact M.Prime] in
lemma paired_iff (h : paired x y) (z : UnitsM M) : paired x z ↔ paired y z := by
  rcases h with rfl|rfl
  · rfl
  simp [paired,or_comm]

omit [IsGalois ℚ K] in
lemma circle_eq (h : σ ∈ circlePair hζ x) : circlePair hζ x = circlePair hζ (Torus.shade hζ σ) := by
  ext ρ
  rw [in_circle,in_circle]
  exact paired_iff (in_circle.mp h) _

variable (a : Recipe B l Z) (N : ℕ)
def region (a : Recipe B l Z) (x : UnitsM M) : Cluster (Fin N × Gal(K/ℚ)) Gal(K/ℚ) where
  point := Prod.snd
  group := circlePair hζ x
  base ω := if ω.2 ∈ circlePair hζ x then a.base ω.1.val else 0
  offset ω := if ω.2 ∈ circlePair hζ x then a.shift ω.1.val else 0
  inactive _ h := ⟨ite_eq_right h,ite_eq_right h⟩

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Express the exceptional value as a nonnegative increment on the appropriate side.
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
variable {x y : UnitsM M}
variable {τ σ ρ : Gal(K/ℚ)} {Z l k m : ℕ}
variable (a : Recipe B l Z)
def beacon (m k : ℕ) := some (decide (m ≤ k))

def lowerEntry (m k : ℕ) (j : Index B) :=
  if j.1 then a.atLevel (min m k) j.2.val else a.atLevel m j.2.val
def excessEntry (m k : ℕ) (j : Index B) :=
  if j.1 then a.atLevel (max m k) j.2.val - a.atLevel (min m k) j.2.val else 0

lemma entries_bound (hm : m ≤ 2*l) (hk : k ≤ 2*l) :
    limited (lowerEntry a m k + excessEntry a m k) Z := by
  intro j
  simp only [Pi.add_apply,lowerEntry,excessEntry]
  split
  · rw [Nat.add_sub_of_le (a.le j.2.val min_le_max)]
    exact a.limit _ (max_le hm hk)
  rw [add_zero]
  exact a.limit _ hm

omit [IsGalois ℚ K] in
lemma entries_active (τ : Gal(K/ℚ)) (N : ℕ) :
    Active (colors τ (beacon m k) B N) (excessEntry a m k) := by
  intro j hj
  change j.1 = false at hj
  simp [excessEntry,hj]

lemma entries_eq (m k : ℕ) (j : Index B) (e : Bool) (he : e → j.1) :
    lowerEntry a m k j + (if lit (beacon m k) e then excessEntry a m k j else 0) =
      a.atLevel (if e then k else m) j.2.val := by
  by_cases h : m ≤ k
  · have ht := a.le j.2.val h
    cases e <;> cases hp : j.1 <;>
      simp [beacon,lit,h,lowerEntry,excessEntry,hp,ht] at he ⊢
  have h' := lt_of_not_ge h
  have ht := a.le j.2.val h'.le
  cases e <;> cases hp : j.1 <;>
    simp [beacon,lit,h,lowerEntry,excessEntry,hp,min_eq_right h'.le,max_eq_left h'.le,ht] at he ⊢

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Row formulas for isolated clusters and for one exceptional automorphism.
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
variable {x y : UnitsM M}
variable {τ σ ρ : Gal(K/ℚ)} {Z l k m : ℕ}
variable (a : Recipe B l Z) (x : UnitsM M)
omit [IsGalois ℚ K]
lemma region_row (ω : Fin N × Gal(K/ℚ)) (k : ℕ) :
    (region hζ N a x).row ω k =
      if ω.2 ∈ circlePair hζ x then a.atLevel k ω.1.val else 0 := by
  by_cases h : ω.2 ∈ circlePair hζ x <;> simp [Cluster.row,region,h,Recipe.atLevel]

lemma region_single (σ : Gal(K/ℚ)) (m k : ℕ) (ω : Fin N × Gal(K/ℚ)) :
    (region hζ N a x).single σ m k ω = if ω.2 ∈ circlePair hζ x then
      a.atLevel (if ω.2 = σ then k else m) ω.1.val else 0 :=
  region_row hζ a x ω _

lemma region_place :
    (region hζ N a x).place (fun i : MonoIdx l => i.val) =
      isolate Prod.snd (progression (2*l) (fun i : Fin N => a.base i.val)
        (fun i => a.shift i.val)) (circlePair hζ x) := by
  funext ω i
  rw [Cluster.place,region_row,isolate]
  split
  · simp only [Recipe.atLevel,progression,mul_comm i.val]
  rfl

lemma region_rebase (hs : σ ∈ circlePair hζ x) :
    region hζ N a x = region hζ N a (Torus.shade hζ σ) := by
  unfold region
  simp only [circle_eq hζ hs]

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
All single-exception rows have an exact scalar request in the corresponding district.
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
variable {x y : UnitsM M}
variable {τ σ ρ : Gal(K/ℚ)} {Z l k m : ℕ}
variable [NeZero B] (hw : wide M B) (a : Recipe B l Z)
omit [IsGalois ℚ K] in
lemma district_request (σ : Gal(K/ℚ)) (m k : ℕ) :
    (district hζ (Torus.shade hζ σ) hw N).request (colors σ (beacon m k) B N)
        (lowerEntry a m k) (excessEntry a m k) =
      (region hζ N a (Torus.shade hζ σ)).single σ m k := by
  funext ω
  simp only [region_single,in_circle,Locality.request,Pi.add_apply,Locality.marked,Locality.coreLine]
  let x := Torus.shade hζ σ
  let y := Torus.shade hζ ω.2
  change (if decide (nearby B x y ω.1.val) then
        lowerEntry a m k (siteIndex B x y ω.1.val) else 0) +
      (if lit (beacon m k) (decide (ω.2 = σ)) then
        (if decide (nearby B x y ω.1.val) then
          excessEntry a m k (siteIndex B x y ω.1.val) else 0) else 0) =
    if paired x y then a.atLevel (if ω.2 = σ then k else m) ω.1.val else 0
  by_cases h : nearby B x y ω.1.val
  · have he : decide (ω.2 = σ) → (siteIndex B x y ω.1.val).1 := by
      intro he'
      change signOf x y
      exact decide_eq_true (congrArg (Torus.shade hζ) (of_decide_eq_true he'))
    rw [ite_eq_left (decide_eq_true h),ite_eq_left (decide_eq_true h),ite_eq_left h.2,
      entries_eq _ _ _ _ _ he]
    simp only [siteIndex,dite_eq_left h.1,decide_eq_true_eq]
  rw [ite_eq_right (mt of_decide_eq_true h),ite_eq_right (mt of_decide_eq_true h),ite_self, add_zero]
  split
  · rename_i hp
    exact (a.outside _ (le_of_not_gt fun hi => h ⟨hi,hp⟩)).symm
  rfl

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
The scalar service for every single exceptional index includes the cluster center.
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
variable {x y : UnitsM M}
variable {τ σ ρ : Gal(K/ℚ)} {Z l k m : ℕ}
variable [NeZero B] {hw : wide M B} {s : Rates}
  {T : LeafMap Z (Portions B Z)} (a : Recipe B l s.Z)
variable {hζ : IsPrimitiveRoot ζ M} (hb : AllBanks hζ hw T s N)
variable [NeZero N]
include hb
lemma serve_at (σ : Gal(K/ℚ)) (hm : m ≤ 2*l) (hk : k ≤ 2*l) :
    Served K (sourceMenu hζ T N) (mayExit (units N) hζ (sortSize K))
      (realCost (units N)) s ((region hζ N a (Torus.shade hζ σ)).single σ m k) := by
  rw [← district_request hζ hw a]
  exact Exchange.Bank.service (hb σ (beacon m k)) (hb σ none) (entries_bound a hm hk)
    (entries_active a σ N)

lemma serve_in (hx : σ ∈ circlePair hζ x) (hm : m ≤ 2*l) (hk : k ≤ 2*l) :
    Served K (sourceMenu hζ T N) (mayExit (units N) hζ (sortSize K))
      (realCost (units N)) s ((region hζ N a x).single σ m k) := by
  rw [region_rebase hζ a x hx]
  exact serve_at a hb σ hm hk

lemma serve_center (σ : Gal(K/ℚ)) :
    Served K (sourceMenu hζ T N) (mayExit (units N) hζ (sortSize K))
      (realCost (units N)) s (fun ω => (region hζ N a (Torus.shade hζ σ)).row ω l) := by
  rw [show (fun ω => (region hζ N a (Torus.shade hζ σ)).row ω l) =
      (region hζ N a (Torus.shade hζ σ)).single σ l l by funext ω; simp [Cluster.single]]
  exact
    serve_at a hb σ (show l ≤ 2*l by omega) (show l ≤ 2*l by omega)

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Unit-band quadratic forms on constant-order subsets of conjugates.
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
variable {x y : UnitsM M}
variable {τ σ ρ : Gal(K/ℚ)} {Z l k m : ℕ}
variable [IsTotallyComplex K] (u : Fin N → ℝ) (S S' : Finset Gal(K/ℚ))
    (φ : K →+* ℂ) (e : Bool)
def straight := ∑ i : Fin N,
  u i * u i * (Torus.start (anchor i.val) - Torus.start (anchor (i.val+1)))

def bend (k : Bool) := ∑ i, ∑ j, u i * u j * inc k i.val j.val

def solo := straight u - bend u true / 2

def duet := -(bend u false / 2)

def plate : Profile K (Fin N) := fun i σ => if σ ∈ S then u i else 0

omit [IsGalois ℚ K] [IsTotallyComplex K] in
lemma plate_diag (h : S ⊆ S') :
    ∑ σ, ∑ i, plate u S i σ * plate u S' i σ *
        (Torus.start (units N i).lo⁻¹ - Torus.start (units N i).hi⁻¹) =
      S.card * straight u := by
  rw [← nsmul_eq_mul,← sum_const,← sum_subset (subset_univ S) (f:=fun σ =>
    ∑ i, plate u S i σ * plate u S' i σ *
      (Torus.start (units N i).lo⁻¹ - Torus.start (units N i).hi⁻¹))]
  · exact sum_congr rfl fun σ hσ => by
      simp only [straight,plate,ite_eq_left hσ,ite_eq_left (h hσ),units_lo,units_hi,anchor]
  intro σ _ hσ
  simp [plate,hσ]

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Splitting the interaction into the diagonal and its single conjugate partner.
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
variable {x y : UnitsM M}
variable {τ σ ρ : Gal(K/ℚ)} {Z l k m : ℕ}
variable [IsTotallyComplex K] (u : Fin N → ℝ) (S S' : Finset Gal(K/ℚ))
    (φ : K →+* ℂ) (e : Bool)
lemma plate_row (hσ : σ ∈ S) (hσ' : σ ∈ S') (ht : twin φ σ ∈ S' ↔ e = true) :
    ∑ i, ∑ ρ, ∑ j, plate u S i σ * plate u S' j ρ *
        interaction φ σ ρ (units N i) (units N j) =
      bend u true + if e then bend u false else 0 := by
  have he (i : Fin N) := split_interaction φ (twin_ne φ σ) i
    (fun ρ j => plate u S i σ * plate u S' j ρ)
  simp only [he]
  cases e <;> simp [plate,hσ,hσ',ht,sum_add_distrib,bend]

lemma plate_sum (h : S ⊆ S') (ht : ∀ σ ∈ S, twin φ σ ∈ S' ↔ e = true) :
    ∑ σ, ∑ i, ∑ ρ, ∑ j, plate u S i σ * plate u S' j ρ *
        interaction φ σ ρ (units N i) (units N j) =
      S.card * (bend u true + if e then bend u false else 0) := by
  rw [← nsmul_eq_mul,← sum_const,← sum_subset (subset_univ S) (f:=fun σ =>
    ∑ i, ∑ ρ, ∑ j, plate u S i σ * plate u S' j ρ *
      interaction φ σ ρ (units N i) (units N j))]
  · exact sum_congr rfl fun σ hσ => plate_row u S S' φ e hσ (h hσ) (ht σ hσ)
  intro σ _ hσ
  simp [plate,hσ]

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Energy per conjugate in a cluster and its diagonal and reflected coefficients.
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
variable {x y : UnitsM M}
variable {τ σ ρ : Gal(K/ℚ)} {Z l k m : ℕ}
variable [IsTotallyComplex K] (u : Fin N → ℝ) (S S' : Finset Gal(K/ℚ))
    (φ : K →+* ℂ) (e : Bool)
lemma plate_form (h : S ⊆ S') (ht : ∀ φ : K →+* ℂ, ∀ σ ∈ S, twin φ σ ∈ S' ↔ e = true) :
    realForm (units N) (plate u S) (plate u S') =
      S.card * (solo u + if e then duet u else 0) := by
  unfold realForm
  rw [← Fintype.expect_const (ι:=K →+* ℂ) ((S.card:ℝ) * _)]
  refine expect_congr rfl fun φ _ => ?_
  rw [arch_terms,plate_diag u S S' h,plate_sum u S S' φ e h (ht φ)]
  unfold solo duet
  split <;> ring

lemma single_form (σ : Gal(K/ℚ)) :
    realForm (units N) (plate u {σ}) (plate u {σ}) = solo u := by
  rw [plate_form u {σ} {σ} false (Subset.rfl)]
  · simp
  intro φ ρ hρ
  rw [mem_singleton.mp hρ]
  simp [twin_ne φ σ]

lemma circle_form (h : S ⊆ circlePair hζ x) :
    realForm (units N) (plate u S) (plate u (circlePair hζ x)) = S.card * (solo u + duet u) := by
  rw [plate_form u S _ true h]
  · simp
  intro φ σ hσ
  exact iff_of_true (in_circle.mpr (pair_link φ (in_circle.mp (h hσ)) (Or.inr rfl))) rfl

lemma full_form :
    realForm (units N) (plate (K:=K) u univ) (plate u univ) =
      Fintype.card Gal(K/ℚ) * (solo u + duet u) := by
  rw [plate_form u _ _ true (Subset.rfl)]
  · simp
  exact fun _ _ _ => iff_of_true (mem_univ _) rfl

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
A recipe expressed around its central profile, simultaneously on a cluster and at a single automorphism.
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
variable {x y : UnitsM M}
variable {τ σ ρ : Gal(K/ℚ)} {Z l k m : ℕ}
variable (a : Recipe B l Z) (x : UnitsM M)
def Recipe.coeff (N : ℕ) (i : Fin N) : ℝ := a.base i.val
def Recipe.central (N : ℕ) (i : Fin N) : ℝ := a.atLevel l i.val

lemma Recipe.atLevel_eq (i : Fin N) (k : ℕ) : (a.atLevel k i.val:ℝ) =
    a.central N i + Exchange.nearby l k * a.coeff N i := by
  simp only [Recipe.central,Recipe.atLevel,Exchange.nearby,Recipe.coeff,Nat.cast_add,Nat.cast_mul]
  ring

omit [IsGalois ℚ K]
lemma center_plate :
    asRow (fun ω => (region hζ N a x).row ω l) = plate (a.central N) (circlePair hζ x) := by
  funext i σ
  simp only [asRow,region_row,plate,Recipe.central,Nat.cast_ite,Nat.cast_zero]

lemma single_plate (h : σ ∈ circlePair hζ x) (m k : ℕ) :
    asRow ((region hζ N a x).single σ m k) =
      plate (a.central N) (circlePair hζ x) +
        Exchange.nearby l m • (plate (a.coeff N) (circlePair hζ x) - plate (a.coeff N) {σ}) +
        Exchange.nearby l k • plate (a.coeff N) {σ} := by
  funext i ρ
  by_cases he : ρ = σ
  · subst ρ
    simp [asRow,region_single,plate,h,Recipe.atLevel_eq a i]
  by_cases hp : ρ ∈ circlePair hζ x <;>
    simp [asRow,region_single,plate,hp,he,Recipe.atLevel_eq a i]

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
The two coefficients of the clipping calculation and the central per-conjugate price.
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
variable {x y : UnitsM M}
variable {τ σ ρ : Gal(K/ℚ)} {Z l k m : ℕ}
variable (a : Recipe B l Z) (x : UnitsM M)
variable [IsTotallyComplex K]
def slopeAt (N : ℕ) (σ : Gal(K/ℚ)) := 2 *
  realForm (units N) (plate (a.coeff N) {σ}) (plate (a.central N) (circlePair hζ x))

lemma region_motion (h : σ ∈ circlePair hζ x) (m i k : ℕ) :
    realCost (units N) ((region hζ N a x).single σ m k) -
      realCost (units N) ((region hζ N a x).single σ m i) =
    motion (solo (a.coeff N)) (duet (a.coeff N)) (slopeAt hζ a x N σ)
      (Exchange.nearby l i) (Exchange.nearby l k) (Exchange.nearby l m) := by
  have he := circle_form hζ (a.coeff N) {σ} (singleton_subset_iff.mpr h)
  rw [card_singleton,Nat.cast_one,one_mul] at he
  unfold realCost
  rw [single_plate hζ a x h,single_plate hζ a x h,polar_move (law_real _),single_form,he, add_sub_cancel_left]
  rfl

lemma center_price :
    realCost (units N) (fun ω => (region hζ N a x).row ω l) =
      (circlePair hζ x).card * (solo (a.central N) + duet (a.central N)) := by
  rw [realCost,center_plate,circle_form hζ _ _ (Subset.rfl)]

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Zero orders can be discharged at exactly zero price.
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
variable {x y : UnitsM M}
variable {τ σ ρ : Gal(K/ℚ)} {Z l k m : ℕ}
lemma zero_exit (hM : 2 < M) : mayExit (units N) hζ (sortSize K) 0 0 := by
  let P : RareProfile (Fin N) hζ 1 :=
    ⟨fun _ _ => 0, fun _ _ => 0,true,fun _ _ _ => rfl,fun _ _ => by simp⟩
  have hs : P.source hζ = 0 := by funext ω; simp [RareProfile.source,P]
  have hc (g : Gal(K/ℚ)) : cheap (units N) hζ (terminalProfile hζ (P.resolved hζ) g) 0 := by
    have he : terminalProfile hζ (P.resolved hζ) g = 0 := by
      funext i σ
      simp [terminalProfile,RareProfile.resolved,P]
    rw [he]
    exact fun V => Eventually.of_forall fun Q => ((law_augmented V ground hζ Q).zero 0).le
  have he := exit_by_energy hζ P hM hc
  have hz : asRow (0 : Fin N × Gal(K/ℚ) → ℕ) = 0 := by funext i σ; simp [asRow]
  rw [hs,realCost,hz,(law_real _).zero,neg_zero,add_zero] at he
  exact he

end OrderTriple.Realization
end
