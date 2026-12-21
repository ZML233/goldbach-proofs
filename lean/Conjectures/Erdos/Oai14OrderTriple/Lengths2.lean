import Conjectures.Erdos.Oai14OrderTriple.GraphBalance
import Conjectures.Erdos.Oai14OrderTriple.Ledger2

/-
SPDX-License-Identifier: Apache-2.0
Exact determinant charge of all row multipliers, summed over active levels.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement Placement.Terrace OrderTriple.Tensor OrderTriple.Reduction Matrix
variable [LinearOrder H] [DecidableEq P] {L : Forms K P rank} {size : Channel P rank → ℝ}
    {X X' : Tensor.RowData K (Channel P rank)} {a b : H → Bool} {F : Spectral.Flag}
    {U w : ℝ} {d : H → ℝ}
variable {I : Type} [Fintype I] [DecidableEq I]
    {Y₀ : Tensor.RowData K I} {σ : K →+* ℂ} {i : I} {r g l : ℝ}
open Module
variable {k : BlockIndex rank} {γ : BlockIndex rank → ℝ} {A D : ℝ} 
    {m : Matrix P (BlockIndex rank) ℂ}
variable {M : RationalForms K P rank}
open Jets Prism
variable {z : K} {τ : Gal(K/ℚ)} {q : P → ℕ} {b₀ : BlockIndex rank → ℕ}
    {v : FinPlace K}
namespace Tableau
variable (T : Tableau M z τ q b₀) (e : Enlargement M size A)
def amount (l : ℕ) := (cutMatrix T.via ((T.prepared e).label l)).det

lemma volume_eq (l : ℕ) :
    T.amount e l = (T.prepared e).vol l * ∏ p : Belt q l, (e.t p.val:K) := by
  let f := (T.prepared e).label l
  have he : cutMatrix T.via f = cutMatrix (T.prepared e).transition f *
      diagonal (fun i : Belt b₀ l => (e.t (f i).val:K)) := by
    ext i j
    rw [mul_diagonal]
    change T.via i.val (f j).val = (T.prepared e).transition i.val (f j).val * _
    rw [T.factors_eq e i.val ((Nat.zero_le l).trans_lt i.property)]
    exact (div_mul_cancel₀ _ (show (e.t (f j).val:K) ≠ 0 by exact_mod_cast (e.pos _).ne')).symm
  unfold amount Adapted.vol
  rw [he,det_mul,det_diagonal]
  exact congrArg (_ * ·) (Equiv.prod_comp f (fun p => (e.t p.val:K)))

lemma nonzero (l : ℕ) : T.amount e l ≠ 0 := by
  rw [volume_eq]
  exact mul_ne_zero ((T.prepared e).det_ne l) (prod_ne_zero_iff.mpr fun p _ => by
    exact_mod_cast (e.pos p.val).ne')

lemma fees (v : FinPlace K) {N : ℕ} (hq : ∀ p, q p ≤ N) :
    ∑ l ∈ range N, chargeAt v τ (T.amount e l) =
      (T.prepared e).localDet v N + ∑ p, (q p:ℝ) * chargeAt v τ (e.t p) := by
  have ht (p : P) : (e.t p:K) ≠ 0 := by exact_mod_cast (e.pos p).ne'
  have h (l : ℕ) : chargeAt v τ (T.amount e l) = chargeAt v τ ((T.prepared e).vol l) +
      ∑ p : Belt q l, chargeAt v τ (e.t p.val) := by
    rw [volume_eq,charge_mul _ _ (show (T.prepared e).vol l ≠ 0 from
      (T.prepared e).det_ne l) (prod_ne_zero_iff.mpr fun p _ => ht p.val),
      charge_prod _ _ (fun p : Belt q l => (e.t p.val:K)) (fun p => ht p.val)]
  simp only [h,sum_add_distrib]
  rw [layer_sum q hq (fun p => chargeAt v τ (e.t p))]
  rfl

end Tableau

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Distribution of the finite-place functional across the graph accounting identities.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement Placement.Terrace OrderTriple.Tensor OrderTriple.Reduction Matrix
variable [LinearOrder H] [DecidableEq P] {L : Forms K P rank} {size : Channel P rank → ℝ}
    {X X' : Tensor.RowData K (Channel P rank)} {a b : H → Bool} {F : Spectral.Flag}
    {U w : ℝ} {d : H → ℝ}
variable {I : Type} [Fintype I] [DecidableEq I]
    {Y₀ : Tensor.RowData K I} {σ : K →+* ℂ} {i : I} {r g l : ℝ}
open Module
variable {k : BlockIndex rank} {γ : BlockIndex rank → ℝ} {A D : ℝ} 
    {m : Matrix P (BlockIndex rank) ℂ}
variable {M : RationalForms K P rank}
open Jets Prism
variable {z : K} {τ : Gal(K/ℚ)} {q : P → ℕ} {b₀ : BlockIndex rank → ℕ}
    {v : FinPlace K}
open Relief Weighted
open scoped BigOperators
variable {Q : Finset Nat.Primes} {N : ℕ}
lemma local_add (Q : Finset Nat.Primes) (f g : FinPlace K → ℝ) :
    localSum Q (fun v => f v + g v) = localSum Q f + localSum Q g := by
  simp only [localSum,mul_add,sum_add_distrib]

lemma local_sub (Q : Finset Nat.Primes) (f g : FinPlace K → ℝ) :
    localSum Q (fun v => f v - g v) = localSum Q f - localSum Q g := by
  simp only [localSum,mul_sub,sum_sub_distrib]

lemma local_mul (Q : Finset Nat.Primes) (c : ℝ) (f : FinPlace K → ℝ) :
    localSum Q (fun v => c * f v) = c * localSum Q f := by
  rw [localSum,localSum,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm .. 

lemma local_sum {ι : Type} (Q : Finset Nat.Primes) (s : Finset ι) (f : ι → FinPlace K → ℝ) :
    localSum Q (fun v => ∑ i ∈ s, f i v) = ∑ i ∈ s, localSum Q (f i) := by
  simp only [localSum,mul_sum]
  rw [sum_comm]

lemma local_width {α : Type} [Fintype α] (Q : Finset Nat.Primes) (f : α → Band)
    (a : α → Gal(K/ℚ) → FinPlace K → ℝ) :
    localSum Q (fun v => widthSum f (fun i τ => a i τ v)) =
      widthSum f (fun i τ => localSum Q (a i τ)) := by
  simp only [widthSum,local_sum,local_mul]

lemma at_nat (K : Type) [Field K] [NumberField K] (n : ℕ) :
    atInfinity (n:K) = log n := by
  simp [atInfinity]

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Integrated intrinsic determinants after the archimedean change of scale.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement Placement.Terrace OrderTriple.Tensor OrderTriple.Reduction Matrix
variable [LinearOrder H] [DecidableEq P] {L : Forms K P rank} {size : Channel P rank → ℝ}
    {X X' : Tensor.RowData K (Channel P rank)} {a b : H → Bool} {F : Spectral.Flag}
    {U w : ℝ} {d : H → ℝ}
variable {I : Type} [Fintype I] [DecidableEq I]
    {Y₀ : Tensor.RowData K I} {σ : K →+* ℂ} {i : I} {r g l : ℝ}
open Module
variable {k : BlockIndex rank} {γ : BlockIndex rank → ℝ} {A D : ℝ} 
    {m : Matrix P (BlockIndex rank) ℂ}
variable {M : RationalForms K P rank}
open Jets Prism
variable {z : K} {τ : Gal(K/ℚ)} {q : P → ℕ} {b₀ : BlockIndex rank → ℕ}
    {v : FinPlace K}
open Relief Weighted
open scoped BigOperators
variable {Q : Finset Nat.Primes} {N : ℕ}
namespace Tableau
variable (T : Tableau M z τ q b₀) (e : Enlargement M size A)

def price (N : ℕ) := ∑ l ∈ range N, atInfinity (T.amount e l)

lemma cost (hq : ∀ p, q p ≤ N) :
    ∀ᶠ Q in atTop, localSum Q (fun v => (T.prepared e).localDet v N) =
      T.price e N - ∑ p, q p * log (e.t p) := by
  have hc : ∀ᶠ Q in atTop, ∀ l ∈ range N, localSum Q
      (fun v => chargeAt v τ (T.amount e l)) = atInfinity (T.amount e l) :=
    (eventually_all_finset _).mpr fun l _ => all_charges τ _
  have hp : ∀ᶠ Q in atTop, ∀ p, localSum Q (fun v => chargeAt v τ (e.t p)) =
      log (e.t p) := by
    refine eventually_all.mpr fun p => ?_
    rw [← at_nat K (e.t p)]
    exact all_charges τ _
  filter_upwards [hc,hp] with Q h₁ h₂
  have he := congrArg (localSum Q) (funext fun v => T.fees e v hq)
  simp only [local_sum,local_mul,local_add,h₂] at he
  rw [eq_sub_iff_add_eq,← he]
  exact sum_congr rfl h₁

end Tableau

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Converting integrated packet multiplicities into scaled packet masses.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open Placement.Terrace Atlas OrderTriple.Graph OrderTriple.Column Spectral
variable {K : Type} [Field K] [NumberField K] {H J α : Type} [Fintype H] [Fintype J]
    [LinearOrder H] [DecidableEq J] [LinearOrder α] [Fintype α] {rank : H → ℕ} {T : Layout}
    {G : Mesh α} {Y : ℕ → Pattern T K α} {n : ℕ} {sym : J → Fin (n+1)}
    {E : Endowment K} {A₁ : Tariff E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
open Relief Module
variable {Q : Finset Nat.Primes} {A D : ℝ}
    {C : RationalForms K J rank} {γ : BlockIndex rank → ℝ}
    {β : α → Gal(K/ℚ) → BlockIndex rank → ℕ}
    {size : Channel J rank → ℝ}
omit [DecidableEq J] [Fintype J] [Fintype α] in
lemma count_output (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1)) (j : J) (u : α) (τ : Gal(K/ℚ)) :
    Graph.counts Y sym u τ j = atOutput (Y (sym j).val) u τ := by
  simp only [Graph.counts,Terrace.layers,atOutput,onLeaf,Mosaic.binary,row,Finset.card_filter]
  exact sum_congr rfl fun i _ => by by_cases hi : u ∈ Y (sym j).val (i,τ) <;> simp only [hi,ite_true,ite_false]

omit [DecidableEq J] in
lemma transfer_rates (G : Mesh α) (z : ℝ) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    (b : J → ℝ) :
    widthSum (tile G z) (fun u τ => ∑ j, (Graph.counts Y sym u τ j:ℝ) * b j) =
      ∑ j, volume G z (Y (sym j).val) * b j := by
  simp only [widthSum,← mass_output,Atlas.mass,count_output,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [sum_comm (f:=fun j u => ∑ τ, (tile G z u).width * ((atOutput (Y (sym j).val) u τ:ℝ)*b j))]
  exact sum_congr rfl fun u _ => Finset.sum_comm

omit [DecidableEq J] [LinearOrder H] in
lemma pure_volumes (rank : H → ℕ) (hem : ∀ k, Y 0 k = ∅) :
    volumes G z Y (Graph.symbols rank sym) = volumes G z Y sym := by
  rw [volumes,Fintype.sum_sum_type]
  have hz : volume G z (Y 0) = 0 := by simp [volume,R,row,hem]
  simp [Graph.symbols,hz,volumes]

lemma unit_cost_nonneg (Y : Pattern T K α) (G : Mesh α) (z : ℝ) :
    0 ≤ volume G z Y := by
  rw [← mass_output,Atlas.mass]
  exact sum_nonneg fun i _ => mul_nonneg (Band.width_pos _).le
    (sum_nonneg fun _ _ => Nat.cast_nonneg _)

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
The finite costs of a complete family of triangular data.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open Placement.Terrace Atlas OrderTriple.Graph OrderTriple.Column Spectral
variable {K : Type} [Field K] [NumberField K] {H J α : Type} [Fintype H] [Fintype J]
    [LinearOrder H] [DecidableEq J] [LinearOrder α] [Fintype α] {rank : H → ℕ} {T : Layout}
    {G : Mesh α} {Y : ℕ → Pattern T K α} {n : ℕ} {sym : J → Fin (n+1)}
    {E : Endowment K} {A₁ : Tariff E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
open Relief Module
variable {Q : Finset Nat.Primes} {A D : ℝ}
    {C : RationalForms K J rank} {γ : BlockIndex rank → ℝ}
    {β : α → Gal(K/ℚ) → BlockIndex rank → ℕ}
    {size : Channel J rank → ℝ}
abbrev Delivery (C : RationalForms K J rank) (x : K) (Y : ℕ → Pattern T K α)
    (sym : J → Fin (n+1)) (β : α → Gal(K/ℚ) → BlockIndex rank → ℕ) :=
  ∀ u τ, Tableau C x τ (Graph.counts Y sym u τ) (β u τ)

variable {x : K} (D₀ : Delivery C x Y sym β) (e : Enlargement C size A)

def delivered : Organized e.L x Y sym β := fun u τ => (D₀ u τ).prepared e

def totalPrice (G : Mesh α) (z : ℝ) :=
  widthSum (tile G z) (fun u τ => (D₀ u τ).price e (Fintype.card T.Loc))

lemma integrated_chart (G : Mesh α) (z : ℝ) :
    ∀ᶠ Q in atTop, localSum Q (fun v => widthSum (tile G z)
      (fun u τ => (delivered D₀ e u τ).localDet v (Fintype.card T.Loc))) =
      totalPrice D₀ e G z - ∑ j, volume G z (Y (sym j).val) * log (e.t j) := by
  have hh : ∀ᶠ Q in atTop, ∀ u τ, localSum Q
      (fun v => (delivered D₀ e u τ).localDet v (Fintype.card T.Loc)) =
      (D₀ u τ).price e (Fintype.card T.Loc) -
        ∑ j, Graph.counts Y sym u τ j * log (e.t j) :=
    eventually_all.mpr fun u => eventually_all.mpr fun τ =>
      (D₀ u τ).cost e (symbol_limit u τ)
  filter_upwards [hh] with Q hQ
  rw [local_width,← transfer_rates G z Y sym (fun j => log (e.t j)),totalPrice]
  simp only [hQ,widthSum,sum_sub_distrib,mul_sub]

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Removing a common additive constant and bounding the remaining flag error.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open Placement.Terrace Atlas OrderTriple.Graph OrderTriple.Column Spectral
variable {K : Type} [Field K] [NumberField K] {H J α : Type} [Fintype H] [Fintype J]
    [LinearOrder H] [DecidableEq J] [LinearOrder α] [Fintype α] {rank : H → ℕ} {T : Layout}
    {G : Mesh α} {Y : ℕ → Pattern T K α} {n : ℕ} {sym : J → Fin (n+1)}
    {E : Endowment K} {A₁ : Tariff E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
open Relief Module
variable {Q : Finset Nat.Primes} {A D : ℝ}
    {C : RationalForms K J rank} {γ : BlockIndex rank → ℝ}
    {β : α → Gal(K/ℚ) → BlockIndex rank → ℕ}
    {size : Channel J rank → ℝ}
open Short
def flagPay (K : Type) [Field K] [NumberField K] (F : Flag) (γ : BlockIndex rank → ℝ) (D : ℝ) :=
  finrank ℚ K * (∑ i : BlockIndex rank, (flagWeight F i.2 * γ i + |flagWeight F i.2| * D))

omit [Fintype J] [DecidableEq J] [LinearOrder H] in
lemma flag_bound (X : Tensor.RowData K (Channel J rank)) (F : Flag)
    (h : ∀ i, |Graph.length X (.inr i) - finrank ℚ K * (γ i-A)| ≤ finrank ℚ K * D) :
    effect X F ≤ flagPay K F γ D := by
  let m := (finrank ℚ K:ℝ)
  have he : (∑ i : BlockIndex rank, flagWeight F i.2 * (m*A)) = 0 := by
    rw [← sum_mul,block_trace,zero_mul]
  rw [effect,← add_zero (∑ i : BlockIndex rank, flagWeight F i.2 * Graph.length X (.inr i)),
    ← he,← sum_add_distrib,flagPay,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have hh := mul_le_mul_of_nonneg_left (h i) (abs_nonneg (flagWeight F i.2))
  rw [← abs_mul] at hh
  have hb := (le_abs_self _).trans hh
  dsimp [m]; linarith

omit [Fintype J] [DecidableEq J] [LinearOrder H] in
lemma flag_void (v : FinPlace K) (X : Tensor.RowData K (Channel J rank))
    (h : E.w v = 0) : effect X (E.flag v) = flagPay K (E.flag v) γ D := by
  have he : (E.flag v).w = 0 := by change E.w v * lp v = 0; rw [h,zero_mul]
  simp [effect,flagPay,flagWeight,he]

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Orthogonal charts for a direct sum, in the prescribed block order.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement Placement.Terrace OrderTriple.Tensor OrderTriple.Reduction Matrix
variable [LinearOrder H] [DecidableEq P] {L : Forms K P rank} {size : Channel P rank → ℝ}
    {X X' : Tensor.RowData K (Channel P rank)} {a b : H → Bool} {F : Spectral.Flag}
    {U w : ℝ} {d : H → ℝ}
variable {I : Type} [Fintype I] [DecidableEq I]
    {Y₀ : Tensor.RowData K I} {σ : K →+* ℂ} {i : I} {r g l : ℝ}
open Module
variable {k : BlockIndex rank} {γ : BlockIndex rank → ℝ} {A D : ℝ} 
    {m : Matrix P (BlockIndex rank) ℂ}
variable {M : RationalForms K P rank}
open Cyclic
variable {s : Shape} {U V W Z : Matrix I I ℂ} {f : I → ℝ}
    {B : Matrix (BlockIndex rank) (BlockIndex rank) ℂ}
    {h₀ : I → ℕ} {J : Type}
def profileLog (rank : H → ℕ) (u : H → ℝ) : BlockIndex rank → ℝ :=
  fun i => logsize (u i.1) i.2

variable {u : H → ℝ} (P : Type) [Fintype P]
    (L₀ : ∀ h, Ortho s (rank h) (atBlock σ (rank h) F (a h)) (a h) (u h))

def combined_orthogonal : Diagonalization (blocksAt σ rank F a) (metric s rank)
    (orderIn P rank a) (profileLog rank u) where
  L := blockDiagonal' fun h => (L₀ h).changeRow
  diag := by
    rintro ⟨h,i⟩
    rw [blockDiagonal'_apply_eq]
    exact (L₀ h).leading i
  tri := by
    rintro ⟨h,i⟩ ⟨k,j⟩ hn he
    by_cases hc : h = k
    · subst k
      rw [blockDiagonal'_apply_eq]
      apply (L₀ h).vanishes
      have hi : i ≠ j := by rintro rfl; contradiction
      simp [orderIn,schedule,order,Fin.val_rev] at he
      have hij : i.val ≠ j.val := fun h => hi (Fin.ext h)
      have hi₁ : i.val < rank h + 1 := i.isLt
      have hj₁ : j.val < rank h + 1 := j.isLt
      simp only [Fin.lt_def]
      split <;> split at he <;> first | omega | contradiction
    exact blockDiagonal'_apply_ne _ _ _ hc
  V := blockDiagonal' fun h => (L₀ h).V
  unit := by
    rw [blockDiagonal'_conjTranspose,← blockDiagonal'_mul]
    simp only [fun h => (L₀ h).unity]
    exact blockDiagonal'_one
  eq := by
    have he : blocksAt σ rank F a =
        blockDiagonal' (fun h => atBlock σ (rank h) F (a h)) :=
      blockDiagonal'_map (fun h => optionBlock K (rank h) F (a h)) (fun x => σ (x:K)) (by simp)
    rw [he,metric,← blockDiagonal'_mul,← blockDiagonal'_mul]
    simp only [fun h => (L₀ h).eq,blockDiagonal'_mul]
    rw [show blockDiagonal' (fun h => Sym.scale (logsize (n:=rank h) (u h))) =
        Sym.scale (profileLog rank u) from blockDiagonal'_diagonal (fun h i => gain (logsize (u h) i))]

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Two simultaneous families of archimedean models for a rational frame.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement Placement.Terrace OrderTriple.Tensor OrderTriple.Reduction Matrix
variable [LinearOrder H] [DecidableEq P] {L : Forms K P rank} {size : Channel P rank → ℝ}
    {X X' : Tensor.RowData K (Channel P rank)} {a b : H → Bool} {F : Spectral.Flag}
    {U w : ℝ} {d : H → ℝ}
variable {I : Type} [Fintype I] [DecidableEq I]
    {Y₀ : Tensor.RowData K I} {σ : K →+* ℂ} {i : I} {r g l : ℝ}
open Module
variable {k : BlockIndex rank} {γ : BlockIndex rank → ℝ} {A D : ℝ} 
    {m : Matrix P (BlockIndex rank) ℂ}
variable {M : RationalForms K P rank}
open Cyclic
variable {s : Shape} {U V W Z : Matrix I I ℂ} {f : I → ℝ}
    {B : Matrix (BlockIndex rank) (BlockIndex rank) ℂ}
    {h₀ : I → ℕ} {J : Type}
lemma atBlock_base (σ : K →+* ℂ) (F : Flag) (n : ℕ) : atBlock σ n F false = 1 := by
  ext i j
  simp [atBlock,atPlace,optionBlock,Matrix.one_apply,apply_ite]

lemma atBlock_flag (σ : K →+* ℂ) (F : Flag) (n : ℕ) :
    atBlock σ n F true = rep n (F.mat.map (Int.castRingHom ℂ)) := by
  rw [← rep_map]
  ext i j
  simp [atBlock,atPlace,optionBlock]

lemma StableFrame.models (ht : StableFrame M s D)
    (hc : (Fintype.card (BlockIndex rank):ℝ) ≤ exp g) (F : Flag) (a : H → Bool)
    (u : H → ℝ)
    (ho : ∀ (σ : K →+* ℂ) h,
      Nonempty (Ortho s (rank h) (atBlock σ (rank h) F (a h)) (a h) (u h))) :
    Model M F a (profileLog rank u) (D+g) :=
  fun σ k => ⟨(combined_orthogonal P (fun h => (ho σ h).some)).bracket (ht σ).some hc k⟩

lemma StableFrame.pure (ht : StableFrame M s D)
    (hc : (Fintype.card (BlockIndex rank):ℝ) ≤ exp g) (F : Flag) :
    Model M F (fun _ => false) (profileLog rank fun _ => naturalLog s) (D+g) := by
  apply ht.models hc
  intro σ h
  rw [atBlock_base]; exact orthogonal_base _ _

lemma StableFrame.perturb (ht : StableFrame M s D)
    (hc : (Fintype.card (BlockIndex rank):ℝ) ≤ exp g) (F : Flag) :
    Model M F (fun _ => true) (profileLog rank fun _ => s.penalty F) (D+g) := by
  apply ht.models hc
  intro σ h
  rw [atBlock_flag]; exact orthogonal_flag _ _ _

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
The flag weights and the pure symmetric metric, summed across all blocks.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open Placement.Terrace Atlas OrderTriple.Graph OrderTriple.Column Spectral
variable {K : Type} [Field K] [NumberField K] {H J α : Type} [Fintype H] [Fintype J]
    [LinearOrder H] [DecidableEq J] [LinearOrder α] [Fintype α] {rank : H → ℕ} {T : Layout}
    {G : Mesh α} {Y : ℕ → Pattern T K α} {n : ℕ} {sym : J → Fin (n+1)}
    {E : Endowment K} {A₁ : Tariff E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
open Relief Module
variable {Q : Finset Nat.Primes} {A D : ℝ}
    {C : RationalForms K J rank} {γ : BlockIndex rank → ℝ}
    {β : α → Gal(K/ℚ) → BlockIndex rank → ℕ}
    {size : Channel J rank → ℝ}
variable {M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin)}
    (D₀ : Delivery C E.z Y sym A₁.orders)
    (e : Enlargement C (Reduction.bare G Y (Graph.symbols rank sym)) A)
    {X : Tensor.RowData K (Channel J rank)} {X' : FinPlace K → Tensor.RowData K (Channel J rank)}
variable [IsGalois ℚ K]
variable {γ' : FinPlace K → BlockIndex rank → ℝ}
open OrderTriple.Sym OrderTriple.Short Cyclic Cyclic.Bridge Weighted OrderTriple.Mass
variable {s : Shape} {F : Flag} {j : ℕ}
lemma flag_logsize (s : Shape) (n : ℕ) (F : Flag) :
    ∑ i : N n, flagWeight F i * logsize (s.penalty F) i = index n * F.w * s.penalty F := by
  have he (i : N n) : flagWeight F i = F.w*i.val + (-(n/2:ℝ)*F.w) := by
    unfold flagWeight; ring
  simp only [he,packet_logsize]
  ring

omit [LinearOrder H] in
lemma flag_total (rank : H → ℕ) (s : Shape) (F : Flag) :
    (∑ i : BlockIndex rank, flagWeight F i.2 * profileLog rank (fun _ => s.penalty F) i) =
      totalIndex rank * F.w * s.penalty F := by
  simp only [Fintype.sum_sigma,profileLog,flag_logsize,totalIndex,sum_mul]

def unsigned (rank : H → ℕ) (F : Flag) := ∑ i : BlockIndex rank, |flagWeight F i.2|

omit [LinearOrder H] [IsGalois ℚ K] in
lemma flag_exact (rank : H → ℕ) (s : Shape) (F : Flag) (D : ℝ) :
    flagPay K F (profileLog rank (fun _ => s.penalty F)) D =
      finrank ℚ K * (totalIndex rank * F.w * s.penalty F + unsigned rank F * D) := by
  rw [flagPay,sum_add_distrib,flag_total,← sum_mul]
  rfl

omit [LinearOrder H] in
lemma monotone_price (rank : H → ℕ) (u : H → ℝ) (d : H → ℝ) :
    ∑ i : BlockIndex rank, d i.1 * profileLog rank u i =
      ∑ h, d h * totalLog (rank h) := by
  rw [Fintype.sum_sigma]
  simp only [profileLog,← Finset.mul_sum,total_logsize]

end OrderTriple.Press
end
