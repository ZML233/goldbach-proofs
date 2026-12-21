import Conjectures.Erdos.Oai14OrderTriple.Translations
import Conjectures.Erdos.Oai14OrderTriple.UnitModel

/-
SPDX-License-Identifier: Apache-2.0
Natural-valued profiles for all unit grids at once, with restriction and translation.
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
abbrev Counts (K : Type) [Field K] [NumberField K] := ℕ → Gal(K/ℚ) → ℕ

def selectN (N : ℕ) (x : Counts K) (ω : Fin N × Gal(K/ℚ)) := x ω.1.val ω.2
def numeric (x : Counts K) : Stream K := fun i σ => x i σ
def spun (g : Gal(K/ℚ)) (x : Counts K) : Counts K := fun i σ => x i (g*σ)
def Binary (x : Counts K) := ∀ i σ, x i σ ≤ 1

omit [IsGalois ℚ K] in
lemma numeric_select (x : Counts K) :
    asRow (selectN N x) = cut N (numeric x) := rfl

omit [IsGalois ℚ K] in
lemma numeric_spun (g : Gal(K/ℚ)) (x : Counts K) :
    cut N (numeric (spun g x)) = movedBy g (asRow (selectN N x)) := rfl

omit [IsGalois ℚ K] in
lemma numeric_add (x y : Counts K) :
    numeric (x+y) = numeric x + numeric y := by
  funext i σ; simp [numeric]

omit [IsGalois ℚ K] in
lemma numeric_sum (f : I → Counts K) :
    numeric (∑ i, f i) = ∑ i, numeric (f i) := by
  funext j σ
  simp [numeric]

omit [IsGalois ℚ K] in
lemma numeric_many (Z : ℕ) (x : Counts K) :
    numeric (Z • x) = (Z:ℝ) • numeric x := by
  funext i σ; simp [numeric]

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Read a finite tree of binary streams as a packet on the mesh.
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
def leaves (N : ℕ) (L : T.Loc → Counts K) : Pattern T K (Fin N) :=
  fun k => univ.filter (fun i => L k.1 i.val k.2 = 1)

variable {L : T.Loc → Counts K} (hL : ∀ l, Binary (L l))
omit [IsGalois ℚ K]
include hL in
lemma leaf_tally (N : ℕ) : tallyAt (leaves N L) = selectN N (∑ l, L l) := by
  funext ω
  simp only [tallyAt,selectN,Finset.sum_apply]
  rw [Finset.card_filter]
  refine sum_congr rfl fun i _ => ?_
  have h := hL i ω.1.val ω.2
  simp [leaves]
  split <;> omega

include hL in
lemma leaf_atom (N : ℕ) (g : Gal(K/ℚ)) (l : T.Loc) :
    Torus.atom (shiftPattern (leaves N L) g) l = cut N (numeric (spun g (L l))) := by
  funext i σ
  have h := hL l i.val (g*σ)
  simp [Torus.atom,markedProfile,realOrders,Mosaic.binary,Press.row,shiftPattern,
    leaves,cut,numeric,spun]
  rcases Nat.eq_zero_or_pos (L l i.val (g*σ)) with h'|h'
  · simp [h']
  simp [show L l i.val (g*σ) = 1 by omega]

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
The total reciprocal width is at most one, giving a uniform packet mass bound.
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
def leafBudget (K : Type) [Field K] [NumberField K] (T : Layout) : ℝ :=
  Fintype.card Gal(K/ℚ) * (Fintype.card T.Loc:ℝ)

omit [IsGalois ℚ K] in
lemma packet_bound (X : Pattern T K (Fin N)) (i : Fin N) (σ : Gal(K/ℚ)) :
    packet X i σ ≤ Fintype.card T.Loc := by
  rw [← atom_sum]
  simp only [Finset.sum_apply]
  apply (sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans_eq
  · simp
  intro l _
  unfold Torus.atom markedProfile realOrders Mosaic.binary
  split <;> simp

omit [IsGalois ℚ K] in
lemma packet_mass (X : Pattern T K (Fin N)) :
    Torus.mass (units N) (packet X) ≤ leafBudget K T := by
  apply le_trans (b:=∑ i : Fin N, (units N i).width * leafBudget K T)
  · apply sum_le_sum
    intro i _
    refine mul_le_mul_of_nonneg_left ?_ (Band.width_pos _).le
    apply (sum_le_sum (s:=univ) fun σ _ => packet_bound X i σ).trans_eq
    rw [sum_const,card_univ,nsmul_eq_mul,leafBudget]
  rw [← sum_mul,units_width]
  have h := edge_pos N
  apply mul_le_of_le_one_left
  · unfold leafBudget; positivity
  exact sub_le_self _ (by positivity)

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
The complete packet profile is the restriction of its leaf sum at every translate.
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
omit [IsGalois ℚ K]
lemma spun_sum (g : Gal(K/ℚ)) (x : I → Counts K) :
    spun g (∑ i, x i) = ∑ i, spun g (x i) := by
  funext j σ; simp [spun]

lemma spun_many (g : Gal(K/ℚ)) (x : Counts K) :
    spun g (Z • x) = Z • spun g x := by funext j σ; simp [spun]

lemma cut_sum (N : ℕ) (x : I → Stream K) :
    cut N (∑ i, x i) = ∑ i, cut N (x i) := by funext i σ; simp [cut]

lemma packet_rows {L : T.Loc → Counts K} (hL : ∀ l, Binary (L l))
    (g : Gal(K/ℚ)) (N : ℕ) :
    packet (shiftPattern (leaves N L) g) = cut N (numeric (spun g (∑ l, L l))) := by
  simp only [← atom_sum,leaf_atom hL,spun_sum,numeric_sum,cut_sum]

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Index packets by the dyadic boost and the individual carry summands.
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
namespace LeafMap
variable (U : LeafMap Z I) (b : Counts K) (L : I → Counts K)
def components (j : U.tree.Loc) : Counts K := Sum.elim (fun _ => b) L (U.addr.symm j)

omit [Fintype I] [IsGalois ℚ K] in
lemma components_left (j : Fin Z) : U.components b L (U.addr (.inl j)) = b := by
  simp [components]

omit [Fintype I] [IsGalois ℚ K] in
lemma components_right (j : I) : U.components b L (U.addr (.inr j)) = L j := by
  simp [components]

omit [Fintype I] [IsGalois ℚ K] in
lemma binary (hb : Binary b) (hL : ∀ j, Binary (L j)) : ∀ j, Binary (U.components b L j) := by
  intro j
  obtain ⟨j,rfl⟩ := U.addr.surjective j
  rcases j with j|j
  · rwa [components_left]
  rw [components_right]; exact hL _

omit [IsGalois ℚ K] in
lemma sum : ∑ j, U.components b L j = (∑ j, L j) + Z • b := by
  rw [← Equiv.sum_comp U.addr,Fintype.sum_sum_type]
  simp [components_left,components_right,add_comm]
end LeafMap

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Separate the quadratic core and the finitely many carry charges in the leaf sum.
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
variable (U : LeafMap Z I) (b₀ : Counts K) (L : I → Counts K) (g : Gal(K/ℚ)) {C : ℝ}
def demands (b : Stream K) (Y : I → Stream K) (s : Trial K) :=
  (∑ i, energy hζ (Y i) (Y i) s / U.tree.share (U.addr (.inr i))) +
    Z * ((Z:ℝ)+1) * energy hζ b b s

def sequenceOf (U : LeafMap Z I) (b : Counts K) (L : I → Counts K) (g : Gal(K/ℚ)) (N : ℕ) :=
  shiftPattern (leaves N (U.components b L)) g

lemma leaf_cost (hb : Binary b₀) (hL : ∀ j, Binary (L j)) (s : Trial K) :
    (∑ j, augmented s.model ground hζ s.primes (Torus.atom (sequenceOf U b₀ L g s.n) j)
        (Torus.atom (sequenceOf U b₀ L g s.n) j) / U.tree.share j) =
      demands hζ U (numeric (spun g b₀)) (fun i => numeric (spun g (L i))) s := by
  simp only [sequenceOf,leaf_atom (U.binary b₀ L hb hL)]
  rw [← Equiv.sum_comp U.addr,Fintype.sum_sum_type,add_comm]
  simp only [LeafMap.components_left,LeafMap.components_right,U.weight,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,demands,energy,one_div,div_inv_eq_mul]
  ring

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Elementary properties of translated binary core streams.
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
omit [IsGalois ℚ K]
lemma spun_add (g : Gal(K/ℚ)) (x y : Counts K) : spun g (x+y) = spun g x + spun g y := rfl

lemma spun_binary {x : Counts K} (hx : Binary x) (g : Gal(K/ℚ)) : Binary (spun g x) :=
  fun i σ => hx i (g*σ)

lemma boxed_binary {x : Counts K} (hx : Binary x) : Boxed (numeric x) 1 :=
  fun i σ => ⟨Nat.cast_nonneg _,by unfold numeric; exact_mod_cast hx i σ⟩

lemma spun_core {x : Counts K} (h : OnCore B (numeric x)) (g : Gal(K/ℚ)) :
    OnCore B (numeric (spun g x)) := fun _ hi => funext fun σ => congrFun (h _ hi) (g*σ)

lemma scaled_core (h : OnCore B a) (x : ℝ) : OnCore B (x • a) := by
  intro i hi; simp [h i hi]

lemma spun_profile (L : I → Counts K) (x : Counts K) (Z : ℕ) (g : Gal(K/ℚ)) :
    numeric (spun g ((∑ i, L i)+Z • x)) =
      (∑ i, numeric (spun g (L i))) + (Z:ℝ) • numeric (spun g x) := by
  rw [spun_add,spun_sum,spun_many,numeric_add,numeric_sum,numeric_many]

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
The finite sum of residual leaf charges tends to zero even with fixed inverse leaf weights.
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
variable (U : LeafMap Z I) (b₀ : Counts K) (L : I → Counts K) (g : Gal(K/ℚ)) {C : ℝ}
variable {Y : I → Stream K}
lemma faded_family (h : ∀ i, Faded hζ (Y i)) : Faded hζ (∑ i, Y i) := by
  simpa only [one_smul] using Faded.sum univ (fun _ => 1) h

lemma demand_limit (h : ∀ i, Faded hζ (Y i)) :
    Tendsto (fun s => ∑ i, energy hζ (Y i) (Y i) s / U.tree.share (U.addr (.inr i)))
      (trials K) (𝓝 0) := by
  have hi (i : I) (_ : i ∈ univ) : Tendsto
      (fun s => energy hζ (Y i) (Y i) s / U.tree.share (U.addr (.inr i))) (trials K) (𝓝 0) := by
    have he := (h i).zero_energy
    unfold Negligible at he
    simpa only [zero_div] using he.div_const (U.tree.share (U.addr (.inr i)))
  simpa only [sum_const_zero] using! tendsto_finsetSum univ hi

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
One translated packet has a common real price and an explicit variance.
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
variable (U : LeafMap Z I) (b₀ : Counts K) (L : I → Counts K) (g : Gal(K/ℚ)) {C : ℝ}
lemma split_packet (hb : Binary b₀) (hL : ∀ j, Binary (L j)) (s : Trial K) :
    packetCost (units s.n) (augmented s.model ground hζ s.primes)
       (sequenceOf U b₀ L g s.n) =
    realCost (units s.n) (selectN s.n ((∑ i, L i)+Z • b₀)) +
    (demands hζ U (numeric (spun g b₀)) (fun i => numeric (spun g (L i))) s -
      energy hζ (numeric (spun g ((∑ i, L i)+Z • b₀)))
        (numeric (spun g ((∑ i, L i)+Z • b₀))) s) := by
  have hp : packet (sequenceOf U b₀ L g s.n) =
      cut s.n (numeric (spun g ((∑ i, L i)+Z • b₀))) := by
    rw [sequenceOf,packet_rows (U.binary b₀ L hb hL),U.sum]
  rw [packetCost,varianceCost,hp,leaf_cost hζ U b₀ L g hb hL]
  congr 1
  rw [numeric_spun,move_real]
  rfl

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
The quadratic terms of a repeated binary profile cancel, leaving only a linear charge.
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
variable (U : LeafMap Z I) (b₀ : Counts K) (L : I → Counts K) (g : Gal(K/ℚ)) {C : ℝ}
variable {Y : I → Stream K}
lemma boost_cost (hC : CoreBound hζ B C) (hb : OnCore B b) (hv : Boxed b 1)
    (h : ∀ i, Faded hζ (Y i)) :
    ∀ᶠ s in trials K, demands hζ U b Y s -
      energy hζ ((∑ i, Y i) + (Z:ℝ) • b) ((∑ i, Y i) + (Z:ℝ) • b) s ≤
      (Z:ℝ)*C+1 := by
  have hn := (demand_limit hζ U h).sub
    ((faded_family hζ h).perturb ((scaled_core hb (Z:ℝ)).generated hζ))
  filter_upwards [hn.eventually (gt_mem_nhds (show 0-(0:ℝ)<1 by norm_num)),hC b hb 1 hv]
    with s hs h₀
  simp only [energy_square] at hs
  rw [one_pow,mul_one] at h₀
  unfold demands
  have h₁ := mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℝ) Z)
  linear_combination hs.le+h₁

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
A vanishing perturbation of any bounded core obeys its quadratic bound up to one.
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
variable (U : LeafMap Z I) (b₀ : Counts K) (L : I → Counts K) (g : Gal(K/ℚ)) {C : ℝ}
lemma perturb_cost (hC : CoreBound hζ B C) (hb : OnCore B b)
    (hv : Boxed b t) (h : Faded hζ a) :
    ∀ᶠ N in atTop, cheap (units N) hζ (cut N (a+b)) (C*t^2+1) := by
  apply (test_trials (p:=fun s => energy hζ (a+b) (a+b) s ≤ C*t^2+1)).mp
  have hn := h.perturb (hb.generated hζ)
  filter_upwards [hn.eventually (gt_mem_nhds (zero_lt_one' ℝ)),hC b hb t hv] with s hs hv'
  exact (sub_lt_iff_lt_add.mp hs).le.trans (by linarith)

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
A dyadic packet on the carry catalogue at every sufficiently high common cutoff.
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
variable (U : LeafMap Z I) (b₀ : Counts K) (L : I → Counts K) (g : Gal(K/ℚ)) {C : ℝ}
lemma dyadic_input (hC : CoreBound hζ B C) (hb : Binary b₀) (h₀ : OnCore B (numeric b₀))
    (hL : ∀ j, Binary (L j))
    (hF : ∀ g i, Faded hζ (numeric (spun g (L i)))) :
    ∀ᶠ n in atTop, onMenu (units n) hζ U.tree (leafBudget K U.tree)
      (selectN n ((∑ i, L i) + Z • b₀))
      (realCost (units n) (selectN n ((∑ i, L i) + Z • b₀)) + ((Z:ℝ)*C+1)) := by
  let A := (∑ i, L i) + Z • b₀
  have he (g : Gal(K/ℚ)) : ∀ᶠ s in trials K,
      packetCost (units s.n) (augmented s.model ground hζ s.primes) (sequenceOf U b₀ L g s.n) ≤
        realCost (units s.n) (selectN s.n A) + ((Z:ℝ)*C+1) := by
    filter_upwards [boost_cost hζ U hC (spun_core h₀ g) (boxed_binary (spun_binary hb g)) (hF g)]
      with s hs
    rw [split_packet hζ U b₀ L g hb hL,spun_profile]
    exact add_le_add le_rfl hs
  filter_upwards [test_trials.mp (eventually_all.mpr he)] with n hn
  refine ⟨leaves n (U.components b₀ L),?_,fun _ => packet_mass _,fun V => ?_⟩
  · rw [leaf_tally (U.binary _ _ hb hL),U.sum]
  filter_upwards [hn V] with Q hQ
  exact (sum_le_sum (s:=univ) fun g _ => hQ g).trans_eq (by
    rw [sum_const,card_univ,nsmul_eq_mul])

end OrderTriple.Realization
end
