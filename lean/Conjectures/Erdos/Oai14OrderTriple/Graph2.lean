import Conjectures.Erdos.Oai14OrderTriple.GraphTest
import Conjectures.Erdos.Oai14OrderTriple.Trial

/-
SPDX-License-Identifier: Apache-2.0
Summing the restrictions on paid pivots gives the assigned block budget.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement Placement.Terrace OrderTriple.Tree OrderTriple.Tensor
variable [LinearOrder H] [DecidableEq P] {L : Forms K P rank} {z : K}
variable {α : Type} [LinearOrder α] [Fintype α] {T : Layout}
    {G : Mesh α} {Y : ℕ → Pattern T K α} {s : P → Fin (n+1)}
    {b : α → Gal(K/ℚ) → BlockIndex rank → ℕ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel P rank → Prop}
    {v : FinPlace K} {X : Tensor.RowData K (Channel P rank)}
    {g : Rate} {d C : ℝ}

lemma credit_step (w : ℝ) (hw : 0 ≤ w) (n m : ℕ) (Q : ℕ → Prop)
    (h : ∀ k, k < n → Q k → k < m) :
    (∑ k ∈ range n, w * if Q k then 1 else 0) ≤ w*m := by
  rw [← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) hw
  suffices h' : ((range n).filter Q).card ≤ (range m).card by rwa [card_range] at h'
  refine card_le_card fun k hk => ?_
  obtain ⟨hk,hk'⟩ := mem_filter.mp hk
  exact mem_range.mpr (h k (mem_range.mp hk) hk')

lemma credit_bound (A : Organized L z Y s b) (h : ∀ l, Y 0 l = ∅)
    (hm : X.mat = diff L) (hr : X.rank = order rank false)
    (he : Entry G Y v 0 g C d (symbols rank s) paid X) (j) :
    credit (T:=T) G paid j ≤ allocation P G b j := by
  let m (u : α) (τ : Gal(K/ℚ)) := Sum.elim (fun _ : P => 0) (b u τ) j
  have ha : allocation P G b j = ∑ u, ∑ τ, G.step u * (m u τ : ℝ) := by
    cases j <;> simp [allocation,m,assigned]
  rw [ha,Terrace.credit]
  refine sum_le_sum fun u _ => sum_le_sum fun τ _ =>
    credit_step _ (G.pos u).le _ _ (fun k => paid u τ k j) fun k hk hp => ?_
  have hj := he.eligible u τ k j hk hp
  have ht : active Y (symbols rank s) u τ k = fun i => k < slot (counts Y s u τ) i :=
    funext fun _ => propext (active_iff h u τ k _)
  rw [hm,hr,ht] at hj
  obtain ⟨i,hi,hi'⟩ := (A u τ).paid hj
  simpa [m,hi] using hi'

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
The two forecast differences after the packet rows have cancelled.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement Placement.Terrace OrderTriple.Tree OrderTriple.Tensor
variable [LinearOrder H] [DecidableEq P] {L : Forms K P rank} {z : K}
variable {α : Type} [LinearOrder α] [Fintype α] {T : Layout}
    {G : Mesh α} {Y : ℕ → Pattern T K α} {s : P → Fin (n+1)}
    {b : α → Gal(K/ℚ) → BlockIndex rank → ℕ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel P rank → Prop}
    {v : FinPlace K} {X : Tensor.RowData K (Channel P rank)}
    {g : Rate} {d C : ℝ}

open OrderTriple.Reduction
def length (X : Tensor.RowData K (Channel P rank)) (i : Channel P rank) : ℝ := ∑ σ, X.len σ i
def saving (G : Mesh α) (b : α → Gal(K/ℚ) → BlockIndex rank → ℕ)
    (X : Tensor.RowData K (Channel P rank)) (d : H → ℝ) (y : ℝ) :=
  ∑ i : BlockIndex rank, d i.1 * (assigned G b i - length X (.inr i) - y)

omit [DecidableEq P] [LinearOrder H] [LinearOrder α] in
lemma forecast_sub (X : Tensor.RowData K (Channel P rank)) (t r : H → ℝ) (U y : ℝ)
    (h : X.depth = heat U t) (hr : ∀ i, 0 ≤ r i)
    (hc : ∀ j, Terrace.credit (T:=T) G paid j ≤ allocation P G b j) :
    forecast (T:=T) G paid (reset X (heat U (t-r))) y - forecast (T:=T) G paid X y ≤
      saving G b X r y := by
  rw [forecast,forecast,← sum_sub_distrib,Fintype.sum_sum_type]
  simp only [reset,rateOf,h,heat,Sum.elim_inl,Sum.elim_inr,Pi.sub_apply,sub_self,sum_const_zero,
    zero_add]
  refine sum_le_sum fun i _ => ?_
  have hs : Terrace.credit (T:=T) G paid (.inr i) ≤ assigned G b i := hc (.inr i)
  unfold length
  linarith only [mul_le_mul_of_nonneg_left hs (hr i.1)]

def pivotFee (G : Mesh α) (b : α → Gal(K/ℚ) → BlockIndex rank → ℕ) (t : H → ℝ) :=
  ∑ i : BlockIndex rank, t i.1 * assigned G b i

def shift (X X' : Tensor.RowData K (Channel P rank)) (t : H → ℝ) (F : Spectral.Flag) :=
  ∑ i : BlockIndex rank, ((t i.1 + flagWeight F i.2) * length X' (.inr i) -
    t i.1 * length X (.inr i))

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
The common scalar cost cancels in the flag test since the shifts have trace zero.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement Placement.Terrace OrderTriple.Tree OrderTriple.Tensor
variable [LinearOrder H] [DecidableEq P] {L : Forms K P rank} {z : K}
variable {α : Type} [LinearOrder α] [Fintype α] {T : Layout}
    {G : Mesh α} {Y : ℕ → Pattern T K α} {s : P → Fin (n+1)}
    {b : α → Gal(K/ℚ) → BlockIndex rank → ℕ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel P rank → Prop}
    {v : FinPlace K} {X : Tensor.RowData K (Channel P rank)}
    {g : Rate} {d C : ℝ}

open OrderTriple.Reduction
lemma trace_zero (n : ℕ) (F : Spectral.Flag) : ∑ j : N n, flagWeight F j = 0 := by
  have h := linear_eq n
  unfold linear at h
  simp only [flagWeight,← sum_mul,sum_sub_distrib,h,sum_const,card_univ,N,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

omit [LinearOrder H] in
lemma block_trace (rank : H → ℕ) (F : Spectral.Flag) :
    ∑ i : BlockIndex rank, flagWeight F i.2 = 0 := by
  rw [Fintype.sum_sigma]
  simp [trace_zero]

omit [DecidableEq P] [LinearOrder H] [LinearOrder α] in
lemma forecast_mixed (X X' : Tensor.RowData K (Channel P rank)) (t : H → ℝ)
    (U y : ℝ) (F : Spectral.Flag)
    (hx : X.depth = heat U t) (hx' : X'.depth = tilted U t F)
    (hl : ∀ p, length X' (.inl p) = length X (.inl p))
    (ht : ∀ h, 0 ≤ t h)
    (hc : ∀ j, Terrace.credit (T:=T) G paid j ≤ allocation P G b j) :
    unmarked X' y - forecast (T:=T) G paid X y ≤ shift X X' t F + pivotFee G b t := by
  rw [unmarked,forecast,← sum_sub_distrib,Fintype.sum_sum_type]
  have hp (p : P) : Terrace.credit (T:=T) G paid (.inl p) = 0 :=
    le_antisymm (hc (.inl p)) (credit_pos _)
  change (∑ p, (X'.depth (.inl p)*(y + length X' (.inl p)) -
    X.depth (.inl p)*(y + (length X (.inl p) - Terrace.credit (T:=T) G paid (.inl p))))) +
    (∑ i : BlockIndex rank, (X'.depth (.inr i)*(y + length X' (.inr i)) -
    X.depth (.inr i)*(y + (length X (.inr i) - Terrace.credit (T:=T) G paid (.inr i))))) ≤ _
  simp only [hx,hx',heat,tilted,Sum.elim_inl,Sum.elim_inr,hl,hp,sub_zero,sub_self,
    sum_const_zero,zero_add]
  conv_rhs => rw [← add_zero (_ + _),← zero_mul y,← block_trace rank F,sum_mul]
  rw [shift,pivotFee,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hs : Terrace.credit (T:=T) G paid (.inr i) ≤ assigned G b i := hc (.inr i)
  linarith only [mul_le_mul_of_nonneg_left hs (ht i.1)]

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Identical difference rows have identical residual lengths before all block rows.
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
variable [LinearOrder H] [DecidableEq P] {L : Forms K P rank} {z : K}
    {X X' : Tensor.RowData K (Channel P rank)} {a a' : Bool}

lemma packet_le (hx : Normal X) (hx' : Normal X') (hs : X.size = X'.size)
    (hr : X.rank = order rank a) (hr' : X'.rank = order rank a')
    (hm : ∀ p, X.mat (.inl p) = X'.mat (.inl p)) (σ) (p) :
    X.len σ (.inl p) ≤ X'.len σ (.inl p) := by
  let c := X'.lo σ (.inl p)
  have hc (i) : c (.inr i) = 0 := vanishes hx' σ _ _ (by rw [hr']; exact before P rank a' p i)
  have ht : ∀ j, X.rank (.inl p) < X.rank j → c j = 0 := by
    rintro (q|i) he
    · apply vanishes hx'
      rw [hr']
      rw [hr] at he
      exact he
    exact hc _
  have he : c ᵥ* atPlace σ X.mat = c ᵥ* atPlace σ X'.mat := by
    ext i
    refine sum_congr rfl ?_
    rintro (q|j) _
    · change c (.inl q)*σ (X.mat (.inl q) i : K) = c (.inl q)*σ (X'.mat (.inl q) i : K)
      rw [hm]
    simp [hc]
  have hb := variational hx σ _ c (hx'.diag σ _) ht
  rw [he,hs,actual hx',exp_le_exp] at hb
  linarith

lemma packet_eq (hx : Normal X) (hx' : Normal X') (hs : X.size = X'.size)
    (hr : X.rank = order rank false) (hr' : X'.rank = order rank true)
    (hm : X.mat = diff L) (F : Spectral.Flag) (hm' : X'.mat = flagged L F) (p) :
    length X' (.inl p) = length X (.inl p) := by
  have e (q) : X.mat (.inl q) = X'.mat (.inl q) := by rw [hm,hm']; rfl
  exact sum_congr rfl fun σ _ => le_antisymm
    (packet_le hx' hx hs.symm hr' hr (fun q => (e q).symm) σ p)
    (packet_le hx hx' hs hr hr' e σ p)

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Construction of normal systems and cancellation of their initial rows.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
variable [LinearOrder H] {u w : H → ℝ} {U w₀ : ℝ} {F : Spectral.Flag}

open Placement Placement.Terrace OrderTriple.Tensor OrderTriple.Reduction
variable [DecidableEq P] {L : Forms K P rank} {size : Channel P rank → ℝ}
    {X X' : Tensor.RowData K (Channel P rank)}

lemma Tiers.basis [IsTotallyComplex K] (h : Tiers w₀ U u) (L : Forms K P rank)
    (size : Channel P rank → ℝ) : ∃ X, Basis L U u size X := by
  obtain ⟨X,hx,hm,hs,hd,hr⟩ := obtain_system (diff_unit L) (distinct P rank false)
    (h.untouched P rank).ordered size
  exact ⟨X,hx,hm,hr,hd,hs⟩

lemma Tiers.variant [IsTotallyComplex K] (h : Tiers w₀ U u) (L : Forms K P rank)
    (size : Channel P rank → ℝ) (hf : ∀ i : BlockIndex rank, 2*|flagWeight F i.2| ≤ w₀) :
    ∃ X, Variant L U u size F X := by
  obtain ⟨X,hx,hm,hs,hd,hr⟩ := obtain_system (flagged_unit L F) (distinct P rank true)
    (h.adjust P hf).ordered size
  exact ⟨X,hx,hm,hr,hd,hs⟩

lemma Basis.lengths (h : Basis L U u size X) (h' : Variant L U u size F X') (p) :
    length X' (.inl p) = length X (.inl p) :=
  packet_eq h.normal h'.normal (h.width.trans h'.width.symm) h.rank_eq h'.rank_eq h.mat F h'.mat p

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
The Frobenius charge and current-packet conditions suffice for the family supply hypothesis.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open OrderTriple.Tree OrderTriple.Tensor OrderTriple.Hall OrderTriple.Polar
open Bridge Matrix
open scoped Kronecker
variable {D : Type} [Fintype D] {q m : ℕ} {I : Sector} [DecidableEq P] [LinearOrder H]
variable (V : D × Channel P rank → Panel K q I) (M : Matrix D D (𝓞 K))
    (L : Forms K P rank) (F : Spectral.Flag) (m : ℕ) (s U : ℝ) (d : D → ℝ) (u : H → ℝ)
open Jets Profile ProbeCalculus.BProbe OrderTriple.Sweep Placement
variable {v : FinPlace K} {κ r : ℝ} {E : ScaledModel v κ} {W : World E.series}
    {z : W.Val (fun _ => Points V)} {A : Arc} {τ : Gal(K/ℚ)} {k : ℕ}
open OAI.NumberTheory.Beal.NeutralSubstitution
variable {α : Type} [LinearOrder α] [Fintype α] {G : Mesh α} {l : ℝ}
    {R : Layers α} {e : ℕ} [NeZero e] {ρ : Gal(K/ℚ) →* (ZMod e)ˣ}
    {O : H → (ZMod e)ˣ → α → ℕ}
    {T : Layout} {Y : ℕ → Pattern T K α} {f : P → Fin (n+1)}
variable {V M L m s U d u}

lemma Provides.fed {B : α → Arc} (hs : Provides V M L m s U d u Y f B κ)
    {w : ℝ} (hg : Tiers w U u) (hw : 1 ≤ w)
    {y : K} (hr : R.band = site G l)
    (hB : ∀ (v : FinPlace K) t, folded v κ 0 (B t) = site G l t)
    (ho : Organized L y Y f (countAt rank R O ρ))
    (hc : ∀ᶠ v : FinPlace K in cofinite, (ρ (frob v):ZMod e) = v.resPrime.val) :
    ∀ᶠ v : FinPlace K in cofinite,
      (coords V M d u).Fed (capture V M L m s U d) κ I R y (rates R O ρ) v := by
  filter_upwards [exposes_all ho,hc] with v he hv r ha hb E W z hz D' h σ τ hστ i hi j
  obtain ⟨t,ht,hq⟩ := resonance (rank:=rank) hr hv hστ hi
  rw [hq] at hi ⊢
  obtain ⟨e⟩ := he t τ h i hi
  refine ⟨site G l t,ht,?_⟩
  rw [← hB v t]
  exact hs.get hg hw ha hb hz hi (order_limit ho t τ ⟨h,i⟩) e j

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Every primed history supplies the unprimed current jets needed for neutral substitution.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}
open BlockPrime
variable {A : ℝ}
open Drop
variable {η H s r' s' ξ' : ℝ} {n' : ℕ}
variable {S : Sites K D} {b : Batch S T q} {U : Fan η T I} {F : Shop b U H}
variable {α : Type} [LinearOrder α] [Fintype α] {j : ℕ}
variable {P₀ : ℕ → Nat.Primes} {p₀ : Nat.Primes} {W : ℝ} {N₀ : ℕ}
variable {Z : Slots K P₀ p₀ n N₀ W B τ} {a₀ a₁ a₂ a₃ : ℕ} {E' : Arc}
variable {G : Mesh α} {Y : ℕ → Pattern T K α} {ρ : ℝ}
variable {C ε : ℝ} {l : List (Drop K T q)} {c : Load K T q}
variable {ν m₀ : ℕ}
namespace Terrace
variable (V : Terrace F Z G Y ρ L ξ ν m₀)
open OrderTriple.Tensor OrderTriple.Hall OrderTriple.Sweep
variable [NeZero q] {l o m : ℕ}
variable {v₀ : FinPlace K} (hv : v₀.resPrime = p₀)
open ProbeCalculus OrderTriple.Graph
variable {κ : ℝ} {Z' : ScaledModel v₀ κ} {W' : World Z'.series} {c₀ : Fin ν}
variable {V} (R : Ladder V)
variable {A P H' : Type} [Fintype A] [Fintype P] [Fintype H'] [DecidableEq P]
  [LinearOrder H'] {rank : H' → ℕ} {L' : Forms K P rank} {X : History K (Pick ν n) A}
  {s : P → Fin (n+1)} {t : H' → ℝ} {U' : ℝ}
open OrderTriple.Reduction

lemma current_supply (hk : 0 < κ) (pr : Profiles) (hp : Primed R.office X l m₀ U')
    (hη : 0 ≤ η) (hd : 3*T.height*η ≤ 2*τ)
    (hu : 0 ≤ U') (hh : 3^T.height*R.top ≤ H) :
    Provides (Reduction.current R.office X l c₀ (Graph.symbols rank s)) X.mat L' m R.top U'
      (Tensor.raised R.floor X.depth) t Y s (V.live l c₀) κ := by
  intro v r hr hr' E W z hz i σ p hc a b j
  have ht : 0 ≤ Tensor.raised R.floor X.depth a + U' := add_nonneg (hp.floor.le.trans (hp.height a).1) hu
  have he : 3^T.height*(Tensor.raised R.floor X.depth a + U') ≤ H :=
    (mul_le_mul_of_nonneg_left (hp.height a).2 (by positivity)).trans hh
  exact supply_current (o:=0+(X.count b+0)) R hk pr hp.level hη hd
    (post (X.word b) l (c₀,s p)) (by simp [post]) (hz.watch (b,.inl p)) hr.le ht he hc j

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
The product formula for the three graph tests, conditional on their joint archimedean cost.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open OrderTriple.Tree OrderTriple.Tensor OrderTriple.Hall OrderTriple.Polar
open Bridge Matrix
open scoped Kronecker
variable {D : Type} [Fintype D] {q m : ℕ} {I : Sector} [DecidableEq P] [LinearOrder H]
variable (V : D × Channel P rank → Panel K q I) (M : Matrix D D (𝓞 K))
    (L : Forms K P rank) (F : Spectral.Flag) (m : ℕ) (s U : ℝ) (d : D → ℝ) (u : H → ℝ)
open Jets Profile ProbeCalculus.BProbe OrderTriple.Sweep Placement
variable {v : FinPlace K} {κ r : ℝ} {E : ScaledModel v κ} {W : World E.series}
    {z : W.Val (fun _ => Points V)} {A : Arc} {τ : Gal(K/ℚ)} {k : ℕ}
open OAI.NumberTheory.Beal.NeutralSubstitution
variable {α : Type} [LinearOrder α] [Fintype α] {G : Mesh α} {l : ℝ}
    {R : Layers α} {e : ℕ} [NeZero e] {ρ : Gal(K/ℚ) →* (ZMod e)ˣ}
    {O : H → (ZMod e)ˣ → α → ℕ}
    {T : Layout} {Y : ℕ → Pattern T K α} {f : P → Fin (n+1)}
variable {V M L m s U d u}

lemma Provides.comparison [IsGalois ℚ K] {B : α → Arc}
    (hs : Provides V M L m s U d u Y f B κ)
    {w : ℝ} (hg : Tiers w U u) (hw : 1 ≤ w) (hd : ∀ i, 0 ≤ d i)
    {Z : Endowment K} (a : Tariff Z G rank)
    (hB : ∀ (v : FinPlace K) t, folded v κ 0 (B t) = site G a.origin t)
    (ho : Organized L Z.z Y f a.orders) (hk : 0 < κ)
    (hp : ∀ i, (V i).watch.Pure) (lo : Jets.Lower K)
    (C : PriceSystem K) (fee : ℝ)
    (hj : ∀ b : H → ℝ, ∀ hb : ∀ h, 0 ≤ b h, b ≤ a.discount →
      (coords V M d u).Joint hb hk C (capture V M L m s U d) fee)
    (S : Finset (FinPlace K)) (hS : Z.includes S) :
    (∑ v ∈ S, v.place.weight * loss V M L m s U d u κ C v (Z.flag v)) ≤
      discounted V M L m s U d u C a.discount + fee := by
  rw [← debt_eq,discounted,rebate_test,base_test]
  refine (coords V M d u).law a.discount_pos hk C (capture V M L m s U d)
    lo (fun h j => ?_) (pure_capture _ _ _ _ _ _ _ hp) (I:=I) (fun _ => rfl)
    (L:=a.profile) a.enough Z.first Z.irr Z.ready Z.pos Z.finite Z.stable
    (hs.fed hg hw (G:=G) (R:=a.profile) rfl hB ho a.law)
    (fun h σ => (a.discount_eq h σ).le) hj S hS
  exact add_nonneg (hd j.1) (hg.pos.le.trans (hg.bot h))

end OrderTriple.Graph
end
