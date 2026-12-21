import Conjectures.Erdos.Oai14OrderTriple.GraphBalance2
import Conjectures.Erdos.Oai14OrderTriple.Trial2

/-
SPDX-License-Identifier: Apache-2.0
Cancellation of both common width terms and the normalization by the history cardinality.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q] 
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) {j : Fin (g.n 100)} (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge Exchange

open Spectral
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : Endowment K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : Tariff E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}
variable [Nonempty A'] (ch : Checked L v₀ a j X' (Graph.symbols rank sym) U' R₁ paid)
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : Matches A₁ Y sym)
variable {B : ∀ v : FinPlace K, Bank G z v} {t₀ : FinPlace K → ℝ}
    {Q : Finset Nat.Primes} (hD : D = productPrimes Q)
    (hv : ∀ v ∈ places K Q, Variant R U' d (bare G Y (Graph.symbols rank sym)) (E.flag v) (R₂ v))
variable [IsGalois ℚ K] [IsTotallyComplex K]
    (hbal : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))
    (hst : Stage G Y n g F.ε A₁.origin) (hw : 1 ≤ w₀) (hF : Formula L.C)
    (hS : E.includes (places K Q)) (hw' : Wide G A₁.origin (places K Q) g)
variable [Nonempty J] {banks : ∀ v, Bank G A₁.origin v}
    (hp' : ∀ v ∈ places K Q, Payable (U':=U') (banks v) Y sym (R₂ v) D g (t₀ v))

def trialError (K : Type) [Field K] [NumberField K] (P : Type) [Fintype P]
    (Q : Finset Nat.Primes) (g : Rate) :=
  g.r (-35)+Fintype.card P*g.r (-1000000)+supportWeight K Q*g.r (-30)

include ch hb ho ht hd hm hD hv hp' hbal hst hw hF hS hw' se in
lemma Checked.net :
    advantage banks Y sym A₁ d R₁ R₂ t₀ Q ≤
      Graph.saving G A₁.orders R₁ A₁.discount 0 +
      nominal G A₁.origin F.ε Y (Graph.symbols rank sym) +
      trialError K (Channel J rank) Q g := by
  have hlo := ch.lower se hb ho ht hD hv hp' hst.far hw'.lower
  have hup := ch.upper se hb ho ht hd hm hv hbal hst hw hF hS hw'
  have h₁ := (mul_le_mul_iff_right₀ (volume_pos I q A')).mp (hlo.trans hup)
  unfold trialError
  linarith only [h₁]

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Cost comparison supplied by an arbitrary dossier of calibrated histories.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q] 
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) {j : Fin (g.n 100)} (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge Exchange

open Spectral
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : Endowment K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : Tariff E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}
variable [Nonempty A'] (ch : Checked L v₀ a j X' (Graph.symbols rank sym) U' R₁ paid)
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : Matches A₁ Y sym)
variable {B : ∀ v : FinPlace K, Bank G z v} {t₀ : FinPlace K → ℝ}
    {Q : Finset Nat.Primes} (hD : D = productPrimes Q)
    (hv : ∀ v ∈ places K Q, Variant R U' d (bare G Y (Graph.symbols rank sym)) (E.flag v) (R₂ v))
variable [IsGalois ℚ K] [IsTotallyComplex K]
    (hbal : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))
    (hst : Stage G Y n g F.ε A₁.origin) (hw : 1 ≤ w₀) (hF : Formula L.C)
    (hS : E.includes (places K Q)) (hw' : Wide G A₁.origin (places K Q) g)
variable [Nonempty J] {banks : ∀ v, Bank G A₁.origin v}
    (hp' : ∀ v ∈ places K Q, Payable (U':=U') (banks v) Y sym (R₂ v) D g (t₀ v))

include hb ho ht hd hm hD hv hp' hbal hst hw hF hS hw' se in
lemma dossier_cost (hx : Dossier L v₀ U' (Graph.symbols rank sym) R₁) :
    advantage banks Y sym A₁ d R₁ R₂ t₀ Q ≤
      Graph.saving G A₁.orders R₁ A₁.discount 0 +
      nominal G A₁.origin F.ε Y (Graph.symbols rank sym) +
      trialError K (Channel J rank) Q g := by
  obtain ⟨A,fi,pop,dec,a₁,X₀,i₀,p₀,hh,h₁,h₂,h₃⟩ := hx
  have eq : dec = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst dec
  have hc : Checked L v₀ a₁ i₀ X₀ (Graph.symbols rank sym) U' R₁ p₀ :=
    ⟨hh,h₁,h₂,h₃⟩
  exact hc.net se hb ho ht hd hm hD hv hbal hst hw hF hS hw' hp'

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Realization of a common history for every sufficiently large rate.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q] 
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) {j : Fin (g.n 100)} (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge Exchange

open Spectral
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : Endowment K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : Tariff E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}

variable [IsGalois ℚ K] [IsTotallyComplex K] [Nonempty J]
    {Q : Finset Nat.Primes} {banks : ∀ v, Bank G A₁.origin v} {t₀ : FinPlace K → ℝ}
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : Matches A₁ Y sym)
    (hv : ∀ v ∈ places K Q, Variant R U' d (bare G Y (Graph.symbols rank sym)) (E.flag v) (R₂ v))
    (hbal : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))
    (hw : 1 ≤ w₀) (hS : E.includes (places K Q))
    (hem : ∀ k, Y 0 k = ∅)
    (hdr : 1 < productPrimes Q)
    (hwt : ∀ v ∈ places K Q, ∀ i : BlockIndex rank, 2*|Short.flagWeight (E.flag v) i.2| ≤ w₀)
    (hp' : ∀ v ∈ places K Q, Bid (banks v) Y sym R U' d (E.flag v) (t₀ v))
include hb ho ht hd hm hv hbal hw hS hem hdr hwt hp' se in
theorem all_histories (he : 0 < ε) :
    ∀ᶠ g : Rate in atTop,
      advantage banks Y sym A₁ d R₁ R₂ t₀ Q ≤
        Graph.saving G A₁.orders R₁ A₁.discount 0 +
        nominal G A₁.origin ε Y (Graph.symbols rank sym) +
        trialError K (Channel J rank) Q g := by
  obtain ⟨C₁,hC⟩ := supply_prices (supply_dense E)
  have hf : Falling R₁.rank R₁.depth U' := by
    rw [hb.rank_eq,hb.depth]
    exact ht.untouched J rank
  have hi : Function.Injective R₁.rank := by rw [hb.rank_eq]; apply distinct
  have hc := calibration profiles bose se (frames K) hdr he hem
    (ht.pos.le.trans ht.top) hb.normal hi hf.ordered hf.bound hb.width
  have hj : ∀ᶠ g : Rate in atTop, ∀ v ∈ places K Q,
      Payable (U':=U') (banks v) Y sym (R₂ v) (productPrimes Q) g (t₀ v) :=
    (eventually_all_finset _).mpr fun v hx =>
      (hp' v hx).payable (hv v hx) (hwt v hx) (Nat.zero_lt_of_lt hdr) ht
  filter_upwards [hc,hj,stage (G:=G) (Y:=Y) (n:=n) A₁.origin he,wide G A₁.origin (places K Q)]
    with g hg hj hs hw'
  obtain ⟨p,⟨r⟩⟩ := hg C₁
  rw [← p.tolerance] at hs ⊢
  exact dossier_cost se hb ho ht hd hm rfl hv hbal hs hw
    (by rw [p.data.price]; exact hC) hS hw' hj r

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Letting the growth parameter and then the window tolerance converge gives the exact graph estimate.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q] 
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) {j : Fin (g.n 100)} (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge Exchange

open Spectral
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : Endowment K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : Tariff E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}

variable [IsGalois ℚ K] [IsTotallyComplex K] [Nonempty J]
    {Q : Finset Nat.Primes} {banks : ∀ v, Bank G A₁.origin v} {t₀ : FinPlace K → ℝ}
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : Matches A₁ Y sym)
    (hv : ∀ v ∈ places K Q, Variant R U' d (bare G Y (Graph.symbols rank sym)) (E.flag v) (R₂ v))
    (hbal : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))
    (hw : 1 ≤ w₀) (hS : E.includes (places K Q))
    (hem : ∀ k, Y 0 k = ∅)
    (hdr : 1 < productPrimes Q)
    (hwt : ∀ v ∈ places K Q, ∀ i : BlockIndex rank, 2*|Short.flagWeight (E.flag v) i.2| ≤ w₀)
    (hp' : ∀ v ∈ places K Q, Bid (banks v) Y sym R U' d (E.flag v) (t₀ v))
omit [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq J] [Nonempty J] in
lemma trial_error (K P : Type) [Field K] [NumberField K] [Fintype P] (Q : Finset Nat.Primes) :
    Tendsto (trialError K P Q) atTop (𝓝 0) := by
  unfold trialError
  have h₁ := Rate.tendsto_zero (by decide : (-35:ℤ) < 0)
  have h₂ := (Rate.tendsto_zero (by decide : (-1000000:ℤ) < 0)).const_mul
    (Fintype.card P:ℝ)
  have h₃ := (Rate.tendsto_zero (by decide : (-30:ℤ) < 0)).const_mul (supportWeight K Q)
  simpa only [mul_zero,add_zero] using (h₁.add h₂).add h₃

omit [IsGalois ℚ K] [DecidableEq J] [Nonempty J] in
lemma nominal_cont (G : Mesh α) (z : ℝ) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1)) :
    Continuous (fun ε => nominal G z ε Y sym) := by
  unfold nominal residual constantPart
  fun_prop

include hb ho ht hd hm hv hbal hw hS hem hdr hwt hp' se in
theorem graph_balance :
    advantage banks Y sym A₁ d R₁ R₂ t₀ Q ≤
      Graph.saving G A₁.orders R₁ A₁.discount 0 +
      nominal G A₁.origin 0 Y (Graph.symbols rank sym) := by
  have he := (nominal_cont G A₁.origin Y (Graph.symbols rank sym)).continuousWithinAt
    (x:=0) (s:=Set.Ioi 0)
  refine ge_of_tendsto (tendsto_const_nhds.add he) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hh := all_histories se hb ho ht hd hm hv hbal hw hS hem hdr hwt hp' hε
  simpa only [add_zero] using ge_of_tendsto
    (tendsto_const_nhds.add (trial_error K (Channel J rank) Q)) hh

end OrderTriple.Press
end
