import Conjectures.Erdos.Oai14OrderTriple.GraphBalance
import Conjectures.Erdos.Oai14OrderTriple.LocalExchange
import Conjectures.Erdos.Oai14OrderTriple.OldMarkers

/-
SPDX-License-Identifier: Apache-2.0
The average loss in the spare extension is negligible for each fixed extra precision.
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
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) (j : Fin (g.n 100)) (k : Fin (n+1))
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
variable [Nonempty A'] [Nonempty J]
    {sym : J → Fin (n+1)} {R R' : Tensor.RowData K J}
    {paid : α → Gal(K/ℚ) → ℕ → J → Prop}
variable {j} (ch : Checked L v₀ a j X' sym U' R paid)
    {l : ℕ} {d : J → ℝ} {z₀ : ℝ}

omit [Nonempty A'] [Nonempty J] in
include ch in
lemma Checked.extension (hl : Limit g 30000 l) :
    -(g.r (-9000)) ≤
      (𝔼 i : Fin (g.n 50000), shortfall L.office X' (Reduction.spare L.office X' a j J)
        (D^(i.val+1)) (D^(i.val+1)*D^l)) := by
  have hn : l ≤ g.n 50000 := by exact_mod_cast hl.to (cast_lo g 50000)
  have h₁ := ch.cal.reserve l hn
  have h₂ := ch.mount.extension hl
  simp only [← pow_add,show ∀ i : ℕ, i+1+l=i+l+1 by intro i; omega]
  exact (abs_le.mp (h₁.trans (h₂.to (reach g (-9000))))).1

omit [Nonempty J] [Nonempty A'] in
lemma split_small (g : Rate) : Limit g (-19000) (splitError g) :=
  (((large g (x:=2)).mul (Scale.power g (-20000))).add
    (Scale.power g (-3800000))).widen

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Combining the mixed and spare estimates in the same average.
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
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) (j : Fin (g.n 100)) (k : Fin (n+1))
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
variable [Nonempty A'] [Nonempty J]
    {sym : J → Fin (n+1)} {R R' : Tensor.RowData K J}
    {paid : α → Gal(K/ℚ) → ℕ → J → Prop}
omit [Fintype α] [LinearOrder α] [DecidableEq J] [Fintype J] [Nonempty J]
    [Fintype A'] [Nonempty A']
lemma split_average {ι : Type} [Fintype ι] [Nonempty ι]
    {r f w y : ι → ℝ} {a b z c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : Limit g 1 b)
    (hw : -(g.r (-9000)) ≤ 𝔼 i, w i)
    (hf : (𝔼 i, f i) ≤ c+g.r (-35))
    (hy : ∀ i, a*(r i+z+b*(w i-splitError g)-f i) ≤ y i) :
    a*((𝔼 i, r i)+z-c-g.r (-30)) ≤ 𝔼 i, y i := by
  have hh := expect_le_expect (s:=univ) fun i _ => hy i
  rw [← mul_expect,expect_sub_distrib,expect_add_distrib,expect_add_distrib,
    ← mul_expect,expect_sub_distrib,Fintype.expect_const,Fintype.expect_const] at hh
  have h₁ := (hr.mul ((Scale.power g (-9000)).add (split_small g))).add (Scale.power g (-35))
  refine le_trans (mul_le_mul_of_nonneg_left ?_ ha) hh
  linarith only [hf,h₁.to (reach g (-30)),mul_le_mul_of_nonneg_left hw hb]

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
One-place lower estimate averaged over all initial segment lengths of the chosen trial.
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
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) (j : Fin (g.n 100)) (k : Fin (n+1))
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
variable [Nonempty A'] [Nonempty J]
    {sym : J → Fin (n+1)} {R R' : Tensor.RowData K J}
    {paid : α → Gal(K/ℚ) → ℕ → J → Prop}
variable {j} (ch : Checked L v₀ a j X' sym U' R paid)
    {l : ℕ} {d : J → ℝ} {z₀ : ℝ}

variable {J₀ : Type} {s : J₀ → Fin (n+1)} {e : J₀ → J} {U₀ : ℝ}
    {B : Bank G z v} {c₀ : ℝ}

def meanGap (L : Ladder V) (X' : History K (Pick (g.n 100) n) A') (a : ℕ)
    (j : Fin (g.n 100)) (sym : J → Fin (n+1)) (z : ℝ) (v : FinPlace K)
    (R R' : Tensor.RowData K J) :=
  let X := Reduction.current L.office X' a j sym
  let p := Tensor.raised L.floor X'.depth
  𝔼 i, (L.C.C.cost (primeTest X X'.mat R.mat (stepAt D g i) L.top p R.depth) -
    (L.C.W v (V.graphDilation a j z)).cost
      (primeTest X X'.mat R'.mat (stepAt D g i) L.top p R'.depth))

include ch se in
lemma Checked.loss (hs : ∀ i, sym (e i) = s i) (hv : v.resPrime.val ∣ D)
    (hu : 0 ≤ U₀) (hg : Limit g 1 U₀) (hl : Limit g 30000 l)
    (he : Voucher D B Y s e R'.mat R'.depth U₀ z₀ l g)
    (hf : Remote g) (hz : Limit g 1 (exp (-z))) (hb : B.valid Y n g)
    (hr : Screened G Y sym R' (g.r 100) U')
    (hc : ∀ y, unmarked R' y - forecast (T:=T) G paid R y ≤ c₀) :
    q*I.mass*Fintype.card A'*
      ((𝔼 i : Fin (g.n 50000), B.total Y (i.val+1) sym)+z₀-c₀-g.r (-30)) ≤
        meanGap L X' a j sym z v R R' := by
  let _ : Nonempty (Fin (g.n 50000)) := ⟨⟨0,g.n_pos _⟩⟩
  refine split_average (volume_pos I q A').le (Nat.cast_nonneg _) ch.trial.dim
    (ch.extension hl) (ch.mixed hr hc) ?_
  intro i
  have hi : i.val + 1 ≤ 2*g.n 50000 := by omega
  exact mixed_ledger ch.mount j ch.short se B hs hv hu hg hr.cap hr.normal.unit he hi
    hf hz hb ch.trial.nonneg R.mat R.depth

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
The volume term in the prior rebate and the product formula for the common modulus.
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
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) (j : Fin (g.n 100)) (k : Fin (n+1))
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
variable [Nonempty A'] [Nonempty J]
    {sym : J → Fin (n+1)} {R R' : Tensor.RowData K J}
    {paid : α → Gal(K/ℚ) → ℕ → J → Prop}
omit [DecidableEq J] [Nonempty J] [Nonempty A']
def Bank.deposits (B : Bank G z v) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1)) :=
  ∑ i, total_contact B.M B.P (Y (sym i).val)

lemma Bank.total_eq (B : Bank G z v) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    (m : ℕ) :
    B.total Y m sym = B.deposits Y sym + m * log v.resPrime.val * volumes G z Y sym := by
  simp only [Bank.total,Bank.cash,payout,Bank.deposits,volumes,Finset.mul_sum,sum_add_distrib]

def productPrimes (Q : Finset Nat.Primes) := ∏ p ∈ Q, p.val

lemma prime_factor {Q : Finset Nat.Primes} (hv : v ∈ places K Q) :
    v.resPrime.val ∣ productPrimes Q :=
  Finset.dvd_prod_of_mem (fun p : Nat.Primes => p.val) (mem_places.mp hv)

lemma prefix_charge (K : Type) [Field K] [NumberField K] {Q : Finset Nat.Primes}
    (hd : D = productPrimes Q) (x : ℝ) (g : Rate) :
    (∑ v ∈ places K Q, v.place.weight *
      𝔼 i : Fin (g.n 50000), ((i.val+1:ℕ):ℝ) * log v.resPrime.val * x) =
        𝔼 i, log (stepAt D g i) * x := by
  rw [sum_places K Q (fun p => 𝔼 i : Fin (g.n 50000),
    ((i.val+1:ℕ):ℝ) * log p.val * x),← expect_sum_comm]
  refine expect_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul,← Finset.mul_sum,← log_prod (fun p _ =>
    Nat.cast_ne_zero.mpr p.prop.ne_zero),stepAt,Ladder.prefixList,hd,productPrimes,
    Nat.cast_pow,log_pow,Nat.cast_prod]

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Summing the lower estimates over the places above a finite prime set.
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
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) (j : Fin (g.n 100)) (k : Fin (n+1))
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
variable [Nonempty A'] [Nonempty J]
    {sym : J → Fin (n+1)} {R R' : Tensor.RowData K J}
    {paid : α → Gal(K/ℚ) → ℕ → J → Prop}
omit [DecidableEq J] [Nonempty J] [Nonempty A']
def supportWeight (K : Type) [Field K] [NumberField K] (Q : Finset Nat.Primes) :=
  ∑ v ∈ places K Q, v.place.weight

lemma sum_balances {Q : Finset Nat.Primes} (hd : D = productPrimes Q)
    (B : ∀ v : FinPlace K, Bank G z v) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    (g : Rate) (t c f : FinPlace K → ℝ) (a : ℝ)
    (hb : ∀ v ∈ places K Q, a*((𝔼 i : Fin (g.n 50000),
      (B v).total Y (i.val+1) sym)+t v-c v-g.r (-30)) ≤ f v) :
    a*((𝔼 i, log (stepAt D g i) * volumes G z Y sym) +
      (∑ v ∈ places K Q, v.place.weight*((B v).deposits Y sym+t v-c v)) -
        supportWeight K Q*g.r (-30)) ≤
      ∑ v ∈ places K Q, v.place.weight*f v := by
  let _ : Nonempty (Fin (g.n 50000)) := ⟨⟨0,g.n_pos _⟩⟩
  refine le_trans ?_ (sum_le_sum fun v hv =>
    mul_le_mul_of_nonneg_left (hb v hv) v.place.weight_pos.le)
  rw [← prefix_charge K hd,supportWeight,Finset.sum_mul,← sum_add_distrib,← sum_sub_distrib,
    Finset.mul_sum]
  refine sum_le_sum fun v _ => ?_
  simp only [Bank.total_eq,expect_add_distrib,Fintype.expect_const]
  exact le_of_eq (by ring)

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Discounted price relative to the undiscounted survey, in full units.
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
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) (j : Fin (g.n 100)) (k : Fin (n+1))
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
variable [Nonempty A'] [Nonempty J]
    {sym : J → Fin (n+1)} {R R' : Tensor.RowData K J}
    {paid : α → Gal(K/ℚ) → ℕ → J → Prop}
variable {j} (ch : Checked L v₀ a j X' sym U' R paid)
    {l : ℕ} {d : J → ℝ} {z₀ : ℝ}

def meanCut (L : Ladder V) (X' : History K (Pick (g.n 100) n) A') (a : ℕ)
    (j : Fin (g.n 100)) (sym : J → Fin (n+1)) (R : Tensor.RowData K J) (d : J → ℝ) :=
  let X := Reduction.current L.office X' a j sym
  let p := Tensor.raised L.floor X'.depth
  𝔼 i, (L.C.C.cost (primeTest X X'.mat R.mat (stepAt D g i) L.top p d) -
    L.C.C.cost (primeTest X X'.mat R.mat (stepAt D g i) L.top p R.depth))

include ch in
omit [Nonempty J] in
lemma Checked.refund {f : ℝ → ℝ} (hd : Falling R.rank d U')
    (hf : ∀ y, forecast (T:=T) G paid (Reduction.reset R d) y -
      forecast (T:=T) G paid R y ≤ f y) :
    meanCut L X' a j sym R d ≤
      q*I.mass*Fintype.card A'*((𝔼 i, f (L.office.total (stepAt D g i) X')) + g.r (-35)) := by
  have hb := volume_pos I q A'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ch.reduced hd hf) hb.le)
  rw [mul_expect]
  refine expect_le_expect fun i _ => ?_
  unfold pureCost Slips.changeBy
  rw [← sub_div,mul_div_cancel₀ _ hb.ne',sub_sub_sub_cancel_right]
  exact le_rfl

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Averaged reduction credit with the random common packet width separated out.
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

include ch hb ho ht hd in
lemma Checked.width_rebate :
    meanCut L X' a j (Graph.symbols rank sym) R₁ (heat U' (d-A₁.discount)) ≤
      q*I.mass*Fintype.card A'*((𝔼 i, Graph.saving G A₁.orders R₁ A₁.discount
        (L.office.total (stepAt D g i) X')) + g.r (-35)) := by
  have hc := credit_bound ho V.room.empty hb.mat hb.rank_eq ch.cal.entry
  have hf : Falling R₁.rank (heat U' (d-A₁.discount)) U' := by
    rw [hb.rank_eq]
    exact ht.rebate _ _ hd
  exact ch.refund hf (fun y => forecast_sub _ _ _ _ _ hb.depth A₁.discount_pos hc)

include ch hm in
omit [Nonempty A'] in
lemma Checked.width_free :
    (𝔼 i, Graph.saving G A₁.orders R₁ A₁.discount (L.office.total (stepAt D g i) X')) +
      volumes G A₁.origin Y (Graph.symbols rank sym) * L.office.meanWidth X' =
    Graph.saving G A₁.orders R₁ A₁.discount 0 +
      (𝔼 i, log (stepAt D g i) * volumes G A₁.origin Y (Graph.symbols rank sym)) := by
  let _ : Nonempty (Fin (g.n 50000)) := ⟨⟨0,g.n_pos _⟩⟩
  have hh := expect_congr (s:=univ) (t:=univ) rfl
    (fun i _ => remove_width A₁ R₁ hm (L.office.meanWidth X') (stepAt D g i))
  rw [expect_add_distrib,expect_add_distrib,Fintype.expect_const,Fintype.expect_const] at hh
  simp only [ch.short.width]
  exact hh

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Slotwise hypotheses for the local geometric estimate, independent of the growing rate.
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

def Bid (B : Bank G z v) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    (R : Forms K J rank) (U' : ℝ) (d : H' → ℝ) (F' : Flag) (t : ℝ) :=
  ∃ u : ℝ, 0 ≤ u ∧
    Earns B.P (tile G z) (Graph.counts Y sym) Sum.inl (Fintype.card T.Loc)
      (flagged R F') (tilted U' d F') u B.M.base t

def Payable (B : Bank G z v) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    (R' : Tensor.RowData K (Channel J rank)) (D : ℕ) (g : Rate) (t : ℝ) :=
  B.valid Y n g ∧ Screened G Y (Graph.symbols rank sym) R' (g.r 100) U' ∧
  ∃ u : ℝ, 0 ≤ u ∧ Limit g 1 u ∧ ∃ l : ℕ, Limit g 30000 l ∧
    Voucher D B Y sym Sum.inl R'.mat R'.depth u t l g

omit [Nonempty A'] in
lemma Bid.payable {B : Bank G z v} {f : Flag} {t : ℝ}
    (h : Bid B Y sym R U' d f t)
    (hx : Variant R U' d (bare G Y (Graph.symbols rank sym)) f R₁)
    (hu : ∀ i : BlockIndex rank, 2*|Short.flagWeight f i.2| ≤ w₀)
    (hd : 0 < D) (ht : Tiers w₀ U' d) :
    ∀ᶠ g in atTop, Payable (U':=U') B Y sym R₁ D g t := by
  obtain ⟨u,hu',h⟩ := h
  have hf : Falling R₁.rank R₁.depth U' := by
    rw [hx.rank_eq,hx.depth]
    exact ht.adjust _ hu
  have hi : Function.Injective R₁.rank := by rw [hx.rank_eq]; apply distinct
  obtain ⟨l,hl⟩ := (vouchers B hd hu' h).exists
  filter_upwards [hl,eventual u,eventual (l:ℝ),B.soon Y n,
    screened hx.normal hi hf.ordered hf.bound hx.width] with g ha hb hc he hg
  rw [← hx.mat,← hx.depth] at ha
  exact ⟨he,hg,u,hu',hb,l,hc.widen,ha⟩

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
The weighted lower bound including the full prior and mixed forecast terms.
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
variable (hv' : ∀ v ∈ places K Q, Payable (U':=U') (B v) Y sym (R₂ v) D g (t₀ v))
    (hf' : Remote g) (hz : Limit g 1 (exp (-z)))

def advantage (B : ∀ v : FinPlace K, Bank G z v) (Y : ℕ → Pattern T K α)
    (sym : J → Fin (n+1)) (A₁ : Tariff E G rank) (d : H' → ℝ)
    (R₁ : Tensor.RowData K (Channel J rank))
    (R₂ : FinPlace K → Tensor.RowData K (Channel J rank))
    (t₀ : FinPlace K → ℝ) (Q : Finset Nat.Primes) :=
  ∑ v ∈ places K Q, v.place.weight *
    ((B v).deposits Y (Graph.symbols rank sym) + t₀ v -
      (Graph.shift R₁ (R₂ v) d (E.flag v) + pivotFee G A₁.orders d))

include ch hb ho ht hD hv hv' hf' hz se in
lemma Checked.lower [Nonempty J] :
    q*I.mass*Fintype.card A'*
      ((𝔼 i, log (stepAt D g i) * volumes G z Y (Graph.symbols rank sym)) +
      advantage B Y sym A₁ d R₁ R₂ t₀ Q - supportWeight K Q*g.r (-30)) ≤
      ∑ v ∈ places K Q, v.place.weight *
        meanGap L X' a j (Graph.symbols rank sym) z v R₁ (R₂ v) := by
  refine sum_balances hD B Y (Graph.symbols rank sym) g t₀
    (fun v => Graph.shift R₁ (R₂ v) d (E.flag v) + pivotFee G A₁.orders d) _ _ ?_
  intro v hv₀
  obtain ⟨hc,hs,u,hu,hg,l,hl,h⟩ := hv' v hv₀
  have hm := hv v hv₀
  have hd := credit_bound ho V.room.empty hb.mat hb.rank_eq ch.cal.entry
  have he : v.resPrime.val ∣ D := (prime_factor hv₀).trans hD.symm.dvd
  refine ch.loss (s:=sym) (e:=Sum.inl) (R':=R₂ v) se (fun _ => rfl) he hu hg hl h hf' hz hc hs ?_
  intro y
  exact
    forecast_mixed R₁ (R₂ v) d U' y (E.flag v) hb.depth hm.depth (hb.lengths hm)
      (fun i => ht.pos.le.trans (ht.bot i)) hd

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
The averaged restricted product formula for a graph basis and its local flag variants.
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

include ch hb ho ht hv hbal hst hw hF hS hw' se in
omit [Nonempty A'] in
lemma Checked.upper_mean :
    (∑ v ∈ places K Q, v.place.weight *
      meanGap L X' a j (Graph.symbols rank sym) A₁.origin v R₁ (R₂ v)) ≤
    meanCut L X' a j (Graph.symbols rank sym) R₁ (heat U' (d-A₁.discount)) +
      terminal L X' a (Graph.symbols rank sym) A₁.origin +
      q*I.mass*(Fintype.card (A' × Channel J rank)*g.r (-1000000)) := by
  let _ : Nonempty (Fin (g.n 50000)) := ⟨⟨0,g.n_pos _⟩⟩
  have he (i : Fin (g.n 50000)) := restricted_comparison ch.mount j ch.short se sym R
    hbal A₁ hst ht hw hF ho (m:=i.val+1) (by omega) hS hw'
  have hg := expect_le_expect (s:=univ) fun i _ => he i
  dsimp only [meanGap,meanCut] at hg ⊢
  rw [expect_sum_comm,expect_add_distrib,expect_add_distrib,Fintype.expect_const,
    Fintype.expect_const] at hg
  simp only [hb.mat,hb.depth,stepAt,Ladder.prefixList]
  refine le_trans (sum_le_sum ?_) hg
  intro v hx
  rw [mul_expect,(hv v hx).mat,(hv v hx).depth]
  exact le_rfl

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
The reduced forecast, marker invoice and canceled common width in one estimate.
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

include ch hb ho ht hd hm hv hbal hst hw hF hS hw' se in
lemma Checked.upper :
    (∑ v ∈ places K Q, v.place.weight *
      meanGap L X' a j (Graph.symbols rank sym) A₁.origin v R₁ (R₂ v)) ≤
    q*I.mass*Fintype.card A'*
      ((𝔼 i, log (stepAt D g i) * volumes G A₁.origin Y (Graph.symbols rank sym)) +
       (Graph.saving G A₁.orders R₁ A₁.discount 0 +
        nominal G A₁.origin F.ε Y (Graph.symbols rank sym)) +
        (g.r (-35)+Fintype.card (Channel J rank)*g.r (-1000000))) := by
  have h₁ := ch.upper_mean se hb ho ht hv hbal hst hw hF hS hw'
  have h₂ := ch.width_rebate hb ho ht hd
  have h₃ := ch.width_free hm
  rw [terminal_eq,Fintype.card_prod,Nat.cast_mul] at h₁
  refine le_trans (h₁.trans (add_le_add (add_le_add h₂ le_rfl) le_rfl)) ?_
  exact le_of_eq (by linear_combination q*I.mass*Fintype.card A' * h₃)

end OrderTriple.Press
end
