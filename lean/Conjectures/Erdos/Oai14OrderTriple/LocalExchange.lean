import Conjectures.Erdos.Oai14OrderTriple.OldMarkers2
import Conjectures.Erdos.Oai14OrderTriple.SpareReading2

/-
SPDX-License-Identifier: Apache-2.0
The separation between the empty layer and all prior markers absorbs the prefactor of the product formula.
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
omit [NeZero q] in
include hp in
lemma spare_barrier (hf : Remote g) (hz : Limit g 1 (exp (-z))) :
    V.graphDilation a j z * finrank ℚ K ≤ exp (barrier V a)*F.δ := by
  have hu : anchorAt V a j + g.r 40 ≤ barrier V a := anchor_upper V (fun _ => (j,0)) a
  have he : exp (anchorAt V a j) ≤ exp (barrier V a) * exp (-g.r 1) := by
    rw [← exp_add,exp_le_exp]
    linarith only [hu,g.r_strictMono.monotone (show (1:ℤ) ≤ 40 by decide)]
  rw [hp.scales.drop]
  change exp (anchorAt V a j-z) * _ ≤ _
  rw [sub_eq_add_neg,exp_add]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (exp_pos _).le)
    (Nat.cast_nonneg _)).trans ?_
  rw [mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  exact (hf.2.mul (hz.mul hp.coeff.degree)).to (reach g (-4000000))

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform fee estimate for a panel whose current symbol is blank.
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
include hp ha in
lemma blank_fee (hf : Remote g) (hz : Limit g 1 (exp (-z))) (o : ℕ) :
    V.graphDilation a j z *
      ((L.unit (a+1) (post x a (j,0)) o).panel.watch.fee / v.place.weight)
        ≤ q*I.mass*g.r (-3800000) := by
  have hm := unit_surface x j 0 L ha o
  rw [Fin.val_zero,pattern_blank G _ V.room.empty,add_zero] at hm
  rw [L.unit_eq ha] at hm ⊢
  refine (marker_fee (V.room_for (post x a (j,0)) (L.rich o) ha)
    (exp_pos _) (exp_pos _) ?_ (spare_barrier hp j hf hz)).trans ?_
  · change Above (V.packet (post x a (j,0)) (L.rich o) ha).M (exp (barrier V a))
    rw [hm]
    exact beyond V x a ha
  · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) I.mass_pos.le)
    rw [hp.scales.drop,hp.scales.span,hp.scales.rate]
    exact ((Scale.power g (-4000000)).mul
      ((Scale.power g 100030).mul (Scale.power g 10030))).to (reach g (-3800000))

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Product formula on the full spare test with an arbitrary extended modulus.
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
include hp h in
lemma spare_formula (hf : Remote g) (hz : Limit g 1 (exp (-z)))
    (m' : ℕ) (v : FinPlace K) (J : Type) [Fintype J] [DecidableEq J] :
    let S' := primeTest (Reduction.spare L.office X' a j J) X'.mat 1 m' L.top
      (Tensor.raised L.floor X'.depth) 0
    L.C.C.cost S' - (L.C.W v (V.graphDilation a j z)).cost S' ≤
      q*I.mass*Fintype.card (A' × J)*g.r (-3800000) := by
  have hs (y : A' × J) : (Reduction.spare L.office X' a j J y).watch.Pure :=
    (L.unit _ _ _).pure
  have ht (y : A' × J) : V.graphDilation a j z *
      ((Reduction.spare L.office X' a j J y).watch.fee / v.place.weight)
        ≤ q*I.mass*g.r (-3800000) :=
    blank_fee hp h.level (X'.word y.1) j hf hz _
  dsimp only [primeTest]
  refine (L.C.pf_single v (exp_pos _) (pure_survey hs)).trans ?_
  rw [fee_survey,Finset.sum_div,Finset.mul_sum]
  refine (sum_le_sum (fun i _ => ht i)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Retrieving transformed rows from the actual markers on the active level of the history.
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
variable {J₀ : Type} {s : J₀ → Fin (n+1)} {e : J₀ → J}
    {sym : J → Fin (n+1)} {R : Matrix J J (𝓞 K)} {d : J → ℝ}
    {z₀ : ℝ} {l : ℕ} (B : Bank G z v)

include hp h in
lemma serve_history (hs : ∀ i, sym (e i) = s i) (m : ℕ)
    (Z' : ScaledModel v (V.graphDilation a j z)) :
    Current B.P (tile G z) (counts Y s) e (Fintype.card T.Loc) Z'
      (Reduction.current L.office X' a j sym) X'.mat m L.top := by
  have hr := hp.ready (Nat.zero_le _)
  have ht := hr.range 0 (Nat.zero_le _)
  refine current_of_supply (V.dilation_folds a j z v) ?_
  intro W x hx i σ p hc b k
  rw [orders,pool_read] at hx
  have hw := (prior_iff.mp (sees_gather.mp hx (b,e p))).1
  have hh : 0 < layers Y (sym (e p)).val i σ := by rw [hs]; exact hc
  rw [← Test.scale_one ((Reduction.current L.office X' a j sym) (b,e p)).watch] at hw
  have he := supply_current (c₀:=j) (o:=0+(X'.count b+0)) L (exp_pos _) profiles h.level hr.sign hr.pad
    (post (X'.word b) a (j,sym (e p))) (by simp [post]) hw zero_le_one ht.pos ht.height hh k
  rw [one_mul] at he
  rw [Graph.counts,← hs p]
  exact he

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Fixing the number of extra digits before choosing the history and its common initial segment.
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
variable {J₀ : Type} {s : J₀ → Fin (n+1)} {e : J₀ → J}
    {sym : J → Fin (n+1)} {R : Matrix J J (𝓞 K)} {d : J → ℝ}
    {z₀ : ℝ} {l : ℕ} (B : Bank G z v)

open Jets.Frame
variable {U₀ : ℝ}

def Voucher (D : ℕ) (B : Bank G z v) (Y : ℕ → Pattern T K α)
    (s : J₀ → Fin (n+1)) (e : J₀ → J) (R : Matrix J J (𝓞 K))
    (d : J → ℝ) (U₀ z₀ : ℝ) (l : ℕ) (g : Rate) : Prop :=
  ∀ m ≤ 2*g.n 50000, ∀ {κ}, 0 < κ → ∀ (Z' : ScaledModel v κ) (I' : Sector),
    ∀ {h t : ℝ}, 0 ≤ h → MinPow g 60000 t →
      Jets.Frame.Redeem I' (sources B.P (tile G z) (Graph.counts Y s) e
        (Fintype.card T.Loc) R d Z' I' ↑(D^m : ℕ) h t) h U₀ (v.resPrime.val^l) z₀

omit [DecidableEq J] in
lemma vouchers (hd : 0 < D) (hu : 0 ≤ U₀)
    (he : Earns B.P (tile G z) (Graph.counts Y s) e (Fintype.card T.Loc)
      R d U₀ B.M.base z₀) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ g : Rate in atTop, Voucher D B Y s e R d U₀ z₀ l g := by
  filter_upwards [he.redeem B.ready B.M.period hu] with l hl
  filter_upwards [hl,prefix_limit B.P hd,eventual U₀] with g hg hm hh m hm' κ hk Z' I' h t h' ht
  exact hg h' (hh.to ht) ht _ (hm m hm') hk Z' I'

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Applying the invariant reading to all spaces selected by the trial.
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
variable {J₀ : Type} {s : J₀ → Fin (n+1)} {e : J₀ → J}
    {sym : J → Fin (n+1)} {R : Matrix J J (𝓞 K)} {d : J → ℝ}
    {z₀ : ℝ} {l : ℕ} (B : Bank G z v)
variable {U₀ : ℝ} (hs : ∀ i, sym (e i) = s i)
    (hv : v.resPrime.val ∣ D) (hu : 0 ≤ U₀) (hg : Limit g 1 U₀)
    (hd : ∀ i, d i ∈ Set.Icc 0 U') (hr : IsUnit R)
    (he : Voucher D B Y s e R d U₀ z₀ l g)
    (hm : m ≤ 2*g.n 50000)

include hp h in
lemma short_height (i : A') :
    MinPow g 60000 (L.top - Tensor.raised L.floor X'.depth i) := by
  rw [MinPow,le_sub_iff_add_le,Tensor.raised,hp.top,hp.floor]
  refine (add_le_add le_rfl (add_le_add le_rfl (h.short i))).trans ?_
  exact ((Scale.power g 60000).add ((Scale.power g 60000).add
    ((cast g 10000).mul (Scale.power g 1)))).to (reach g 250000)

include hp h hs hv hu hg hd hr he hm in
lemma trial_exchange :
    let W := L.C.W v (V.graphDilation a j z)
    let X := Reduction.current L.office X' a j sym
    let Z' := Reduction.spare L.office X' a j J
    let p := Tensor.raised L.floor X'.depth
    W.cost (primeTest X X'.mat R (D^m) L.top p d) +
      W.cost (primeTest Z' X'.mat 1 (D^m*D^l) L.top p 0) ≤
      W.cost (mixedTest X Z' X'.mat R (D^m) L.top p d) +
        remainderCost K J I q (D^l) L.top p z₀ := by
  let _ : NeZero D := ⟨(Nat.zero_lt_of_lt hp.degree).ne'⟩
  have hy i : 0 ≤ Tensor.raised L.floor X'.depth i := h.floor.le.trans (h.height i).1
  refine Exchange.exchange_price L.C profiles (exp_pos _) h.unit hr (pow_dvd_pow_of_dvd hv l)
    hu (fun i => ⟨hy i,hg.to (short_height hp h i)⟩) (fun i => (hd i).1) (fun i k =>
      (add_le_add le_rfl (hd k).2).trans (h.height i).2)
    (serve_history hp j h B hs _) ?_
  exact fun Z' i => he m hm (exp_pos _) Z' I (hy i) (short_height hp h i)

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Combining the length of the common reading with the calibrated spare shortfall.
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
variable {J₀ : Type} {s : J₀ → Fin (n+1)} {e : J₀ → J}
    {sym : J → Fin (n+1)} {R : Matrix J J (𝓞 K)} {d : J → ℝ}
    {z₀ : ℝ} {l : ℕ} (B : Bank G z v)
variable {U₀ : ℝ} (hs : ∀ i, sym (e i) = s i)
    (hv : v.resPrime.val ∣ D) (hu : 0 ≤ U₀) (hg : Limit g 1 U₀)
    (hd : ∀ i, d i ∈ Set.Icc 0 U') (hr : IsUnit R)
    (he : Voucher D B Y s e R d U₀ z₀ l g)
    (hm : m ≤ 2*g.n 50000)

variable [Nonempty A'] [Nonempty J]
include hp h hs hv hu hg hd hr he hm in
lemma history_exchange (hf : Remote g) (hz : Limit g 1 (exp (-z))) :
    let W := L.C.W v (V.graphDilation a j z)
    let X := Reduction.current L.office X' a j sym
    let Z' := Reduction.spare L.office X' a j J
    let p := Tensor.raised L.floor X'.depth
    q*I.mass*Fintype.card A'*(z₀ + Fintype.card J*
      (shortfall L.office X' Z' (D^m) (D^m*D^l)-g.r (-3800000))) ≤
      W.cost (mixedTest X Z' X'.mat R (D^m) L.top p d) -
      W.cost (primeTest X X'.mat R (D^m) L.top p d) -
      L.C.C.cost (primeTest Z' X'.mat 1 (D^m) L.top p 0) := by
  let _ : NeZero D := ⟨(Nat.zero_lt_of_lt hp.degree).ne'⟩
  have h₁ := trial_exchange hp j h B hs hv hu hg hd hr he hm
  have h₂ := spare_formula hp j h hf hz (D^m*D^l) v J
  have h₃ := recovered L.office X' (Reduction.spare L.office X' a j J)
    (m:=D^m) (n:=D^l) z₀
  dsimp only [extensionAt,Slips.payAt,Ladder.office] at h₃
  rw [Fintype.card_prod,Nat.cast_mul] at h₂
  dsimp only [Ladder.office] at h₁ h₂ ⊢
  linarith only [h₁,h₂,h₃]

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
The complete local splitting inequality at a fixed history and initial segment.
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
variable {J₀ : Type} {s : J₀ → Fin (n+1)} {e : J₀ → J}
    {sym : J → Fin (n+1)} {R : Matrix J J (𝓞 K)} {d : J → ℝ}
    {z₀ : ℝ} {l : ℕ} (B : Bank G z v)
variable {U₀ : ℝ} (hs : ∀ i, sym (e i) = s i)
    (hv : v.resPrime.val ∣ D) (hu : 0 ≤ U₀) (hg : Limit g 1 U₀)
    (hd : ∀ i, d i ∈ Set.Icc 0 U') (hr : IsUnit R)
    (he : Voucher D B Y s e R d U₀ z₀ l g)
    (hm : m ≤ 2*g.n 50000)
variable [Nonempty A'] [Nonempty J]
    (hf' : Remote g) (hz : Limit g 1 (exp (-z))) (hb : B.valid Y n g)

def splitError (g : Rate) := 2*g.r (-20000)+g.r (-3800000)

include hp h hs hv hu hg hd hr he hm hf' hz hb se in
lemma mixed_ledger (hu' : 0 ≤ U') (R' : Matrix J J (𝓞 K)) (d' : J → ℝ) :
    let X := Reduction.current L.office X' a j sym
    let Z' := Reduction.spare L.office X' a j J
    let p := Tensor.raised L.floor X'.depth
    let W := L.C.W v (V.graphDilation a j z)
    q*I.mass*Fintype.card A'*
      (B.total Y m sym + z₀ + Fintype.card J*
        (shortfall L.office X' Z' (D^m) (D^m*D^l)-splitError g) -
        (mixedCost L.office X' a j sym (D^m) R d -
          pureCost L.office X' a j sym (D^m) R' d')) ≤
      L.C.C.cost (primeTest X X'.mat R' (D^m) L.top p d') -
        W.cost (primeTest X X'.mat R (D^m) L.top p d) := by
  have h₁ := history_exchange hp j h B hs hv hu hg hd hr he hm hf' hz
  have h₂ := mixed_saving hp j h se B hb sym hm hv R (fun i => (hd i).2) hu'
  have h₃ := mixed_amount (P:=Reduction.current L.office X' a j sym)
    (Q:=Reduction.spare L.office X' a j J) (M:=X'.mat) (B:=R) (B':=R') (u:=d) (u':=d')
    (m:=D^m) (H:=L.top) (d:=Tensor.raised L.floor X'.depth) L.C profiles
  dsimp only [splitError,mixedTest,mixedCost,pureCost,Ladder.office] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

end OrderTriple.Press
end
