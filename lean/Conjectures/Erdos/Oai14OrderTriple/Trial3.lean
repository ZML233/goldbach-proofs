import Conjectures.Erdos.Oai14OrderTriple.Trial

/-
SPDX-License-Identifier: Apache-2.0
The upper cost at reduced depths uses the identical pivot ledger.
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

variable {J : Type} [Fintype J] [DecidableEq J] {c₀ : Fin ν} {X : Tensor.RowData K J}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {g₀ : Rate} {C₀ : ℝ} {O : Office K (Pick ν n) q I}
open scoped Matrix
open OrderTriple.Reduction OrderTriple.Polar OrderTriple.Polar.Slips Degree
namespace Ladder
variable {V} (R : Ladder V)
variable {N : ℕ} {π₁ : Fin ν → J → ℕ} {h₁ d₁ a₀' p' : ℝ} {M₁ : Matrix J J (𝓞 K)}
variable [Nonempty J] [NeZero N] [NeZero ν] [IsTotallyComplex K]
  {s₀ : R.Choice v₀ (reserves J) g₀ C₀ a₀' N} {i₀ : Fin ν}
  {X₁ : Tensor.RowData K (J ⊕ J)}
  {twins : α → Gal(K/ℚ) → ℕ → J ⊕ J → Prop} {u : J → ℝ}

def excess (V : Terrace F Z G Y ρ L ξ ν m₀) (J : Type) [Fintype J] (a₀' : ℝ) :=
  Fintype.card ((J ⊕ J) ⊕ (J ⊕ J)) * (a₀'+V.transition)

omit [IsTotallyComplex K] [NeZero ν] [NeZero N] in
lemma reduced_trial (pr : Profiles) (hc : 0 ≤ C₀) (hx : Normal X)
    (hy : Paired X (Bridge.forwards X.mat) R.reserve X₁)
    (he : Entry G Y v₀ (reserves J) g₀ C₀ R.reserve (twoSymbols sym) twins X₁)
    (hu : ∀ i j, X.rank i ≤ X.rank j → u j ≤ u i)
    (hh : ∀ i, u i ∈ Set.Icc 0 (g₀.r 1)) :
    (𝔼 j, (pureCost R.office s₀.priming s₀.l i₀ sym (prefixList D N j) X.mat u -
      forecast (T:=T) G (part twins) (Reduction.reset X u)
        (R.office.total (prefixList D N j) s₀.priming))) ≤ excess V J a₀' := by
  have hh' := tail_cap hh (g₀.r_pos _).le
  have hu' := tail_decreasing hu (fun i => (hh i).1)
  rw [← hy.rank] at hu'
  have h := V.upper_half pr hc s₀ (reset_entry he hu' hh') i₀
  have hm : (Reduction.reset X₁ (Sum.elim u 0)).mat = Bridge.forwards X.mat := hy.mat
  have hd : (Reduction.reset X₁ (Sum.elim u 0)).depth = Sum.elim u 0 := rfl
  have hf (b : ℝ) :
      forecast (T:=T) G twins (Reduction.reset X₁ (Sum.elim u 0)) b =
        forecast (T:=T) G (part twins) (Reduction.reset X u) b := by
    simp only [forecast,Fintype.sum_sum_type,Reduction.reset,Sum.elim_inl,Sum.elim_inr,
      Pi.zero_apply,zero_mul,sum_const_zero,add_zero,rateOf,first_piece,
      plain_length hx hy.normal hy.mat hy.size hy.rank]
  simp_rw [pure_invoice pr hm hd,hf] at h
  exact h

end Ladder
end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Changes of normalized basal cost as the initial segment modulus varies.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {S A J : Type} [Fintype A] [Fintype J]
variable {l k o : ℕ} {ε d : ℝ}
variable {R : Type} [Fintype R] [DecidableEq R]
  {X : History K S J} {U : Menu K S A} {O : Office K S q I}
  {a : Act K S A} {r : R → ℕ}
variable {α β : Type} [Fintype α] [Fintype β]
  {Y : RowData K J} {L : Register K J α} {V : RowData K A} {M : Register K A β}
  {v : FinPlace K} {g : Rate} {B : ℝ}
variable {P : Press K S} {δ : A → ℕ} [Nonempty J] [DecidableEq J]
open OrderTriple.Polar OrderTriple.Polar.Slips OrderTriple.Polar.Bridge
variable [NeZero q] {N m' : ℕ} {ξ : ℝ}

def Office.basal (O : Office K S q I) (l o m : ℕ) (X : History K S J) :=
  O.C.C.cost (survey (O.desk l o X) m O.top X.mat (raised O.floor X.depth))

def Office.liftCost (O : Office K S q I) (X : History K S J) (m m' : ℕ) :=
  finrank ℚ K * (log m' - log m) * (𝔼 j, (O.top - raised O.floor X.depth j))

omit [DecidableEq J] in
lemma Office.basal_change (O : Office K S q I) (l o m m' : ℕ) (X : History K S J) :
    (O.basal l o m' X - O.basal l o m X) / (q*I.mass*Fintype.card J) -
      O.liftCost X m m' = O.value l o m' X - O.value l o m X := by
  have hc := volume_pos I q J
  have hj : (Fintype.card J:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have ha : I.mass ≠ 0 := I.mass_pos.ne'
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  simp only [basal,liftCost,value,gap,balance,measure,quote,sum_add_distrib,sum_const,card_univ,
    nsmul_eq_mul,raised,net,Fintype.expect_eq_sum_div_card,mul_add,sum_add_distrib,
    sum_sub_distrib,← sum_mul]
  field_simp
  ring

omit [Nonempty J] [DecidableEq J] [NeZero q] in
lemma Office.idle_lift [Nonempty A] [DecidableEq A] {sym : A → S} :
    O.liftCost (X.attach δ l (O.idle δ sym)) m m' = O.liftCost X m m' := by
  simp only [liftCost,History.attach,Office.idle,raised,paired,Pi.zero_apply,add_zero,
    ← univ_product_univ,expect_product,Fintype.expect_const]

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
Endpoint control for the average discrepancy of any fixed extension.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {S A J : Type} [Fintype A] [Fintype J]
variable {l k o : ℕ} {ε d : ℝ}
variable {R : Type} [Fintype R] [DecidableEq R]
  {X : History K S J} {U : Menu K S A} {O : Office K S q I}
  {a : Act K S A} {r : R → ℕ}
variable {α β : Type} [Fintype α] [Fintype β]
  {Y : RowData K J} {L : Register K J α} {V : RowData K A} {M : Register K A β}
  {v : FinPlace K} {g : Rate} {B : ℝ}
variable {P : Press K S} {δ : A → ℕ} [Nonempty J] [DecidableEq J]
open OrderTriple.Polar OrderTriple.Polar.Slips OrderTriple.Polar.Bridge
variable [NeZero q] {N m' : ℕ} {ξ : ℝ}

lemma telescope_values (f : ℕ → ℝ) (N a : ℕ) (h : ∀ i, i < N+a → |f i| ≤ ξ) :
    |𝔼 i : Fin N, (f (i.val+a) - f i.val)| ≤ (a:ℝ)*(2*ξ)/N := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have ht : ∑ i : Fin N, (f (i.val+a) - f i.val) =
      ∑ i ∈ range a, (f (N+i) - f i) := by
    simp only [add_comm _ a,Fin.sum_univ_eq_sum_range (fun i => f (a+i)-f i),sum_sub_distrib]
    have hy := sum_range_add f a N
    rw [Nat.add_comm] at hy
    linarith only [hy,sum_range_add f N a]
  rw [ht]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (g:=fun _ => 2*ξ) fun i hi => ?_).trans_eq
    (by rw [sum_const,card_range,nsmul_eq_mul])
  have hh := mem_range.mp hi
  exact (abs_sub _ _).trans (by rw [two_mul]; exact add_le_add (h _ (by omega)) (h _ (by omega)))

omit [DecidableEq J] in
lemma Office.basal_average (O : Office K S q I) (l o : ℕ) (X : History K S J) (N a : ℕ)
    (μ : ℕ → ℕ) (h : ∀ i, i < N+a → |O.value l o (μ i) X| ≤ ξ) :
    |𝔼 i : Fin N, ((O.basal l o (μ (i.val+a)) X - O.basal l o (μ i.val) X) /
      (q*I.mass*Fintype.card J) - O.liftCost X (μ i.val) (μ (i.val+a)))| ≤
      (a:ℝ)*(2*ξ)/N := by
  simp_rw [O.basal_change]
  exact telescope_values (fun i => O.value l o (μ i) X) N a h

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform basal discrepancy for the reserve at every allowed modulus.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {S A J : Type} [Fintype A] [Fintype J]
variable {l k o : ℕ} {ε d : ℝ}
variable {R : Type} [Fintype R] [DecidableEq R]
  {X : History K S J} {U : Menu K S A} {O : Office K S q I}
  {a : Act K S A} {r : R → ℕ}
variable {α β : Type} [Fintype α] [Fintype β]
  {Y : RowData K J} {L : Register K J α} {V : RowData K A} {M : Register K A β}
  {v : FinPlace K} {g : Rate} {B : ℝ}
variable {P : Press K S} {δ : A → ℕ} [Nonempty J] [DecidableEq J]
open OrderTriple.Polar OrderTriple.Polar.Slips OrderTriple.Polar.Bridge
variable [NeZero q] {N m' : ℕ} {ξ : ℝ}

lemma Carries.coarse (hx : Carries P O g B l k X Y L)
    (pr : Profiles) (hc : Circulation P O N m d ε) (hs : Spacious P O N m B d)
    (hn : l+k = N) (ht : SwingRoom O H (N*g.r 1) d ε) :
    |O.value l 0 m X| ≤ ε + N*g.r 1*toll K d := by
  have he := hx.estimate (o:=0) pr hc hs (by omega)
  apply he.coarse ht.floor.le (by linarith only [ht.top,ht.floor]) ht.toll
  intro i
  exact ⟨(hx.height i).1,(hx.height i).2.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show l ≤ N by omega)) (g.r_pos _).le)⟩

variable [Nonempty A] [DecidableEq A] {sym : A → S}

omit [DecidableEq J] [NeZero q] [Nonempty J] [Nonempty A] in
lemma Office.idle_cost (O : Office K S q I) :
    O.basal (l+1) 0 m (X.attach δ l (O.idle δ sym)) =
    payAt O.C (O.sectionAt X l δ sym) X.mat 1 m O.top (raised O.floor X.depth) 0 := by
  have hh : raised O.floor (X.attach δ l (O.idle δ sym)).depth =
      paired (raised O.floor X.depth) (0 : A → ℝ) := by
    funext i
    simp [raised,History.attach,Office.idle,paired]
  rw [basal,hh]
  rfl

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
The reserve initial segment extension against its capacity at zero scale.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {S A J : Type} [Fintype A] [Fintype J]
variable {l k o : ℕ} {ε d : ℝ}
variable {R : Type} [Fintype R] [DecidableEq R]
  {X : History K S J} {U : Menu K S A} {O : Office K S q I}
  {a : Act K S A} {r : R → ℕ}
variable {α β : Type} [Fintype α] [Fintype β]
  {Y : RowData K J} {L : Register K J α} {V : RowData K A} {M : Register K A β}
  {v : FinPlace K} {g : Rate} {B : ℝ}
variable {P : Press K S} {δ : A → ℕ} [Nonempty J] [DecidableEq J]
open OrderTriple.Polar OrderTriple.Polar.Slips OrderTriple.Polar.Bridge
variable [NeZero q] {N m' : ℕ} {ξ : ℝ}

variable [Nonempty A] [DecidableEq A] {sym : A → S} {a : ℕ}
  {Y₁ : RowData K (J × A)} {L₁ : Register K (J × A) α}

def extensionAt (O : Office K S q I) (X : History K S J) (P : J × A → Panel K q I) (m : ℕ) :=
  payAt O.C P X.mat 1 m O.top (raised O.floor X.depth) 0

def shortfall (O : Office K S q I) (X : History K S J) (P : J × A → Panel K q I)
    (m m' : ℕ) :=
  (extensionAt O X P m' - extensionAt O X P m)/(q*I.mass*Fintype.card (J × A)) -
    O.liftCost X m m'

lemma extension_error (hx : Carries P O g B (l+1) k (X.attach δ l (O.idle δ sym)) Y₁ L₁)
    (pr : Profiles) (μ : ℕ → ℕ) (b : ℕ)
    (hc : ∀ i, i < b+a → Circulation P O N (μ i) d ε)
    (hs : ∀ i, i < b+a → Spacious P O N (μ i) B d)
    (hn : l+1+k = N) (ht : SwingRoom O H (N*g.r 1) d ε) :
    |𝔼 i : Fin b, shortfall O X (O.sectionAt X l δ sym) (μ i.val) (μ (i.val+a))| ≤
      (a:ℝ)*(2*(ε+N*g.r 1*toll K d))/b := by
  have h := O.basal_average (l+1) 0 (X.attach δ l (O.idle δ sym)) b a μ
    (fun i hi => hx.coarse pr (hc i hi) (hs i hi) hn ht)
  simp only [Office.idle_cost,Office.idle_lift] at h
  exact h

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
Prefix extension for the selected reserve packets, uniformly over steps up to N.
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

variable {J : Type} [Fintype J] [DecidableEq J] {c₀ : Fin ν} {X : Tensor.RowData K J}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {g₀ : Rate} {C₀ : ℝ} {O : Office K (Pick ν n) q I}
open scoped Matrix
open OrderTriple.Reduction OrderTriple.Polar OrderTriple.Polar.Slips Degree
namespace Ladder
variable {V} (R : Ladder V)
variable {N : ℕ} {π₁ : Fin ν → J → ℕ} {h₁ d₁ a₀' p' : ℝ} {M₁ : Matrix J J (𝓞 K)}
variable [Nonempty J] [NeZero N] [NeZero ν] [IsTotallyComplex K]
  {s₀ : R.Choice v₀ (reserves J) g₀ C₀ a₀' N} {i₀ : Fin ν}
  {X₁ : Tensor.RowData K (J ⊕ J)}
  {twins : α → Gal(K/ℚ) → ℕ → J ⊕ J → Prop} {u : J → ℝ}

def extendFee (_R : Ladder V) (g₀ : Rate) (N a : ℕ) (d : ℝ) :=
  (a:ℝ)*(2*(V.costError d + m₀*g₀.r 1*Tensor.toll K V.overhead))/N

include hv in
omit [NeZero N] [NeZero ν] [IsTotallyComplex K] in
lemma spare_trial (pr : Profiles) (bo : Bose) (se : SegreTheory)
    (hs : R.SpaceFor v₀ (J ⊕ J) N g₀ C₀ d z ε h₁ d₁ a₀')
    (hv' : |R.reserve| ≤ d₁) (hp : R.Requirements v₀ (2*N) g₀ C₀ d z ε)
    {a : ℕ} (ha : a ≤ N) :
    |𝔼 i : Fin N, shortfall R.office s₀.priming (spare R.office s₀.priming s₀.l i₀ J)
      (D^(i.val+1)) (D^(i.val+a+1))| ≤ R.extendFee g₀ N a d := by
  have hr := split_reserve (reserves_le (J:=J))
  have ho := V.allowed (O:=R.office) (g₀:=g₀) (C₀:=C₀) hv hr
  obtain ⟨β,_,Y₀,L₀,hx⟩ := s₀.realize ho hr hs.ready.reserve
  have hn := s₀.size
  have hb (j : J) : |setting G Y (fun _ : J => 1) (fun _ => (0:Fin (n+1))) R.office.reserve j| ≤ C₀ := by
    simp [setting,V.wager_zero]
    exact hv'.trans hs.cap
  have hy := hx.attach (V.idle_auth (c₀:=i₀) hv (by omega) (fun _ => le_rfl) hb)
  have h := R.course hv pr bo se hr hp
  exact extension_error hy pr (fun i => D^(i+1)) N (a:=a)
    (fun i hi => h.ready ⟨i,by omega⟩) (fun i hi => h.room ⟨i,by omega⟩) hn hs.swing

end Ladder
end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
The calibrated packet inequalities before passing to positive finite scales.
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

variable {J : Type} [Fintype J] [DecidableEq J] {c₀ : Fin ν} {X : Tensor.RowData K J}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {g₀ : Rate} {C₀ : ℝ} {O : Office K (Pick ν n) q I}
open scoped Matrix
open OrderTriple.Reduction OrderTriple.Polar OrderTriple.Polar.Slips Degree
namespace Ladder
variable {V} (R : Ladder V)
variable {N : ℕ} {π₁ : Fin ν → J → ℕ} {h₁ d₁ a₀' p' : ℝ} {M₁ : Matrix J J (𝓞 K)}
variable {A : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    {X₀ : History K (Pick ν n) A} {i₀ : Fin ν}

structure Calibrated (R : Ladder V) (v₀ : FinPlace K) (N : ℕ) (g₀ : Rate)
    (C₀ d h₁ d₁ a₀' : ℝ) (sym : J → Fin (n+1)) (X : Tensor.RowData K J)
    (l : ℕ) (X₀ : History K (Pick ν n) A) (i₀ : Fin ν)
    (paid : α → Gal(K/ℚ) → ℕ → J → Prop) : Prop where
  primed : Primed R.office X₀ l m₀ h₁
  short (i : A) : X₀.depth i ≤ m₀ * g₀.r 1
  entry : Entry G Y v₀ 0 g₀ C₀ R.reserve sym paid X
  lower :
    (𝔼 j, (forecast (T:=T) G paid X (R.office.total (prefixList D N j) X₀) -
      pureCost R.office X₀ l i₀ sym (prefixList D N j) X.mat X.depth)) ≤
        R.feeBound (J ⊕ J) g₀ d h₁ d₁ a₀'
  reduced (u : J → ℝ) :
    (∀ i j, X.rank i ≤ X.rank j → u j ≤ u i) → (∀ i, u i ∈ Set.Icc 0 (g₀.r 1)) →
    (𝔼 j, (pureCost R.office X₀ l i₀ sym (prefixList D N j) X.mat u -
      forecast (T:=T) G paid (Reduction.reset X u) (R.office.total (prefixList D N j) X₀))) ≤
        excess V J a₀'
  mixed (X' : Tensor.RowData K J) : Screened G Y sym X' d₁ h₁ →
    (𝔼 j, (mixedCost R.office X₀ l i₀ sym (prefixList D N j) X'.mat X'.depth -
      unmarked X' (R.office.total (prefixList D N j) X₀))) ≤
        excess V J a₀' + mixError K J h₁ R.reserve
  reserve (a : ℕ) : a ≤ N →
    |𝔼 i : Fin N, shortfall R.office X₀ (spare R.office X₀ l i₀ J)
      (D^(i.val+1)) (D^(i.val+a+1))| ≤ R.extendFee g₀ N a d

end Ladder
end Terrace

end OrderTriple.Placement
end
