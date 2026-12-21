import Conjectures.Erdos.Oai14OrderTriple.Scales3

/-
SPDX-License-Identifier: Apache-2.0
Pure cost lower bound and preservation of the entire active tag ledger.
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

include hv in
lemma pure_trial (pr : Profiles) (bo : Bose) (se : SegreTheory)
    (hs : R.SpaceFor v₀ (J ⊕ J) N g₀ C₀ d z ε h₁ d₁ a₀')
    (hv' : |R.reserve| ≤ d₁) (hx : Screened G Y sym X d₁ h₁) :
    ∃ (s : R.Choice v₀ (reserves J) g₀ C₀ a₀' N) (i : Fin ν)
        (paid : α → Gal(K/ℚ) → ℕ → J → Prop),
      Entry G Y v₀ 0 g₀ C₀ R.reserve sym paid X ∧
      (𝔼 j, R.miss s.priming s.l (prefixList D N j) 0 sym paid X i) ≤
        R.feeBound (J ⊕ J) g₀ d h₁ d₁ a₀' ∧
      ∃ X₁ twins, Paired X (Bridge.forwards X.mat) R.reserve X₁ ∧
        Entry G Y v₀ (reserves J) g₀ C₀ R.reserve (twoSymbols sym) twins X₁ ∧
        part twins = paid := by
  obtain ⟨Y₁,hy⟩ := paired_system (Bridge.first_unit hx.normal.unit) hx.inj hx.order
    (fun i => (hx.cap i).1) R.reserve
  obtain ⟨hr,hu,hd,hz,hb⟩ := hx.checked hy V.room.empty hs.height hv'
  have ha := (pair_caps hx.small hs.nonneg).1
  obtain ⟨s,i,twins,hentry,hlo⟩ := R.select_rank hv pr bo se hs hy.normal hr hu hd
    (by rw [hy.mat]; exact ha) reserves_le hz hb
  refine ⟨s,i,part twins,restrict_entry V.room.empty hx.normal hy.normal hy.mat hy.size
    hy.rank hy.depth hentry,?_,Y₁,twins,hy,hentry,rfl⟩
  simp only [miss,first_total hx.normal hy.normal hy.mat hy.size hy.rank hy.depth,
    pure_invoice pr hy.mat hy.depth] at hlo
  simp only [miss,Office.invoice]
  exact hlo

end Ladder
end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Simultaneous upper bound for all screened mixtures on the same reserve.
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

omit [NeZero ν] in
lemma mixed_trial (pr : Profiles)
    (hs : R.SpaceFor v₀ (J ⊕ J) N g₀ C₀ d z ε h₁ d₁ a₀')
    (hv' : |R.reserve| ≤ d₁) (hx : Screened G Y sym X d₁ h₁) :
    (𝔼 j, (mixedCost R.office s₀.priming s₀.l i₀ sym (prefixList D N j) X.mat X.depth -
      unmarked X (R.office.total (prefixList D N j) s₀.priming))) ≤
      excess V J a₀' + mixError K J h₁ R.reserve := by
  obtain ⟨Y₁,hy⟩ := paired_system (echo_unit hx.normal.unit) hx.inj hx.order
    (fun i => (hx.cap i).1) R.reserve
  obtain ⟨_,_,_,hm,_⟩ := hs.primes
  obtain ⟨twins,he⟩ := hx.mixed_entry hy V.room.empty hs.height hv' hs.height_le hm.front hm.short
  have h := V.upper_half pr (hs.nonneg.trans hs.cap) s₀ he i₀
  simp_rw [mixed_invoice hy.mat hy.depth] at h
  have hp (i) : 0 ≤ X.size i := by rw [hx.size]; exact bare_pos i
  refine le_trans ?_ (add_le_add_left h (mixError K J h₁ R.reserve))
  rw [← Fintype.expect_const (ι:=Fin N) (mixError K J h₁ R.reserve),← expect_add_distrib]
  refine expect_le_expect (fun j _ => ?_)
  have hh := echo_total (G:=G) (T:=T) (twins:=twins) hx.normal.toValid hp hy.normal
    hy.mat hy.size hy.rank hy.depth hx.cap (R.office.total (prefixList D N j) s₀.priming)
  have hsub (a b c e : ℝ) (hle : c ≤ b+e) : a-b ≤ a-c+e := by linarith only [hle]
  exact hsub _ _ _ _ hh

end Ladder
end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
All independent priors of a primed system are charged at their individual quoted capacities.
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

variable [DecidableEq A] {sym : A → S}

def Office.rents (O : Office K S q I) (X : History K S J) (l : ℕ) (δ : A → ℕ)
    (sym : A → S) :=
  ∑ x : J × A, O.rent (l+1) (post (X.word x.1) l (sym x.2)) (X.count x.1 + δ x.2)

omit [NeZero q] in
lemma Primed.prior (hp : Primed O X l N H) (hh : 0 ≤ H)
    (pr : Profiles) (hc : Circulation P O N m d ε) (hδ : ∀ j, δ j ≤ 1) :
    |O.C.C.cost (orders (O.sectionAt X l δ sym) m O.top) -
      (O.rents X l δ sym + Fintype.card (J × A) * (q*I.mass*(O.top*(finrank ℚ K*log m))))| ≤
      Fintype.card (J × A)*(q*I.mass*ε) := by
  have hw := prior_error (X:=X.attach δ l (O.idle δ sym)) (o:=0) pr hc hp.level
    (hp.top hh Classical.ofNonempty) (by
      intro j
      change 0+(X.count j.1 + δ j.2) ≤ N
      have := hp.counts j.1
      have := hδ j.2
      omega)
  simp only [Office.quote,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,zero_add] at hw
  exact hw

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
One system of packets works for all tests and initial segment steps.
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

include hv in
lemma choose_packets (pr : Profiles) (bo : Bose) (se : SegreTheory)
    (hs : R.SpaceFor v₀ (J ⊕ J) N g₀ C₀ d z ε h₁ d₁ a₀')
    (hv' : |R.reserve| ≤ d₁) (hp : R.Requirements v₀ (2*N) g₀ C₀ d z ε)
    (hx : Screened G Y sym X d₁ h₁) :
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (_ : DecidableEq A)
      (l : ℕ) (X₀ : History K (Pick ν n) A) (i₀ : Fin ν)
      (paid : α → Gal(K/ℚ) → ℕ → J → Prop),
        R.Calibrated v₀ N g₀ C₀ d h₁ d₁ a₀' sym X l X₀ i₀ paid := by
  obtain ⟨s₀,i₀,_,he,hl,Y₁,twins,hy,ht,rfl⟩ := R.pure_trial hv pr bo se hs hv' hx
  have hr := split_reserve (reserves_le (J:=J))
  have ho := V.allowed (O:=R.office) (g₀:=g₀) (C₀:=C₀) hv hr
  obtain ⟨β,_,Y₀,L₀,hx'⟩ := s₀.realize ho hr hs.ready.reserve
  refine ⟨s₀.index,inferInstance,inferInstance,inferInstance,s₀.l,s₀.priming,i₀,part twins,
    primed hx' s₀.size hs.swing,?_,he,?_,?_,?_,?_⟩
  · intro i
    exact (hx'.height i).2.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show s₀.l ≤ m₀ by have := s₀.size; omega)) (g₀.r_pos _).le)
  · simp only [miss,Office.invoice] at hl
    exact hl
  · exact fun _ hu hh => R.reduced_trial (s₀:=s₀) (i₀:=i₀) pr
      (hs.nonneg.trans hs.cap) hx.normal hy ht hu hh
  · exact fun _ h => R.mixed_trial (s₀:=s₀) (i₀:=i₀) pr hs hv' h
  exact fun _ ha => R.spare_trial (s₀:=s₀) (i₀:=i₀) hv pr bo se hs hv' hp ha

end Ladder
end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Fulfilling the full packet-selection assumptions.
-/
noncomputable section
namespace OrderTriple.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {g : Rate} {i j k : ℤ} {x y z : ℝ}
open OrderTriple.Placement OrderTriple.Shaping OrderTriple.Shaping.Batch
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D q n : ℕ} {S : Sites K D}
  {T : Layout} {I : Sector} {b : Batch S T q} {η ε C H ρ ξ : ℝ}
  {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {Y : ℕ → Pattern T K α}
open BlockPrime
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
open OrderTriple.Tensor Terrace
variable {R : Ladder V} {v : FinPlace K}
open OrderTriple.Reduction OrderTriple.Polar OrderTriple.Polar.Slips
variable {J : Type} [Fintype J] {h₁ : ℝ}

lemma Mounted.space [NeZero q] (h : Mounted R v) (a : Trial K J D h₁ g) :
    R.SpaceFor v (J ⊕ J) (g.n 50000) g (g.r 1000) (g.r (-1)) (g.r 2000000)
      (g.r (-5000000)) h₁ (g.r 100) (g.r (-50)) := by
  have hn : g.n 50000 ≤ 2*g.n 50000 := by omega
  obtain ⟨π₁,hp,hd⟩ := h.prime_block a.axes
  exact ⟨h.requirements hn,h.strict,(g.r_pos _).le,g.r_strictMono.monotone (by decide),
    a.nonneg,a.height.le,h.swing a.height.le,a.axes.accurate,
    π₁,g.r 310,hp,h.turns a.axes,h.enough a.axes hp hd hn⟩

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
Common packets for the pure, reduced and mixed tests at every large rate.
-/
noncomputable section
namespace OrderTriple.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {g : Rate} {i j k : ℤ} {x y z : ℝ}
open OrderTriple.Placement OrderTriple.Shaping OrderTriple.Shaping.Batch
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D q n : ℕ} {S : Sites K D}
  {T : Layout} {I : Sector} {b : Batch S T q} {η ε C H ρ ξ : ℝ}
  {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {Y : ℕ → Pattern T K α}
open BlockPrime
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
open OrderTriple.Tensor Terrace
variable {R : Ladder V} {v : FinPlace K}
open OrderTriple.Reduction OrderTriple.Polar OrderTriple.Polar.Slips
variable {J : Type} [Fintype J] {h₁ : ℝ}
open Degree
variable [DecidableEq J] {X : Tensor.RowData K J} {sym : J → Fin (n+1)}

structure Dossier [NeZero q] (R : Ladder V) (v : FinPlace K)
    (h₁ : ℝ) (sym : J → Fin (n+1)) (X : Tensor.RowData K J) where
  A : Type
  fin : Fintype A
  pop : Nonempty A
  dec : DecidableEq A
  l : ℕ
  X₀ : History K (Pick (g.n 100) n) A
  i₀ : Fin (g.n 100)
  paid : α → Gal(K/ℚ) → ℕ → J → Prop
  mounted : Mounted R v
  trial : Trial K J D h₁ g
  flag : Screened G Y sym X (g.r 100) h₁
  cal : R.Calibrated v (g.n 50000) g (g.r 1000) (g.r (-1)) h₁ (g.r 100) (g.r (-50))
    sym X l X₀ i₀ paid

lemma packets [NeZero q] [Nonempty J] [IsTotallyComplex K]
    (pr : Profiles) (bo : Bose) (se : SegreTheory) (h : Mounted R v)
    (ha : Trial K J D h₁ g) (hx : Screened G Y sym X (g.r 100) h₁) :
    Nonempty (Dossier R v h₁ sym X) := by
  obtain ⟨A,fin,pop,dec,l,X₀,i₀,paid,hc⟩ := R.choose_packets h.place pr bo se (h.space ha)
    h.reserve_small (h.requirements le_rfl) hx
  exact ⟨A,fin,pop,dec,l,X₀,i₀,paid,h,ha,hx,hc⟩

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
Simultaneous calibration of fixed tests under a common price system.
-/
noncomputable section
namespace OrderTriple.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {g : Rate} {i j k : ℤ} {x y z : ℝ}
open OrderTriple.Placement OrderTriple.Shaping OrderTriple.Shaping.Batch
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D q n : ℕ} {S : Sites K D}
  {T : Layout} {I : Sector} {b : Batch S T q} {η ε C H ρ ξ : ℝ}
  {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {Y : ℕ → Pattern T K α}
open BlockPrime
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
open OrderTriple.Tensor Terrace
variable {R : Ladder V} {v : FinPlace K}
open OrderTriple.Reduction OrderTriple.Polar OrderTriple.Polar.Slips
variable {J : Type} [Fintype J] {h₁ : ℝ}
open Degree
variable [DecidableEq J] {X : Tensor.RowData K J} {sym : J → Fin (n+1)}

variable {C₁ : PriceSystem K}

instance (F : FullPlan D n G Y g ε C₁) : NeZero F.q := F.pos

lemma calibration [Nonempty J] [IsTotallyComplex K] [IsGalois ℚ K]
    (pr : Profiles) (bo : Bose) (se : SegreTheory) (lo : Jets.Lower K)
    (hd : 1 < D) (hε : 0 < ε) (he : ∀ k, Y 0 k = ∅) (hh : 0 ≤ h₁)
    (hn : Normal X) (hi : Function.Injective X.rank)
    (hr : ∀ i j, X.rank i ≤ X.rank j → X.depth j ≤ X.depth i)
    (hu : ∀ j, X.depth j ∈ Set.Icc 0 h₁) (hs : X.size = bare G Y sym) :
    ∀ᶠ g : Rate in atTop, ∀ C : PriceSystem K, ∃ F : FullPlan D n G Y g ε C,
      Nonempty (Dossier F.data.R F.data.v h₁ sym X) := by
  filter_upwards [full_plans n G he pr lo hd hε,trial K J hd hh,screened hn hi hr hu hs]
    with g hf ha hx C
  obtain ⟨F⟩ := hf C
  exact ⟨F,packets pr bo se F.data.ok ha hx⟩

end OrderTriple.Scale
end
