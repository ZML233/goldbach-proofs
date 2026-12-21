import Conjectures.Erdos.Oai14OrderTriple.Forward
import Conjectures.Erdos.Oai14OrderTriple.Scales

/-
SPDX-License-Identifier: Apache-2.0
Admissibility of reverse letters and alignment of all blank coordinates.
-/
noncomputable section
namespace OrderTriple.Reduction
open OrderTriple.Tensor OrderTriple.Polar OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical Matrix ComplexOrder ComplexConjugate
open Finset Filter NumberField Real Matrix InnerProductSpace Module
variable {J : Type} [Fintype J] [LinearOrder J] [LocallyFiniteOrderBot J]
  {M L S : Matrix J J ℂ} {i j : J}
  {u w : J → ℝ} {t d h : ℝ}
variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ}
  {B : Matrix J J (𝓞 K)}
variable {X : Tensor.RowData K J}
omit [LocallyFiniteOrderBot J]
variable {R A₀ : Matrix J J (𝓞 K)} {π₀ : J → ℕ} {p : ℝ}
open Bridge OrderTriple.Placement OrderTriple.Placement.Terrace OrderTriple.Tree
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice OrderTriple.Sweep
variable {T : Layout} {α : Type} [LinearOrder α] [Fintype α] {v₀ : FinPlace K}
  {G : Mesh α} {Y : ℕ → Pattern T K α} {g₀ : Rate} {C₀ z : ℝ}
  {n ν : ℕ} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {Y₁ : Tensor.RowData K (J ⊕ J)}

lemma back_entry (hx : Reversal X π₀ R Y₁ d t h) (hz : ∀ i, X.size i = setting G Y r₀ sym z i)
    (he : ∀ a, Y 0 a = ∅) (hc : ∀ i, X.depth i ∈ Set.Icc 0 h) (hd : 0 ≤ d)
    (hh : h ≤ g₀.r 1) (hb : ceiling K (J ⊕ J) (raised J d t) ≤ C₀) :
    Entry G Y v₀ (Sum.elim r₀ 0) g₀ C₀ z (Sum.elim sym 0)
      (active Y (Sum.elim sym (0:J → Fin (n+1)))) Y₁ := by
  have hp : 0 ≤ raised J d t := hd.trans (le_max_left ..)
  refine ⟨hx.tidy.1.toValid,?_,fun i σ => (hx.tidy.1.length hp hx.tidy.2.1 hx.tidy.2.2 σ i).trans hb,
    hx.tidy.1.total,sum_congr rfl fun j _ => active_width j,?_,?_⟩
  · rw [hx.depth]
    rintro (i|i)
    · exact ⟨le_rfl,(g₀.r_pos _).le⟩
    exact ⟨sub_nonneg.mpr (hc i).2,(sub_le_self _ (hc i).1).trans hh⟩
  · rw [hx.size]
    rintro (i|i)
    · exact hz i
    simp [Terrace.wager,he,Mesh.width]
  rw [hx.mat]
  rintro a τ k (i|i) _ ha
  · refine ⟨Pi.single (.inl i) 1,by simp,fun l hl hn =>
      (hn (Pi.single_eq_of_ne hl _)).elim,?_⟩
    rintro (j|j) hj
    · by_cases h' : i = j
      · subst j; exact ha
      exact (hj (by simp [backwardsMat,h'])).elim
    exact (hj (by simp [backwardsMat])).elim
  simp [active,layers,he] at ha

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
Choosing one bounded basis for every slot and every derivative order.
-/
noncomputable section
namespace OrderTriple.Reduction
open OrderTriple.Tensor OrderTriple.Polar OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical Matrix ComplexOrder ComplexConjugate
open Finset Filter NumberField Real Matrix InnerProductSpace Module
variable {J : Type} [Fintype J] [LinearOrder J] [LocallyFiniteOrderBot J]
  {M L S : Matrix J J ℂ} {i j : J}
  {u w : J → ℝ} {t d h : ℝ}
variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ}
  {B : Matrix J J (𝓞 K)}
variable {X : Tensor.RowData K J}
omit [LocallyFiniteOrderBot J]
variable {R A₀ : Matrix J J (𝓞 K)} {π₀ : J → ℕ} {p : ℝ}
open Bridge OrderTriple.Placement OrderTriple.Placement.Terrace OrderTriple.Tree
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice OrderTriple.Sweep
variable {T : Layout} {α : Type} [LinearOrder α] [Fintype α] {v₀ : FinPlace K}
  {G : Mesh α} {Y : ℕ → Pattern T K α} {g₀ : Rate} {C₀ z : ℝ}
  {n ν : ℕ} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {Y₁ : Tensor.RowData K (J ⊕ J)}

def Signed (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    (paid : α → Gal(K/ℚ) → ℕ → J → Prop) (B : Matrix J J (𝓞 K)) (t : ℝ) :=
  ∀ a σ k, (∃ e : Equiv.Perm J, paid a σ k = active Y sym a σ k ∘ e) ∧
    ∃ M, PivotBasis B (active Y sym a σ k) (paid a σ k) t M

omit [Fintype α] in
lemma signed (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    (hx : IsUnit B) (hc : Capped d B) (hd : 0 ≤ d) :
    ∃ paid, Signed Y sym paid B (pivotLimit J d) := by
  choose e M hm using fun a σ k => shadow hx hd hc (active Y sym a σ k)
  exact ⟨fun a σ k => active Y sym a σ k ∘ e a σ k,
    fun a σ k => ⟨⟨e a σ k,rfl⟩,⟨M a σ k,hm a σ k⟩⟩⟩

lemma Signed.entry (ha : Signed Y sym paid X.mat t) (hx : Tidy X d)
    (hr : StrictMono X.rank) (hu : Antitone X.depth) (hd : 0 ≤ d)
    (hz : ∀ i, X.size i = setting G Y r₀ sym z i)
    (hc : ∀ i, X.depth i ∈ Set.Icc 0 (g₀.r 1)) (hb : ceiling K J d ≤ C₀)
    (ht : t < 2*Width.start v₀) : Entry G Y v₀ r₀ g₀ C₀ z sym paid X := by
  choose e he using fun a σ k => (ha a σ k).1
  refine ⟨hx.1.toValid,hc,fun i σ => (hx.1.length hd hx.2.1 hx.2.2 σ i).trans hb,
    hx.1.total,mass_eq e he,hz,fun a σ k j _ hj => ?_⟩
  obtain ⟨M,hm⟩ := (ha a σ k).2
  exact lead_of_hit hm hr hu ht hj

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
Every normalized forward letter with the listed size bounds admits a reverse family.
-/
noncomputable section
namespace OrderTriple.Reduction
open OrderTriple.Tensor OrderTriple.Polar OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical Matrix ComplexOrder ComplexConjugate
open Finset Filter NumberField Real Matrix InnerProductSpace Module
variable {J : Type} [Fintype J] [LinearOrder J] [LocallyFiniteOrderBot J]
  {M L S : Matrix J J ℂ} {i j : J}
  {u w : J → ℝ} {t d h : ℝ}
variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ}
  {B : Matrix J J (𝓞 K)}
variable {X : Tensor.RowData K J}
omit [LocallyFiniteOrderBot J]
variable {R A₀ : Matrix J J (𝓞 K)} {π₀ : J → ℕ} {p : ℝ}
open Bridge OrderTriple.Placement OrderTriple.Placement.Terrace OrderTriple.Tree
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice OrderTriple.Sweep
variable {T : Layout} {α : Type} [LinearOrder α] [Fintype α] {v₀ : FinPlace K}
  {G : Mesh α} {Y : ℕ → Pattern T K α} {g₀ : Rate} {C₀ z : ℝ}
  {n ν : ℕ} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {Y₁ : Tensor.RowData K (J ⊕ J)}
open Slips
variable {π₁ : Fin ν → J → ℕ} {h₁ : ℝ}

lemma can_return [IsTotallyComplex K] (hx : Tidy X d) (hd : 0 ≤ d)
    (hr : StrictMono X.rank) (hu : Antitone X.depth) (ha : Accurate K d)
    (hp : PrimesFor v₀ (Fintype.card T.Loc) π₁ d p)
    (hm : RoomFor K J v₀ C₀ d p) (he : ∀ a, Y 0 a = ∅)
    (hz : ∀ i, X.size i = setting G Y r₀ sym z i)
    (h₀ : 0 ≤ h₁) (hh : h₁ ≤ g₀.r 1) (hc : ∀ i, X.depth i ∈ Set.Icc 0 h₁)
    (hs : Signed Y sym paid X.mat (pivotLimit J d)) :
    ∃ R₁ X₁ paid₁, Returnable Y G v₀ g₀ C₀ z h₁ (allowance K d) r₀ sym paid X R₁ π₁ X₁ paid₁ := by
  choose R₁ X₁ ht hl hn hb hw using reversals hx hd hr ha hp h₁
  have hpos : 0 ≤ turn K J d p := by
    unfold turn
    exact add_nonneg (hd.trans (le_max_left ..)) zero_le_one
  have hf := hs.entry hx hr hu hd hz
    (fun i => show X.depth i ∈ Set.Icc 0 (g₀.r 1) from ⟨(hc i).1,(hc i).2.trans hh⟩)
    hm.front hm.short
  refine ⟨R₁,X₁,fun _ => active Y (Sum.elim sym (0:J → Fin (n+1))),hf,
    fun i => back_entry (ht i) hz he hc hd hh hm.back,fun i => (ht i).mat,
    fun i => (ht i).depth,?_,by unfold allowance; positivity,fun i => (ht i).len⟩
  exact ⟨h₀,hc,hu,((Matrix.isUnit_iff_isUnit_det _).mp hx.1.unit).ne_zero,
    hl,hn,hp.prime,hp.pair,_,_,pivot_pos J hd,hpos,hb,hm.both,hw,
    fun a σ k _ => (hs a σ k).2⟩

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
Zero-padding preserves the service of tags and its charge.
-/
noncomputable section
namespace OrderTriple.Reduction
open OrderTriple.Tensor OrderTriple.Polar OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical Matrix ComplexOrder ComplexConjugate
open Finset Filter NumberField Real Matrix InnerProductSpace Module
variable {J : Type} [Fintype J] [DecidableEq J] 
  {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ}
  {B : Matrix J J (𝓞 K)} {X : Tensor.RowData K J}
  {i j : J} {u w : J → ℝ} {d h t : ℝ} {r : J → ℕ}
open ComplexEmbedding
open Bridge OrderTriple.Placement OrderTriple.Placement.Terrace OrderTriple.Tree
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice OrderTriple.Sweep
variable {T : Layout} {α : Type} [LinearOrder α] [Fintype α] {v₀ : FinPlace K}
  {G : Mesh α} {Y : ℕ → Pattern T K α} {g₀ : Rate} {C₀ z : ℝ}
  {n ν : ℕ} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {Y₁ : Tensor.RowData K (J ⊕ J)}

def pad (paid : α → Gal(K/ℚ) → ℕ → J → Prop) (a : α) (σ : Gal(K/ℚ)) (k : ℕ) :
    J ⊕ J → Prop := Sum.elim (paid a σ k) fun _ => False

omit [Fintype α] in
lemma extend_service {a : α} {σ : Gal(K/ℚ)} {k : ℕ}
    (hx : Leads v₀ σ X.mat X.rank X.depth i (active Y sym a σ k)) :
    Leads v₀ σ (extend X).mat (extend X).rank (extend X).depth (.inl i)
      (active Y (Sum.elim sym 0) a σ k) := by
  obtain ⟨c,hu,hc,ht⟩ := hx
  refine ⟨Sum.elim c 0,hu,?_,?_⟩
  · rintro (l|l) hl hn
    · exact hc l (fun h => hl (congrArg _ h)) hn
    exact (hn rfl).elim
  rintro (l|l) hl
  · exact ht l (by simpa [extend,forwards,vecMul,dotProduct,Fintype.sum_sum_type] using hl)
  simp [extend,forwards,vecMul,dotProduct,Fintype.sum_sum_type] at hl

omit [DecidableEq J] [Fintype J] [LinearOrder α] in
lemma first_credit (i : J) :
    Terrace.credit (T:=T) G (pad paid) (.inl i) = Terrace.credit (T:=T) G paid i := by
  rfl

omit [DecidableEq J] [Fintype J] [LinearOrder α] in
lemma last_credit (i : J) :
    Terrace.credit (T:=T) G (pad paid) (.inr i) = 0 := by simp [Terrace.credit,pad]

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
Preservation of admissibility and the exact linear prediction under padding.
-/
noncomputable section
namespace OrderTriple.Reduction
open OrderTriple.Tensor OrderTriple.Polar OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical Matrix ComplexOrder ComplexConjugate
open Finset Filter NumberField Real Matrix InnerProductSpace Module
variable {J : Type} [Fintype J] [DecidableEq J] 
  {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ}
  {B : Matrix J J (𝓞 K)} {X : Tensor.RowData K J}
  {i j : J} {u w : J → ℝ} {d h t : ℝ} {r : J → ℕ}
open ComplexEmbedding
open Bridge OrderTriple.Placement OrderTriple.Placement.Terrace OrderTriple.Tree
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice OrderTriple.Sweep
variable {T : Layout} {α : Type} [LinearOrder α] [Fintype α] {v₀ : FinPlace K}
  {G : Mesh α} {Y : ℕ → Pattern T K α} {g₀ : Rate} {C₀ z : ℝ}
  {n ν : ℕ} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {Y₁ : Tensor.RowData K (J ⊕ J)}

lemma pad_entry (he : ∀ a, Y 0 a = ∅) (hc : 0 ≤ C₀)
    (hx : Entry G Y v₀ r₀ g₀ C₀ z sym paid X) :
    Entry G Y v₀ (Sum.elim r₀ 0) g₀ C₀ z (Sum.elim sym 0) (pad paid) (extend X) := by
  have hz : Terrace.wager G Y (0:Fin (n+1)) = 0 := by simp [Terrace.wager,he,Mesh.width]
  refine ⟨extend_valid hx.valid,?_,?_,?_,?_,?_,?_⟩
  · rintro (i|i)
    · exact hx.height i
    exact ⟨le_rfl,(g₀.r_pos _).le⟩
  · rintro (i|i) σ
    · exact hx.length i σ
    simpa [extend] using hc
  · simpa [Fintype.sum_sum_type,extend] using hx.determinants
  · simp only [Fintype.sum_sum_type,first_credit,last_credit,sum_const_zero,add_zero,
      Sum.elim_inr,Sum.elim_inl,Pi.zero_apply,hz,hx.mass]
  · rintro (i|i)
    · exact hx.size i
    simp [extend,hz]
  rintro a σ k (i|i) hk hi
  · exact extend_service (hx.eligible a σ k i hk hi)
  exact (show False from hi).elim

omit [LinearOrder α] in
lemma pad_forecast (b : ℝ) :
    forecast (T:=T) G (pad paid) (extend X) b = forecast (T:=T) G paid X b := by
  simp only [forecast,Fintype.sum_sum_type,extend,Sum.elim_inr,Sum.elim_inl,Pi.zero_apply,
    zero_mul,sum_const_zero,add_zero,rateOf,first_credit]

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
Appending blank variables at unchanged depth leaves the cost difference invariant.
-/
noncomputable section
namespace OrderTriple.Reduction
open OrderTriple.Tensor OrderTriple.Polar OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical Matrix ComplexOrder ComplexConjugate
open Finset Filter NumberField Real Matrix InnerProductSpace Module
variable {J : Type} [Fintype J] [DecidableEq J] 
  {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ}
  {B : Matrix J J (𝓞 K)} {X : Tensor.RowData K J}
  {i j : J} {u w : J → ℝ} {d h t : ℝ} {r : J → ℕ}
open ComplexEmbedding
open Bridge OrderTriple.Placement OrderTriple.Placement.Terrace OrderTriple.Tree
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice OrderTriple.Sweep
variable {T : Layout} {α : Type} [LinearOrder α] [Fintype α] {v₀ : FinPlace K}
  {G : Mesh α} {Y : ℕ → Pattern T K α} {g₀ : Rate} {C₀ z : ℝ}
  {n ν : ℕ} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {Y₁ : Tensor.RowData K (J ⊕ J)}
open OrderTriple.Hall Slips
variable {A : Type} [Fintype A] {I : Sector} {q m l : ℕ} {a : A → ℝ}
  {P Q : A × J → Panel K q I} {M : Matrix A A (𝓞 K)} {C : PriceSystem K}
  {X₀ : History K (Pick ν n) A} {O : Office K (Pick ν n) q I} {i₀ : Fin ν}

lemma pad_change (pr : Profiles) :
    changeBy C (Bridge.join P Q) M (forwards B) m h a (Sum.elim u 0) =
      changeBy C P M B m h a u := by
  have he : forwards (1 : Matrix J J (𝓞 K)) = 1 := by
    ext (x|x) (y|y) <;> simp [forwards,Matrix.one_apply]
  have hz : Sum.elim (0 : J → ℝ) (0 : J → ℝ) = 0 := by funext x; cases x <;> rfl
  have h₀ := Bridge.separate (P:=P) (Q:=Q) (B:=1) (M:=M) (m:=m)
    (h:=h) (d:=a) (u:=0) (a:=0) C.C_transfer pr
  rw [he,hz] at h₀
  unfold changeBy payAt
  rw [Bridge.separate C.C_transfer pr,h₀,add_sub_add_right_eq_sub]

omit [LinearOrder α] in
lemma pad_cost (pr : Profiles) :
    O.increase X₀ l m (Sum.elim r₀ 0)
      (offer G Y i₀ (Sum.elim sym 0) (pad paid) (extend X)) =
      O.increase X₀ l m r₀ (offer G Y i₀ sym paid X) := by
  rw [Office.invoice,Office.invoice]
  change changeBy O.C (O.sectionAt X₀ l (Sum.elim r₀ 0) (symbols i₀ (Sum.elim sym 0)))
    X₀.mat (forwards X.mat) m O.top (Tensor.raised O.floor X₀.depth) (Sum.elim X.depth 0) = _
  have hs : O.sectionAt X₀ l (Sum.elim r₀ (0:J → ℕ)) (symbols i₀ (Sum.elim sym (0:J → Fin (n+1)))) =
      Bridge.join (O.sectionAt X₀ l r₀ (symbols i₀ sym))
        (O.sectionAt X₀ l 0 (nullSym (J:=J) i₀)) := by
    funext a; rcases a with ⟨a,j|j⟩ <;> rfl
  rw [hs,pad_change pr]
  rfl

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
A doubled selection bounds the forward cost for every undoubled entry.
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
omit [NeZero q]
variable {J : Type} [Fintype J] [DecidableEq J] {c₀ : Fin ν} {X : Tensor.RowData K J}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {g₀ : Rate} {C₀ : ℝ} {O : Office K (Pick ν n) q I}
open scoped Matrix
open OrderTriple.Polar OrderTriple.Polar.Slips OrderTriple.Polar.Bridge
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Nonempty J] 
  {β : Type} [Fintype β]
  {X₀ : History K (Pick ν n) A} {Y₀ : Tensor.RowData K A} {L₀ : Register K A β}
  {k : ℕ} {D₀ : ℝ}
open OrderTriple.Reduction
variable {N : ℕ} {μ : Fin N → ℕ} [NeZero q]

lemma upper_half (pr : Profiles) (hc : 0 ≤ C₀)
    (s₀ : Selected O (V.menu v₀ (Sum.elim r₀ (0:J → ℕ)) g₀ C₀ O.reserve) μ m₀ ε)
    (hx : Entry G Y v₀ r₀ g₀ C₀ O.reserve sym paid X) (c₀ : Fin ν) :
    (𝔼 i, (O.increase s₀.priming s₀.l (μ i) r₀ (offer G Y c₀ sym paid X) -
      forecast (T:=T) G paid X (O.total (μ i) s₀.priming))) ≤ Fintype.card (J ⊕ J) * ε := by
  have hu := V.upper s₀ (pad_entry V.room.empty hc hx) c₀
  change (𝔼 i, (O.increase s₀.priming s₀.l (μ i) (Sum.elim r₀ 0)
    (offer G Y c₀ (Sum.elim sym 0) (pad paid) (extend X)) -
    forecast (T:=T) G (pad paid) (extend X) (O.total (μ i) s₀.priming))) ≤ _ at hu
  simp_rw [pad_cost pr,pad_forecast] at hu
  exact hu

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Common sufficient estimates for selecting a normalized letter at one candidate.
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

variable {J : Type} [Fintype J] [LinearOrder J] {c₀ : Fin ν} {X : Tensor.RowData K J}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {g₀ : Rate} {C₀ : ℝ} {O : Office K (Pick ν n) q I}
open scoped Matrix
open OrderTriple.Reduction OrderTriple.Polar OrderTriple.Polar.Slips Degree
namespace Ladder
variable {V} (R : Ladder V)
variable {N : ℕ} {π₁ : Fin ν → J → ℕ} {h₁ d₁ a₀' p' : ℝ} {M₁ : Matrix J J (𝓞 K)}

structure SpaceFor (R : Ladder V) (v₀ : FinPlace K) (J : Type) [Fintype J]
    (N : ℕ) (g₀ : Rate) (C₀ d z ε h₁ d₁ a₀' : ℝ) : Prop where
  ready : R.Requirements v₀ N g₀ C₀ d z ε
  gain : R.strict g₀ C₀ d a₀'
  nonneg : 0 ≤ d₁
  cap : d₁ ≤ C₀
  height : 0 ≤ h₁
  height_le : h₁ ≤ g₀.r 1
  swing : SwingRoom R.office h₁ (m₀*g₀.r 1) V.overhead (V.costError d)
  round : Accurate K d₁
  primes : ∃ (π₁ : Fin ν → J → ℕ) (p' : ℝ),
    PrimesFor v₀ (Fintype.card T.Loc) π₁ d₁ p' ∧ RoomFor K J v₀ C₀ d₁ p' ∧
      ∀ i, EnoughFor v₀ (Fintype.card T.Loc) (prefixList D N i) π₁ (R.office.raw 0)
        V.overhead (m₀*(C₀+|V.addWidth|))

abbrev Choice {J : Type} [Fintype J] [DecidableEq J] (R : Ladder V) (v₀ : FinPlace K) (r₀ : J → ℕ)
    (g₀ : Rate) (C₀ a₀' : ℝ) (N : ℕ) :=
  Selected R.office (V.menu v₀ (Sum.elim r₀ (0:J → ℕ)) g₀ C₀ R.reserve)
    (prefixList D N) m₀ (a₀'+V.transition)

def feeBound (R : Ladder V) (J : Type) [Fintype J] (g₀ : Rate) (d h₁ d₁ a₀' : ℝ) :=
  R.exposure J g₀ V.overhead (V.costError d) h₁ (allowance K d₁) (a₀'+V.transition)

end Ladder
end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Obtain the lower inequality for one prescribed letter and its chosen active pivots.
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

variable {J : Type} [Fintype J] [LinearOrder J] {c₀ : Fin ν} {X : Tensor.RowData K J}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {g₀ : Rate} {C₀ : ℝ} {O : Office K (Pick ν n) q I}
open scoped Matrix
open OrderTriple.Reduction OrderTriple.Polar OrderTriple.Polar.Slips Degree
namespace Ladder
variable {V} (R : Ladder V)
variable {N : ℕ} {π₁ : Fin ν → J → ℕ} {h₁ d₁ a₀' p' : ℝ} {M₁ : Matrix J J (𝓞 K)}

include hv in
lemma select_ordered [Nonempty J] [NeZero N] [NeZero ν] [IsTotallyComplex K]
    (pr : Profiles) (bo : Bose) (se : SegreTheory)
    (hs : R.SpaceFor v₀ J N g₀ C₀ d z ε h₁ d₁ a₀')
    (hx : Normal X) (hr : StrictMono X.rank) (hu : Antitone X.depth)
    (hd : ∀ j, X.depth j ∈ Set.Icc 0 h₁) (hb : Capped d₁ X.mat)
    (hδ : ∀ j, r₀ j ≤ 1) (hz : ∀ i, X.size i = setting G Y r₀ sym R.reserve i)
    (hc : ∀ j, |X.size j| ≤ d₁) :
    ∃ (s₀ : R.Choice v₀ r₀ g₀ C₀ a₀' N) (i : Fin ν) (paid : α → Gal(K/ℚ) → ℕ → J → Prop),
      Entry G Y v₀ r₀ g₀ C₀ R.reserve sym paid X ∧
      (𝔼 j, R.miss s₀.priming s₀.l (prefixList D N j) r₀ sym paid X i) ≤
        R.feeBound J g₀ d h₁ d₁ a₀' := by
  obtain ⟨π₁,p',hp,hm,ho⟩ := hs.primes
  obtain ⟨paid,hpaid⟩ := signed Y sym hx.unit hb hs.nonneg
  obtain ⟨R₁,X₁,paid₁,hret⟩ := can_return ⟨hx,hb,hc⟩ hs.nonneg hr hu hs.round hp hm
    V.room.empty hz hs.height hs.height_le hd hpaid
  let _ : LocallyFiniteOrderBot J := {
    finsetIio := fun a => univ.filter (· < a)
    finsetIic := fun a => univ.filter (· ≤ a)
    finset_mem_Iic := by simp
    finset_mem_Iio := by simp }
  have hr₀ := split_reserve hδ
  obtain ⟨s₀⟩ := R.play hv pr bo se hr₀ hs.ready hs.gain
  have hcourse := R.course hv pr bo se hr₀ hs.ready
  have hh (i) : |setting G Y r₀ sym R.reserve i| ≤ C₀ := (hz i ▸ hc i).trans hs.cap
  obtain ⟨i,hi⟩ := R.select_forward hv hret hδ (hs.nonneg.trans hs.cap) hh hs.swing s₀ pr
    hs.ready.reserve hcourse.ready hcourse.room ho
  exact ⟨s₀,i,paid,hret.front,hi⟩

end Ladder
end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Selection in any prescribed ranking, including sums of index sets.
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

def Result (R : Ladder V) (v₀ : FinPlace K) (r₀ : J → ℕ) (g₀ : Rate)
    (C₀ d h₁ d₁ a₀' : ℝ) (N : ℕ) (sym : J → Fin (n+1)) (X : Tensor.RowData K J) :=
  ∃ (s₀ : R.Choice v₀ r₀ g₀ C₀ a₀' N) (i : Fin ν) (paid : α → Gal(K/ℚ) → ℕ → J → Prop),
    Entry G Y v₀ r₀ g₀ C₀ R.reserve sym paid X ∧
    (𝔼 j, R.miss s₀.priming s₀.l (prefixList D N j) r₀ sym paid X i) ≤
      R.feeBound J g₀ d h₁ d₁ a₀'

include hv in
lemma select_rank [Nonempty J] [NeZero N] [NeZero ν] [IsTotallyComplex K]
    (pr : Profiles) (bo : Bose) (se : SegreTheory)
    (hs : R.SpaceFor v₀ J N g₀ C₀ d z ε h₁ d₁ a₀')
    (hx : Normal X) (hr : Function.Injective X.rank)
    (hu : ∀ i j, X.rank i ≤ X.rank j → X.depth j ≤ X.depth i)
    (hd : ∀ j, X.depth j ∈ Set.Icc 0 h₁) (hb : Capped d₁ X.mat)
    (hδ : ∀ j, r₀ j ≤ 1) (hz : ∀ i, X.size i = setting G Y r₀ sym R.reserve i)
    (hc : ∀ j, |X.size j| ≤ d₁) :
    R.Result v₀ r₀ g₀ C₀ d h₁ d₁ a₀' N sym X := by
  let eq := ‹DecidableEq J›
  let h := LinearOrder.lift' X.rank hr
  have he : eq = h.toDecidableEq := Subsingleton.elim _ _
  have hd' : Antitone X.depth := fun {i j} hij => hu i j hij
  have hr' : StrictMono X.rank := fun _ _ hij => hij
  unfold eq at he
  rw [he] at hx ⊢
  exact R.select_ordered hv pr bo se hs hx hr' hd' hd hb hδ hz hc

end Ladder
end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Assign eligible tags to any normalized system whose rows are ranked by depth.
-/
noncomputable section
namespace OrderTriple.Reduction
open OrderTriple.Tensor OrderTriple.Polar OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical Matrix ComplexOrder ComplexConjugate
open Finset Filter NumberField Real Matrix InnerProductSpace Module
variable {J : Type} [Fintype J] [DecidableEq J] 
  {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ}
  {B : Matrix J J (𝓞 K)} {X : Tensor.RowData K J}
  {i j : J} {u w : J → ℝ} {d h t : ℝ} {r : J → ℕ}
open ComplexEmbedding
open Bridge OrderTriple.Placement OrderTriple.Placement.Terrace OrderTriple.Tree
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice OrderTriple.Sweep
variable {T : Layout} {α : Type} [LinearOrder α] [Fintype α] {v₀ : FinPlace K}
  {G : Mesh α} {Y : ℕ → Pattern T K α} {g₀ : Rate} {C₀ z : ℝ}
  {n ν : ℕ} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {Y₁ : Tensor.RowData K (J ⊕ J)}

lemma ranked_entry (hx : Normal X) (hr : Function.Injective X.rank)
    (hu : ∀ i j, X.rank i ≤ X.rank j → X.depth j ≤ X.depth i) (hd : 0 ≤ d)
    (hb : Capped d X.mat) (hc : ∀ j, |X.size j| ≤ d)
    (hz : ∀ i, X.size i = setting G Y r₀ sym z i)
    (hh : ∀ i, X.depth i ∈ Set.Icc 0 (g₀.r 1)) (hl : ceiling K J d ≤ C₀)
    (ht : pivotLimit J d < 2*Width.start v₀) :
    ∃ paid, Entry G Y v₀ r₀ g₀ C₀ z sym paid X := by
  let eq := ‹DecidableEq J›
  let h := LinearOrder.lift' X.rank hr
  have he : eq = h.toDecidableEq := Subsingleton.elim _ _
  have hd' : Antitone X.depth := fun {i j} hij => hu i j hij
  have hr' : StrictMono X.rank := fun _ _ hij => hij
  unfold eq at he
  rw [he] at hx ⊢
  let _ := h.toDecidableEq
  obtain ⟨paid,hpaid⟩ := signed Y sym hx.unit hb hd
  exact ⟨paid,hpaid.entry ⟨hx,hb,hc⟩ hr' hd' hd hz hh hl ht⟩

def reset (X : Tensor.RowData K J) (u : J → ℝ) := {X with depth := u}

lemma reset_entry (hx : Entry G Y v₀ r₀ g₀ C₀ z sym paid X)
    (hu : ∀ i j, X.rank i ≤ X.rank j → u j ≤ u i) (hh : ∀ i, u i ∈ Set.Icc 0 (g₀.r 1)) :
    Entry G Y v₀ r₀ g₀ C₀ z sym paid (reset X u) := by
  refine ⟨⟨hx.valid.unit,hx.valid.diag,?_,hx.valid.norm⟩,hh,hx.length,hx.determinants,
    hx.mass,hx.size,?_⟩
  · intro σ i j h
    exact (hx.valid.tri σ i j h).imp_right fun h => ⟨h.1,hu j i h.1.le⟩
  intro a σ k j hk hj
  obtain ⟨x,hx,hr,ht⟩ := hx.eligible a σ k j hk hj
  exact ⟨x,hx,fun l hl hn => ⟨(hr l hl hn).1,hu l j (hr l hl hn).1.le⟩,ht⟩

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
Recovering the pivot marks on the current coordinates of a pure test.
-/
noncomputable section
namespace OrderTriple.Reduction
open OrderTriple.Tensor OrderTriple.Polar OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical Matrix ComplexOrder ComplexConjugate
open Finset Filter NumberField Real Matrix InnerProductSpace Module
variable {J : Type} [Fintype J] [DecidableEq J] 
  {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ}
  {B : Matrix J J (𝓞 K)} {X : Tensor.RowData K J}
  {i j : J} {u w : J → ℝ} {d h t : ℝ} {r : J → ℕ}
open ComplexEmbedding
open Bridge OrderTriple.Placement OrderTriple.Placement.Terrace OrderTriple.Tree
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice OrderTriple.Sweep
variable {T : Layout} {α : Type} [LinearOrder α] [Fintype α] {v₀ : FinPlace K}
  {G : Mesh α} {Y : ℕ → Pattern T K α} {g₀ : Rate} {C₀ z : ℝ}
  {n ν : ℕ} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {Y₁ : Tensor.RowData K (J ⊕ J)}
variable {twins : α → Gal(K/ℚ) → ℕ → J ⊕ J → Prop}
    {a : α} {τ : Gal(K/ℚ)} {k : ℕ}
def twoSymbols (sym : J → Fin (n+1)) := Sum.elim sym (0 : J → Fin (n+1))
def reserves (J : Type) : J ⊕ J → ℕ := Sum.elim 0 (fun _ => 1)
def part (twins : α → Gal(K/ℚ) → ℕ → J ⊕ J → Prop) (a : α) (τ : Gal(K/ℚ)) (k : ℕ)
    (i : J) := twins a τ k (.inl i)

omit [Fintype α] in
lemma first_service (hl : Leads v₀ τ (forwards X.mat) (tailRank X.rank)
    (Sum.elim X.depth 0) (.inl i) (active Y (twoSymbols sym) a τ k)) :
    Leads v₀ τ X.mat X.rank X.depth i (active Y sym a τ k) := by
  obtain ⟨c,hu,hc,ht⟩ := hl
  refine ⟨c ∘ Sum.inl,hu,fun j hj hn => hc _ (fun h => hj (Sum.inl.inj h)) hn,?_⟩
  intro j hj
  apply ht (.inl j)
  simpa [forwards,vecMul,dotProduct,Fintype.sum_sum_type] using hj

omit [Fintype α] in
lemma no_last (he : ∀ a, Y 0 a = ∅) (hl : Leads v₀ τ (forwards X.mat) (tailRank X.rank)
    (Sum.elim X.depth 0) (.inr i) (active Y (twoSymbols sym) a τ k)) : False := by
  obtain ⟨c,hu,_,ht⟩ := hl
  have hc : c (.inr i) ≠ 0 := by intro h; simp [h] at hu
  have hn := ht (.inr i) (by
    simpa [forwards,vecMul,dotProduct,Fintype.sum_sum_type,Matrix.one_apply] using hc)
  simp [active,twoSymbols,layers,he] at hn

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
Restrict the ledger to its active side with no loss of total paid width.
-/
noncomputable section
namespace OrderTriple.Reduction
open OrderTriple.Tensor OrderTriple.Polar OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical Matrix ComplexOrder ComplexConjugate
open Finset Filter NumberField Real Matrix InnerProductSpace Module
variable {J : Type} [Fintype J] [DecidableEq J] 
  {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ}
  {B : Matrix J J (𝓞 K)} {X : Tensor.RowData K J}
  {i j : J} {u w : J → ℝ} {d h t : ℝ} {r : J → ℕ}
open ComplexEmbedding
open Bridge OrderTriple.Placement OrderTriple.Placement.Terrace OrderTriple.Tree
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice OrderTriple.Sweep
variable {T : Layout} {α : Type} [LinearOrder α] [Fintype α] {v₀ : FinPlace K}
  {G : Mesh α} {Y : ℕ → Pattern T K α} {g₀ : Rate} {C₀ z : ℝ}
  {n ν : ℕ} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {Y₁ : Tensor.RowData K (J ⊕ J)}
variable {twins : α → Gal(K/ℚ) → ℕ → J ⊕ J → Prop}
    {a : α} {τ : Gal(K/ℚ)} {k : ℕ}

omit [Fintype J] [LinearOrder α] [DecidableEq J] in
lemma first_piece : Terrace.credit (T:=T) G twins (.inl i) =
    Terrace.credit (T:=T) G (part twins) i := rfl

omit [Fintype J] [LinearOrder α] [DecidableEq J] in
lemma last_piece (hn : ∀ a τ k, k < Fintype.card T.Loc → ¬twins a τ k (.inr i)) :
    Terrace.credit (T:=T) G twins (.inr i) = 0 := by
  refine sum_eq_zero fun a _ => sum_eq_zero fun τ _ => sum_eq_zero fun k hk => ?_
  rw [ite_eq_right (hn a τ k (mem_range.mp hk)),mul_zero]

lemma restrict_entry (he : ∀ a, Y 0 a = ∅) (hx : Normal X) (hy : Normal Y₁)
    (hm : Y₁.mat = forwards X.mat) (hs : Y₁.size = Sum.elim X.size w)
    (hr : Y₁.rank = tailRank X.rank) (hd : Y₁.depth = Sum.elim X.depth 0)
    (ha : Entry G Y v₀ (reserves J) g₀ C₀ z (twoSymbols sym) twins Y₁) :
    Entry G Y v₀ 0 g₀ C₀ z sym (part twins) X := by
  have ht := ha.eligible
  rw [hm,hr,hd] at ht
  refine ⟨hx.toValid,?_,?_,hx.total,?_,?_,fun a τ k j hk h => first_service
    (ht a τ k (.inl j) hk h)⟩
  · intro i
    have hh := ha.height (.inl i)
    rw [hd] at hh
    exact hh
  · intro i σ
    rw [← plain_length hx hy hm hs hr σ i]
    exact ha.length _ _
  · have hz (j : J) : Terrace.credit (T:=T) G twins (.inr j) = 0 :=
      last_piece fun a τ k hk h => no_last he (ht a τ k _ hk h)
    have hh := ha.mass
    have hv : Terrace.wager G Y (0:Fin (n+1)) = 0 := by simp [Terrace.wager,he,Mesh.width]
    simpa only [Fintype.sum_sum_type,hz,first_piece,twoSymbols,Sum.elim_inl,Sum.elim_inr,
      Pi.zero_apply,hv,sum_const_zero,add_zero] using hh
  intro i
  have hh := ha.size (.inl i)
  rw [hs] at hh
  exact hh

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
Predictions for a pure trial and a mixed reserve trial.
-/
noncomputable section
namespace OrderTriple.Reduction
open OrderTriple.Tensor OrderTriple.Polar OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical Matrix ComplexOrder ComplexConjugate
open Finset Filter NumberField Real Matrix InnerProductSpace Module
variable {J : Type} [Fintype J] [DecidableEq J] 
  {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ}
  {B : Matrix J J (𝓞 K)} {X : Tensor.RowData K J}
  {i j : J} {u w : J → ℝ} {d h t : ℝ} {r : J → ℕ}
open ComplexEmbedding
open Bridge OrderTriple.Placement OrderTriple.Placement.Terrace OrderTriple.Tree
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice OrderTriple.Sweep
variable {T : Layout} {α : Type} [LinearOrder α] [Fintype α] {v₀ : FinPlace K}
  {G : Mesh α} {Y : ℕ → Pattern T K α} {g₀ : Rate} {C₀ z : ℝ}
  {n ν : ℕ} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {Y₁ : Tensor.RowData K (J ⊕ J)}
variable {twins : α → Gal(K/ℚ) → ℕ → J ⊕ J → Prop}
    {a : α} {τ : Gal(K/ℚ)} {k : ℕ}

omit [LinearOrder α] in
lemma first_total (hx : Normal X) (hy : Normal Y₁)
    (hm : Y₁.mat = forwards X.mat) (hs : Y₁.size = Sum.elim X.size w)
    (hr : Y₁.rank = tailRank X.rank) (hd : Y₁.depth = Sum.elim X.depth 0) (b : ℝ) :
    forecast (T:=T) G twins Y₁ b = forecast (T:=T) G (part twins) X b := by
  simp only [forecast,Fintype.sum_sum_type,hd,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,
    zero_mul,sum_const_zero,add_zero,rateOf,first_piece,plain_length hx hy hm hs hr]

def unmarked (X : Tensor.RowData K J) (b : ℝ) :=
  ∑ i, X.depth i * (b + ∑ σ, X.len σ i)

def mixError (K J : Type) [Field K] [NumberField K] [Fintype J] (h t : ℝ) :=
  Fintype.card J * (h * (finrank ℚ K * exp (-2*t)))

omit [LinearOrder α] in
lemma echo_total (hx : X.Valid) (hu : ∀ j, 0 ≤ X.size j) (hy : Normal Y₁)
    (hm : Y₁.mat = echo X.mat) (hs : Y₁.size = Sum.elim X.size (fun _ => -t))
    (hr : Y₁.rank = tailRank X.rank) (hd : Y₁.depth = Sum.elim X.depth 0)
    (hh : ∀ i, X.depth i ∈ Set.Icc 0 h) (b : ℝ) :
    forecast (T:=T) G twins Y₁ b ≤ unmarked X b + mixError K J h t := by
  have hc (j) := credit_pos (T:=T) (G:=G) (paid:=twins) (.inl j)
  simp only [forecast,Fintype.sum_sum_type,hd,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,
    zero_mul,sum_const_zero,add_zero,rateOf,unmarked,mixError]
  rw [← nsmul_eq_mul,← card_univ,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have he := sum_le_sum (s:=univ) (fun σ _ => echo_length hx hu hy hm hs hr σ i)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Embeddings.card] at he
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add_right ((sub_le_self _ (hc i)).trans he) _) (hh i).1) ?_
  rw [← add_assoc,mul_add]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (hh i).2 (by positivity)) _

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
Constructing the ordered system on current and reserve inputs.
-/
noncomputable section
namespace OrderTriple.Reduction
open OrderTriple.Tensor OrderTriple.Polar OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical Matrix ComplexOrder ComplexConjugate
open Finset Filter NumberField Real Matrix InnerProductSpace Module
variable {J : Type} [Fintype J] [DecidableEq J] 
  {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ}
  {B : Matrix J J (𝓞 K)} {X : Tensor.RowData K J}
  {i j : J} {u w : J → ℝ} {d h t : ℝ} {r : J → ℕ}
open ComplexEmbedding
open Bridge OrderTriple.Placement OrderTriple.Placement.Terrace OrderTriple.Tree
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice OrderTriple.Sweep
variable {T : Layout} {α : Type} [LinearOrder α] [Fintype α] {v₀ : FinPlace K}
  {G : Mesh α} {Y : ℕ → Pattern T K α} {g₀ : Rate} {C₀ z : ℝ}
  {n ν : ℕ} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {Y₁ : Tensor.RowData K (J ⊕ J)}
variable {twins : α → Gal(K/ℚ) → ℕ → J ⊕ J → Prop}
    {a : α} {τ : Gal(K/ℚ)} {k : ℕ}

def bare (G : Mesh α) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1)) :=
  fun i => Terrace.wager G Y (sym i) / finrank ℚ K

omit [Fintype J] [DecidableEq J] [LinearOrder α] [Fintype α] in
lemma bare_pos (i : J) : 0 ≤ bare G Y sym i := by
  exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun j _ => (G.pos j).le) (by positivity)

omit [Fintype J] [DecidableEq J] [LinearOrder α] [Fintype α] in
lemma pair_setting (he : ∀ a, Y 0 a = ∅) (z : ℝ) :
    setting G Y (reserves J) (twoSymbols sym) z =
      Sum.elim (bare G Y sym) (fun _ => -z) := by
  have hz : Terrace.wager G Y (0:Fin (n+1)) = 0 := by simp [Terrace.wager,he,Mesh.width]
  funext i
  cases i <;> simp [setting,reserves,twoSymbols,hz,bare]

omit [Fintype J] [DecidableEq J] in
lemma reserves_le : ∀ j, reserves J j ≤ 1 := by
  rintro (i|i) <;> simp [reserves]

structure Paired (X : Tensor.RowData K J) (B : Matrix (J ⊕ J) (J ⊕ J) (𝓞 K)) (z : ℝ)
    (Y₁ : Tensor.RowData K (J ⊕ J)) : Prop where
  normal : Normal Y₁
  mat : Y₁.mat = B
  size : Y₁.size = Sum.elim X.size (fun _ => -z)
  depth : Y₁.depth = Sum.elim X.depth 0
  rank : Y₁.rank = tailRank X.rank

lemma paired_system [IsTotallyComplex K] {A : Matrix (J ⊕ J) (J ⊕ J) (𝓞 K)}
    (hb : IsUnit A) (hr : Function.Injective X.rank)
    (hu : ∀ i j, X.rank i ≤ X.rank j → X.depth j ≤ X.depth i)
    (hd : ∀ i, 0 ≤ X.depth i) (z : ℝ) :
    ∃ Y₁, Paired X A z Y₁ := by
  obtain ⟨Y₁,h₁,h₂,h₃,h₄,h₅⟩ := obtain_system hb (tail_inj hr) (tail_decreasing hu hd)
    (Sum.elim X.size fun _ => -z)
  exact ⟨Y₁,h₁,h₂,h₃,h₄,h₅⟩

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform depth, rank, and height checks for all forward and mixed letters.
-/
noncomputable section
namespace OrderTriple.Reduction
open OrderTriple.Tensor OrderTriple.Polar OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical Matrix ComplexOrder ComplexConjugate
open Finset Filter NumberField Real Matrix InnerProductSpace Module
variable {J : Type} [Fintype J] [DecidableEq J] 
  {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ}
  {B : Matrix J J (𝓞 K)} {X : Tensor.RowData K J}
  {i j : J} {u w : J → ℝ} {d h t : ℝ} {r : J → ℕ}
open ComplexEmbedding
open Bridge OrderTriple.Placement OrderTriple.Placement.Terrace OrderTriple.Tree
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice OrderTriple.Sweep
variable {T : Layout} {α : Type} [LinearOrder α] [Fintype α] {v₀ : FinPlace K}
  {G : Mesh α} {Y : ℕ → Pattern T K α} {g₀ : Rate} {C₀ z : ℝ}
  {n ν : ℕ} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {Y₁ : Tensor.RowData K (J ⊕ J)}
variable {twins : α → Gal(K/ℚ) → ℕ → J ⊕ J → Prop}
    {a : α} {τ : Gal(K/ℚ)} {k : ℕ}

structure Screened (G : Mesh α) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    (X : Tensor.RowData K J) (d h : ℝ) : Prop where
  normal : Normal X
  inj : Function.Injective X.rank
  order (i j : J) : X.rank i ≤ X.rank j → X.depth j ≤ X.depth i
  cap (i : J) : X.depth i ∈ Set.Icc 0 h
  small : Capped d X.mat
  size : X.size = bare G Y sym
  bound (i : J) : |X.size i| ≤ d

variable {A : Matrix (J ⊕ J) (J ⊕ J) (𝓞 K)}

omit [LinearOrder α] [Fintype α] in
lemma Screened.checked (hx : Screened G Y sym X d h) (hy : Paired X A z Y₁)
    (he : ∀ a, Y 0 a = ∅) (hp : 0 ≤ h) (hc : |z| ≤ d) :
    Function.Injective Y₁.rank ∧
    (∀ i j, Y₁.rank i ≤ Y₁.rank j → Y₁.depth j ≤ Y₁.depth i) ∧
    (∀ i, Y₁.depth i ∈ Set.Icc 0 h) ∧
    (∀ i, Y₁.size i = setting G Y (reserves J) (twoSymbols sym) z i) ∧
    ∀ i, |Y₁.size i| ≤ d := by
  rw [hy.rank,hy.depth,hy.size,pair_setting he]
  refine ⟨tail_inj hx.inj,tail_decreasing hx.order (fun i => (hx.cap i).1),
    tail_cap hx.cap hp,by rw [hx.size]; simp,?_⟩
  rintro (i|i)
  · exact hx.bound i
  simpa using hc

lemma Screened.mixed_entry (hx : Screened G Y sym X d h) (hy : Paired X (echo X.mat) z Y₁)
    (he : ∀ a, Y 0 a = ∅) (hp : 0 ≤ h) (hc : |z| ≤ d) (hh : h ≤ g₀.r 1)
    (hl : ceiling K (J ⊕ J) d ≤ C₀) (ht : pivotLimit (J ⊕ J) d < 2*Width.start v₀) :
    ∃ twins, Entry G Y v₀ (reserves J) g₀ C₀ z (twoSymbols sym) twins Y₁ := by
  obtain ⟨hr,hu,hd,hz,hb⟩ := hx.checked hy he hp hc
  have hn := (abs_nonneg z).trans hc
  exact ranked_entry hy.normal hr hu hn (by rw [hy.mat]; exact (pair_caps hx.small hn).2)
    hb hz (fun i => ⟨(hd i).1,(hd i).2.trans hh⟩) hl ht

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
Actual changes in price for the two tests over their respective basal readings.
-/
noncomputable section
namespace OrderTriple.Reduction
open OrderTriple.Tensor OrderTriple.Polar OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical Matrix ComplexOrder ComplexConjugate
open Finset Filter NumberField Real Matrix InnerProductSpace Module
variable {J : Type} [Fintype J] [DecidableEq J] 
  {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ}
  {B : Matrix J J (𝓞 K)} {X : Tensor.RowData K J}
  {i j : J} {u w : J → ℝ} {d h t : ℝ} {r : J → ℕ}
open ComplexEmbedding
open Bridge OrderTriple.Placement OrderTriple.Placement.Terrace OrderTriple.Tree
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice OrderTriple.Sweep
variable {T : Layout} {α : Type} [LinearOrder α] [Fintype α] {v₀ : FinPlace K}
  {G : Mesh α} {Y : ℕ → Pattern T K α} {g₀ : Rate} {C₀ z : ℝ}
  {n ν : ℕ} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {Y₁ : Tensor.RowData K (J ⊕ J)}
open OrderTriple.Hall Slips
variable {A : Type} [Fintype A] {I : Sector} {q m l : ℕ} {a : A → ℝ}
  {P Q : A × J → Panel K q I} {M : Matrix A A (𝓞 K)} {C : PriceSystem K}
  {X₀ : History K (Pick ν n) A} {O : Office K (Pick ν n) q I} {i₀ : Fin ν}
variable {twins : α → Gal(K/ℚ) → ℕ → J ⊕ J → Prop}
    {a : α} {τ : Gal(K/ℚ)} {k : ℕ}
variable {B' : Matrix (J ⊕ J) (J ⊕ J) (𝓞 K)}

def current (O : Office K (Pick ν n) q I) (X₀ : History K (Pick ν n) A) (l : ℕ)
    (i₀ : Fin ν) (sym : J → Fin (n+1)) :=
  O.sectionAt X₀ l 0 (symbols i₀ sym)

def spare (O : Office K (Pick ν n) q I) (X₀ : History K (Pick ν n) A) (l : ℕ)
    (i₀ : Fin ν) (J : Type) [Fintype J] [DecidableEq J] :=
  O.sectionAt X₀ l (fun _ : J => 1) (nullSym i₀)

def pureCost (O : Office K (Pick ν n) q I) (X₀ : History K (Pick ν n) A) (l : ℕ)
    (i₀ : Fin ν) (sym : J → Fin (n+1)) (m : ℕ) (B : Matrix J J (𝓞 K)) (u : J → ℝ) :=
  changeBy O.C (current O X₀ l i₀ sym) X₀.mat B m O.top (Tensor.raised O.floor X₀.depth) u

def mixedCost (O : Office K (Pick ν n) q I) (X₀ : History K (Pick ν n) A) (l : ℕ)
    (i₀ : Fin ν) (sym : J → Fin (n+1)) (m : ℕ) (B : Matrix J J (𝓞 K)) (u : J → ℝ) :=
  changeBy O.C (Bridge.join (current O X₀ l i₀ sym) (spare O X₀ l i₀ J))
    X₀.mat (echo B) m O.top (Tensor.raised O.floor X₀.depth) (Sum.elim u 0)

omit [Fintype A] in
lemma joined :
    O.sectionAt X₀ l (reserves J) (symbols i₀ (twoSymbols sym)) =
    Bridge.join (current O X₀ l i₀ sym) (spare O X₀ l i₀ J) := by
  funext a; rcases a with ⟨a,j|j⟩ <;> rfl

omit [LinearOrder α] in
lemma pure_invoice (pr : Profiles) (hm : Y₁.mat = forwards B)
    (hd : Y₁.depth = Sum.elim u 0) :
    O.increase X₀ l m (reserves J) (offer G Y i₀ (twoSymbols sym) twins Y₁) =
      pureCost O X₀ l i₀ sym m B u := by
  rw [Office.invoice]
  change changeBy O.C (O.sectionAt X₀ l (reserves J) (symbols i₀ (twoSymbols sym)))
    X₀.mat Y₁.mat m O.top (Tensor.raised O.floor X₀.depth) Y₁.depth = _
  rw [joined,hm,hd,pad_change pr]
  rfl

omit [LinearOrder α] in
lemma mixed_invoice (hm : Y₁.mat = echo B) (hd : Y₁.depth = Sum.elim u 0) :
    O.increase X₀ l m (reserves J) (offer G Y i₀ (twoSymbols sym) twins Y₁) =
      mixedCost O X₀ l i₀ sym m B u := by
  rw [Office.invoice]
  change changeBy O.C (O.sectionAt X₀ l (reserves J) (symbols i₀ (twoSymbols sym)))
    X₀.mat Y₁.mat m O.top (Tensor.raised O.floor X₀.depth) Y₁.depth = _
  rw [joined,hm,hd]
  rfl

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
Priming properties needed independently of the selection alphabet.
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

def Office.meanWidth (O : Office K S q I) (X : History K S J) :=
  𝔼 i, O.raw (X.count i)

structure Primed (O : Office K S q I) (X : History K S J) (l N : ℕ) (H : ℝ) : Prop where
  level : l < N
  counts (j : J) : X.count j < N
  unit : IsUnit X.mat
  floor : 0 < O.floor
  height (j : J) : O.floor ≤ raised O.floor X.depth j ∧ raised O.floor X.depth j + H ≤ O.top
  width (m : ℕ) : O.total m X = finrank ℚ K*(O.meanWidth X - log m)

omit [NeZero q] in
lemma primed (hx : Carries P O g B l k X Y L)
    (hn : l+1+k = N) (ht : SwingRoom O H (N*g.r 1) d ε) : Primed O X l N H := by
  refine ⟨by omega,fun j => by have := hx.counts j; omega,
    hx.mat ▸ hx.valid.unit,ht.floor,fun j => ?_,fun m => ?_⟩
  · have hh : X.depth j ≤ N*g.r 1 := (hx.height j).2.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show l ≤ N by omega)) (g.r_pos _).le)
    exact ⟨le_add_of_nonneg_right (hx.height j).1,by rw [raised]; linarith only [hh,ht.top,ht.height]⟩
  rw [Office.total,hx.average]
  simp only [Office.meanWidth,Office.net,Office.raw,Office.penalty,Nat.cast_zero,zero_mul,sub_zero,
    expect_sub_distrib,Fintype.expect_const,expect_neg_distrib,← mul_expect,← expect_mul]
  ring

omit [NeZero q] [Nonempty J] in
lemma Primed.top (h : Primed O X l N H) (hh : 0 ≤ H) (j : J) :
    0 ≤ O.top := h.floor.le.trans ((h.height j).1.trans
      ((le_add_of_nonneg_right hh).trans (h.height j).2))

end OrderTriple.Tensor
end
