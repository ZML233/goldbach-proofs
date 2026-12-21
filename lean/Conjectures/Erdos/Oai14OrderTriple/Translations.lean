import Conjectures.Erdos.Oai14OrderTriple.Accounts4
import Conjectures.Erdos.Oai14OrderTriple.Residual2
import Conjectures.Erdos.Oai14OrderTriple.Translations2

/-
SPDX-License-Identifier: Apache-2.0
The global archimedean quota as an integrated monomial log price.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : Endowment K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : Tariff E G rank)
variable [IsGalois ℚ K]
omit [LinearOrder H] in
lemma log_quota (he : Depicts (tile G a.origin) a.base E.cover)
    (hs : Function.Surjective a.residue) :
    widthSum (tile G a.origin)
      (fun u τ => ∑ i : BlockIndex rank, (a.orders u τ i:ℝ)*logsize (heightRow E.z) i.snd) =
      quota a := by
  simp only [widthSum,orders_log,sum_add_distrib,mul_add,Press.quota,add_comm (tracePrice a)]
  congr 1
  · have ht := depicts_mass he (tile_apart' G a.origin)
    rw [← ht,mainSize,weightR,Layers.R,sum_mul, mul_sum]
    simp only [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
    exact sum_congr rfl fun _ _ => by ring
  have hh (u : α) :
      ∑ τ, ∑ h, central G a h u τ * totalLog (rank h) =
        ∑ h, (∑ τ, central G a h u τ) * totalLog (rank h) := by
    rw [sum_comm]
    simp only [sum_mul]
  simp only [hh,mul_sum,← mul_assoc]
  rw [sum_comm,tracePrice,mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [← sum_mul,← mul_assoc,← central_mass G a hs h]
  simp only [Torus.mass,mul_sum]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Every enlargement satisfies the required global bound, with zero additive slack.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : Endowment K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : Tariff E G rank)
variable (F : ∀ h, BlockForm E.z (rank h))
   (L : ∀ u τ, Lift K (a.orders u τ) (Graph.counts Y sym u τ))
   (ha : ∀ u τ, FacesAt F τ (L u τ) C)
variable [IsGalois ℚ K]
lemma assembly_price (he : Depicts (tile G a.origin) a.base E.cover)
    (hs : Function.Surjective a.residue)
    {size : Channel J rank → ℝ} {A : ℝ} (e : Enlargement (rawForm F C) size A) :
    totalPrice (assembly Y sym a F L ha) e G a.origin ≤ Press.quota a := by
  rw [← log_quota a he hs]
  refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun τ _ => ?_) (Band.width_pos _).le
  exact chart_price F (orders_rising a u τ) (L u τ) (ha u τ) e _ (fun _ => layers_le)

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Single global bound for a balanced program with controlled change of coordinates.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : Endowment K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : Tariff E G rank)
variable (F : ∀ h, BlockForm E.z (rank h))
   (L : ∀ u τ, Lift K (a.orders u τ) (Graph.counts Y sym u τ))
   (ha : ∀ u τ, FacesAt F τ (L u τ) C)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K] [IsTotallyComplex K] [Nonempty J] [Nonempty α]
    {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
    {D : ℝ} {r : FinPlace K → ℝ}
include ha in
lemma use_chart (he : Depicts (tile G a.origin) a.base E.cover)
    (hs : Function.Surjective a.residue) (hem : ∀ k, Y 0 k = ∅)
    (hb : BalancedRows (fun j => Y (sym j).val))
    (hc : (Fintype.card J:ℝ) ≤ exp D) (hd : 0 ≤ D)
    (hC : Hinge C D)
    (hpay : ∀ v, Accept E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport) :
    ∃ V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin),
    ∀ᶠ Q in atTop, 2 * mainSize K rank * pressure E r ≤
      totalCost (tile G a.origin) (augmented V ground hζ Q)
        (fun j => Y (sym j).val) rank (central G a) +
      (8*D+10) * room E (tile G a.origin) (fun j => Y (sym j).val) rank := by
  have heq := Fintype.card_congr (L (Classical.arbitrary α) 1).tag
  have hbc : (Fintype.card (BlockIndex rank):ℝ) ≤ exp D := heq.symm ▸ hc
  have hcc : (Fintype.card (Channel J rank):ℝ) ≤ exp (D+1) := by
    rw [Fintype.card_sum,heq,Nat.cast_add,exp_add]
    have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (exp_pos D).le
    linarith
  obtain ⟨V,hV⟩ := compare_all G Y sym hζ a (assembly Y sym a F L ha) he hs hem hb hcc
    (stable_form F hbc hC) (by positivity) (by positivity) hpay hfin
    (B:=0) (fun e => by rw [add_zero]; exact assembly_price Y sym a F L ha he hs e)
  refine ⟨V,?_⟩
  filter_upwards [hV] with Q hh using hh.trans_eq (by ring)

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Apply the global bound to a single ordered step on the full mesh.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : Endowment K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : Tariff E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K] [IsTotallyComplex K] [Nonempty J] [Nonempty α]
    {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
    {D : ℝ} {r : FinPlace K → ℝ} {s : H → ℤ}
    (F : ∀ h, BlockForm E.z (rank h)) (X : J → Pattern T K α)
lemma use_step (he : Depicts (tile G a.origin) a.base E.cover)
    (hs : Function.Surjective a.residue) (hb : BalancedRows X)
    (hc : (Fintype.card J:ℝ) ≤ exp D) (hd : 0 ≤ D)
    (S : Step (fromPatterns X) (fullModel F a.orders) (gradeBy rank s) D)
    (hord : Monotone s)
    (hpay : ∀ v, Accept E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport) :
    ∃ V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin),
    ∀ᶠ Q in atTop, 2 * mainSize K rank * pressure E r ≤
      totalCost (tile G a.origin) (augmented V ground hζ Q) X rank (central G a) +
      (8*D+10) * room E (tile G a.origin) X rank := by
  have hp : fromPatterns X = Space.plain K
      (fun ω : α × Gal(K/ℚ) => Graph.counts (catalogue X) identifier ω.1 ω.2) :=
    congrArg (Space.plain K) (funext fun ω => funext fun i => (tally_counts X ω i).symm)
  rw [hp] at S
  let L := fun u τ => S.link (u,τ)
  have ha : ∀ u τ, FacesAt F τ (L u τ) S.coord := by
    intro u τ i j hij
    have h := S.lead (u,τ) i j (hord hij)
    simp only [Space.plain,Matrix.mul_one] at h
    exact h
  have hh : (fun j : J => catalogue X (identifier j).val) = X := funext (catalogue_get X)
  have h := use_chart (catalogue X) identifier a F L ha hζ he hs (fun _ => rfl)
    (by rw [hh]; exact hb) hc hd S.tame hpay hfin
  rwa [hh] at h

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Tariff for the final family, with residue orientation chosen to match the carry profiles.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : Endowment K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : Tariff E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K] 
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : Depicts (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)
def takeTariff (hζ : IsPrimitiveRoot ζ M) (n : ℕ) (he : Depicts (tile G u) v E.cover)
    (d : α → ℕ) (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) :
    Tariff E G (mixed n : Parts K I → ℕ) where
  origin := u
  base := v
  enough := (depicts_mass he (tile_apart' G u)).ge
  m := M
  nz := inferInstance
  residue := project hζ
  law := Quadratic.frob_residues hζ
  offset j q := extras d o j q⁻¹

omit [Fintype I] [DecidableEq I] in
lemma tariff_orders (n : ℕ) :
    (takeTariff hζ n he d o).orders = prescribed (Torus.shade hζ) v d o n := by
  ext a σ i
  rfl

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
The global inequality for a verified step into the shifted mixed family.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : Endowment K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : Tariff E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K] 
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : Depicts (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)
variable [IsTotallyComplex K] [Nonempty J] [Nonempty α]
   {D : ℝ} {r : FinPlace K → ℝ}
   (R : Reference E.z n) (hc : (Fintype.card (N n):ℝ) ≤ exp (w-4))
   (X : J → Pattern T K α)
lemma use_mixed (hb : BalancedRows X) (hx : (Fintype.card J:ℝ) ≤ exp D) (hd : 0 ≤ D)
    (S : Step (fromPatterns X) ((shiftedFamily (mainFamily R hc v d)).plus
        (finalRows (Torus.shade hζ) o)) (label _ (whole st)) D)
    (hpay : ∀ v, Accept E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport) :
    ∃ V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G u),
    ∀ᶠ Q in atTop, 2 * mainSize K (mixed n : Parts K I → ℕ) * pressure E r ≤
      totalCost (tile G u) (augmented V ground hζ Q) X (mixed n)
        (central G (takeTariff hζ n he d o)) +
      (8*D+10) * room E (tile G u) X (mixed n : Parts K I → ℕ) := by
  let s : Parts K I → ℤ := collapse (whole st)
  obtain ⟨ord,ho⟩ := order_refines s
  let _ : DecidableEq (Parts K I) := ord.toDecidableEq
  let B := formsAt I R hc
  let a := takeTariff hζ n he d o
  let U : Step (fromPatterns X) (fullModel B a.orders) (gradeBy _ s) D := by
    rw [show a.orders = _ from tariff_orders hζ he o n]
    apply S.pull (Same.refl _) (togetherFinal (Torus.shade hζ) R hc v d o)
    intro i j hij
    change label _ (whole st) (flattenMixed n i) ≤ label _ (whole st) (flattenMixed n j)
    rw [collapse_order,collapse_order]
    exact hij
  exact use_step a hζ B X he (project_onto hζ) hb hx hd U ho hpay hfin

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
The symmetric outputs contribute one common mean profile. Degree zero contributes only its residue.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : Endowment K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : Tariff E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K] 
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : Depicts (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)
def midpoint (n : ℕ) (v d : α → ℕ) : Profile K α :=
  fun i _ => (n:ℝ)/2 * v i + d i

def terminalProfile (hζ : IsPrimitiveRoot ζ M) (r : Gal(K/ℚ) → UnitsM M → α → ℕ)
    (g : Gal(K/ℚ)) : Profile K α := fun i τ => r g (Torus.shade hζ τ) i

def residualCost (f : α → Band) (hζ : IsPrimitiveRoot ζ M)
    (W : Profile K α → Profile K α → ℝ) (r : Gal(K/ℚ) → UnitsM M → α → ℕ) :=
  ∑ g, blockCost f W (terminalProfile hζ r g)

omit [DecidableEq I] in
lemma active_cost (n : ℕ) (W : Profile K α → Profile K α → ℝ) :
    (∑ j : Parts K I, (mixed n j+1:ℝ)*blockCost (tile G u) W
        (central G (takeTariff hζ n he d o) j)) =
      Fintype.card Gal(K/ℚ) * ((n+1:ℝ) * blockCost (tile G u) W (midpoint n v d)) +
      ∑ i, residualCost (tile G u) hζ W (o i) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sigma]
  congr 1
  · rw [← nsmul_eq_mul,← card_univ,← sum_const]
    exact sum_congr rfl fun _ _ => rfl
  refine sum_congr rfl fun i _ => sum_congr rfl fun g _ => ?_
  have h : central G (takeTariff hζ n he d o) (.inr ⟨i,g⟩) =
      terminalProfile hζ (o i) g := by
    funext a τ
    change (↑(0:ℕ):ℝ)/2 * v a + _ = _
    rw [Nat.cast_zero,zero_div,zero_mul,zero_add]
    rfl
  rw [h,show mixed n (Sum.inr (⟨i,g⟩ : Σ _ : I, Gal(K/ℚ)) : Parts K I) = 0 from rfl]
  simp

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Local packet and terminal obligations tested uniformly over all sufficiently large prime cuts.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : Endowment K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : Tariff E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K] 
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : Depicts (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)
variable [IsTotallyComplex K] {f : α → Band} {B H₀ p c D : ℝ}
def packetBill (f : α → Band) (W : Profile K α → Profile K α → ℝ)
    (X : Pattern T K α) := ∑ g : Gal(K/ℚ), packetCost f W (shiftPattern X g)

def feasibleInput (f : α → Band) (hζ : IsPrimitiveRoot ζ M) (B c : ℝ) (X : Pattern T K α) :=
  (∀ g, Torus.mass f (packet (shiftPattern X g)) ≤ B) ∧
  ∀ V : ∀ v : FinPlace K, Mosaic v.resPrime f, ∀ᶠ Q in atTop,
    packetBill f (augmented V ground hζ Q) X ≤ Fintype.card Gal(K/ℚ)*c

def onMenu (f : α → Band) (hζ : IsPrimitiveRoot ζ M) (T : Layout) (B : ℝ)
    (x : α × Gal(K/ℚ) → ℕ) (c : ℝ) :=
  ∃ X : Pattern T K α, tallyAt X = x ∧ feasibleInput f hζ B c X

def feasibleOutput (f : α → Band) (hζ : IsPrimitiveRoot ζ M)
    (c : ℝ) (r : Gal(K/ℚ) → UnitsM M → α → ℕ) :=
  ∀ V : ∀ v : FinPlace K, Mosaic v.resPrime f, ∀ᶠ Q in atTop,
    residualCost f hζ (augmented V ground hζ Q) r ≤ Fintype.card Gal(K/ℚ)*c

def mayExit (f : α → Band) (hζ : IsPrimitiveRoot ζ M) (H₀ : ℝ)
    (x : α × Gal(K/ℚ) → ℕ) (c : ℝ) :=
  ∃ L : Terminal (Torus.shade hζ) x H₀, feasibleOutput f hζ c L.value

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Sum individual terminal and packet price estimates over both finite decks.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : Endowment K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : Tariff E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K] 
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : Depicts (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)
variable [IsTotallyComplex K] {f : α → Band} {B H₀ p c D : ℝ}
variable {ι₀ ρ : (α × Gal(K/ℚ) → ℕ) → ℝ → Prop} 
    (P : Deck ι₀) (R₀ : Deck ρ) (X : P.I → Pattern T K α)
    (L : ∀ i, Terminal (Torus.shade hζ) (R₀.ord i) H₀)
    (hx : ∀ i, feasibleInput f hζ B (P.fee i) (X i))
    (hl : ∀ i, feasibleOutput f hζ (R₀.fee i) (L i).value)
omit [LinearOrder α] [IsTotallyComplex K] in
include hx in
lemma all_packets (V : ∀ v : FinPlace K, Mosaic v.resPrime f) :
    ∀ᶠ Q in atTop, (∑ j, packetCost f (augmented V ground hζ Q) (inputsOf P X j)) ≤
      Fintype.card Gal(K/ℚ) * P.total := by
  filter_upwards [eventually_all.mpr fun i => (hx i).2 V] with Q hQ
  rw [Fintype.sum_sigma,Deck.total,mul_sum]
  exact sum_le_sum fun i _ => hQ i

omit [LinearOrder α] [IsTotallyComplex K] in
include hl in
lemma all_outputs (V : ∀ v : FinPlace K, Mosaic v.resPrime f) :
    ∀ᶠ Q in atTop,
      ∑ i, residualCost f hζ (augmented V ground hζ Q) (L i).value ≤
      Fintype.card Gal(K/ℚ) * R₀.total := by
  filter_upwards [eventually_all.mpr fun i => hl i V] with Q hQ
  rw [Deck.total,mul_sum]
  exact sum_le_sum fun i _ => hQ i

omit [LinearOrder α] [IsTotallyComplex K] in
include hx in
omit [DecidableEq I] in
lemma room_bound (E : Endowment K) (n : ℕ) (hB : 0 ≤ B) (hp : P.count ≤ p) :
    room E f (inputsOf P X) (mixed n : Parts K I → ℕ) ≤
      Fintype.card Gal(K/ℚ)*(p*B+exposure E*((n+1:ℝ)*n)) := by
  rw [Torus.room,scaled_span,mul_add,mul_left_comm (Fintype.card Gal(K/ℚ):ℝ) (exposure E)]
  apply add_le_add_left
  apply (sum_le_sum (g:=fun _ => B) fun j _ => (hx j.fst).1 j.snd).trans
  rw [sum_const,card_univ,nsmul_eq_mul,card_copies,mul_assoc]
  gcongr

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Global comparison for a realized program, with the two catalogues as the only local hypotheses.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : Endowment K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : Tariff E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K] 
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : Depicts (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)
variable [IsTotallyComplex K] {f : α → Band} {B H₀ p c D : ℝ}
variable [Nonempty α] 
   {r : FinPlace K → ℝ} {g₀ : ℝ}
   (R : Reference E.z n) (hc : (Fintype.card (N n):ℝ) ≤ exp (w-4))
   (A : Program (onMenu (tile G u) hζ T B) (mayExit (tile G u) hζ H₀)
     (empty K (α × Gal(K/ℚ))) (mainFamily R hc v d) p c D)
include A he in
lemma price_program (hg : 0 ≤ g₀) (hw : (Fintype.card Gal(K/ℚ):ℝ) ≤ exp g₀)
    (hB : 0 ≤ B) (hH : 0 ≤ H₀)
    (hpay : ∀ v, Accept E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport) :
    ∃ V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G u),
    ∀ᶠ Q in atTop, 2 * (finrank ℚ K * Sym.index n) * pressure E r ≤
      c + (n+1:ℝ)*blockCost (tile G u) (augmented V ground hζ Q) (midpoint n v d) +
      (8*(D+H₀+(D+g₀))+10) * (p*B+exposure E*((n+1:ℝ)*n)) := by
  choose X hX hx using A.P.valid
  choose L hl using A.R.valid
  let _ : Nonempty (Copies A.P) := A.hasPackets
  let o' := fun i => (L i).value
  let t' := fine A.stamp (fun i => (L i).stamp)
  let Y := inputsOf A.P X
  let U : Step (fromPatterns Y) ((shiftedFamily (mainFamily R hc v d)).plus
      (finalRows (Torus.shade hζ) o')) (label _ (whole t')) (D+H₀+(D+g₀)) :=
    (A.finished L hH hw).pull (matchInputs A.P X hX) (Same.refl _) (fun _ _ h => h)
  have hd : 0 ≤ D := zero_le_one.trans A.pos
  have hu := (A.inputBound hw).trans (exp_le_exp.mpr (by linarith : D+g₀ ≤ D+H₀+(D+g₀)))
  obtain ⟨V,hV⟩ := use_mixed hζ he o' t' R hc Y (input_balanced _ _) hu
    (by positivity) U hpay hfin
  refine ⟨V,?_⟩
  filter_upwards [hV,all_packets hζ A.P X hx V,all_outputs hζ A.R L hl V] with Q h₁ h₂ h₃
  rw [scaled_size,totalCost,active_cost] at h₁
  exact cancel_copies h₁ h₂ h₃ A.cost
    (room_bound (I:=A.R.I) hζ A.P X hx E n hB A.amount)
    (by positivity) (by positivity)

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Sorting preserves every relevant pair of archimedean moments exactly.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : Endowment K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : Tariff E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K] 
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : Depicts (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)
variable  {f : α → Band} {B H₀ p c D : ℝ}
variable {σ₀ : Gal(K/ℚ)} (x : UnitsM M)
variable (P : RareProfile α hζ σ₀)
omit [Fintype α] [LinearOrder α]
lemma matched_pairs (hM : 2 < M) :
    samePairs (fun g => movedBy g (asRow (P.source hζ)))
      (terminalProfile hζ (P.resolved hζ)) := by
  intro φ σ ρ hh i j
  have h : σ₀*σ⁻¹ = σ₀*ρ⁻¹ ∨
      Torus.shade hζ (σ₀*σ⁻¹) ≠ Torus.shade hζ (σ₀*ρ⁻¹) := by
    rcases hh with rfl|rfl
    · exact Or.inl rfl
    right
    intro he
    have ht := (shade_criterion hζ _ σ₀ σ).mp he
    have ht' := (shade_criterion hζ _ σ₀ (twin φ σ)).mp rfl
    exact opposite_labels hζ hM φ σ (mul_left_cancel (ht'.trans ht.symm))
  obtain ⟨e,he,ha,hb⟩ := two_centers hζ _ _ h
  refine Fintype.sum_equiv e _ _ fun g => ?_
  simp only [movedBy,asRow,terminalProfile,matched_value hζ P he σ ha,matched_value hζ P he ρ hb]

variable [Fintype α]
lemma preserve_real (hM : 2 < M) :
    ∑ g, realForm f (terminalProfile hζ (P.resolved hζ) g)
      (terminalProfile hζ (P.resolved hζ) g) =
      Fintype.card Gal(K/ℚ) * realCost f (P.source hζ) := by
  rw [← real_sum_eq (matched_pairs hζ P hM)]
  simp only [move_real,sum_const,card_univ,nsmul_eq_mul,realCost]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Bound the translated terminal charge by the common augmented energy less the original real price.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : Endowment K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : Tariff E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K] 
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : Depicts (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)
variable  {f : α → Band} {B H₀ p c D : ℝ}
variable {σ₀ : Gal(K/ℚ)} (x : UnitsM M)
variable (P : RareProfile α hζ σ₀)
omit [LinearOrder α]
def cheap (f : α → Band) (hζ : IsPrimitiveRoot ζ M) (a : Profile K α) (c : ℝ) :=
  ∀ V : ∀ v : FinPlace K, Mosaic v.resPrime f,
    ∀ᶠ Q in atTop, augmented V ground hζ Q a a ≤ c

lemma exit_by_energy (hM : 2 < M)
    (hc : ∀ g, cheap f hζ (terminalProfile hζ (P.resolved hζ) g) c) :
    mayExit f hζ (sortSize K) (P.source hζ) (-realCost f (P.source hζ)+c) := by
  refine ⟨P.exit hζ,fun V => ?_⟩
  filter_upwards [eventually_all.mpr fun g => hc g V] with Q h
  change residualCost f hζ (augmented V ground hζ Q) (P.resolved hζ) ≤ _
  unfold residualCost blockCost
  rw [sum_sub_distrib,preserve_real hζ P hM]
  have hh := sum_le_sum (s:=univ) fun g _ => h g
  rw [sum_const,card_univ,nsmul_eq_mul] at hh
  linear_combination hh

end OrderTriple.Exchange
end
