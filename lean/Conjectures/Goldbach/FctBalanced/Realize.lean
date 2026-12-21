import Conjectures.Goldbach.FctBalanced.Convert
import Conjectures.Goldbach.FctBalanced.Precision

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.Erdos.Oai14OrderTriple (OpenAI NumberTheory).
The short square profile has multiplicity two on [1,2) and one on [2,3).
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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGP z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentGP K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffGP E G rank)
variable [IsGalois ℚ K]
omit [LinearOrder H] in
lemma log_quotaGP (he : DepictsGP (tile G a.origin) a.base E.cover)
    (hs : Function.Surjective a.residueGP) :
    widthSum (tile G a.origin)
      (fun u τ => ∑ i : BlockIndex rank, (a.orders u τ i:ℝ)*logsize (heightRowGP E.z) i.snd) =
      quotaGP a := by
  simp only [widthSum,orders_logGP,sum_add_distrib,mul_add,Press.quotaGP,add_comm (tracePriceGP a)]
  congr 1
  · have ht := depicts_massGP he (tile_apart' G a.origin)
    rw [← ht,mainSize,weightR,Layers.R,sum_mul, mul_sum]
    simp only [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
    exact sum_congr rfl fun _ _ => by ring
  have hh (u : α) :
      ∑ τ, ∑ h, centralGP G a h u τ * totalLog (rank h) =
        ∑ h, (∑ τ, centralGP G a h u τ) * totalLog (rank h) := by
    rw [sum_comm]
    simp only [sum_mul]
  simp only [hh,mul_sum,← mul_assoc]
  rw [sum_comm,tracePriceGP,mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [← sum_mul,← mul_assoc,← central_massGP G a hs h]
  simp only [Torus.mass,mul_sum]

end OrderTriple.Exchange
end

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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGP z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentGP K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffGP E G rank)
variable (F : ∀ h, BlockFormGP E.z (rank h))
   (L : ∀ u τ, Lift K (a.orders u τ) (Graph.counts Y sym u τ))
   (ha : ∀ u τ, FacesAtGP F τ (L u τ) C)
variable [IsGalois ℚ K]
lemma assembly_priceGP (he : DepictsGP (tile G a.origin) a.base E.cover)
    (hs : Function.Surjective a.residueGP)
    {size : Channel J rank → ℝ} {A : ℝ} (e : Enlargement (rawFormGP F C) size A) :
    totalPrice (assemblyGP Y sym a F L ha) e G a.origin ≤ Press.quotaGP a := by
  rw [← log_quotaGP a he hs]
  refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun τ _ => ?_) (Band.width_pos _).le
  exact chart_priceGP F (orders_risingGP a u τ) (L u τ) (ha u τ) e _ (fun _ => layers_le)

end OrderTriple.Exchange
end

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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGP z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentGP K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffGP E G rank)
variable (F : ∀ h, BlockFormGP E.z (rank h))
   (L : ∀ u τ, Lift K (a.orders u τ) (Graph.counts Y sym u τ))
   (ha : ∀ u τ, FacesAtGP F τ (L u τ) C)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K] [IsTotallyComplex K] [Nonempty J] [Nonempty α]
    {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
    {D : ℝ} {r : FinPlace K → ℝ}
include ha in
lemma use_chartGP (he : DepictsGP (tile G a.origin) a.base E.cover)
    (hs : Function.Surjective a.residueGP) (hem : ∀ k, Y 0 k = ∅)
    (hb : BalancedRows (fun j => Y (sym j).val))
    (hc : (Fintype.card J:ℝ) ≤ exp D) (hd : 0 ≤ D)
    (hC : Hinge C D)
    (hpay : ∀ v, AcceptGP E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport) :
    ∃ V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin),
    ∀ᶠ Q in atTop, 2 * mainSize K rank * pressureGP E r ≤
      totalCost (tile G a.origin) (augmented V ground hζ Q)
        (fun j => Y (sym j).val) rank (centralGP G a) +
      (8*D+10) * roomGP E (tile G a.origin) (fun j => Y (sym j).val) rank := by
  have heq := Fintype.card_congr (L (Classical.arbitrary α) 1).tag
  have hbc : (Fintype.card (BlockIndex rank):ℝ) ≤ exp D := heq.symm ▸ hc
  have hcc : (Fintype.card (Channel J rank):ℝ) ≤ exp (D+1) := by
    rw [Fintype.card_sum,heq,Nat.cast_add,exp_add]
    have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (exp_pos D).le
    linarith
  obtain ⟨V,hV⟩ := compare_allGP G Y sym hζ a (assemblyGP Y sym a F L ha) he hs hem hb hcc
    (stable_formGP F hbc hC) (by positivity) (by positivity) hpay hfin
    (B:=0) (fun e => by rw [add_zero]; exact assembly_priceGP Y sym a F L ha he hs e)
  refine ⟨V,?_⟩
  filter_upwards [hV] with Q hh using hh.trans_eq (by ring)

end OrderTriple.Exchange
end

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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGP z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentGP K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffGP E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K] [IsTotallyComplex K] [Nonempty J] [Nonempty α]
    {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
    {D : ℝ} {r : FinPlace K → ℝ} {s : H → ℤ}
    (F : ∀ h, BlockFormGP E.z (rank h)) (X : J → Pattern T K α)
lemma use_stepGP (he : DepictsGP (tile G a.origin) a.base E.cover)
    (hs : Function.Surjective a.residueGP) (hb : BalancedRows X)
    (hc : (Fintype.card J:ℝ) ≤ exp D) (hd : 0 ≤ D)
    (S : Step (fromPatterns X) (fullModelGP F a.orders) (gradeBy rank s) D)
    (hord : Monotone s)
    (hpay : ∀ v, AcceptGP E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport) :
    ∃ V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin),
    ∀ᶠ Q in atTop, 2 * mainSize K rank * pressureGP E r ≤
      totalCost (tile G a.origin) (augmented V ground hζ Q) X rank (centralGP G a) +
      (8*D+10) * roomGP E (tile G a.origin) X rank := by
  have hp : fromPatterns X = Space.plain K
      (fun ω : α × Gal(K/ℚ) => Graph.counts (catalogue X) identifier ω.1 ω.2) :=
    congrArg (Space.plain K) (funext fun ω => funext fun i => (tally_counts X ω i).symm)
  rw [hp] at S
  let L := fun u τ => S.link (u,τ)
  have ha : ∀ u τ, FacesAtGP F τ (L u τ) S.coord := by
    intro u τ i j hij
    have h := S.lead (u,τ) i j (hord hij)
    simp only [Space.plain,Matrix.mul_one] at h
    exact h
  have hh : (fun j : J => catalogue X (identifier j).val) = X := funext (catalogue_get X)
  have h := use_chartGP (catalogue X) identifier a F L ha hζ he hs (fun _ => rfl)
    (by rw [hh]; exact hb) hc hd S.tame hpay hfin
  rwa [hh] at h

end OrderTriple.Exchange
end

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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGP z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentGP K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffGP E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K]
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : DepictsGP (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)
def takeTariffGP (hζ : IsPrimitiveRoot ζ M) (n : ℕ) (he : DepictsGP (tile G u) v E.cover)
    (d : α → ℕ) (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) :
    TariffGP E G (mixed n : Parts K I → ℕ) where
  origin := u
  base := v
  enough := (depicts_massGP he (tile_apart' G u)).ge
  m := M
  nz := inferInstance
  residueGP := project hζ
  law := Quadratic.frob_residues hζ
  offset j q := extras d o j q⁻¹

omit [Fintype I] [DecidableEq I] in
lemma tariff_ordersGP (n : ℕ) :
    (takeTariffGP hζ n he d o).orders = prescribed (Torus.shade hζ) v d o n := by
  ext a σ i
  rfl

end OrderTriple.Exchange
end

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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGP z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentGP K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffGP E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K]
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : DepictsGP (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)
variable [IsTotallyComplex K] [Nonempty J] [Nonempty α]
   {D : ℝ} {r : FinPlace K → ℝ}
   (R : ReferenceGP E.z n) (hc : (Fintype.card (N n):ℝ) ≤ exp (w-4))
   (X : J → Pattern T K α)
lemma use_mixedGP (hb : BalancedRows X) (hx : (Fintype.card J:ℝ) ≤ exp D) (hd : 0 ≤ D)
    (S : Step (fromPatterns X) ((shiftedFamily (mainFamilyGP R hc v d)).plus
        (finalRows (Torus.shade hζ) o)) (label _ (whole st)) D)
    (hpay : ∀ v, AcceptGP E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport) :
    ∃ V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G u),
    ∀ᶠ Q in atTop, 2 * mainSize K (mixed n : Parts K I → ℕ) * pressureGP E r ≤
      totalCost (tile G u) (augmented V ground hζ Q) X (mixed n)
        (centralGP G (takeTariffGP hζ n he d o)) +
      (8*D+10) * roomGP E (tile G u) X (mixed n : Parts K I → ℕ) := by
  let s : Parts K I → ℤ := collapse (whole st)
  obtain ⟨ord,ho⟩ := order_refines s
  let _ : DecidableEq (Parts K I) := ord.toDecidableEq
  let B := formsAtGP I R hc
  let a := takeTariffGP hζ n he d o
  let U : Step (fromPatterns X) (fullModelGP B a.orders) (gradeBy _ s) D := by
    rw [show a.orders = _ from tariff_ordersGP hζ he o n]
    apply S.pull (Same.refl _) (togetherFinalGP (Torus.shade hζ) R hc v d o)
    intro i j hij
    change label _ (whole st) (flattenMixed n i) ≤ label _ (whole st) (flattenMixed n j)
    rw [collapse_order,collapse_order]
    exact hij
  exact use_stepGP a hζ B X he (project_onto hζ) hb hx hd U ho hpay hfin

end OrderTriple.Exchange
end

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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGP z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentGP K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffGP E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K]
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : DepictsGP (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)

omit [DecidableEq I] in
lemma active_costGP (n : ℕ) (W : Profile K α → Profile K α → ℝ) :
    (∑ j : Parts K I, (mixed n j+1:ℝ)*blockCost (tile G u) W
        (centralGP G (takeTariffGP hζ n he d o) j)) =
      Fintype.card Gal(K/ℚ) * ((n+1:ℝ) * blockCost (tile G u) W (midpoint n v d)) +
      ∑ i, residualCost (tile G u) hζ W (o i) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sigma]
  congr 1
  · rw [← nsmul_eq_mul,← card_univ,← sum_const]
    exact sum_congr rfl fun _ _ => rfl
  refine sum_congr rfl fun i _ => sum_congr rfl fun g _ => ?_
  have h : centralGP G (takeTariffGP hζ n he d o) (.inr ⟨i,g⟩) =
      terminalProfile hζ (o i) g := by
    funext a τ
    change (↑(0:ℕ):ℝ)/2 * v a + _ = _
    rw [Nat.cast_zero,zero_div,zero_mul,zero_add]
    rfl
  rw [h,show mixed n (Sum.inr (⟨i,g⟩ : Σ _ : I, Gal(K/ℚ)) : Parts K I) = 0 from rfl]
  simp

end OrderTriple.Exchange
end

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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGP z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentGP K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffGP E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K]
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : DepictsGP (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)
variable [IsTotallyComplex K] {f : α → Band} {B H₀ p c D : ℝ}
variable {ι₀ ρ : (α × Gal(K/ℚ) → ℕ) → ℝ → Prop}
    (P : Deck ι₀) (R₀ : Deck ρ) (X : P.I → Pattern T K α)
    (L : ∀ i, Terminal (Torus.shade hζ) (R₀.ord i) H₀)
    (hx : ∀ i, feasibleInput f hζ B (P.fee i) (X i))
    (hl : ∀ i, feasibleOutput f hζ (R₀.fee i) (L i).value)

omit [LinearOrder α] [IsTotallyComplex K] in
include hx in
omit [DecidableEq I] in
lemma room_boundGP (E : EndowmentGP K) (n : ℕ) (hB : 0 ≤ B) (hp : P.count ≤ p) :
    roomGP E f (inputsOf P X) (mixed n : Parts K I → ℕ) ≤
      Fintype.card Gal(K/ℚ)*(p*B+exposureGP E*((n+1:ℝ)*n)) := by
  rw [Torus.roomGP,scaled_span,mul_add,mul_left_comm (Fintype.card Gal(K/ℚ):ℝ) (exposureGP E)]
  apply add_le_add_left
  apply (sum_le_sum (g:=fun _ => B) fun j _ => (hx j.fst).1 j.snd).trans
  rw [sum_const,card_univ,nsmul_eq_mul,card_copies,mul_assoc]
  gcongr

end OrderTriple.Exchange
end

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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGP z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentGP K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffGP E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K]
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : DepictsGP (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)
variable [IsTotallyComplex K] {f : α → Band} {B H₀ p c D : ℝ}
variable [Nonempty α]
   {r : FinPlace K → ℝ} {g₀ : ℝ}
   (R : ReferenceGP E.z n) (hc : (Fintype.card (N n):ℝ) ≤ exp (w-4))
   (A : Program (onMenu (tile G u) hζ T B) (mayExit (tile G u) hζ H₀)
     (empty K (α × Gal(K/ℚ))) (mainFamilyGP R hc v d) p c D)
include A he in
lemma price_programGP (hg : 0 ≤ g₀) (hw : (Fintype.card Gal(K/ℚ):ℝ) ≤ exp g₀)
    (hB : 0 ≤ B) (hH : 0 ≤ H₀)
    (hpay : ∀ v, AcceptGP E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport) :
    ∃ V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G u),
    ∀ᶠ Q in atTop, 2 * (finrank ℚ K * Sym.index n) * pressureGP E r ≤
      c + (n+1:ℝ)*blockCost (tile G u) (augmented V ground hζ Q) (midpoint n v d) +
      (8*(D+H₀+(D+g₀))+10) * (p*B+exposureGP E*((n+1:ℝ)*n)) := by
  choose X hX hx using A.P.valid
  choose L hl using A.R.valid
  let _ : Nonempty (Copies A.P) := A.hasPackets
  let o' := fun i => (L i).value
  let t' := fine A.stamp (fun i => (L i).stamp)
  let Y := inputsOf A.P X
  let U : Step (fromPatterns Y) ((shiftedFamily (mainFamilyGP R hc v d)).plus
      (finalRows (Torus.shade hζ) o')) (label _ (whole t')) (D+H₀+(D+g₀)) :=
    (A.finished L hH hw).pull (matchInputs A.P X hX) (Same.refl _) (fun _ _ h => h)
  have hd : 0 ≤ D := zero_le_one.trans A.pos
  have hu := (A.inputBound hw).trans (exp_le_exp.mpr (by linarith : D+g₀ ≤ D+H₀+(D+g₀)))
  obtain ⟨V,hV⟩ := use_mixedGP hζ he o' t' R hc Y (input_balanced _ _) hu
    (by positivity) U hpay hfin
  refine ⟨V,?_⟩
  filter_upwards [hV,all_packets hζ A.P X hx V,all_outputs hζ A.R L hl V] with Q h₁ h₂ h₃
  rw [scaled_size,totalCost,active_costGP] at h₁
  exact cancel_copies h₁ h₂ h₃ A.cost
    (room_boundGP (I:=A.R.I) hζ A.P X hx E n hB A.amount)
    (by positivity) (by positivity)

end OrderTriple.Exchange
end

noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Edges.Patch OrderTriple.Energy
variable {l Z i : ℕ} (c : Cover)
lemma arch_four_DGP :
    solo (bandVec (shapeGP .D) 4) - duet (bandVec (shapeGP .D) 4) = 2 * archGP .D := by
  norm_num [solo,duet,straight,bend,Fin.sum_univ_four,bandVec,shapeGP,inc,rateEnd,endValue,
    anchor,edge,hook,Torus.start,Kummer.offset,Energy.archGP,Energy.same,Energy.cross,Energy.reflection,Energy.F,DLGP,DH,Γ]
  simp (disch := norm_num) only [log_div,log_one]
  ring

end OrderTriple.Realization
end

noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Edges.Patch OrderTriple.Energy
variable {l Z i : ℕ} (c : Cover)
end OrderTriple.Realization
end

noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Edges.Patch OrderTriple.Energy
variable {l Z i : ℕ} (c : Cover)
def diagonalGP (c : Cover) := solo (bandVec (shapeGP c) 4)
def reflectedGP (c : Cover) := duet (bandVec (shapeGP c) 4)

lemma diagonal_subGP : diagonalGP c - reflectedGP c = 2*archGP c := by
  exact arch_four_DGP

lemma solo_valueGP (hN : 4 ≤ N) : solo (bandVec (shapeGP c) N) = diagonalGP c := by
  unfold diagonalGP solo
  rw [straight_four hN (fun _ h => shape_shortGP c h),bend_four hN (fun _ h => shape_shortGP c h)]

lemma duet_valueGP (hN : 4 ≤ N) : duet (bandVec (shapeGP c) N) = reflectedGP c := by
  unfold reflectedGP duet
  rw [bend_four hN (fun _ h => shape_shortGP c h)]

end OrderTriple.Realization
end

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
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
open OrderTriple.Mass OrderTriple.Sym OrderTriple.Energy OAI.NumberTheory.Beal.Spectral
variable [IsTotallyComplex K] {l Z d₀ j : ℕ} (c : Cover)
    (hB : 4 ≤ B) (hZ : 8*l ≤ Z) (hn : B ≤ N)

omit [IsGalois ℚ K] [IsTotallyComplex K] in
lemma center_targetGP : centerOrder K (targetRecipeGP c hB hZ) N =
    cut N (((2*l : ℕ):ℝ) • beamStream K B) := by
  rw [centerOrder,mid_plate]
  funext i σ
  simp only [plate,mem_univ,ite_true,Recipe.central,target_midGP,Nat.cast_mul,cut,
    Pi.smul_apply,smul_eq_mul,beamStream]

include hn in
lemma center_costGP (V : ∀ v : FinPlace K, Mosaic v.resPrime (units N)) :
    ∀ᶠ Q in atTop,
      blockCost (units N) (augmented V ground hζ Q) (centerOrder K (targetRecipeGP c hB hZ) N) =
        Fintype.card Gal(K/ℚ) * (((2*l:ℕ):ℝ)^2 * traceLimit B -
          (solo ((targetRecipeGP c hB hZ).central N) + duet ((targetRecipeGP c hB hZ).central N))) := by
  filter_upwards [beam_value hζ (show 0 < B by omega) hn V] with Q hQ
  rw [blockCost,centerOrder,mid_real]
  rw [← centerOrder]
  rw [center_targetGP]
  change energy hζ _ _ ⟨N,V,Q⟩ - _ = _
  rw [energy_square,hQ]
  ring

end OrderTriple.Realization
end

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
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
open OrderTriple.Mass OrderTriple.Sym OrderTriple.Energy OAI.NumberTheory.Beal.Spectral
variable [IsTotallyComplex K] {l Z d₀ j : ℕ} (c : Cover)
    (hB : 4 ≤ B) (hZ : 8*l ≤ Z) (hn : B ≤ N)
variable {E : EndowmentGP K} {r : FinPlace K → ℝ}
    {w : ℝ} [NeZero B] {hw : wide M B}
    {s : Rates} {T : LeafMap Z (Portions B Z)}
    (hb : AllBanks hζ hw T s N)
def pricedGP (E : EndowmentGP K) (r : FinPlace K → ℝ)
    (B Z l d₀ j : ℕ) (w : ℝ) (s : Rates) :=
  let e := Fintype.card Gal(K/ℚ)
  e * Sym.index (2*l) * (2*pressureGP E r - archGP E.cover) ≤
    costMain e l d₀ (traceLimit B) (reflectedGP E.cover) (s.costQuota j) +
      matrixError B Z e l j w (s.packetQuota j) (exposureGP E)

include hb hB hn in
lemma realized_priceGP [NeZero N] (hz : 8*l ≤ s.Z) (hj : j*d₀ = l)
    (hc : (Fintype.card (MonoIdx l):ℝ) ≤ exp (w-4)) (hc' : Capacity (MonoIdx l) s w)
    (hp : ∀ v, AcceptGP E.cover E.y v (E.w v) (r v) (E.f v)) (hf : r.HasFiniteSupport) :
    pricedGP E r B Z l d₀ j w s := by
  let a := targetRecipeGP E.cover hB hz
  let R := chooseRefGP E.z (2*l)
  obtain ⟨A⟩ := run_districts a hb (R.bases hc) hc' hj
  have he : DepictsGP (tile (grid N) 0) (a.orders N) E.cover :=
    depicts_shapeGP E.cover (hB.trans hn)
  obtain ⟨V,hV⟩ := price_programGP (G:=grid N) (u:=0) (E:=E) (T:=T.tree)
    (B:=leafBudget K T.tree) (H₀:=sortSize K) (d:=a.shifts N)
    hζ he R hc A (by positivity) (cast_le_exp (Fintype.card Gal(K/ℚ)))
    (by unfold leafBudget; positivity) (by unfold sortSize; positivity) hp hf
  obtain ⟨Q,hQ,hcQ⟩ := (hV.and (center_costGP hζ E.cover hB hz hn V)).exists
  have hs : solo (a.coeff N) = diagonalGP E.cover := solo_valueGP E.cover (hB.trans hn)
  have hd : duet (a.coeff N) = reflectedGP E.cover := duet_valueGP E.cover (hB.trans hn)
  have he' : Exchange.midpoint (K:=K) (2*l) (a.orders N) (a.shifts N) =
      centerOrder K (targetRecipeGP E.cover hB hz) N := rfl
  unfold units at hcQ
  rw [int_degree,he',hcQ,hs,hd,← count_rows,leaf_price] at hQ
  exact simplify_price rfl (diagonal_subGP E.cover) hQ

end OrderTriple.Realization
end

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
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
open OrderTriple.Mass OrderTriple.Sym OrderTriple.Energy OAI.NumberTheory.Beal.Spectral
variable [IsTotallyComplex K] {l Z d₀ j : ℕ} (c : Cover)
    (hB : 4 ≤ B) (hZ : 8*l ≤ Z) (hn : B ≤ N)
variable {E : EndowmentGP K} {r : FinPlace K → ℝ}
    {w : ℝ} [NeZero B] {hw : wide M B}
    {s : Rates} {T : LeafMap Z (Portions B Z)}
    (hb : AllBanks hζ hw T s N)
variable {d H k : ℕ} {C U δ : ℝ}
    (hp : ∀ v, AcceptGP E.cover E.y v (E.w v) (r v) (E.f v)) (hf : r.HasFiniteSupport)
include hp hf hB
lemma dyadic_priceGP {h : ℕ} (hz : 8*l ≤ 2^h-1) (hl : 1 ≤ l) (hj : j*d₀ = l)
    (hw : wide M B) (h₀ : 0 ≤ C) (hr : 2*(2^h-1) ≤ k*H)
    (hd : Module.finrank ℚ K ≤ d*M) (hC : CoreBound hζ B C)
    (hc : (Fintype.card (MonoIdx l):ℝ) ≤ exp (w-4))
    (hc' : Capacity (MonoIdx l) (charges hw h₀ d hr) w) :
    pricedGP E r B (2^h-1) l d₀ j w (charges hw h₀ d hr) := by
  let _ : NeZero (2^h-1) := ⟨by omega⟩
  obtain ⟨L⟩ := leaf_map (Portions B (2^h-1)) h
  obtain ⟨n,hb,hn⟩ := ((all_banks hζ hw L h₀ hr hd hC).and (eventually_ge_atTop B)).exists
  let _ : NeZero n := ⟨by omega⟩
  exact realized_priceGP hζ hB hn hb hz hj hc hc' hp hf

end OrderTriple.Realization
end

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
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
open OrderTriple.Mass OrderTriple.Sym OrderTriple.Energy OAI.NumberTheory.Beal.Spectral
variable [IsTotallyComplex K] {l Z d₀ j : ℕ} (c : Cover)
    (hB : 4 ≤ B) (hZ : 8*l ≤ Z) (hn : B ≤ N)
variable {E : EndowmentGP K} {r : FinPlace K → ℝ}
    {w : ℝ} [NeZero B] {hw : wide M B}
    {s : Rates} {T : LeafMap Z (Portions B Z)}
    (hb : AllBanks hζ hw T s N)
variable {d H k : ℕ} {C U δ : ℝ}
    (hp : ∀ v, AcceptGP E.cover E.y v (E.w v) (r v) (E.f v)) (hf : r.HasFiniteSupport)
include hζ hp hf hB
lemma field_estimateGP (hw : wide M B) (hd : Module.finrank ℚ K ≤ d*M)
    (hδ : 0 < δ) (hz : 4*traceLimit B ≤ δ)
    (hj : 1 ≤ j) (hβ : 2 * |reflectedGP E.cover| ≤ δ*j)
    (ht : leakage B d M ≤ tolerance δ j) :
    2*pressureGP E r ≤ archGP E.cover + 8*δ := by
  obtain ⟨C,h₀,hC⟩ := core_quadratic hζ B
  have hη := tolerance_pos hδ j
  obtain ⟨k,hk,hK⟩ := choose_depth C hη
  obtain ⟨U,hU⟩ := exists_tall hj k
  let e := Fintype.card Gal(K/ℚ)
  have he : 1 ≤ e := Fintype.card_pos
  let D := matrixFactor e j (4+U) * loadScale B e k j (exposureGP E)
  obtain ⟨a,h,H,ha,hl,hL,hL',hr,hr',hc,hD⟩ := choose_sizes hδ hη hk hj C D
  let s := charges hw h₀ d hr
  have hq : Quiet s (tolerance δ j) :=
    charges_quiet hw h₀ hr ht hη hk hK hc (by omega) hr'
  obtain ⟨hw₁,hw₂⟩ := hU.sufficient ha (show s.k = k from rfl)
  have hP := dyadic_priceGP hζ hB hp hf hL hl rfl hw h₀ hr hd hC hw₁ hw₂
  have hR := small_matrix hδ he ha hU rfl hL' (show s.k = k from rfl) hD
  exact four_errors hδ he hl rfl hz hβ (quota_bound hq hδ hL') hR hP

end OrderTriple.Realization
end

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
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
open OrderTriple.Mass OrderTriple.Sym OrderTriple.Energy OAI.NumberTheory.Beal.Spectral
variable [IsTotallyComplex K] {l Z d₀ j : ℕ} (c : Cover)
    (hB : 4 ≤ B) (hZ : 8*l ≤ Z) (hn : B ≤ N)
variable {E : EndowmentGP K} {r : FinPlace K → ℝ}
    {w : ℝ} [NeZero B] {hw : wide M B}
    {s : Rates} {T : LeafMap Z (Portions B Z)}
    (hb : AllBanks hζ hw T s N)
variable {d H k : ℕ} {C U δ : ℝ}
    (hp : ∀ v, AcceptGP E.cover E.y v (E.w v) (r v) (E.f v)) (hf : r.HasFiniteSupport)

lemma clips_existGP (c : Cover) (hδ : 0 < δ) :
    ∃ j : ℕ, 1 ≤ j ∧ 2 * |reflectedGP c| ≤ δ*j := by
  obtain ⟨j,hj⟩ := exists_nat_ge (2 * |reflectedGP c| / δ)
  exact ⟨j+1,Nat.succ_pos _,(div_le_iff₀' hδ).mp (hj.trans (by simp))⟩

theorem suffices_boundGP (c : Cover) : Completion.SufficesGP c := by
  intro ε hε d
  let δ := ε/8
  have hδ : 0 < δ := div_pos hε (by norm_num)
  obtain ⟨B,hB,hz⟩ := cutoff_exists hδ
  obtain ⟨j,hj,hβ⟩ := clips_existGP c hδ
  obtain ⟨M,hp,hw,ht⟩ := prime_choice B d (tolerance_pos hδ j)
  refine ⟨M,hp,?_⟩
  let _ : Fact M.Prime := ⟨hp⟩
  let _ : NeZero B := ⟨by omega⟩
  intro K _ _ _ _ ζ hζ hd
  refine Completion.neededGP ?_ hε
  intro E hc r ha hf
  rw [← hc] at hβ
  have h := field_estimateGP hζ hB ha hf hw hd hδ hz hj hβ ht
  exact h.trans_eq (by unfold δ; ring)

end OrderTriple.Realization
end
