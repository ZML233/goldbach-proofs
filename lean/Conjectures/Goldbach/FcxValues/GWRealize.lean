import Conjectures.Goldbach.FcxValues.GWSpectrum
import Conjectures.Goldbach.FcxValues.GWConvert
import Conjectures.Goldbach.FcxValues.GWPrecision

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.GWRealize.
-/

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.Erdos.Oai14OrderTriple (OpenAI NumberTheory).
Three intervals of orders one, two and one on [8,23).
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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGW z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentGW K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffGW E G rank)
variable [IsGalois ℚ K]
omit [LinearOrder H] in
lemma log_quotaGW (he : DepictsGW (tile G a.origin) a.base E.cover)
    (hs : Function.Surjective a.residueGW) :
    widthSum (tile G a.origin)
      (fun u τ => ∑ i : BlockIndex rank, (a.orders u τ i:ℝ)*logsize (heightRowGW E.z) i.snd) =
      quotaGW a := by
  simp only [widthSum,orders_logGW,sum_add_distrib,mul_add,Press.quotaGW,add_comm (tracePriceGW a)]
  congr 1
  · have ht := depicts_massGW he (tile_apart' G a.origin)
    rw [← ht,mainSize,weightR,Layers.R,sum_mul, mul_sum]
    simp only [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
    exact sum_congr rfl fun _ _ => by ring
  have hh (u : α) :
      ∑ τ, ∑ h, centralGW G a h u τ * totalLog (rank h) =
        ∑ h, (∑ τ, centralGW G a h u τ) * totalLog (rank h) := by
    rw [sum_comm]
    simp only [sum_mul]
  simp only [hh,mul_sum,← mul_assoc]
  rw [sum_comm,tracePriceGW,mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [← sum_mul,← mul_assoc,← central_massGW G a hs h]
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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGW z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentGW K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffGW E G rank)
variable (F : ∀ h, BlockFormGW E.z (rank h))
   (L : ∀ u τ, Lift K (a.orders u τ) (Graph.counts Y sym u τ))
   (ha : ∀ u τ, FacesAtGW F τ (L u τ) C)
variable [IsGalois ℚ K]
lemma assembly_priceGW (he : DepictsGW (tile G a.origin) a.base E.cover)
    (hs : Function.Surjective a.residueGW)
    {size : Channel J rank → ℝ} {A : ℝ} (e : Enlargement (rawFormGW F C) size A) :
    totalPrice (assemblyGW Y sym a F L ha) e G a.origin ≤ Press.quotaGW a := by
  rw [← log_quotaGW a he hs]
  refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun τ _ => ?_) (Band.width_pos _).le
  exact chart_priceGW F (orders_risingGW a u τ) (L u τ) (ha u τ) e _ (fun _ => layers_le)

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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGW z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentGW K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffGW E G rank)
variable (F : ∀ h, BlockFormGW E.z (rank h))
   (L : ∀ u τ, Lift K (a.orders u τ) (Graph.counts Y sym u τ))
   (ha : ∀ u τ, FacesAtGW F τ (L u τ) C)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K] [IsTotallyComplex K] [Nonempty J] [Nonempty α]
    {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
    {D : ℝ} {r : FinPlace K → ℝ}
include ha in
lemma use_chartGW (he : DepictsGW (tile G a.origin) a.base E.cover)
    (hs : Function.Surjective a.residueGW) (hem : ∀ k, Y 0 k = ∅)
    (hb : BalancedRows (fun j => Y (sym j).val))
    (hc : (Fintype.card J:ℝ) ≤ exp D) (hd : 0 ≤ D)
    (hC : Hinge C D)
    (hpay : ∀ v, AcceptGW E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport) :
    ∃ V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin),
    ∀ᶠ Q in atTop, 2 * mainSize K rank * pressureGW E r ≤
      totalCost (tile G a.origin) (augmented V ground hζ Q)
        (fun j => Y (sym j).val) rank (centralGW G a) +
      (8*D+10) * roomGW E (tile G a.origin) (fun j => Y (sym j).val) rank := by
  have heq := Fintype.card_congr (L (Classical.arbitrary α) 1).tag
  have hbc : (Fintype.card (BlockIndex rank):ℝ) ≤ exp D := heq.symm ▸ hc
  have hcc : (Fintype.card (Channel J rank):ℝ) ≤ exp (D+1) := by
    rw [Fintype.card_sum,heq,Nat.cast_add,exp_add]
    have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (exp_pos D).le
    linarith
  obtain ⟨V,hV⟩ := compare_allGW G Y sym hζ a (assemblyGW Y sym a F L ha) he hs hem hb hcc
    (stable_formGW F hbc hC) (by positivity) (by positivity) hpay hfin
    (B:=0) (fun e => by rw [add_zero]; exact assembly_priceGW Y sym a F L ha he hs e)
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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGW z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentGW K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffGW E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K] [IsTotallyComplex K] [Nonempty J] [Nonempty α]
    {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
    {D : ℝ} {r : FinPlace K → ℝ} {s : H → ℤ}
    (F : ∀ h, BlockFormGW E.z (rank h)) (X : J → Pattern T K α)
lemma use_stepGW (he : DepictsGW (tile G a.origin) a.base E.cover)
    (hs : Function.Surjective a.residueGW) (hb : BalancedRows X)
    (hc : (Fintype.card J:ℝ) ≤ exp D) (hd : 0 ≤ D)
    (S : Step (fromPatterns X) (fullModelGW F a.orders) (gradeBy rank s) D)
    (hord : Monotone s)
    (hpay : ∀ v, AcceptGW E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport) :
    ∃ V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin),
    ∀ᶠ Q in atTop, 2 * mainSize K rank * pressureGW E r ≤
      totalCost (tile G a.origin) (augmented V ground hζ Q) X rank (centralGW G a) +
      (8*D+10) * roomGW E (tile G a.origin) X rank := by
  have hp : fromPatterns X = Space.plain K
      (fun ω : α × Gal(K/ℚ) => Graph.counts (catalogue X) identifier ω.1 ω.2) :=
    congrArg (Space.plain K) (funext fun ω => funext fun i => (tally_counts X ω i).symm)
  rw [hp] at S
  let L := fun u τ => S.link (u,τ)
  have ha : ∀ u τ, FacesAtGW F τ (L u τ) S.coord := by
    intro u τ i j hij
    have h := S.lead (u,τ) i j (hord hij)
    simp only [Space.plain,Matrix.mul_one] at h
    exact h
  have hh : (fun j : J => catalogue X (identifier j).val) = X := funext (catalogue_get X)
  have h := use_chartGW (catalogue X) identifier a F L ha hζ he hs (fun _ => rfl)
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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGW z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentGW K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffGW E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K]
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : DepictsGW (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)
def takeTariffGW (hζ : IsPrimitiveRoot ζ M) (n : ℕ) (he : DepictsGW (tile G u) v E.cover)
    (d : α → ℕ) (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) :
    TariffGW E G (mixed n : Parts K I → ℕ) where
  origin := u
  base := v
  enough := (depicts_massGW he (tile_apart' G u)).ge
  m := M
  nz := inferInstance
  residueGW := project hζ
  law := Quadratic.frob_residues hζ
  offset j q := extras d o j q⁻¹

omit [Fintype I] [DecidableEq I] in
lemma tariff_ordersGW (n : ℕ) :
    (takeTariffGW hζ n he d o).orders = prescribed (Torus.shade hζ) v d o n := by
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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGW z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentGW K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffGW E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K]
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : DepictsGW (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)
variable [IsTotallyComplex K] [Nonempty J] [Nonempty α]
   {D : ℝ} {r : FinPlace K → ℝ}
   (R : ReferenceGW E.z n) (hc : (Fintype.card (N n):ℝ) ≤ exp (w-4))
   (X : J → Pattern T K α)
lemma use_mixedGW (hb : BalancedRows X) (hx : (Fintype.card J:ℝ) ≤ exp D) (hd : 0 ≤ D)
    (S : Step (fromPatterns X) ((shiftedFamily (mainFamilyGW R hc v d)).plus
        (finalRows (Torus.shade hζ) o)) (label _ (whole st)) D)
    (hpay : ∀ v, AcceptGW E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport) :
    ∃ V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G u),
    ∀ᶠ Q in atTop, 2 * mainSize K (mixed n : Parts K I → ℕ) * pressureGW E r ≤
      totalCost (tile G u) (augmented V ground hζ Q) X (mixed n)
        (centralGW G (takeTariffGW hζ n he d o)) +
      (8*D+10) * roomGW E (tile G u) X (mixed n : Parts K I → ℕ) := by
  let s : Parts K I → ℤ := collapse (whole st)
  obtain ⟨ord,ho⟩ := order_refines s
  let _ : DecidableEq (Parts K I) := ord.toDecidableEq
  let B := formsAtGW I R hc
  let a := takeTariffGW hζ n he d o
  let U : Step (fromPatterns X) (fullModelGW B a.orders) (gradeBy _ s) D := by
    rw [show a.orders = _ from tariff_ordersGW hζ he o n]
    apply S.pull (Same.refl _) (togetherFinalGW (Torus.shade hζ) R hc v d o)
    intro i j hij
    change label _ (whole st) (flattenMixed n i) ≤ label _ (whole st) (flattenMixed n j)
    rw [collapse_order,collapse_order]
    exact hij
  exact use_stepGW a hζ B X he (project_onto hζ) hb hx hd U ho hpay hfin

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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGW z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentGW K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffGW E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K]
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : DepictsGW (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)

omit [DecidableEq I] in
lemma active_costGW (n : ℕ) (W : Profile K α → Profile K α → ℝ) :
    (∑ j : Parts K I, (mixed n j+1:ℝ)*blockCost (tile G u) W
        (centralGW G (takeTariffGW hζ n he d o) j)) =
      Fintype.card Gal(K/ℚ) * ((n+1:ℝ) * blockCost (tile G u) W (midpoint n v d)) +
      ∑ i, residualCost (tile G u) hζ W (o i) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sigma]
  congr 1
  · rw [← nsmul_eq_mul,← card_univ,← sum_const]
    exact sum_congr rfl fun _ _ => rfl
  refine sum_congr rfl fun i _ => sum_congr rfl fun g _ => ?_
  have h : centralGW G (takeTariffGW hζ n he d o) (.inr ⟨i,g⟩) =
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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGW z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentGW K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffGW E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K]
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : DepictsGW (tile G u) v E.cover)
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
lemma room_boundGW (E : EndowmentGW K) (n : ℕ) (hB : 0 ≤ B) (hp : P.count ≤ p) :
    roomGW E f (inputsOf P X) (mixed n : Parts K I → ℕ) ≤
      Fintype.card Gal(K/ℚ)*(p*B+exposureGW E*((n+1:ℝ)*n)) := by
  rw [Torus.roomGW,scaled_span,mul_add,mul_left_comm (Fintype.card Gal(K/ℚ):ℝ) (exposureGW E)]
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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGW z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentGW K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffGW E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K]
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : DepictsGW (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)
variable [IsTotallyComplex K] {f : α → Band} {B H₀ p c D : ℝ}
variable [Nonempty α]
   {r : FinPlace K → ℝ} {g₀ : ℝ}
   (R : ReferenceGW E.z n) (hc : (Fintype.card (N n):ℝ) ≤ exp (w-4))
   (A : Program (onMenu (tile G u) hζ T B) (mayExit (tile G u) hζ H₀)
     (empty K (α × Gal(K/ℚ))) (mainFamilyGW R hc v d) p c D)
include A he in
lemma price_programGW (hg : 0 ≤ g₀) (hw : (Fintype.card Gal(K/ℚ):ℝ) ≤ exp g₀)
    (hB : 0 ≤ B) (hH : 0 ≤ H₀)
    (hpay : ∀ v, AcceptGW E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport) :
    ∃ V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G u),
    ∀ᶠ Q in atTop, 2 * (finrank ℚ K * Sym.index n) * pressureGW E r ≤
      c + (n+1:ℝ)*blockCost (tile G u) (augmented V ground hζ Q) (midpoint n v d) +
      (8*(D+H₀+(D+g₀))+10) * (p*B+exposureGW E*((n+1:ℝ)*n)) := by
  choose X hX hx using A.P.valid
  choose L hl using A.R.valid
  let _ : Nonempty (Copies A.P) := A.hasPackets
  let o' := fun i => (L i).value
  let t' := fine A.stamp (fun i => (L i).stamp)
  let Y := inputsOf A.P X
  let U : Step (fromPatterns Y) ((shiftedFamily (mainFamilyGW R hc v d)).plus
      (finalRows (Torus.shade hζ) o')) (label _ (whole t')) (D+H₀+(D+g₀)) :=
    (A.finished L hH hw).pull (matchInputs A.P X hX) (Same.refl _) (fun _ _ h => h)
  have hd : 0 ≤ D := zero_le_one.trans A.pos
  have hu := (A.inputBound hw).trans (exp_le_exp.mpr (by linarith : D+g₀ ≤ D+H₀+(D+g₀)))
  obtain ⟨V,hV⟩ := use_mixedGW hζ he o' t' R hc Y (input_balanced _ _) hu
    (by positivity) U hpay hfin
  refine ⟨V,?_⟩
  filter_upwards [hV,all_packets hζ A.P X hx V,all_outputs hζ A.R L hl V] with Q h₁ h₂ h₃
  rw [scaled_size,totalCost,active_costGW] at h₁
  exact cancel_copies h₁ h₂ h₃ A.cost
    (room_boundGW (I:=A.R.I) hζ A.P X hx E n hB A.amount)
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
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
open OrderTriple.Mass OrderTriple.Sym OrderTriple.Energy OAI.NumberTheory.Beal.Spectral
variable [IsTotallyComplex K] {l Z d₀ j : ℕ} (c : Cover)
    (hB : 22 ≤ B) (hZ : 8*l ≤ Z) (hn : B ≤ N)
variable {E : EndowmentGW K} {r : FinPlace K → ℝ}
    {w : ℝ} [NeZero B] {hw : wide M B}
    {s : Rates} {T : LeafMap Z (Portions B Z)}
    (hb : AllBanks hζ hw T s N)
def pricedGW (E : EndowmentGW K) (r : FinPlace K → ℝ)
    (B Z l d₀ j : ℕ) (w : ℝ) (s : Rates) :=
  let e := Fintype.card Gal(K/ℚ)
  e * Sym.index (2*l) * (2*pressureGW E r - archGW E.cover) ≤
    costMain e l d₀ (traceLimitGW B) (reflectedGW E.cover) (s.costQuota j) +
      matrixError B Z e l j w (s.packetQuota j) (exposureGW E)

include hb hB hn in
lemma realized_priceGW [NeZero N] (hz : 8*l ≤ s.Z) (hj : j*d₀ = l)
    (hc : (Fintype.card (MonoIdx l):ℝ) ≤ exp (w-4)) (hc' : Capacity (MonoIdx l) s w)
    (hp : ∀ v, AcceptGW E.cover E.y v (E.w v) (r v) (E.f v)) (hf : r.HasFiniteSupport) :
    pricedGW E r B Z l d₀ j w s := by
  let a := targetRecipeGW E.cover hB hz
  let R := chooseRefGW E.z (2*l)
  obtain ⟨A⟩ := run_districts a hb (R.bases hc) hc' hj
  have he : DepictsGW (tile (grid N) 0) (a.orders N) E.cover :=
    depicts_shapeGW E.cover (hB.trans hn)
  obtain ⟨V,hV⟩ := price_programGW (G:=grid N) (u:=0) (E:=E) (T:=T.tree)
    (B:=leafBudget K T.tree) (H₀:=sortSize K) (d:=a.shifts N)
    hζ he R hc A (by positivity) (cast_le_exp (Fintype.card Gal(K/ℚ)))
    (by unfold leafBudget; positivity) (by unfold sortSize; positivity) hp hf
  obtain ⟨Q,hQ,hcQ⟩ := (hV.and (center_costGW hζ E.cover hB hz hn V)).exists
  have hs : solo (a.coeff N) = diagonalGW E.cover := solo_valueGW E.cover (hB.trans hn)
  have hd : duet (a.coeff N) = reflectedGW E.cover := duet_valueGW E.cover (hB.trans hn)
  have he' : Exchange.midpoint (K:=K) (2*l) (a.orders N) (a.shifts N) =
      centerOrder K (targetRecipeGW E.cover hB hz) N := rfl
  unfold units at hcQ
  rw [int_degree,he',hcQ,hs,hd,← count_rows,leaf_price] at hQ
  exact simplify_price rfl (diagonal_subGW E.cover) hQ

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
    (hB : 22 ≤ B) (hZ : 8*l ≤ Z) (hn : B ≤ N)
variable {E : EndowmentGW K} {r : FinPlace K → ℝ}
    {w : ℝ} [NeZero B] {hw : wide M B}
    {s : Rates} {T : LeafMap Z (Portions B Z)}
    (hb : AllBanks hζ hw T s N)
variable {d H k : ℕ} {C U δ : ℝ}
    (hp : ∀ v, AcceptGW E.cover E.y v (E.w v) (r v) (E.f v)) (hf : r.HasFiniteSupport)
include hp hf hB
lemma dyadic_priceGW {h : ℕ} (hz : 8*l ≤ 2^h-1) (hl : 1 ≤ l) (hj : j*d₀ = l)
    (hw : wide M B) (h₀ : 0 ≤ C) (hr : 2*(2^h-1) ≤ k*H)
    (hd : Module.finrank ℚ K ≤ d*M) (hC : CoreBound hζ B C)
    (hc : (Fintype.card (MonoIdx l):ℝ) ≤ exp (w-4))
    (hc' : Capacity (MonoIdx l) (charges hw h₀ d hr) w) :
    pricedGW E r B (2^h-1) l d₀ j w (charges hw h₀ d hr) := by
  let _ : NeZero (2^h-1) := ⟨by omega⟩
  obtain ⟨L⟩ := leaf_map (Portions B (2^h-1)) h
  obtain ⟨n,hb,hn⟩ := ((all_banks hζ hw L h₀ hr hd hC).and (eventually_ge_atTop B)).exists
  let _ : NeZero n := ⟨by omega⟩
  exact realized_priceGW hζ hB hn hb hz hj hc hc' hp hf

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
    (hB : 22 ≤ B) (hZ : 8*l ≤ Z) (hn : B ≤ N)
variable {E : EndowmentGW K} {r : FinPlace K → ℝ}
    {w : ℝ} [NeZero B] {hw : wide M B}
    {s : Rates} {T : LeafMap Z (Portions B Z)}
    (hb : AllBanks hζ hw T s N)
variable {d H k : ℕ} {C U δ : ℝ}
    (hp : ∀ v, AcceptGW E.cover E.y v (E.w v) (r v) (E.f v)) (hf : r.HasFiniteSupport)
include hζ hp hf hB
lemma field_estimateGW (hw : wide M B) (hd : Module.finrank ℚ K ≤ d*M)
    (hδ : 0 < δ) (hz : 4*traceLimitGW B ≤ δ)
    (hj : 1 ≤ j) (hβ : 2 * |reflectedGW E.cover| ≤ δ*j)
    (ht : leakage B d M ≤ tolerance δ j) :
    2*pressureGW E r ≤ archGW E.cover + 8*δ := by
  obtain ⟨C,h₀,hC⟩ := core_quadratic hζ B
  have hη := tolerance_pos hδ j
  obtain ⟨k,hk,hK⟩ := choose_depth C hη
  obtain ⟨U,hU⟩ := exists_tall hj k
  let e := Fintype.card Gal(K/ℚ)
  have he : 1 ≤ e := Fintype.card_pos
  let D := matrixFactor e j (4+U) * loadScale B e k j (exposureGW E)
  obtain ⟨a,h,H,ha,hl,hL,hL',hr,hr',hc,hD⟩ := choose_sizes hδ hη hk hj C D
  let s := charges hw h₀ d hr
  have hq : Quiet s (tolerance δ j) :=
    charges_quiet hw h₀ hr ht hη hk hK hc (by omega) hr'
  obtain ⟨hw₁,hw₂⟩ := hU.sufficient ha (show s.k = k from rfl)
  have hP := dyadic_priceGW hζ hB hp hf hL hl rfl hw h₀ hr hd hC hw₁ hw₂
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
    (hB : 22 ≤ B) (hZ : 8*l ≤ Z) (hn : B ≤ N)
variable {E : EndowmentGW K} {r : FinPlace K → ℝ}
    {w : ℝ} [NeZero B] {hw : wide M B}
    {s : Rates} {T : LeafMap Z (Portions B Z)}
    (hb : AllBanks hζ hw T s N)
variable {d H k : ℕ} {C U δ : ℝ}
    (hp : ∀ v, AcceptGW E.cover E.y v (E.w v) (r v) (E.f v)) (hf : r.HasFiniteSupport)

lemma cutoff_existsGW (hδ : 0 < δ) : ∃ B : ℕ, 22 ≤ B ∧ 4*traceLimitGW B ≤ δ := by
  have ht : Tendsto (fun B => 4 * traceLimitGW B) atTop (𝓝 0) := by
    simpa using trace_zeroGW.const_mul 4
  obtain ⟨B,hB,h⟩ := ((eventually_ge_atTop 22).and (ht.eventually (gt_mem_nhds hδ))).exists
  exact ⟨B,hB,h.le⟩

lemma clips_existGW (c : Cover) (hδ : 0 < δ) :
    ∃ j : ℕ, 1 ≤ j ∧ 2 * |reflectedGW c| ≤ δ*j := by
  obtain ⟨j,hj⟩ := exists_nat_ge (2 * |reflectedGW c| / δ)
  exact ⟨j+1,Nat.succ_pos _,(div_le_iff₀' hδ).mp (hj.trans (by simp))⟩

theorem suffices_boundGW (c : Cover) : Completion.SufficesGW c := by
  intro ε hε d
  let δ := ε/8
  have hδ : 0 < δ := div_pos hε (by norm_num)
  obtain ⟨B,hB,hz⟩ := cutoff_existsGW hδ
  obtain ⟨j,hj,hβ⟩ := clips_existGW c hδ
  obtain ⟨M,hp,hw,ht⟩ := prime_choice B d (tolerance_pos hδ j)
  refine ⟨M,hp,?_⟩
  let _ : Fact M.Prime := ⟨hp⟩
  let _ : NeZero B := ⟨by omega⟩
  intro K _ _ _ _ ζ hζ hd
  refine Completion.neededGW ?_ hε
  intro E hc r ha hf
  rw [← hc] at hβ
  have h := field_estimateGW hζ hB ha hf hw hd hδ hz hj hβ ht
  exact h.trans_eq (by unfold δ; ring)

end OrderTriple.Realization
end
