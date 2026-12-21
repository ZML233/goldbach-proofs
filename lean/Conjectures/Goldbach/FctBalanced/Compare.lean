import Conjectures.Goldbach.FctBalanced.Realize
import Conjectures.Goldbach.FctBalanced.Separate

/-
SPDX-License-Identifier: Apache-2.0
A comparison for a family of directions on the square. Normalizing the
height by half the product formula makes the archimedean and finite
contributions invariant under inversion.
-/
noncomputable section
namespace SquareProfile
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open NumberField Filter Finset Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Spectral Weighted Cyclic.Bridge
open scoped Classical BigOperators

def row {K : Type*} [One K] (t : K) : Fin 2 → K := ![1,t]

def cost (t : ℂ) := (log (1+‖t‖^2) - log ‖t‖)/2

def Gain (p : Nat.Primes) (t : PadicAlgCl p.val) (g : ℝ) : Prop :=
  ∃ (w : ℝ) (A : Flag), 0 ≤ w ∧ A.pivot (row t) ≠ 0 ∧
    VBound p.val (A.slope (row t)) 0 ∧
    ∀ F : Jets.Fontaine p, Column.PayGP F ((A.slope (row t) : PadicAlgCl p.val) : ℂ_[p]) .D w
      (Energy.RGP .D * g + Shape.square.penalty A*w)

def Net (p : Nat.Primes) (t : PadicAlgCl p.val) (d : ℝ) :=
  Gain p t (d + |padVal t|/2)

variable {K : Type} [Field K] [NumberField K]

def correction (t : K) (v : FinPlace K) : ℝ :=
  delta v (row t) + log (v.abv t)/2

omit [NumberField K] in
lemma size_square (t : K) (σ : K →+* ℂ) :
    size .square σ (row t) = 1 + ‖σ t‖^2 := by
  have hd : Shape.square.D = 2 := by norm_num [Shape.D,Shape.e]
  norm_num [size,Shape.Q,hd,Shape.e,row,norm_mul]
  ring

lemma total (t : K) :
    ∃ C, Total (correction t) C ∧ ht .square (row t)/2 + C =
      (𝔼 σ : K →+* ℂ, cost (σ t)) := by
  have hd := total_wsum (finite_delta (row t))
  refine ⟨_,hd.add ((total_log t).div 2),?_⟩
  simp only [ht,cost,size_square,← Finset.expect_div,Finset.expect_sub_distrib]
  ring

lemma corr_val (t : K) (v : FinPlace K) :
    correction t v = -(|padVal (v.embedding t)|/2 * lp v) := by
  have hp := lp_pos v
  change 0 < log v.resPrime.val at hp
  rw [correction,delta,padVal,v.norm_embedding,abs_div,abs_of_pos hp,abs_neg,OrderTriple.lp]
  change -log (max (v.abv 1) (v.abv t)) + _ = _
  rw [map_one,div_right_comm,div_mul_cancel₀ _ hp.ne']
  rcases le_total 1 (v.abv t) with h|h
  · rw [max_eq_right h,abs_of_nonneg (log_nonneg h)]
    ring
  rw [max_eq_left h,log_one,abs_of_nonpos (log_nonpos (v.abv.nonneg t) h)]
  ring

lemma quote {t : K} {v : FinPlace K} {d : ℝ}
    (h : Net v.resPrime (v.embedding t) d) :
    QuoteGP .D (row t) v (d * lp v - correction t v) := by
  obtain ⟨w,A,hw,hp,hb,hf⟩ := h
  have he : (fun i => v.embedding (row t i)) = row (v.embedding t) := by
    ext i
    fin_cases i <;> simp [row]
  refine ⟨w,A,hw,?_,?_,fun F => ?_⟩
  · rw [← he,← Flag.map_pivot] at hp
    exact (map_ne_zero _).mp hp
  · rwa [Flag.map_slope,he]
  rw [Flag.map_slope,he,sub_add_cancel,corr_val,sub_neg_eq_add,← add_mul,
    ← mul_assoc,mul_div_cancel_right₀ _ (lp_pos v).ne']
  exact hf F

variable {ι : Type} [Fintype ι]
def Earnings (p : Nat.Primes) (t : ι → PadicAlgCl p.val) (g : ℝ) :=
  ∃ d : ι → ℝ, (∀ i, Net p (t i) (d i)) ∧ g ≤ ∑ i, d i

lemma in_field [IsGalois ℚ K] {i : K} {t : ι → K} {H : ℝ} {g : Nat.Primes → ℝ}
    (h : MarkBoundGP .D K (-0.413 - Cover.feeGP .D))
    (hi : i^2 = -1) (hw : ∃ w : K, Shape.hex.Root w) (h₂ : ∃ a : K, a^2 = 2)
    (hs : ∀ j, Separated i (t j)) (hg : g.HasFiniteSupport)
    (ha : ∀ σ : K →+* ℂ, ∑ j, cost (σ (t j)) ≤ H)
    (hl : ∀ v : FinPlace K, Earnings v.resPrime (fun j => v.embedding (t j)) (g v.resPrime)) :
    primeSum g ≤ H - Fintype.card ι * 0.413 := by
  have hn (j) : row (t j) 0 ≠ 0 ∧ ∀ r : ℚ, row (t j) 1 ≠ r*row (t j) 0 := by
    refine ⟨one_ne_zero,fun r => ?_⟩
    change t j ≠ (r:K)*1
    rw [mul_one]
    exact nonrational hi (hs j) r
  have hr (j) : ReadyGP (row (t j)) := by
    refine ⟨hw,h₂,?_⟩
    intro _
    change Nonempty (Split (t j / 1))
    rw [div_one]
    exact splitting hi (hs j)
  choose C hC he using fun j => total (t j)
  have hp : Total (fun v : FinPlace K => g v.resPrime * lp v) (primeSum g) :=
    total_resPrime K (hg.mul_left (fun p => log p.val))
  have hb := h.sum hn hr (hp.sub (Total.sum (s:=Finset.univ) fun j _ => hC j)) (by
    intro v
    obtain ⟨d,hd,hg'⟩ := hl v
    refine ⟨_,fun j => quote (t:=t j) (hd j),?_⟩
    rw [Finset.sum_sub_distrib,← Finset.sum_mul]
    exact sub_le_sub (mul_le_mul_of_nonneg_right hg' (lp_pos v).le) le_rfl)
  have ha' := Finset.expect_le Finset.univ_nonempty (fun σ _ => ha σ)
  rw [Finset.expect_sum_comm] at ha'
  simp_rw [← he] at ha'
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ha' hb
  linarith only [ha',hb]

local instance : Algebra.IsAlgebraic ℚ Qbar := Bridge.qbar_alg
local instance : IsAlgClosure ℚ Qbar := Bridge.qbar_algClosure

def Identifies (i t : Qbar) :=
  ∀ σ τ : Qbar →+* ℂ, σ t = τ t → σ i = τ i

private lemma totally_complex {K : Type} [Field K] {s : Shape} {w : K} (h : s.Root w) :
    IsTotallyComplex K := by
  constructor
  intro v
  refine ⟨v.embedding, fun hv ↦ ?_, v.mk_embedding⟩
  exact (h.map v.embedding).conj_ne (RingHom.congr_fun hv w)

lemma sep [IsGalois ℚ K] (f : K →+* Qbar) {i t : K} (h : Identifies (f i) (f t)) :
    Separated i t := by
  intro σ τ he
  let η : K →+* ℂ := Classical.ofNonempty
  obtain ⟨σ',hσ⟩ := Emb.exists_comp_eq f (η.comp σ.toRingEquiv.toRingHom)
  obtain ⟨τ',hτ⟩ := Emb.exists_comp_eq f (η.comp τ.toRingEquiv.toRingHom)
  have hh (x : K) : σ' (f x) = η (σ x) := DFunLike.congr_fun hσ x
  have ht (x : K) : τ' (f x) = η (τ x) := DFunLike.congr_fun hτ x
  exact η.injective ((hh i).symm.trans ((h σ' τ' (by rw [hh,ht,he])).trans (ht i)))

theorem comparison {i : Qbar} {t : ι → Qbar} {H : ℝ} {g : Nat.Primes → ℝ}
    (hi : i^2 = -1) (hs : ∀ j, Identifies i (t j)) (hg : g.HasFiniteSupport)
    (ha : ∀ σ : Qbar →+* ℂ, ∑ j, cost (σ (t j)) ≤ H)
    (hl : ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      Earnings p (fun j => σ (t j)) (g p)) :
    primeSum g ≤ H - Fintype.card ι * 0.413 := by
  obtain ⟨a,ha'⟩ := IsAlgClosed.exists_pow_nat_eq (2:Qbar) (show 0<2 by decide)
  obtain ⟨w,hw⟩ := Shape.hex.exists_root Qbar
  obtain ⟨K,_,_,_,f,hf,hK⟩ := realizationGP
    ((((Set.finite_range t).insert i).insert a).insert w)
    (Realization.suffices_boundGP .D) (sub_pos.mpr (fee_upper .D))
  obtain ⟨w',rfl⟩ := hf (Set.mem_insert _ _)
  obtain ⟨a',rfl⟩ := hf (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  obtain ⟨i',rfl⟩ := hf (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  choose z hz using fun j => hf (show t j ∈ _ from .inr (.inr (.inr ⟨j,rfl⟩)))
  have hw' : Shape.hex.Root w' := f.injective (by simpa [Shape.Root] using hw)
  refine in_field (t:=z) (i:=i') (hK (totally_complex hw'))
    (f.injective (by rw [map_pow,map_neg,map_one,hi])) ⟨w',hw'⟩
    ⟨a',f.injective (by rw [map_pow,map_ofNat,ha'])⟩ ?_ hg ?_ ?_
  · exact fun j => sep f (by rw [hz]; exact hs j)
  · intro σ
    obtain ⟨τ,rfl⟩ := Emb.exists_comp_eq f σ
    simpa only [RingHom.comp_apply,hz] using ha τ
  intro v
  obtain ⟨τ,hτ⟩ := Emb.exists_comp_eq f v.embedding
  rw [← hτ]
  simpa only [RingHom.comp_apply,hz] using hl v.resPrime τ

end SquareProfile
end
