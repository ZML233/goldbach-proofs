import Conjectures.MathEncyclopedia.TransCatalan.Kummer

-- SPDX-License-Identifier: Apache-2.0
/-!
Ordinary paths on the twice punctured line. We only need integrality
of the Betti column and the diagonal blocks of its comparison matrix.
-/

noncomputable section
namespace CatalanProof
open Complex Matrix
open OAI.NumberTheory.Transcendence Curves

abbrev W := Word Bool 2
def nilW : W := ⟨[], by simp⟩
def singleW (b : Bool) : W := ⟨[b], by simp⟩
def pairW : W := ⟨[false,true], le_rfl⟩

def poles : Bool ↪ K where
  toFun b := if b then 1 else 0
  inj' := by intro i j h; cases i <;> cases j <;> simp_all

abbrev inc : K →+* ℂ := algebraMap K ℂ
abbrev L := poleLine poles
abbrev X := Sol inc L.R
abbrev basePt := Sol (RingHom.id K) L.R
abbrev cp := poleMap poles inc

@[simp] lemma cp0 : cp false = 0 := by rfl
@[simp] lemma cp1 : cp true = 1 := by rfl

theorem ordinary_endpoints :
    ∃ x y : basePt, (poleEquiv poles inc (x.map inc)).val = -I ∧
                        (poleEquiv poles inc (y.map inc)).val = I := by
  have aux (z : ℂ) (hz : z ∈ K) (h : z ≠ 0) (h' : z ≠ 1) :
      ∃ x : basePt, (poleEquiv poles inc (x.map inc)).val = z := by
    let a : K := ⟨z,hz⟩
    have ha (i : Bool) : IsUnit (a - RingHom.id K (poles i)) := by
      refine (sub_ne_zero.mpr ?_).isUnit
      intro e
      have e' : z = cp i := congrArg inc e
      cases i
      · rw [cp0] at e'; exact h e'
      · rw [cp1] at e'; exact h' e'
    refine ⟨polePt poles (RingHom.id K) a ha, ?_⟩
    change inc (polePt poles (RingHom.id K) a ha L.t) = z
    rw [polePt_t]
    rfl
  obtain ⟨x,hx⟩ := aux (-I) (K.neg_mem memI) (neg_ne_zero.mpr I_ne_zero)
    (fun e => by simpa using congrArg Complex.re e)
  obtain ⟨y,hy⟩ := aux I memI I_ne_zero (fun e => by simpa using congrArg Complex.re e)
  exact ⟨x,y,hx,hy⟩

/-- Only the entries seen by the chosen path are specified. -/
structure Comparison (P : Matrix W W ℂ) (v : W → ℤ) : Prop where
  triangular (i j : W) : i.val.length ≤ j.val.length →
    P i j = if i = j then tatePeriod ^ i.val.length else 0
  nil : (P *ᵥ (fun i => (v i : ℂ))) nilW = 1
  single (b : Bool) : ∃ n : ℤ,
    4 * (P *ᵥ (fun i => (v i : ℂ))) (singleW b) = n * tatePeriod
  pair : (P *ᵥ (fun i => (v i : ℂ))) pairW - tatePeriod / 2 * ell = -2 * I * value

private theorem zipped (f : Bool → Bool → ℂ)
    (hf : ∀ i j, f i j = if i = j then tatePeriod else 0)
    (l m : List Bool) (h : l.length = m.length) :
    (List.zipWith f l m).prod = if l = m then tatePeriod ^ l.length else 0 := by
  induction l generalizing m with
  | nil => cases m <;> simp_all
  | cons i l ih =>
    cases m with
    | nil => simp at h
    | cons j m =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      rw [List.zipWith_cons_cons, List.prod_cons, hf, ih m h]
      by_cases e : i = j
      · simp [e, pow_succ', mul_ite]
      · simp [e]

private lemma single_torsion {x y : poleDomain cp} (γ : πpath x y)
    (hx : (x : ℂ) = -I) (hy : (y : ℂ) = I) (b : Bool) :
    ∃ n : ℤ, 4 * iteratedIntegral γ [poleForm cp b] = n * tatePeriod := by
  apply Complex.exp_eq_one_iff.mp
  have h (a : ℂ) : exp (4*a) = exp a ^ 4 := by simpa using Complex.exp_nat_mul a 4
  rw [h, exp_single_pole, hx, hy]
  have h4 : I ^ 4 = 1 := by rw [show 4 = 2*2 from rfl, pow_mul, I_sq]; norm_num
  cases b
  · rw [cp0, sub_zero, sub_zero, div_pow, Even.neg_pow (by decide : Even 4), h4, div_one]
  · rw [cp1, show (I - 1) / (-I - 1) = -I by
      rw [div_eq_iff (by intro he; simpa using congrArg Complex.re he)]
      linear_combination -I_sq]
    rw [Even.neg_pow (by decide : Even 4), h4]

theorem comparison_exists (ct : CurveTopo) (pf : Curves.Perfect) (fl : FreeLine) (x y : X)
    (hx : (poleEquiv poles inc x).val = -I) (hy : (poleEquiv poles inc y).val = I) :
    ∃ (b : PathBasis X Bool) (v : W → ℤ),
      Comparison (b.compGL (poleDlog poles) 2 x y).val v := by
  obtain ⟨b, hb⟩ := poleLine_normal poles inc
  obtain ⟨γ, -, hγ⟩ := path_values cp0 cp1 hx hy
  obtain ⟨δ, hδ⟩ := (PathBasis.viaHomeo (poleEquiv poles inc) x y).surjective γ
  let v := (b.betti ℤ 2 δ).coeff
  have hω := poleDlog_basis poles inc
  have hcol (w : W) :
      ((b.compGL (poleDlog poles) 2 x y).val *ᵥ (fun i => (v i : ℂ))) w =
        iteratedIntegral γ (w.val.map (poleForm cp)) := by
    have hc : (fun i => (v i : ℂ)) = (b.betti ℂ 2 δ).coeff := by
      rw [← b.map_betti (Int.castRingHom ℂ)]
      funext i
      simp only [v, Series.coeff_eq, Series.map_apply, Int.coe_castRingHom]
    rw [hc, b.compGL_betti hω, ← poleHolonomy_map poles, Series.coeff_eq]
    change δ.map (poleEquiv poles inc : C(X, poleDomain cp)) = γ at hδ
    rw [hδ, poleHolonomy, holonomy_apply _ _ w.isLe]
  refine ⟨b, v, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    rcases hij.eq_or_lt with he|hlt
    · rw [b.compGL_leading hω _ _ _ _ _ he, zipped _ (hb x) _ _ he]
      simp only [BWord.ext_iff]
    · rw [b.compGL_triangular hω _ _ _ _ _ hlt, ite_eq_right (by rintro rfl; exact lt_irrefl _ hlt)]
  · rw [hcol nilW]
    exact iteratedIntegral_nil γ
  · intro a
    rw [hcol]
    exact single_torsion γ hx hy a
  · rw [hcol]
    exact hγ
end CatalanProof
