import Conjectures.MathEncyclopedia.TransCatalan.Path
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part061Horizontal
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part062ModCyc

-- SPDX-License-Identifier: Apache-2.0
/-!
The square root of 1+i detects a commutator. If r² = 1+i and c is complex
conjugation, then c(r)/r is a primitive eighth root of unity. An element
acting by the fifth power negates this quotient while fixing i.
-/
noncomputable section
namespace CatalanProof
open Complex IntermediateField
open OAI.NumberTheory.Transcendence Arith.Local PadicLogarithms

abbrev K : IntermediateField ℚ ℂ := ℚ⟮I⟯

theorem algI : IsAlgebraic ℚ I :=
  IsAlgebraic.of_pow (n := 2) (by decide) (by rw [I_sq]; exact isAlgebraic_one.neg)

instance nf : NumberField K := by
  have : FiniteDimensional ℚ K := adjoin.finiteDimensional algI.isIntegral
  exact NumberField.of_module_finite ℚ _

theorem memI : I ∈ K := mem_adjoin_simple_self _ _

def j : qbar := ⟨I, mem_algebraicClosure_iff.mpr algI⟩

lemma j_sq : j ^ 2 = -1 := Subtype.ext I_sq

lemma one_add_I_ne : 1 + I ≠ 0 := by
  intro h
  simpa using congrArg Complex.re h

def logData : LogData K Unit where
  alpha _ := 1+j
  mem _ := K.add_mem K.one_mem memI
  ell _ := ell
  exp_ell _ := exp_log one_add_I_ne

private lemma fixes (s : GQ) (h : s j = j) : s ∈ GK K := by
  have e : s.toAlgHom.comp (inclQbar K) = inclQbar K := by
    apply adjoin_algHom_ext
    rintro _ rfl
    exact h
  exact (mem_GK_iff_incl K).mpr fun x => DFunLike.congr_fun e x

private lemma moves (r : qbar) (hr : r^2 = 1+j) (hr0 : r ≠ 0) :
    ∃ s : GK K, (∀ n : ℕ, modCyc n s.val = 1) ∧ s.val r ≠ r := by
  let c : GQ := galRes (Complex.conjAe.restrictScalars ℚ)
  have cj : c j = -j := by
    apply Subtype.ext
    rw [show c = _ from rfl, coe_galRes]
    exact conj_I
  let five : (ZMod 8)ˣ := ⟨5,5,by decide,by decide⟩
  obtain ⟨g,hg⟩ := modCyc_surjective 8 five
  have fifth (u : qbar) (hu : u^8 = 1) : g u = u^5 := by
    rw [modCyc_spec g hu, hg]
    rfl
  have pow4 : j^4 = 1 := by rw [show 4 = 2*2 from rfl, pow_mul, j_sq]; norm_num
  have gj : g j = j := by
    rw [fifth _ (by rw [show 8 = 4*2 from rfl, pow_mul, pow4, one_pow])]
    rw [show 5 = 4+1 from rfl, pow_succ, pow4, one_mul]
  let u := c r / r
  have u2 : u^2 = -j := by
    rw [show u = c r / r from rfl, div_pow, div_eq_iff (pow_ne_zero _ hr0)]
    rw [← map_pow, hr, map_add, map_one, cj]
    linear_combination j_sq
  have u4 : u^4 = -1 := by rw [show 4 = 2*2 from rfl, pow_mul, u2, neg_sq, j_sq]
  have gu : g u = -u := by
    rw [fifth _ (by rw [show 8 = 4*2 from rfl, pow_mul, u4]; norm_num)]
    rw [show 5 = 4+1 from rfl, pow_succ, u4, neg_one_mul]
  have egr : g r = r ∨ g r = -r := sq_eq_sq_iff_eq_or_eq_neg.mp (by
    rw [← map_pow, hr, map_add, map_one, gj])
  have ncomm : g (c r) ≠ c (g r) := by
    intro he
    have h : g u = u := by
      unfold u
      rw [map_div₀, he]
      rcases egr with e|e <;> simp [e]
    have hu : u ≠ 0 := div_ne_zero ((map_ne_zero c).mpr hr0) hr0
    apply hu
    have heq := gu.symm.trans h
    apply mul_left_cancel₀ (by norm_num : (2 : qbar) ≠ 0)
    linear_combination -heq
  let s : GQ := (c*g)⁻¹ * (g*c)
  have sj : s j = j := by
    change (c*g).symm (g (c j)) = j
    rw [cj, map_neg, gj, ← cj, ← show (c*g) j = c j by change c (g j) = _; rw [gj]]
    exact (c*g).symm_apply_apply j
  refine ⟨⟨s, fixes s sj⟩, ?_, ?_⟩
  · intro n
    change modCyc n s = 1
    rw [show s = (c*g)⁻¹ * (g*c) from rfl, map_mul, map_inv, map_mul, map_mul, mul_comm
      (modCyc n c), inv_mul_cancel]
  · intro e
    have he : (c*g).symm (g (c r)) = r := e
    exact ncomm ((c*g).symm_apply_eq.mp he)

theorem odd_kummer :
    ∃ s : GK K, (∀ n : ℕ, modCyc n s.val = 1) ∧ logData.kum 2 s () ≠ 0 := by
  obtain ⟨s, hs, hr⟩ := moves (logData.root 2 ()) (logData.root_pow 2 ())
    (logData.root_ne_zero _ _)
  refine ⟨s, hs, fun h => hr ?_⟩
  rw [logData.gal_root 2 s (), h, AddChar.map_zero_eq_one, mul_one]

end CatalanProof
