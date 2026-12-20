import Conjectures.MathEncyclopedia.TransGammaReciprocal.Charts

-- SPDX-License-Identifier: Apache-2.0
/-!
# Regular differentials and their chart primitives

With z = xⁿ the differential is xᵃ yᵇ dz / (xⁿ yⁿ).
Swapping the coordinates changes its sign and exchanges the exponents.
-/

noncomputable section
namespace GammaReciprocal
open Complex Set Filter Topology
open OAI.NumberTheory.Transcendence Analytic Curves
open KaehlerDifferential

private theorem single_on_open {X : Type} [TopologicalSpace X] [Plots X] [IsAnalyticCurve X]
    {U : Set X} (hu : IsOpen U) (ω : OneForm X) (f : X → ℂ)
    (hd : ∀ (p : ℂ → X) z, p z ∈ U → HolAt p z →
      HasDerivAt (fun t => f (p t)) (ω.eval p z) z)
    {x y : X} (γ : Path x y) (hγ : ∀ t, γ t ∈ U) :
    iteratedIntegral (.mk γ) [ω] = f y - f x := by
  have := IsAnalyticCurve.of_isOpen hu
  let j : C(U,X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hj (w) : HolAt j w := regAt_subtype_val
  have aux {u v : U} (δ : πpath u v) :
      iteratedIntegral (δ.map j) [ω] = f (j v) - f (j u) := by
    rw [iteratedIntegral_map _ _ hj]
    simp only [List.map_cons, List.map_nil]
    revert v
    apply PathFn.unique_all
    · simp
    · intro v η
      refine ⟨_, single_deriv .., ⟨fun w => f (j w) - f (j u),
        ⟨_,univ_mem,fun _ _ _ => rfl⟩,?_⟩⟩
      intro p z _ hp
      rw [OneForm.pull_eval _ _ _ hp]
      exact (hd (j ∘ p) z (p z).property ((hj _).comp hp)).sub_const _
  let u : U := ⟨x,by simpa using hγ 0⟩
  let v : U := ⟨y,by simpa using hγ 1⟩
  let δ : Path u v := ⟨⟨_, γ.continuous.subtype_mk hγ⟩,Subtype.ext γ.source,Subtype.ext γ.target⟩
  exact aux (.mk δ)

variable {n a b : ℕ} {k A : Type} [Field k] [CommRing A] [Algebra k A] [Algebra k ℂ]

namespace Model
variable (m : Model n k A)

def form (a b : ℕ) : Ω[A⁄k] :=
  (m.x^a * m.y^b * Ring.inverse (m.x^n * m.y^n)) • D k A (m.x^n)

lemma swap_form (a b : ℕ) : m.swap.form b a = -m.form a b := by
  have hd : D k A (m.y^n) = - D k A (m.x^n) := by
    rw [eq_neg_iff_add_eq_zero, ← map_add, add_comm, m.eq, Derivation.map_one_eq_zero]
  change (m.y^b * m.x^a * Ring.inverse (m.y^n * m.x^n)) • D k A (m.y^n) = _
  rw [hd, smul_neg, mul_comm (m.y^b), mul_comm (m.y^n)]
  rfl

def first (a b : ℕ) (p : Points k A) := m.tag p ^ b * prim n a b (p m.x)

lemma eval_form (a b : ℕ) {p : ℂ → Points k A} {z : ℂ} (hp : HolAt p z) :
    (oneForm (algebraMap k ℂ) (m.form a b)).eval p z =
      (p z m.x ^ a * p z m.y ^ b / (p z m.x ^ n * p z m.y ^ n)) *
      ((n:ℂ) * (p z m.x)^(n-1) * deriv (fun t => p t m.x) z) := by
  have hI : p z (Ring.inverse (m.x^n * m.y^n)) = (p z m.x ^ n * p z m.y ^ n)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_pow, ← map_pow, ← map_mul, ← map_mul,
      Ring.inverse_mul_cancel _ ((m.ux.pow n).mul (m.uy.pow n)), map_one]
  rw [form, oneForm_eval_smul, oneForm_eval_D _ hp]
  simp only [map_mul, map_pow, hI, div_eq_mul_inv]
  rw [deriv_fun_pow (analytic_eval hp m.x).differentiableAt]

lemma diff_simp (hn : 0 < n) (ha : 0 < a) (b : ℕ) (p : Points k A) :
    m.tag p ^ b * diff n a b (p m.x) =
      p m.x ^ a * p m.y ^ b / (p m.x ^ n * p m.y ^ n) *
      ((n:ℂ) * p m.x ^ (n-1)) := by
  have hx := m.nx p
  have hy := m.ny p
  rw [diff, m.sub, show p m.x ^ a = p m.x ^ (a-1) * p m.x by
    rw [← pow_succ, Nat.sub_add_cancel ha]]
  have he : p m.x ^ (n-1) = p m.x^n / p m.x := by
    rw [eq_div_iff hx, ← pow_succ, Nat.sub_add_cancel hn]
  rw [he]
  have ht := congrArg (fun z : ℂ => z^b) (m.tag_mul hn p)
  simp only [mul_pow] at ht
  field_simp
  linear_combination (n:ℂ) * ht

variable [IsAnalyticCurve (Points k A)]

theorem on_patch (hn : 0 < n) (ha : 0 < a) (b : ℕ) {u : ℂ}
    {p q : Points k A} (γ : Path p q) (hγ : ∀ t, γ t ∈ m.patch u) :
    regularWord (.mk γ) [m.form a b] = m.first a b q - m.first a b p := by
  have hp : p ∈ m.patch u := by simpa using hγ 0
  have hq : q ∈ m.patch u := by simpa using hγ 1
  rw [first, first, hp.2, hq.2]
  apply single_on_open (m.patch_open hn u) (oneForm (algebraMap k ℂ) (m.form a b))
    (fun w => u^b * prim n a b (w m.x)) _ γ hγ
  intro v z hz hv
  have h := ((prim_deriv hn a b hz.1).comp z
    (analytic_eval hv m.x).differentiableAt.hasDerivAt).const_mul (u^b)
  rw [eval_form m a b hv, ← hz.2, ← mul_assoc ((v z m.x)^a * (v z m.y)^b / _),
    ← m.diff_simp hn ha b, mul_assoc, hz.2]
  exact h

theorem on_other (hn : 0 < n) (a : ℕ) (hb : 0 < b) {u : ℂ}
    {p q : Points k A} (γ : Path p q) (hγ : ∀ t, γ t ∈ m.swap.patch u) :
    regularWord (.mk γ) [m.form a b] = -(m.swap.first b a q - m.swap.first b a p) := by
  rw [← m.swap.on_patch hn hb a γ hγ, m.swap_form]
  have h := map_neg (regularWord.slot (.mk γ) [] []) (m.form a b)
  simpa only [regularWord.slot_apply, List.nil_append, neg_neg] using
    (congrArg Neg.neg h).symm

end Model
end GammaReciprocal
