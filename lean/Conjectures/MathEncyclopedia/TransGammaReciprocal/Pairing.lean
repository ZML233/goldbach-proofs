import Conjectures.MathEncyclopedia.TransGammaReciprocal.Transfer

-- SPDX-License-Identifier: Apache-2.0
/-!
# Complementary beta values specialize with conjugate multipliers

We evaluate on two columns obtained from the same integral loop and
the same Galois element. Their coordinates are conjugate because
the embeddings of the 2-adic integers are conjugate.
-/

noncomputable section
namespace GammaReciprocal
open Matrix KaehlerDifferential
open OAI.NumberTheory.Transcendence Curves Drive MixedTate.Hoffman.Arithmetic
open scoped ComplexConjugate

def Paired (G H : Graph) (z w : ℂ) : Prop :=
  ∃ c : ℂ, G.edge z (z*c) ∧ H.edge w (w*conj c)

variable {K : IntermediateField ℚ ℂ} {G H : Graph} {n a b : ℕ}

private theorem strip_factor {d z X : ℂ} (hfix : Fixes K G)
    (hd : d ∈ K) (hd0 : d ≠ 0) (hz : z ≠ 0) (h : G.edge (d*z) X) :
    G.edge z (z * (X/z/d)) := by
  have he := G.mul (hfix (K.inv_mem hd)) h
  rw [← mul_assoc, inv_mul_cancel₀ hd0, one_mul] at he
  rwa [show z * (X/z/d) = d⁻¹ * X by field_simp]

private theorem factor_mem {ζ : ℂ} (hζ : ζ ∈ K) (a b : ℕ) : factor ζ a b ∈ K :=
  K.mul_mem (K.sub_mem (K.pow_mem hζ a) K.one_mem) (K.sub_mem K.one_mem (K.pow_mem hζ b))

private theorem factor_ne {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (ha : 0 < a) (han : a < n) (hb : 0 < b) (hbn : b < n) : factor ζ a b ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt ha.ne' han))
    (sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt hb.ne' hbn).symm)

variable {A : Type} [CommRing A] [Algebra K A] [SmoothCurve K A]
  {α : Type} [Fintype α] [DecidableEq α]
  (B : PathBasis (Points K A) α) {ω : α → Ω[A⁄K]} (hw : IsFormBasis ω)
  {x : Points K A}

private theorem reading_edge {M : Matrix (Word α 1) (Word α 1) ℂ}
    (hfix : Fixes K G) (h : ∀ i j, G.edge ((B.compGL ω 1 x x).val i j)
      (((B.compGL ω 1 x x).val * M) i j))
    (γ : πpath x x) (w : Ω[A⁄K]) :
    G.edge (regularWord γ [w])
      (reading hw w (B.compGL ω 1 x x).val (M *ᵥ (B.betti ℂ 1 γ).coeff)) := by
  rw [← reading_loop B hw w γ, ← reading_mul, reading_apply, reading_apply]
  apply G.sum
  intro i
  refine G.mul (hfix (Subtype.property _)) ?_
  simp only [mulVec, dotProduct]
  apply G.sum
  intro j
  exact G.mul (h _ _) (by rw [real_betti B γ j]; exact G.int _)

include hw

set_option maxHeartbeats 600000 in
theorem paired_beta (m : Model n K A) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (hz : ζ ∈ K)
    (hx : x ∈ m.patch 1) (hx' : x ∈ m.swap.patch 1)
    (V : Vertex K (Word α 1)) (hP : V.P = B.compGL ω 1 x x)
    {s : GK K} {e : ℤ_[2] →+* ℂ} (hG : Fixes K G) (hH : Fixes K H)
    (aG : Action V s e G) (aH : Action V s ((starRingEnd ℂ).comp e) H)
    (ha : 0 < a) (han : a < n) (hb : 0 < b) (hbn : b < n) :
    Paired G H (beta n a b) (beta n (n-a) (n-b)) := by
  have hn := ha.trans han
  have ha' := Nat.sub_pos_of_lt han
  have hb' := Nat.sub_pos_of_lt hbn
  have : CurveTopo := CurveTopo.assembled
  have : IsAnalyticCurve (Points K A) := analyticCurve
  obtain ⟨γ,hγ⟩ := m.circuit hn hζ.pow_eq_one hx hx'
  unfold Action at aG aH
  rw [hP] at aG aH
  have h₁ := reading_edge B hw (M := motion V s e) hG aG γ (m.form a b)
  have h₂ := reading_edge B hw (M := motion V s ((starRingEnd ℂ).comp e)) hH aH γ
    (m.form (n-a) (n-b))
  rw [hγ _ _ ha hb] at h₁
  rw [hγ _ _ ha' hb', motion_conj V s e _ (conj_betti B γ)] at h₂
  have h₃ := strip_factor hG (factor_mem hz a b) (factor_ne hζ ha han hb hbn)
    (beta_ne hn ha hb) h₁
  refine ⟨_, h₃, ?_⟩
  rw [map_div₀, conj_factor hn hζ.pow_eq_one han.le hbn.le,
    conjugate_columns B hw (x := x) _ _ _ _ (m.complementary ha han hb hbn)]
  exact strip_factor hH (factor_mem hz _ _)
    (factor_ne hζ ha' (by omega) hb' (by omega)) (beta_ne hn ha' hb') h₂

end GammaReciprocal
