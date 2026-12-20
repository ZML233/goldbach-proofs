import Conjectures.MathEncyclopedia.TransCatalan.Descent
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part098Proof

-- SPDX-License-Identifier: Apache-2.0
/-!
Specialize the comparison matrices jointly. This is the argument of
OpenAI's MixedTate.Hoffman.Arithmetic.arrows_joint (Apache-2.0),
with the embedding of the 2-adic integers left as a parameter.
-/
noncomputable section
namespace CatalanProof
open Matrix
open OAI.NumberTheory.Transcendence Drive Groups MixedTate.Hoffman.Arithmetic

variable {A B : Type} [DecidableEq A] [Fintype A] [DecidableEq B] [Fintype B]

abbrev proj2 : ZHat →+* ℤ_[2] := ZHat.proj two

def Action (V : Vertex K A) (s : GK K) (e : ℤ_[2] →+* ℂ) (G : Graph) : Prop :=
  ∀ i j, G.edge (V.P.val i j)
    ((V.P * GeneralLinearGroup.map (e.comp proj2) (V.gal s)).val i j)

theorem joint (cl : Drive.Closure) (d : LoopD.DQual)
    (V : Vertex K A) (U : Vertex K B)
    (h : V.Ready False) (h' : U.Ready False)
    (hc : Continuous V.gal) (hc' : Continuous U.gal)
    (s : GK K) (e : ℤ_[2] →+* ℂ) :
    ∃ G, Action V s e G ∧ Action U s e G := by
  obtain ⟨G, hG⟩ := Graph.exists_of_rel (fun p hp => d.rat (V.sum U) (h.sum h')
    (Vertex.continuous_gal_sum hc hc') p hp two e s)
  have ha : Action (V.sum U) s e G := fun i j => hG (i,j)
  unfold Action at ha
  rw [Vertex.sum_P, Vertex.sum_gal, map_glSum, ← map_mul] at ha
  exact ⟨G, fun i j => ha (.inl i) (.inl j), fun i j => ha (.inr i) (.inr j)⟩

private theorem alg_edge {a b : ℂ} (G : Graph) (hab : G.edge a b)
    (h : IsAlgebraic ℚ a) : IsAlgebraic ℚ b := by
  obtain ⟨p, hp, ha⟩ := h
  refine ⟨p, hp, G.eq_zero ?_⟩
  rw [← ha]
  clear hp ha
  induction p using Polynomial.induction_on' with
  | add p q ih jh => rw [map_add, map_add]; exact G.add ih jh
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simpa using G.mul (G.rat c) (G.pow hab n)

def difference (V : Vertex K A) (s : GK K) (v : A → ℤ) : A → ℤ_[2] :=
  (V.gal s).val.map proj2 *ᵥ (fun i => (v i : ℤ_[2])) -
    fun i => (v i : ℤ_[2])

/-- Read a linear combination of columns with integer coefficients. -/
theorem Action.column {V : Vertex K A} {s : GK K} {e : ℤ_[2] →+* ℂ} {G : Graph}
    (h : Action V s e G) (v : A → ℤ) (i : A) :
    G.edge ((V.P.val *ᵥ (fun j => (v j : ℂ))) i)
      ((V.P.val *ᵥ (fun j => (v j : ℂ))) i + (V.P.val *ᵥ (e ∘ difference V s v)) i) := by
  let M := GeneralLinearGroup.map (e.comp proj2) (V.gal s)
  have hd : e ∘ difference V s v =
      M.val *ᵥ (fun j => (v j : ℂ)) - fun j => (v j : ℂ) := by
    funext k
    simp only [difference, Function.comp_apply, Pi.sub_apply, map_sub, map_intCast,
      mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, M,
      GeneralLinearGroup.map_apply, RingHom.comp_apply]
  rw [hd, mulVec_sub, mulVec_mulVec, Pi.sub_apply, add_sub_cancel]
  exact G.sum _ (fun j => G.mul (h i j) (G.int (v j)))

private lemma four (G : Graph) : G.edge 4 4 := by simpa using G.int 4

/-- The two weight-one path entries are rational multiples of the
Tate period. Thus the first three coordinates of the difference vanish. -/
theorem Action.pair {V : Vertex K W} {s : GK K} {e : ℤ_[2] →+* ℂ} {G : Graph}
    (h : Action V s e G) (ht : G.edge tatePeriod tatePeriod)
    {v : W → ℤ} (hc : Comparison V.P.val v) :
    let J := (V.P.val *ᵥ (fun j => (v j : ℂ))) pairW
    G.edge J (J + tatePeriod ^ 2 * e (difference V s v pairW)) := by
  let x := e ∘ difference V s v
  have hn : (V.P.val *ᵥ x) nilW = 0 := by
    have a := h.column v nilW
    rw [hc.nil] at a
    exact add_eq_left.mp (G.uniq a G.one)
  have hs (b : Bool) : (V.P.val *ᵥ x) (singleW b) = 0 := by
    obtain ⟨n,he⟩ := hc.single b
    have a := G.mul (four G) (h.column v (singleW b))
    have u := G.mul (G.int n) ht
    rw [he] at a
    have eq := G.uniq a u
    rw [← he] at eq
    exact add_eq_left.mp (mul_left_cancel₀ (by norm_num : (4:ℂ) ≠ 0) eq)
  have a := h.column v pairW
  rw [hc.last x hn hs] at a
  exact a

set_option maxHeartbeats 700000 in
theorem contradiction_of_edges (ht : Transcendental ℚ tatePeriod)
    {V : Vertex K W} {v : W → ℤ} (hc : Comparison V.P.val v) (s : GK K)
    (k : ℤ_[2]) (hk : PadicInt.toZMod k ≠ 0)
    (h : ∀ e : ℤ_[2] →+* ℂ, ∃ G, Action V s e G ∧ G.edge tatePeriod tatePeriod ∧
      G.edge ell (ell + tatePeriod * e k)) : Transcendental ℚ value := by
  intro ha
  let d := difference V s v pairW
  apply parity k d hk
  apply descent ht
  intro e
  obtain ⟨G, hV, hT, hL⟩ := h e
  let J := (V.P.val *ᵥ (fun j => (v j : ℂ))) pairW
  have hj : G.edge J (J + tatePeriod ^ 2 * e d) := hV.pair hT hc
  have twoE : G.edge 2 2 := by simpa using G.int 2
  have hg := G.add (G.mul twoE hj) (G.neg (G.mul hT hL))
  have h2 : IsAlgebraic ℚ (2 : ℂ) := by simpa using (isAlgebraic_natCast (R := ℚ) (A := ℂ) 2)
  have hv : IsAlgebraic ℚ (value : ℂ) := ha.algHom Complex.ofRealHom.toRatAlgHom
  have hJ : IsAlgebraic ℚ (2*J + -(tatePeriod * ell)) := by
    have he : J - tatePeriod / 2 * ell = -2 * Complex.I * value := hc.pair
    rw [show 2*J + -(tatePeriod * ell) = 2 * (-2 * Complex.I * value) by linear_combination 2*he]
    exact h2.mul ((h2.neg.mul algI).mul hv)
  have hd := (alg_edge G hg hJ).sub hJ
  convert hd using 1
  rw [map_sub, map_mul, map_ofNat]
  ring

end CatalanProof
