import Conjectures.MathEncyclopedia.TransCatalan.Transfer

-- SPDX-License-Identifier: Apache-2.0
/-!
The Kummer frame on the multiplicative group and the ordinary path
frame are both defined over the Gaussian rationals. They are ready
for the same specialization since this field is dense in ℂ.
-/
noncomputable section
namespace CatalanProof
open Matrix
open OAI.NumberTheory.Transcendence Curves Drive MixedTate.Hoffman.Arithmetic

abbrev UIdx := Word Unit 1

private theorem kummer_entries (V : Vertex K UIdx) (s : GK K)
    (hs : ∀ n, modCyc n s.val = 1)
    (hk : logData.kum 2 s () ≠ 0)
    (hg : ∀ (n : ℕ) [NeZero n],
      (GeneralLinearGroup.map (ZHat.mod n) (V.gal s)).val =
        Matrix.reindex GM.wordEquiv GM.wordEquiv
          !![(modCyc n s.val).val, logData.kum n s (); 0, 1]) :
    proj2 ((V.gal s).val GM.letter GM.letter) = 1 ∧
    proj2 ((V.gal s).val GM.empty GM.letter) = 0 ∧
    proj2 ((V.gal s).val GM.empty GM.empty) = 1 ∧
    PadicInt.toZMod (proj2 ((V.gal s).val GM.letter GM.empty)) ≠ 0 := by
  have entry (n : ℕ) [NeZero n] (f : ℤ_[2] →+* ZMod n) (i j : UIdx) :
      f (proj2 ((V.gal s).val i j)) =
        !![(1 : ZMod n), logData.kum n s (); 0, 1]
          (GM.wordEquiv.symm i) (GM.wordEquiv.symm j) := by
    erw [← RingHom.comp_apply, ZHat.eq_mod n (f.comp proj2), ← GeneralLinearGroup.map_apply, hg, hs]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply PadicInt.ext_of_toZModPow.mp
    intro n
    rw [entry (2^n), map_one]
    simp
  · apply PadicInt.ext_of_toZModPow.mp
    intro n
    rw [entry (2^n), map_zero]
    simp
  · apply PadicInt.ext_of_toZModPow.mp
    intro n
    rw [entry (2^n), map_one]
    simp
  · rw [entry 2]
    simpa using hk

private theorem log_edges (V : Vertex K UIdx) (s : GK K)
    (hp : V.P = (GM.matrix ell).P)
    (hl : proj2 ((V.gal s).val GM.letter GM.letter) = 1)
    (hz : proj2 ((V.gal s).val GM.empty GM.letter) = 0)
    (hr : proj2 ((V.gal s).val GM.empty GM.empty) = 1)
    (e : ℤ_[2] →+* ℂ) (G : Graph) (h : Action V s e G) :
    G.edge tatePeriod tatePeriod ∧
      G.edge ell (ell + tatePeriod * e (proj2 ((V.gal s).val GM.letter GM.empty))) := by
  constructor
  · have a := h GM.letter GM.letter
    rw [hp, Units.val_mul, Matrix.mul_apply, GM.sumWord] at a
    simpa [GM.matrix_apply, GeneralLinearGroup.map_apply, RingHom.comp_apply, hl, hz] using a
  · have a := h GM.letter GM.empty
    rw [hp, Units.val_mul, Matrix.mul_apply, GM.sumWord] at a
    simpa [GM.matrix_apply, GeneralLinearGroup.map_apply, RingHom.comp_apply, hr, add_comm] using a

theorem combine (ct : CurveTopo) (pf : Curves.Perfect) (fl : FreeLine)
    (pg : ProGalois) (cl : Drive.Closure) (cr : CoverReady False)
    (d : LoopD.DQual) (ht : Transcendental ℚ tatePeriod) :
    Transcendental ℚ value := by
  obtain ⟨x,y,hx,hy⟩ := ordinary_endpoints
  obtain ⟨b,v,hv⟩ := comparison_exists ct pf fl _ _ hx hy
  let F : PathFrame K L.R Bool := ⟨x, y, b, poleDlog poles, poleDlog_basis poles inc⟩
  obtain ⟨s,hs,hk⟩ := odd_kummer
  have ne : logData.alpha () ≠ 1 := by
    change 1 + j ≠ (1 : qbar)
    exact fun h => Complex.I_ne_zero (congrArg qbar.val (add_eq_left.mp h))
  obtain ⟨U, -, -, -, hp, hg⟩ := GM.exists_frame logData () (fun h => (ne h).elim)
  obtain ⟨hl,hz,hr,hodd⟩ := kummer_entries (U.vertex 1) s hs hk (fun n _ => hg n s)
  refine contradiction_of_edges ht (V := F.vertex 2) (v := v) hv s _ hodd ?_
  intro e
  have hd := dense_of_I_mem memI
  have hF : (F.vertex 2).Ready False := CoverReady.ready hd (Cover.unit L) F 2
  have hU : (U.vertex 1).Ready False := CoverReady.ready hd (Cover.unit (GM.line K)) U 1
  obtain ⟨G,hG,hG'⟩ := joint cl d _ _ hF hU (F.continuous_gal 2) (U.continuous_gal 1) s e
  exact ⟨G, hG, log_edges _ _ hp hl hz hr e G hG'⟩
end CatalanProof
