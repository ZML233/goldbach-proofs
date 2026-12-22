import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A096Waves
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A097MarkedGraph
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A098Mellin

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.MarkedGraph.Branches
/- Modified for complex arrays, flexible growth and the prover 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
/-! # Putting the vertical reduction on the terminal scale -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace ArrayChowla.Terminal

open Levels Ladder Law MarkedGraph Real


variable {a b B C : ℝ} {j : ℕ} {D : Scene}


open Direct


variable {s d k : ℕ} {G : Geometry s d}

/-- A nonabelian outcome cannot occur in step zero or one. -/
theorem step_two_of_nonabelian (hna : ¬ ∀ x y : G.L, ⁅x,y⁆ = 0) : 2 ≤ s := by
  by_contra! hl
  apply hna
  intro x y
  have hx : x ∈ G.model.filtration.layer 1 := by simp [G.model.filtration.one_eq_top]
  have hy : y ∈ G.model.filtration.layer 1 := by simp [G.model.filtration.one_eq_top]
  have hxy : ⁅x,y⁆ ∈ G.model.filtration.layer (1+1) := G.model.filtration.lie_mem hx hy
  have ht : ⁅x,y⁆ ∈ G.model.filtration.layer (s+1) :=
    G.model.filtration.antitone (by omega) hxy
  rw [G.model.filtration.terminal,Submodule.mem_bot] at ht
  exact ht

/-- The scalar choice is stated at positive degree even in step zero. -/
def ScalarBlocks (D : Scene) (s k : ℕ) : Prop :=
  D.Many (boost D.x k)
    (fun u f => ∃ P, Abelian.Test (s+1) D.h u (boost D.x k) P f)

def VerticalBlocks (D : Scene) (G : Geometry s d) (k : ℕ) : Prop :=
  D.Many (boost D.x k)
    (fun u f => ∃ T : Nil G, Native G D.h (log (boost D.x k)) u f T ∧ VerticalTest T)

private theorem vertical_blocks_of {p : ℝ} (hp : p ≤ log (boost D.x k))
    (h : D.Many (exp p)
      (fun u f => ∃ T : Nil G, Native G D.h p u f T ∧ VerticalTest T)) :
    VerticalBlocks D G k := by
  have ht : exp p ≤ boost D.x k :=
    (exp_le_exp.mpr hp).trans_eq (exp_log (boost_pos ..))
  refine h.transfer ht ?_
  rintro u f hl ⟨T,hT,hv⟩
  exact ⟨f,⟨T,hT.mono hp,hv⟩,hl.mono ht⟩

private theorem drop_of {p : ℝ} (hp : p ≤ log (boost D.x k))
    (h : ∃ n < d, ∃ E : Geometry s n, E.model.GeometryComplexityLE p ∧
      D.Many (exp p) (NativeTest E D.h p)) : Drop D d s k := by
  obtain ⟨n,hn,E,_,hm⟩ := h
  have ht : exp p ≤ boost D.x k :=
    (exp_le_exp.mpr hp).trans_eq (exp_log (boost_pos ..))
  refine ⟨s,n,le_rfl,hn,E,Scene.Many.transfer hm ht ?_⟩
  rintro u f hl ⟨T,hT⟩
  exact ⟨f,⟨T,hT.mono hp⟩,hl.mono ht⟩

private theorem scalar_blocks_of {p : ℝ} (hp : p ≤ log (boost D.x k))
    (h : D.Many (exp p) (fun u f => ∃ P, Abelian.Test s D.h u (exp p) P f)) :
    ScalarBlocks D s k := by
  have ht : exp p ≤ boost D.x k :=
    (exp_le_exp.mpr hp).trans_eq (exp_log (boost_pos ..))
  refine h.transfer ht ?_
  rintro u f hl ⟨P,hP⟩
  exact ⟨f,⟨P,⟨hP.degree.trans (Nat.le_succ _),(hP.mono ht).data⟩⟩,hl.mono ht⟩

/-- Growth of the terminal rates absorbs all losses from selecting
a vertical component, with an explicit change in the exponent. -/
theorem vertical_blocks (a b B C : ℝ) (j s F k : ℕ) (_hk : 1 ≤ k) (hF : 2 ≤ F)
    (hred : Vertical.Reduction s F) :
    ∀ᶠ D in scenes a b B C j, ∀ {d : ℕ} {G : Geometry s d},
      Bad D G k →
      ScalarBlocks D s ((k+1)*F) ∨ Drop D d s ((k+1)*F) ∨
      ((¬ ∀ x y : G.L, ⁅x,y⁆ = 0) ∧ Module.finrank ℚ (LieAlgebra.center ℚ G.L) = 1 ∧
        G.model.GeometryComplexityLE (log (boost D.x ((k+1)*F))) ∧
        VerticalBlocks D G ((k+1)*F)) := by
  filter_upwards [window,tempo_tendsto.eventually_ge_atTop 1,
    large_x.eventually (boost_comp k F)] with D hw hr hbound
  intro d G h
  have hy := Scene.y_pos hw.1
  have hgeom := Adapted.geometry_of_many hy
    (show D.Many (boost D.x k) (NativeTest G D.h (log (boost D.x k))) from h)
  have hp : 1 ≤ log (boost D.x k) := by
    rw [boost,Real.log_exp]
    exact one_le_pow₀ hr
  have he : D.Many (exp (log (boost D.x k))) (NativeTest G D.h (log (boost D.x k))) := by
    rw [Real.exp_log (boost_pos ..)]
    exact h
  rcases hred hp hw.1.h_pos hy hgeom he with hab|hd|⟨hna,hcent,hvert⟩
  · exact .inl (scalar_blocks_of hbound hab)
  · exact .inr (.inl (drop_of hbound hd))
  · have hk' : k ≤ (k+1)*F := by
      have hm := Nat.mul_le_mul_left (k+1) (show 1 ≤ F by omega)
      omega
    have hg := hgeom.mono G.model (Real.log_le_log (boost_pos ..) (boost_mono hr hk'))
    exact .inr (.inr ⟨hna,hcent,hg,vertical_blocks_of hbound hvert⟩)

end ArrayChowla.Terminal
end
end

-- Chowla.MarkedGraph.Cases
/- Modified for complex arrays, flexible growth and the prover 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
/-! # The three cases for a large family of terminal orbit tests -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace ArrayChowla.Terminal

open Levels Ladder Law MarkedGraph Real


variable {a b B C : ℝ} {j : ℕ} {D : Scene}


open Direct


variable {s d : ℕ}

/-- Data for the last (one-dimensional center) case. All edge
comparisons use the same observables as the original vertex scores. -/
structure VerticalGraph (D : Scene) (G : Geometry s d) (K A : ℕ) : Prop where
  step : 2 ≤ s
  nonabelian : ¬ ∀ x y : G.L, ⁅x,y⁆ = 0
  center : Module.finrank ℚ (LieAlgebra.center ℚ G.L) = 1
  geometry : G.model.GeometryComplexityLE (log (boost D.x K))
  adapted : ∃ w : Fin d → ℕ, ∀ j,
    G.model.filtration.layer j = Submodule.span ℚ (G.model.basis '' {i | j ≤ w i})
  data : ∃ (V : Finset ℕ) (f : V → Word) (T : V → Nil G) (E : Lift.Edges V),
    Blocks D.X D.h (fun i : V => i.val) ∧ D.Y ≤ boost D.x K * V.card ∧
    (∀ i : V, D.Large (boost D.x K) i.val (f i)) ∧
    (∀ i : V, Native G D.h (log (boost D.x K)) i.val (f i) (T i)) ∧
    (∀ i, VerticalTest (T i)) ∧
    Graph E (fun i : V => i.val) f D.U D.X D.h D.Q (1 / boost D.x (K+2)) ∧
    Comparisons D G (fun i : V => i.val) T E ((K+3)*A)

/-- On an adapted geometry the abelian, smaller-dimension and
nonabelian cases all have an explicit exponent. -/
theorem adapted_cases (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s A F k : ℕ) (hk : 1 ≤ k) (hF : 2 ≤ F)
    (hred : Vertical.Reduction s F) (hc : Pair.Comparison s A) (hdet : NativeDetector s) :
    ∀ᶠ D in scenes a b B C j, ∀ {d : ℕ} {G : Geometry s d} (w : Fin d → ℕ),
      (∀ j, G.model.filtration.layer j = Submodule.span ℚ (G.model.basis '' {i | j ≤ w i})) →
      Bad D G k →
      ScalarBlocks D s ((k+1)*F) ∨ Drop D d s ((k+1)*F) ∨ VerticalGraph D G ((k+1)*F) A := by
  have hbranches := vertical_blocks a b B C j s F k hk hF hred
  by_cases hs : 1 ≤ s
  · have hK : 1 ≤ (k+1)*F := Nat.mul_pos (Nat.succ_pos _) (by omega)
    filter_upwards [hbranches, many_comparisons_of ha hb hB hC j s A ((k+1)*F)
      hs hK hc hdet] with D hbranch hg
    intro d G w hw hbad
    rcases hbranch hbad with hab|hd|⟨hna,hcent,hgeom,hvert⟩
    · exact .inl hab
    · exact .inr (.inl hd)
    · exact .inr (.inr ⟨step_two_of_nonabelian (G:=G) hna,hna,hcent,hgeom,⟨w,hw⟩,
        hg (G:=G) w hw (VerticalTest (G:=G)) (fun _ h => h) hvert⟩)
  · filter_upwards [hbranches] with D hbranch
    intro d G w hw hbad
    rcases hbranch hbad with hab|hd|⟨hna,_⟩
    · exact .inl hab
    · exact .inr (.inl hd)
    · have := step_two_of_nonabelian (G:=G) hna
      omega

/-- This version first replaces the model by an adapted one, without
changing the step or dimension. -/
theorem vertical_cases (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s d A F k : ℕ) (hF : 2 ≤ F)
    (hred : Vertical.Reduction s F) (hc : Pair.Comparison s A) (hdet : NativeDetector s) :
    let K := ((k+1)*12+1)*F
    ∀ᶠ D in scenes a b B C j, ∀ G : Geometry s d, Bad D G k →
      ScalarBlocks D s K ∨ Drop D d s K ∨ ∃ G' : Geometry s d, VerticalGraph D G' K A := by
  dsimp only
  filter_upwards [Adapted.eventually_bad a b B C j s d k,
    adapted_cases ha hb hB hC j s A F ((k+1)*12) (by omega) hF hred hc hdet]
    with D ht hg
  intro G h
  obtain ⟨G',⟨w,hw⟩,h'⟩ := ht G h
  exact (hg (G:=G') w hw h').imp_right (Or.imp_right (fun h => ⟨G',h⟩))

end ArrayChowla.Terminal
end
end

-- Chowla.Abelian.Assembly
/-! # Combining the scalar graph comparison with the twist estimate

The order used for the eventual estimates is fixed before the scene is
chosen. The graph and the whole collection of tests can then depend on
that scene.
-/

noncomputable section
noncomputable section
open Filter Finset
open scoped Classical

namespace ArrayChowla.Terminal

open Lift.Poly (LipschitzTheorem)

variable {a b B C : ℝ}

/-- The terminal obstruction for a polynomial phase on every retained
block, assuming the comparison theorem for the increased degree. -/
theorem abelian_of_comparison
    (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j d k : ℕ) (hcomp : LipschitzTheorem.{0} (d+1) 1) :
    ∀ᶠ D in scenes a b B C j, ¬ D.Many (rate D.x k)
      (fun u f => ∃ P, Abelian.Test d D.h u (rate D.x k) P f) := by
  obtain ⟨A,L,t,hA,ht,hcomp⟩ := hcomp
  obtain ⟨K,_,hselect⟩ := Abelian.common.{0} (d+1)
  let r := k+1+2
  let s := max (r+1) (d+1+2)
  have hb' : 0 < b := by linarith
  have hroom := Abelian.room_eventually (a := a) (B := B) (C := C) (j := j)
    hb' ht hA (by unfold r; omega : 0 < r) (d+1) K L
  filter_upwards [hroom,abelian_graph ha hb hB hC j (d+1) (k+1) r (by omega) (by omega),
    log_rad_tendsto.eventually_ge_atTop 1,logY_power_Q 1000000 (by simpa using hb),
    Q_power 3,(Y_tendsto hb').eventually hcomp,
    archimedean hGRH ha (by linarith : 100 ≤ b) s] with D H hg hr hlog hq hc har
  intro hmany
  let T := rate D.x r
  let R := T^K
  have h₁ := rate_mono hr (show k ≤ k+1 by omega)
  have h₂ : rate D.x (k+1) ≤ T := rate_mono hr (by unfold r;omega)
  have hnew : D.Many (rate D.x (k+1))
      (fun u f => ∃ P, Abelian.Test (d+1) D.h u T P f) := by
    apply hmany.transfer h₁
    rintro u f hl ⟨P,hp⟩
    exact ⟨f,⟨P,hp.degree.trans (Nat.le_succ _),(hp.mono (h₁.trans h₂)).data⟩,hl.mono h₁⟩
  obtain ⟨V,f,E,hf,hv,hcnt,he⟩ := hnew.graphical hg
  have : Nonempty V := by
    have hc' : 0 < V.card := by
      by_contra! hm
      rw [Nat.eq_zero_of_le_zero hm,Nat.cast_zero,mul_zero] at hcnt
      exact H.scale.ypos.not_ge hcnt
    exact (card_pos.mp hc').to_subtype
  choose P hP using fun i => (hf i).1
  obtain ⟨F,b₀,hpos,hbal,hden,hb₀,hb₀',hco⟩ :=
    hselect H.scale H.two H.enough he hP
  have hb₀'' : (b₀:ℝ) ≤ 1/(1/R)^1 := by
    rw [pow_one,one_div,one_div,inv_inv]
    exact hb₀'
  have hden' := H.density
  have hpr := hpos
  rw [D.dyadic] at hpr hden hden'
  have hsmall : 1/R ≤ 1 := by
    rw [one_div]
    exact inv_le_one_of_one_le₀ H.one
  have hsync := hc D.Q hlog hq (f := P) (h := (100*D.h:ℝ)) (δ := 1/R) (E₀ := R)
    (b₀ := b₀) hpr hbal H.one H.long hden' hsmall hden hb₀ hb₀''
    (fun i => (hP i).degree) hco
  rw [← D.dyadic] at hsync
  exact Abelian.synchronized_impossible H.scale har H.card hv hP
    (fun i => (hf i).2.mono h₂) hpos (by linarith [H.two]) H.loss H.one
    H.freq H.saving hsync

end ArrayChowla.Terminal
end
end

-- Chowla.Ladder.Terminal
/-! # Supplying the ladder from approximation and the marked theorem

The fixed terminal depth is selected after the correlation threshold and
before the original length or ambient center. All remaining analytic
bounds are uniform in those last two variables.
-/

noncomputable section
noncomputable section
open Filter

namespace ArrayChowla.Ladder
open Levels Levels.Harmonic Levels.Band

variable {W : Waves} {c b a A B : ℝ} {J : ℕ}

theorem early (hθ : Theta) (hn : Raise.WaveNets W) (ha : Raise.LargeApprox W c)
    (hc : 0 < c) (hc' : c < 1) : ∃ M, Early W c M :=
  early_supply hθ hn.nets hc hc' (hn.earlyRaising ha hθ hc hc')

theorem late (hθ : Theta) (hn : Raise.WaveNets W) (ha : Raise.LargeApprox W c)
    (hc : 0 < c) (hc' : c < 1) (hb : 0 < b)
    (hp : Powers b a A B) (hj : 20*B ≤ ((J-1:ℕ):ℝ)*a)
    (hm : ∀ᶠ d in arrays, @AtDepth _ d.sig W a A B J d.x) :
    ∀ᶠ d in arrays, @Late _ d.sig W d.x a b c 1 1 J := by
  obtain ⟨M,_,ht⟩ := tail_exists (C := 1) hc hc' hb J 1
  have hraise := hn.lateRaising (b := b) (A := A) (D := B) ha hc hc' hp.pos J
  filter_upwards [base_large.eventually (fixed_eventually hθ hp),
    base_large.eventually (space_eventually J),
    (R_tendsto.comp base_large).eventually_ge_atTop (32*4096),
    (R_tendsto.comp base_large).eventually_ge_atTop (32*(128*B)),
    (height_tendsto.comp base_large).eventually_ge_atTop (2*M), base_large.eventually hraise,
    tests_eventually 1, shift_arrays hm ((J:ℝ)+10)]
    with ⟨sig,X⟩ h₁ e h₂ h₃ h₄ hr htst hdepth
  let _ : Signal 0 := sig
  change Late W X a b c 1 1 J
  change Space X J at e
  change TestsAt 1 X at htst
  change 2*M ≤ height X at h₄
  have hact : ∀ p : ℕ, p.Prime → Real.log p ≤ R X →
      ∀ n, signalAt (p*n) = rot p * signalAt n := by
    simpa using htst.acts
  refine ⟨fun p hp' h => hact p hp' (by linarith [e.fence_le,e.pos]), ?_⟩
  intro H hh hh' Z hz hz'
  have hl : M ≤ H := by omega
  have hH := (ht.usable H hl).pos
  obtain ⟨ht₁,ht₂,ht₃⟩ := ht.logs H hl
  have h₆ := (ht.usable H hl).ready.small
  have d := h₁ _ (base_shrink hc'.le e.toBase hh ht₁ ht₂ ht₃ hH)
    (pow_le_one₀ h₆.pos.le (by linarith [h₆.upper]))
  have hs := d.sound e.gt.le hb rfl
  refine ⟨_,hs,?_,?_,?_⟩
  · intro p hp'
    exact hact p (hs.prime₁ p hp') (by linarith [(d.first_bounds hp').2,e.pos])
  · intro i hi j hj
    exact hr H hh hh' Z hz d i hi j hj
  · intro i hi k hk
    exact d.sliding e h₂ h₃ hj hH hh hz hz' hdepth hi hk

/-- A uniform threshold for all large centres with their current arrays.
Only the dyadic terminal estimate and the two wave approximation inputs
are used. The signal need not be globally multiplicative. -/
theorem local_of_marked (hθ : Theta) (hn : Raise.WaveNets W)
    (ha : Raise.LargeApprox W c) (hm : Marked W)
    (hc : 0 < c) (hc' : c < 1) (hphase : Phased W) (hb : 0 < b) :
    ∃ D : ℕ, ∀ᶠ d in arrays, ∀ x h : ℕ, d.x = (x:ℝ) →
      D ≤ h → h ≤ x → @mean _ d.sig W x h ≤ b := by
  obtain ⟨a,A,B,J,hp,hJ,hj,h⟩ := hm.choose b
  obtain ⟨N,hN⟩ := early hθ hn ha hc hc'
  obtain ⟨D,hd⟩ := uniform_at (C := 1) (η := 1) hc hc' hphase hN hb
    hp.pos (by norm_num) (by norm_num) hJ
  refine ⟨D,?_⟩
  filter_upwards [late hθ hn ha hc hc' hb hp hj h] with d hlate
  intro x k hx hk hk'
  rw [hx] at hlate
  exact hd x k hk hk' (_s := d.sig) hlate

end ArrayChowla.Ladder
end
end
