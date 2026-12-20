import Conjectures.BrownianBuriedPoints.FiniteContact.Interlock

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community FrozenTargets, Excursions and Intersection modules.
-/
open Set Topology TopologicalSpace Filter MeasureTheory ProbabilityTheory Metric
namespace Conjectures.BrownianBuriedPoints.FiniteContactAux
open ExcursionsBrownianBase
noncomputable section

def belt : Set ℂ := {z | 1/2 < ‖z‖ ∧ ‖z‖ < 1}

structure Tile (μ : Measure Ω) where
  N : ℝ
  hN : 0 < N
  Q : Set ℂ → Prop
  pos : 0 < μ (runs N Q)
  a : ℂ
  b : ℂ
  hb : b ≠ 0
  W : Set ℂ
  hw : W ∈ 𝓝 a
  safe : ∀ x ∈ W, ∀ z ∈ closedBall (0:ℂ) N, x + b*z ∈ belt

variable {μ : Measure Ω}

def Tile.piece (A : Tile μ) (r : ℝ) (C : Set ℂ) :=
  ∃ x ∈ A.W, ∃ D : Set ℂ, A.Q D ∧ IsConnected D ∧ D ⊆ closedBall 0 A.N ∧
    C = (fun z => (r:ℂ) * (x + A.b*z)) '' D

structure Layout (μ : Measure Ω) where
  A : Tile μ
  B : Tile μ
  meet : ∀ᶠ u : ℝ in 𝓝 1, ∀ t : ℝ, ∀ C D, A.piece t C → B.piece (u*t) D → (C ∩ D).Nonempty

set_option maxHeartbeats 900000 in
lemma layout_exists (L : Lock μ) : Nonempty (Layout μ) := by
  let a : ℂ := 3/4
  have ha : a ∈ belt := by
    change 1/2 < ‖(3:ℂ)/4‖ ∧ ‖(3:ℂ)/4‖ < 1
    norm_num [norm_div]
  have ho : IsOpen belt := isOpen_Ioo.preimage continuous_norm
  let K := closedBall (0:ℂ) L.N
  have hk : IsCompact K := isCompact_closedBall _ _
  have h1 := tubeAt hk ho (g := fun c : ℝ => fun z => a + (c:ℂ)*z)
    (by fun_prop) (a := 0) (fun _ _ => by simpa using ha)
  have h2 := tubeAt hk ho (g := fun c : ℝ => fun z => (a + (c:ℂ)*L.w.1) + ((c:ℂ)*L.w.2)*z)
    (by fun_prop) (a := 0) (fun _ _ => by simpa using ha)
  obtain ⟨c,hc,hc1,hc2⟩ := ((show ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c from self_mem_nhdsWithin).and
    ((h1.and h2).filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  let b : ℂ := c
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
  let d := a + b*L.w.1
  let e := b*L.w.2
  have hA : ∀ᶠ x in 𝓝 a, ∀ z ∈ K, x + b*z ∈ belt :=
    tubeAt hk ho (g := fun x z => x + b*z) (by fun_prop) hc1
  have hB : ∀ᶠ x in 𝓝 d, ∀ z ∈ K, x + e*z ∈ belt :=
    tubeAt hk ho (g := fun x z => x + e*z) (by fun_prop) hc2
  let g (p : ℝ × ℂ × ℂ) := (((p.1:ℂ)*p.2.2-p.2.1)/b,(p.1:ℂ)*e/b)
  have hg : Continuous g := by
    have hr : Continuous (fun p : ℝ × ℂ × ℂ => (p.1:ℂ)) := Complex.continuous_ofReal.comp continuous_fst
    exact (((hr.mul continuous_snd.snd).sub continuous_snd.fst).div_const _).prodMk ((hr.mul continuous_const).div_const _)
  have he : g (1,a,d) = L.w := by
    apply Prod.ext <;> simp only [g,d,e, Complex.ofReal_one,one_mul] <;> field_simp; ring
  have hh := hg.continuousAt (x := (1,a,d))
  rw [ContinuousAt,he] at hh
  obtain ⟨U,hU,W,hW,hcross⟩ := mem_nhds_prod_iff.mp (hh.eventually L.cross)
  obtain ⟨V,hV,Z,hZ,hW'⟩ := mem_nhds_prod_iff.mp hW
  let A : Tile μ := ⟨L.N,L.hN,L.H,L.hH,a,b,hb,_,inter_mem hV hA,fun _ hx => hx.2⟩
  let B : Tile μ := ⟨L.N,L.hN,L.V,L.hV,d,e,mul_ne_zero hb L.live,_,inter_mem hZ hB,fun _ hx => hx.2⟩
  refine ⟨⟨A,B,?_⟩⟩
  filter_upwards [hU] with u hu t C D hC hD
  obtain ⟨x,hx,E,he',_,_,rfl⟩ := hC
  obtain ⟨y,hy,F,hf,hk',hs,rfl⟩ := hD
  have hm := @hcross (u,x,y) ⟨hu,@hW' (x,y) ⟨hx.1,hy.1⟩⟩
  obtain ⟨_,hz,z,hz',rfl⟩ := hm E F he' hf hk' hs
  refine ⟨_,mem_image_of_mem _ hz,z,hz',?_⟩
  change ((↑(u*t) : ℂ) * (y + e*z)) = (t:ℂ) * (x + b*aff (g (u,x,y)) z)
  simp only [aff,g,Complex.ofReal_mul]
  field_simp
  ring

end
end Conjectures.BrownianBuriedPoints.FiniteContactAux
