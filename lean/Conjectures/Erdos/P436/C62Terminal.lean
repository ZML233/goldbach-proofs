import Mathlib
import Conjectures.Erdos.P436.C61MarkedArithmetic

-- SPDX-License-Identifier: Apache-2.0
/- Erdős 436 (ii). Regrouped for v4.36.0, with changes to instances, proofs and names.
Adapted from Brice Pouly, affine correlations, hexagon:2612.02133v2.
https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785
The Chowla components derive from Vlado Vojdanovski and Codex,
https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d
including the Goldbach port, Conjectures.Goldbach.ChowlaLiouvilleAllOrders,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/cc0323672b6c821bdddce95702b9b6b2208d4e3c
Progression and lattice arguments by OpenAI and collaborators from
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
All these sources are licensed under Apache-2.0. -/

-- Chowla.MarkedGraph.Density
noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace Chowla.Terminal


open Levels Ladder Law MarkedGraph Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

open Chowla.Lift

private theorem graph_numbers {T V U p : ℝ} (ht : 6400000 ≤ T) (hv : T^5 ≤ V)
    (hu : T^5 ≤ U) (hp : T^5 ≤ exp (p/16)) :
    128 * (5*exp (-p/16)) ≤ (1 / T * (1 / T) / 100)^2 ∧
    4 ≤ (1 / T * (1 / T) / 100)^2 * U ∧
    1 / V ≤ (1 / T * (1 / T) / 100)^2 / 4 := by
  have ht' : 0 < T := by linarith
  have hv' : 0 < V := (pow_pos ht' 5).trans_le hv
  have hu' := mul_le_mul_of_nonneg_right ht (show 0 ≤ T^4 by positivity)
  have h₀ : 0 ≤ T^4 := by positivity
  rw [neg_div,Real.exp_neg]
  refine ⟨?_,?_,?_⟩
  · field_simp
    linarith only [hu',hp]
  · field_simp
    linarith only [hu',hu,h₀]
  · field_simp
    linarith only [hu',hv,h₀]

theorem scene_thresholds (hb : 0 < b) (k l : ℕ) (hk : 1 ≤ k) (hl : k+3 ≤ l) :
    ∀ᶠ D in scenes a b B C j,
      128 * (5*exp (-(tempo D.x)^l/16)) ≤
        (1/boost D.x k * (1/boost D.x k) / 100)^2 ∧
      4 ≤ (1/boost D.x k * (1/boost D.x k) / 100)^2 * D.U.card ∧
      1 / boost D.x (k+2) ≤ (1/boost D.x k * (1/boost D.x k) / 100)^2 / 4 := by
  filter_upwards [rate_pow_card hb k 5, (boost_tendsto (k:=k) hk).eventually_ge_atTop 6400000,
    tempo_tendsto.eventually_ge_atTop 80] with D hu ht hr
  have hr' : 1 ≤ tempo D.x := by linarith
  apply graph_numbers ht _ hu
  · rw [boost,← Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    have ht' := pow_le_pow_right₀ hr' (show k+1 ≤ l by omega)
    rw [pow_succ] at ht'
    linarith only [ht',mul_le_mul_of_nonneg_left hr (show 0 ≤ (tempo D.x)^k by
      exact pow_nonneg (zero_le_one.trans hr') _)]
  · exact (boost_nat_pow (by norm_num; linarith) (zero_le_one.trans hr') k).trans
      (boost_mono hr' (by omega))

theorem graph_mono {ι : Type*} [Fintype ι] {E : Edges ι} {z : ι → ℕ}
    {f : ι → Word} {δ δ' : ℝ} (h : Graph E z f D.U D.X D.h D.Q δ)
    (hle : δ' ≤ δ) : Graph E z f D.U D.X D.h D.Q δ' := by
  refine ⟨h.positions,h.balanced,?_,h.off,?_⟩
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle
      (show 0 ≤ MarkedGraph.height D.X D.h by
        unfold MarkedGraph.height MarkedGraph.position
        positivity)) (sq_nonneg _)).trans h.dense
  · intro i l p q he
    exact (mul_le_mul_of_nonneg_right hle (show 0 ≤ MarkedGraph.width D.h D.Q by
      unfold MarkedGraph.width
      positivity)).trans (h.large he)

end Chowla.Terminal
end
end

-- Chowla.MarkedGraph.Scene
noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace Chowla.Terminal


open Levels Ladder Law MarkedGraph Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

open MarkedArithmetic

lemma tests_tempo (W C k : ℕ) (hW : 1 ≤ W) (hC : 2 ≤ C) (hk : 3 ≤ k) :
    ∀ᶠ x : ℝ in atTop, Tests W C ((tempo x)^k) ((tempo x)^k) (log (R x)) := by
  filter_upwards [tendsto_log_R.eventually (tests_pow W C k hW hC hk),
    tempo_large.eventually_ge_atTop ((2:ℝ)^(16*C)), Pace.slow (k*(16*C)+1),
    tempo_large.eventually_ge_atTop (C:ℝ), R_tendsto.eventually_ge_atTop 1]
    with x ht ht₂ hx hc hr
  have hc₁ : 1 ≤ (C:ℝ) := by exact_mod_cast (by omega : 1 ≤ C)
  have hc₀ := zero_lt_one.trans_le hc₁
  have ht₁ := hc₁.trans hc
  have hp := one_le_pow₀ ht₁ (n:=k)
  have h₁ : (tempo x ^ k + (C:ℝ))^(16*C) ≤ R x := by
    calc
      _ ≤ (2*tempo x^k)^(16*C) := pow_le_pow_left₀ (by positivity)
        (by linarith only [hc, le_self_pow₀ ht₁ (by omega : k ≠ 0)]) _
      _ = (2:ℝ)^(16*C) * tempo x^(k*(16*C)) := by rw [mul_pow,← pow_mul]
      _ ≤ _ := by
        rw [mul_comm]
        apply le_trans _ hx.le
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_left ht₂ (by positivity)
  have hr₀ := Real.log_nonneg hr
  have hm : tempo x^k + (C:ℝ) ≤ exp (log (R x)/(16*C)) := by
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [le_div_iff₀ (by positivity)]
    have hv := Real.log_le_log (by positivity) h₁
    rw [log_pow,Nat.cast_mul,Nat.cast_ofNat,mul_comm] at hv
    exact hv
  refine ⟨ht.large,hC,hW,ht.logBound.trans (pow_le_pow_left₀ hr₀ (Pace.major x) k),
    hm,?_,by positivity,ht.size⟩
  exact (le_add_of_nonneg_right hc₀.le).trans (hm.trans (exp_le_exp.mpr
    (div_le_div_of_nonneg_left hr₀ (by norm_num) (by linarith only [hc₁]))))


theorem scene_acts : ∀ᶠ D in scenes a b B C j, @Acts _ (Chowla.Signal.profile D.sig) D.U := by
  let A := ⌈B+1⌉₊
  filter_upwards [window,large_spot.eventually (tests_eventually A)] with D hw ht
  let _ := Chowla.Signal.profile (D.sig)
  intro p hp
  obtain ⟨⟨_,hu⟩,hp'⟩ := mem_primes.mp hp
  apply ht.acts p hp'
  have hq : 0 < (D.Q:ℝ) := by exact_mod_cast (show 0 < D.Q by have := hw.1.posQ; omega)
  have hp₀ := hp'.pos
  have hl := log_le_log (by positivity : 0 < (p:ℝ)) (show (p:ℝ) ≤ 2*D.Q by exact_mod_cast hu.le)
  rw [log_mul (by norm_num) hq.ne'] at hl
  have hA : B+1 ≤ (A:ℝ) := Nat.le_ceil _
  linarith [hw.1.upperQ,hw.1.scale,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    mul_le_mul_of_nonneg_right hA (by linarith [hw.1.scale] : 0 ≤ R D.x)]

theorem graph (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j d c k l : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) (hl : k+3 ≤ l) :
    ∀ᶠ D in scenes a b B C j, ∀ (V : Finset ℕ) (f : V → Word),
      Blocks D.X D.h (fun i : V => i.val) → D.Y ≤ boost D.x k * V.card →
      (∀ i : V, D.Large (boost D.x k) i.val (f i)) →
      PairTests D.U d c (step D.h D.Q) ((tempo D.x)^l) ((tempo D.x)^l) f →
        ∃ E, Graph E (fun i : V => i.val) f D.U D.X D.h D.Q (1 / boost D.x (k+2)) := by
  obtain ⟨A,hA,huniform⟩ := uniform_nu d hd c
  have ht := tests_tempo (2^(d+1)) A l (Nat.one_le_two_pow) hA (by omega)
  have hb' : 4 ≤ b := by linarith only [hb]
  filter_upwards [window, scene_acts, scene_scale, scene_step, scene_nu ha hb hB hC j,
    large_x.eventually ht,
    scene_thresholds (show 0 < b by linarith only [hb]) k l hk hl] with D hw act hs he hm ht hnum
  let _ := Chowla.Signal.profile (D.sig)
  intro V f hv hy hlarge hp
  have hr := boost_pos D.x k
  have hy' : 1 / boost D.x k * D.Y ≤ (Fintype.card V:ℝ) := by
    rw [Fintype.card_coe,div_mul_eq_mul_div,one_mul,div_le_iff₀ hr,mul_comm]
    exact hy
  have hc (i : V) : 1 / boost D.x k * D.h ≤ D.sizeAt i.val (f i) := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hr,mul_comm]
    exact (hlarge i).corr
  have ht' := huniform hm.1 j hm.2.2 ht hm.2.1 (hw.1.step_ge hb') he 0
  rw [← hw.2] at ht'
  obtain ⟨E,hg⟩ := hp.extract act hs hv (hw.1.graph_primes hb')
    (fun i => (hlarge i).support) (fun i => (hlarge i).bounded)
    (by positivity) (by positivity) hy' hc ht' hnum.1 hnum.2.1
  exact ⟨E,graph_mono hg hnum.2.2⟩

def Scene.Graphical (D : Scene) (T δ : ℝ) (M : ℕ → Word → Prop) : Prop :=
  ∃ (V : Finset ℕ) (f : V → Word) (E : Lift.Edges V),
    (∀ i : V, M i.val (f i) ∧ D.Large T i.val (f i)) ∧
    Blocks D.X D.h (fun i : V => i.val) ∧ D.Y ≤ T * V.card ∧
    Graph E (fun i : V => i.val) f D.U D.X D.h D.Q δ

theorem Scene.Many.graphical {M : ℕ → Word → Prop} {T δ : ℝ}
    (h : D.Many T M)
    (hg : ∀ (V : Finset ℕ) (f : V → Word), Blocks D.X D.h (fun i : V => i.val) →
      D.Y ≤ T * V.card → (∀ i : V, D.Large T i.val (f i)) →
      (∀ i : V, M i.val (f i)) →
        ∃ E, Graph E (fun i : V => i.val) f D.U D.X D.h D.Q δ) :
    D.Graphical T δ M := by
  obtain ⟨V,hv,hy,hw⟩ := h.data
  choose f hf using fun i : V => hw i.val i.property
  obtain ⟨E,he⟩ := hg V f hv hy (fun i => (hf i).2) (fun i => (hf i).1)
  exact ⟨V,f,E,hf,hv,hy,he⟩

end Chowla.Terminal
end
end

-- Chowla.MarkedGraph.Orbit
noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace Chowla.Terminal


open Levels Ladder Law MarkedGraph Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

open OAI.Erdos3 Direct
open scoped TensorProduct

theorem NativeTest.piece {s d h z : ℕ} {G : Geometry s d} {p : ℝ} {f : Word}
    (ht : NativeTest G h p z f) :
    ∃ u, NativeWord s p u ∧ Piece (exp p) u f := by
  obtain ⟨T,ht⟩ := ht
  obtain ⟨l,r,m,_,_,_,hm,hb,ψ,hper,hunit,he⟩ := ht.data
  exact ⟨fun n => T.eval (fun _ => n),⟨d,G,T,ht.complexity,ht.norm,rfl⟩,
    l,r,m,hm,hb,ψ,hper,hunit,he⟩

def NativeDetector (s : ℕ) : Prop :=
  ∃ c A : ℕ, 2 ≤ A ∧ ∀ {p q : ℝ}, 2 ≤ p → (p+A)^A ≤ q →
    ∀ {u v : ℤ → ℂ}, NativeWord s p u → NativeWord s p v →
    ∀ a b x : ℕ, CyclicWitness s c q (productWord u v a b x)

theorem intrinsic_graph_of (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s k t : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) (hdet : NativeDetector s) :
    ∀ᶠ D in scenes a b B C j, ∀ {d : ℕ} {G : Geometry s d}
      (V : Finset ℕ) (f : V → Word),
      Blocks D.X D.h (fun i : V => i.val) → D.Y ≤ boost D.x k * V.card →
      (∀ i : V, D.Large (boost D.x k) i.val (f i)) →
      (∀ i : V, NativeTest G D.h (log (boost D.x t)) i.val (f i)) →
        ∃ E, Graph E (fun i : V => i.val) f D.U D.X D.h D.Q (1 / boost D.x (k+2)) := by
  obtain ⟨c,A,hA,hword⟩ := hdet
  let l := max (k+3) ((t+2)*A)
  have hA' : 1 ≤ A := by omega
  have hle : t+1 ≤ (t+2)*A := by
    have h₁ := Nat.mul_le_mul_left (t+2) hA'
    omega
  filter_upwards [graph ha hb hB hC j s c k l hs hk (le_max_left _ _),
    tempo_tendsto.eventually_ge_atTop 2, large_x.eventually (boost_comp (t+1) A)]
    with D hgraph hr hc
  intro d G V f hv hy hlarge hmodel
  apply hgraph V f hv hy hlarge
  intro a _ b _ i n x
  have hr' : 1 ≤ tempo D.x := by linarith only [hr]
  have hmon : log (boost D.x t) ≤ log (boost D.x (t+1)) :=
    Real.log_le_log (boost_pos ..) (boost_mono hr' (by omega))
  have hlow : 2 ≤ log (boost D.x (t+1)) := by
    rw [boost,Real.log_exp]
    exact hr.trans (le_self_pow₀ hr' (by omega))
  obtain ⟨u,hu,he⟩ := (hmodel i).piece
  obtain ⟨v,hv',he'⟩ := (hmodel n).piece
  apply he.allowed he'
  · apply hword hlow _ (hu.mono hmon) (hv'.mono hmon)
    apply hc.trans
    rw [boost,Real.log_exp]
    exact pow_le_pow_right₀ hr' (le_max_right _ _)
  · intro m
    rw [productWord,norm_mul,norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hu.bound _)).trans (hv'.bound _)
  · rw [Real.exp_log (boost_pos ..)]
    exact (boost_nat_pow (by simpa using hr) (zero_le_one.trans hr') t).trans
      (boost_mono hr' (hle.trans (le_max_right _ _)))

end Chowla.Terminal
end
end

-- Chowla.MarkedGraph.Compare
noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace Chowla.Terminal


open Levels Ladder Law MarkedGraph Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

open OAI.Erdos3 Direct
open scoped TensorProduct

def Comparisons {s d : ℕ} {ι : Type*} (D : Scene) (G : Geometry s d)
    (z : ι → ℕ) (T : ι → Nil G) (E : Lift.Edges ι) (l : ℕ) : Prop :=
  ∀ ⦃i n p q⦄, (p,q) ∈ E i n →
    Pair.Compared G D.h (z i) (z n) p q (T i) (T n) (MarkedGraph.width D.h D.Q)
      (log (boost D.x l))

theorem Comparisons.sub {s d l : ℕ} {ι : Type*} {G : Geometry s d}
    {z : ι → ℕ} {T : ι → Nil G} {E E' : Lift.Edges ι}
    (h : Comparisons D G z T E l) (he : E' ≤ E) :
    Comparisons D G z T E' l :=
  fun {i n _ _} h' => h (he i n h')

theorem graph_comparisons (hb : 0 < b) (j s A k : ℕ) (hk : 1 ≤ k)
    (hc : Pair.Comparison s A) :
    ∀ᶠ D in scenes a b B C j, ∀ {d : ℕ} {G : Geometry s d} {ι : Type*} [Fintype ι]
      {z : ι → ℕ} {f : ι → Word} {E : Lift.Edges ι} (T : ι → Nil G) (w : Fin d → ℕ),
      (∀ j, G.model.filtration.layer j = Submodule.span ℚ (G.model.basis '' {i | j ≤ w i})) →
      (∀ i, Native G D.h (log (boost D.x k)) (z i) (f i) (T i)) →
      (∀ i, VerticalTest (T i)) → Graph E z f D.U D.X D.h D.Q (1 / boost D.x k) →
        Comparisons D G z T E ((k+1)*A) := by
  filter_upwards [scene_scale,comparison_budget hb A k hk] with D hs hbudget
  obtain ⟨hl,he,hw,ht⟩ := hbudget
  intro d G ι _ z f E T w hadapt hn hv hg i n p q hed
  have hq := (hg.positions.band q (hg.positions.labels hed).2).1
  have hp := hc w hadapt (hn i) (hn n) (hv i) (hv n) hs.qpos hq hl he hw (hg.large hed)
  exact hp.mono (zero_lt_one.trans_le hs.wide) ht

theorem intrinsic_comparisons_of (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s A k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hc : Pair.Comparison s A) (hdet : NativeDetector s) :
    ∀ᶠ D in scenes a b B C j, ∀ {d : ℕ} {G : Geometry s d} (V : Finset ℕ)
      (f : V → Word) (T : V → Nil G) (w : Fin d → ℕ),
      (∀ j, G.model.filtration.layer j = Submodule.span ℚ (G.model.basis '' {i | j ≤ w i})) →
      Blocks D.X D.h (fun i : V => i.val) → D.Y ≤ boost D.x k * V.card →
      (∀ i : V, D.Large (boost D.x k) i.val (f i)) →
      (∀ i : V, Native G D.h (log (boost D.x k)) i.val (f i) (T i)) →
      (∀ i, VerticalTest (T i)) →
        ∃ E, Graph E (fun i : V => i.val) f D.U D.X D.h D.Q (1 / boost D.x (k+2)) ∧
          Comparisons D G (fun i : V => i.val) T E ((k+3)*A) := by
  filter_upwards [intrinsic_graph_of ha hb hB hC j s k k hs hk hdet,
    graph_comparisons (show 0 < b by linarith only [hb]) j s A (k+2) (by omega) hc,
    tempo_tendsto.eventually_ge_atTop 1] with D hg ht hr
  intro d G V f T w hadapt hV hy hl hn hv
  obtain ⟨E,hE⟩ := hg (G:=G) V f hV hy hl (fun i => ⟨T i,hn i⟩)
  have hmono := Real.log_le_log (boost_pos D.x k) (boost_mono hr (show k ≤ k+2 by omega))
  exact ⟨E,hE,ht T w hadapt (fun i => (hn i).mono hmono) hv hE⟩

end Chowla.Terminal
end
end

-- Chowla.MarkedGraph.Abelian
/-! # Abelian terminal graphs -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace Chowla.Terminal
open Levels Ladder Law MarkedGraph Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

open Sieve
open Polynomial (natDegree_sub_le eval_sub eval_comp eval_add eval_mul eval_C eval_X)
open scoped Polynomial

private def phase (P : ℝ[X]) (n : ℤ) : ℂ := ePhase (P.eval n)

private theorem polynomial_piece {P : ℝ[X]} {f : Word} {d h z : ℕ} {T : ℝ}
    (hf : Abelian.Test d h z T P f) :
    Piece T (phase P) f := by
  obtain ⟨l,r,m,_,_,_,hm,hb,ψ,hper,hunit,he⟩ := hf.data
  exact ⟨l,r,m,hm,hb,ψ,hper,hunit,fun i => by simpa [phase] using he i⟩

private theorem product_poly {P G : ℝ[X]} {d : ℕ} (hp : P.natDegree ≤ d)
    (hg : G.natDegree ≤ d) (q p x : ℕ) :
    ∃ F : ℝ[X], F.natDegree ≤ d ∧ productWord (phase P) (phase G) p q x = phase F := by
  let L (a : ℕ) : ℝ[X] := Polynomial.C (a:ℝ)*Polynomial.X + Polynomial.C ((a*x:ℕ):ℝ)
  refine ⟨G.comp (L p) - P.comp (L q), (natDegree_sub_le _ _).trans
    (max_le (Abelian.degree_affine hg _ _) (Abelian.degree_affine hp _ _)),?_⟩
  funext n
  simp only [phase,productWord,L,eval_sub,eval_comp,eval_add,eval_mul,eval_C,eval_X,
    Int.cast_add,Int.cast_mul,Int.cast_natCast,ePhase_sub]
  rw [mul_comm]

theorem abelian_graph (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j d k t : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    ∀ᶠ D in scenes a b B C j, ∀ (V : Finset ℕ) (f : V → Word),
      Blocks D.X D.h (fun i : V => i.val) → D.Y ≤ rate D.x k * V.card →
      (∀ i : V, D.Large (rate D.x k) i.val (f i)) →
      (∀ i : V, ∃ F, Abelian.Test d D.h i.val (rate D.x t) F (f i)) →
        ∃ E, Graph E (fun i : V => i.val) f D.U D.X D.h D.Q (1 / rate D.x (k+2)) := by
  obtain ⟨c,_,hpoly⟩ := exists_cyclic_poly d hd
  let l := max (k+3) (t+1)
  filter_upwards [graph ha hb hB hC j d c k l hd hk (le_max_left _ _),
    log_rad_tendsto.eventually_ge_atTop 2] with D hgraph hr
  intro V f hv hy hlarge hmodel
  apply hgraph V f hv hy hlarge
  intro a _ b _ i n x
  obtain ⟨P,hP⟩ := hmodel i
  obtain ⟨G,hG⟩ := hmodel n
  obtain ⟨F,hF,hprod⟩ := product_poly hP.degree hG.degree b a x
  have hr' : 1 ≤ log (R D.x) := by linarith only [hr]
  apply (polynomial_piece hP).allowed (polynomial_piece hG)
  · rw [hprod]
    exact hpoly _ (pow_nonneg (zero_le_one.trans hr') _) _ hF
  · rw [hprod]
    exact fun n => (norm_ePhase _).le
  · exact (rate_nat_pow (by simpa using hr) (zero_le_one.trans hr') t).trans
      (rate_mono hr' (le_max_right _ _))

end Chowla.Terminal
end
end

-- Chowla.MarkedGraph.Many
noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace Chowla.Terminal


open Levels Ladder Law MarkedGraph Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

open Direct

theorem many_comparisons_of (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s A k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hc : Pair.Comparison s A) (hdet : NativeDetector s) :
    ∀ᶠ D in scenes a b B C j, ∀ {d : ℕ} {G : Geometry s d} (w : Fin d → ℕ),
      (∀ j, G.model.filtration.layer j = Submodule.span ℚ (G.model.basis '' {i | j ≤ w i})) →
      ∀ (P : Nil G → Prop), (∀ T, P T → VerticalTest T) →
      D.Many (boost D.x k)
        (fun u f => ∃ t : Nil G, Native G D.h (log (boost D.x k)) u f t ∧ P t) →
      ∃ (V : Finset ℕ) (f : V → Word) (T : V → Nil G) (E : Lift.Edges V),
        Blocks D.X D.h (fun i : V => i.val) ∧ D.Y ≤ boost D.x k * V.card ∧
        (∀ i : V, D.Large (boost D.x k) i.val (f i)) ∧
        (∀ i : V, Native G D.h (log (boost D.x k)) i.val (f i) (T i)) ∧
        (∀ i, P (T i)) ∧
        Graph E (fun i : V => i.val) f D.U D.X D.h D.Q (1 / boost D.x (k+2)) ∧
        Comparisons D G (fun i : V => i.val) T E ((k+3)*A) := by
  filter_upwards [intrinsic_comparisons_of ha hb hB hC j s A k hs hk hc hdet] with D h
  intro d G w hw P hv hm
  obtain ⟨V,hV,hy,ht⟩ := hm.data
  choose f hf using fun i : V => ht i.val i.property
  choose T hT using fun i => (hf i).1
  have hlarge := fun i => (hf i).2
  have hintrinsic := fun i => (hT i).1
  have hP := fun i => (hT i).2
  obtain ⟨E,hg,he⟩ := h (G:=G) V f T w hw hV hy hlarge hintrinsic (fun i => hv _ (hP i))
  exact ⟨V,f,T,E,hV,hy,hlarge,hintrinsic,hP,hg,he⟩

end Chowla.Terminal
end
end

-- Chowla.Adapted.Many
noncomputable section
open OAI.Erdos3 Module Real
open scoped TensorProduct NNReal
namespace Chowla.Adapted


open Direct Terminal Filter Ladder

variable {s d : ℕ} {G : Geometry s d} {D : Scene} {h u : ℕ} {p q T : ℝ}

def rebased (G : Geometry s d) (A : Control G.model p d) : Geometry s d :=
  { L := G.L, model := A.model }

theorem vertical (A : Control G.model p d) (t : Nil G) :
    VerticalTest (G := rebased G A) (A.rebase t) ↔ VerticalTest (G := G) t := Iff.rfl

theorem intrinsic (A : Control G.model p d) {t : Nil G} {f : ℕ → ℂ}
    (ht : Native G h p u f t) :
    Native (rebased G A) h ((p+12)^12) u f (A.rebase t) := by
  obtain ⟨l,r,m,hl,hr,hu,hm,hb,hw⟩ := ht.data
  have hp := A.nonneg
  have hle : p ≤ (p+12)^12 :=
    (le_add_of_nonneg_right (show 0 ≤ (p+3)^11 by positivity)).trans (enlarged_budget hp)
  exact ⟨A.rebase_complexity ht.complexity, ht.norm, l,r,m,hl,hr,hu,hm,
    hb.trans (exp_le_exp.mpr hle),hw⟩

theorem geometry_of_many (hy : 0 < D.Y) (h : D.Many T (NativeTest G D.h p)) :
    G.model.GeometryComplexityLE p := by
  obtain ⟨V,_,hV,hg⟩ := h.data
  have hne : V.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty, Nat.cast_zero, mul_zero] at hV
    exact hy.not_ge hV
  obtain ⟨u,hu⟩ := hne
  obtain ⟨_,⟨t,ht⟩,_⟩ := hg u hu
  exact ht.complexity.1

theorem many (hy : 0 < D.Y) (h : D.Many T (NativeTest G D.h p))
    (hp : 0 ≤ p) (hq : (p+12)^12 ≤ q) {R : ℝ} (hR : T ≤ R) :
    ∃ G' : Geometry s d, (∃ w : Fin d → ℕ, ∀ j,
      G'.model.filtration.layer j = Submodule.span ℚ (G'.model.basis '' {i | j ≤ w i})) ∧
      D.Many R (NativeTest G' D.h q) := by
  obtain ⟨A⟩ := exists_control G.model hp (geometry_of_many hy h)
  refine ⟨rebased G A, ⟨A.weight, A.model_layers⟩, h.transfer hR ?_⟩
  rintro u f hl ⟨t,ht⟩
  exact ⟨f,⟨A.rebase t,(intrinsic A ht).mono hq⟩,hl.mono hR⟩

theorem eventually_bad (a b B C : ℝ) (j s d k : ℕ) :
    ∀ᶠ D in scenes a b B C j, ∀ G : Geometry s d, Bad D G k →
      ∃ G' : Geometry s d, (∃ w : Fin d → ℕ, ∀ i,
        G'.model.filtration.layer i = Submodule.span ℚ (G'.model.basis '' {r | i ≤ w r})) ∧
        Bad D G' ((k+1)*12) := by
  filter_upwards [window, large_x.eventually (boost_comp k 12),
    tempo_tendsto.eventually_ge_atTop 1] with D hw hq hr
  intro G h
  have hy : 0 < D.Y := by
    have hx : 0 < D.X := Nat.ceil_pos.mpr (zero_lt_one.trans hw.1.large)
    have hp : 0 < D.Q := lt_of_lt_of_le (by decide : 0 < 2) hw.1.posQ
    have hh : 0 < D.h := (pow_pos hp 20).trans_le hw.1.length
    unfold Scene.Y MarkedGraph.height MarkedGraph.position
    positivity
  have he : log (boost D.x k) + 12 = log (boost D.x k) + (↑(12:ℕ):ℝ) := by norm_num
  exact many hy h (log_nonneg (boost_ge_one hw.1.scale k))
    (by rw [he]; exact hq) (boost_mono hr (by omega))

theorem eventually_many (a b B C : ℝ) (j s d k : ℕ) :
    ∃ k' : ℕ, ∀ᶠ D in scenes a b B C j, ∀ G : Geometry s d,
      D.Many (boost D.x k) (NativeTest G D.h (log (boost D.x k))) →
      ∃ G' : Geometry s d, (∃ w : Fin d → ℕ, ∀ i,
        G'.model.filtration.layer i = Submodule.span ℚ (G'.model.basis '' {r | i ≤ w r})) ∧
        D.Many (boost D.x k') (NativeTest G' D.h (log (boost D.x k'))) :=
  ⟨(k+1)*12, eventually_bad a b B C j s d k⟩

end Chowla.Adapted
end

-- Chowla.MarkedGraph.Branches
noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace Chowla.Terminal


open Levels Ladder Law MarkedGraph Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

open Direct

variable {s d k : ℕ} {G : Geometry s d}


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

end Chowla.Terminal
end
end

-- Chowla.MarkedGraph.Cases
noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace Chowla.Terminal


open Levels Ladder Law MarkedGraph Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

open Direct

variable {s d : ℕ}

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

end Chowla.Terminal
end
end

-- Chowla.Terminal.Coordinate
/-! # Projecting the two factors of a polynomial comparison -/

noncomputable section

noncomputable section
namespace Chowla.Terminal
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop Chowla.Pair
open scoped TensorProduct Classical

variable {s d m : ℕ} {G : Geometry s d} {H p : ℝ}

def slot (d : ℕ) (i : Bool) (j : Fin d) :
    Fin (Fintype.card (Σ _ : Bool, Fin d)) :=
  Fintype.equivFin _ ⟨i,j⟩

theorem proj_rat (G : Geometry s d) (x : Bool → G.L) (i : Bool) (j : Fin d) :
    (square G).basis.repr x (slot d i j) = G.model.basis.repr (x i) j := by
  change (productFinBasis (fun _ : Bool => G.model)).repr x (slot d i j) = _
  rw [productFinBasis,Basis.repr_reindex_apply,slot,Equiv.symm_apply_apply,Pi.basis_repr]

theorem proj_real (G : Geometry s d) (x : ℝ ⊗[ℚ] (Bool → G.L)) (i : Bool) (j : Fin d) :
    ((square G).basis.baseChange ℝ).repr x (slot d i j) =
      (G.model.basis.baseChange ℝ).repr
        (realificationLieHom (liePiEval (M:=fun _ : Bool => G.L) i) x) j := by
  induction x using TensorProduct.inductionOn with
  | tmul t x =>
    rw [realificationLieHom_tmul,Basis.baseChange_repr_tmul,Basis.baseChange_repr_tmul,
      proj_rat]
    rfl
  | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy]

theorem proj_slow {E : JointPath G} (hH : 0 < H)
    (hE : (square G).filtration.PolynomialSlowBound (square G).basis wt (fun _ => H)
      (exp p) E) (i : Bool) (j : Fin d) (n : ℕ) :
    |(G.model.basis.baseChange ℝ).repr
      (realificationLieHom (liePiEval (M:=fun _ : Bool => G.L) i)
        (coefficients E.coord.val (Finsupp.single () n))) j| * H^n ≤ exp p := by
  have ht := hE (Finsupp.single () n) (slot d i j)
  have hs : monomialScale (fun _ : Unit => H) (Finsupp.single () n) = H^n := by
    simp [monomialScale,Finsupp.prod_single_index]
  rw [proj_real,hs] at ht
  exact (le_div_iff₀ (pow_pos hH n)).mp ht

theorem proj_grid {V : JointPath G} (hm : 0 < m)
    (hV : (square G).filtration.PolynomialRationalGrid (square G).basis wt m V)
    (i : Bool) (j : Fin d) (n : ℕ) :
    ∃ a : ℤ, (G.model.basis.baseChange ℝ).repr
      (realificationLieHom (liePiEval (M:=fun _ : Bool => G.L) i)
        (coefficients V.coord.val (Finsupp.single () n))) j = (a:ℝ) / m := by
  obtain ⟨z,hz⟩ := hV
  let t := (Finsupp.single () n, slot d i j)
  refine ⟨z t, (eq_div_iff (by positivity : (m:ℝ) ≠ 0)).mpr ?_⟩
  rw [mul_comm,← proj_real]
  exact (congrFun hz t).symm

end Chowla.Terminal
end
end

-- Chowla.Terminal.Pair
/-! # Choices for the subgroup on a compared edge -/

noncomputable section

noncomputable section
namespace Chowla.Terminal
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop Chowla.Pair
open scoped TensorProduct Classical

variable {s d m : ℕ} {G : Geometry s d} {H p : ℝ}

open Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {K : LieSubalgebra ℚ (Bool → L)}

abbrev evaluate (L : Type*) [LieRing L] [LieAlgebra ℚ L] (i : Bool) :
    (Bool → L) →ₗ⁅ℚ⁆ L :=
  liePiEval (M:=fun _ : Bool => L) i

def pair (L : Type*) [LieRing L] [LieAlgebra ℚ L] :
    (Bool → L) →ₗ⁅ℚ⁆ (L × L) :=
  LieHom.prod (evaluate L false) (evaluate L true)

theorem pair_inj : Function.Injective (pair L) := by
  intro x y h
  funext i
  cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

theorem mem_pair (x : Bool → L) : (x false, x true) ∈ K.map (pair L) ↔ x ∈ K := by
  constructor
  · rintro ⟨y,hy,hxy⟩
    exact (show y = x from pair_inj (show pair L y = pair L x from hxy)) ▸ hy
  · exact fun h => ⟨x,h,rfl⟩

theorem no_left (h : Excludes K) : ¬ LeftCenter (K.map (pair L)) := by
  intro hl
  apply h false
  intro x hx
  apply (mem_pair _).mp
  simpa using hl x hx

theorem no_right (h : Excludes K) : ¬ RightCenter (K.map (pair L)) := by
  intro hr
  apply h true
  intro x hx
  apply (mem_pair _).mp
  simpa using hr x hx

def Kills (K : LieSubalgebra ℚ (Bool → L)) (i : Bool) (χ : L →ₗ[ℚ] ℚ) : Prop :=
  ∀ x ∈ realificationLieSubalgebra K,
    realForm χ (realificationLieHom (evaluate L i) x) = 0

def Identifies (K : LieSubalgebra ℚ (Bool → L)) (φ : L ≃ₗ⁅ℚ⁆ L) : Prop :=
  ∀ x ∈ realificationLieSubalgebra K,
    realificationLieHom (evaluate L false) x =
      realificationLieHom φ.toLieHom (realificationLieHom (evaluate L true) x)

theorem kills_of_zero {i : Bool} {χ : L →ₗ[ℚ] ℚ} (h : ∀ x ∈ K, χ (x i) = 0) :
    Kills K i χ := by
  intro x hx
  obtain ⟨u,rfl⟩ := hx
  induction u using TensorProduct.inductionOn with
  | tmul r x =>
    change realForm χ (r ⊗ₜ[ℚ] x.val i) = 0
    rw [realForm_tmul,h _ x.property,Rat.cast_zero,mul_zero]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy,add_zero]

theorem identifies_of_graph {φ : L ≃ₗ⁅ℚ⁆ L}
    (h : Subdirect.Graph (K.map (pair L)) φ) : Identifies K φ := by
  intro x hx
  obtain ⟨u,rfl⟩ := hx
  induction u using TensorProduct.inductionOn with
  | tmul r x =>
    exact congrArg (fun z => r ⊗ₜ[ℚ] z)
      ((h _ _).mp ((mem_pair x.val).mpr x.property))
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

theorem pair_choices (G : Geometry s d)
    (hcent : Module.finrank ℚ (LieAlgebra.center ℚ G.L) = 1)
    (hp : 0 ≤ p) (hg : G.model.GeometryComplexityLE p)
    {K : LieSubalgebra ℚ (Bool → G.L)}
    (hK : Small (square G) K p) (he : Excludes K) :
    (∃ (i : Bool) (χ : G.L →ₗ[ℚ] ℚ), χ ≠ 0 ∧ Horizontal χ ∧
      (∀ j, rationalLogHeight (χ (G.model.basis j)) ≤ (p+2)^30) ∧ Kills K i χ) ∨
    (∃ φ : G.L ≃ₗ⁅ℚ⁆ G.L, Identifies K φ ∧
      (∀ i j, rationalLogHeight (G.model.basis.repr (φ (G.model.basis i)) j) ≤ (p+2)^8) ∧
      (∀ i j, rationalLogHeight (G.model.basis.repr (φ.symm (G.model.basis i)) j) ≤ (p+2)^8)) := by
  obtain ⟨v,hv,hv'⟩ := hK
  have hs : Submodule.span ℚ (Set.range ((pair G.L).toLinearMap ∘ v)) =
      (K.map (pair G.L)).toSubmodule := by
    rw [Set.range_comp, ← Submodule.map_span,hv]
    rfl
  have hh (i : Bool) (l) (j : Fin d) :
      rationalLogHeight (G.model.basis.repr (v l i) j) ≤ p := by
    rw [← proj_rat G]
    exact hv' _ _
  rcases log_choices (e:=G.model.basis) G.model.filtration.lowerCentralSeries_eq_bot
      hcent hp hg.1 hg.2.2.1 _ hs (hh false) (hh true) with
    ⟨χ,⟨hne,hhor,hk⟩,hχ⟩ | hl | hr | ⟨φ,hφ,h₁,h₂⟩
  · left
    rcases hk with h|h
    · exact ⟨false,χ,hne,hhor,hχ,kills_of_zero fun x hx => h _ _ ((mem_pair x).mpr hx)⟩
    · exact ⟨true,χ,hne,hhor,hχ,kills_of_zero fun x hx => h _ _ ((mem_pair x).mpr hx)⟩
  · exact (no_left he hl).elim
  · exact (no_right he hr).elim
  · exact Or.inr ⟨φ,identifies_of_graph hφ,h₁,h₂⟩

end Chowla.Terminal
end
end

-- Chowla.Terminal.Linked
noncomputable section
noncomputable section
namespace Chowla.Terminal


open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop Chowla.Pair
open scoped TensorProduct Classical

variable {s d m : ℕ} {G : Geometry s d} {H p : ℝ}

def Linked (G : Geometry s d) (h u v p q : ℕ) (A T : Nil G) (H r : ℝ) : Prop :=
  ∃ b : ℕ, u ≤ q*b ∧ q*b < u+h ∧ v ≤ p*b ∧ p*b < v+h ∧
    ∃ (K : LieSubalgebra ℚ (Bool → G.L)) (g : JointPath G),
      Split (square G) g K H r ∧ Aligned G g false b q A ∧ Aligned G g true b p T ∧
      ∃ φ : G.L ≃ₗ⁅ℚ⁆ G.L, Identifies K φ ∧
        (∀ i j, rationalLogHeight (G.model.basis.repr (φ (G.model.basis i)) j) ≤ (r+2)^8) ∧
        (∀ i j, rationalLogHeight (G.model.basis.repr (φ.symm (G.model.basis i)) j) ≤ (r+2)^8)

def Links {ι : Type*} (D : Scene) (G : Geometry s d)
    (z : ι → ℕ) (T : ι → Nil G) (E : Lift.Edges ι) (l : ℕ) : Prop :=
  ∀ ⦃i n p q⦄, (p,q) ∈ E i n →
    Linked G D.h (z i) (z n) p q (T i) (T n) (MarkedGraph.width D.h D.Q)
      (log (boost D.x l))

end Chowla.Terminal
end
end

-- Chowla.Terminal.Bands
noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph

open Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

theorem Scene.dyadic (D : Scene) : D.U = PrimeTwist.dyadicPrimes D.Q := by
  unfold Scene.U Law.primes PrimeTwist.dyadicPrimes
  rw [← Nat.cast_ofNat (R:=ℝ) (n:=2), ← Nat.cast_mul,Nat.ceil_natCast,Nat.ceil_natCast]

theorem Q_tendsto (hb : 0 < b) :
    Tendsto (fun D => (D.Q:ℝ)) (scenes a b B C j) atTop :=
  tendsto_atTop_mono' _ ((rate_lt_Q hb 1).mono fun _ h => h.le) (rate_tendsto one_pos)

theorem Q_power (K : ℕ) :
    ∀ᶠ D in scenes a b B C j, (D.Q:ℝ)^K ≤ D.Y := by
  filter_upwards [window,height_power K] with D hw hh
  exact (pow_le_pow_left₀ (by positivity) hw.1.Qh _).trans hh

theorem Y_tendsto (hb : 0 < b) : Tendsto Scene.Y (scenes a b B C j) atTop :=
  tendsto_atTop_mono' _ ((Q_power 1).mono fun _ h => by simpa using h) (Q_tendsto hb)


theorem Q_five_rate (hb : 0 < b) (k : ℕ) :
    ∀ᶠ D in scenes a b B C j, (D.Q:ℝ)^5 * boost D.x k ≤ D.h := by
  filter_upwards [window,rate_lt_Q hb k] with D hw h
  refine (mul_le_mul_of_nonneg_left h.le (by positivity : 0 ≤ (D.Q:ℝ)^5)).trans ?_
  rw [← pow_succ]
  exact (pow_le_pow_right₀ (by linarith [hw.1.Q_two]) (by decide : 5+1 ≤ 20)).trans
    hw.1.long

theorem Scene.Window.Y_le (hw : D.Window a b B C) : D.Y ≤ D.x := by
  have hh : 1 ≤ (D.h:ℝ) := Nat.one_le_cast.mpr hw.h_pos
  have hx := hw.large
  have h₁ : (D.X:ℝ) ≤ 2*D.x := by
    unfold Scene.X
    linarith [Nat.ceil_lt_add_one (show 0 ≤ D.x by linarith)]
  apply (div_le_iff₀ (show 0 < (100:ℝ)*D.h by linarith)).mpr
  exact h₁.trans (by nlinarith)

theorem logY_power_Q (K : ℕ) (hb : (K : ℝ) ≤ b) :
    ∀ᶠ D in scenes a b B C j, (log D.Y)^K ≤ D.Q := by
  filter_upwards [window,scene_scale] with D hw hs
  have h₁ : 0 ≤ log D.Y := log_nonneg (hs.one.trans hs.small)
  have h₂ : log D.Y ≤ log D.x := log_le_log hs.ypos hw.1.Y_le
  refine (pow_le_pow_left₀ h₁ h₂ K).trans ?_
  rw [← Real.exp_log (Real.log_pos hw.1.large),← Real.exp_nat_mul,
    ← Real.exp_log hw.1.Q_pos]
  exact exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hb
    (zero_le_one.trans hw.1.scale)).trans hw.1.lowerQ)

theorem rate_card (hb : 0 < b) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ D in scenes a b B C j, boost D.x k ≤ (D.U.card:ℝ)^t := by
  obtain ⟨K,hK⟩ := exists_nat_gt (1/t)
  filter_upwards [window,rate_pow_card hb k K] with D hw hk
  calc
    _ = boost D.x k ^ (1:ℝ) := (Real.rpow_one _).symm
    _ ≤ boost D.x k ^ ((K:ℝ) * t) :=
      rpow_le_rpow_of_exponent_le (boost_ge_one hw.1.scale k) ((div_lt_iff₀ ht).mp hK).le
    _ = (boost D.x k ^ K)^t := by rw [Real.rpow_mul (boost_pos ..).le,Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow (pow_nonneg (boost_pos ..).le _) hk ht.le

end Chowla.Terminal
end
end

-- Chowla.Forbidden.Scene
noncomputable section
noncomputable section
open Filter Finset Real OAI.Erdos3
open scoped TensorProduct
namespace Chowla.Forbidden


open Direct Terminal Lift MarkedGraph Ladder Levels

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

private lemma long_window {A : ℕ} {T Q h : ℝ}
    (hT : 1 ≤ T) (hq : 32 * Poly.interpolation A < Q) (hh : Q^5*T ≤ h) :
    (2*Q)^4 * max 1 (Poly.interpolation A * (2*T)) < h := by
  have hi := Poly.interpolation_ge A
  have hq' : 0 < Q := by linarith
  have ht' : 0 < T := zero_lt_one.trans_le hT
  rw [max_eq_right (one_le_mul_of_one_le_of_one_le hi (by linarith : 1 ≤ 2*T))]
  apply lt_of_lt_of_le _ hh
  linarith only [mul_lt_mul_of_pos_right hq (show 0 < Q^4*T by positivity)]

private lemma numerical {T T' N : ℝ} (d : ℕ) (hT : 32 ≤ T)
    (hN : T^(3*d+4) ≤ N) (hT' : T^(3*d+4) ≤ T') :
    32*(labelBound d ⌊T⌋₊ : ℝ) ≤ 1/T*N ∧
    16*(formBound d ⌊T⌋₊ : ℝ)*T ≤ T' ∧ 1/T' ≤ 1/T/2 := by
  have ht : 0 < T := by linarith
  have ht' := (pow_pos ht _).trans_le hT'
  have h₁ : 1 ≤ T := by linarith
  refine ⟨?_,?_,?_⟩
  · rw [one_div,inv_mul_eq_div,le_div_iff₀ ht]
    calc
      _ ≤ T * T^(3*d+2) * T := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul hT
          (labelBound_le (by linarith) (Nat.floor_le ht.le)) (by positivity) ht.le) ht.le
      _ = T^(3*d+4) := by rw [pow_add,pow_add]; ring
      _ ≤ _ := hN
  · calc
      _ ≤ T*T^(3*d)*T := mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith) (formBound_le (by linarith) (Nat.floor_le ht.le))
          (by positivity) ht.le) ht.le
      _ = T^(3*d+2) := by rw [pow_add]; ring
      _ ≤ _ := (pow_le_pow_right₀ h₁ (by omega : 3*d+2 ≤ 3*d+4)).trans hT'
  · have h₂ : 2*T ≤ T' :=
      (show 2*T ≤ T^2 by nlinarith).trans
        ((pow_le_pow_right₀ h₁ (by omega : 2 ≤ 3*d+4)).trans hT')
    field_simp
    linarith

theorem parameters (hb : 0 < b) (k d A : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ D in scenes a b B C j,
      (2*(D.Q:ℝ))^4 * max 1 (Poly.interpolation A * (2*boost D.x k)) < D.h ∧
      32*(labelBound d ⌊boost D.x k⌋₊ : ℝ) ≤ 1/boost D.x k*D.U.card ∧
      16*(formBound d ⌊boost D.x k⌋₊ : ℝ)*boost D.x k ≤ boost D.x (k+1) ∧
      1/boost D.x (k+1) ≤ 1/boost D.x k/2 := by
  filter_upwards [Q_five_rate hb k, (Q_tendsto hb).eventually_gt_atTop
    (32 * Poly.interpolation A), (boost_tendsto hk).eventually_ge_atTop 32,
    rate_pow_card hb k (3*d+4),tempo_tendsto.eventually_ge_atTop ((3*d+4:ℕ):ℝ)]
    with D hh hq ht hn hr
  exact ⟨long_window (by linarith) hq hh,
    numerical d ht hn (boost_nat_pow hr ((Nat.cast_nonneg _).trans hr) k)⟩

theorem eventually_intrinsic (hb : 0 < b) (s d k A : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ D in scenes a b B C j, ∀ {G : Geometry s d} {ι : Type*} [Fintype ι]
      {E : Edges ι} {z : ι → ℕ} {f : ι → Word} (T : ι → Nil G),
      Graph E z f D.U D.X D.h D.Q (1 / boost D.x k) →
      (∃ χ : G.L →ₗ[ℚ] ℚ, χ ≠ 0 ∧ Subdirect.Horizontal χ ∧
        (∀ i, rationalLogHeight (χ (G.model.basis i)) ≤ log (boost D.x k)) ∧
        ∃ V : Finset ι, D.Y ≤ boost D.x (k+1) * V.card ∧
          ∀ i ∈ V, Horizontal.Approx χ (T i) A (z i) D.h (boost D.x k)) ∨
      (∃ E' : Edges ι, E' ≤ E ∧ Graph E' z f D.U D.X D.h D.Q (1 / boost D.x (k+1)) ∧
        Safe E' z T A D.h (boost D.x k) D.Q) := by
  filter_upwards [parameters hb k d A hk] with D hpar
  intro G ι hι E z f T hg
  have ht := boost_pos D.x k
  rcases intrinsic hg (by positivity) T ht.le hpar.1 hpar.2.1 with
    ⟨χ,hχ,V,hv,hV⟩ | ⟨E',hs,hg',he⟩
  · obtain ⟨h₁,h₂,h₃⟩ := mem_forms.mp hχ
    refine .inl ⟨χ,h₁,h₂,fun i => Subdirect.logHeight_le (h₃ i)
      (by rw [Real.exp_log ht]; exact Nat.floor_le ht.le),V,?_,hV⟩
    change 1 / boost D.x k * D.Y < _ at hv
    rw [one_div,inv_mul_eq_div,div_lt_iff₀ ht] at hv
    exact hv.le.trans (by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right hpar.2.2.1 (by positivity))
  exact .inr ⟨E',hs,graph_mono hg' hpar.2.2.2,he⟩

end Chowla.Forbidden
end
end

-- Chowla.Terminal.Incidence
noncomputable section
noncomputable section
namespace Chowla.Terminal


open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct
open scoped TensorProduct Classical

variable {s d m : ℕ} {G : Geometry s d} {H p : ℝ}

open Finset Filter Levels MarkedGraph Ladder

variable {D : Scene} {V : Finset ℕ} {k l A : ℕ} {ι : Type*}

def Obstructed (D : Scene) (G : Geometry s d) (z : ι → ℕ)
    (T : ι → Nil G) (A k : ℕ) : Prop :=
  ∃ χ : G.L →ₗ[ℚ] ℚ, χ ≠ 0 ∧ Subdirect.Horizontal χ ∧
    (∀ i, rationalLogHeight (χ (G.model.basis i)) ≤ log (boost D.x k)) ∧
    ∃ W : Finset ι, D.Y ≤ boost D.x k * W.card ∧
      ∀ i ∈ W, Horizontal.Approx χ (T i) A (z i) D.h (boost D.x k)

theorem selected {T : ι → Nil G} {z : ι → ℕ} {f : ι → Word}
    (h : Obstructed D G z T A l)
    (hb : Blocks D.X D.h z) (hz : Function.Injective z)
    (hl : ∀ i, D.Large (boost D.x k) (z i) (f i))
    (ht : ∀ i, Native G D.h (log (boost D.x k)) (z i) (f i) (T i))
    (hr : 1 ≤ R D.x) (hx : 1 ≤ tempo D.x) :
    ∃ χ : G.L →ₗ[ℚ] ℚ, χ ≠ 0 ∧ Subdirect.Horizontal χ ∧
      (∀ i, rationalLogHeight (χ (G.model.basis i)) ≤ log (boost D.x (max k l))) ∧
      D.Many (boost D.x (max k l)) (fun u g => ∃ t : Nil G,
        Native G D.h (log (boost D.x (max k l))) u g t ∧
        Horizontal.Approx χ t A u D.h (boost D.x (max k l))) := by

  obtain ⟨χ,hχ,hhor,hχ',W,hW,happ⟩ := h
  have hk := boost_mono hx (le_max_left k l)
  have hl' := boost_mono hx (le_max_right k l)
  have hh : Blocks D.X D.h (fun w : W.image z => w.val) := by
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact hb.extent i
    · rintro ⟨x,hx⟩ ⟨y,hy⟩ hne
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact hb.sep i j (fun he => hne (Subtype.ext (congrArg z he)))
  refine ⟨χ,hχ,hhor,fun i => (hχ' i).trans (log_le_log (boost_pos ..) hl'),
    boost_ge_one hr _,W.image z,hh,?_,?_⟩
  · rw [card_image_of_injective _ hz]
    exact hW.trans (mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg _))
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ⟨f i,⟨T i,(ht i).mono (log_le_log (boost_pos ..) hk),(happ i hi).mono hl'⟩,
      (hl i).mono hk⟩

end Chowla.Terminal
end
end

-- Chowla.Terminal.ReductionStep
noncomputable section
noncomputable section
namespace Chowla.Terminal


open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop Chowla.Pair
open scoped TensorProduct Classical

variable {s d m : ℕ} {G : Geometry s d} {H p : ℝ}

open Finset Filter Levels MarkedGraph Ladder

variable {D : Scene} {V : Finset ℕ} {k l A : ℕ} {ι : Type*}

def Elimination (F : Filter Scene) (s d : ℕ) : Prop :=
  ∀ A k : ℕ, 1 ≤ k → ∃ S K : ℕ, ∀ᶠ D in F,
    ∀ (G : Geometry s d) (χ : G.L →ₗ[ℚ] ℚ),
      Subdirect.Horizontal χ → χ ≠ 0 →
      (∀ i, rationalLogHeight (χ (G.model.basis i)) ≤ log (boost D.x k)) →
      D.Many (boost D.x k) (fun u f => ∃ T : Nil G,
        Native G D.h (log (boost D.x k)) u f T ∧ Horizontal.Approx χ T A u D.h (boost D.x k)) →
      Drop D d S K

def Projection (F : Filter Scene) (s d : ℕ) : Prop :=
  ∀ k l : ℕ, 1 ≤ k → 1 ≤ l →
    ∃ A K : ℕ, ∀ᶠ D in F, ∀ {G : Geometry s d} {ι : Type} [Fintype ι]
      {E : Lift.Edges ι} {z : ι → ℕ} {f : ι → Word} (T : ι → Nil G),
      (∃ x y : G.L, ⁅x,y⁆ ≠ 0) →
      G.model.GeometryComplexityLE (log (boost D.x l)) →
      Graph E z f D.U D.X D.h D.Q (1 / boost D.x k) →
      Links D G z T E l →
      Obstructed D G z T A K

variable {a b B C : ℝ} {j : ℕ}

theorem Elimination.drop (h : Elimination (scenes a b B C j) s d)
    (k A l : ℕ) (hk : 1 ≤ k) :
    ∃ S K : ℕ, ∀ᶠ D in scenes a b B C j, ∀ {G : Geometry s d} {V : Finset ℕ}
      {T : V → Nil G} {f : V → Word},
      Blocks D.X D.h (fun i : V => i.val) →
      (∀ i : V, D.Large (boost D.x k) i.val (f i)) →
      (∀ i : V, Native G D.h (log (boost D.x k)) i.val (f i) (T i)) →
      Obstructed D G (fun i : V => i.val) T A l →
      Drop D d S K := by
  obtain ⟨S,K,hK⟩ := h A (max k l) (hk.trans (le_max_left ..))
  refine ⟨S,K,?_⟩
  filter_upwards [window,tempo_tendsto.eventually_ge_atTop 1,hK] with D hw hx hD
  intro G V T f hb hl hn ho
  obtain ⟨χ,hχ,hhor,hb',hm⟩ := selected ho hb Subtype.val_injective hl hn hw.1.scale hx
  exact hD G χ hhor hχ hb' hm

end Chowla.Terminal
end
end

-- Chowla.Terminal.Clean
noncomputable section
noncomputable section
namespace Chowla.Terminal


open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop Chowla.Pair
open scoped TensorProduct Classical

variable {s d m : ℕ} {G : Geometry s d} {H p : ℝ}

open Filter Finset Levels Ladder MarkedGraph Forbidden

variable {D : Scene} {k l n A : ℕ} {ι : Type*}
    {E : Lift.Edges ι} {z : ι → ℕ} {f : ι → Word} {T : ι → Nil G}
    {a b B C : ℝ} {j : ℕ}

theorem links_of_safe [Fintype ι] (h₀ : 0 < D.h) (hr : 0 ≤ log (boost D.x l))
    (hgeom : G.model.GeometryComplexityLE (log (boost D.x l)))
    (hcent : Module.finrank ℚ (LieAlgebra.center ℚ G.L) = 1)
    (h₁ : (log (boost D.x l)+2)^30 ≤ log (boost D.x k))
    (h₂ : (log (boost D.x l)+A)^A ≤ log (boost D.x k))
    (hc : AlignedBound s A)
    (hgraph : Graph E z f D.U D.X D.h D.Q (1 / boost D.x n))
    (hs : Safe E z T s D.h (boost D.x k) D.Q)
    (h : Comparisons D G z T E l) :
    Links D G z T E l := by
  intro i j p q he
  obtain ⟨t,hi,hi',hj,hj',K,g,hK,hE,hsplit,ha,hb⟩ := h he
  rcases pair_choices G hcent hr hgeom hK hE with
    ⟨o,χ,hχ,hhor,hχ',ho⟩ | hg
  · exfalso
    have hm : χ ∈ forms G.model.basis ⌊boost D.x k⌋₊ := by
      rw [← exp_log (boost_pos ..),mem_forms_exp]
      exact ⟨hχ,hhor,fun j => (hχ' j).trans h₁⟩

    have hB : exp ((log (boost D.x l)+A)^A) ≤ boost D.x k :=
      (exp_le_exp.mpr h₂).trans_eq (exp_log (boost_pos ..))
    obtain ⟨hp,hq⟩ := hgraph.positions.labels he
    have hq₀ := hgraph.positions.qpos
    cases o
    · have hv := hc (G:=G) (i:=false) hr hgeom.1 hq₀
        (hgraph.positions.band q hq).1 h₀ hi hi' hhor hχ' ho hsplit ha
      exact (hs he χ hm).1 (Approx.mono hv hB)
    · have hv := hc (G:=G) (i:=true) hr hgeom.1 hq₀
        (hgraph.positions.band p hp).1 h₀ hj hj' hhor hχ' ho hsplit hb
      exact (hs he χ hm).2 (Approx.mono hv hB)
  · exact ⟨t,hi,hi',hj,hj',K,g,hsplit,ha,hb,hg⟩

def reserve (n l A : ℕ) : ℕ := max (n+1) (max ((l+1)*30) ((l+1)*A))

theorem reserve_ge (n l A : ℕ) : n+1 ≤ reserve n l A := le_max_left ..

theorem reserve_bounds (n l A : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      (log (boost x l)+2)^30 ≤ log (boost x (reserve n l A)) ∧
      (log (boost x l)+A)^A ≤ log (boost x (reserve n l A)) := by
  filter_upwards [boost_comp l 30,boost_comp l A,tempo_large.eventually_ge_atTop 1,
    R_tendsto.eventually_ge_atTop 1] with x ht hu hv hw
  have hr := log_nonneg (boost_ge_one hw l)
  constructor
  · have hx : 0 ≤ log (boost x l)+2 := by linarith
    have hh : (log (boost x l)+2)^30 ≤ (log (boost x l)+(↑(30:ℕ):ℝ))^30 :=
      pow_le_pow_left₀ hx (by norm_num) _
    exact (hh.trans ht).trans (log_le_log (boost_pos ..) (boost_mono hv
      ((le_max_left ..).trans (le_max_right ..))))
  · exact hu.trans (log_le_log (boost_pos ..) (boost_mono hv
      ((le_max_right ..).trans (le_max_right ..))))

theorem clean (hb : 0 < b) (s d n l A : ℕ) (hc : AlignedBound s A) :
    let k := reserve n l A
    ∀ᶠ D in scenes a b B C j, ∀ {G : Geometry s d} {ι : Type*} [Fintype ι]
      {E : Lift.Edges ι} {z : ι → ℕ} {f : ι → Word} {T : ι → Nil G},
      G.model.GeometryComplexityLE (log (boost D.x l)) →
      Module.finrank ℚ (LieAlgebra.center ℚ G.L) = 1 →
      Graph E z f D.U D.X D.h D.Q (1 / boost D.x n) → Comparisons D G z T E l →
      Obstructed D G z T s (k+1) ∨
        ∃ E' : Lift.Edges ι, Graph E' z f D.U D.X D.h D.Q (1 / boost D.x (k+1)) ∧
          Links D G z T E' l := by

  intro k
  have hn : n+1 ≤ k := reserve_ge ..
  have hk : 1 ≤ k := by omega
  filter_upwards [window, tempo_tendsto.eventually_ge_atTop 1,
    large_x.eventually (reserve_bounds n l A), eventually_intrinsic hb s d k s hk]
    with D hw hx hbounds hsel
  intro G ι _ E z f T hg hcent hgraph hcomp
  have hr := boost_mono hx (show n ≤ k by omega)
  have h₁ := graph_mono hgraph (one_div_le_one_div_of_le (boost_pos ..) hr)
  rcases hsel T h₁ with ⟨χ,hχ,hhor,hχ',V,hv,hV⟩ | ⟨E',hsub,hG,hSafe⟩
  · have hR := boost_mono hx (Nat.le_succ k)
    exact Or.inl ⟨χ,hχ,hhor,fun i => (hχ' i).trans (log_le_log (boost_pos ..) hR),
      V,hv,fun i hi => (hV i hi).mono hR⟩
  · exact Or.inr ⟨E',hG,links_of_safe hw.1.h_pos
      (log_nonneg (boost_ge_one hw.1.scale l)) hg hcent hbounds.1 hbounds.2 hc
      hG hSafe (hcomp.sub hsub)⟩

end Chowla.Terminal
end
end

-- Chowla.Terminal.Vertical
noncomputable section
noncomputable section
namespace Chowla.Terminal


open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop Chowla.Pair
open scoped TensorProduct Classical

variable {s d m : ℕ} {G : Geometry s d} {H p : ℝ}

open Finset Filter Levels MarkedGraph Ladder

variable {D : Scene} {V : Finset ℕ} {k l A : ℕ} {ι : Type*}

variable {a b B C : ℝ} {j : ℕ}

theorem vertical_drop (hb : 0 < b) (s d k n A : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hel : Elimination (scenes a b B C j) s d)
    (hproj : Projection (scenes a b B C j) s d)
    (hc : Forbidden.AlignedBound s A) :
    ∃ S K : ℕ, ∀ᶠ D in scenes a b B C j,
      ∀ G : Geometry s d, VerticalGraph D G k n → Drop D d S K := by
  let l := (k+3)*n
  have hkl : k ≤ l := (Nat.le_add_right k 3).trans (Nat.le_mul_of_pos_right _ hn)
  let r := reserve (k+2) l A + 1
  obtain ⟨A',k',hpro⟩ := hproj r l (Nat.succ_pos _) (hk.trans hkl)
  obtain ⟨S₁,K₁,h₁⟩ := hel.drop k s r hk
  obtain ⟨S₂,K₂,h₂⟩ := hel.drop k A' k' hk
  refine ⟨max S₁ S₂,max K₁ K₂,?_⟩
  filter_upwards [tempo_tendsto.eventually_ge_atTop 1, h₁, h₂, hpro,
    clean (a:=a) (B:=B) (C:=C) (j:=j) hb s d (k+2) l A hc] with D hx h₁ h₂ hpro hclean
  intro G hG
  obtain ⟨V,f,T,E,hb',_,hl,ht,_,hg,hc'⟩ := hG.data
  have hgeom := GeometryComplexityLE.mono G.model hG.geometry (log_le_log (boost_pos ..) (boost_mono hx hkl))

  rcases hclean hgeom hG.center hg hc' with ho | ⟨E',hgraph,hlink⟩
  · exact (h₁ hb' hl ht ho).mono hx (le_max_left ..) (le_max_left ..)
  · have hLie := hG.nonabelian
    push Not at hLie
    have hobs := hpro T hLie hgeom hgraph hlink
    exact (h₂ hb' hl ht hobs).mono hx (le_max_right ..) (le_max_right ..)

end Chowla.Terminal
end
end

-- Chowla.Terminal.Model
noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph

open OAI.Erdos3 Real Direct
open scoped TensorProduct

variable {s d : ℕ} {G : Geometry s d} {h u : ℕ} {p q : ℝ} {f : Word} {D : Scene}

variable {a b B C : ℝ} {j : ℕ}

theorem localSum_of_descent
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C) (hj : 1 ≤ j)
    (hd : Descent (scenes a b B C j)) (G : Geometry s d) (q : ℝ) :
    ∀ᶠ D in scenes a b B C j,
      @LocalSum _ (Chowla.Signal.profile D.sig) (intrinsicFamily G q) D.S D.U D.j D.h D.X (1/(R D.x)^2) := by
  filter_upwards [window,MarkedArithmetic.massError ha hb hB hC hj,
    hd.exclude s d 2 (by decide),rad_tendsto.eventually_ge_atTop 4,
    log_rad_tendsto.eventually_ge_atTop 3, log_rad_tendsto.eventually_ge_atTop q]
    with D hw hm he hr hq hq'
  have hr' : 0 < R D.x := by linarith
  have ht : 4*(R D.x)^2 ≤ rate D.x 2 := calc
    _ ≤ (R D.x)^3 := by
      rw [pow_succ (R D.x) 2, mul_comm]
      exact mul_le_mul_of_nonneg_left hr (sq_nonneg _)
    _ = rate D.x 1 ^ 3 := by rw [rate_one hr']
    _ ≤ _ := rate_nat_pow (A:=3) (by simpa using hq) (by linarith) 1
  have hp : 0 ≤ log (rate D.x 2) := log_nonneg (rate_ge_one hw.1.scale 2)
  have hpq : q ≤ log (rate D.x 2) := by
    rw [rate,log_exp]
    nlinarith
  by_contra h
  have hh : 0 < D.h := (pow_pos (zero_lt_two.trans_le hw.1.posQ) _).trans_le hw.1.length
  apply he G
  exact ((Scene.many_of_large hh hw.1.scale hm h).mono ht).map
    (fun _ _ hl hf => hf.intrinsic (hl.ne_zero hh) hp hpq)

def AllDescent (b : ℝ) : Prop :=
  ∀ a B : ℝ, 0 < a → b ≤ B →
    ∀ᶠ j : ℕ in atTop, ∀ C : ℝ, 0 < C → Descent (scenes a b B C j)

theorem AllDescent.estimate (hb : 1000000 ≤ b) (h : AllDescent b)
    (G : Geometry s d) (q : ℝ) :
    ModelEstimate (intrinsicFamily G q) b := by
  intro a B ha hB
  filter_upwards [h a B ha hB,eventually_ge_atTop 1] with j hj hj'
  intro C hC
  have hd := localSum_of_descent ha hb hB hC hj' (hj C hC) G q
  exact along_iff.mp hd

end Chowla.Terminal
end
end
