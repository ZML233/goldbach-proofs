import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A065Sieve
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A069MarkedArithmetic
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A076Lift

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.MarkedGraph.Arithmetic
/-! # The two arithmetic inputs to graph extraction -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace ArrayChowla.MarkedGraph
open ArrayChowla.Levels.Band


open ArrayChowla.MarkedArithmetic Real

variable {S T : Finset ℕ} {ε p B P Y Z H L r : ℝ} {X h j d c M n : ℕ}

theorem blockMass_sub (S T : Finset ℕ) (j h x : ℕ) :
    blockMass S T j h x - h = ∑ i ∈ range h, (ν S j (x+i) * mark T (x+i) - 1) := by
  rw [blockMass, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, sum_sub_distrib]
  simp [weight]

/-- The first arithmetic input is the joint sliding estimate. -/
theorem select_joint {rowTag : ℕ} [σ₀ : Signal rowTag] {f : ℕ → ℕ → ℂ} (hh : 0 < h) (he : 0 < ε)
    (hf : ∀ x ∈ Ico X (2*X), UnitTest (f x))
    (hc : ε * X * h ≤ ∑ x ∈ Ico X (2*X), ‖score S T j h x (f x)‖)
    (hε : 40 * exp (-p/16) ≤ ε)
    (hm : (∑ x ∈ Ico X (X+X), |∑ i ∈ range h, (ν S j (x+i)*mark T (x+i)-1)|)
      ≤ 5*X*h*exp (-p/16)) :
    ∃ V ⊆ Ico X (2*X), (ε/4) * height X h ≤ V.card ∧
      Blocks X h (fun x : V => x.val) ∧ ∀ x ∈ V, Good S T j h f ε x := by
  apply select_blocks hh he hf hc
  simp_rw [blockMass_sub, two_mul]
  refine hm.trans ?_
  linarith only [mul_le_mul_of_nonneg_right hε (show 0 ≤ (X:ℝ)*h by positivity)]

variable {ι : Type*} {f : ι → ℕ → ℂ}

/-- Every local piece of a labelled product admits a cyclic test. -/
def PairTests (T : Finset ℕ) (d c M : ℕ) (p B : ℝ) (f : ι → ℕ → ℂ) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, ∀ (i l : ι) (x : ℕ),
    AllowedOn d c M p B x (pair (f i) (f l) a b)

/-- Specialize the inner sliding estimate to the two varying labels.
The vertices may change from one starting point to the next. -/
theorem PairTests.discrepancy (hf : PairTests T d c M p B f)
    (hm : ∀ (g : ℕ → ℕ → ℂ), (∀ x ∈ Ico 0 (0+n), AllowedOn d c M p B x (g x)) →
      (∑ x ∈ Ico 0 (0+n), ‖∑ i ∈ range M, ((ν S j (x+i)-1:ℝ):ℂ)*g x (x+i)‖)
        ≤ 5*n*M*exp (-p/16)) :
    Discrepancy S T j n M f (5*exp (-p/16)) := by
  intro a ha b hb i l
  have hs := hm (fun x => pair (f (i x)) (f (l x)) a b)
    (fun x _ => hf a ha b hb (i x) (l x) x)
  rw [zero_add, show Ico 0 n = range n by ext i; simp] at hs
  exact hs.trans_eq (by ring)

theorem PairTests.extract {rowTag : ℕ} [σ₀ : Signal rowTag] [Fintype ι] (act : Acts T) {Q δ σ : ℝ} {z : ι → ℕ}
    (a : Scale X h Q) (b : Blocks X h z) (g : Primes S T Q)
    (hf : ∀ i, Supported (z i) h (f i)) (hu : ∀ i, UnitTest (f i))
    (hδ : 0 < δ) (hσ : 0 < σ) (hv : δ * height X h ≤ Fintype.card ι)
    (hb : ∀ i, σ*h ≤ ‖score S T j h (z i) (f i)‖)
    (ht : PairTests T d c (step h Q) p B f)
    (hm : ∀ (w : ℕ → ℕ → ℂ), (∀ x ∈ Ico 0 (0+length X Q),
        AllowedOn d c (step h Q) p B x (w x)) →
      (∑ x ∈ Ico 0 (0+length X Q), ‖∑ i ∈ range (step h Q),
        ((ν S j (x+i)-1:ℝ):ℂ)*w x (x+i)‖) ≤ 5*length X Q*step h Q*exp (-p/16))
    (hk : 128 * (5*exp (-p/16)) ≤ (δ * σ / 100)^2)
    (hn : 4 ≤ (δ * σ / 100)^2 * T.card) :
    ∃ E, Graph E z f T X h Q ((δ * σ / 100)^2/4) :=
  extract_per_vertex act a b g hf hu hδ hσ hv hb (ht.discrepancy hm) hk hn

end ArrayChowla.MarkedGraph
end
end

-- Chowla.MarkedGraph.Piece
/-! # Arithmetic replacement for two periodically weighted interval words -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace ArrayChowla.MarkedGraph
open ArrayChowla.Levels.Band

open OAI.Erdos3 Real ArrayChowla.MarkedArithmetic

/-- A periodic factor and a cut are stored independently of the orbit. -/
def Piece (R : ℝ) (u : ℤ → ℂ) (f : ℕ → ℂ) : Prop :=
  ∃ l r m : ℕ, 0 < m ∧ (m:ℝ) ≤ R ∧ ∃ ψ : ℕ → ℂ, Function.Periodic ψ m ∧
    (∀ n, ‖ψ n‖ ≤ 1) ∧ ∀ n, f n = if n ∈ Ico l r then ψ n * u n else 0

private lemma periodic_val {ψ : ℕ → ℂ} {m : ℕ} [NeZero m] (h : Function.Periodic ψ m)
    (n : ℕ) : ψ (n:ZMod m).val = ψ n := by
  rw [ZMod.val_natCast]
  have hs := h.nat_mul (n/m) (n % m)
  change ψ (n % m + (n/m)*m) = ψ (n % m) at hs
  rw [Nat.mul_comm (n/m),Nat.mod_add_div] at hs
  exact hs.symm

variable {R p B : ℝ} {d c M a b x : ℕ} {u v : ℤ → ℂ} {f g : ℕ → ℂ}

/-- The full word paired against a label (a,b), viewed from the
start of a sliding interval x. The conjugation here accounts for the
convention used by the cyclic correlation. -/
def productWord (u v : ℤ → ℂ) (a b x : ℕ) (n : ℤ) : ℂ :=
  star (u (b*n + (b*x:ℕ))) * v (a*n + (a*x:ℕ))

theorem Piece.allowed (hf : Piece R u f) (hg : Piece R v g)
    (hw : Direct.CyclicWitness d c p (productWord u v a b x))
    (hunit : ∀ n, ‖productWord u v a b x n‖ ≤ 1) (hr : R^2 ≤ exp B) (M : ℕ) :
    AllowedOn d c M p B x (pair f g a b) := by
  obtain ⟨l,r,m,hm,hR,ψ,hper,hbound,he⟩ := hf
  obtain ⟨l',r',m',hm',hR',φ,hper',hbound',he'⟩ := hg
  let S (i : ℕ) := b*x + b*i ∈ Ico l r ∧ a*x+a*i ∈ Ico l' r'
  have hc (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (hi : S i) (hk : S k) : S j := by
    have h₁ := Nat.mul_le_mul_left a hij
    have h₂ := Nat.mul_le_mul_left a hjk
    have h₃ := Nat.mul_le_mul_left b hij
    have h₄ := Nat.mul_le_mul_left b hjk
    simp only [S,mem_Ico] at hi hk ⊢
    omega
  obtain ⟨l₀,r₀,hl,hr₀,hcut⟩ := Abelian.clip M S hc
  let ψ₀ (n : ℕ) := star (ψ (b*x+b*n)) * φ (a*x+a*n)
  have hp : Function.Periodic ψ₀ (m*m') := by
    have h₁ := Abelian.periodic_multiple (Abelian.periodic_affine hper (b*x) b)
      (dvd_mul_right m m')
    have h₂ := Abelian.periodic_multiple (Abelian.periodic_affine hper' (a*x) a)
      (dvd_mul_left m' m)
    exact fun n => congrArg₂ (· * ·) (congrArg star (h₁ n)) (h₂ n)
  have hψ (i : ℕ) : ‖ψ₀ i‖ ≤ 1 := by
    unfold ψ₀
    rw [norm_mul,norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hbound _)).trans (hbound' _)
  let _ : NeZero (m*m') := ⟨(Nat.mul_pos hm hm').ne'⟩
  let w (z : ZMod (m*m')) := ψ₀ z.val
  have hsum : (∑ z, ‖w z‖) ≤ exp B := by
    refine (sum_le_sum (fun z _ => hψ z.val)).trans ?_
    simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one,Nat.cast_mul]
    exact (mul_le_mul hR hR' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hR)).trans
      (by rwa [← sq])
  let u₀ (n : ℤ) := productWord u v a b x n * finiteIndicator (Ico (l₀:ℤ) r₀) n *
    w (n:ZMod (m*m'))
  refine ⟨u₀,⟨productWord u v a b x,hw,hunit,m*m',inferInstance,w,fun z => hψ z.val,
    hsum,l₀,r₀,hl,hr₀,rfl⟩,?_⟩
  intro i hi
  have hi' : (i:ℤ) ∈ Ico (l₀:ℤ) r₀ ↔ S i := by
    rw [show ((i:ℤ) ∈ Ico (l₀:ℤ) r₀) ↔ i ∈ Ico l₀ r₀ by simp,
      hcut,and_iff_right (mem_range.mp hi)]
  have hw' : w (↑(i:ℤ)) = ψ₀ i := by
    rw [Int.cast_natCast]
    exact periodic_val hp i
  unfold u₀
  rw [hw',pair,he,he',Nat.mul_add b,Nat.mul_add a]
  simp only [finiteIndicator,hi',S,productWord,ψ₀,Int.natCast_add,Int.natCast_mul,
    (add_comm) ((b:ℤ)*(i:ℤ)),add_comm ((a:ℤ)*(i:ℤ)),starRingEnd_apply]
  split_ifs <;> simp_all only [star_zero,star_mul,star_star,mul_zero,zero_mul,mul_one,
    and_self,not_true_eq_false,not_false_eq_true,false_and,and_false]
  ring

end ArrayChowla.MarkedGraph
end
end

-- Chowla.Abelian.Edge
/-! # Writing one overlap on its actual cofactor interval

The same integral center works in both orientations. It lies in the
support interval of each dilated test, even if the multiplier happens
to vanish at that center.
-/

noncomputable section
noncomputable section
open Finset Polynomial
open scoped ComplexConjugate

namespace ArrayChowla.Abelian
open Sieve (ePhase ePhase_sub)
open MarkedGraph (width overlap pair position)

variable {ι : Type*} {k h M p q : ℕ} {P : ι → ℝ[X]} {z : ι → ℕ}
  {f : ι → ℕ → ℂ} {i j : ι} {B Q : ℝ}

lemma pair_interval (hf : Test k h (z i) B (P i) (f i))
    (hg : Test k h (z j) B (P j) (f j)) (M p q : ℕ) :
    ∃ l r : ℕ, l ≤ r ∧
      (∀ n ∈ Ico l r, z i ≤ q*n ∧ q*n < z i+h ∧ z j ≤ p*n ∧ p*n < z j+h) ∧
      ∃ ψ : ℕ → ℂ, (∀ n, ‖ψ n‖ ≤ 1) ∧
        (∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ B^2 ∧ Function.Periodic ψ d) ∧
        overlap M (f i) (f j) p q =
          phaseSum (taylor (l:ℝ) (Lift.Poly.edge P i j p q)) ψ (r-l) := by
  obtain ⟨u,v,d,hu,_,hv,hd,hdB,ψ,hper,hunit,he⟩ := hf.data
  obtain ⟨u',v',d',hu',_,hv',hd',hdB',φ,hper',hunit',he'⟩ := hg.data
  let F (n : ℕ) := q*n ∈ Ico u v ∧ p*n ∈ Ico u' v'
  have hc (x y z : ℕ) (hx : x ≤ y) (hy : y ≤ z) (h₁ : F x) (h₂ : F z) : F y := by
    have h₃ := Nat.mul_le_mul_left q hx
    have h₄ := Nat.mul_le_mul_left q hy
    have h₅ := Nat.mul_le_mul_left p hx
    have h₆ := Nat.mul_le_mul_left p hy
    simp only [F,mem_Ico] at h₁ h₂ ⊢
    omega
  obtain ⟨l,r,hl,_,hr⟩ := clip M F hc
  refine ⟨l,r,hl,?_,fun n => ψ (q*(l+n)) * conj (φ (p*(l+n))),?_,
    ⟨d*d',Nat.mul_pos hd hd',?_,?_⟩,?_⟩
  · intro n hn
    have hs := ((hr n).mp hn).2
    simp only [F,mem_Ico] at hs
    omega
  · intro n
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hunit _)).trans (hunit' _)
  · rw [Nat.cast_mul,sq]
    exact mul_le_mul hdB hdB' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hdB)
  · have h₁ : Function.Periodic (fun n => ψ (q*(l+n))) (d*d') := by
      simpa only [Nat.mul_add] using
        periodic_multiple (periodic_affine hper (q*l) q) (dvd_mul_right d d')
    have h₂ : Function.Periodic (fun n => φ (p*(l+n))) (d*d') := by
      simpa only [Nat.mul_add] using
        periodic_multiple (periodic_affine hper' (p*l) p) (dvd_mul_left d' d)
    exact fun n => congrArg₂ (· * ·) (h₁ n) (congrArg conj (h₂ n))
  · have hsub : Ico l r ⊆ range M := fun n hn => mem_range.mpr ((hr n).mp hn).1
    have hcut : overlap M (f i) (f j) p q = ∑ n ∈ Ico l r, pair (f i) (f j) p q n := by
      symm
      refine sum_subset hsub fun n hn hh => ?_
      have hnot : ¬ F n := fun hfn => hh ((hr n).mpr ⟨mem_range.mp hn,hfn⟩)
      rw [pair,he,he']
      by_cases hn' : q*n ∈ Ico u v
      · have h₁ : p*n ∉ Ico u' v' := fun ha => hnot ⟨hn',ha⟩
        rw [ite_eq_right h₁,map_zero,mul_zero]
      · rw [ite_eq_right hn',zero_mul]
    rw [hcut,sum_Ico_eq_sum_range]
    refine sum_congr rfl fun n hn => ?_
    have hu₁ : l+n ∈ Ico l r := mem_Ico.mpr ⟨by omega,by have := mem_range.mp hn;omega⟩
    obtain ⟨h₁,h₂⟩ := ((hr _).mp hu₁).2
    rw [pair,he,he',ite_eq_left h₁,ite_eq_left h₂]
    simp only [Lift.Poly.edge,taylor_eval,eval_sub,eval_comp,eval_mul,eval_C,eval_X,
      ePhase_sub,Nat.cast_add,Nat.cast_mul,map_mul,starRingEnd_apply,add_comm (l:ℝ)]
    ring

lemma center_near {u n : ℕ} (hh : 0 < (h:ℝ)) (hQ : 0 < Q) (hq : Q ≤ q)
    (hl : u ≤ q*n) (hr : q*n < u+h) :
    |(n:ℝ) - (100*h:ℝ)*position h u/q| ≤ (100*h:ℝ)/Q := by
  have hq' := hQ.trans_le hq
  have he : (100*h:ℝ)*position h u = u := by unfold position; field_simp
  have h₁ : (u:ℝ) ≤ q*(n:ℝ) := by exact_mod_cast hl
  have h₂ : q*(n:ℝ) < (u:ℝ)+h := by exact_mod_cast hr
  rw [he,← mul_div_cancel_left₀ (n:ℝ) hq'.ne',← sub_div,abs_div,abs_of_pos hq']
  exact div_le_div₀ (by positivity) (abs_le.mpr (by constructor <;> linarith)) hQ hq

lemma length_le {u l r : ℕ} (hQ : 0 < Q) (hq : Q ≤ q)
    (hw : 1 ≤ width h Q) (hl : l < r)
    (hs : ∀ n ∈ Ico l r, u ≤ q*n ∧ q*n < u+h) :
    (↑(r-l:ℕ):ℝ) ≤ 2 * width h Q := by
  have h₁ := (hs l (mem_Ico.mpr ⟨le_rfl,hl⟩)).1
  have h₂ := (hs (r-1) (mem_Ico.mpr ⟨by omega,by omega⟩)).2
  have h₃ : q*((r-1)-l) ≤ h := by rw [Nat.mul_sub];omega
  have h₄ : (↑((r-1)-l:ℕ):ℝ) ≤ width h Q := by
    rw [width,le_div_iff₀ hQ,mul_comm]
    exact (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)).trans (by exact_mod_cast h₃)
  rw [show r-l = ((r-1)-l)+1 by omega,Nat.cast_add,Nat.cast_one]
  linarith

lemma degree_edge (hp : (P i).natDegree ≤ k) (hr : (P j).natDegree ≤ k)
    (p q : ℕ) (x : ℝ) :
    (taylor x (Lift.Poly.edge P i j p q)).natDegree ≤ k := by
  rw [natDegree_taylor,Lift.Poly.edge]
  exact (natDegree_sub_le _ _).trans (max_le (by simpa using degree_affine hp q 0)
    (by simpa using degree_affine hr p 0))

/-- The origin returned here is integral. In particular the irrational
parts of the Taylor coefficients can use one denominator independent
of the distance from the origin of the original polynomial. -/
theorem pair_bias (hf : Test k h (z i) B (P i) (f i))
    (hg : Test k h (z j) B (P j) (f j)) (hB : 2 ≤ B)
    (hh : 0 < (h:ℝ)) (hQ : 0 < Q) (hp : Q ≤ p) (hq : Q ≤ q)
    (hw : 1 ≤ width h Q) (hs : width h Q ≤ B * ‖overlap M (f i) (f j) p q‖) :
    ∃ (m : ℤ) (N : ℕ) (ψ : ℕ → ℂ),
      |(m:ℝ)-(100*h:ℝ)*position h (z i)/q| ≤ (100*h:ℝ)/Q ∧
      |(m:ℝ)-(100*h:ℝ)*position h (z j)/p| ≤ (100*h:ℝ)/Q ∧
      width h Q ≤ B*N ∧
      Bias (taylor (m:ℝ) (Lift.Poly.edge P i j p q)) ψ N (B^2) := by
  obtain ⟨l,r,hl,hh',ψ,hu,hper,he⟩ := pair_interval (z := z) (P := P) (f := f) hf hg M p q
  rw [he] at hs
  have hb : 0 < B := by linarith
  have hn := hs.trans (mul_le_mul_of_nonneg_left (phaseSum_le hu _ _) hb.le)
  have hl' : l < r := by
    by_contra! hn'
    rw [Nat.sub_eq_zero_of_le hn', Nat.cast_zero, mul_zero] at hn
    linarith
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hh' l (mem_Ico.mpr ⟨le_rfl,hl'⟩)
  refine ⟨l,r-l,ψ,?_,?_,hn,hu,hper,?_⟩
  · rw [Int.cast_natCast]
    exact center_near hh hQ hq h₁ h₂
  · rw [Int.cast_natCast]
    exact center_near hh hQ hp h₃ h₄
  · rw [Int.cast_natCast,sq,mul_assoc]
    have hlen := length_le hQ hq hw hl' (u := z i)
      (fun n hn => ⟨(hh' n hn).1,(hh' n hn).2.1⟩)
    exact hlen.trans (mul_le_mul hB hs (zero_le_one.trans hw) hb.le)

end ArrayChowla.Abelian

end

/-! # A common origin and denominator for the coefficients on one edge -/

noncomputable section
open Finset Polynomial

namespace ArrayChowla.Abelian
open MarkedGraph (width overlap position)
open Lift (Near)

variable {α : Type*} {k h M p q b : ℕ} {P : α → ℝ[X]} {z : α → ℕ}
  {f : α → ℕ → ℂ} {i j : α} {B Q L : ℝ}

/-- A symmetric form of the coefficient condition. -/
def Edge (k h b : ℕ) (Q L : ℝ) (P : α → ℝ[X]) (z : α → ℕ)
    (i j : α) (p q : ℕ) : Prop :=
  ∃ m : ℤ, |(m:ℝ)-(100*h:ℝ)*position h (z i)/q| ≤ (100*h:ℝ)/Q ∧
    |(m:ℝ)-(100*h:ℝ)*position h (z j)/p| ≤ (100*h:ℝ)/Q ∧
    ∀ s : ℕ, 0 < s → s ≤ k →
      Near ((b:ℝ)*(taylor (m:ℝ) (Lift.Poly.edge P i j p q)).coeff s)
        (L*(Q/(100*h))^s)

lemma Edge.symm (e : Edge k h b Q L P z i j p q) :
    Edge k h b Q L P z j i q p := by
  obtain ⟨m,h₁,h₂,hc⟩ := e
  refine ⟨m,h₂,h₁,fun s hs hs' => ?_⟩
  have he : Lift.Poly.edge P j i q p = -Lift.Poly.edge P i j p q := by
    rw [Lift.Poly.edge,Lift.Poly.edge,neg_sub]
  rw [he,map_neg,coeff_neg,mul_neg]
  exact (hc s hs hs').neg

/-- There is a single cost exponent for both the denominator and all
the coefficient errors, independent of the endpoint and the labels. -/
theorem edge_estimate (k : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ {α : Type*} {h M p q : ℕ} {B Q : ℝ}
      {P : α → ℝ[X]} {z : α → ℕ} {f : α → ℕ → ℂ} {i j : α},
      Test k h (z i) B (P i) (f i) → Test k h (z j) B (P j) (f j) →
      2 ≤ B → 0 < (h:ℝ) → 0 < Q → Q ≤ p → Q ≤ q → B^K ≤ width h Q →
      width h Q ≤ B * ‖overlap M (f i) (f j) p q‖ →
      ∃ b : ℕ, 0 < b ∧ (b:ℝ) ≤ B^K ∧ Edge k h b Q (B^K) P z i j p q := by
  obtain ⟨A,hA,hw⟩ := inverse_weyl k
  let K := 2*A+8*k+1
  have hK : 2*A + 1 ≤ K := by unfold K;omega
  refine ⟨K,by omega,?_⟩
  intro α h M p q B Q P z f i j hf hg hB hh hQ hp hq hsize hs
  have hb : 0 < B := by linarith
  have hb' : 1 ≤ B := by linarith
  obtain ⟨m,N,ψ,h₁,h₂,hN,hbias⟩ := pair_bias (P := P) (z := z) (f := f)
    hf hg hB hh hQ hp hq ((one_le_pow₀ hb').trans hsize) hs
  have hl : (B^2)^A ≤ N := by
    apply le_of_mul_le_mul_left _ hb
    rw [← pow_mul,← pow_succ']
    exact (pow_le_pow_right₀ hb' hK).trans (hsize.trans hN)
  have hn : 0 < (N:ℝ) := (by positivity : 0 < (B^2)^A).trans_le hl
  obtain ⟨b,hb₁,hb₂,hc⟩ := hw (hB.trans (le_self_pow₀ hb' (by decide : 2 ≠ 0)))
    hl (degree_edge (P := P) hf.degree hg.degree _ _ _) hbias
  rw [← pow_mul] at hb₂
  refine ⟨b,hb₁,hb₂.trans (pow_le_pow_right₀ hb' (by omega)),m,h₁,h₂,?_⟩
  intro s hs hs'
  have he := hc s hs hs'
  rw [← pow_mul] at he
  have hc₁ : 100 ≤ B^7 :=
    le_trans (by norm_num : (100:ℝ) ≤ 2^7) (pow_le_pow_left₀ (by norm_num) hB _)
  have hc₂ : 100 * (h:ℝ) / Q ≤ B^8 * N := by
    rw [mul_div_assoc,show B^8 = B^7 * B from pow_succ _ _,mul_assoc]
    exact mul_le_mul hc₁ hN (by positivity) (by positivity)
  have hsK : 0+2*A+8*s ≤ K := by unfold K;omega
  have ht := rescale hb' hn (by positivity) hc₂ (d := 1) (b := 0)
    (by simp) hsK he
  rw [one_mul,div_eq_mul_inv,← inv_pow,inv_div] at ht
  exact ht

end ArrayChowla.Abelian
end
end

-- Chowla.Abelian.Selection
/-! # Retaining a common denominator on a balanced family of edges

Each label pair can have more than one certificate. Counting a cover
permits a symmetric choice of subgraph without any tie-breaking rule.
-/

noncomputable section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace ArrayChowla.Abelian
open Lift

variable {α : Type*} [Fintype α] {E : Edges α} {D : ℝ}

theorem exists_dense_part (hs : Balanced E) (hd : 1 ≤ D)
    (G : ℕ → α → α → ℕ → ℕ → Prop)
    (hflip : ∀ ⦃b i j p q⦄, G b i j p q → G b j i q p)
    (hc : ∀ ⦃i j p q⦄, (p,q) ∈ E i j → ∃ b : ℕ, 0 < b ∧ (b:ℝ) ≤ D ∧ G b i j p q) :
    ∃ (b : ℕ) (F : Edges α), 0 < b ∧ (b:ℝ) ≤ D ∧ F ≤ E ∧ Balanced F ∧
      (∀ ⦃i j p q⦄, (p,q) ∈ F i j → G b i j p q) ∧
      countEdges E univ univ ≤ D * countEdges F univ univ := by
  let S := Icc 1 ⌊D⌋₊
  let F (b : ℕ) : Edges α := fun i j => (E i j).filter fun t => G b i j t.1 t.2
  have hn : S.Nonempty := ⟨1,mem_Icc.mpr ⟨le_rfl,Nat.le_floor (by simpa using hd)⟩⟩
  have hu : (S.card:ℝ) ≤ D := by
    simpa [S] using Nat.floor_le (zero_le_one.trans hd)
  have hcard (i j : α) : (E i j).card ≤ ∑ b ∈ S, (F b i j).card := by
    refine le_trans (card_le_card ?_) (card_biUnion_le (s := S) (t := fun b => F b i j))
    rintro ⟨p,q⟩ he
    obtain ⟨b,hb,hb',hg⟩ := hc he
    exact mem_biUnion.mpr ⟨b,mem_Icc.mpr ⟨hb,Nat.le_floor hb'⟩,mem_filter.mpr ⟨he,hg⟩⟩
  have hsum : countEdges E univ univ ≤ ∑ b ∈ S, countEdges (F b) univ univ := by
    unfold countEdges
    rw [← Nat.cast_sum]
    apply Nat.cast_le.mpr
    rw [sum_comm (s := S)]
    refine sum_le_sum fun i _ => ?_
    rw [sum_comm (s := S)]
    exact sum_le_sum fun j _ => hcard i j
  obtain ⟨b,hb,hm⟩ := exists_max_image S (fun b => countEdges (F b) univ univ) hn
  obtain ⟨hb₁,hb₂⟩ := mem_Icc.mp hb
  refine ⟨b,F b,hb₁,(Nat.cast_le.mpr hb₂).trans (Nat.floor_le (zero_le_one.trans hd)),
    fun _ _ => filter_subset ..,?_,fun _ _ _ _ h => (mem_filter.mp h).2,?_⟩
  · intro i j p q he
    obtain ⟨ht,hg⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hs ht,hflip hg⟩
  calc
    _ ≤ ∑ _t ∈ S, countEdges (F b) univ univ :=
      hsum.trans (sum_le_sum fun t ht => hm t ht)
    _ = (S.card:ℝ) * countEdges (F b) univ univ := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)

lemma keep_density {K : ℕ} {Q Y B : ℝ} {x : α → ℝ} {U : Finset ℕ}
    {F : Edges α} (hs : Positions E x U Y Q) (hB : 2 ≤ B)
    (hd : (1/B)*Y*(U.card:ℝ)^2 ≤ countEdges E univ univ)
    (hf : countEdges E univ univ ≤ B^K * countEdges F univ univ) :
    (1/B^(K+2)) * Fintype.card α * (U.card:ℝ)^2 ≤ countEdges F univ univ := by
  have hb : 0 < B := by linarith
  have hcard : (Fintype.card α:ℝ) ≤ 2*Y := by simpa using hs.card_bound univ
  have hc : (Fintype.card α:ℝ) ≤ B*Y := hcard.trans (mul_le_mul_of_nonneg_right hB hs.ypos.le)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < B^K)
  calc
    _ ≤ B^K * (1/B^(K+2) * (B*Y) * (U.card:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc (by positivity)) (sq_nonneg _)) (by positivity)
    _ = 1/B*Y*(U.card:ℝ)^2 := by rw [pow_add];field_simp
    _ ≤ _ := hd.trans hf

/-- The graph hypotheses consumed by the polynomial comparison theorem.
The same quantity R bounds the denominator and the approximation error,
and gives an inverse density bound. -/
def Certified (P : α → ℝ[X]) (k h : ℕ) (z : α → ℕ) (U : Finset ℕ)
    (Y Q R : ℝ) : Prop :=
  ∃ (F : Edges α) (b : ℕ),
    Positions F (fun i => MarkedGraph.position h (z i)) U Y Q ∧ Balanced F ∧
    1/R * Fintype.card α * (U.card:ℝ)^2 ≤ countEdges F univ univ ∧
    0 < b ∧ (b:ℝ) ≤ R ∧
    Poly.Compatible F (fun i => MarkedGraph.position h (z i)) P k b Q (100*h) R

/-- The power loss is uniform over all label sets and vertex systems. -/
theorem common (k : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ {α : Type*} [Fintype α] {X h : ℕ}
      {Q B : ℝ} {U : Finset ℕ} {E : Edges α} {P : α → ℝ[X]}
      {z : α → ℕ} {f : α → ℕ → ℂ},
      MarkedGraph.Scale X h Q → 2 ≤ B → B^K ≤ MarkedGraph.width h Q →
      MarkedGraph.Graph E z f U X h Q (1/B) →
      (∀ i, Test k h (z i) B (P i) (f i)) →
      Certified P k h z U (MarkedGraph.height X h) Q (B^K) := by
  obtain ⟨K,hK,he⟩ := edge_estimate k
  refine ⟨K+2,by omega,?_⟩
  intro α _ X h Q B U E P z f a hB hR g ht
  have hb : 0 < B := by linarith
  have hb' : 1 ≤ B := by linarith
  have hw : B^K ≤ B^(K+2) := pow_le_pow_right₀ hb' (by omega)
  let G := fun b => Edge k h b Q (B^K) P z
  have hc : ∀ ⦃i j p q⦄, (p,q) ∈ E i j → ∃ b : ℕ, 0 < b ∧ (b:ℝ) ≤ B^K ∧
      G b i j p q := by
    intro i j p q hij
    obtain ⟨hp,hq⟩ := g.positions.labels hij
    have hl := g.large hij
    rw [one_div,← div_eq_inv_mul,div_le_iff₀' hb] at hl
    exact he (P := P) (z := z) (f := f) (ht i) (ht j) hB a.hpos a.qpos
      (g.positions.band p hp).1 (g.positions.band q hq).1 (hw.trans hR) hl
  obtain ⟨b,F,hb₁,hb₂,hF,hbal,hgood,hd⟩ :=
    exists_dense_part g.balanced (one_le_pow₀ hb') G (fun _ _ _ _ _ e => Edge.symm e) hc
  refine ⟨F,b,g.positions.sub hF,hbal,keep_density g.positions hB g.dense hd,
    hb₁,hb₂.trans hw,?_⟩
  intro i j p q hij
  obtain ⟨m,hm,_,hall⟩ := hgood hij
  exact ⟨m,hm,fun s hs hs' => (hall s hs hs').mono
    (mul_le_mul_of_nonneg_right hw (by have := a.qpos; positivity))⟩

end ArrayChowla.Abelian
end
end
