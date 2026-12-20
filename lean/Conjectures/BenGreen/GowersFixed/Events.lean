import Conjectures.BenGreen.GowersFixed.Analysis
import Conjectures.BenGreen.GowersFixed.Scalar
import Conjectures.BenGreen.U4Transfer.QuadLift

-- SPDX-License-Identifier: Apache-2.0

/-! Density and cardinality of a linear subspace. -/
noncomputable section
namespace BGFixed
open Finset
open scoped Classical BigOperators

variable {α : Type} [Fintype α] {p n : ℕ} [Fact p.Prime]

lemma density_eq (H : Finset α) : density H = (H.card : ℝ) / Fintype.card α := by
  simp [density, Fintype.expect_eq_sum_div_card]

lemma le_density [Nonempty α] {H : Finset α} {t : ℝ} :
    t ≤ density H ↔ (Fintype.card α : ℝ) * t ≤ H.card := by
  rw [density_eq, le_div_iff₀ (by positivity), mul_comm]

lemma density_prod {β : Type} [Fintype β] (H : Finset α) (K : Finset β) :
    density (H ×ˢ K) = density H * density K := by
  simp only [density_eq, card_product, Fintype.card_prod, Nat.cast_mul, div_mul_div_comm]

abbrev Space (p n : ℕ) [Fact p.Prime] := Submodule (ZMod p) (Vec p n)

def vol (U : Space p n) : ℝ := 𝔼 x, if x ∈ U then (1:ℝ) else 0

lemma vol_nonneg (U : Space p n) : 0 ≤ vol U :=
  expect_nonneg fun _ _ => by split <;> norm_num

lemma vol_le_one (U : Space p n) : vol U ≤ 1 :=
  expect_le univ_nonempty fun _ _ => by split <;> norm_num

lemma vol_card (U : Space p n) : vol U = (Fintype.card U : ℝ) / (p:ℝ)^n := by
  rw [vol, Fintype.expect_eq_sum_div_card, sum_boole]
  have hc : (univ.filter (fun x => x ∈ U)).card = Fintype.card U := by
    rw [Fintype.card_subtype]
  rw [hc]
  simp [Vec]

end BGFixed

end

/-! Uniform events on finite types. -/
noncomputable section
namespace BGFixed
open Finset
open scoped Classical BigOperators

variable {X Y : Type} [Fintype X] [Fintype Y]

def bit (P : Prop) : ℝ := if P then 1 else 0

@[simp] lemma bit_true {P : Prop} (h : P) : bit P = 1 := ite_eq_left h
@[simp] lemma bit_false {P : Prop} (h : ¬P) : bit P = 0 := ite_eq_right h

lemma bit_eq (P : Prop) [Decidable P] : bit P = if P then 1 else 0 := by
  by_cases h : P <;> simp [h]

lemma bit_nn (P : Prop) : 0 ≤ bit P := by unfold bit; split <;> norm_num
lemma bit_le (P : Prop) : bit P ≤ 1 := by unfold bit; split <;> norm_num

lemma bit_and (P Q : Prop) : bit (P ∧ Q) = bit P * bit Q := by
  by_cases h : P <;> simp [h]

lemma bit_not (P : Prop) : bit (¬P) = 1 - bit P := by
  by_cases h : P <;> simp [h]

lemma bit_mono {P Q : Prop} (h : P → Q) : bit P ≤ bit Q := by
  by_cases hp : P
  · simp [hp, h hp]
  · rw [bit_false hp]; exact bit_nn _

lemma bit_or (P Q : Prop) : bit (P ∨ Q) ≤ bit P + bit Q := by
  by_cases h : P
  · simp [h,bit_nn]
  · simp [h]

def prob (P : X → Prop) : ℝ := 𝔼 x, bit (P x)

lemma prob_nn (P : X → Prop) : 0 ≤ prob P := expect_nonneg fun _ _ => bit_nn _
lemma prob_le [Nonempty X] (P : X → Prop) : prob P ≤ 1 :=
  expect_le univ_nonempty fun _ _ => bit_le _

lemma prob_mono {P Q : X → Prop} (h : ∀ x, P x → Q x) : prob P ≤ prob Q :=
  avg_le fun x => bit_mono (h x)

lemma prob_or (P Q : X → Prop) :
    prob (fun x => P x ∨ Q x) ≤ prob P + prob Q := by
  rw [prob,prob,prob,← expect_add_distrib]
  exact avg_le fun _ => bit_or _ _

lemma prob_not [Nonempty X] (P : X → Prop) : prob (fun x => ¬P x) = 1 - prob P := by
  simp only [prob, bit_not, expect_sub_distrib, Fintype.expect_const]

lemma prob_pos {P : X → Prop} (hp : 0 < prob P) : ∃ x, P x := by
  by_contra! h
  simp [prob,h] at hp

lemma prob_equiv (e : X ≃ Y) (P : Y → Prop) : prob (fun x => P (e x)) = prob P :=
  Fintype.expect_equiv e _ _ fun _ => rfl

lemma prob_prod (P : X × Y → Prop) :
    prob P = 𝔼 x, prob (fun y => P (x,y)) := avg_prod _

lemma prob_density (S : Finset X) : prob (fun x => x ∈ S) = density S := by
  exact avg_ext fun x => bit_eq _

lemma density_filter (P : X → Prop) [DecidablePred P] :
    density (univ.filter P) = prob P := by
  rw [← prob_density]
  simp only [mem_filter,mem_univ,true_and]

lemma prob_inter [Nonempty X] (P Q : X → Prop) :
    prob P + prob Q - 1 ≤ prob (fun x => P x ∧ Q x) := by
  have h := prob_or (fun x => ¬ P x) (fun x => ¬ Q x)
  have hm := prob_mono (P := fun x => ¬ (P x ∧ Q x)) (Q := fun x => ¬P x ∨ ¬Q x)
    (fun _ => not_and_or.mp)
  rw [prob_not] at hm
  rw [prob_not,prob_not] at h
  linarith

lemma prob_witness3 [Nonempty X] {P Q R : X → Prop}
    (h : 2 < prob P + prob Q + prob R) : ∃ x, P x ∧ Q x ∧ R x :=
  prob_pos (by linarith [prob_inter Q R, prob_inter P (fun x => Q x ∧ R x)])

lemma prob_sum_bound {ι : Type} (S : Finset ι) (P : ι → X → Prop)
    {Q : X → Prop} (hq : ∀ x, Q x → ∃ i ∈ S, P i x) :
    prob Q ≤ ∑ i ∈ S, prob (P i) := by
  simp only [prob, ← expect_sum_comm]
  refine avg_le fun x => ?_
  by_cases hx : Q x
  · obtain ⟨i,hi,hp⟩ := hq x hx
    refine le_trans ?_ (single_le_sum (f := fun i => bit (P i x))
      (fun _ _ => bit_nn _) hi)
    simp [hx,hp]
  · rw [bit_false hx]
    exact sum_nonneg fun _ _ => bit_nn _

lemma rare_cells {ι : Type} (S : Finset ι) (c : X → ι) (P : X → Prop)
    (h : ∀ x, P x → c x ∈ S) {u : ℝ} (hu : 0 ≤ u) :
    prob (fun x => P x ∧ prob (fun y => P y ∧ c y = c x) < u) ≤ S.card * u := by
  let R := fun i => fun x => P x ∧ c x = i ∧ prob (fun y => P y ∧ c y = i) < u
  refine (prob_sum_bound S R (fun x hx => ⟨c x,h x hx.1,hx.1,rfl,hx.2⟩)).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : prob (fun y => P y ∧ c y = i) < u
  · exact (prob_mono (fun _ hx => ⟨hx.1,hx.2.1⟩)).trans hi.le
  · simp only [R,hi,and_false]
    simpa [prob] using hu

lemma list_cover [Nonempty X] {ι : Type} [Fintype ι] (R : ι → X → Prop)
    {c : ℝ} (hc : 0 < c) :
    ∃ S : Finset ι, (S.card : ℝ) * c ≤ 1 ∧ ∀ i : ι,
      prob (fun x => R i x ∧ ¬∃ j ∈ S, R j x) ≤ c := by
  let A := fun (S : Finset ι) x => ∃ j ∈ S, R j x
  let f := fun S : Finset ι => prob (A S) - (S.card : ℝ)*c
  obtain ⟨S,_,hS⟩ := exists_max_image univ f univ_nonempty
  refine ⟨S,?_,?_⟩
  · have h := hS ∅ (mem_univ _)
    simp only [f,card_empty,Nat.cast_zero,zero_mul,sub_zero] at h
    linarith only [h,prob_nn (A ∅),prob_le (A S)]
  intro i
  have hh : prob (fun x => R i x ∧ ¬∃ j ∈ S, R j x) + prob (A S) ≤ prob (A (insert i S)) := by
    rw [prob,prob,prob,← expect_add_distrib]
    refine avg_le fun x => ?_
    change bit (R i x ∧ ¬A S x) + bit (A S x) ≤ _
    by_cases hx : A S x
    · have h : A (insert i S) x := by
        obtain ⟨j,hj,hk⟩ := hx
        exact ⟨j,mem_insert_of_mem hj,hk⟩
      simp [hx,h]
    · simp only [hx,not_false_eq_true,and_true,bit_false (not_false),add_zero]
      exact bit_mono fun h => ⟨i,mem_insert_self _ _,h⟩
  have hcard : ((insert i S).card : ℝ) ≤ S.card + 1 := by exact_mod_cast card_insert_le i S
  have h := hS (insert i S) (mem_univ _)
  unfold f at h
  linarith only [h,hh,mul_le_mul_of_nonneg_right hcard hc.le]

end BGFixed

end

/-! An additive energy estimate with a restriction on the first label. -/
noncomputable section
namespace BGFixed
open Finset PFRLogM.Inverse
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G] {p d : ℕ} [Fact p.Prime]

lemma row_shift (f g : G → ℂ) (hf : bd f) (y : G) :
    ‖conj (f y) * (𝔼 h, (𝔼 t, step h f t) * g (y+h))‖ ^ 4 ≤
      𝔼 k, ‖𝔼 h, step k g h‖ ^ 2 := by
  rw [norm_mul, Complex.norm_conj]
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) (hf y)) _).trans ?_
  refine (row_corr hf (fun h => g (y+h))).trans (avg_le fun k => le_of_eq ?_)
  congr 2
  exact Fintype.expect_equiv (Equiv.addLeft y) _ _ fun h => by simp [step,add_assoc]

lemma row_cross (f g : G → ℂ) (hf : bd f) :
    ‖𝔼 x, 𝔼 a, 𝔼 b, g x * conj (f (x+a)) * conj (f (x+b)) * f (x+a+b)‖ ^ 4 ≤
      𝔼 k, ‖𝔼 h, step k g h‖ ^ 2 := by
  have he : (𝔼 x, 𝔼 a, 𝔼 b, g x * conj (f (x+a)) * conj (f (x+b)) * f (x+a+b)) =
      𝔼 y, conj (f y) * (𝔼 h, (𝔼 t, step h f t) * g (y+h)) := by
    simp only [expect_mul, mul_expect]
    rw [expect_comm univ univ (fun y h => 𝔼 t, conj (f y) * (step h f t * g (y+h))),
      expect_comm]
    refine Fintype.expect_equiv (Equiv.neg G) _ _ fun a => ?_
    refine Fintype.expect_equiv (Equiv.addRight a) _ _ fun x => ?_
    refine Fintype.expect_equiv (Equiv.addLeft (x+a)) _ _ fun b => ?_
    simp only [Equiv.neg_apply, Equiv.coe_addRight, Equiv.coe_addLeft,
      step,add_neg_cancel_right, show x+a+b + -a = x+b by abel]
    ring
  rw [he]
  exact (norm_avg_pow_le _ 2).trans (expect_le univ_nonempty (fun y _ => row_shift f g hf y))

def mixed (K : Finset G) (T : G → Tup d G → ZMod p) : ℝ :=
  𝔼 x, 𝔼 a, 𝔼 b, if x ∈ K then biasF (defect T x a b) else 0

omit [Fintype G] in
lemma multi_defect {T : G → Tup d G → ZMod p} (hT : ∀ x, Multi (T x)) (x a b : G) :
    Multi (defect T x a b) :=
  (((hT x).add (hT (x+a+b))).sub (hT (x+a))).sub (hT (x+b))

lemma mixed_le_quad (hd : 0 < d) (K : Finset G) {T : G → Tup d G → ZMod p}
    (hT : ∀ x, Multi (T x)) : mixed K T ^ 4 ≤ quad K T := by
  let f := fun (z : Tup d G) x => expc (T x z)
  let g := weights K T
  let u := fun (z : Tup d G) (x a b : G) =>
    g z x * conj (f z (x+a)) * conj (f z (x+b)) * f z (x+a+b)
  have he : (mixed K T : ℂ) = 𝔼 z, 𝔼 x, 𝔼 a, 𝔼 b, u z x a b := by
    rw [mixed, cast_avg, expect_comm]
    refine avg_ext fun x => ?_
    rw [cast_avg, expect_comm]
    refine avg_ext fun a => ?_
    rw [cast_avg, expect_comm]
    refine avg_ext fun b => ?_
    by_cases hx : x ∈ K
    · rw [ite_eq_left hx, ← biasF_complex hd (multi_defect hT x a b)]
      refine avg_ext fun z => ?_
      simp only [u, g, f, weights, ite_eq_left hx, defect, Pi.sub_apply, Pi.add_apply,
        expc_sub, expc_add]
      ring
    · simp [u,g,weights,hx]
  rw [← show |mixed K T| ^ 4 = mixed K T ^ 4 from (even_two.mul_right 2).pow_abs _, ← Real.norm_eq_abs, ← Complex.norm_real, he]
  have hf (z : Tup d G) : bd (f z) := by intro x; simp [f]
  refine (norm_avg_pow_le _ 2).trans
    ((avg_le fun z => row_cross (f z) (g z) (hf z)).trans ?_)
  have hq (z : Tup d G) := congrArg Complex.re (quad_identity (g z))
  simp only [Complex.ofReal_re, Complex.re_expect] at hq
  unfold quad
  simp_rw [hq]
  rw [expect_comm]
  refine avg_le fun x => ?_
  rw [expect_comm]
  refine avg_le fun a => ?_
  rw [expect_comm]
  refine avg_le fun b => ?_
  rw [← Complex.re_expect]
  exact weights_box K T x a b

end BGFixed

end

/-! Polynomial graph linearization, and its application to 1-tensors. -/
noncomputable section
namespace BGFixed
open Finset PFRLogM.Inverse Conjectures.BenGreen.U4Transfer.QuadLift
open scoped BigOperators Classical

variable {p n m : ℕ} [Fact p.Prime]

lemma exact_quad_formula (H : Finset (Vec p n)) (φ : Vec p n → Vec p m) :
    exactQuadDensity H φ =
      𝔼 x, 𝔼 a, 𝔼 b, if inside H x a b ∧ defect φ x a b = 0 then (1:ℝ) else 0 := by
  let E : Vec p n × Vec p n × Vec p n → Prop :=
    fun z => inside H z.1 z.2.1 z.2.2 ∧ defect φ z.1 z.2.1 z.2.2 = 0
  have h : exactQuadCount H φ = (univ.filter E).card := by
    rw [exactQuadCount, dite_eq_left (inferInstance : NeZero p)]
    refine congrArg card (filter_congr fun z _ => ?_)
    simp only [E, inside, defect, sub_sub, sub_eq_zero, and_assoc]
  have he : (𝔼 z, if E z then (1:ℝ) else 0) =
      𝔼 x, 𝔼 a, 𝔼 b, if inside H x a b ∧ defect φ x a b = 0 then (1:ℝ) else 0 := by
    rw [avg_prod]
    exact avg_ext fun _ => avg_prod _
  rw [exactQuadDensity, h, ← he, Fintype.expect_eq_sum_div_card, sum_boole]
  simp only [Fintype.card_prod, Vec, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_pow]
  ring

lemma graph_pfr (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ k : ℕ, 0 < k ∧ ∀ {n m : ℕ} (H : Finset (Vec p n)) (φ : Vec p n → Vec p m)
      {t : ℝ}, 0 < t → t ≤ 1/2 → t ≤ exactQuadDensity H φ →
      ∃ (S : Vec p m) (L : Vec p n →ₗ[ZMod p] Vec p m),
        t^k ≤ 𝔼 x, if x ∈ H ∧ φ x = S + L x then (1:ℝ) else 0 := by
  obtain ⟨b,C,hb,_,hbase⟩ := u3_poly_inverse p hp
  let A := max 1 C
  let c := min 1 b
  have ha : 1 ≤ A := le_max_left _ _
  have hc : 0 < c := lt_min zero_lt_one hb
  have hc1 : c ≤ 1 := min_le_left _ _
  have hQuad : HQuadHyp p A c := by
    intro N _ f hf δ hδ h1 _ hu
    obtain ⟨q,hq,hq'⟩ := hbase N f hf δ hδ h1 hu
    rw [one_div] at hq'
    exact ⟨q,hq,(mul_le_mul (min_le_right 1 b)
      (Real.rpow_le_rpow_of_exponent_ge hδ h1 (le_max_right 1 C))
      (Real.rpow_nonneg hδ.le _) hb.le).trans hq'⟩
  obtain ⟨k,hk,habs⟩ := absorb_real (c := c^2 * (64:ℝ)^(-(A/4))) (C := A)
    (by positivity) (by linarith)
  refine ⟨k,hk,?_⟩
  intro n m H φ t ht ht' he
  obtain ⟨L,S,hL⟩ := quad_lift_linearize ha hc hc1 hQuad H φ ht (by linarith) he
  refine ⟨S,L,(habs ht ht').trans ?_⟩
  rw [Fintype.expect_eq_sum_div_card, sum_boole, le_div_iff₀ (by positivity)]
  simpa [Vec, ← filter_filter] using hL

lemma linear_repr (J : Vec p n → ZMod p) (hl : ∀ a b, J (a+b) = J a + J b) :
    ∃ v : Vec p n, ∀ x, J x = dot v x := by
  let B := Pi.basisFun (ZMod p) (Fin n)
  let L : Vec p n →+ ZMod p :=
    { toFun := J
      map_zero' := by simpa using (hl 0 0).symm
      map_add' := hl }
  refine ⟨fun i => J (B i),fun x => ?_⟩
  have h := congrArg L (B.sum_repr x)
  rw [map_sum] at h
  simp only [ZMod.map_smul, smul_eq_mul] at h
  refine h.symm.trans ?_
  exact sum_congr rfl fun _ _ => mul_comm _ _

def line (v : Vec p n) (z : Tup 1 (Vec p n)) : ZMod p := dot v (z 0)

lemma line_multi (v : Vec p n) : Multi (line v) := by
  intro z i a b
  rw [Subsingleton.elim i 0]
  simp only [line, Function.update_self, dot_add']

lemma biasF_line (v : Vec p n) :
    biasF (line v) = if v = 0 then (1:ℝ) else 0 := by
  rw [biasF, avg_cons]
  simp only [line, Fin.cons_zero, Fintype.expect_const]
  change ‖𝔼 x, PFRLogM.Inverse.χ v x‖ = _
  rw [chi_avg]
  split <;> simp

lemma fits_one (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) : Fits 1 p := by
  obtain ⟨k,hk,hg⟩ := graph_pfr p hp
  refine ⟨k,hk,?_⟩
  intro n H T hT t ht ht' he
  have h : ∀ x, ∃ v, ∀ z, T x z = line v z := by
    intro x
    obtain ⟨v,hv⟩ := linear_repr (fun a => T x (Fin.cons a (0 : Tup 0 (Vec p n)))) ((hT x).head (0 : Tup 0 (Vec p n)))
    refine ⟨v,fun z => ?_⟩
    have hx : Fin.cons (z 0) (0 : Tup 0 (Vec p n)) = z := by
      funext i
      rw [show i = 0 by omega, Fin.cons_zero]
    exact (congrArg (T x) hx.symm).trans (hv _)
  choose φ hφ using h
  have hq : t ≤ exactQuadDensity H φ := by
    rw [exact_quad_formula]
    refine he.trans (avg_le fun x => avg_le fun a => avg_le fun b => ?_)
    have hd : defect T x a b = line (defect φ x a b) := by
      funext z
      simp only [defect, Pi.sub_apply, Pi.add_apply, hφ, line, dot_sub, dot_add]
    rw [hd,biasF_line]
    split_ifs <;> simp_all only [and_self, not_true_eq_false, false_and, and_false,
      le_refl]
  obtain ⟨S,L,hL⟩ := hg H φ ht ht' hq
  let M := fun z : Tup 2 (Vec p n) => dot (L (z 0)) (z 1)
  have hm : ∀ x (z : Tup 1 (Vec p n)), M (Fin.cons x z) = line (L x) z := by
    intro x z
    rfl
  refine ⟨line S,M,line_multi _,multi_cons ?_ ?_,hL.trans (avg_le fun x => ?_)⟩
  · intro z a b
    simp only [hm, map_add, line, dot_add]
  · intro x
    simp only [hm]
    exact line_multi _
  · have hd : (fun z => T x z - fitted (line S) M x z) = line (φ x - (S+L x)) := by
      funext z
      simp only [hφ, fitted, hm, line, dot_sub, dot_add]
    rw [hd, biasF_line]
    by_cases hx : x ∈ H <;> simp [hx,sub_eq_zero]

end BGFixed

end

/-! A finite list of candidate affine maps covers all but a small mixed energy. -/
noncomputable section
namespace BGFixed
open Finset
open scoped Classical BigOperators

abbrev Form (p n d : ℕ) := Tup d (Vec p n) → ZMod p

abbrev Candidate (p n d : ℕ) [Fact p.Prime] :=
  {P : Form p n d × Form p n (d+1) // Multi P.1 ∧ Multi P.2}

variable {p n d : ℕ} [Fact p.Prime]

def predict (P : Candidate p n d) := fitted P.val.1 P.val.2

lemma multi_predict (P : Candidate p n d) (h : Vec p n) : Multi (predict P h) :=
  P.property.1.add (P.property.2.slice h)

def agrees (H : Finset (Vec p n)) (T : Vec p n → Form p n d) (c : ℝ)
    (P : Candidate p n d) (x : Vec p n) :=
  x ∈ H ∧ c ≤ biasF (T x - predict P x)

lemma score_le_matches (K : Finset (Vec p n)) (T : Vec p n → Form p n d)
    {c : ℝ} (hc : 0 < c) (P : Candidate p n d) :
    score K T P.val.1 P.val.2 ≤ prob (agrees K T c P) + c := by
  conv_rhs => rhs; rw [← Fintype.expect_const (ι := Vec p n) c]
  rw [prob,← expect_add_distrib]
  refine avg_le fun x => ?_
  by_cases hx : x ∈ K
  · rw [ite_eq_left hx]
    change biasF (T x - predict P x) ≤ _
    by_cases he : c ≤ biasF (T x - predict P x)
    · rw [bit_true (show agrees K T c P x from ⟨hx,he⟩)]
      exact (biasF_le_one _).trans (le_add_of_nonneg_right hc.le)
    · exact (not_le.mp he).le.trans (le_add_of_nonneg_left (bit_nn _))
  · rw [ite_eq_right hx]
    exact add_nonneg (bit_nn _) hc.le

lemma candidate_list (hd : 0 < d) (hfit : Fits d p) :
    ∃ l : ℕ, 0 < l ∧ ∀ {n : ℕ} (H : Finset (Vec p n)) (T : Vec p n → Form p n d),
      (∀ x, Multi (T x)) → ∀ {a : ℝ}, 0 < a → a ≤ 1/2 →
      ∃ (S : Finset (Candidate p n d)) (C : Vec p n → Candidate p n d),
        S.card * a^l ≤ 1 ∧
        mixed (H.filter fun x => ¬(C x ∈ S ∧ agrees H T (a^l) (C x) x)) T ≤ a := by
  obtain ⟨k,hk,hfit⟩ := hfit
  refine ⟨4*k+2,by omega,?_⟩
  intro n H T hT a ha ha'
  let c := a^(4*k+2)
  have hc : 0 < c := pow_pos ha _
  let R := agrees H T c
  obtain ⟨S,hS,hu⟩ := list_cover R hc
  have hex : ∀ x, ∃ P : Candidate p n d, (∃ j ∈ S, R j x) → P ∈ S ∧ R P x := by
    intro x
    by_cases hx : ∃ j ∈ S, R j x
    · obtain ⟨j,hj,hr⟩ := hx
      exact ⟨j,fun _ => ⟨hj,hr⟩⟩
    · exact ⟨⟨(0,0),Multi.zero,Multi.zero⟩,fun h => (hx h).elim⟩
  choose C hC using hex
  let K := H.filter fun x => ¬(C x ∈ S ∧ R (C x) x)
  refine ⟨S,C,hS,?_⟩
  change mixed K T ≤ a
  by_contra! hb
  have hq := (pow_le_pow_left₀ ha.le hb.le 4).trans (mixed_le_quad hd K hT)
  obtain ⟨A,M,hA,hM,hsc⟩ := hfit n K T hT _ (pow_pos ha _) (half_power ha ha' (by decide)) hq
  let P : Candidate p n d := ⟨(A,M),hA,hM⟩
  have hle : prob (agrees K T c P) ≤ c := by
    refine (prob_mono ?_).trans (hu P)
    intro x hx
    obtain ⟨hx',hne⟩ := mem_filter.mp hx.1
    exact ⟨⟨hx',hx.2⟩,fun h => hne (hC x h)⟩
  have hs := hsc.trans ((score_le_matches K T hc P).trans (add_le_add_left hle _))
  rw [← pow_mul] at hs
  unfold c at hs
  rw [pow_add] at hs
  have hsmall : a^2 + a^2 < 1 := by nlinarith
  have hpos := pow_pos ha (4*k)
  linarith only [hs,mul_lt_mul_of_pos_left hsmall hpos]

end BGFixed

end

/-! Bias estimates for sums and additive defects. -/
noncomputable section
namespace BGFixed
open Finset
open scoped Classical BigOperators

def triangle {G W : Type} [Add G] [AddCommGroup W] (F : G → W) (x y : G) :=
  F x + F y - F (x+y)

variable {p n d : ℕ} [Fact p.Prime]

lemma bias_sum_le {A B : Form p n d} (ha : Multi A) (hb : Multi B)
    {t s : ℝ} (ht : 0 ≤ t) (h : t ≤ biasF A) (g : s ≤ biasF B) :
    t*s ≤ biasF (A+B) :=
  (mul_le_mul_of_nonneg_left g ht).trans ((mul_le_mul_of_nonneg_right h
    (biasF_nn _)).trans (biasF_add ha hb))

lemma bias_diff_le {A B : Form p n d} (ha : Multi A) (hb : Multi B)
    {t s : ℝ} (ht : 0 ≤ t) (h : t ≤ biasF A) (g : s ≤ biasF B) :
    t*s ≤ biasF (A-B) :=
  (mul_le_mul_of_nonneg_left g ht).trans ((mul_le_mul_of_nonneg_right h
    (biasF_nn _)).trans (biasF_sub ha hb))

lemma multi_triangle {F : Vec p n → Form p n d} (hF : ∀ u, Multi (F u)) (u v : Vec p n) :
    Multi (triangle F u v) := ((hF u).add (hF v)).sub (hF (u+v))

end BGFixed

end

/-! The kernel given by the biases of the slices of a multilinear form. -/
noncomputable section
namespace BGFixed
open Finset PFRLogM.Inverse
open scoped BigOperators Classical ComplexConjugate

variable {p n d : ℕ} [Fact p.Prime]

lemma bias_affine_le (hd : 0 < d) {A : Form p n d} {M : Form p n (d+1)}
    (hA : Multi A) (hM : Multi M) :
    (𝔼 h, biasF (fitted A M h)) ≤ biasF M := by
  have he : ((𝔼 h, biasF (fitted A M h) : ℝ) : ℂ) =
      𝔼 z : Tup d (Vec p n), expc (A z) * 𝔼 h, expc (M (Fin.cons h z)) := by
    simp only [cast_avg,mul_expect]
    rw [expect_comm]
    refine avg_ext fun h => ?_
    rw [← biasF_complex hd (show Multi (fitted A M h) from hA.add (hM.slice h))]
    simp only [fitted,expc_add]
  rw [← Complex.ofReal_re (𝔼 h, biasF (fitted A M h)), he, Complex.re_expect, biasF_count hM]
  refine avg_le fun z => (Complex.re_le_norm _).trans ?_
  rw [norm_mul, norm_expc, one_mul, orthogonal (L := fun h => M (Fin.cons h z)) (hM.head z)]
  split <;> norm_num

lemma kernel_identity (hd : 0 < d) {M : Form p n (d+1)} (hM : Multi M)
    (w : Vec p n → ℝ) :
    (𝔼 x, 𝔼 y, w x * w y * biasF (fun z : Tup d (Vec p n) => M (Fin.cons x z) - M (Fin.cons y z))) =
    𝔼 z : Tup d (Vec p n), ‖𝔼 x, (w x : ℂ) * expc (M (Fin.cons x z))‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [cast_avg, Complex.ofReal_mul, cast_norm_sq, conj_avg,
    Fintype.expect_mul_expect]
  rw [expect_comm univ univ (fun z x => 𝔼 y, ((w x : ℂ) * expc (M (Fin.cons x z))) *
    conj ((w y : ℂ) * expc (M (Fin.cons y z))))]
  refine avg_ext fun x => ?_
  rw [expect_comm]
  refine avg_ext fun y => ?_
  rw [← biasF_complex hd ((hM.slice x).sub (hM.slice y)), mul_expect]
  refine avg_ext fun z => ?_
  rw [expc_sub, map_mul, Complex.conj_ofReal]
  ring

lemma kernel_lower (hd : 0 < d) {M : Form p n (d+1)} (hM : Multi M)
    (w : Vec p n → ℝ) :
    (𝔼 x, w x)^2 * biasF M ≤
    𝔼 x, 𝔼 y, w x * w y * biasF
      (fun z : Tup d (Vec p n) => M (Fin.cons x z) - M (Fin.cons y z)) := by
  rw [kernel_identity hd hM, biasF_count hM, mul_expect]
  refine avg_le fun z => ?_
  split
  next h =>
    simp only [h,expc_zero,mul_one,← cast_avg,Complex.norm_real,Real.norm_eq_abs,sq_abs,le_refl]
  next => rw [mul_zero]; exact sq_nonneg _

end BGFixed

end
