import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A002Clusters

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Clusters.Move
/-! # Moving a cluster along a good edge

The movement conclusion retains the marked point, at least half the
input cardinality, and a genuine edge preimage for every retained point.
All geometric exceptions are determined before choosing the subgraph.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Lift
open scoped Classical
namespace ArrayChowla.Clusters.Frame
variable {α : Type*} (F : Frame α) {E : Edges α} {p q r : ℕ} {C : ℝ}
variable {x y : α} {S : Finset (Pt α)}

/-- Edges with the location and phase bounds used for the initial graph. -/
def Respects (E : Edges α) : Prop :=
  ∀ ⦃x y p q⦄, (p,q) ∈ E x y → p ∈ F.P ∧ q ∈ F.P ∧ F.D (1/10) (x,p) (y,q)

lemma labelling (he : F.Respects E) : Labelling E F.P := by
  refine Labelling.of_location F.prime F.Qpos (fun p hp => (F.band p hp).1) F.sep
    (fun h => ⟨(he h).1,(he h).2.1⟩) ?_
  intro a b p q h
  apply (he h).2.2.1.trans
  exact le_of_eq (by ring)

variable [Fintype α]

lemma allowed_of_edge (he : F.Respects E) (hC : 1/10 ≤ C) (h : (p,q) ∈ E x y) :
    (x,y,p,q) ∈ F.allowed C :=
  F.mem_allowed.mpr ⟨(he h).1,(he h).2.1,F.D_mono (he h).2.2 hC⟩

private def target (f : Pt α → α) (a : Pt α) : Pt α := (f a,a.2)
private def leg (f : Pt α → α) (a : Pt α) : Row α := (a.1,f a,a.2)

omit [Fintype α] in
private theorem leg_inj (f : Pt α → α) : Function.Injective (leg f) := by
  intro a b h
  exact Prod.ext (congrArg (fun z : Row α => z.1) h) (congrArg (fun z : Row α => z.2.2) h)

variable {f : Pt α → α}

omit [Fintype α] in
private theorem failed_of_missing (he : F.Respects E) (hC : 1/10 ≤ C)
    (hc : F.Cluster C S) (hf : ∀ a ∈ S, (p,q) ∈ E a.1 (f a))
    {a b : Pt α} (ha : a ∈ S) (hb : b ∈ S)
    (hbad : ¬F.D (F.grow C) (target f a) (target f b)) :
    F.Failed C p q (leg f a) (leg f b) :=
  ⟨F.D_mono (he (hf a ha)).2.2 hC,F.D_mono (he (hf b hb)).2.2 hC,
    hc.2 _ ha _ hb,hbad⟩

private theorem missing_first (he : F.Respects E) (hC : 1/10 ≤ C)
    (hc : F.Cluster C S) (hz : (x,r) ∈ S) (hxy : (p,q) ∈ E x y)
    (hf : ∀ a ∈ S, (p,q) ∈ E a.1 (f a)) :
    (missing S (fun a b => F.D (F.grow C) (target f a) (target f b)) (x,r)).card ≤
      (F.first C r (x,y,p,q)).card := by
  have heq : f (x,r) = y := (F.labelling he).target (hf _ hz) hxy
  apply card_le_card_of_injOn (leg f) _ (leg_inj f).injOn
  rintro ⟨u,s⟩ hu
  obtain ⟨hu,hbad⟩ := mem_filter.mp hu
  have hfail := F.failed_of_missing he hC hc hf hz hu hbad
  change F.Failed C p q (x,f (x,r),r) (u,f (u,s),s) at hfail
  rw [heq] at hfail
  exact F.mem_first.mpr ⟨hc.1 _ hu,hfail⟩

private theorem missing_second (he : F.Respects E) (hC : 1/10 ≤ C)
    (hc : F.Cluster C S) (hz : (x,r) ∈ S)
    (hf : ∀ a ∈ S, (p,q) ∈ E a.1 (f a)) (y : α) :
    (missingPairs S (fun a b => F.D (F.grow C) (target f a) (target f b))).card ≤
      (F.second C r (x,y,p,q)).card := by
  apply card_le_card_of_injOn (fun z => (leg f z.1,leg f z.2))
  · rintro ⟨⟨a,s⟩,b,t⟩ h
    obtain ⟨h,hbad⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    exact F.mem_second.mpr ⟨hc.1 _ ha, hc.1 _ hb, hc.2 _ hz _ ha,
      F.failed_of_missing he hC hc hf ha hb hbad⟩
  · intro a _ b _ h
    exact Prod.ext (leg_inj f (congrArg Prod.fst h)) (leg_inj f (congrArg Prod.snd h))

variable [DecidableEq α]

/-- The hypotheses on the source size give explicit finite versions of the
two negligible failure fractions and of the two-label requirement. -/
theorem move {k : ℕ} (he : F.Respects E) (hC : 1/10 ≤ C) (hs : F.Small (F.grow C))
    (hxy : (p,q) ∈ E x y) (hg : F.Good C r k (x,y,p,q))
    (hc : F.Cluster C S) (hz : (x,r) ∈ S)
    (hL : 2 * width C < S.card) (h₁ : 4*k ≤ S.card) (h₂ : 8*(F.P.card*k) ≤ S.card^2)
    (hmatch : ∀ a ∈ S, ∃ b, (p,q) ∈ E a.1 b) :
    ∃ T, F.Cluster (F.outer C) T ∧ (y,r) ∈ T ∧ S.card ≤ 2*T.card ∧
      ∀ v ∈ T, ∃ a, (a,v.2) ∈ S ∧ (p,q) ∈ E a v.1 := by
  have htotal (a : Pt α) : ∃ b, a ∈ S → (p,q) ∈ E a.1 b := by
    by_cases ha : a ∈ S
    · obtain ⟨b,hb⟩ := hmatch a ha
      exact ⟨b, fun _ => hb⟩
    exact ⟨y, fun h => (ha h).elim⟩
  let f := fun a => Classical.choose (htotal a)
  have hf (a) : a ∈ S → (p,q) ∈ E a.1 (f a) := Classical.choose_spec (htotal a)
  have hi : Set.InjOn (target f) (S : Set (Pt α)) := by
    intro a ha b hb hab
    have hfb : f a = f b := congrArg Prod.fst hab
    have he' := hf a ha
    rw [hfb] at he'
    have hlabel := congrArg Prod.snd hab
    exact Prod.ext ((F.labelling he).source he' (hf b hb)) hlabel
  have h₁' := (Nat.mul_le_mul_left 4
    ((F.missing_first he hC hc hz hxy hf).trans hg.1)).trans h₁
  have h₂' := (Nat.mul_le_mul_left 8
    ((F.missing_second he hC hc hz hf y).trans hg.2)).trans h₂
  obtain ⟨T,hT,hy,hsize,hpre⟩ := F.retain_image (by linarith : 0 ≤ C) hs hc hz hL
    (target f) (fun _ _ => rfl) hi h₁' h₂'
  have hfix : target f (x,r) = (y,r) :=
    Prod.ext ((F.labelling he).target (hf _ hz) hxy) rfl
  rw [hfix] at hy
  refine ⟨T,hT,hy,hsize,?_⟩
  intro v hv
  obtain ⟨a,ha,rfl⟩ := hpre v hv
  exact ⟨a.1,ha,hf a ha⟩

/-- The exceptional set is uniform in the subgraph and in all choices of a
source cluster or of the target witnesses. -/
theorem move_except {k : ℕ} (he : F.Respects E) (hC : 1/10 ≤ C)
    (hs : F.Small (F.grow C)) (hxy : (p,q) ∈ E x y)
    (hg : (x,y,p,q) ∉ F.exceptional C r k)
    (hc : F.Cluster C S) (hz : (x,r) ∈ S)
    (hL : 2 * width C < S.card) (h₁ : 4*k ≤ S.card) (h₂ : 8*(F.P.card*k) ≤ S.card^2)
    (hmatch : ∀ a ∈ S, ∃ b, (p,q) ∈ E a.1 b) :
    ∃ T, F.Cluster (F.outer C) T ∧ (y,r) ∈ T ∧ S.card ≤ 2*T.card ∧
      ∀ v ∈ T, ∃ a, (a,v.2) ∈ S ∧ (p,q) ∈ E a v.1 := by
  have hgood : F.Good C r k (x,y,p,q) := by
    by_contra h
    exact hg (mem_filter.mpr ⟨F.allowed_of_edge he hC hxy,h⟩)
  exact F.move he hC hs hxy hgood hc hz hL h₁ h₂ hmatch

end ArrayChowla.Clusters.Frame
end
end

-- Chowla.Clusters.Powers
/-! # Explicit exponents for covering and movement

The only largeness requirements are displayed as inequalities on Q,
H and N. The constants in the failures depend only on d and C.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Lift
namespace ArrayChowla.Clusters.Frame

variable {α : Type*} (F : Frame α) {C : ℝ}

/-- The paper's condition H ≥ Q^(3d) suffices for the coprime argument
once Q^d exceeds a constant depending only on C and d. -/
theorem small_of_height (hH : F.Q^(3*F.d) ≤ F.H)
    (hQ : 6 * ((2 : ℝ)^F.d)^2 * C < F.Q^F.d) : F.Small C := by
  unfold Small
  have h := F.Qpos
  calc
    _ = ((F.Q^F.d)^2 * (6 * ((2 : ℝ)^F.d)^2 * C)) / F.H := by rw [mul_pow]; ring
    _ < _ := by
      rw [div_lt_iff₀ F.hH, one_mul]
      apply lt_of_lt_of_le _ hH
      refine (mul_lt_mul_of_pos_left hQ (by positivity : 0 < (F.Q^F.d)^2)).trans_eq ?_
      rw [Nat.mul_comm, pow_mul]
      ring

/-- Number of prime labels as a real scalar. -/
def N : ℝ := F.P.card

def threshold : ℕ := ⌈F.N ^ ((99 : ℝ)/100)⌉₊
def cutoff : ℕ := ⌊F.N ^ ((95 : ℝ)/100)⌋₊

lemma ge_one (h : F.P.Nonempty) : 1 ≤ F.N := by
  have he : 1 ≤ F.P.card := card_pos.mpr h
  unfold N
  exact_mod_cast he

lemma threshold_le {m : ℕ} : F.threshold ≤ m ↔ F.N ^ ((99 : ℝ)/100) ≤ m :=
  Nat.ceil_le

lemma cutoff_le : (F.cutoff : ℝ) ≤ F.N ^ ((95 : ℝ)/100) :=
  Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma cutoff_upper (h : 1 ≤ F.N) : F.N ^ ((95 : ℝ)/100) ≤ 2 * F.cutoff := by
  have hu : F.N ^ ((95 : ℝ)/100) < (F.cutoff : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlo : 1 ≤ F.N ^ ((95 : ℝ)/100) := Real.one_le_rpow h (by norm_num)
  have hpos : 1 ≤ F.cutoff := by
    simpa only [cutoff,Nat.floor_one] using Nat.floor_mono hlo
  have hpos' : (1 : ℝ) ≤ F.cutoff := by exact_mod_cast hpos
  linarith

lemma cutoff_comparison {m : ℕ} (h : 1 ≤ F.N) (hbig : 8 ≤ F.N ^ ((28 : ℝ)/1000))
    (hm : F.N ^ ((989 : ℝ)/1000) ≤ (m : ℝ)) :
    4*F.cutoff ≤ m ∧ 8 * (F.P.card * F.cutoff) ≤ m^2 := by
  have hpos := zero_lt_one.trans_le h
  have hN := hpos.le
  constructor
  · have h4 : (4 : ℝ) ≤ F.N ^ ((39 : ℝ)/1000) :=
      (by norm_num : (4 : ℝ) ≤ 8).trans (hbig.trans
        (Real.rpow_le_rpow_of_exponent_le h (by norm_num)))
    have h1 : (4 : ℝ) * F.cutoff ≤ m := by
      apply (mul_le_mul h4 F.cutoff_le (Nat.cast_nonneg _) (by positivity)).trans
      rw [← Real.rpow_add hpos, show (39 : ℝ)/1000 + 95/100 = 989/1000 by norm_num]
      exact hm
    exact_mod_cast h1
  · have h2 : (8 : ℝ) * (F.N * F.cutoff) ≤ (m : ℝ)^2 := by
      refine (mul_le_mul hbig (mul_le_mul_of_nonneg_left F.cutoff_le hN)
        (by positivity) (by positivity)).trans ?_
      apply le_trans _ (pow_le_pow_left₀ (by positivity) hm 2)
      rw [← Real.rpow_mul_natCast hN,
        show F.N * F.N^((95:ℝ)/100) = F.N^(1 + (95:ℝ)/100) by
          rw [Real.rpow_add hpos,Real.rpow_one], ← Real.rpow_add hpos]
      norm_num
    unfold N at h2
    exact_mod_cast h2

variable [Fintype α] [DecidableEq α]

theorem covering_power (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (hN : 1 ≤ F.N)
    (hm : (F.packConst C : ℝ) ≤ F.N^((96 : ℝ)/100))
    (ht : (2 : ℝ) * width C ≤ F.N^((99 : ℝ)/100)) :
    ∃ K bad, F.Covers C F.threshold K ∧ bad ⊆ F.pool ∧
      (∀ z ∉ bad, F.Regular C F.threshold z) ∧
      (∑ T ∈ K, T.card) ≤ 3 * Fintype.card α * F.P.card ∧
      (bad.card : ℝ) ≤ (F.packConst C : ℝ) * Fintype.card α * F.N^((4 : ℝ)/100) := by
  have hp := zero_lt_one.trans_le hN
  have hn : 0 < F.P.card := Nat.cast_pos.mp hp
  let η := F.N ^ ((-1 : ℝ)/100)
  have hη : 0 < η := Real.rpow_pos_of_pos hp _
  have hcut : η * F.P.card ≤ (F.threshold : ℝ) := by
    change η * F.N ≤ _
    unfold η
    rw [show F.N^((-1:ℝ)/100) * F.N = F.N^((99:ℝ)/100) by
      rw [show (99:ℝ)/100 = -1/100 + 1 by norm_num, Real.rpow_add hp, Real.rpow_one]]
    exact Nat.le_ceil _
  have hM : (F.packConst C : ℝ) ≤ η^4 * F.P.card := by
    change _ ≤ η^4 * F.N
    unfold η
    rw [← Real.rpow_mul_natCast hp.le]
    apply hm.trans_eq
    rw [show (96:ℝ)/100 = (-1/100) * (↑(4:ℕ) : ℝ) + 1 by norm_num,
      Real.rpow_add hp, Real.rpow_one]
  have ht' : 2 * width C ≤ F.threshold := by
    have h' : (2 : ℝ) * width C ≤ F.threshold := ht.trans (Nat.le_ceil _)
    exact_mod_cast h'
  obtain ⟨K,bad,hK,hb,hr,hsize,he⟩ := F.covering_relative hC hs hη hn hM ht' hcut
  refine ⟨K,bad,hK,hb,hr,hsize,he.trans_eq ?_⟩
  unfold η
  rw [div_eq_mul_inv, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_neg hp.le]
  norm_num

/-- Common exceptional set of size at most 2 moveConst(C)|A|N^1.05. -/
theorem exceptional_power {r : ℕ} (hr : r ∈ F.P) (hs : F.Small C) (hC : 0 ≤ C) :
    ((F.exceptional C r F.cutoff).card : ℝ) ≤
      2 * (moveConst C : ℝ) * Fintype.card α * F.N^((105 : ℝ)/100) := by
  have h := F.ge_one ⟨r,hr⟩
  have hp := zero_lt_one.trans_le h
  have ha : ((F.exceptional C r F.cutoff).card : ℝ) * F.cutoff ≤
      (moveConst C : ℝ) * Fintype.card α * F.N^2 := by
    unfold N
    exact_mod_cast F.exceptional_le hr hs hC F.cutoff
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hp ((95:ℝ)/100))
  apply (mul_le_mul_of_nonneg_left (F.cutoff_upper h) (Nat.cast_nonneg _)).trans
  rw [mul_left_comm _ (2 : ℝ)]
  apply (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [mul_assoc _ (F.N ^ ((105 : ℝ)/100)), ← Real.rpow_add hp,
    show (105 : ℝ)/100 + 95/100 = 2 by norm_num, Real.rpow_two]
  exact le_of_eq (by ring)

omit [DecidableEq α] in
theorem good_power {e : Arc α} {r : ℕ} (h : F.Good C r F.cutoff e) :
    ((F.first C r e).card : ℝ) ≤ F.N^((95 : ℝ)/100) ∧
    ((F.second C r e).card : ℝ) ≤ F.N^((195 : ℝ)/100) := by
  have hn : 0 ≤ F.N := Nat.cast_nonneg _
  refine ⟨(Nat.cast_le.mpr h.1).trans F.cutoff_le, ?_⟩
  apply (Nat.cast_le.mpr h.2).trans
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_left F.cutoff_le hn).trans
  apply le_of_eq
  rw [show (195 : ℝ)/100 = 1 + 95/100 by norm_num,
    Real.rpow_add_of_nonneg hn (by norm_num) (by norm_num), Real.rpow_one]

/-- Movement at the stated 0.989 source exponent, retaining at least half. -/
theorem move_power {r p q : ℕ} {x y : α} {E : Edges α} {S : Finset (Pt α)}
    (he : F.Respects E) (hC : 1/10 ≤ C) (hs : F.Small (F.grow C))
    (hbig : 8 ≤ F.N ^ ((28 : ℝ)/1000))
    (hwidth : (2 : ℝ) * width C < F.N^((989 : ℝ)/1000))
    (hxy : (p,q) ∈ E x y) (hg : (x,y,p,q) ∉ F.exceptional C r F.cutoff)
    (hc : F.Cluster C S) (hz : (x,r) ∈ S) (hm : F.N^((989 : ℝ)/1000) ≤ S.card)
    (hmatch : ∀ a ∈ S, ∃ b, (p,q) ∈ E a.1 b) :
    ∃ T, F.Cluster (F.outer C) T ∧ (y,r) ∈ T ∧ S.card ≤ 2*T.card ∧
      ∀ v ∈ T, ∃ a, (a,v.2) ∈ S ∧ (p,q) ∈ E a v.1 := by
  have hN := F.ge_one ⟨p,(he hxy).1⟩
  obtain ⟨h₁,h₂⟩ := F.cutoff_comparison hN hbig hm
  have hL : 2 * width C < S.card := by exact_mod_cast hwidth.trans_le hm
  exact F.move_except he hC hs hxy hg hc hz hL h₁ h₂ hmatch

end ArrayChowla.Clusters.Frame
end
end

-- Chowla.Clusters.Step
/-! # Combining the covering with movement

The source points used in transport may lie in a larger covering
cluster. The conclusion records both this source subcluster and its
image, since they enter the root comparison at the last step.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Lift
open scoped Classical
namespace ArrayChowla.Clusters.Frame

variable {α : Type*} (F : Frame α) {E : Edges α} {p q r : ℕ}
variable {x y : α} {C R ξ m : ℝ}

def useful (E : Edges α) (p q : ℕ) (S : Finset (Pt α)) :=
  S.filter fun a => ∃ b, (p,q) ∈ E a.1 b

@[simp] lemma mem_useful {a : Pt α} {S : Finset (Pt α)} :
    a ∈ useful E p q S ↔ a ∈ S ∧ ∃ b, (p,q) ∈ E a.1 b := mem_filter

lemma cluster_relax {S : Finset (Pt α)} (h : F.Cluster C S) (hle : C ≤ R) :
    F.Cluster R S :=
  ⟨h.1,fun _ hu _ hv => F.D_mono (h.2 _ hu _ hv) hle⟩

def nextRadius (C : ℝ) := F.outer (F.outer C)

lemma le_nextRadius (hC : 0 ≤ C) : C ≤ F.nextRadius C :=
  (F.le_outer hC).trans (F.le_outer (hC.trans (F.le_outer hC)))

def Matched (E : Edges α) (r p q : ℕ) (x y : α) (R m : ℝ) : Prop :=
  ∃ A B, F.Cluster R A ∧ F.Cluster R B ∧ (x,r) ∈ A ∧ (y,r) ∈ B ∧
    m ≤ (A.card : ℝ) ∧ m ≤ (B.card : ℝ) ∧
    ∀ v ∈ B, ∃ a, (a,v.2) ∈ A ∧ (p,q) ∈ E a v.1

variable [Fintype α] [DecidableEq α] {K : Finset (Finset (Pt α))}

/-- A retained edge whose useful fraction is at least ξ transports a
cluster of size m to one of size at least ξm/2. -/
theorem step {S : Finset (Pt α)}
    (he : F.Respects E) (hC : 1/10 ≤ C) (hs : F.Small (F.grow (F.outer C)))
    (hbig : 8 ≤ F.N ^ ((28 : ℝ)/1000))
    (hwidth : (2 : ℝ) * width (F.outer C) < F.N^((989 : ℝ)/1000))
    (hxy : (p,q) ∈ E x y) (hg : (x,y,p,q) ∉ F.exceptional (F.outer C) r F.cutoff)
    (hk : F.Covers C F.threshold K)
    (huse : ∀ T ∈ K, (x,r) ∈ T → ξ * T.card ≤ ((useful E p q T).card : ℝ))
    (hξ : 0 ≤ ξ) (hm : F.N^((99 : ℝ)/100) ≤ m)
    (hξm : F.N^((989 : ℝ)/1000) ≤ ξ*m)
    (hc : F.Cluster C S) (hz : (x,r) ∈ S) (hsize : m ≤ S.card) :
    F.Matched E r p q x y (F.nextRadius C) (ξ*m/2) := by
  have hC' : 0 ≤ C := by linarith
  have hR := hC'.trans (F.le_outer hC')
  have hthr := F.threshold_le.mpr (hm.trans hsize)
  obtain ⟨T, hT, hxt, hst⟩ := hk.2 S hc hthr _ hz
  let A := useful E p q T
  have hA := F.cluster_mono (hk.1 _ hT) (show A ⊆ T from fun _ ha => (mem_useful.mp ha).1)
  have hxA : (x,r) ∈ A := mem_useful.mpr ⟨hxt, y,hxy⟩
  have hsizeA : ξ*m ≤ (A.card : ℝ) :=
    (mul_le_mul_of_nonneg_left (hsize.trans (Nat.cast_le.mpr hst)) hξ).trans (huse T hT hxt)
  obtain ⟨B,hB,hyB,hsizeB,hpre⟩ := F.move_power he (hC.trans (F.le_outer hC')) hs
    hbig hwidth hxy hg hA hxA (hξm.trans hsizeA) (fun _ ha => (mem_useful.mp ha).2)
  have hsizeB' : (A.card : ℝ) ≤ 2 * B.card := by exact_mod_cast hsizeB
  exact ⟨A,B,F.cluster_relax hA (F.le_outer hR),hB,hxA,hyB,
    by linarith [Nat.cast_nonneg (α := ℝ) A.card], by linarith, hpre⟩

end ArrayChowla.Clusters.Frame
end
end

-- Chowla.Lift.Median
/-! # Median concentration from a four-step reachability bound -/

noncomputable section

namespace ArrayChowla.Lift

open Finset

variable {α : Type*} {U V : Finset α} {E : Edges α} {τ : ℝ}

/-- A labelled step whose endpoints are both in the specified graph. -/
def Link (E : Edges α) (V : Finset α) (x y : α) : Prop :=
  x ∈ V ∧ y ∈ V ∧ (E x y).Nonempty

/-- The part of the four-step lemma used at the last scale. Here τ is measured
in vertices, before dividing by the ambient length. -/
def Reaches (E : Edges α) (V U : Finset α) (τ : ℝ) : Prop :=
  ∀ S ⊆ U, ∀ T ⊆ U, τ ≤ S.card → τ ≤ T.card →
    ∃ x ∈ S, ∃ a b c y, y ∈ T ∧ Link E V x a ∧ Link E V a b ∧
      Link E V b c ∧ Link E V c y

/-- A weak median, allowing either strict tail to have tied boundary values. -/
theorem median (f : α → ℝ) (hτ : 0 < τ) (hU : 2 * τ ≤ U.card) :
    ∃ u : ℝ, τ ≤ ((U.filter (fun x => f x ≤ u)).card : ℝ) ∧
      τ ≤ ((U.filter (fun x => u ≤ f x)).card : ℝ) := by
  classical
  let L (u : ℝ) := U.filter fun x => f x ≤ u
  let A := U.filter fun x => τ ≤ ((L (f x)).card : ℝ)
  have hu0 : (0 : ℝ) < U.card := by linarith
  obtain ⟨m,hm,hmax⟩ := exists_max_image U f (card_pos.mp (by exact_mod_cast hu0))
  have hlm : L (f m) = U := filter_true_of_mem hmax
  have hA : A.Nonempty := ⟨m, mem_filter.mpr ⟨hm, by rw [hlm]; linarith⟩⟩
  obtain ⟨x,hx,hmin⟩ := exists_min_image A f hA
  refine ⟨f x,(mem_filter.mp hx).2,?_⟩
  let B := U.filter fun y => f y < f x
  have hb : (B.card : ℝ) < τ := by
    by_contra! hle
    have hc : 0 < B.card := by exact_mod_cast hτ.trans_le hle
    obtain ⟨y,hy,hmy⟩ := exists_max_image B f (card_pos.mp hc)
    have hsub : B ⊆ L (f y) := fun z hz => mem_filter.mpr
      ⟨(mem_filter.mp hz).1,hmy _ hz⟩
    have hya : y ∈ A := mem_filter.mpr
      ⟨(mem_filter.mp hy).1, hle.trans (Nat.cast_le.mpr (card_le_card hsub))⟩
    exact (mem_filter.mp hy).2.not_ge (hmin _ hya)
  let C := U.filter fun y => f x ≤ f y
  have hsub : U ⊆ B ∪ C := by
    intro y hy
    rcases lt_or_ge (f y) (f x) with hl | hl
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,hl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hy,hl⟩)
  have hc : (U.card : ℝ) ≤ B.card + (C.card : ℝ) :=
    by exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  change τ ≤ (C.card : ℝ)
  linarith

/-- A one-step inequality for either sign of a displacement from the center. -/
def Propagates (E : Edges α) (V : Finset α) (f : α → ℝ) (u : ℝ)
    (r : ℕ → ℝ) : Prop :=
  ∀ ⦃x y⦄, Link E V x y → ∀ s : ℝ, |s| = 1 → ∀ i : ℕ,
    s * (f x - u) ≤ r i → s * (f y - u) ≤ r (i+1)

theorem Reaches.tail_bound (h : Reaches E V U τ) {f : α → ℝ} {u s : ℝ} {r : ℕ → ℝ}
    (hp : Propagates E V f u r) (hr : 0 ≤ r 0) (hs : |s| = 1)
    (hS : τ ≤ ((U.filter fun x => s * (f x - u) ≤ 0).card : ℝ)) :
    ((U.filter fun y => r 4 < s * (f y - u)).card : ℝ) < τ := by
  by_contra! ht
  obtain ⟨x,hx,a,b,c,y,hy,h1,h2,h3,h4⟩ :=
    h _ (filter_subset _ _) _ (filter_subset _ _) hS ht
  have ha := hp h1 s hs 0 ((mem_filter.mp hx).2.trans hr)
  have hb := hp h2 s hs 1 ha
  have hc := hp h3 s hs 2 hb
  exact (mem_filter.mp hy).2.not_ge (hp h4 s hs 3 hc)

theorem Reaches.concentrate [DecidableEq α] (h : Reaches E V U τ) {f : α → ℝ}
    {r : ℝ → ℕ → ℝ} (hp : ∀ u, Propagates E V f u (r u))
    (hr : ∀ u, 0 ≤ r u 0) (hτ : 0 < τ) (hU : 2 * τ ≤ U.card) :
    ∃ u : ℝ, (U.card : ℝ) - 2*τ ≤ ((U.filter fun x => |f x - u| ≤ r u 4).card : ℝ) := by
  obtain ⟨u,hl,hh⟩ := median f hτ hU
  let A := U.filter fun x => r u 4 < 1 * (f x - u)
  let B := U.filter fun x => r u 4 < (-1) * (f x - u)
  let S := U.filter fun x => |f x - u| ≤ r u 4
  have ha : (A.card : ℝ) < τ := h.tail_bound (hp u) (hr u) (s := 1) (by norm_num)
    (by simpa [sub_nonpos] using hl)
  have hb : (B.card : ℝ) < τ := h.tail_bound (hp u) (hr u) (s := -1) (by norm_num)
    (by simpa [sub_nonpos] using hh)
  have hsub : U ⊆ S ∪ (A ∪ B) := by
    intro x hx
    by_cases hab : |f x - u| ≤ r u 4
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hab⟩)
    rw [abs_le] at hab
    push Not at hab
    apply mem_union_right
    rcases le_or_gt (-(r u 4)) (f x - u) with hle | hlt
    · exact mem_union_left _ (mem_filter.mpr ⟨hx, by simpa using hab hle⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, by linarith⟩)
  have hc : (U.card : ℝ) ≤ S.card + (A.card + (B.card : ℝ)) := by
    exact_mod_cast (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  exact ⟨u,by change (U.card : ℝ) - 2*τ ≤ (S.card : ℝ); linarith⟩

end ArrayChowla.Lift
end

-- Chowla.Clusters.Propagate
/-! # Radii and size thresholds for one lifting round

The size at stage (i,j) allows i strong moves and j weak moves.
The seventh weak move checks an edge between reached vertices.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Lift
open scoped Classical
namespace ArrayChowla.Clusters.Frame

variable {α : Type*} (F : Frame α)
variable {C σ θ ξ m : ℝ} {i j : ℕ}

def radii (C : ℝ) : ℕ → ℝ
  | 0 => C
  | i+1 => F.nextRadius (radii C i)

@[simp] lemma radii_zero (C : ℝ) : F.radii C 0 = C := rfl

lemma radii_succ (C : ℝ) (i : ℕ) : F.radii C (i+1) = F.nextRadius (F.radii C i) := rfl

lemma radii_ge (hC : 0 ≤ C) (i : ℕ) : C ≤ F.radii C i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact ih.trans (F.le_nextRadius (hC.trans ih))

lemma radii_mono (hC : 0 ≤ C) : Monotone (F.radii C) :=
  monotone_nat_of_le_succ fun i => F.le_nextRadius (hC.trans (F.radii_ge hC i))

lemma grow_mono {R : ℝ} (h : C ≤ R) : F.grow C ≤ F.grow R :=
  mul_le_mul_of_nonneg_left h (by positivity)

lemma outer_mono {R : ℝ} (h : C ≤ R) : F.outer C ≤ F.outer R :=
  F.grow_mono (F.grow_mono h)

def weak : ℝ := F.N ^ ((-1 : ℝ)/10000)

def size (σ θ : ℝ) (i j : ℕ) : ℝ := σ * F.N * (θ/2)^i * (F.weak/2)^j

@[simp] lemma size_zero (σ θ : ℝ) : F.size σ θ 0 0 = σ * F.N := by simp [size]

lemma size_strong (σ θ : ℝ) (i j : ℕ) :
    F.size σ θ (i+1) j = θ * F.size σ θ i j / 2 := by unfold size; rw [pow_succ]; ring

lemma size_weak (σ θ : ℝ) (i j : ℕ) :
    F.size σ θ i (j+1) = F.weak * F.size σ θ i j / 2 := by unfold size; rw [pow_succ]; ring

/-- The chosen prime label at x lies in a sufficiently large cluster. -/
def reached (r : ℕ) (C m : ℝ) (x : α) : Prop :=
  ∃ S, F.Cluster C S ∧ (x,r) ∈ S ∧ m ≤ (S.card : ℝ)

/-- Simultaneous numeric hypotheses at one terminal radius. -/
structure Ready (C σ θ : ℝ) : Prop where
  hC : 1/10 ≤ C
  hN : 1 ≤ F.N
  hbig : 2 ≤ F.N ^ ((3 : ℝ)/10000)
  hsmall : F.Small (F.grow (F.outer (F.radii C 11)))
  hwidth : (2 : ℝ) * width (F.outer (F.radii C 11)) < F.N^((989 : ℝ)/1000)
  hσ : F.weak ≤ σ
  hθ : F.weak ≤ θ
  upper : θ ≤ 1

variable [Fintype α] [DecidableEq α]

/-- The two movement conditions on retained edges at a single radius. -/
def Gate (E E' : Edges α) (V : Finset α) (r : ℕ) (ξ C : ℝ) : Prop :=
  ∃ K, F.Covers C F.threshold K ∧
    ∀ ⦃x y p q⦄, x ∈ V → y ∈ V → (p,q) ∈ E' x y →
      (p,q) ∈ E x y ∧ (x,y,p,q) ∉ F.exceptional (F.outer C) r F.cutoff ∧
      ∀ S ∈ K, (x,r) ∈ S → ξ * S.card ≤ ((useful E p q S).card : ℝ)

end ArrayChowla.Clusters.Frame
end
end

-- Chowla.Clusters.Loss
/-! # The numerical losses in four strong and seven weak moves -/

noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.Clusters.Frame.Ready

variable {α : Type*} {F : Frame α} {C σ θ : ℝ} {i j : ℕ}

lemma pos (h : F.Ready C σ θ) : 0 < F.N := zero_lt_one.trans_le h.hN

lemma weak_pos (h : F.Ready C σ θ) : 0 < F.weak := Real.rpow_pos_of_pos h.pos _

lemma weak_one (h : F.Ready C σ θ) : F.weak ≤ 1 := h.hθ.trans h.upper

lemma theta_pos (h : F.Ready C σ θ) : 0 < θ := h.weak_pos.trans_le h.hθ

lemma nonneg (h : F.Ready C σ θ) : 0 ≤ C := (by norm_num : (0:ℝ) ≤ 1/10).trans h.hC

lemma radius (h : F.Ready C σ θ) (i : ℕ) : 1/10 ≤ F.radii C i :=
  h.hC.trans (F.radii_ge h.nonneg i)

lemma small (h : F.Ready C σ θ) (hi : i ≤ 11) :
    F.Small (F.grow (F.outer (F.radii C i))) :=
  F.small_mono (F.grow_mono (F.outer_mono (F.radii_mono h.nonneg hi))) h.hsmall

lemma width_lt (h : F.Ready C σ θ) (hi : i ≤ 11) :
    (2 : ℝ) * width (F.outer (F.radii C i)) < F.N^((989 : ℝ)/1000) :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (width_mono (F.outer_mono (F.radii_mono h.nonneg hi)))) (by norm_num))
    h.hwidth

lemma big (h : F.Ready C σ θ) : 8 ≤ F.N ^ ((28 : ℝ)/1000) := by
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h.hbig 3
  rw [← Real.rpow_mul_natCast h.pos.le] at he
  calc
    _ = (2:ℝ)^3 := by norm_num
    _ ≤ _ := he
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h.hN (by norm_num)

lemma weak_half (h : F.Ready C σ θ) : F.N ^ ((-4:ℝ)/10000) ≤ F.weak/2 := by
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  refine (mul_le_mul_of_nonneg_left h.hbig (Real.rpow_nonneg h.pos.le _)).trans ?_
  rw [← Real.rpow_add h.pos, show (-4:ℝ)/10000 + 3/10000 = -1/10000 by norm_num]
  exact le_rfl

lemma lower (h : F.Ready C σ θ) (hi : i ≤ 4) (hj : j ≤ 7) :
    F.N ^ ((995 : ℝ)/1000) ≤ F.size σ θ i j := by
  have hN := h.pos
  let z := F.N ^ ((-4 : ℝ)/10000)
  have hz : 0 ≤ z := Real.rpow_nonneg h.pos.le _
  have hz' : z ≤ θ/2 := h.weak_half.trans (div_le_div_of_nonneg_right h.hθ (by norm_num))
  have hθ := h.theta_pos
  have hσ := h.weak_pos.trans_le h.hσ
  have hw := h.weak_pos
  have hi' : (i : ℝ) ≤ 4 := by exact_mod_cast hi
  have hj' : (j : ℝ) ≤ 7 := by exact_mod_cast hj
  calc
    _ ≤ F.weak * F.N * z^i * z^j := by
      unfold weak z
      rw [← Real.rpow_mul_natCast hN.le, ← Real.rpow_mul_natCast hN.le,
        show F.N^((-1:ℝ)/10000) * F.N = F.N^((-1:ℝ)/10000 + 1) by
          rw [Real.rpow_add hN, Real.rpow_one],
        ← Real.rpow_add hN, ← Real.rpow_add hN]
      exact Real.rpow_le_rpow_of_exponent_le h.hN (by linarith only [hi',hj'])
    _ ≤ _ := by
      unfold size
      apply mul_le_mul _ (pow_le_pow_left₀ hz h.weak_half j) (by positivity) (by positivity)
      apply mul_le_mul _ (pow_le_pow_left₀ hz hz' i) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right h.hσ hN.le

lemma large (h : F.Ready C σ θ) (hi : i ≤ 4) (hj : j ≤ 7) :
    F.N ^ ((99 : ℝ)/100) ≤ F.size σ θ i j :=
  (Real.rpow_le_rpow_of_exponent_le h.hN (by norm_num : (99:ℝ)/100 ≤ 995/1000)).trans
    (h.lower hi hj)

lemma sufficient (h : F.Ready C σ θ) (hi : i ≤ 4) (hj : j ≤ 7) :
    F.N ^ ((989 : ℝ)/1000) ≤ F.size σ θ i j :=
  (Real.rpow_le_rpow_of_exponent_le h.hN (by norm_num : (989:ℝ)/1000 ≤ 99/100)).trans
    (h.large hi hj)

lemma size_pos (h : F.Ready C σ θ) (i j : ℕ) : 0 < F.size σ θ i j := by
  have hθ := h.theta_pos
  have hσ := h.weak_pos.trans_le h.hσ
  have hw := h.weak_pos
  have hn := h.pos
  unfold size
  positivity

lemma width_threshold (h : F.Ready C σ θ) : 2 * width (F.radii C 11) ≤ F.threshold := by
  have hc := h.nonneg.trans (F.radii_ge h.nonneg 11)
  have ht := Real.rpow_le_rpow_of_exponent_le h.hN (by norm_num : (989:ℝ)/1000 ≤ 99/100)
  have hk : (2 : ℝ) * width (F.radii C 11) ≤ F.threshold :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (width_mono (F.le_outer hc))) (by norm_num)).trans
      (h.hwidth.le.trans (ht.trans (Nat.le_ceil _)))
  exact_mod_cast hk

end ArrayChowla.Clusters.Frame.Ready
end
end

-- Chowla.CentralLift.Congruence
/-! # Simultaneous central congruences at a lifting prime

A coefficient in this file is an integer in the variable Mt. The
constant term is unrestricted. Passing to Mp therefore asks precisely
for divisibility of the i-th coefficient by p^i in positive degrees.
-/

noncomputable section
namespace ArrayChowla.CentralLift

abbrev Coeff := ℕ → ℤ

def shift (a : ℕ) (D : Coeff) : Coeff := fun i => (a : ℤ)^i * D i

def Level (d p : ℕ) (D : Coeff) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ d → (p : ℤ)^i ∣ D i

def Degree (d : ℕ) (D : Coeff) : Prop := ∀ i, d < i → D i = 0

variable {p q r s d : ℕ} {A B D : Coeff}

lemma Level.add (h : Level d p A) (h' : Level d p B) : Level d p (A+B) :=
  fun i hi hd => dvd_add (h i hi hd) (h' i hi hd)

lemma Level.sub (h : Level d p A) (h' : Level d p B) : Level d p (A-B) :=
  fun i hi hd => dvd_sub (h i hi hd) (h' i hi hd)

lemma Level.scale (h : Level d p A) (r : ℕ) : Level d p (shift r A) :=
  fun i hi hd => dvd_mul_of_dvd_right (h i hi hd) _

lemma Level.cancel (h : Level d p (shift r A)) (hcop : Nat.Coprime r p) :
    Level d p A := by
  intro i hi hd
  obtain ⟨k,hk⟩ := h i hi hd
  change (r : ℤ)^i * A i = (p : ℤ)^i * k at hk
  let a := (r^i).gcdA (p^i)
  let b := (r^i).gcdB (p^i)
  have hbez : (r : ℤ)^i * a + (p : ℤ)^i * b = 1 := by
    rw [← Int.natCast_pow, ← Int.natCast_pow, ← Nat.gcd_eq_gcd_ab,
      (hcop.pow i i).gcd_eq_one, Int.natCast_one]
  refine ⟨a*k + b*A i, ?_⟩
  linear_combination a * hk - A i * hbez

/-- A single right correction for every admissible branch. Repeated labels
and even distinct comparisons at the same branch are allowed. -/
theorem simultaneous (d p : ℕ) (R : ℕ → Coeff → Prop)
    (hcop : ∀ r A, R r A → Nat.Coprime r p)
    (hcompat : ∀ r A, R r A → ∀ s B, R s B →
      Level d p (shift r B - shift s A)) :
    ∃ τ : Coeff, Degree d τ ∧ ∀ r A, R r A → Level d p (A + shift r τ) := by
  classical
  by_cases h : ∃ r A, R r A
  · obtain ⟨r,A,hA⟩ := h
    let inv (i : ℕ) := (r^i).gcdA (p^i)
    let τ : Coeff := fun i => if i ≤ d then -(inv i) * A i else 0
    have hτ : Level d p (A + shift r τ) := by
      intro i hi hd
      have hbez : (r : ℤ)^i * inv i + (p : ℤ)^i * (r^i).gcdB (p^i) = 1 := by
        rw [← Int.natCast_pow, ← Int.natCast_pow, ← Nat.gcd_eq_gcd_ab,
          ((hcop r A hA).pow i i).gcd_eq_one, Int.natCast_one]
      refine ⟨(r^i).gcdB (p^i) * A i, ?_⟩
      simp only [Pi.add_apply, shift, τ, ite_eq_left hd]
      linear_combination -A i * hbez
    refine ⟨τ,fun i hi => ite_eq_right (not_le.mpr hi),?_⟩
    intro s B hB
    apply Level.cancel (r := r) _ (hcop r A hA)
    have he : shift r (B + shift s τ) =
        (shift r B - shift s A) + shift s (A + shift r τ) := by
      funext i
      simp only [shift, Pi.add_apply, Pi.sub_apply]
      ring
    rw [he]
    exact (hcompat r A hA s B hB).add (hτ.scale s)
  · exact ⟨fun _ => 0,fun _ _ => rfl,fun r A hA => (h ⟨r,A,hA⟩).elim⟩

/-- The three-link comparison promotes a prescribed edge to the next level. -/
theorem correct_edge {k : ℕ} {τ σ : Coeff} (hcop : Nat.Coprime r k)
    (h : Level d k (shift r D - shift q A + shift p B))
    (hx : Level d k (A + shift r τ)) (hy : Level d k (B + shift r σ)) :
    Level d k (D + shift q τ - shift p σ) := by
  apply Level.cancel (r := r) _ hcop
  have he : shift r (D + shift q τ - shift p σ) =
      (shift r D - shift q A + shift p B) + shift q (A + shift r τ) -
        shift p (B + shift r σ) := by
    funext i
    simp only [shift, Pi.sub_apply, Pi.add_apply]
    ring
  rw [he]
  exact (h.add (hx.scale q)).sub (hy.scale p)

end ArrayChowla.CentralLift
end

-- Chowla.Lift.Arithmetic
/-! # Closing a scalar frequency loop -/

noncomputable section

namespace ArrayChowla.Lift

namespace Near
variable {x ε : ℝ}

/-- Small displacement forces an exact congruence for a rational point. -/
theorem exact_of_denom {b : ℕ} (hb : 0 < b) (hx : Near (b * x) 0)
    (h : Near x ε) (hsmall : b * ε < 1) : Near x 0 := by
  obtain ⟨j, hj⟩ := exact_iff.mp hx
  obtain ⟨k, hk⟩ := h
  have eq : j - (b : ℤ) * k = 0 := by
    apply int_eq_of_abs_lt
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ← hj, ← mul_sub,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg b)]
    exact (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)).trans_lt hsmall
  apply of_eq k
  rw [sub_eq_zero.mp eq, Int.cast_mul, Int.cast_natCast] at hj
  exact mul_left_cancel₀ (by positivity : (b : ℝ) ≠ 0) hj

theorem abs_le_of_small (h : Near x ε) (hsmall : |x| + ε < 1) : |x| ≤ ε := by
  obtain ⟨k, hk⟩ := h
  have eq : k = 0 := by
    apply int_eq_of_abs_lt
    calc
      |(k : ℝ)| = |x + ((k : ℝ) - x)| := by congr 1; ring
      _ ≤ |x| + |(k : ℝ) - x| := abs_add_le _ _
      _ ≤ |x| + ε := by rw [abs_sub_comm]; exact add_le_add le_rfl hk
      _ < 1 := hsmall
  simpa [eq] using hk

/-- Rational approximation from a single nonzero return to the origin. -/
theorem approx {m : ℕ} (hm : 0 < m) (h : Near (m * x) ε) :
    ∃ a : ℚ, a.den ≤ m ∧ |x - a| ≤ ε := by
  obtain ⟨k, hk⟩ := h
  refine ⟨Rat.divInt k m, Nat.le_of_dvd hm (Int.natCast_dvd_natCast.mp
    (Rat.den_dvd k m)), ?_⟩
  rw [Rat.cast_divInt, Int.cast_natCast]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine (le_mul_of_one_le_left (abs_nonneg _) hm1).trans ?_
  rw [← abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m),
    ← abs_mul, mul_sub, abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m),
    mul_div_cancel₀ _ (by positivity)]
  exact hk

theorem rat_den (a : ℚ) : (a.den : ℝ) * a = a.num := by
  have hd := a.den_pos
  rw [Rat.cast_def, mul_div_cancel₀ _ (by positivity)]

/-- The two components of a small displacement decouple after clearing denominators. -/
theorem split {a b : ℚ} {m n : ℕ} {y D : ℝ}
    (h : Near (m * x - n * y) ε)
    (hxy : |m * (x - a) - n * (y - b)| ≤ D)
    (hsmall : (a.den : ℝ) * b.den * (ε + D) < 1) :
    Near (m * (a : ℝ) - n * (b : ℝ)) 0 ∧ |m * (x - a) - n * (y - b)| ≤ ε := by
  let z : ℝ := m * (a : ℝ) - n * (b : ℝ)
  have hd1 : (1 : ℝ) ≤ a.den * (b.den : ℝ) := by
    exact_mod_cast Nat.mul_pos a.den_pos b.den_pos
  have hz : Near z 0 := by
    apply exact_of_denom (Nat.mul_pos a.den_pos b.den_pos) _ _ (ε := ε + D)
    · rw [Nat.cast_mul]
      exact hsmall
    · apply of_eq ((b.den : ℤ) * m * a.num - (a.den : ℤ) * n * b.num)
      push_cast
      simp only [← rat_den a, ← rat_den b, z]
      ring
    · have g := h.sub (of_abs hxy)
      convert g using 1
      dsimp [z]
      ring
  refine ⟨hz, ?_⟩
  have g : Near (m * (x - a) - n * (y - b)) ε := by
    have g := h.sub hz
    rw [add_zero] at g
    convert g using 1
    dsimp [z]
    ring
  apply g.abs_le_of_small
  have hD := (abs_nonneg _).trans hxy
  have hE := h.nonneg
  linarith [le_mul_of_one_le_left (add_nonneg hE hD) hd1]

/-- The denominator at one end of a rational edge divides the other denominator
when its own multiplier is coprime to it. -/
theorem den_dvd {a b : ℚ} {m n : ℕ}
    (h : Near (m * (a : ℝ) - n * (b : ℝ)) 0) (hm : m.Coprime a.den) :
    a.den ∣ b.den := by
  obtain ⟨k, hk⟩ := exact_iff.mp h
  have hdiv : (a.den : ℤ) ∣ (m : ℤ) * a.num * b.den := by
    refine ⟨k * b.den + n * b.num, ?_⟩
    suffices hh : (m : ℝ) * a.num * b.den =
        (a.den : ℝ) * (k * b.den + n * (b.num : ℝ)) by exact_mod_cast hh
    rw [← rat_den a, ← rat_den b]
    linear_combination (a.den : ℝ) * b.den * hk
  apply (hm.mul_left a.reduced).symm.dvd_of_dvd_mul_left
  simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdiv

theorem num_unit (a : ℚ) : IsUnit (a.num : ZMod a.den) := by
  rw [ZMod.isUnit_intCast_iff_isCoprime, Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
  exact a.reduced.symm

/-- Integer congruence after the two denominators have been identified. -/
theorem numerator_eq {a b : ℚ} {m n t : ℕ} (ha : a.den = t) (hb : b.den = t)
    (h : Near (m * (a : ℝ) - n * (b : ℝ)) 0) :
    (b.num : ZMod t) * n = a.num * m := by
  obtain ⟨k, hk⟩ := exact_iff.mp h
  have h1 := rat_den a
  have h2 := rat_den b
  rw [ha] at h1
  rw [hb] at h2
  have he : a.num * (m : ℤ) - b.num * n = (t : ℤ) * k := by
    suffices hh : (a.num : ℝ) * m - b.num * n = (t : ℝ) * k by exact_mod_cast hh
    rw [← h1, ← h2]
    linear_combination (t : ℝ) * hk
  have he' := (ZMod.intCast_eq_intCast_iff_dvd_sub (b.num * n) (a.num * m) t).mpr ⟨k, he⟩
  push_cast at he'
  exact he'

end Near

end ArrayChowla.Lift
end

-- Chowla.Lift.Fresh
/-! # Growth of states with coprime prime products -/

noncomputable section

namespace ArrayChowla.Lift

open Finset

variable {α : Type*} [DecidableEq α]
variable {E : Edges α} {P : Finset ℕ} {V : Finset α} {x y : α} {p q i : ℕ}

/-- A state reached in i steps records the endpoint and the products of the
first and second edge labels along the path. -/
structure Valid (V : Finset α) (i : ℕ) (u : State α) : Prop where
  vertex : u.1 ∈ V
  left_pos : 0 < u.2.1
  right_pos : 0 < u.2.2
  coprime : u.2.1.Coprime u.2.2
  left_size : u.2.1.primeFactors.card ≤ i
  right_size : u.2.2.primeFactors.card ≤ i

omit [DecidableEq α] in
theorem valid_initial (hx : x ∈ V) : Valid V 0 (x,1,1) := by
  constructor <;> simp [hx]

def fresh (E : Edges α) (V : Finset α) (u : State α) : Finset (State α) :=
  (row E V u.1).filter fun z =>
    z.2.1 ∉ u.2.2.primeFactors ∧ z.2.2 ∉ u.2.1.primeFactors ∧ z.2.1 ≠ z.2.2

@[simp] theorem mem_fresh {u : State α} :
    (y,p,q) ∈ fresh E V u ↔ y ∈ V ∧ (p,q) ∈ E u.1 y ∧
      p ∉ u.2.2.primeFactors ∧ q ∉ u.2.1.primeFactors ∧ p ≠ q := by
  simp [fresh, and_assoc]

def advance (u z : State α) : State α := (z.1, u.2.1 * z.2.1, u.2.2 * z.2.2)

theorem valid_advance (hE : Labelling E P) {u z : State α}
    (hu : Valid V i u) (hz : z ∈ fresh E V u) :
    Valid V (i + 1) (advance u z) := by
  obtain ⟨y,p,q⟩ := z
  obtain ⟨hy,he,hp,hq,hne⟩ := mem_fresh.mp hz
  obtain ⟨hp',hq'⟩ := hE.labels he
  have pp := hE.primes _ hp'
  have pq := hE.primes _ hq'
  have hpc : p.Coprime u.2.2 :=
    pp.coprime_iff_not_dvd.mpr fun h => hp (Nat.mem_primeFactors.mpr ⟨pp,h,hu.right_pos.ne'⟩)
  have hqc : q.Coprime u.2.1 :=
    pq.coprime_iff_not_dvd.mpr fun h => hq (Nat.mem_primeFactors.mpr ⟨pq,h,hu.left_pos.ne'⟩)
  refine ⟨hy, Nat.mul_pos hu.left_pos pp.pos, Nat.mul_pos hu.right_pos pq.pos,
    (hu.coprime.mul_right hqc.symm).mul_left (hpc.mul_right
      ((Nat.coprime_primes pp pq).mpr hne)), ?_, ?_⟩
  · dsimp [advance]
    rw [Nat.primeFactors_mul hu.left_pos.ne' pp.ne_zero, pp.primeFactors]
    exact (card_union_le _ _).trans (by simpa using Nat.add_le_add_right hu.left_size 1)
  · dsimp [advance]
    rw [Nat.primeFactors_mul hu.right_pos.ne' pq.ne_zero, pq.primeFactors]
    exact (card_union_le _ _).trans (by simpa using Nat.add_le_add_right hu.right_size 1)

theorem fresh_card (hE : Labelling E P) {u : State α}
    (hu : Valid V i u) :
    (row E V u.1).card ≤ (fresh E V u).card + (i + i + 1) * P.card := by
  have hs : fresh E V u ⊆ row E V u.1 := filter_subset _ _
  have hc := hE.delete_cost V u.1 u.2.2.primeFactors u.2.1.primeFactors true
    (row E V u.1 \ fresh E V u) sdiff_subset (by
      intro z hz
      obtain ⟨hr, hn⟩ := mem_sdiff.mp hz
      simpa [fresh, hr, Classical.or_iff_not_imp_left] using hn)
  rw [← card_sdiff_add_card_eq_card hs, Nat.add_comm]
  refine Nat.add_le_add_left ?_ _
  exact hc.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
    (Nat.add_le_add hu.right_size hu.left_size) 1))

/-- We require only a power lower bound for the number of different states.
A last edge can be recovered from its two prime divisor labels. -/
def extensions (E : Edges α) (V : Finset α) (s : Finset (State α)) :=
  s.sigma fun u => fresh E V u

abbrev Ext (α : Type*) := (_u : State α) × State α

def endState (u : Ext α) : State α := advance u.1 u.2

theorem size_fibre (hE : Labelling E P) {s : Finset (State α)}
    (hs : ∀ u ∈ s, Valid V i u) (t : State α)
    (ht : t ∈ (extensions E V s).image endState) :
    ((extensions E V s).filter (fun z => endState z = t)).card ≤ (i + 1)^2 := by
  have ht' : Valid V (i + 1) t := by
    obtain ⟨⟨u,z⟩, h, rfl⟩ := mem_image.mp ht
    exact valid_advance hE (hs u (mem_sigma.mp h).1) (mem_sigma.mp h).2
  apply le_trans (b := (t.2.1.primeFactors ×ˢ t.2.2.primeFactors).card)
  · apply card_le_card_of_injOn (fun z : Ext α => z.2.2)
    · rintro ⟨u, y, p, q⟩ h
      obtain ⟨hm, ht⟩ := mem_filter.mp h
      have he := (mem_fresh.mp (mem_sigma.mp hm).2).2.1
      obtain ⟨hp,hq⟩ := hE.labels he
      subst t
      exact mem_product.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hE.primes p hp, dvd_mul_left _ _,ht'.left_pos.ne'⟩,
         Nat.mem_primeFactors.mpr ⟨hE.primes q hq, dvd_mul_left _ _,ht'.right_pos.ne'⟩⟩
    · rintro ⟨⟨x,a,b⟩, y,p,q⟩ h ⟨⟨x',a',b'⟩, y',p',q'⟩ h' heq
      change (p,q) = (p',q') at heq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
      obtain ⟨hm, ht⟩ := mem_filter.mp h
      obtain ⟨hm', ht''⟩ := mem_filter.mp h'
      have he : (p,q) ∈ E x y := (mem_fresh.mp (mem_sigma.mp hm).2).2.1
      have he' : (p,q) ∈ E x' y' := (mem_fresh.mp (mem_sigma.mp hm').2).2.1
      obtain ⟨hp,hq⟩ := hE.labels he
      have eq : (y,a*p,b*q) = (y',a'*p,b'*q) := ht.trans ht''.symm
      obtain ⟨rfl, hprod⟩ := Prod.mk.inj eq
      obtain ⟨ha,hb⟩ := Prod.mk.inj hprod
      have hxx := hE.source he he'
      have haa := Nat.eq_of_mul_eq_mul_right (hE.primes _ hp).pos ha
      have hbb := Nat.eq_of_mul_eq_mul_right (hE.primes _ hq).pos hb
      subst x' a' b'
      rfl
  · rw [card_product, sq]
    exact Nat.mul_le_mul ht'.left_size ht'.right_size

/-- The degree threshold suffices for a factor of N growth even after deleting
old labels and identifying all paths with the same endpoint and ratio. -/
def capacity (l N : ℕ) : ℕ := ((l + 1)^2 + (l + l + 1)) * N

theorem grow (hE : Labelling E P) {l : ℕ}
    (hdeg : ∀ x ∈ V, capacity l P.card ≤ (row E V x).card)
    {s : Finset (State α)} (hs : ∀ u ∈ s, Valid V i u) (hi : i ≤ l) :
    s.card * P.card ≤ ((extensions E V s).image endState).card := by
  have lower : (i + 1)^2 * (s.card * P.card) ≤ (extensions E V s).card := by
    rw [extensions, card_sigma, show (i+1)^2 * (s.card * P.card) =
      ∑ _u ∈ s, (i + 1)^2 * P.card by simp; ring]
    refine sum_le_sum ?_
    intro u hu
    have vu := hs u hu
    have hm : capacity i P.card ≤ capacity l P.card := by unfold capacity; gcongr
    have hb := hm.trans ((hdeg _ vu.vertex).trans (fresh_card hE vu))
    rw [capacity, add_mul] at hb
    exact Nat.le_of_add_le_add_right hb
  have upper := card_le_mul_card_image (extensions E V s) ((i+1)^2) (size_fibre hE hs)
  exact Nat.le_of_mul_le_mul_left (lower.trans upper) (by positivity)

omit [DecidableEq α] in
theorem collision {l : ℕ} (hsize : V.card < P.card ^ l)
    {s : Finset (State α)} (hs : ∀ u ∈ s, Valid V l u) (hle : P.card ^ l ≤ s.card) :
    ∃ u ∈ s, ∃ v ∈ s, u.1 = v.1 ∧ u.2.1 * v.2.2 ≠ v.2.1 * u.2.2 := by
  obtain ⟨u,hu,v,hv,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f := Prod.fst) (hsize.trans_le hle) (fun z hz => (hs z hz).vertex)
  refine ⟨u,hu,v,hv,he,?_⟩
  intro eq
  have h1 := (hs u hu).coprime
  have h2 := (hs v hv).coprime
  have ha : u.2.1 = v.2.1 := Nat.dvd_antisymm
    (h1.dvd_of_dvd_mul_right (eq ▸ dvd_mul_right u.2.1 v.2.2))
    (h2.dvd_of_dvd_mul_right (eq.symm ▸ dvd_mul_right v.2.1 u.2.2))
  rw [ha] at eq
  have hb := Nat.eq_of_mul_eq_mul_left (hs v hv).left_pos eq
  exact hne (Prod.ext he (Prod.ext ha hb.symm))

end ArrayChowla.Lift
end

-- Chowla.Lift.Walk
/-! # Unequal-product loops and rational approximations at every vertex -/

noncomputable section

namespace ArrayChowla.Lift

open Finset

variable {α : Type*} {d i l : ℕ} {M ε : ℝ} {φ : α → ℝ}
  {E : Edges α} {P : Finset ℕ} {V : Finset α} {x : α}

/-- Congruences along the retained edge set. Real representatives of all
frequencies may be chosen independently. -/
def Phase (E : Edges α) (φ : α → ℝ) (d : ℕ) (ε : ℝ) : Prop :=
  ∀ ⦃x y : α⦄ ⦃p q : ℕ⦄, (p,q) ∈ E x y →
    Near ((q : ℝ)^d * φ x - (p : ℝ)^d * φ y) ε

/-- Product bounds and the accumulated congruence of one path. -/
structure Record (V : Finset α) (φ : α → ℝ) (d : ℕ) (ε M : ℝ)
    (x : α) (i : ℕ) (u : State α) : Prop extends Valid V i u where
  first : (u.2.1 : ℝ)^d ≤ M^i
  second : (u.2.2 : ℝ)^d ≤ M^i
  phase : Near ((u.2.2 : ℝ)^d * φ x - (u.2.1 : ℝ)^d * φ u.1) (i * M^i * ε)

theorem record_initial (hx : x ∈ V) : Record V φ d ε M x 0 (x,1,1) := by
  refine ⟨valid_initial hx, ?_, ?_, Near.of_abs ?_⟩ <;> simp

section Finite
variable [DecidableEq α]

theorem record_advance (hE : Labelling E P) (hφ : Phase E φ d ε)
    (hε : 0 ≤ ε) (hM : 1 ≤ M) (hp : ∀ p ∈ P, (p : ℝ)^d ≤ M)
    {u z : State α} (hu : Record V φ d ε M x i u) (hz : z ∈ fresh E V u) :
    Record V φ d ε M x (i+1) (advance u z) := by
  obtain ⟨y,p,q⟩ := z
  have he := (mem_fresh.mp hz).2.1
  obtain ⟨hp',hq'⟩ := hE.labels he
  have h1 := hp p hp'
  have h2 := hp q hq'
  have hM0 : 0 ≤ M := by linarith
  refine ⟨valid_advance hE hu.toValid hz, ?_, ?_, ?_⟩
  · dsimp [advance]
    rw [Nat.cast_mul, mul_pow, pow_succ]
    exact mul_le_mul hu.first h1 (by positivity) (by positivity)
  · dsimp [advance]
    rw [Nat.cast_mul, mul_pow, pow_succ]
    exact mul_le_mul hu.second h2 (by positivity) (by positivity)
  · have h := (hu.phase.pow_mul q d).add ((hφ he).pow_mul u.2.1 d)
    dsimp [advance]
    rw [Nat.cast_mul, Nat.cast_mul, mul_pow, mul_pow]
    refine Near.mono ?_ ?_ (ε := (q : ℝ)^d * (i * M^i * ε) + (u.2.1 : ℝ)^d * ε)
    · convert h using 1
      ring
    · rw [Nat.cast_add, Nat.cast_one, pow_succ]
      calc
        _ ≤ M * (i * M^i * ε) + M^i * (M * ε) := by
          exact add_le_add (mul_le_mul_of_nonneg_right h2 (by positivity))
            (mul_le_mul hu.first (le_mul_of_one_le_left hε hM) hε (by positivity))
        _ = _ := by ring

theorem many_records (hE : Labelling E P) (hφ : Phase E φ d ε)
    (hε : 0 ≤ ε) (hM : 1 ≤ M) (hp : ∀ p ∈ P, (p : ℝ)^d ≤ M)
    (hdeg : ∀ y ∈ V, capacity l P.card ≤ (row E V y).card) (hx : x ∈ V)
    (hi : i ≤ l) : ∃ s : Finset (State α), P.card^i ≤ s.card ∧
      ∀ u ∈ s, Record V φ d ε M x i u := by
  induction i with
  | zero =>
    refine ⟨{(x,1,1)}, by simp, ?_⟩
    simp only [mem_singleton, forall_eq]
    exact record_initial hx
  | succ i ih =>
    obtain ⟨s,hsize,hs⟩ := ih (by omega)
    refine ⟨(extensions E V s).image endState, ?_, ?_⟩
    · rw [pow_succ]
      exact (Nat.mul_le_mul_right _ hsize).trans
        (grow hE hdeg (fun u hu => (hs u hu).toValid) (by omega))
    · intro z hz
      obtain ⟨⟨u,t⟩,h,rfl⟩ := mem_image.mp hz
      exact record_advance hE hφ hε hM hp (hs u (mem_sigma.mp h).1) (mem_sigma.mp h).2

end Finite

theorem approx_diff {a b : ℕ} {x C : ℝ} (hab : a ≠ b)
    (ha : (a : ℝ) ≤ C) (hb : (b : ℝ) ≤ C)
    (h : Near (((a : ℝ) - b) * x) ε) :
    ∃ r : ℚ, (r.den : ℝ) ≤ C ∧ |x - r| ≤ ε := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have h' : Near (((b-a : ℕ) : ℝ) * x) ε := by
      rw [Nat.cast_sub hlt.le]
      convert h.neg using 1
      ring
    obtain ⟨r,hr,hx⟩ := h'.approx (Nat.sub_pos_of_lt hlt)
    exact ⟨r, (Nat.cast_le.mpr (hr.trans (Nat.sub_le _ _))).trans hb, hx⟩
  · rw [← Nat.cast_sub hgt.le] at h
    obtain ⟨r,hr,hx⟩ := h.approx (Nat.sub_pos_of_lt hgt)
    exact ⟨r, (Nat.cast_le.mpr (hr.trans (Nat.sub_le _ _))).trans ha, hx⟩

theorem close_loop (hd : 0 < d) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    {u v : State α} (hu : Record V φ d ε M x l u) (hv : Record V φ d ε M x l v)
    (he : u.1 = v.1) (hne : u.2.1 * v.2.2 ≠ v.2.1 * u.2.2) :
    ∃ r : ℚ, (r.den : ℝ) ≤ (M^l)^2 ∧
      |φ x - r| ≤ 2 * l * (M^l)^2 * ε := by
  have hne' : (u.2.1 * v.2.2)^d ≠ (v.2.1 * u.2.2)^d :=
    fun h => hne ((pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) hd.ne').mp h)
  apply approx_diff hne'
  · rw [Nat.cast_pow, Nat.cast_mul, mul_pow, sq]
    exact mul_le_mul hu.first hv.second (by positivity) (by positivity)
  · rw [Nat.cast_pow, Nat.cast_mul, mul_pow, sq]
    exact mul_le_mul hv.first hu.second (by positivity) (by positivity)
  · have h := (hv.phase.pow_mul u.2.1 d).sub (hu.phase.pow_mul v.2.1 d)
    rw [he] at h
    have hle : (u.2.1 : ℝ)^d * (l * M^l * ε) + (v.2.1 : ℝ)^d * (l * M^l * ε)
        ≤ 2 * l * (M^l)^2 * ε := by
      calc
        _ ≤ M^l * (l * M^l * ε) + M^l * (l * M^l * ε) :=
          (add_le_add) (mul_le_mul_of_nonneg_right hu.first (by positivity))
            (mul_le_mul_of_nonneg_right hv.first (by positivity))
        _ = _ := by ring
    convert h.mono hle using 1
    push_cast
    ring

/-- The unequal-product loop estimate. Counting states loses at most (i+1)^2
per step, without explicitly enumerating the (i!)^2 orderings of a pair of
products. -/
theorem rational_of_walks [DecidableEq α]
    (hE : Labelling E P) (hφ : Phase E φ d ε)
    (hd : 0 < d) (hε : 0 ≤ ε) (hM : 1 ≤ M) (hp : ∀ p ∈ P, (p : ℝ)^d ≤ M)
    (hdeg : ∀ y ∈ V, capacity l P.card ≤ (row E V y).card) (hsize : V.card < P.card^l)
    (hx : x ∈ V) :
    ∃ r : ℚ, (r.den : ℝ) ≤ (M^l)^2 ∧
      |φ x - r| ≤ 2 * l * (M^l)^2 * ε := by
  obtain ⟨s,hn,hs⟩ := many_records hE hφ hε hM hp hdeg hx le_rfl
  obtain ⟨u,hu,v,hv,he,hne⟩ := collision hsize (fun z hz => (hs z hz).toValid) hn
  exact close_loop hd hε (by linarith) (hs _ hu) (hs _ hv) he hne

end ArrayChowla.Lift
end

-- Chowla.Lift.Split
/-! # Exact and real edge relations on the last lift -/

noncomputable section

namespace ArrayChowla.Lift

open Finset

variable {α : Type*} {d l : ℕ} {M ε R : ℝ} {φ ρ : α → ℝ}
  {E : Edges α} {P : Finset ℕ} {V : Finset α} {a : α → ℚ}

/-- A rational solution of all the edge equations. -/
def ExactEdges (E : Edges α) (V : Finset α) (a : α → ℚ) (d : ℕ) : Prop :=
  ∀ ⦃x y : α⦄, x ∈ V → y ∈ V → ∀ ⦃p q : ℕ⦄, (p,q) ∈ E x y →
    Near ((q : ℝ)^d * (a x : ℝ) - (p : ℝ)^d * (a y : ℝ)) 0

/-- The real error left after removing the rational solution. -/
def RealEdges (E : Edges α) (V : Finset α) (ρ : α → ℝ) (d : ℕ) (ε : ℝ) : Prop :=
  ∀ ⦃x y : α⦄, x ∈ V → y ∈ V → ∀ ⦃p q : ℕ⦄, (p,q) ∈ E x y →
    |(q : ℝ)^d * ρ x - (p : ℝ)^d * ρ y| ≤ ε

theorem split_edges (hE : Labelling E P) (hφ : Phase E φ d ε)
    (hε : 0 ≤ ε) (hM : 0 ≤ M) (hp : ∀ p ∈ P, (p : ℝ)^d ≤ M)
    (ha : ∀ x ∈ V, ((a x).den : ℝ) ≤ R ∧ |φ x - (a x : ℝ)| ≤ 2 * l * R * ε)
    (hsmall : R^2 * (ε + 2 * M * (2 * l * R * ε)) < 1) :
    ExactEdges E V a d ∧ RealEdges E V (fun x => φ x - a x) d ε := by
  have both : ∀ ⦃x y : α⦄, x ∈ V → y ∈ V → ∀ ⦃p q : ℕ⦄, (p,q) ∈ E x y →
      Near ((q : ℝ)^d * (a x : ℝ) - (p : ℝ)^d * (a y : ℝ)) 0 ∧
      |(q : ℝ)^d * (φ x - a x) - (p : ℝ)^d * (φ y - a y)| ≤ ε := by
    intro x y hx hy p q he
    have hx' := ha _ hx
    have hy' := ha _ hy
    have hR := (Nat.cast_nonneg _).trans hx'.1
    obtain ⟨hp',hq'⟩ := hE.labels he
    have hφ' := hφ he
    rw [← Nat.cast_pow, ← Nat.cast_pow] at hφ' ⊢
    apply Near.split (D := 2 * M * (2 * l * R * ε)) hφ'
    · rw [Nat.cast_pow, Nat.cast_pow, two_mul, add_mul]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q : ℝ)^d),
        abs_of_nonneg (by positivity : 0 ≤ (p : ℝ)^d)]
      exact add_le_add (mul_le_mul (hp _ hq') hx'.2 (abs_nonneg _) hM)
        (mul_le_mul (hp _ hp') hy'.2 (abs_nonneg _) hM)
    · refine lt_of_le_of_lt ?_ hsmall
      rw [sq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hx'.1 hy'.1 (by positivity) hR) (by positivity)
  exact ⟨fun _ _ hx hy _ _ he => (both hx hy he).1, fun _ _ hx hy _ _ he => (both hx hy he).2⟩

/-- At a sufficiently high lift, the closed walks give a rational solution on
every retained vertex and the real residual has the original sharp error. -/
theorem decompose [DecidableEq α]
    (hE : Labelling E P) (hφ : Phase E φ d ε)
    (hd : 0 < d) (hε : 0 ≤ ε) (hM : 1 ≤ M) (hp : ∀ p ∈ P, (p : ℝ)^d ≤ M)
    (hdeg : ∀ y ∈ V, capacity l P.card ≤ (row E V y).card) (hsize : V.card < P.card^l)
    (hR : (M^l)^2 ≤ R) (hsmall : R^2 * (ε + 2 * M * (2 * l * R * ε)) < 1) :
    ∃ (a : α → ℚ) (ρ : α → ℝ), (∀ x, φ x = (a x : ℝ) + ρ x) ∧
      (∀ x ∈ V, ((a x).den : ℝ) ≤ R) ∧ ExactEdges E V a d ∧ RealEdges E V ρ d ε := by
  have h : ∀ x, ∃ r : ℚ, x ∈ V → (r.den : ℝ) ≤ R ∧ |φ x - r| ≤ 2 * l * R * ε := by
    intro x
    by_cases hx : x ∈ V
    · obtain ⟨r,hr,hx'⟩ := rational_of_walks hE hφ hd hε hM hp hdeg hsize hx
      exact ⟨r,fun _ => ⟨hr.trans hR,hx'.trans (by gcongr)⟩⟩
    · exact ⟨0,fun h' => (hx h').elim⟩
  choose a ha using h
  exact ⟨a, fun x => φ x - a x, fun x => by ring, fun x hx => (ha x hx).1,
    split_edges hE hφ hε (zero_le_one.trans hM) hp ha hsmall⟩

theorem ExactEdges.transfer (h : ExactEdges E V a d)
    {x y : α} (hx : x ∈ V) (hy : y ∈ V) {p q : ℕ} (he : (p,q) ∈ E x y)
    (hq : q.Coprime (a x).den) : (a x).den ∣ (a y).den := by
  have hh := h hx hy he
  rw [← Nat.cast_pow, ← Nat.cast_pow] at hh
  exact Near.den_dvd hh (hq.pow_left _)

theorem ExactEdges.edge_congr (h : ExactEdges E V a d)
    {x y : α} (hx : x ∈ V) (hy : y ∈ V) {p q : ℕ} (he : (p,q) ∈ E x y)
    {b : ℕ} (ha : (a x).den = b) (hb : (a y).den = b) :
    ((a y).num : ZMod b) * (p : ZMod b)^d = (a x).num * (q : ZMod b)^d := by
  have hh := h hx hy he
  rw [← Nat.cast_pow, ← Nat.cast_pow] at hh
  simpa only [Nat.cast_pow] using Near.numerator_eq ha hb hh

end ArrayChowla.Lift
end

-- Chowla.Lift.Transport
/-! # Transport of real residuals to a common center -/

noncomputable section

namespace ArrayChowla.Lift

noncomputable section

variable {α : Type*} {d : ℕ} {Y Q D ε : ℝ} {X ρ : α → ℝ}
  {E : Edges α} {P : Finset ℕ} {V U : Finset α}

/-- Geometric conditions on the vertices and the labelled edges. -/
structure Positions (E : Edges α) (X : α → ℝ) (P : Finset ℕ) (Y Q : ℝ) : Prop where
  hY : 1 ≤ Y
  hQ : 1 ≤ Q
  scale : ∀ x, Y ≤ X x ∧ X x ≤ 2 * Y
  sep : ∀ x y, x ≠ y → 1 ≤ |X x - X y|
  primes : ∀ p ∈ P, Nat.Prime p
  band : ∀ p ∈ P, Q ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Q
  labels : ∀ ⦃x y p q⦄, (p,q) ∈ E x y → p ∈ P ∧ q ∈ P
  loc : ∀ ⦃x y p q⦄, (p,q) ∈ E x y → |p * X x - q * X y| ≤ Q / 10

theorem Positions.labelling (h : Positions E X P Y Q) : Labelling E P :=
  Labelling.of_location h.primes (zero_lt_one.trans_le h.hQ) (fun p hp => (h.band p hp).1)
    h.sep (fun he => h.labels he) (fun he => h.loc he)

theorem Positions.ypos (h : Positions E X P Y Q) : 0 < Y := zero_lt_one.trans_le h.hY
theorem Positions.qpos (h : Positions E X P Y Q) : 0 < Q := zero_lt_one.trans_le h.hQ

theorem Positions.xpos (h : Positions E X P Y Q) (x : α) : 0 < X x :=
  h.ypos.trans_le (h.scale x).1

def cost (d : ℕ) : ℝ := 2^d * (d + (1 : ℝ))

theorem cost_pos (d : ℕ) : 1 ≤ cost d := by
  unfold cost
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    (by linarith [Nat.cast_nonneg (α := ℝ) d])

theorem pow_le_cost (d : ℕ) : (2 : ℝ)^d ≤ cost d := by
  unfold cost
  exact le_mul_of_one_le_right (by positivity)
    (by linarith [Nat.cast_nonneg (α := ℝ) d])

def weight (X ρ : α → ℝ) (Y : ℝ) (d : ℕ) (x : α) : ℝ := (X x / Y)^d * ρ x

def radius (d : ℕ) (Y D u : ℝ) (i : ℕ) : ℝ := (2 * cost d)^i * (D + |u| / Y)

theorem radius_nonneg (hY : 0 < Y) (hD : 0 ≤ D) (d : ℕ) (u : ℝ) (i : ℕ) :
    0 ≤ radius d Y D u i := by unfold radius cost; positivity

theorem radius_mono (hY : 0 < Y) (hD : 0 ≤ D) (d : ℕ) (u : ℝ)
    {i j : ℕ} (hij : i ≤ j) : radius d Y D u i ≤ radius d Y D u j := by
  unfold radius
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact pow_le_pow_right₀ (by linarith [cost_pos d]) hij

theorem Positions.ratio (h : Positions E X P Y Q) {x y : α} {p q : ℕ} (he : (p,q) ∈ E x y) :
    0 ≤ (q * X y) / (p * X x) ∧ |(q * X y) / (p * X x) - 1| ≤ 1 / Y := by
  have h1 := h.xpos x
  have h2 := h.xpos y
  have hQ := h.qpos
  have hY := h.ypos
  have hp := (h.band p (h.labels he).1).1
  have hp0 := hQ.trans_le hp
  refine ⟨by positivity,?_⟩
  rw [div_sub_one (by positivity : (p : ℝ) * X x ≠ 0), abs_div,
    abs_of_pos (by positivity : (0:ℝ) < p * X x), abs_sub_comm]
  rw [div_le_div_iff₀ (by positivity) hY, one_mul]
  exact mul_le_mul ((h.loc he).trans (by linarith)) (h.scale x).1 hY.le hp0.le

theorem ratio_power {r : ℝ} (hY : 1 ≤ Y) (hr0 : 0 ≤ r) (hr : |r - 1| ≤ 1/Y) (d : ℕ) :
    r^d ≤ cost d ∧ |r^d - 1| ≤ cost d / Y := by
  have hy := zero_lt_one.trans_le hY
  have hr2 : r ≤ 2 := by
    linarith [(abs_le.mp hr).2, one_div_le_one_div_of_le zero_lt_one hY]
  refine ⟨(pow_le_pow_left₀ hr0 hr2 d).trans (pow_le_cost _),?_⟩
  have h1 := abs_pow_sub_pow_le r 1 d
  rw [one_pow, abs_of_nonneg hr0, abs_one] at h1
  calc
    _ ≤ _ := h1
    _ ≤ (1/Y) * d * (2:ℝ)^d := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right hr (by positivity)) _ (by positivity)
        (by positivity)
      exact (pow_le_pow_left₀ (by positivity) (max_le hr2 (by norm_num)) _).trans
        (pow_le_pow_right₀ (by norm_num) (Nat.sub_le d 1))
    _ ≤ cost d / Y := by
      rw [cost]
      field_simp
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) d]

/-- The first-order transport law, retaining the positive multiplier explicitly. -/
theorem Positions.edge_law (h : Positions E X P Y Q) (hρ : RealEdges E V ρ d ε)
    (hε : 0 ≤ ε) {x y : α} (hl : Link E V x y) :
    ∃ m : ℝ, 0 ≤ m ∧ m ≤ cost d ∧ |m - 1| ≤ cost d / Y ∧
      |weight X ρ Y d y - m * weight X ρ Y d x| ≤ cost d * (ε / Q^d) := by
  obtain ⟨hx,hy,⟨p,q⟩,he⟩ := hl
  have hp := (h.band _ (h.labels he).1).1
  have hp0 := h.qpos.trans_le hp
  have hQ := h.qpos
  have hY := h.ypos
  have hx0 := h.xpos x
  have hy0 := h.xpos y
  have ⟨hr0,hr⟩ := h.ratio he
  have ⟨hm1,hm2⟩ := ratio_power h.hY hr0 hr d
  refine ⟨_, pow_nonneg hr0 d, hm1, hm2, ?_⟩
  have eq : weight X ρ Y d y - ((q * X y) / (p * X x))^d * weight X ρ Y d x =
      (X y / Y)^d * ((p : ℝ)^d * ρ y - (q : ℝ)^d * ρ x) / (p : ℝ)^d := by
    unfold weight
    rw [div_pow, div_pow, div_pow, mul_pow, mul_pow]
    field_simp
  rw [eq, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (X y / Y)^d),
    abs_of_nonneg (by positivity : 0 ≤ (p : ℝ)^d), abs_sub_comm, ← mul_div_assoc]
  apply div_le_div₀ (mul_nonneg (zero_le_one.trans (cost_pos d)) hε) _ (by positivity)
    (pow_le_pow_left₀ hQ.le hp _)
  refine mul_le_mul ?_ (hρ hx hy he) (abs_nonneg _) (zero_le_one.trans (cost_pos d))
  have h2 := (div_le_iff₀ hY).mpr (h.scale y).2
  exact (pow_le_pow_left₀ (by positivity) h2 d).trans (pow_le_cost _)

theorem Positions.propagates (h : Positions E X P Y Q) (hρ : RealEdges E V ρ d ε)
    (hε : 0 ≤ ε) (u : ℝ) :
    Propagates E V (weight X ρ Y d) u (radius d Y (ε / Q^d) u) := by
  intro x y hl s hs i hi
  obtain ⟨m,hm0,hm,hm1,herr⟩ := h.edge_law hρ hε hl
  have hY := h.ypos
  have hQ := h.qpos
  have hD : 0 ≤ ε / Q^d := by positivity
  have hcost := zero_le_one.trans (cost_pos d)
  have h1 := mul_le_mul_of_nonneg_left hi hm0
  have h2 : s * (weight X ρ Y d y - m * weight X ρ Y d x) ≤ cost d * (ε / Q^d) := by
    refine (le_abs_self _).trans ?_
    rwa [abs_mul, hs, one_mul]
  have h3 : s * ((m-1) * u) ≤ cost d * (|u| / Y) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, hs, one_mul, abs_mul, ← mul_div_assoc, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right hm1 (abs_nonneg _)
  have h4 := mul_le_mul_of_nonneg_right hm (radius_nonneg hY hD d u i)
  have hr := radius_mono hY hD d u (Nat.zero_le i)
  rw [radius, pow_zero, one_mul] at hr
  have h5 := mul_le_mul_of_nonneg_left hr hcost
  have hsuc : radius d Y (ε / Q^d) u (i+1) =
      2 * cost d * radius d Y (ε / Q^d) u i := by
    unfold radius
    rw [pow_succ']
    ring
  rw [hsuc]
  linarith only [h1,h2,h3,h4,h5]

end
end ArrayChowla.Lift
end

-- Chowla.Lift.Packing
/-! # Packing bounds for separated and reciprocal positions -/

noncomputable section

namespace ArrayChowla.Lift

open Finset
variable {α : Type*} {E : Edges α} {P : Finset ℕ}
  {Y Q B : ℝ} {X v : α → ℝ}

/-- At most 1+L separated points lie in an interval of diameter L. -/
theorem separated_count (S : Finset α) (X : α → ℝ)
    (hsep : ∀ x y, x ≠ y → 1 ≤ |X x - X y|) (hB : 0 ≤ B)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, |X x - X y| ≤ B) : (S.card : ℝ) ≤ B + 1 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp; linarith
  obtain ⟨x,hx,hmin⟩ := exists_min_image S X hs
  let index := fun y => ⌊X y - X x⌋₊
  have hin : Set.MapsTo index (S : Set α) (range (⌊B⌋₊ + 1) : Set ℕ) := by
    intro y hy
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono ((abs_le.mp (hdiam _ hy _ hx)).2)))
  have inj : Set.InjOn index (S : Set α) := by
    intro y hy z hz hidx
    by_contra hne
    have hy1 := Nat.floor_le (sub_nonneg.mpr (hmin y hy))
    have hz1 := Nat.floor_le (sub_nonneg.mpr (hmin z hz))
    have hy2 := Nat.lt_floor_add_one (X y - X x)
    have hz2 := Nat.lt_floor_add_one (X z - X x)
    dsimp [index] at hidx
    rw [hidx] at hy1 hy2
    exact (hsep y z hne).not_gt (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have h := card_le_card_of_injOn _ hin inj
  rw [card_range] at h
  exact (Nat.cast_le.mpr h).trans (by push_cast; linarith [Nat.floor_le hB])

theorem Positions.card_bound (h : Positions E X P Y Q) (S : Finset α) :
    (S.card : ℝ) ≤ 2 * Y := by
  apply (separated_count S X h.sep h.ypos.le _).trans (by linarith [h.hY])
  intro x _ y _
  rw [abs_sub_le_iff]
  constructor <;> linarith [(h.scale x).1,(h.scale x).2,(h.scale y).1,(h.scale y).2]

theorem Positions.unit_bound (h : Positions E X P Y Q) (S : Finset α) (z : ℝ) :
    ((S.filter fun x => z ≤ X x ∧ X x ≤ z + 1).card : ℝ) ≤ 2 := by
  rw [show (2:ℝ) = 1+1 by norm_num]
  apply separated_count _ X h.sep zero_le_one
  intro x hx y hy
  obtain ⟨_,h1,h2⟩ := mem_filter.mp hx
  obtain ⟨_,h3,h4⟩ := mem_filter.mp hy
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem Positions.inverse_dist (h : Positions E X P Y Q) (x y : α) :
    |X x - X y| ≤ 4 * |Y^2 / X x - Y^2 / X y| := by
  have hx := h.xpos x
  have hy := h.xpos y
  have hY := h.ypos
  have eq : Y^2 / X x - Y^2 / X y = Y^2 / (X x * X y) * (X y - X x) := by
    field_simp
  rw [eq, abs_mul, abs_of_pos (by positivity : 0 < Y^2/(X x*X y)),
    abs_sub_comm (X y), ← mul_assoc]
  apply le_mul_of_one_le_left (abs_nonneg _)
  rw [← mul_div_assoc, one_le_div (by positivity)]
  exact (mul_le_mul (h.scale x).2 (h.scale y).2 hy.le (by positivity)).trans
    (le_of_eq (by ring))

theorem Positions.inverse_unit_bound (h : Positions E X P Y Q)
    (S : Finset α) (hB : 0 ≤ B) (hv : ∀ x ∈ S, |v x - Y^2 / X x| ≤ B) (z : ℝ) :
    ((S.filter fun x => z ≤ v x ∧ v x ≤ z + 1).card : ℝ) ≤ 4 * (2 * B + 1) + 1 := by
  apply separated_count _ X h.sep (by positivity)
  intro x hx y hy
  obtain ⟨hx,h1,h2⟩ := mem_filter.mp hx
  obtain ⟨hy,h3,h4⟩ := mem_filter.mp hy
  apply (h.inverse_dist x y).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  obtain ⟨hx1,hx2⟩ := abs_sub_le_iff.mp (hv x hx)
  obtain ⟨hy1,hy2⟩ := abs_sub_le_iff.mp (hv y hy)
  rw [abs_sub_le_iff]
  constructor <;> linarith

end ArrayChowla.Lift
end
