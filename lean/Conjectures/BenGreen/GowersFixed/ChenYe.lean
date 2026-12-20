import Conjectures.BenGreen.GowersFixed.Jet
import Conjectures.BenGreen.GowersFixed.Subvar

-- SPDX-License-Identifier: Apache-2.0

/-! The change in a single elimination step has partition rank at most 2^k |A|. -/
noncomputable section
namespace BGFixed
open Finset Function Line
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s : Finset ι} {i : ι} {A : SystemEq ι K V}

variable {W : Type} [AddCommGroup W] [Module K W] {z : Finset ι} {f : (ι → V) → W}
  {a x : ι → V} {S : (A → K) →ₗ[K] V}

def nextMap (ha : Valid (insert i s) A) (hf : Slots K (insert i s ∪ z) f)
    (hd : Disjoint (insert i s) z) (a : ι → V) (S : (A → K) →ₗ[K] V) (x : ι → V) :
    V →ₗ[K] ((ι → V) → W) :=
  corrected s (constraint ha a x) (column (hf.pack_left hd) i a x) S

def proceed (ha : Valid (insert i s) A) (hf : Slots K (insert i s ∪ z) f)
    (hd : Disjoint (insert i s) z) (a : ι → V) (S : (A → K) →ₗ[K] V) (x : ι → V) : W :=
  nextMap ha hf hd a S x (x i) x

lemma single_cost (ha : Valid (insert i s) A) (hf : Slots K (insert i s ∪ z) f)
    (hd : Disjoint (insert i s) z) (hi : i ∉ s) (a : ι → V) (S : (A → K) →ₗ[K] V)
    (I : Finset ι) (hI : I ⊆ s) :
    Cost K (insert i s ∪ z) (fun x =>
      column (hf.pack_left hd) i a x I (S (loss (constraint ha a x) S (s \ I) (x i))) x)
      A.card := by
  have hn : i ∉ s \ I := fun h => hi (sdiff_subset h)
  have hl := (loss_slots (constraint ha a) S (constraint_slots ha a) hn).1
  let B : (ι → V) → (A → K) →ₗ[K] W := fun x =>
    (LinearMap.proj x).comp ((column (hf.pack_left hd) i a x I).comp S)
  have his := hI.trans (subset_insert i s)
  have hb : ∀ v, Slots K (I ∪ z) (fun x => B x v) := by
    intro v
    refine (column_slots (hf.pack_left hd) i a I (S v)).diagonal ?_ (hd.mono_left his)
    intro x
    rw [column,dite_eq_left (mem_insert_self _ _),ite_eq_left (by rwa [erase_insert hi])]
    exact hf.pack_right _
  have hd' : Disjoint (insert i (s \ I)) (I ∪ z) := by
    rw [disjoint_union_right,disjoint_insert_left]
    exact ⟨⟨fun h => hi (hI h),sdiff_disjoint⟩,hd.mono_left (insert_subset_insert i sdiff_subset)⟩
  have hu : insert i (s \ I) ∪ (I ∪ z) = insert i s ∪ z := by
    rw [← union_assoc,insert_union,union_comm (s \ I),union_sdiff_of_subset hI]
  have hc := Cost.contract (insert_nonempty _ _) hd' hl hb
  rw [hu,Fintype.card_coe] at hc
  exact hc

lemma correction_cost (ha : Valid (insert i s) A) (hf : Slots K (insert i s ∪ z) f)
    (hd : Disjoint (insert i s) z) (hi : i ∉ s) (a : ι → V) (S : (A → K) →ₗ[K] V) :
    Cost K (insert i s ∪ z) (f - proceed ha hf hd a S) (2^s.card * A.card) := by
  let H := column (hf.pack_left hd) i a
  let F := fun I (x : ι → V) => H x I (S (loss (constraint ha a x) S (s \ I) (x i))) x
  have h := Cost.coord_sum s.powerset (F := F)
    (fun I hI => single_cost ha hf hd hi a S I (mem_powerset.mp hI))
  have he : f - proceed ha hf hd a S = fun x => ∑ I ∈ s.powerset, F I x := by
    funext x
    have hx := congrFun (corrected_sub s (constraint ha a x) (H x) S (x i)) x
    rw [Pi.sub_apply,Finset.sum_apply] at hx
    have hh : H x s (x i) x = f x := by
      rw [show H x s (x i) = pack z f x from column_last hi (hf.pack_left hd) a x]
      simp [pack,mix_diag]
    rw [hh] at hx
    exact hx
  rw [he]
  rwa [card_powerset] at h

end BGFixed

end

/-! Relating the corrected multilinear map to the sampled output fibers. -/
noncomputable section
namespace BGFixed
open Finset Function Line
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s : Finset ι} {i : ι} {A : SystemEq ι K V}

variable {W : Type} [AddCommGroup W] [Module K W] {z : Finset ι} {f : (ι → V) → W}
  {a x : ι → V} {S : (A → K) →ₗ[K] V}

lemma column_same {t : Finset ι} (ht : t.erase i ⊆ s) (hf : Slots K t f) {x y : ι → V}
    (h : ∀ j ∈ s, x j = y j) (a : ι → V) :
    column hf i a x = column hf i a y := by
  funext I
  by_cases hI : I ⊆ t.erase i
  · apply LinearMap.ext
    intro v
    exact (column_slots hf i a I v).same x y (fun j hj => h j (ht (hI hj)))
  · simp [column,hI]

lemma next_same (ha : Valid (insert i s) A) (hf : Slots K (insert i s ∪ z) f)
    (hd : Disjoint (insert i s) z) (hi : i ∉ s) {x y : ι → V}
    (h : ∀ j ∈ s, x j = y j) (a : ι → V) (S : (A → K) →ₗ[K] V) :
    nextMap ha hf hd a S x = nextMap ha hf hd a S y := by
  have he : constraint ha a x = constraint ha a y := by
    funext I
    ext v e
    have ht : e.val.1.erase i ⊆ s := by
      intro j hj
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      exact (mem_insert.mp ((ha _ e.property).2.1 hj)).resolve_left hne
    rw [constraint,constraint,LinearMap.pi_apply,LinearMap.pi_apply,
      column_same ht (ha _ e.property).2.2 h]
  unfold nextMap
  rw [he,column_same (by rw [erase_insert hi]) (hf.pack_left hd) h (i := i)]

lemma next_slots (ha : Valid (insert i s) A) (hf : Slots K (insert i s ∪ z) f)
    (hd : Disjoint (insert i s) z) (hi : i ∉ s) (a : ι → V) (S : (A → K) →ₗ[K] V)
    (x : ι → V) (v : V) : Slots K z (nextMap ha hf hd a S x v) := by
  rw [nextMap,corrected_apply,square]
  apply Slots.sum
  intro I hI
  have ht : I ⊆ (insert i s).erase i := by rw [erase_insert hi]; exact mem_powerset.mp hI
  rw [column,dite_eq_left (mem_insert_self _ _),ite_eq_left ht]
  exact hf.pack_right _

variable [Fintype ι] [Fintype V]

def sliceProb (z : Finset ι) (f : (ι → V) → W) (x : ι → V) :=
  prob (fun y => pack z f x y = 0)

lemma next_avg (ha : Valid (insert i s) A) (hf : Slots K (insert i s ∪ z) f)
    (hd : Disjoint (insert i s) z) (hi : i ∉ s) (a : ι → V) (S : (A → K) →ₗ[K] V)
    (x : ι → V) :
    sliceProb (insert i z) (proceed ha hf hd a S) x =
      𝔼 v, prob (fun y => nextMap ha hf hd a S x v y = 0) := by
  have h (y : ι → V) :
      pack (insert i z) (proceed ha hf hd a S) x y = nextMap ha hf hd a S x (y i) y := by
    have hs : ∀ j ∈ s, mix (insert i z) x y j = x j := by
      intro j hj
      have hn : j ≠ i := fun h => hi (h ▸ hj)
      simp [mix,hn,disjoint_left.mp hd (mem_insert_of_mem hj)]
    rw [pack,proceed,next_same ha hf hd hi hs,
      show mix (insert i z) x y i = y i by simp [mix]]
    exact (next_slots ha hf hd hi a S x _).same _ _
      (fun j hj => by simp [mix,hj])
  have hn := disjoint_left.mp hd (mem_insert_self _ _)
  simp only [sliceProb,prob,h]
  rw [← avg_update (fun y => bit (nextMap ha hf hd a S x (y i) y = 0)) i,
    expect_comm]
  simp only [update_self,(next_slots ha hf hd hi a S x _).off hn]

end BGFixed

end

/-! One step removing a variable from the system of equations. -/
noncomputable section
namespace BGFixed
open Finset Function Line
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s : Finset ι} {i : ι} {A : SystemEq ι K V}

variable {W : Type} [AddCommGroup W] [Module K W] {z : Finset ι} {f : (ι → V) → W}
  {a x : ι → V} {S : (A → K) →ₗ[K] V}

open Module
variable [Fintype K] [Fintype V] [Fintype ι] {m b N : ℕ}

lemma step_bound (ha : Valid (insert i s) A) (hf : Slots K (insert i s ∪ z) f)
    (hd : Disjoint (insert i s) z) (hi : i ∉ s) (c : Code s)
    (hx : ∀ u : K, Away A i (path c a x u) ∧
      finrank K (LinearMap.range (localMap ha i (path c a x u))) ≤
      finrank K (LinearMap.range (localMap ha i a)))
    (hS : ∀ w ∈ LinearMap.range (localMap ha i a), localMap ha i a (S w) = w)
    (h : ∀ y, van A y → scaleF K b ≤ sliceProb z f y)
    (hm : 0 < m) (hn : c.wt s + m*(c.wt s+1) = N) {t : Fin N → K}
    (ht : Injective t) :
    scaleF K (c.wt s * finrank K (LinearMap.range (localMap ha i a)) / m + N*b) ≤
      sliceProb (insert i z) (proceed ha hf hd a S) x := by
  let L := constraint ha a x
  let H := column (hf.pack_left hd) i a x
  have he : L ∅ = localMap ha i a := constraint_zero _ _ _
  have hv (j) : sample c L t j = localMap ha i (path c a x (t j)) :=
    constraint_value ha c a x (t j)
  rw [next_avg ha hf hd hi,← he]
  refine line_avg (L := L) (H := H) (S := S) (z := z) (b := b) hm ht hn
    (fun j => by rw [hv,he]; exact (hx _).2) (by rw [he]; exact hS)
    (fun v I => jet L S I v) (jet_init L S)
    (fun v _ _ hI => jet_next L S hI v) (corrected_apply s L H S) ?_
  intro j v hj
  have hh : sample c H t j v = pack z f (update (path c a x (t j)) i v) :=
    output_value hi (hf.pack_left hd) _ _ _ _ _
  rw [hh]
  rw [hv] at hj
  exact ⟨hf.pack_right _,h _ ((local_iff ha i _ (hx _).1 v).mpr hj)⟩

def samples (k m : ℕ) := codeBound k + m*(codeBound k + 1)

lemma release (ha : Valid (insert i s) A) (hf : Slots K (insert i s ∪ z) f)
    (hd : Disjoint (insert i s) z) (hi : i ∉ s)
    (h : ∀ y, van A y → scaleF K b ≤ sliceProb z f y)
    (hm : 0 < m) (hq : samples s.card m ≤ Fintype.card K) :
    ∃ (B : SystemEq ι K V) (g : (ι → V) → W),
      Valid s B ∧ B.card ≤ A.card*2^s.card ∧ Slots K (s ∪ insert i z) g ∧
      Cost K (insert i s ∪ z) (f-g) (2^s.card * A.card) ∧
      ∀ x, van B x →
        scaleF K (codeBound s.card * A.card / m + samples s.card m * b) ≤
        sliceProb (insert i z) g x := by
  obtain ⟨a,B,hB,hcard,hx⟩ := anchor ha
  obtain ⟨S,hS⟩ := section_exists (localMap ha i a)
  have hc := correction_cost ha hf hd hi a S
  refine ⟨B,proceed ha hf hd a S,hB,hcard,?_,hc,?_⟩
  · have he : s ∪ insert i z = insert i s ∪ z := by rw [union_insert,insert_union]
    rw [he]
    have h' : Slots K (insert i s ∪ z) (f - (f - proceed ha hf hd a S)) :=
      hf.minus hc.slots
    rwa [sub_sub_cancel] at h'
  intro x hx'
  obtain ⟨c,hc⟩ := code_exists s
  let N := c.wt s + m*(c.wt s+1)
  have hn : N ≤ samples s.card m :=
    Nat.add_le_add hc (Nat.mul_le_mul_left _ (Nat.add_le_add_right hc _))
  obtain ⟨t⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin N) ≤ Fintype.card K from by simpa using hn.trans hq)
  refine le_trans ?_ (step_bound ha hf hd hi c (hx x hx' c) hS h hm rfl t.injective)
  rw [scale_le]
  refine Nat.add_le_add (Nat.div_le_div_right (Nat.mul_le_mul hc ?_))
    (Nat.mul_le_mul_right _ hn)
  exact (Submodule.finrank_le _).trans (by rw [finrank_pi,Fintype.card_coe])

end BGFixed

end

/-!
Eliminate all constrained slots. Choosing the number of coefficient
windows to match the future amplification clears the integer division
without rounding losses.
-/
noncomputable section
namespace BGFixed
open Finset Function Line
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s : Finset ι} {i : ι} {A : SystemEq ι K V}

variable {W : Type} [AddCommGroup W] [Module K W] {z : Finset ι} {f : (ι → V) → W}
  {a x : ι → V} {S : (A → K) →ₗ[K] V}

def amp (M : ℕ) : ℕ → ℕ
  | 0 => M
  | k+1 => amp M k * samples k (amp M k)

def peelCost : ℕ → ℕ
  | 0 => 0
  | k+1 => 2^k + peelCost k * 2^k + codeBound k

lemma amp_le {M : ℕ} (hM : 0 < M) (k : ℕ) :
    M ≤ amp M k ∧ amp M k ≤ amp M (k+1) ∧ samples k (amp M k) ≤ amp M (k+1) := by
  induction k with
  | zero =>
    simp only [amp,samples]
    have he : codeBound 0 = 0 := by simp [codeBound]
    rw [he,zero_add,zero_add,mul_one]
    exact ⟨le_rfl,Nat.le_mul_of_pos_right _ hM,Nat.le_mul_of_pos_right _ hM⟩
  | succ k ih =>
    have h := ih.1.trans ih.2.1
    have hp := hM.trans_le h
    refine ⟨h,?_,?_⟩
    · conv_rhs => rw [amp]
      exact Nat.le_mul_of_pos_right _ (by unfold samples; positivity)
    · conv_rhs => rw [amp]
      exact Nat.le_mul_of_pos_left _ hp

variable [Fintype K] [Fintype V] [Fintype ι] {M b : ℕ}

lemma peel (ha : Valid s A) (hf : Slots K (s ∪ z) f) (hd : Disjoint s z)
    (h : ∀ y, van A y → scaleF K b ≤ sliceProb z f y)
    (hM : 0 < M) (hq : amp M s.card ≤ Fintype.card K) :
    ∃ (g : (ι → V) → W) (r : ℕ), Slots K (s ∪ z) g ∧
      Cost K (s ∪ z) (f-g) (peelCost s.card * A.card) ∧
      M*r ≤ peelCost s.card * A.card + amp M s.card * b ∧
      scaleF K r ≤ prob (fun y => g y = 0) := by
  induction s using Finset.induction_on generalizing A f z b with
  | empty =>
    rw [empty_union] at hf
    refine ⟨f,b,by rwa [empty_union],?_,by simp [amp,peelCost],?_⟩
    · rw [sub_self,card_empty,peelCost,zero_mul]
      exact Cost.zero _
    · refine (h _ ha.zero).trans (prob_mono fun y hy => ?_)
      exact (hf.same y (mix z 0 y) (fun j hj => by simp [mix,hj])).trans hy
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at hq ⊢
    obtain ⟨hl,hl',hs⟩ := amp_le hM s.card
    obtain ⟨B,g,hB,hc,hg,hfg,hg'⟩ := release ha hf hd hi h (hM.trans_le hl) (hs.trans hq)
    have hd' : Disjoint s (insert i z) := by
      rw [disjoint_insert_right]
      exact ⟨hi,hd.mono_left (subset_insert _ _)⟩
    obtain ⟨u,r,hu,hgu,hr,hu'⟩ := ih hB hg hd' hg' (hl'.trans hq)
    have he : s ∪ insert i z = insert i s ∪ z := by rw [union_insert,insert_union]
    rw [he] at hu hgu
    refine ⟨u,r,hu,?_,?_,hu'⟩
    · have hx : f - u = (f-g) + (g-u) := by abel
      rw [hx]
      refine (hfg.add hgu).mono ?_
      refine (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _).trans ?_
      rw [peelCost]
      exact le_trans (le_of_eq (show
        2^s.card * A.card + peelCost s.card * (A.card * 2^s.card) =
          (2^s.card + peelCost s.card * 2^s.card) * A.card by ring))
        (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    · refine hr.trans ?_
      rw [mul_add]
      refine (Nat.add_le_add (Nat.mul_le_mul_left _ hc)
        (Nat.add_le_add_right (Nat.mul_div_le _ _) _)).trans ?_
      rw [peelCost,amp,add_mul,add_mul]
      nlinarith only [Nat.zero_le (2^s.card * A.card)]

end BGFixed

end

/-!
Linear comparison of the rank of the zero set and partition rank over
large fields. The peeling argument is inspired by Chen and Ye,
arXiv:2611.30721. It uses interpolation of polynomial kernel vectors in
place of a rational projection.
-/
noncomputable section
namespace BGFixed
open Finset Function
open scoped BigOperators Classical

variable {ι K V W U : Type} [DecidableEq ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U] {s t : Finset ι}

variable [Fintype K] [Fintype V] [Fintype ι] [Fintype W] {r : ℕ} {f : (ι → V) → W}

lemma one_prob {X : Type} [Fintype X] [Nonempty X] {P : X → Prop}
    (h : 1 ≤ prob P) : ∀ x, P x := by
  intro x
  by_contra hn
  have hp : 0 < prob (fun x => ¬P x) :=
    expect_pos' (fun _ _ => bit_nn _) ⟨x,mem_univ _,by simp [hn]⟩
  rw [prob_not] at hp
  exact (sub_nonpos.mpr h).not_gt hp

def largeCost (k : ℕ) := 2 * (peelCost k * varietyCost k + 1)
def threshold (k : ℕ) := amp (largeCost k) k

lemma largeCost_pos (k : ℕ) : 0 < largeCost k := by unfold largeCost; positivity

lemma halve (hf : Slots K s f) (hr : 0 < r)
    (hp : scaleF K r ≤ prob (fun x => f x = 0)) (hq : threshold s.card ≤ Fintype.card K) :
    ∃ (g : (ι → V) → W) (b : ℕ), Slots K s g ∧
      Cost K s (f-g) (peelCost s.card * varietyCost s.card * r) ∧
      2*b ≤ r ∧ scaleF K b ≤ prob (fun x => g x = 0) := by
  obtain ⟨A,ha,hc,h⟩ := subvariety ι K V W s.card s rfl f hf r hr hp
  have hu : Slots K (s ∪ ∅) f := by rwa [union_empty]
  have hz (x) (hx : van A x) : scaleF K 0 ≤ sliceProb ∅ f x := by
    simp [scaleF,sliceProb,prob,pack,h _ hx]
  obtain ⟨g,b,hg,hfg,hb,hbg⟩ := peel ha hu (by simp) hz (largeCost_pos s.card) hq
  rw [union_empty] at hg hfg
  rw [mul_zero,add_zero] at hb
  have hc' : peelCost s.card * A.card ≤ peelCost s.card * varietyCost s.card * r :=
    (Nat.mul_le_mul_left _ hc).trans_eq (mul_assoc _ _ _).symm
  refine ⟨g,b,hg,hfg.mono hc',?_,hbg⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < peelCost s.card * varietyCost s.card + 1 by omega)
  rw [← mul_assoc,mul_comm _ 2]
  exact (hb.trans hc').trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem large_field (hf : Slots K s f) (hp : scaleF K r ≤ prob (fun x => f x = 0))
    (hq : threshold s.card ≤ Fintype.card K) : Cost K s f (largeCost s.card * r) := by
  induction r using Nat.strong_induction_on generalizing f with
  | ind r ih =>
    by_cases hr : r = 0
    · subst r
      rw [scaleF,pow_zero,inv_one] at hp
      have he : f = 0 := funext (one_prob hp)
      rw [he,mul_zero]
      exact Cost.zero _
    obtain ⟨g,b,hg,hfg,hb,hbg⟩ := halve hf (Nat.pos_of_ne_zero hr) hp hq
    refine (hfg.bridge (ih b (by omega) hg hbg)).mono ?_
    unfold largeCost
    nlinarith only [Nat.mul_le_mul_left (peelCost s.card * varietyCost s.card + 1) hb,
      Nat.zero_le r]

end BGFixed

end

/-! Linear changes of variables and simultaneous zeros of families. -/
noncomputable section
namespace BGFixed
open Finset Function
open scoped BigOperators Classical

variable {ι K V W U : Type} [DecidableEq ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U] {s t : Finset ι}

lemma avg_surj [Fintype V] [Fintype W] {L : V →+ W} (hL : Surjective L) (f : W → ℝ) :
    (𝔼 x, f (L x)) = 𝔼 y, f y := by
  have he (y : W) : (𝔼 x, f (L x)) = 𝔼 x, f (L x + y) := by
    obtain ⟨x,rfl⟩ := hL y
    exact (Fintype.expect_equiv (Equiv.addRight x) _ _ (fun _ => (congrArg f
      (map_add L _ x)).symm)).symm
  calc
    _ = 𝔼 y, 𝔼 x, f (L x + y) := by simp only [← he,Fintype.expect_const]
    _ = 𝔼 x, 𝔼 y, f (L x + y) := by rw [expect_comm]
    _ = _ := by
      have h (x : V) : (𝔼 y, f (L x + y)) = 𝔼 y, f y :=
        Fintype.expect_equiv (Equiv.addLeft (L x)) _ _ (fun _ => rfl)
      simp only [h,Fintype.expect_const]

lemma prob_surj [Fintype V] [Fintype W] {L : V →ₗ[K] W} (hL : Surjective L) (P : W → Prop) :
    prob (fun x => P (L x)) = prob P :=
  avg_surj (L := L.toAddMonoidHom) hL (fun x => bit (P x))

lemma Slots.pre {f : (ι → V) → W} (hf : Slots K s f) (L : ι → U →ₗ[K] V) :
    Slots K s (fun x : ι → U => f (fun i => L i (x i))) := by
  have he (x : ι → U) (i : ι) (u : U) :
      (fun j => L j (update x i u j)) = update (fun j => L j (x j)) i (L i u) := by
    funext j
    by_cases h : j = i <;> simp [h]
  constructor
  · intro x y h
    exact hf.same _ _ fun i hi => congrArg (L _) (h i hi)
  · intro x i hi a b
    rw [he,he,he,map_add,hf.add _ _ hi]
  · intro x i hi a b
    rw [he,he,map_smul,hf.smul _ _ hi]

variable [Fintype K] [Fintype V] [Fintype ι] {r : ℕ}

lemma family_zero {J : Type} (a : Finset J) {F : J → (ι → V) → W}
    (hf : ∀ i ∈ a, Slots K s (F i))
    (hp : ∀ i ∈ a, scaleF K r ≤ prob (fun y => F i y = 0)) :
    scaleF K (a.card*r) ≤ prob (fun y => ∀ i ∈ a, F i y = 0) := by
  induction a using Finset.induction_on with
  | empty => simp [scaleF,prob]
  | @insert i a hi ih =>
    have h := ih (fun j hj => hf j (mem_insert_of_mem hj))
      (fun j hj => hp j (mem_insert_of_mem hj))
    let G := fun y (j : a) => F j.val y
    have hg : Slots K s G := Slots.pi fun j => hf _ (mem_insert_of_mem j.property)
    have he (y) : (∀ j ∈ a, F j y = 0) ↔ G y = 0 :=
      ⟨fun hy => funext fun j => hy j j.property,fun hy j hj => congrFun hy ⟨j,hj⟩⟩
    rw [card_insert_of_notMem hi,add_mul,one_mul,Nat.add_comm,scale_add]
    simp only [forall_mem_insert,he] at h ⊢
    exact (mul_le_mul (hp i (mem_insert_self _ _)) h (scale_pos _ _).le (prob_nn _)).trans
      (correlate_zero (hf i (mem_insert_self _ _)) hg)

end BGFixed

end

/-! Extending a multilinear map in a choice of bases. -/
noncomputable section
namespace BGFixed
open Finset Function Module
open scoped Classical BigOperators

variable {ι K E V W I J : Type} [DecidableEq ι] [Field K] [Field E] [Algebra K E]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [Fintype I] [Fintype J] {s : Finset ι} {f : (ι → V) → W}

def liftVec (E : Type) [Field E] [Algebra K E] (b : Basis I K V) : V →ₗ[K] (I → E) :=
  LinearMap.pi fun i => (Algebra.linearMap K E).comp (b.coord i)

omit [Fintype I] in
lemma liftVec_apply (b : Basis I K V) (v : V) (i : I) :
    liftVec E b v i = algebraMap K E (b.repr v i) := rfl

lemma liftVec_inj (E : Type) [Field E] [Algebra K E] (b : Basis I K V) :
    Injective (liftVec E b) := by
  intro v w h
  refine b.equivFun.injective (funext fun i => ?_)
  exact (algebraMap K E).injective (congrFun h i)

lemma basis_spans (b : Basis I K V) (e : Basis J K E) (y : I → E) :
    ∃ v : J → V, (∑ j, e j • liftVec E b (v j)) = y := by
  refine ⟨fun j => b.equivFun.symm (fun i => e.repr (y i) j),?_⟩
  funext i
  rw [Finset.sum_apply,← e.sum_repr (y i)] -- compare using the basis coordinates
  conv_lhs => simp only [e.sum_repr]
  apply sum_congr rfl
  intro j _
  rw [Pi.smul_apply,liftVec_apply]
  have h : b.repr (b.equivFun.symm (fun i => e.repr (y i) j)) i = e.repr (y i) j :=
    congrFun (b.equivFun.apply_symm_apply _) i
  rw [h,smul_eq_mul,mul_comm,Algebra.smul_def]

lemma extend_slots {Y : Type} [AddCommGroup Y] [Module K Y] [Module E Y]
    [IsScalarTower K E Y] (b : Basis I K V) (L : W →ₗ[K] Y) (hf : Slots K s f) :
    ∃ F : (ι → I → E) → Y, Slots E s F ∧ ∀ x : ι → V,
      F (fun i => liftVec E b (x i)) = L (f x) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨fun _ => L (f 0),?_,fun x => congrArg L (hf.same _ _ (by simp))⟩
    constructor <;> intros <;> simp_all only [notMem_empty,false_implies]
  | @insert i s hi ih =>
    have h (j : I) := hf.cut i (b j)
    simp only [erase_insert hi] at h
    choose G hG hL using fun j => ih (h j)
    let F := fun j (x : ι → I → E) => (x i j) • G j x
    have hs (j) : Slots E (insert i s) (F j) := by
      have ha : Slots E {i} (fun x : ι → I → E => x i j) :=
        (Slots.index (V := I → E) E i).post (LinearMap.proj j : (I → E) →ₗ[E] E)
      simpa only [singleton_union] using Slots.times ha (hG j) (by simpa using hi)
    refine ⟨fun x => ∑ j, F j x,Slots.coord_sum (F := F) (fun j _ => hs j),?_⟩
    intro x
    have he := congrArg (L.comp (hf.lin (mem_insert_self i s) x)) (b.sum_repr (x i))
    simp only [map_sum,map_smul,LinearMap.comp_apply] at he
    simp only [F,liftVec_apply,hL,IsScalarTower.algebraMap_smul E]
    refine he.trans ?_
    change L (f (update x i (x i))) = _
    rw [update_eq_self]

end BGFixed

end

/-! Density after extension of the ground field. -/
noncomputable section
namespace BGFixed
open Finset Function Module
open scoped Classical BigOperators

variable {ι K E V W I J : Type} [DecidableEq ι] [Field K] [Field E] [Algebra K E]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [Fintype I] [Fintype J] {s : Finset ι} {f : (ι → V) → W}

lemma span_zero [Nonempty J] (hf : Slots K s f) (x : ι → J → V) (c : J → K)
    (h : ∀ a : ι → J, f (fun i => x i (a i)) = 0) :
    f (fun i => ∑ j, c j • x i j) = 0 := by
  let y := fun i => ∑ j, c j • x i j
  have aux (t : Finset ι) (ht : t ⊆ s) (a : ι → J) :
      f (mix t (fun i => x i (a i)) y) = 0 := by
    induction t using Finset.induction_on generalizing a with
    | empty => simpa only [mix_empty] using h a
    | @insert i t hi ih =>
      let v := mix t (fun i => x i (a i)) y
      rw [mix_insert]
      change hf.lin (ht (mem_insert_self i t)) v (∑ j, c j • x i j) = 0
      rw [map_sum]
      refine sum_eq_zero fun j _ => ?_
      have he : update v i (x i j) = mix t (fun k => x k (update a i j k)) y := by
        funext k
        by_cases hk : k = i <;> simp [v,mix,hk,hi]
      rw [map_smul]
      change c j • f (update v i (x i j)) = 0
      rw [he,ih ((subset_insert _ _).trans ht),smul_zero]
  obtain ⟨a⟩ := ‹Nonempty J›
  exact (hf.same y _ (fun i hi => by simp [mix,hi])).trans (aux s Subset.rfl (fun _ => a))

def spread (b : Basis I K V) (e : Basis J K E) :
    (J → V) →ₗ[K] (I → E) where
  toFun v := ∑ j, e j • liftVec E b (v j)
  map_add' := by intro v w; simp only [Pi.add_apply,map_add,smul_add,sum_add_distrib]
  map_smul' := by
    intro c v
    simp only [Pi.smul_apply,map_smul,RingHom.id_apply,smul_sum]
    exact sum_congr rfl fun j _ => smul_comm _ _ _

variable [Fintype ι] [Fintype K] [Fintype V] {r : ℕ}

lemma choices_zero (J : Type) [Fintype J] (hf : Slots K s f)
    (hp : scaleF K r ≤ prob (fun x => f x = 0)) :
    scaleF K (Fintype.card J ^ Fintype.card ι * r) ≤
      prob (fun y : ι → J → V => ∀ a : ι → J, f (fun i => y i (a i)) = 0) := by
  let F := fun (a : ι → J) (y : ι → J → V) => f (fun i => y i (a i))
  have h (a : ι → J) : scaleF K r ≤ prob (fun y => F a y = 0) := by
    let L := LinearMap.pi fun i : ι =>
      (LinearMap.proj (a i) : (J → V) →ₗ[K] V).comp
        (LinearMap.proj i : (ι → J → V) →ₗ[K] (J → V))
    have hm : Surjective L := fun y => ⟨fun i _ => y i,rfl⟩
    exact hp.trans_eq (prob_surj hm (fun x => f x = 0)).symm
  have hu := family_zero univ (F := F)
    (fun a _ => hf.pre fun i => (LinearMap.proj (a i) : (J → V) →ₗ[K] V)) (fun a _ => h a)
  simpa only [card_univ,Fintype.card_fun,mem_univ,forall_const,F] using hu

lemma extension_prob [DecidableEq I] [Fintype E] [Nonempty J] {Y : Type} [AddCommGroup Y] [Module E Y]
    (b : Basis I K V) (e : Basis J K E)
    {F : (ι → I → E) → Y} (hf : Slots K s f) (hF : Slots E s F)
    (he : ∀ x, f x = 0 → F (fun i => liftVec E b (x i)) = 0)
    (hp : scaleF K r ≤ prob (fun x => f x = 0)) :
    scaleF K (Fintype.card J ^ Fintype.card ι * r) ≤ prob (fun x => F x = 0) := by
  let L := LinearMap.pi fun i : ι =>
    (spread b e).comp (LinearMap.proj i : (ι → J → V) →ₗ[K] (J → V))
  have hL : Surjective L := by
    intro y
    choose x hx using fun i => basis_spans b e (y i)
    exact ⟨x,funext hx⟩
  rw [← prob_surj hL (fun x => F x = 0)]
  refine (choices_zero J hf hp).trans (prob_mono fun y hy => ?_)
  exact span_zero hF (fun i j => liftVec E b (y i j)) e (fun a => he _ (hy a))

end BGFixed

end

/-! Descent of product decompositions by at most the extension degree. -/
noncomputable section
namespace BGFixed
open Finset Function Module
open scoped Classical BigOperators

variable {ι K E V W I J : Type} [DecidableEq ι] [Field K] [Field E] [Algebra K E]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [Fintype I] [Fintype J] {s : Finset ι} {f : (ι → V) → W}

variable {X Y : Type} [AddCommGroup X] [Module K X] [Module E X] [IsScalarTower K E X]
  [AddCommGroup Y] [Module K Y] [Module E Y] [IsScalarTower K E Y]
  {t : Finset ι} {F : (ι → X) → Y} {r : ℕ}

lemma Slots.down (K : Type) [Field K] [Algebra K E] [Module K X] [Module K Y]
    [IsScalarTower K E X] [IsScalarTower K E Y] (hF : Slots E s F) : Slots K s F := by
  refine ⟨hF.same,hF.add,?_⟩
  intro x i hi a u
  rw [← IsScalarTower.algebraMap_smul E a u,hF.smul _ _ hi,IsScalarTower.algebraMap_smul]

lemma down_term {a : (ι → V) → E} {g : (ι → V) → Y}
    (L : Y →ₗ[K] W) (e : Basis J K E)
    (hs : s.Nonempty) (hd : Disjoint s t) (ha : Slots K s a) (hg : Slots K t g) :
    Cost K (s ∪ t) (fun x => L (a x • g x)) (Fintype.card J) := by
  let H : J → Y →ₗ[K] W := fun j =>
    L.comp ((LinearMap.lsmul E Y (e j)).restrictScalars K)
  let T := fun j x => (e.coord j) (a x) • H j (g x)
  have he : (fun x => L (a x • g x)) = (fun x => ∑ j, T j x) := by
    funext x
    have h := congrArg (fun u : E => L (u • g x)) (e.sum_repr (a x))
    simp only [sum_smul,map_sum,smul_assoc,map_smul] at h
    exact h.symm
  rw [he]
  have h := Cost.coord_sum univ (F := T) (fun j _ =>
    Cost.term hs hd (ha.post (e.coord j)) (hg.post (H j)))
  rwa [card_univ,mul_one] at h

lemma Cost.descend (hF : Cost E s F r) (D : V →ₗ[K] X) (L : Y →ₗ[K] W) (e : Basis J K E) :
    Cost K s (fun x => L (F (fun i => D (x i)))) (Fintype.card J * r) := by
  induction hF with
  | zero s =>
    simp only [Pi.zero_apply,map_zero,mul_zero]
    exact Cost.zero _
  | term hs hd ha hg =>
    rw [mul_one]
    exact down_term L e hs hd ((ha.down K).pre (fun _ => D))
      ((hg.down K).pre (fun _ => D))
  | add _ _ ih ih' =>
    simp only [mul_add,Pi.add_apply,map_add]
    exact ih.add ih'
  | mono _ h ih => exact ih.mono (Nat.mul_le_mul_left _ h)

end BGFixed

end

/-!
From dense vector zeros to linear partition rank. We only require a
constant uniform in the input and output dimensions, for each fixed
arity. The large-field estimate is applied in a finite extension and
the decomposition is descended to the prime field.
-/
noncomputable section
namespace BGFixed
open Finset Function Module
open scoped Classical BigOperators

variable {ι K E V W I J : Type} [DecidableEq ι] [Field K] [Field E] [Algebra K E]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [Fintype I] [Fintype J] {s : Finset ι} {f : (ι → V) → W}

variable [Fintype ι] [Fintype V] [Fintype W] {r : ℕ}

def extCost (k d m : ℕ) := m * (largeCost k * m^d)

lemma by_extension [Fintype K] (E : Type) [Field E] [Algebra K E] [Fintype E]
    (hq : threshold s.card ≤ Fintype.card E) (hf : Slots K s f)
    (hp : scaleF K r ≤ prob (fun x => f x = 0)) :
    Cost K s f (extCost s.card (Fintype.card ι) (finrank K E) * r) := by
  let b := finBasis K V
  let e := finBasis K E
  let D := liftVec E b
  let T := liftVec E (finBasis K W)
  obtain ⟨L,hL⟩ := T.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (liftVec_inj E (finBasis K W)))
  obtain ⟨F,hF,he⟩ := extend_slots (E := E) b T hf
  have hne : Nonempty (Fin (finrank K E)) := Fin.pos_iff_nonempty.mp finrank_pos
  have hp' := extension_prob b e hf hF
    (fun x hx => by rw [he,hx,map_zero]) hp
  have hs (n : ℕ) : scaleF E n ≤ scaleF K n := by
    have hc : sizeF K ≤ sizeF E := by
      unfold sizeF
      exact_mod_cast Fintype.card_le_of_injective _ (algebraMap K E).injective
    exact (inv_le_inv₀ (pow_pos (zero_lt_one.trans (sizeF_gt_one E)) _)
      (pow_pos (zero_lt_one.trans (sizeF_gt_one K)) _)).mpr
      (pow_le_pow_left₀ (zero_lt_one.trans (sizeF_gt_one K)).le hc n)
  have h := (large_field hF ((hs _).trans hp') hq).descend D L e
  have hid : (fun x : ι → V => L (F (fun i => D (x i)))) = f := by
    funext x
    change L (F (fun i => liftVec E b (x i))) = f x
    rw [he]
    exact LinearMap.congr_fun hL _
  rw [hid,Fintype.card_fin] at h
  simpa only [extCost,mul_assoc] using h

def partCost (k d : ℕ) := extCost k d (threshold k + 1)

theorem chen_ye {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] [Module (ZMod p) W]
    (hf : Slots (ZMod p) s f)
    (hp : scaleF (ZMod p) r ≤ prob (fun x => f x = 0)) :
    Cost (ZMod p) s f (partCost s.card (Fintype.card ι) * r) := by
  let m := threshold s.card + 1
  have hm : m ≠ 0 := Nat.succ_ne_zero _
  let _ := Fintype.ofFinite (GaloisField p m)
  have hq : threshold s.card ≤ Fintype.card (GaloisField p m) := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card _ _ hm]
    exact (Nat.le_succ _).trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  have h := by_extension (GaloisField p m) hq hf hp
  rw [GaloisField.finrank p hm] at h
  exact h

end BGFixed

end
