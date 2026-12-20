import Conjectures.BenGreen.GowersFixed.Hidden
import Conjectures.BenGreen.GowersFixed.ProjectionStep

-- SPDX-License-Identifier: Apache-2.0

/-! Training on a bounded number of samples of an ambient family. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {X Y : Type} [Fintype X] [Fintype Y] {U : X → SystemEq ι K V}
  {q : ℕ} {Z : SystemEq ι K V}

def samples (U : X → SystemEq ι K V) : ℕ → Finset (SystemEq ι K V)
  | 0 => {∅}
  | n+1 => (samples U n).biUnion fun A => insert A (univ.image fun x => A ∪ U x)

section
omit [Field K] [AddCommGroup V] [Module K V]

lemma sample_keep (h : Z ∈ samples U n) : Z ∈ samples U (n+1) := by
  rw [samples]
  exact mem_biUnion.mpr ⟨Z,h,mem_insert_self ..⟩

lemma sample_long (h : Z ∈ samples U n) (hn : n ≤ q) : Z ∈ samples U q := by
  induction hn with
  | refl => exact h
  | step _ ih => exact sample_keep ih

lemma sample_take (h : Z ∈ samples U n) (x : X) : Z ∪ U x ∈ samples U (n+1) := by
  rw [samples]
  exact mem_biUnion.mpr ⟨Z,h,mem_insert_of_mem (mem_image.mpr ⟨x,mem_univ _,rfl⟩)⟩

lemma bi_bound {α β : Type} [DecidableEq β] (S : Finset α) (F : α → Finset β)
    (h : ∀ a ∈ S, (F a).card ≤ r) : (S.biUnion F).card ≤ S.card*r :=
  card_biUnion_le.trans ((sum_le_card_nsmul S _ _ h).trans_eq (smul_eq_mul ..))

lemma samples_size (U : X → SystemEq ι K V) (n : ℕ) :
    (samples U n).card ≤ (Fintype.card X+1)^n := by
  induction n with
  | zero => simp [samples]
  | succ n ih =>
    rw [samples,pow_succ]
    refine (bi_bound _ _ (r := Fintype.card X+1) ?_).trans (Nat.mul_le_mul_right _ ih)
    exact fun _ _ => (card_insert_le ..).trans
      (Nat.add_le_add_right (card_image_le.trans_eq card_univ) _)

lemma train (hq : 1 ≤ q) (x : Y → X)
    (score : SystemEq ι K V → ℕ → Y → ℕ) (gain : SystemEq ι K V → ℕ → Y → Y → ℕ)
    (hm : ∀ Z n a b, score Z n a + gain Z n a b = score (Z ∪ U (x b)) (n+1) a)
    (hb : ∀ Z n a, score Z n a ≤ r) :
    ∃ n ≤ q, ∃ Z ∈ samples U q, ∀ b,
      q * ∑ a, gain Z n a b ≤ Fintype.card Y * r := by
  by_contra! hn
  have step (n : ℕ) (h : n ≤ q) :
      ∃ Z ∈ samples U n, n*(Fintype.card Y*r+1) ≤ q * ∑ a, score Z n a := by
    induction n with
    | zero => exact ⟨∅,by simp [samples],by simp⟩
    | succ n ih =>
      obtain ⟨Z,hz,hh⟩ := ih (by omega)
      obtain ⟨b,hb⟩ := hn n (by omega) Z (sample_long hz (by omega))
      refine ⟨_,sample_take hz (x b),?_⟩
      simp only [← hm,sum_add_distrib,Nat.succ_mul]
      rw [mul_add q]
      omega
  obtain ⟨Z,_,hz⟩ := step q le_rfl
  have hu : (∑ a, score Z q a) ≤ Fintype.card Y * r := by
    simpa only [card_univ,smul_eq_mul] using sum_le_card_nsmul univ (score Z q) r
      (fun a _ => hb Z q a)
  have := Nat.le_of_mul_le_mul_left hz hq
  omega
end

lemma sample_rows (hp : ∀ x, Proper s (U x)) (hc : ∀ x, (U x).card ≤ r)
    (h : Z ∈ samples U n) : Proper s Z ∧ Z.card ≤ n*r := by
  induction n generalizing Z with
  | zero =>
    rw [samples,mem_singleton] at h
    subst Z
    exact ⟨proper_empty,by simp⟩
  | succ n ih =>
    rw [samples] at h
    obtain ⟨A,ha,hz⟩ := mem_biUnion.mp h
    obtain ⟨hpA,hcA⟩ := ih ha
    rw [Nat.succ_mul]
    rcases mem_insert.mp hz with rfl|h
    · exact ⟨hpA,hcA.trans (Nat.le_add_right ..)⟩
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact ⟨proper_union hpA (hp x),(card_union_le ..).trans (Nat.add_le_add hcA (hc x))⟩

end BGFixed.Tensor

end

/-! An averaging argument for one common translate of every input in a subspace. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {Y : Type} [Fintype Y] [AddCommGroup Y] {d q : ℕ}

lemma sum_shift (f : Y → ℕ) (a : Y) : (∑ b, f (a+b)) = ∑ b, f b :=
  Equiv.sum_comp (Equiv.addLeft a) f

lemma sum_diff (f : Y → ℕ) (a : Y) : (∑ b, f (a-b)) = ∑ b, f b :=
  (Equiv.subLeft a).sum_comp f

lemma min_mean (f : Y → ℕ) (h : ∑ b, f b ≤ Fintype.card Y * r) :
    ∃ b, f b ≤ r := by
  obtain ⟨b,_,hb⟩ := exists_min_image univ f univ_nonempty
  refine ⟨b,Nat.le_of_mul_le_mul_left ?_ (Fintype.card_pos (α := Y))⟩
  have hh := sum_le_sum (s := univ) (f := fun _ => f b) (g := f) (fun i hi => hb i hi)
  rw [sum_const,card_univ,smul_eq_mul] at hh
  exact hh.trans h

lemma shift_cost (e : Y → ℕ) :
    (∑ a, ∑ b, (e a + e b + e (a+b))) = 3*Fintype.card Y*(∑ a, e a) := by
  simp only [sum_add_distrib,sum_shift,sum_const,card_univ,smul_eq_mul,← mul_sum]
  ring

lemma average_shift (e : Y → ℕ) (cost gain : Y → Y → ℕ)
    (h : ∀ a b, q*cost a b ≤ d*q*(e a + e b + e (a+b)) + d*r + q*gain a (a+b))
    (hg : ∀ y, q*(∑ a, gain a y) ≤ Fintype.card Y*r) :
    ∃ b, q*(∑ a, cost a b) ≤ (3*d+1)*q*(∑ a, e a) + (3*d+1)*Fintype.card Y*r := by
  apply min_mean
  have hx : (∑ a, ∑ b, q*gain a (a+b)) ≤ Fintype.card Y*(Fintype.card Y*r) := by
    simp only [← mul_sum,sum_shift]
    rw [sum_comm,mul_sum]
    have hh := sum_le_sum (s := univ) (fun b _ => hg b)
    rwa [sum_const,card_univ,smul_eq_mul] at hh
  have hh := sum_le_sum (s := univ) fun a _ =>
    sum_le_sum (s := univ) fun b _ => h a b
  rw [show (∑ b, q*(∑ a, cost a b)) = ∑ a, ∑ b, q*cost a b by
    simp only [mul_sum]; rw [sum_comm]]
  refine hh.trans ?_
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul,sum_shift] at hx ⊢
  have h₁ : 3*d*q*(∑ a, e a) ≤ (3*d+1)*q*(∑ a, e a) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have h₂ : (d+1)*Fintype.card Y*r ≤ (3*d+1)*Fintype.card Y*r :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  nlinarith only [hx,Nat.mul_le_mul_left (Fintype.card Y) (Nat.add_le_add h₁ h₂)]

lemma avg_to_max (f : Y → ℕ) (h : 4 * (∑ x, f x) ≤ Fintype.card Y * r)
    (ha : ∀ x y, f (x+y) ≤ f x + f y) (x : Y) : f x ≤ r/2 := by
  have hx : ∀ y, f x ≤ f y + f (x-y) := by
    intro y
    simpa using ha y (x-y)
  have hh := sum_le_sum (s := univ) fun y _ => hx y
  rw [sum_const,card_univ,smul_eq_mul,sum_add_distrib,sum_diff] at hh
  apply Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr
  exact Nat.le_of_mul_le_mul_left (by nlinarith only [hh,h]) (Fintype.card_pos (α := Y))

end BGFixed.Tensor

end

/-! One public menu of additional fixed rows, valid on every hidden subspace. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {X : Type} [Fintype X] [AddCommGroup X] [Module K X]
  {Z : X →ₗ[K] Form ι K V} {L : Finset ι → Prop} {M b q p d c C l : ℕ}

def total (Z : X →ₗ[K] Form ι K V) (E : SystemEq ι K V) (s : Finset ι)
    (L : Finset ι → Prop) (r : ℕ) (Y : Submodule K X) :=
  ∑ a : Y, err E s L r (Z a)

def factor (s : Finset ι) (b : ℕ) := 3*penalty s b+1

omit [DecidableEq ι] in
lemma factor_pos (s : Finset ι) (b : ℕ) : 0 < factor s b := Nat.succ_pos _

lemma total_mono (ha : ∀ x, Affordable E s (Z x)) (hf : Covers F E) (Y : Submodule K X) :
    total Z F s L r Y ≤ total Z E s L r Y :=
  sum_le_sum fun a _ => (ha a).err_mono hf

lemma stage_choice [Fintype K] (hn : Next s L I) (hr : Ready s K V M b)
    (hf : FreeAt s K V M) (hq : 1 ≤ q) (he : Proper s E) (hs : Strong E (need s b q))
    (P : ∀ x, Move E s L I r (Z x)) (Y : Submodule K X) :
    ∃ U ∈ samples (fun x => (P x).rows) q, ∃ a : X,
      q*total Z (E ∪ U ∪ mates (P a).rows s (P a).mult) s (later L I) (capacity s b q*r) Y ≤
        factor s b*q*total Z E s L r Y + factor s b*Fintype.card Y*r := by
  let cap := freshCap s b*r
  let V₀ : X → SystemEq ι K V := fun x => (P x).rows
  let potential (U : SystemEq ι K V) (n : ℕ) (a : Y) := score (E ∪ U) I (V₀ a) (n*cap)
  let gain (U : SystemEq ι K V) (n : ℕ) (a z : Y) :=
    jump (E ∪ U) I (V₀ a) (V₀ z) (n*cap) cap
  have hadd (U n a z) : potential U n a + gain U n a z = potential (U ∪ V₀ z) (n+1) a := by
    unfold potential gain
    rw [score_step,union_assoc,Nat.succ_mul]
  obtain ⟨n,ht,U,hu,hgain⟩ := train (U := V₀) hq (fun x : Y => x.val) potential gain hadd
    (fun _ _ a => score_le.trans (P a).cap)
  let cost (x a : Y) := err (E ∪ U ∪ mates (P a).rows s (P a).mult)
    s (later L I) (capacity s b q*r) (Z x)
  obtain ⟨a,ha⟩ := average_shift (d := penalty s b) (fun a : Y => err E s L r (Z a))
    cost (gain U n) (fun x a => local_step hn hr hf hq he hs (P x) (P a) (P (x+a : Y))
      (Z.map_add _ _).symm U ht) hgain
  exact ⟨U,hu,a.val,ha⟩

lemma stage [Fintype K] (hn : Next s L I) (hr : Ready s K V M b)
    (hf : FreeAt s K V M) (hq : 1 ≤ q) (he : Proper s E) (hs : Strong E (need s b q))
    (ha : ∀ x, Affordable E s (Z x)) (r : ℕ) :
    ∃ menu : Finset (SystemEq ι K V), menu.card ≤ (Fintype.card X+1)^(q+1) ∧
      (∀ F ∈ menu, Proper s F ∧ F.card ≤ (q+1)*r) ∧
      ∀ Y : Submodule K X, ∃ F ∈ menu,
        q*total Z (E ∪ F) s (later L I) (capacity s b q*r) Y ≤
          factor s b*q*total Z E s L r Y + factor s b*Fintype.card Y*r := by
  let P := fun x => Classical.choice ((ha x).move hn r)
  let V₀ (x : X) := (P x).rows
  let add (U : SystemEq ι K V) (a : X) := U ∪ mates (P a).rows s (P a).mult
  let menu := (samples V₀ q).biUnion fun U => univ.image (add U)
  refine ⟨menu,?_,?_,fun Y => ?_⟩
  · rw [pow_succ]
    exact (bi_bound _ _ (r := Fintype.card X)
      (fun _ _ => card_image_le.trans_eq card_univ)).trans
        (Nat.mul_le_mul (samples_size ..) (Nat.le_succ _))
  · intro F hF
    obtain ⟨U,hU,hF⟩ := mem_biUnion.mp hF
    obtain ⟨a,_,rfl⟩ := mem_image.mp hF
    obtain ⟨hp,hc⟩ := sample_rows (fun x => (P x).proper) (fun x => (P x).cap) hU
    refine ⟨proper_union hp (mates_proper (P a).proper (P a).good),?_⟩
    rw [Nat.succ_mul]
    exact (card_union_le ..).trans (Nat.add_le_add hc (mates_size.trans (P a).cap))
  obtain ⟨U,hU,a,h⟩ := stage_choice hn hr hf hq he hs P Y
  rw [union_assoc] at h
  exact ⟨add U a,mem_biUnion.mpr ⟨U,hU,mem_image.mpr ⟨a,mem_univ _,rfl⟩⟩,h⟩

end BGFixed.Tensor

end

/-! Costs for a sequence of support removals. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {X : Type} [Fintype X] [AddCommGroup X] [Module K X]
  {Z : X →ₗ[K] Form ι K V} {L : Finset ι → Prop} {M b q p d c C l : ℕ}

def activeSet (s : Finset ι) (L : Finset ι → Prop) :=
  s.powerset.filter fun I => I ⊂ s ∧ I.Nonempty ∧ L I

lemma mem_active : I ∈ activeSet s L ↔ I ⊂ s ∧ I.Nonempty ∧ L I :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_powerset.mpr h.1.1,h⟩⟩

lemma active_bound (s : Finset ι) (L : Finset ι → Prop) : (activeSet s L).card ≤ 2^s.card := by
  rw [← card_powerset]
  exact card_filter_le ..

lemma take_next (h : Down L) (hn : (activeSet s L).Nonempty) :
    ∃ I, Next s L I ∧ (activeSet s (later L I)).card < (activeSet s L).card := by
  obtain ⟨I,hi,hmax⟩ := exists_max_image _ card hn
  obtain ⟨ht,hp,hl⟩ := mem_active.mp hi
  refine ⟨I,⟨ht,hp,h,hl,?_⟩,card_lt_card ⟨?_,?_⟩⟩
  · intro J hj hh hs
    exact (eq_of_subset_of_card_le hs (hmax _ (mem_active.mpr ⟨hj,hp.mono hs,hh⟩))).symm
  · intro J hj
    obtain ⟨h₁,h₂,h₃,_⟩ := mem_active.mp hj
    exact mem_active.mpr ⟨h₁,h₂,h₃⟩
  exact fun he => (mem_active.mp (he hi)).2.2.2 Subset.rfl

lemma debt_last (h : activeSet s L = ∅) (ha : Affordable E s f) :
    debt E s f ≤ err E s L r f := by
  obtain ⟨F,hp,hl,_,hf⟩ := ha.best L r
  have hem : F = ∅ := by
    refine eq_empty_of_forall_notMem fun e he => ?_
    have hx := mem_active.mpr ⟨proper_lt hp he,(hp.1 e he).1,hl e he⟩
    simp [h] at hx
  rw [hem,union_empty] at hf
  exact hf.debt_le

def training (s : Finset ι) (b n q : ℕ) := 2*(factor s b)^(n+1)*q
def expandCap (s : Finset ι) (b n q : ℕ) := capacity s b (training s b n q)
def precision (s : Finset ι) (b n q : ℕ) := 2*q*expandCap s b n q

def threshold (s : Finset ι) (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, q => max (need s b (training s b n q)) (threshold s b n (precision s b n q))

def options (s : Finset ι) (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, q => training s b n q + 1 + options s b n (precision s b n q)

def overhead (s : Finset ι) (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, q => training s b n q + 1 + overhead s b n (precision s b n q) * expandCap s b n q

section
omit [DecidableEq ι]

lemma training_pos (s : Finset ι) (b n : ℕ) (hq : 1 ≤ q) : 1 ≤ training s b n q := by
  have := factor_pos s b
  unfold training
  exact Nat.succ_le_of_lt (by positivity)

lemma expandCap_pos (s : Finset ι) (b n q : ℕ) : 0 < expandCap s b n q := by
  unfold expandCap capacity
  omega

lemma precision_pos (s : Finset ι) (b n : ℕ) (hq : 1 ≤ q) : 1 ≤ precision s b n q := by
  have := expandCap_pos s b n q
  unfold precision
  exact Nat.succ_le_of_lt (by positivity)

lemma sequence_bound {a e u v : ℕ} (hd : 0 < d) (hc : 0 < c)
    (h : 2*d^(n+1)*q*u ≤ d*(2*d^(n+1)*q)*e + d*a*r)
    (h' : 2*q*c*v ≤ d^n*(2*q*c)*u + a*(c*r)) :
    q*v ≤ d^(n+1)*q*e + a*r := by
  have h₁ : d^n*(2*q)*u ≤ 2*d^(n+1)*q*e + a*r := by
    apply Nat.le_of_mul_le_mul_left _ hd
    rw [pow_succ] at h ⊢
    nlinarith only [h]
  have h₂ : 2*q*v ≤ d^n*(2*q)*u + a*r := by
    apply Nat.le_of_mul_le_mul_left _ hc
    nlinarith only [h']
  nlinarith only [h₁,h₂]
end

end BGFixed.Tensor

end

/-! Keeping the fixed system strong between support removals. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {X : Type} [Fintype X] [AddCommGroup X] [Module K X]
  {Z : X →ₗ[K] Form ι K V} {L : Finset ι → Prop} {M b q p d c C l : ℕ}

structure Travel (s : Finset ι) (l p d : ℕ) (E F : SystemEq ι K V) : Prop where
  proper : Proper s F
  strong : Strong F l
  covers : Covers F E
  weight : price p F ≤ price p E + p^s.card*d

lemma Travel.self (hp : Proper s E) (hs : Strong E l) : Travel s l p d E E :=
  ⟨hp,hs,.refl E,Nat.le_add_right ..⟩

lemma Travel.trans (h : Travel s l p d E F) (h' : Travel s l p k F G) :
    Travel s l p (d+k) E G := by
  refine ⟨h'.proper,h'.strong,h'.covers.trans h.covers,?_⟩
  rw [mul_add,← add_assoc]
  exact h'.weight.trans (Nat.add_le_add_right h.weight _)

omit [Fintype X] in
lemma Travel.fund (h : Travel s l p d E F) (ha : ∀ x, Affordable E s (Z x)) :
    ∀ x, Affordable F s (Z x) := fun x => (ha x).cover h.covers

lemma refresh (h : Ready s K V l p) (hp : Proper s E) (hf : Proper s F)
    (hc : F.card ≤ d) : ∃ G, Travel s l p d E G ∧ Covers G (E ∪ F) := by
  obtain ⟨G,hg,hs,hcov,_,hz,_⟩ := normalize h down_all (proper_union hp hf) subset_union_left
  refine ⟨G,⟨hg,hs,hcov.mono Subset.rfl subset_union_left,?_⟩,hcov⟩
  exact (hz.trans (price_union ..)).trans (Nat.add_le_add_left
    ((price_valid h.1 hf.1).trans (Nat.mul_le_mul_left _ hc)) _)

lemma stage_normal [Fintype K] (hn : Next s L I) (hr : Ready s K V M b)
    (hf : FreeAt s K V M) (hq : 1 ≤ q) (he : Proper s E) (hs : Strong E l)
    (hl : need s b q ≤ l) (hR : Ready s K V l p)
    (ha : ∀ x, Affordable E s (Z x)) (r : ℕ) :
    ∃ menu : Finset (SystemEq ι K V), menu.card ≤ (Fintype.card X+1)^(q+1) ∧
      (∀ F ∈ menu, Travel s l p ((q+1)*r) E F) ∧
      ∀ Y : Submodule K X, ∃ F ∈ menu,
        q*total Z F s (later L I) (capacity s b q*r) Y ≤
          factor s b*q*total Z E s L r Y + factor s b*Fintype.card Y*r := by
  obtain ⟨menu,hc,hp,hm⟩ := stage hn hr hf hq he (hs.mono Subset.rfl hl) ha r
  have h (F) (hF : F ∈ menu) := refresh hR he (hp F hF).1 (hp F hF).2
  choose! G hG hcov using h
  refine ⟨menu.image G,card_image_le.trans hc,?_,fun Y => ?_⟩
  · intro B hB
    obtain ⟨F,hF,rfl⟩ := mem_image.mp hB
    exact hG _ hF
  obtain ⟨F,hF,hx⟩ := hm Y
  refine ⟨G F,mem_image.mpr ⟨F,hF,rfl⟩,?_⟩
  have ha' : ∀ x, Affordable (E ∪ F) s (Z x) :=
    fun x => (ha x).cover (.of_sub subset_union_left)
  exact (Nat.mul_le_mul_left _ (total_mono ha' (hcov _ hF) Y)).trans hx

def outstanding (Z : X →ₗ[K] Form ι K V) (E : SystemEq ι K V) (s : Finset ι)
    (Y : Submodule K X) := ∑ a : Y, debt E s (Z a)

def Road (Z : X →ₗ[K] Form ι K V) (E : SystemEq ι K V) (s : Finset ι)
    (L : Finset ι → Prop) (l p b n q r : ℕ) :=
  ∃ menu : Finset (SystemEq ι K V), menu.card ≤ (Fintype.card X+1)^(options s b n q) ∧
    (∀ F ∈ menu, Travel s l p (overhead s b n q*r) E F) ∧
    ∀ Y : Submodule K X, ∃ F ∈ menu, q*outstanding Z F s Y ≤
      (factor s b)^n*q*total Z E s L r Y + Fintype.card Y*r

lemma no_road (he : Proper s E) (hs : Strong E l) (ha : ∀ x, Affordable E s (Z x))
    (h : activeSet s L = ∅) : Road Z E s L l p b n q r := by
  refine ⟨{E},?_,fun F hF => ?_,fun Y => ⟨E,mem_singleton_self _,?_⟩⟩
  · rw [card_singleton]
    exact Nat.succ_le_of_lt (by positivity)
  · rw [mem_singleton.mp hF]
    exact .self he hs
  have hle : outstanding Z E s Y ≤ total Z E s L r Y :=
    sum_le_sum fun x _ => debt_last h (ha x)
  have hh : q ≤ (factor s b)^n*q :=
    Nat.le_mul_of_pos_left _ (pow_pos (factor_pos s b) n)
  exact (Nat.mul_le_mul hh hle).trans (Nat.le_add_right ..)

end BGFixed.Tensor

end

/-! Finite composition of the menus, with the tolerance chosen before each stage. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {X : Type} [Fintype X] [AddCommGroup X] [Module K X]
  {Z : X →ₗ[K] Form ι K V} {L : Finset ι → Prop} {M b q p d c C l : ℕ}

lemma road [Fintype K] (hr : Ready s K V M b) (hf : FreeAt s K V M)
    (hR : Ready s K V l p) (he : Proper s E) (hs : Strong E l)
    (ha : ∀ x, Affordable E s (Z x)) (hL : Down L)
    (hl : threshold s b n q ≤ l) (hq : 1 ≤ q)
    (hn : (activeSet s L).card ≤ n) (r : ℕ) : Road Z E s L l p b n q r := by
  induction n generalizing E L q r with
  | zero =>
    rw [Nat.le_zero,card_eq_zero] at hn
    exact no_road he hs ha hn
  | succ n ih =>
    rcases (activeSet s L).eq_empty_or_nonempty with h|h
    · exact no_road he hs ha h
    obtain ⟨I,hI,hlt⟩ := take_next hL h
    rw [threshold,max_le_iff] at hl
    obtain ⟨menu,hc,hm,hstep⟩ := stage_normal hI hr hf (training_pos s b n hq) he hs
      hl.1 hR ha r
    have htail (F) (hF : F ∈ menu) := ih (hm F hF).proper (hm F hF).strong
      ((hm F hF).fund ha) hI.tail hl.2 (precision_pos s b n hq)
      (Nat.le_of_lt_succ (hlt.trans_le hn)) (expandCap s b n q*r)
    unfold Road at htail
    choose! T ht ht' ht'' using htail
    refine ⟨menu.biUnion T,?_,fun G hG => ?_,fun Y => ?_⟩
    · rw [options,pow_add]
      exact (bi_bound menu T ht).trans (Nat.mul_le_mul_right _ hc)
    · obtain ⟨F,hF,hG⟩ := mem_biUnion.mp hG
      rw [overhead,add_mul,mul_assoc (overhead ..)]
      exact (hm _ hF).trans (ht' _ hF G hG)
    obtain ⟨F,hF,h₁⟩ := hstep Y
    obtain ⟨G,hG,h₂⟩ := ht'' _ hF Y
    refine ⟨G,mem_biUnion.mpr ⟨F,hF,hG⟩,?_⟩
    exact sequence_bound (factor_pos s b) (expandCap_pos s b n q) h₁ h₂

def depth (s : Finset ι) (b : ℕ) := threshold s b (2^s.card) 4
def menuPower (s : Finset ι) (b : ℕ) := options s b (2^s.card) 4
def stepPrice (s : Finset ι) (b p : ℕ) := p^s.card * overhead s b (2^s.card) 4

lemma debt_average (Y : Submodule K X) (he : ∀ x, Affordable E s (Z x))
    (h : 4*outstanding Z E s Y ≤ Fintype.card Y*r) :
    Hidden.cap (fun x => debt E s (Z x)) Y (r/2) := by
  intro x hx
  refine avg_to_max (fun a : Y => debt E s (Z a)) h ?_ ⟨x,hx⟩
  intro a b
  rw [Submodule.coe_add,Z.map_add]
  exact debt_add (he _) (he _)

lemma halve [Fintype K] (hr : Ready s K V M b) (hf : FreeAt s K V M)
    (hR : Ready s K V l p) (hl : depth s b ≤ l)
    (he : Proper s E) (hs : Strong E l)
    (ha : ∀ x, Affordable E s (Z x)) (r : ℕ) :
    ∃ menu : Finset (SystemEq ι K V), menu.card ≤ (Fintype.card X+1)^menuPower s b ∧
      (∀ F ∈ menu, Travel s l p (overhead s b (2^s.card) 4*r) E F) ∧
      ∀ Y : Submodule K X, Hidden.cap (fun x => debt E s (Z x)) Y r →
        ∃ F ∈ menu, Hidden.cap (fun x => debt F s (Z x)) Y (r/2) := by
  obtain ⟨menu,hc,hm,hy⟩ := road hr hf hR he hs ha down_all hl (by decide) (active_bound s _) r
  refine ⟨menu,hc,hm,fun Y h => ?_⟩
  obtain ⟨F,hF,hz⟩ := hy Y
  have heq : total Z E s (fun _ => True) r Y = 0 :=
    sum_eq_zero fun a _ => err_start ((ha a).pay.le (h _ a.property))
  rw [heq,mul_zero,zero_add] at hz
  exact ⟨F,hF,debt_average Y ((hm F hF).fund ha) hz⟩

end BGFixed.Tensor

end

/-! A scheme for simultaneous capture in a family of multilinear forms. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {X : Type} [Fintype X] [AddCommGroup X] [Module K X]
  {Z : X →ₗ[K] Form ι K V} {L : Finset ι → Prop} {M b q p d c C l : ℕ}

variable [Fintype K]

def Station (s : Finset ι) (E : SystemEq ι K V) (l : ℕ) :=
  {F : SystemEq ι K V // Proper s F ∧ Strong F l ∧ Covers F E}

omit [Fintype X] [Fintype K] in
lemma Station.afford (F : Station s E l) (ha : ∀ x, Affordable E s (Z x)) :
    ∀ x, Affordable F.val s (Z x) := fun x => (ha x).cover F.property.2.2

lemma label_bound (K X : Type) [Field K] [Fintype K] [Fintype X]
    [AddCommGroup X] [Module K X] (r : ℕ) :
    (Fintype.card X+1)^r ≤ Fintype.card K^((finrank K X+1)*r) := by
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  rw [pow_succ,← Module.card_eq_pow_finrank (K := K) (V := X)]
  have h := Fintype.one_lt_card (α := K)
  have := Fintype.card_pos (α := X)
  nlinarith

def scheme (hr : Ready s K V M b) (hf : FreeAt s K V M)
    (hR : Ready s K V l p) (hl : depth s b ≤ l)
    (ha : ∀ x, Affordable E s (Z x)) :
    Hidden.Scheme (⊤ : Submodule K X) (Station s E l) (stepPrice s b p)
      ((finrank K X+1)*menuPower s b) where
  size F := price p F.val
  debt F x := debt F.val s (Z x)
  zero F := by rw [map_zero]; exact debt_zero ..
  add F x y := by
    rw [map_add]
    exact debt_add (F.afford ha x) (F.afford ha y)
  step F r := by
    obtain ⟨menu,hc,hm,hy⟩ := halve hr hf hR hl F.property.1 F.property.2.1
      (F.afford ha) r
    let T (G : menu) : Station s E l :=
      ⟨G.val,(hm _ G.property).proper,(hm _ G.property).strong,
       (hm _ G.property).covers.trans F.property.2.2⟩
    refine ⟨menu.attach.image T,?_,fun Y _ hY => ?_⟩
    · exact card_image_le.trans (card_attach.trans_le (hc.trans (label_bound K X _)))
    obtain ⟨G,hG,hh⟩ := hy Y hY
    refine ⟨T ⟨G,hG⟩,mem_image.mpr ⟨_,mem_attach ..,rfl⟩,?_,hh⟩
    rw [stepPrice,mul_assoc]
    exact (hm G hG).weight

theorem simultaneous {α : Type} [Fintype α] (hr : Ready s K V M b) (hf : FreeAt s K V M)
    (hR : Ready s K V l p) (hl : depth s b ≤ l)
    (hp : Proper s E) (hs : Strong E l) (ha : ∀ x, Affordable E s (Z x))
    (P : α → Prop) (H : α → Submodule K X) (r : ℕ)
    (hc : ∀ a, P a → ∀ x ∈ H a, Short E s (Z x) r) :
    ∃ F, Proper s F ∧ Covers F E ∧ price p F ≤ price p E + 4*stepPrice s b p*r ∧
      prob P * scaleF K (6*((finrank K X+1)*menuPower s b)) ≤
        prob (fun a => P a ∧ ∀ x ∈ H a, Belongs F s (Z x)) := by
  let A : Station s E l := ⟨E,hp,hs,.refl _⟩
  obtain ⟨F,hw,hy⟩ := Hidden.capture (scheme hr hf hR hl ha) (s := A) (P := P) (H := H)
    (r := r) (fun _ _ => le_top) (fun a h x hx => (hc a h x hx).debt_le)
  refine ⟨F.val,F.property.1,F.property.2.2,hw,hy.trans
    (prob_mono fun a h => ⟨h.1,fun x hx => ?_⟩)⟩
  exact short_iff.mp ((F.afford ha x).pay.le (h.2 x hx))

end BGFixed.Tensor

end

/-! A deterministic common extension of a strong system. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {X : Type} [Fintype X] [AddCommGroup X] [Module K X]
  {Z : X →ₗ[K] Form ι K V} {L : Finset ι → Prop} {M b q p d c C l : ℕ}

lemma prefer_relative (hp : Proper s E) (hf : Proper s F) (hc : Covers F E)
    (p : ℕ) : ∃ G, Proper s G ∧ Covers G F ∧ Preferred E G ∧ price p G ≤ price p F := by
  let P (G : SystemEq ι K V) := Proper s G ∧ Covers G (E ∪ F) ∧ price p G ≤ price p F
  obtain ⟨G,⟨hg,hc',hw⟩,hm⟩ := minimize (P := P) ⟨F,hf,hc.join (.refl _),le_rfl⟩
    (fun G => (E \ G).card)
  have hs : Stable s (E ∪ F) p (fun _ => True) G :=
    ⟨hg,hc',by rw [outside_none within_all,outside_none within_all]⟩
  exact ⟨G,hg,hc'.mono Subset.rfl subset_union_right,
    prefer hs subset_union_left (proper_union hp hf) fun B hb he =>
      hm B ⟨hb.1,hb.2.1,he.trans hw⟩,hw⟩

lemma relative [Fintype K] (hp : Proper s E) (hf : Proper s F) (hc : Covers F E)
    (hb : 0 < p) (hs : Strong E (need s p 1)) (hw : price p F ≤ price p E + r) :
    ∃ D, Proper s D ∧ D.card ≤ 2*r ∧ Covers (E ∪ D) F := by
  obtain ⟨G,hg,hgf,hpre,hp'⟩ := prefer_relative hp hf hc p
  have hcount := hpre.ret.further hb hp.1 hg.1 hs (hp'.trans hw)
  refine ⟨_,proper_sub hg sdiff_subset,hcount,hgf.mono ?_ Subset.rfl⟩
  intro a ha
  by_cases hx : a ∈ E
  · exact mem_union_left _ hx
  exact mem_union_right _ (mem_sdiff.mpr ⟨ha,fun h => hx (mem_inter.mp h).1⟩)

theorem deterministic [Fintype K] (hr : Ready s K V M b) (hf : FreeAt s K V M)
    (hR : Ready s K V l p) (hl : depth s b ≤ l) :
    Det s K V (max l (need s p 1)) (8*stepPrice s b p) := by
  intro E hp hs X _ _ _ Z r hc
  have ha : ∀ x, Affordable E s (Z x) := fun x => ⟨_,hc x⟩
  obtain ⟨F,hF,hcov,hw,hy⟩ := simultaneous hr hf hR hl hp
    (hs.mono Subset.rfl (le_max_left ..)) ha (fun _ : Unit => True)
    (fun _ => ⊤) r (fun _ _ x _ => hc x)
  have hpos : 0 < prob (fun _ : Unit => True) := by
    simp [prob,bit_true]
  obtain ⟨_,_,h⟩ := prob_pos ((mul_pos hpos (scale_pos _ _)).trans_le hy)
  obtain ⟨D,hd,hc',hh⟩ := relative hp hF hcov hR.1
    (hs.mono Subset.rfl (le_max_right ..)) hw
  exact ⟨D,hd,hc'.trans_eq (by ring),fun x => hh.apply (h x Submodule.mem_top)⟩

lemma det_step [Fintype K] (hdet : DetUp ι K V n m c) (hf : FreeAt s K V M)
    (hc : s.card ≤ n+1) : ∃ l C, Det s K V l C := by
  let k := max m M
  let b := c*k+1
  exact ⟨_,_,deterministic (ready_of_det hdet (le_max_left m M) hc)
    (hf.mono (le_max_right ..)) (ready_of_det hdet (le_max_left m (depth s b)) hc)
    (le_max_right ..)⟩

end BGFixed.Tensor

end

/-! Simultaneous induction on the number of physical variables. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {X : Type} [Fintype X] [AddCommGroup X] [Module K X]
  {Z : X →ₗ[K] Form ι K V} {L : Finset ι → Prop} {M b q p d c C l : ℕ}

lemma uniform {α : Type} [Fintype α] {P : α → Prop} {R : α → ℕ → Prop}
    (hm : ∀ a i j, i ≤ j → R a i → R a j)
    (h : ∀ a, P a → ∃ m, R a m) : ∃ m, 1 ≤ m ∧ ∀ a, P a → R a m := by
  choose! f hf using h
  let m := max 1 (univ.sup f)
  exact ⟨m,le_max_left ..,fun a ha => hm a _ _ ((le_sup (f := f)
    (mem_univ a)).trans (le_max_right ..)) (hf a ha)⟩

def OrderAt (s : Finset ι) (K V : Type) [Field K] [AddCommGroup V] [Module K V] (m : ℕ) :=
  FreeAt s K V m ∧ Det s K V m m ∧ Marked s K V m m

lemma OrderAt.mono (h : OrderAt s K V m) (hk : m ≤ k) : OrderAt s K V k :=
  ⟨h.1.mono hk,h.2.1.mono hk hk,h.2.2.mono hk hk⟩

lemma order_step [Fintype K] (ha : Ample K V) (hm : 1 ≤ m)
    (h : ∀ s : Finset ι, s.card ≤ n → OrderAt s K V m)
    (hc : s.card ≤ n+1) : ∃ k, OrderAt s K V k := by
  have hdet : DetUp ι K V n m m := fun s h' => (h s h').2.1
  obtain ⟨M,hf⟩ := free_step ha hm hdet
    (fun s h' => (h s h').2.2 : MarkedUp ι K V n m m) (fun s h' => (h s h').1) hc
  obtain ⟨l,C,hd⟩ := det_step hdet hf hc
  have hx := marked_of_free (ready_of_det hdet (le_max_left m M) hc)
    (hf.mono (le_max_right ..))
  let k := M+l+C+need s (m*max m M+1) 1+3*(m*max m M+1)^s.card
  refine ⟨k,hf.mono ?_,hd.mono ?_ ?_,hx.mono ?_ ?_⟩ <;> unfold k <;> omega

theorem all_orders [Fintype K] [Fintype ι] (ha : Ample K V) (n : ℕ) :
    ∃ m, 1 ≤ m ∧ ∀ s : Finset ι, s.card ≤ n → OrderAt s K V m := by
  induction n with
  | zero =>
    refine ⟨1,le_rfl,fun s hs => ⟨free_small (by omega),det_one (by omega),?_⟩⟩
    intro E D I _ _ _ _ h
    have := card_lt_card h
    omega
  | succ n ih =>
    obtain ⟨m,hm,h⟩ := ih
    exact uniform (fun _ _ _ h h' => OrderAt.mono h' h) (fun _ => order_step ha hm h)

def Absolute (s : Finset ι) (K V : Type) [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    (C : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [AddCommGroup X] [Module K X] (Z : X →ₗ[K] Form ι K V),
    (∀ x, Affordable ∅ s (Z x)) →
    ∀ {α : Type} [Fintype α] (P : α → Prop) (H : α → Submodule K X) (r : ℕ),
    (∀ a, P a → ∀ x ∈ H a, SmallPR s (Z x) r) →
    ∃ F, Proper s F ∧ F.card ≤ C*r ∧
      prob P * scaleF K (C*(finrank K X+1)) ≤
        prob (fun a => P a ∧ ∀ x ∈ H a, Belongs F s (Z x))

lemma Absolute.mono [Fintype K] (h : Absolute s K V m) (hk : m ≤ k) : Absolute s K V k := by
  intro X _ _ _ Z ha α _ P H r hc
  obtain ⟨F,hF,hs,hy⟩ := h Z ha P H r hc
  exact ⟨F,hF,hs.trans (Nat.mul_le_mul_right _ hk),
    (mul_le_mul_of_nonneg_left (scale_le.mpr (Nat.mul_le_mul_right _ hk)) (prob_nn _)).trans hy⟩

lemma absolute_at [Fintype K] (hr : Ready s K V M b) (hf : FreeAt s K V M)
    (hR : Ready s K V l p) (hl : depth s b ≤ l) :
    Absolute s K V (max (4*stepPrice s b p) (6*menuPower s b)) := by
  intro X _ _ _ Z ha α _ P H r hc
  obtain ⟨F,hp,_,hw,hy⟩ := simultaneous hr hf hR hl proper_empty strong_empty ha P H r hc
  rw [price_empty,zero_add] at hw
  refine ⟨F,hp,(card_price hR.1 F).trans (hw.trans
    (Nat.mul_le_mul_right _ (le_max_left ..))),?_⟩
  apply le_trans _ hy
  refine mul_le_mul_of_nonneg_left (scale_le.mpr ?_) (prob_nn _)
  rw [mul_comm (finrank K X+1),← mul_assoc]
  exact Nat.mul_le_mul_right _ (le_max_right ..)

theorem all_absolute [Fintype K] [Fintype ι] (ha : Ample K V) (n : ℕ) :
    ∃ C, 1 ≤ C ∧ ∀ s : Finset ι, s.card ≤ n → Absolute s K V C := by
  obtain ⟨m,_,h⟩ := all_orders (ι := ι) ha n
  have hdet : DetUp ι K V n m m := fun _ h' => (h _ h').2.1
  refine uniform (fun _ _ _ h h' => Absolute.mono h' h) (fun s hs => ?_)
  have hx : s.card ≤ n+1 := by omega
  exact ⟨_,absolute_at (ready_of_det hdet le_rfl hx) (h s hs).1
    (ready_of_det hdet (le_max_left m (depth s (m*m+1))) hx) (le_max_right ..)⟩

end BGFixed.Tensor

end
