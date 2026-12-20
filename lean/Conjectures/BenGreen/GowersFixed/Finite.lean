import Conjectures.BenGreen.GowersFixed.FromCapture
import Conjectures.BenGreen.GowersFixed.HalvingStep

-- SPDX-License-Identifier: Apache-2.0

/-! Transporting simultaneous capture along split linear surjections. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {W : Type} [AddCommGroup W] [Module K W] {C : ℕ}

def precompose (T : W →ₗ[K] V) : Form ι K V →ₗ[K] Form ι K W where
  toFun f x := f fun i => T (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def transport (T : W →ₗ[K] V) (E : SystemEq ι K V) :=
  E.image fun e => (e.1,precompose T e.2)

lemma transport_size (T : W →ₗ[K] V) (E : SystemEq ι K V) :
    (transport T E).card ≤ E.card := card_image_le

lemma transport_proper (T : W →ₗ[K] V) (hp : Proper s E) : Proper s (transport T E) := by
  constructor
  · intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    exact ⟨(hp.1 _ he).1,(hp.1 _ he).2.1,(hp.1 _ he).2.2.pre (fun _ => T)⟩
  intro a ha
  obtain ⟨e,he,rfl⟩ := mem_image.mp ha
  exact hp.2 _ he

lemma transport_mem (T : W →ₗ[K] V) (hf : Belongs E s f) :
    Belongs (transport T E) s (precompose T f) := by
  induction hf with
  | zero => rw [map_zero]; exact .zero
  | @prod I f u he hi hu =>
    exact .prod (f := precompose T f) (u := precompose T u)
      (mem_image.mpr ⟨(I,f),he,rfl⟩) hi (hu.pre (fun _ => T))
  | add _ _ h h' => rw [map_add]; exact h.add h'

lemma SmallPR.transport (h : SmallPR s f r) (T : W →ₗ[K] V) :
    SmallPR s (precompose T f) r := by
  obtain ⟨E,hp,hc,hf⟩ := h.out
  exact (smallPR (transport_proper T hp) (transport_mem T hf)).le
    ((transport_size ..).trans hc)

lemma Absolute.quotient [Fintype K] (h : Absolute s K W C)
    (T : W →ₗ[K] V) (ht : Surjective T) : Absolute s K V C := by
  intro X _ _ _ Z hz α _ P H r hc
  obtain ⟨S,hS⟩ := Line.section_exists T
  have he (x : V) : T (S x) = x := hS _ (ht x)
  have ha (x) : Affordable ∅ s (((precompose T).comp Z) x) :=
    ⟨_,SmallPR.transport (hz x).pay T⟩
  obtain ⟨F,hF,hcF,hy⟩ := h _ ha P H r
    (fun a ha x hx => (hc a ha x hx).transport T)
  refine ⟨_,transport_proper S hF,(transport_size ..).trans hcF,
    hy.trans (prob_mono fun a h => ⟨h.1,fun x hx => ?_⟩)⟩
  have hx' := transport_mem S (h.2 x hx)
  have hi : precompose S ((precompose T).comp Z x) = Z x := by
    funext z
    change Z x (fun i => T (S (z i))) = Z x z
    simp only [he]
  rwa [hi] at hx'

lemma ample_pi (K : Type) [Field K] : Ample K (ℕ → K) := by
  intro α _
  let e : α → ℕ := fun i => (Fintype.equivFin α i).val
  have he : Injective e := Fin.val_injective.comp (Fintype.equivFin α).injective
  refine ⟨LinearMap.pi (fun i => LinearMap.proj (e i)),fun f => ⟨extend e f 0,?_⟩⟩
  exact funext fun i => he.extend_apply f 0 i

lemma finite_afford [FiniteDimensional K V] (hi : i ∈ s) (hs : 2 ≤ s.card)
    (hf : Slots K s f) : Affordable ∅ s f := by
  have ht : (s.erase i).Nonempty := by
    rw [← card_pos,card_erase_of_mem hi]
    omega
  obtain ⟨D,hv,_,_,hd⟩ := basis_rows (slice hf hi) ht (hf.cut i)
  have hh := all_cuts hv hf hi hd
  exact ⟨_,smallPR (proper_up hv (erase_ssubset hi)) hh⟩

end BGFixed.Tensor

end

/-! Turning the partition bound for a contracted row into ordinary partition rank. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

def viewDual (K V : Type) [Field K] [AddCommGroup V] [Module K V] :
    Dual K V →ₗ[K] (V → K) where
  toFun a v := a v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma retractDual (K V : Type) [Field K] [AddCommGroup V] [Module K V] :
    ∃ L : (V → K) →ₗ[K] Dual K V, ∀ a : Dual K V, L a = a := by
  obtain ⟨L,hL⟩ := Line.section_exists (viewDual K V)
  refine ⟨L,fun a => LinearMap.ext fun v => ?_⟩
  exact congrFun (hL _ (LinearMap.mem_range_self _ a)) v

lemma finish_row {R : (ι → V) → V → K} (L : (V → K) →ₗ[K] Dual K V)
    (hr : Cost K s R r) (hi : i ∉ s) :
    SmallPR (insert i s) (fun x => L (R x) (x i)) r := by
  induction hr with
  | zero s =>
    have heq : (fun x : ι → V => L ((0 : (ι → V) → V → K) x) (x i)) = 0 := by
      funext; simp
    rw [heq]
    exact short_zero
  | @term s t a g hn hd ha hg =>
    obtain ⟨hs,ht⟩ := notMem_union.mp hi
    have heq : (fun x : ι → V => L (a x • g x) (x i)) =
        a * (fun x => L (g x) (x i)) := by funext; simp
    change SmallPR _ (fun x : ι → V => L (a x • g x) (x i)) _
    rw [heq]
    have hst : s ⊂ insert i (s ∪ t) :=
      Finset.ssubset_of_subset_of_ssubset subset_union_left (ssubset_insert hi)
    refine smallPR_pair ha ?_ hst hn
    have he : insert i (s ∪ t) \ s = t ∪ {i} := by
      rw [insert_sdiff_of_notMem _ hs,union_sdiff_distrib,sdiff_self,
        sdiff_eq_self_of_disjoint hd.symm]
      simp
    rw [he]
    refine Slots.act (F := fun x => L (g x)) (fun v => ?_) (Slots.index K i)
      (disjoint_singleton_right.mpr ht)
    exact hg.post ((LinearMap.proj v).comp ((viewDual K V).comp L))
  | add _ _ h h' =>
    have hh := (h hi).add (h' hi)
    simpa only [Pi.add_apply,map_add,LinearMap.add_apply] using! hh
  | mono _ h ih => exact (ih hi).le h

lemma row_rank (hi : i ∈ s) (hf : Slots K s f)
    (h : Cost K (s.erase i) (row i f) r) : SmallPR s f r := by
  obtain ⟨L,hL⟩ := retractDual K V
  have hh := finish_row L h (notMem_erase i s)
  rw [insert_erase hi] at hh
  have he : (fun x : ι → V => L (row i f x) (x i)) = f := by
    funext x
    have hx : row i f x = hf.lin hi x := by
      funext v
      rw [row,hf.zero_at hi,sub_zero]
      rfl
    rw [hx,hL]
    exact congrArg f (update_eq_self i x)
  rwa [he] at hh

theorem biased_rank [Fintype ι] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    [Fintype V] {g : (ι → V) → ZMod p} (hi : i ∈ s) (hg : Slots (ZMod p) s g)
    (h : scaleF (ZMod p) r ≤ prob (fun y => row i g y = 0)) :
    SmallPR s g (partCost (s.card-1) (Fintype.card ι) * r) := by
  have hx := row_rank hi hg (chen_ye (row_slots hg hi) h)
  rwa [card_erase_of_mem hi] at hx

end BGFixed.Tensor

end

/-! Common physical factors for random subspaces of finite-field forms. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable [Fintype ι] {C d p : ℕ} [Fact p.Prime]

lemma capture_at [Module (ZMod p) V] [Fintype V] (hs : 2 ≤ s.card)
    (h : Absolute s (ZMod p) V C)
    (h₁ : C*partCost (s.card-1) (Fintype.card ι) ≤ d) (h₂ : C ≤ d) :
    Capture s (ZMod p) V d := by
  intro i hi B hB α _ P H r _ hb hr
  let J (a : α) := (H a).comap B.subtype
  have ha (x : B) : Affordable ∅ s (B.subtype x) := finite_afford hi hs (hB _ x.property)
  have hc (a : α) (ha : P a) (x : B) (hx : x ∈ J a) :=
    biased_rank hi (hB _ x.property) (hr _ ha x.val hx)
  obtain ⟨F,hp,hcF,hprob⟩ := h B.subtype ha P J _ hc
  refine ⟨F,hp,?_,?_⟩
  · rw [← mul_assoc] at hcF
    exact hcF.trans (Nat.mul_le_mul h₁ (by omega))
  refine le_trans (mul_le_mul_of_nonneg_left (scale_le.mpr (Nat.mul_le_mul h₂ (by omega)))
    (prob_nn P)) (hprob.trans (prob_mono ?_))
  intro a ha
  exact ⟨ha.1,fun f hf => ha.2 ⟨f,hb _ ha.1 hf⟩ hf⟩

theorem finite_capture (ι : Type) [Fintype ι] [DecidableEq ι] (p d : ℕ) [Fact p.Prime] :
    ∃ C, ∀ n, Captures ι (ZMod p) (Vec p n) d C := by
  obtain ⟨C,_,hc⟩ := all_absolute (ι := ι) (ample_pi (ZMod p)) d
  let f := fun s : Finset ι => C * partCost (s.card-1) (Fintype.card ι)
  refine ⟨max (univ.sup f) C,fun n s hs hn => ?_⟩
  obtain ⟨T,hT⟩ := ample_pi (ZMod p) (Fin n)
  exact capture_at hs (Absolute.quotient (hc s hn) T hT)
    ((le_sup (f := f) (mem_univ s)).trans (le_max_left ..)) (le_max_right ..)

theorem all_capture : Chart.AllCapture :=
  fun p _ _ d _ _ => finite_capture (Fin d) p d

theorem fixed (s : ℕ) (hs : 3 ≤ s) (p : ℕ) [Fact p.Prime] (hp : s < p) :
    GowersFixedAt s p :=
  BGFixed.assemble (fun p _ hp d hd hdp => step_of_fit hd hdp
    (Fit.of_probes (Fit.all_probes (Chart.refinements all_capture)) p hp d hd hdp)) s hs p hp

end BGFixed.Tensor

end
