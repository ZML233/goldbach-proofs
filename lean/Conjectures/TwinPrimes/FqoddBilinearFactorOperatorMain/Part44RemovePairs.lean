import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part43Blockers
-- SPDX-License-Identifier: Apache-2.0

-- RemovePairs
namespace ShiftFactor.Batch
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Batch r c n)

variable {x y z : b.palette.Node} {A B D E G : Finset b.palette.P} {hs : Stage r n} {d : ℕ}

lemma remove_disjoint (x y : b.palette.Node) :
    Disjoint (b.palette.removeFrom (x.2 ∩ y.2) x).2 (b.palette.removeFrom (x.2 ∩ y.2) y).2 := by
  refine disjoint_left.mpr fun p hx hy => ?_
  exact (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hy).1⟩)

lemma small_route (hx : x ∈ b.cohort hs d) (hd : (b.arena hs d).middle D)
    (he : D ⊆ x.2) : D ∈ (b.arena hs d).routes x.2 :=
  Arena.mem_routes.mpr ⟨Palette.cut_of_full (b.mem_cohort.mp hx).2.1.1 hd.1 he,hd⟩

lemma shrink_mem {z : b.PairIndex} (hz : z ∈ b.resultPairs hs d) :
    b.shrinkPair z ∈ b.additions hs d := by
  obtain ⟨x,y⟩ := z
  obtain ⟨hx,hy,hd⟩ := b.mem_result.mp hz
  obtain ⟨h₁,h₂⟩ := b.smaller hx (b.small_route hx hd inter_subset_left)
  obtain ⟨h₃,h₄⟩ := b.smaller hy (b.small_route hy hd inter_subset_right)
  exact b.mem_additions.mpr ⟨hd,h₁,h₃,b.remove_disjoint x y,h₂,h₄⟩

lemma expand_shrink (z : b.PairIndex) : b.expandPair (b.shrinkPair z)=z :=
  Prod.ext (Palette.adjoin_remove inter_subset_left) (Palette.adjoin_remove inter_subset_right)

lemma expanded_sum (hs : Stage r n) (d : ℕ) (F : b.PairIndex → ℝ) :
    ∑ z ∈ b.additions hs d, F (b.expandPair z)=∑ w ∈ b.resultPairs hs d, F w := by
  refine sum_bij (fun z _ => b.expandPair z) (fun _ hz => b.expand_mem hz) ?_
    (fun w hw => ⟨_,b.shrink_mem hw,b.expand_shrink w⟩) (fun _ _ => rfl)
  intro x hx y hy h
  have ht := congrArg b.shrinkPair h
  rwa [b.shrink_expand hx,b.shrink_expand hy] at ht

lemma over_width_empty (hs : Stage r n) (d : ℕ) (hw : (b.arena hs d).reach < d+b.y) :
    b.additions hs d=∅ := by
  apply eq_empty_of_forall_notMem
  intro z hz
  have h := (mem_product.mp (mem_filter.mp (b.expand_mem hz)).1).1
  exact hw.not_ge (b.mem_cohort.mp h).2.1.fits

end
end ShiftFactor.Batch

-- Realization
namespace ShiftFactor.Batch
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Batch r c n)

variable {x y z : b.palette.Node} {A B D E G : Finset b.palette.P} {hs : Stage r n} {d : ℕ}

abbrev FieldScene (hs : Stage r n) (d : ℕ) :=
  (b.arena hs d).Scene n (r.factor n)

structure Realizes (S : b.FieldScene hs d) : Prop where
  left : S.U=(b.arena hs d).s+b.D.natDegree+b.a
  right : S.V=b.j
  shift : S.H=b.H

def enlarged (hs : Stage r n) (d : ℕ) := (b.cohort hs d).image b.emb

def nodeWeight (x : b.palette.Node) :=
  b.weightAt (Function.invFun b.emb x)

lemma nodeWeight_emb (x : b.palette.Node) :
    b.nodeWeight (b.emb x)=b.weightAt x := by
  rw [nodeWeight,Function.leftInverse_invFun b.emb_inj x]

lemma nodeWeight_le (x : b.palette.Node) : |b.nodeWeight x| ≤ 1 := b.weight_le _

variable {b} {S : b.FieldScene hs d}

lemma Realizes.resident (h : b.Realizes S) (hx : x ∈ b.cohort hs d) :
    S.resident (b.emb x) := by
  obtain ⟨hv,hg,hu⟩ := b.mem_cohort.mp hx
  obtain ⟨h1,h2⟩ := mem_product.mp hv
  refine ⟨⟨?_,?_,hu⟩,hg,?_⟩
  · rw [h.left]
    exact mon_product (mon_product (mem_monics.mpr ⟨b.palette.monic x.2,hg.2⟩)
      (mem_monics.mpr ⟨b.profile.factor,rfl⟩) rfl) h1 rfl
  · rw [h.right]
    exact h2
  exact (dvd_mul_right (b.palette.value x.2) b.D).trans (dvd_mul_right _ x.1.1)

lemma Realizes.enlarged (h : b.Realizes S) (x : b.palette.Node) (hx : x ∈ b.enlarged hs d) :
    S.resident x := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact h.resident hy

lemma Realizes.link_zero (h : b.Realizes S) (hx : x ∈ b.cohort hs d)
    (hy : y ∈ b.cohort hs d) (hm : ¬(b.arena hs d).middle (x.2 ∩ y.2)) :
    S.link (b.emb x) (b.emb y)=0 :=
  by_contra fun hn => hm (Arena.Scene.link_ne (h.resident hx) (h.resident hy) hn rfl).1

end
end ShiftFactor.Batch

-- AddedTerm
namespace ShiftFactor.Batch
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Batch r c n)

variable {x y z : b.palette.Node} {A B D E G : Finset b.palette.P} {hs : Stage r n} {d : ℕ}

def tally (S : b.FieldScene hs d) (x y : b.palette.Node) :=
  b.weightAt x*(S.link (b.emb x) (b.emb y)*b.weightAt y)

variable {b} {S : b.FieldScene hs d}

lemma Realizes.tally_add (h : b.Realizes S) (hx : x ∈ b.rowsFor b.collections)
    (hy : y ∈ b.rowsFor b.collections) (ht : Disjoint x.2 y.2)
    (he : Disjoint D (b.palette.blockers x)) (hf : Disjoint D (b.palette.blockers y))
    (hm : (b.arena hs d).middle D) :
    b.tally S (b.palette.adjoin D x) (b.palette.adjoin D y)=b.rawTerm x y := by
  have h1 := h.resident (b.bigger hm hx he)
  have h2 := h.resident (b.bigger hm hy hf)
  have h3 := (Palette.clear.mp he).1
  have h4 := (Palette.clear.mp hf).1
  rw [tally,Arena.Scene.link_expand h1 h2 (b.common_adjoin ht D) hm,h.shift]
  unfold rawTerm
  refine congrArg (b.weightAt x * ·) (congrArg (· * b.weightAt y) ?_)
  refine sum_congr (rfl : ball K b.y=ball K b.y) fun t _ => ?_
  rw [b.area_adjoin h3 h4,mul_left_comm b.H,mul_right_inj' (b.palette.nz D)]
  simp only [emb,Palette.adjoin,union_sdiff_left,sdiff_eq_self_of_disjoint h3.symm,
    sdiff_eq_self_of_disjoint h4.symm]
  rfl

lemma Realizes.expand_eq (h : b.Realizes S) {z : b.Augment} (hz : z ∈ b.additions hs d) :
    b.tally S (b.expandPair z).1 (b.expandPair z).2=b.rawTerm z.2.1 z.2.2 := by
  obtain ⟨D,x,y⟩ := z
  obtain ⟨hm,hx,hy,ht,he,hf⟩ := b.mem_additions.mp hz
  exact h.tally_add hx hy ht he hf hm

end
end ShiftFactor.Batch

-- Insertion
namespace ShiftFactor.Batch
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Batch r c n)

variable {x y z : b.palette.Node} {A B D E G : Finset b.palette.P} {hs : Stage r n} {d : ℕ}

def inserted (hs : Stage r n) (d : ℕ) (φ : ℝ → ℝ) :=
  ∑ z ∈ b.additions hs d, φ (b.rawTerm z.2.1 z.2.2)

variable {b} {S : b.FieldScene hs d}

lemma Realizes.result_sum (h : b.Realizes S) (φ : ℝ → ℝ) :
    b.inserted hs d φ=∑ z ∈ b.resultPairs hs d, φ (b.tally S z.1 z.2) := by
  rw [inserted,←b.expanded_sum]
  exact sum_congr rfl fun _ hz => congrArg φ (h.expand_eq hz).symm

lemma Realizes.cohort_sum (h : b.Realizes S) {φ : ℝ → ℝ} (hp : φ 0=0) :
    b.inserted hs d φ=∑ x ∈ b.cohort hs d, ∑ y ∈ b.cohort hs d, φ (b.tally S x y) := by
  rw [h.result_sum φ,←sum_product (f:=fun z : b.PairIndex => φ (b.tally S z.1 z.2))]
  refine sum_subset (filter_subset _ _) ?_
  rintro ⟨x,y⟩ hz hn
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  have hm : ¬(b.arena hs d).middle (x.2 ∩ y.2) := fun he => hn (b.mem_result.mpr ⟨hx,hy,he⟩)
  rw [tally,h.link_zero hx hy hm,zero_mul,mul_zero,hp]

theorem Realizes.insertion (h : b.Realizes S) {φ : ℝ → ℝ} (hp : φ 0=0) :
    b.inserted hs d φ=∑ x ∈ b.enlarged hs d, ∑ y ∈ b.enlarged hs d,
      φ (b.nodeWeight x*(S.link x y*b.nodeWeight y)) := by
  simp only [h.cohort_sum hp,Batch.enlarged,sum_image b.emb_inj.injOn,b.nodeWeight_emb,tally]

lemma Realizes.signed (h : b.Realizes S) (hq : (Fintype.card K:ℝ) ≤ r.factor n) :
    |b.inserted hs d id| ≤ S.population*(b.arena hs d).J/r.factor n^11 := by
  rw [h.insertion (by rfl)]
  exact Arena.Scene.form_bound h.enlarged (fun _ _ => b.nodeWeight_le _) hq

lemma Realizes.absolute (h : b.Realizes S) :
    b.inserted hs d (fun t => |t|) ≤ S.population*(b.arena hs d).J*r.factor n^65 := by
  rw [h.insertion (abs_zero)]
  exact Arena.Scene.form_absolute h.enlarged (fun _ _ => b.nodeWeight_le _)

end
end ShiftFactor.Batch
