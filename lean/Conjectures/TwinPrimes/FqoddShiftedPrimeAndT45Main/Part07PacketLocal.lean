import Conjectures.TwinPrimes.FqoddShiftedPrimeAndT45Main.Part06PacketSlice
-- SPDX-License-Identifier: Apache-2.0

-- PacketLocal
-- SpectrumBatch
namespace ShiftFactor
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan} {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ}
namespace Packet
variable (b : Packet true r c n)

def palette : Palette K where
  m := p.count (p.level n)
  I := b.I
  B := b.B
  low := p.width (p.level n)
  high := p.degree (p.level n)
  bound := p.C
  lo := fun i => p.base^i.val*p.width (p.level n)
  hi := fun i => p.C*(p.base^i.val*p.width (p.level n))
  good := fun i P h => by
    change P ∈ band b.H (p.base^i.val*p.width (p.level n)) p.C at h
    obtain ⟨hp,hl,hh,_⟩ := mem_band.mp h
    exact ⟨hp,hl,hh.le⟩
  apart := b.bands.separated
  lower := fun _ => Nat.le_mul_of_pos_left _ (pow_pos p.base_pos _)
  upper := fun i => by
    rw [Plan.degree,←mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right p.base_pos i.isLt.le))
  gap := p.bands_gap _ _
  supply := fun i => (b.bands.mass_bounds i).1
  cap := fun i => (b.bands.mass_bounds i).2
  one := p.cpos

lemma colors : b.palette.u=r.order n := b.number

lemma avoids_shift (P : b.palette.P) : ¬ b.palette.val P ∣ b.H :=
  (b.bands.prime_data (b.palette.color P) _ (b.palette.contains P)).1

def arena (hs : Stage r n) (d : ℕ) : Arena b.palette where
  k := r.quota n
  d := d
  y := b.y
  h := r.cutoff n
  l := r.span n
  half := by
    unfold Regime.cutoff
    have := p.width_pos (p.level n)
    have := b.y_large hs.one
    omega
  large := by
    have := hs.room
    unfold Regime.cutoff Regime.span
    omega
  low := by
    change 4*(p.width (p.level n)/8) ≤ p.width (p.level n)
    omega

end Packet
end
end ShiftFactor

-- Contraction
namespace ShiftFactor.Packet
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Packet true r c n)

include b in
lemma order_limit : r.order n ≤ n :=
  (Nat.le_mul_of_pos_right _ (p.width_pos (p.level n))).trans (b.degrees.1.trans b.limit)

lemma extent (hs : Stage r n) (hc : p.C ≤ r.order n) (d : ℕ) :
    (b.arena hs d).Extent n (r.factor n) := by
  have hu := b.order_limit
  refine ⟨hs.factor_big,hs.n_size,b.colors.le.trans hu,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [b.colors];exact hs.panel_power
  · rw [Arena.plain,b.colors]
    exact Stage.simple_power (r:=r) (n:=n) (hc.trans (r.order_pow n))
  · unfold Arena.J Palette.mult
    rw [b.colors];exact hs.quota_bounds.1
  · unfold Arena.J Palette.mult
    rw [b.colors];exact hs.quota_bounds.2
  · change 1+((majors K b.y (r.span n)).card:ℝ) ≤ _
    have h1 := one_le_pow₀ (n:=61) hs.factor_one
    rw [pow_succ' (r.factor n) 61]
    refine (add_le_add h1 (b.major_size hs)).trans ?_
    rw [←two_mul]
    exact mul_le_mul_of_nonneg_right hs.factor_big (zero_le_one.trans h1)
  · exact r.factor_pow _ 20
  rw [Arena.changing,b.colors]
  exact hs.scaled_spare (hc.trans hu)

lemma contraction (hs : Stage r n) (hc : p.C ≤ r.order n) (d : ℕ)
    (f : Frame K) {t : ℕ} (ht : r.order n*t ≤ n) (x : b.palette.Node) :
    𝔼 θ, ((b.arena hs d).board f).column x t θ ≤
      (((b.arena hs d).J/r.factor n^16)^2)^t*Box.prob b.palette.Line x.2 :=
  (b.extent hs hc d).contract f (by rw [b.colors];exact ht) x

end
end ShiftFactor.Packet

-- Initial
namespace ShiftFactor.Packet
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Packet true r c n)

variable {x y z : b.palette.Node} {A B D E G : Finset b.palette.P} {hs : Stage r n} {d : ℕ}

abbrev collections := b.palette.collections b.y

lemma mem_collection {G : Finset b.palette.P} :
    b.palette.value G ∈ b.S ↔ G ∈ b.collections := by
  change b.palette.value G ∈ picked b.palette.B b.palette.I b.y ↔ _
  rw [b.palette.picked_eq]
  simp only [mem_image,b.palette.value_inj.eq_iff,exists_eq_right,collections]

def emb (x : b.palette.Node) : b.palette.Node :=
  ((b.palette.value x.2*b.D*x.1.1,x.1.2),x.2)

def weightAt (x : b.palette.Node) := fee b.α b.β x.1

lemma weight_le (x : b.palette.Node) : |b.weightAt x| ≤ 1 := b.fee_le _

lemma emb_inj : Function.Injective b.emb := by
  rintro ⟨⟨M,F⟩,A⟩ ⟨⟨N,G⟩,B⟩ h
  simp only [emb,Prod.mk.injEq] at h
  obtain ⟨⟨he,rfl⟩,rfl⟩ := h
  rw [mul_left_cancel₀ (mul_ne_zero (b.palette.nz A) b.profile.factor.ne_zero) he]

def useRow (x : b.palette.Node) := indiv (b.emb x).1

def slots (L : Finset (Finset b.palette.P)) := b.X ×ˢ L

def rowsFor (L : Finset (Finset b.palette.P)) :=
  (b.slots L).filter b.useRow

lemma mem_rowsFor {L : Finset (Finset b.palette.P)} :
    x ∈ b.rowsFor L ↔ x.1 ∈ b.X ∧ x.2 ∈ L ∧ b.useRow x := by
  simp only [rowsFor,slots,mem_filter,mem_product,and_assoc]

def unpack (x y : b.palette.Node) : Point K := (x.1.1,y.1.2)

def rawTerm (x y : b.palette.Node) :=
  b.weightAt x *
    ((∑ t ∈ ball K b.y, weigh (area (b.emb x).1 (b.emb y).1=b.H*t)
      (minor b.phase (t-(b.palette.value x.2-b.palette.value y.2)))) * b.weightAt y)

def starts :=
  ((b.rowsFor b.collections) ×ˢ (b.rowsFor b.collections)).filter fun z =>
    Disjoint z.1.2 z.2.2

lemma mem_starts : (x,y) ∈ b.starts ↔ x ∈ b.rowsFor b.collections ∧
    y ∈ b.rowsFor b.collections ∧ Disjoint x.2 y.2 := by
  simp only [starts,mem_filter,mem_product,and_assoc]

lemma fee_eq (x y : b.palette.Node) :
    b.pairFee (b.unpack x y) (b.unpack y x) = b.weightAt x*b.weightAt y := by
  unfold pairFee weightAt fee unpack
  dsimp only
  ring

lemma tie_emb (x y : b.palette.Node) (t : K[X]) :
    tie b.H b.D (b.palette.value y.2) (b.palette.value x.2) (b.unpack x y) (b.unpack y x) t ↔
      area (b.emb x).1 (b.emb y).1=b.H*t := by
  simp only [tie,input,area,emb,unpack,mul_assoc]
  rw [mul_comm y.1.1 x.1.2,mul_comm x.1.2]
  ring_nf

end
end ShiftFactor.Packet

-- Quadruples
namespace ShiftFactor.Packet
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Packet true r c n)

variable {x y z : b.palette.Node} {A B D E G : Finset b.palette.P} {hs : Stage r n} {d : ℕ}

abbrev PairIndex := b.palette.Node × b.palette.Node

def rawPairs :=
  ((b.slots b.collections) ×ˢ (b.slots b.collections)).filter fun z => Disjoint z.1.2 z.2.2

def originalEdges :=
  ((b.S ×ˢ b.S).filter fun z => IsCoprime z.1 z.2) ×ˢ (b.X ×ˢ b.X)

def uncross (z : b.PairIndex) :=
  ((b.palette.value z.2.2,b.palette.value z.1.2),(b.unpack z.1 z.2,b.unpack z.2 z.1))

lemma uncross_inj : Function.Injective b.uncross := by
  rintro ⟨⟨⟨M,F⟩,B⟩,⟨⟨N,G⟩,A⟩⟩ ⟨⟨⟨M',F'⟩,B'⟩,⟨⟨N',G'⟩,A'⟩⟩ h
  simp only [uncross,unpack,Prod.mk.injEq,b.palette.value_inj.eq_iff] at h
  obtain ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩ := h
  rfl

lemma uncross_mem (z : b.PairIndex) :
    b.uncross z ∈ b.originalEdges ↔ z ∈ b.rawPairs := by
  simp only [uncross,originalEdges,rawPairs,slots,mem_product,mem_filter,b.mem_collection,
    Palette.cop_iff,unpack,X,sources]
  rw [disjoint_comm]
  tauto

lemma uncross_surj (w) (hw : w ∈ b.originalEdges) :
    ∃ z ∈ b.rawPairs, b.uncross z=w := by
  obtain ⟨⟨A,B⟩,⟨M,F⟩,⟨N,G⟩⟩ := w
  have hs : A ∈ b.S ∧ B ∈ b.S := mem_product.mp (mem_filter.mp (mem_product.mp hw).1).1
  have he : b.S=b.collections.image b.palette.value := b.palette.picked_eq b.y
  rw [he] at hs
  obtain ⟨⟨A,hA,rfl⟩,⟨B,hB,rfl⟩⟩ := And.intro (mem_image.mp hs.1) (mem_image.mp hs.2)
  exact ⟨(((M,G),B),((N,F),A)),(b.uncross_mem _).mp hw,rfl⟩

lemma sum_edges :
    b.arcs (minor b.phase)=∑ z ∈ b.originalEdges,
      b.along (minor b.phase) z.1.1 z.1.2 z.2.1 z.2.2 := by
  simp only [originalEdges,sum_product,sum_filter,arcs,separate]

end
end ShiftFactor.Packet

-- CrossWeights
namespace ShiftFactor.Packet
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Packet true r c n)

variable {x y z : b.palette.Node} {A B D E G : Finset b.palette.P} {hs : Stage r n} {d : ℕ}

lemma usable (x : b.palette.Node) (hx : b.weightAt x ≠ 0) :
    b.useRow x ↔ IsCoprime (b.palette.value x.2) x.1.2 ∧ IsCoprime x.1.1 x.1.2 := by
  have h : IsCoprime b.D x.1.2 :=
    b.profile.soft.coprime (b.rough_right hx) b.profile.factor.ne_zero
  simp only [useRow,indiv,emb,IsCoprime.mul_left_iff,h,and_true]

lemma valid_unpack (hx : b.weightAt x ≠ 0) (hy : b.weightAt y ≠ 0) :
    valid (b.palette.value y.2) (b.palette.value x.2) (b.unpack x y) (b.unpack y x) ↔
      b.useRow x ∧ b.useRow y := by
  rw [b.usable x hx,b.usable y hy]
  simp only [valid,cleanPair,unpack]
  tauto

lemma along_unpack (x y : b.palette.Node) :
    b.along (minor b.phase) (b.palette.value y.2) (b.palette.value x.2) (b.unpack x y) (b.unpack y x) =
      weigh (b.useRow x ∧ b.useRow y) (b.rawTerm x y) := by
  unfold along rawTerm
  rw [sum_mul,mul_sum]
  have he (P : Prop) (S : Finset (K[X])) (f : K[X] → ℝ) :
      weigh P (∑ t ∈ S, f t) = ∑ t ∈ S, weigh P (f t) := by
    by_cases h : P
    · simp only [weigh_true h]
    simp only [weigh_false h,sum_const_zero]
  rw [he]
  refine sum_congr rfl fun t _ => ?_
  rw [edge,b.fee_eq,b.tie_emb]
  by_cases hx : b.weightAt x=0
  · simp [hx,weigh]
  by_cases hy : b.weightAt y=0
  · simp [hy,weigh]
  rw [b.valid_unpack hx hy]
  by_cases h : b.useRow x ∧ b.useRow y
  · rw [weigh_true h]
    simp only [h,true_and,weigh]
    split <;> ring
  rw [weigh_false h,weigh_false (fun he => h he.1)]

lemma unpack_mem (hx : x.1 ∈ b.X) (hy : y.1 ∈ b.X) : b.unpack x y ∈ b.X :=
  mem_product.mpr ⟨(mem_product.mp hx).1,(mem_product.mp hy).2⟩

end
end ShiftFactor.Packet

-- Original
namespace ShiftFactor.Packet
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Packet true r c n)

variable {x y z : b.palette.Node} {A B D E G : Finset b.palette.P} {hs : Stage r n} {d : ℕ}

lemma starts_eq :
    b.starts=b.rawPairs.filter (fun z => b.useRow z.1 ∧ b.useRow z.2) := by
  ext z
  simp only [starts,rawPairs,rowsFor,mem_filter,mem_product]
  tauto

theorem arcs_start :
    b.arcs (minor b.phase)=∑ z ∈ b.starts, b.rawTerm z.1 z.2 := by
  rw [b.sum_edges,b.starts_eq,sum_filter]
  symm
  refine sum_bij (fun z _ => b.uncross z) (fun _ hz => (b.uncross_mem _).mpr hz)
    (fun _ _ _ _ he => b.uncross_inj he) ?_ ?_
  · intro w hw
    obtain ⟨z,hz,he⟩ := b.uncross_surj w hw
    exact ⟨z,hz,he⟩
  intro z _
  simp only [uncross,b.along_unpack,weigh]
  split <;> simp_all only

end
end ShiftFactor.Packet

-- PacketExtend
-- Enlarge
namespace ShiftFactor.Packet
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Packet true r c n)

variable {x y z : b.palette.Node} {A B D E G : Finset b.palette.P} {hs : Stage r n} {d : ℕ}

def cohort (hs : Stage r n) (d : ℕ) := b.rowsFor (b.arena hs d).lists

lemma mem_cohort : x ∈ b.cohort hs d ↔
    x.1 ∈ b.X ∧ (b.arena hs d).outer x.2 ∧ b.useRow x := by
  rw [cohort,b.mem_rowsFor,Arena.mem_lists]

lemma pick_row : x.2 ∈ b.collections ↔ (b.arena hs d).picked x.2 :=
  Palette.mem_collections

lemma emb_adjoin (he : Disjoint D x.2) :
    (b.emb (b.palette.adjoin D x)).1.1=b.palette.value D*(b.emb x).1.1 := by
  simp only [emb,Palette.adjoin,Palette.value_join he,mul_assoc]

lemma use_adjoin (he : Disjoint D x.2) :
    b.useRow (b.palette.adjoin D x) ↔ IsCoprime (b.palette.value D) x.1.2 ∧ b.useRow x := by
  rw [useRow,indiv,b.emb_adjoin he,IsCoprime.mul_left_iff]
  rfl

lemma bigger (hm : (b.arena hs d).middle D) (hx : x ∈ b.rowsFor b.collections)
    (he : Disjoint D (b.palette.blockers x)) :
    b.palette.adjoin D x ∈ b.cohort hs d := by
  obtain ⟨h1,h2,h3⟩ := b.mem_rowsFor.mp hx
  obtain ⟨h4,h5⟩ := Palette.clear.mp he
  refine b.mem_cohort.mpr ⟨h1,?_,(b.use_adjoin h4).mpr ⟨h5,h3⟩⟩
  exact (Arena.route_insert hm (b.pick_row.mp h2) h4.symm).1

lemma smaller (hx : x ∈ b.cohort hs d) (hd : D ∈ (b.arena hs d).routes x.2) :
    b.palette.removeFrom D x ∈ b.rowsFor b.collections ∧
    Disjoint D (b.palette.blockers (b.palette.removeFrom D x)) := by
  obtain ⟨h1,h2,h3⟩ := b.mem_cohort.mp hx
  have he : Disjoint D (b.palette.removeFrom D x).2 := sdiff_disjoint.symm
  have ha := b.use_adjoin he
  rw [Palette.adjoin_remove (Arena.route_sub hd)] at ha
  obtain ⟨hp,hu⟩ := ha.mp h3
  exact ⟨b.mem_rowsFor.mpr ⟨h1,Palette.mem_collections.mpr (Arena.route_picked h2 hd),hu⟩,
    Palette.clear.mpr ⟨he,hp⟩⟩

lemma area_adjoin (he : Disjoint D x.2) (hf : Disjoint D y.2) :
    area (b.emb (b.palette.adjoin D x)).1 (b.emb (b.palette.adjoin D y)).1=
    b.palette.value D*area (b.emb x).1 (b.emb y).1 := by
  rw [area,b.emb_adjoin he,b.emb_adjoin hf,area]
  simp only [emb,Palette.adjoin]
  ring

end
end ShiftFactor.Packet

-- AddPairs
namespace ShiftFactor.Packet
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Packet true r c n)

variable {x y z : b.palette.Node} {A B D E G : Finset b.palette.P} {hs : Stage r n} {d : ℕ}

abbrev Augment := Finset b.palette.P × b.PairIndex

def additions (hs : Stage r n) (d : ℕ) :=
  ((b.arena hs d).mids ×ˢ b.starts).filter fun z => Disjoint z.1 (b.palette.forbid z.2)

def resultPairs (hs : Stage r n) (d : ℕ) :=
  ((b.cohort hs d) ×ˢ (b.cohort hs d)).filter fun z => (b.arena hs d).middle (z.1.2 ∩ z.2.2)

def expandPair (z : b.Augment) : b.PairIndex :=
  (b.palette.adjoin z.1 z.2.1,b.palette.adjoin z.1 z.2.2)

def shrinkPair (z : b.PairIndex) : b.Augment :=
  let D := z.1.2 ∩ z.2.2
  (D,b.palette.removeFrom D z.1,b.palette.removeFrom D z.2)

lemma mem_additions : (D,x,y) ∈ b.additions hs d ↔
    (b.arena hs d).middle D ∧ x ∈ b.rowsFor b.collections ∧ y ∈ b.rowsFor b.collections ∧
    Disjoint x.2 y.2 ∧ Disjoint D (b.palette.blockers x) ∧ Disjoint D (b.palette.blockers y) := by
  simp only [additions,mem_filter,mem_product,Arena.mem_mids,b.mem_starts,Palette.forbid,
    disjoint_union_right,and_assoc]

lemma mem_result : (x,y) ∈ b.resultPairs hs d ↔ x ∈ b.cohort hs d ∧ y ∈ b.cohort hs d ∧
    (b.arena hs d).middle (x.2 ∩ y.2) := by
  simp only [resultPairs,mem_filter,mem_product,and_assoc]

lemma common_adjoin (h : Disjoint x.2 y.2) (D : Finset b.palette.P) :
    (b.palette.adjoin D x).2 ∩ (b.palette.adjoin D y).2=D := by
  change (D ∪ x.2) ∩ (D ∪ y.2)=D
  rw [←union_inter_distrib_left,disjoint_iff_inter_eq_empty.mp h,union_empty]

lemma expand_mem {z : b.Augment} (hz : z ∈ b.additions hs d) :
    b.expandPair z ∈ b.resultPairs hs d := by
  obtain ⟨D,x,y⟩ := z
  obtain ⟨hm,hx,hy,h,h1,h2⟩ := b.mem_additions.mp hz
  exact b.mem_result.mpr ⟨b.bigger hm hx h1,b.bigger hm hy h2,by rw [b.common_adjoin h];exact hm⟩

lemma shrink_expand {z : b.Augment} (hz : z ∈ b.additions hs d) :
    b.shrinkPair (b.expandPair z)=z := by
  obtain ⟨D,x,y⟩ := z
  obtain ⟨_,_,_,h,h1,h2⟩ := b.mem_additions.mp hz
  simp only [shrinkPair,expandPair,b.common_adjoin h,
    Palette.remove_adjoin (Palette.clear.mp h1).1,Palette.remove_adjoin (Palette.clear.mp h2).1]

end
end ShiftFactor.Packet

-- RemovePairs
namespace ShiftFactor.Packet
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Packet true r c n)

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
end ShiftFactor.Packet

-- Realization
namespace ShiftFactor.Packet
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Packet true r c n)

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
end ShiftFactor.Packet

-- AddedTerm
namespace ShiftFactor.Packet
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Packet true r c n)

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
end ShiftFactor.Packet

-- Insertion
namespace ShiftFactor.Packet
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Packet true r c n)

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
  simp only [h.cohort_sum hp,Packet.enlarged,sum_image b.emb_inj.injOn,b.nodeWeight_emb,tally]

lemma Realizes.signed (h : b.Realizes S) (hq : (Fintype.card K:ℝ) ≤ r.factor n) :
    |b.inserted hs d id| ≤ S.population*(b.arena hs d).J/r.factor n^11 := by
  rw [h.insertion (by rfl)]
  exact Arena.Scene.form_bound h.enlarged (fun _ _ => b.nodeWeight_le _) hq

lemma Realizes.absolute (h : b.Realizes S) :
    b.inserted hs d (fun t => |t|) ≤ S.population*(b.arena hs d).J*r.factor n^65 := by
  rw [h.insertion (abs_zero)]
  exact Arena.Scene.form_absolute h.enlarged (fun _ _ => b.nodeWeight_le _)

end
end ShiftFactor.Packet
