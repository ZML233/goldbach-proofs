import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part16Uniform
import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part41GoodForm
-- SPDX-License-Identifier: Apache-2.0

-- Initial
namespace ShiftFactor.Batch
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Batch r c n)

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
end ShiftFactor.Batch

-- Quadruples
namespace ShiftFactor.Batch
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Batch r c n)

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
end ShiftFactor.Batch

-- CrossWeights
namespace ShiftFactor.Batch
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Batch r c n)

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
end ShiftFactor.Batch

-- Original
namespace ShiftFactor.Batch
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Batch r c n)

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
end ShiftFactor.Batch

-- LinkValue
namespace ShiftFactor.Arena.Scene
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {n : ℕ} {Z R : ℝ} {b : a.Scene n Z} {f : Frame K} {P Q L w v u : Point K}
  {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P} {g : K[X]} {F : Frame K → T.Labels → ℝ}

lemma area_local (hp : b.point P) (h : b.together P Q) {t : K[X]}
    (he : area P Q=b.H*t) :
    area (first K) (b.locate P Q)=t := by
  have hh := hp.lift_area (b.locate P Q)
  rw [hp.lift_locate h.dvd] at hh
  rw [area_first]
  exact mul_left_cancel₀ b.nz (hh.symm.trans he)

lemma link_ne (hx : b.resident x) (_hy : b.resident y)
    (hl : b.link x y ≠ 0) (hd : x.2 ∩ y.2=D) :
    a.middle D ∧ ∃ t ∈ ball K a.y, area x.1 y.1=b.H*(T.value D*t) := by
  have h : b.together x.1 y.1 := by_contra fun hh => hl (link_off hh)
  rw [link,weigh_true h] at hl
  have he : a.linked D (rooted x.2) (b.nodeAt x.1 y) := linked_of_share (entry_adj hl) hd
  refine ⟨(mem_routes.mp he.1).2,?_⟩
  obtain ⟨s,hs,hr⟩ := h
  have ht := area_local hx.pt ⟨_,hs,hr⟩ hr
  have hv : T.value D ∣ s := by rw [←ht];exact he.2.2
  obtain ⟨t,rfl⟩ := hv
  exact ⟨t,unmul_ball (T.nz _) hs (route_degree he.1).ge,hr⟩

lemma link_of_t (hx : b.resident x) (hy : b.resident y)
    (hd : x.2 ∩ y.2=D) (hm : a.middle D) {t : K[X]} (ht : t ∈ ball K a.y)
    (he : area x.1 y.1=b.H*(T.value D*t)) :
    b.link x y=minorWave K a.y a.l (t-(T.value (x.2 \ D)-T.value (y.2 \ D))) := by
  have h₁ : D ∈ a.routes x.2 := mem_routes.mpr
    ⟨Palette.cut_of_full hx.list.1 hm.1 (hd ▸ inter_subset_left),hm⟩
  have h₂ : D ∈ a.routes y.2 := mem_routes.mpr
    ⟨Palette.cut_of_full hy.list.1 hm.1 (hd ▸ inter_subset_right),hm⟩
  have hn : b.together x.1 y.1 := ⟨_,mul_ball ht (route_degree h₁).le,he⟩
  have hu := area_local hx.pt hn he
  have hl : a.adjacent (rooted x.2) (b.nodeAt x.1 y) := by
    change a.linked (x.2 ∩ y.2) _ _
    rw [hd]
    exact ⟨h₁,h₂,⟨t,hu⟩⟩
  rw [link,weigh_true hn,hl.eq hd,kernel,phaseAt]
  simp only [nodeAt,hu,mul_div_cancel_left₀ _ (T.nz D)]

end
end ShiftFactor.Arena.Scene

-- LinkExpand
namespace ShiftFactor.Arena.Scene
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {n : ℕ} {Z R : ℝ} {b : a.Scene n Z} {f : Frame K} {P Q L w v u : Point K}
  {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P} {g : K[X]} {F : Frame K → T.Labels → ℝ}

theorem link_expand (hx : b.resident x) (hy : b.resident y)
    (hd : x.2 ∩ y.2=D) (hm : a.middle D) :
    b.link x y=∑ t ∈ ball K a.y, weigh (area x.1 y.1=b.H*(T.value D*t))
      (minorWave K a.y a.l (t-(T.value (x.2 \ D)-T.value (y.2 \ D)))) := by
  by_cases h : ∃ t ∈ ball K a.y, area x.1 y.1=b.H*(T.value D*t)
  · obtain ⟨t,ht,he⟩ := h
    rw [sum_eq_single_of_mem t ht]
    · rw [weigh_true he,link_of_t hx hy hd hm ht he]
    exact fun u _ hn => weigh_false (fun hu => hn (mul_left_cancel₀ (T.nz _)
      (mul_left_cancel₀ b.nz (hu.symm.trans he)))) _
  rw [sum_eq_zero (fun t ht => weigh_false (fun he => h ⟨t,ht,he⟩) _)]
  exact by_contra fun hn => h (link_ne hx hy hn hd).2

end
end ShiftFactor.Arena.Scene
