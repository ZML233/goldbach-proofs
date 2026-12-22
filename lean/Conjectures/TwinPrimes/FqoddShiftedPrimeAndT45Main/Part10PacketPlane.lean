import Conjectures.TwinPrimes.FqoddShiftedPrimeAndT45Main.Part09PacketPeak
-- SPDX-License-Identifier: Apache-2.0

-- PacketPlane
-- Translation
namespace ShiftFactor.Packet
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n L : ℕ} (b : Packet false r c n)
  {A U V t s : K[X]}

lemma translate_monic (hv : V ∈ monics K (n+b.y)) (ht : t ∈ ball K b.y) :
    V+b.H*t ∈ monics K (n+b.y) := by
  refine monic_perturb hv ((length_mul b.shift_ne).mpr ?_)
  exact (mem_ball.mp ht).trans_le (by exact_mod_cast
    (show b.y ≤ n+b.y-b.H.natDegree by have := b.shift_le;omega))

def code (A : K[X]) (L : ℕ) (t : K[X]) := tag A L (Polynomial.X^b.y+t)

lemma code_iff (A : K[X]) (L : ℕ) (hs : s ∈ ball K b.y) (ht : t ∈ ball K b.y) :
    b.code A L s = b.code A L t ↔ Agree A b.y L s t := by
  have hm {a : K[X]} (h : a ∈ ball K b.y) :
      (Polynomial.X^b.y+a).Monic ∧ (Polynomial.X^b.y+a).natDegree=b.y :=
    mem_monics.mp (mem_form.mpr ⟨a,mem_degreeLT.mpr (mem_ball.mp h),rfl⟩)
  rw [code,code,tag_iff A L (hm hs).1 (hm ht).1 (hm hs).2 (hm ht).2]
  simp only [Agree,add_sub_add_left_eq_sub]

def index (A : K[X]) (L : ℕ) := tag (b.modulus A) (b.digits L)

lemma index_eq (A : K[X]) (L : ℕ) (hu : U ∈ monics K (n+b.y)) (hv : V ∈ monics K (n+b.y)) :
    b.index A L U = b.index A L V ↔
      b.H*A ∣ U-V ∧ (U-V).degree < ↑(n+b.y-b.digits L) := by
  rw [index,tag_iff _ _ (mem_monics.mp hu).1 (mem_monics.mp hv).1
    (mem_monics.mp hu).2 (mem_monics.mp hv).2,Agree,modulus]
  exact and_congr ((normalize_associated b.H).mul_right A).dvd_iff_dvd_left Iff.rfl

lemma translate_eq (A : K[X]) (L : ℕ) (hu : U ∈ monics K (n+b.y)) (hv : V ∈ monics K (n+b.y))
    (ht : t ∈ ball K b.y) :
    b.index A L (U+b.H*t) = b.index A L (V+b.H*t) ↔ b.index A L U = b.index A L V := by
  rw [b.index_eq _ _ (b.translate_monic hu ht) (b.translate_monic hv ht),b.index_eq _ _ hu hv, add_sub_add_right_eq_sub]

lemma translate_iff (A : K[X]) (L : ℕ) (hu : U ∈ monics K (n+b.y)) (hv : V ∈ monics K (n+b.y))
    (ht : t ∈ ball K b.y) :
    b.index A L U = b.index A L (V+b.H*t) ↔
      ∃ s ∈ ball K b.y, b.code A L s=b.code A L t ∧ U-V=b.H*s := by
  rw [b.index_eq A L hu (b.translate_monic hv ht),←sub_sub]
  have hd : n+b.y-b.digits L-b.H.natDegree=b.y-L := by
    unfold digits;have := b.shift_le;omega
  have he (s) (hs : s ∈ ball K b.y) (hh : U-V=b.H*s) :
      (b.H*A ∣ U-V-b.H*t ∧ (U-V-b.H*t).degree < ↑(n+b.y-b.digits L)) ↔
      b.code A L s=b.code A L t := by
    rw [hh,←mul_sub,mul_dvd_mul_iff_left b.shift_ne,length_mul b.shift_ne,hd,b.code_iff A L hs ht]
    rfl
  constructor
  · intro h
    obtain ⟨z,hz⟩ := h.1
    have hh : U-V=b.H*(A*z+t) := by rw [mul_add,←mul_assoc,←hz,sub_add_cancel]
    have hs : A*z ∈ ball K b.y := by
      have hh' := h.2
      rw [hz,mul_assoc,length_mul b.shift_ne,hd] at hh'
      exact ball_mono (mem_ball.mpr hh') (Nat.sub_le _ _)
    exact ⟨_,ball_add hs ht,(he _ (ball_add hs ht) hh).mp h,hh⟩
  rintro ⟨s,hs,hc,hh⟩
  exact (he _ hs hh).mpr hc

end
end ShiftFactor.Packet

-- Parcel
namespace ShiftFactor.Packet
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Packet false r c n)
  {A P Q : K[X]} {z : K[X] → ℂ}

abbrev Parcel (K : Type) [Field K] := K[X] × Point K
def boxes := b.S ×ˢ b.X
def item (i : Parcel K) := i.1*input b.D i.2
def weights (Q P : K[X]) (z : K[X] → ℂ) (i : Parcel K) :=
  z i.1 * b.rowProduct Q (b.long P) i.2

lemma item_mem (i : Parcel K) (hi : i ∈ b.boxes) : b.item i ∈ monics K (n+b.y) :=
  mon_product (b.mem_pick (mem_product.mp hi).1).1
    (b.input_mem _ (mem_product.mp hi).2) (Nat.add_comm ..)

def ident (A : K[X]) (i : Parcel K) := b.index A (r.span n) (b.item i)
def modify (A t : K[X]) (i : Parcel K) := b.index A (r.span n) (b.item i+b.H*t)

lemma mixture_eq (hs : Stage r n) (ha : A.Monic) (hl : A.natDegree ≤ r.span n) (Q P : K[X])
    (z : K[X] → ℂ) :
    b.mixture A Q P z = pile b.boxes (b.ident A) (b.weights Q P z) := by
  rw [mixture,vector,entries,Motion.blend_pile]
  funext x
  unfold pile
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hb,hx⟩ := mem_product.mp hi
  have ht := spin_tag (mem_monics.mp (b.mem_pick hb).1).1 (b.stamp_unit hs ha hl hb)
    (mem_monics.mp (b.input_mem _ hx)).1 (b.digits (r.span n))
  unfold stamps
  dsimp only;rw [ht];rfl

def budget0 := (Fintype.card K:ℝ)^n*b.Y^2/r.factor n^30000

lemma box_mass [Fintype (Space (b.modulus A) (b.digits (r.span n)))]
    (hs : Stage r n) (ha : A.Monic) (hl : A.natDegree ≤ r.span n) (hz : b.LocalWeight A z)
    (hp : P ∈ upto K (r.cut n)) (Q : K[X]) :
    Motion.sqMass (pile b.boxes (b.ident A) (b.weights Q P z)) ≤ b.budget0 := by
  obtain ⟨hm,hd⟩ := mem_upto.mp hp
  rw [←b.mixture_eq hs ha hl]
  exact b.mixture_mass hs ha hl hz hm.ne_zero hd Q

def wleft (ω : Freq K b.y) (Q P : K[X]) := b.weights Q P (fun B => wave ω (-B))
def wright (ω : Freq K b.y) (Q P : K[X]) := b.weights P Q (wave ω)

def sameCode (A t : K[X]) (i j : Parcel K) :=
  ∃ s ∈ ball K b.y, b.code A (r.span n) s = b.code A (r.span n) t ∧
    b.item i-b.item j=b.H*s

lemma matched (hs : Stage r n) (ha : A.Monic) (hl : A.natDegree ≤ r.span n)
    {ω : Freq K b.y} (hω : kills ω A (b.y-r.span n-A.natDegree))
    (hq : Q ∈ upto K (r.cut n)) (hp : P ∈ upto K (r.cut n)) {t : K[X]} (ht : t ∈ ball K b.y) :
    ‖∑ i ∈ b.boxes, ∑ j ∈ b.boxes,
      if b.sameCode A t i j then b.wleft ω Q P i*b.wright ω Q P j else 0‖ ≤ b.budget0 := by
  let _ := adjoinFinite (b.mod_monic ha)
  have h1 : b.LocalWeight A (fun B => wave ω (-B)) :=
    ⟨fun _ _ => (wave_norm ..).le,fun _ _ _ _ he => by dsimp only;rw [wave_neg,wave_neg,major_phase hω ha.ne_zero he]⟩
  have h2 : b.LocalWeight A (wave ω) :=
    ⟨fun _ _ => (wave_norm ..).le,fun _ _ _ _ he => major_phase hω ha.ne_zero he⟩
  refine matching (v:=b.modify A t)
    (fun i hi j hj => (b.translate_iff A (r.span n) (b.item_mem i hi) (b.item_mem j hj) ht).symm)
    (fun i hi j hj => b.translate_eq A (r.span n) (b.item_mem i hi) (b.item_mem j hj) ht)
    (b.box_mass hs ha hl h1 hp Q) (b.box_mass hs ha hl h2 hq P)

end
end ShiftFactor.Packet

-- Raw
namespace ShiftFactor.Packet
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Packet false r c n)
  {A P Q t : K[X]} {ω : Freq K b.y}

def tranche (ω : Freq K b.y) (Q P : K[X]) (s : K[X]) (i j : Parcel K) : ℂ :=
  if b.item i-b.item j=b.H*s then wave ω s * (b.wleft ω Q P i*b.wright ω Q P j) else 0

def raw (ω : Freq K b.y) (Q P : K[X]) :=
  ∑ s ∈ ball K b.y, ∑ i ∈ b.boxes, ∑ j ∈ b.boxes, b.tranche ω Q P s i j

lemma tranche_eq (ha : A.Monic) (hω : kills ω A (b.y-r.span n-A.natDegree))
    (Q P : K[X]) (ht : t ∈ ball K b.y) (i j : Parcel K) :
    (∑ s ∈ ball K b.y with b.code A (r.span n) s=b.code A (r.span n) t, b.tranche ω Q P s i j) =
      wave ω t * (if b.sameCode A t i j then b.wleft ω Q P i*b.wright ω Q P j else 0) := by
  by_cases h : b.sameCode A t i j
  · rw [ite_eq_left h]
    obtain ⟨s,hs,hc,he⟩ := h
    rw [sum_eq_single_of_mem s (mem_filter.mpr ⟨hs,hc⟩),tranche,ite_eq_left he,
      major_phase hω ha.ne_zero ((b.code_iff _ _ hs ht).mp hc)]
    intro v _ hn
    exact ite_eq_right (fun hv => hn (mul_left_cancel₀ b.shift_ne (hv.symm.trans he)))
  rw [ite_eq_right h,mul_zero]
  refine sum_eq_zero fun v hv => ?_
  obtain ⟨hv,hc⟩ := mem_filter.mp hv
  exact ite_eq_right (fun he => h ⟨v,hv,hc,he⟩)

lemma group_bound (hs : Stage r n) (ha : A.Monic) (hl : A.natDegree ≤ r.span n)
    (hω : kills ω A (b.y-r.span n-A.natDegree))
    (hq : Q ∈ upto K (r.cut n)) (hp : P ∈ upto K (r.cut n)) (x : Space A (r.span n)) :
    ‖∑ s ∈ ball K b.y with b.code A (r.span n) s=x,
        ∑ i ∈ b.boxes, ∑ j ∈ b.boxes, b.tranche ω Q P s i j‖ ≤ b.budget0 := by
  by_cases hx : ∃ t ∈ ball K b.y, b.code A (r.span n) t=x
  · obtain ⟨t,ht,rfl⟩ := hx
    rw [sum_comm]
    have he (i : Parcel K) :
        (∑ s ∈ ball K b.y with b.code A (r.span n) s=b.code A (r.span n) t,
          ∑ j ∈ b.boxes, b.tranche ω Q P s i j) =
        wave ω t * (∑ j ∈ b.boxes,
          if b.sameCode A t i j then b.wleft ω Q P i*b.wright ω Q P j else 0) := by
      rw [sum_comm,mul_sum]
      exact sum_congr rfl fun j _ => b.tranche_eq ha hω Q P ht i j
    simp_rw [he]
    rw [←mul_sum,norm_mul,wave_norm,one_mul]
    exact b.matched hs ha hl hω hq hp ht
  have he : (ball K b.y).filter (fun s => b.code A (r.span n) s=x) = ∅ :=
    eq_empty_of_forall_notMem fun t ht => hx ⟨t,mem_filter.mp ht⟩
  rw [he,sum_empty,norm_zero,budget0]
  have := hs.factor_pos
  positivity

theorem raw_bound (hs : Stage r n) (hm : ω ∈ majors K b.y (r.span n))
    (hq : Q ∈ upto K (r.cut n)) (hp : P ∈ upto K (r.cut n)) :
    ‖b.raw ω Q P‖ ≤ (Fintype.card K:ℝ)^n*b.Y^2/r.factor n^20000 := by
  obtain ⟨A,ha,hω⟩ := mem_majors.mp hm
  obtain ⟨ha,hl⟩ := mem_upto.mp ha
  let _ := adjoinFinite ha
  rw [raw,←sum_fiberwise _ (b.code A (r.span n))]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (fun x _ => b.group_bound hs ha hl hω hq hp x)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  refine trade hs.factor_one (by positivity) (i:=41) ?_ (by decide)
  exact (by exact_mod_cast space_size ha (r.span n) :
    (Fintype.card (Space A (r.span n)):ℝ) ≤ (Fintype.card K:ℝ)^(A.natDegree+r.span n+1)).trans
    (hs.low_count hl)

end
end ShiftFactor.Packet

-- Links
namespace ShiftFactor.Packet
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

abbrev Node (K : Type) [Field K] := K[X] × K[X] × K[X]

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Packet false r c n)
  {A B : K[X]} {z : Node K}

def links (A B : K[X]) :=
  (ball K b.y ×ˢ monics K n ×ˢ monics K n).filter
    (fun z => B*z.2.1-A*z.2.2=b.H*z.1)

lemma mem_links : z ∈ b.links A B ↔ z.1 ∈ ball K b.y ∧ z.2.1 ∈ monics K n ∧
    z.2.2 ∈ monics K n ∧ B*z.2.1-A*z.2.2=b.H*z.1 := by
  simp only [links,mem_filter,mem_product]
  tauto

lemma tiny_multiple {t : K[X]} (ha : A ∈ b.S) (ht : t ∈ ball K b.y) (hd : A ∣ b.H*t) :
    t=0 := by
  have hu := (b.mem_pick ha).2.dvd_of_dvd_mul_left hd
  by_contra hn
  have hh := natDegree_le_of_dvd hu hn
  have he := mem_ball.mp ht
  rw [degree_eq_natDegree hn] at he
  norm_cast at he
  exact he.not_ge ((b.pick_degree ha).symm.le.trans hh)

lemma proj_first (ha : A ∈ b.S) :
    Set.InjOn (fun z : Node K => z.2.1) (b.links A B) := by
  rintro ⟨s,F,G⟩ hs ⟨t,F',G'⟩ ht he
  change F=F' at he
  subst F'
  have h1 : B*F-A*G=b.H*s := (b.mem_links.mp hs).2.2.2
  have h2 : B*F-A*G'=b.H*t := (b.mem_links.mp ht).2.2.2
  have hd : A ∣ b.H*(s-t) := by
    rw [mul_sub,←h1,←h2,sub_sub_sub_cancel_left]
    exact dvd_sub (dvd_mul_right ..) (dvd_mul_right ..)
  have h := b.tiny_multiple ha (ball_sub (b.mem_links.mp hs).1 (b.mem_links.mp ht).1) hd
  change s-t=0 at h
  have hst := sub_eq_zero.mp h
  subst t
  have hg := mul_left_cancel₀ (b.pick_ne ha) (sub_right_injective (h1.trans h2.symm))
  subst G'
  rfl

lemma proj_second (hb : B ∈ b.S) :
    Set.InjOn (fun z : Node K => z.2.2) (b.links A B) := by
  rintro ⟨s,F,G⟩ hs ⟨t,F',G'⟩ ht he
  change G=G' at he
  subst G'
  have h1 : B*F-A*G=b.H*s := (b.mem_links.mp hs).2.2.2
  have h2 : B*F'-A*G=b.H*t := (b.mem_links.mp ht).2.2.2
  have hd : B ∣ b.H*(s-t) := by
    rw [mul_sub,←h1,←h2,sub_sub_sub_cancel_right]
    exact dvd_sub (dvd_mul_right ..) (dvd_mul_right ..)
  have h := b.tiny_multiple hb (ball_sub (b.mem_links.mp hs).1 (b.mem_links.mp ht).1) hd
  change s-t=0 at h
  have hst := sub_eq_zero.mp h
  subst t
  have hf := mul_left_cancel₀ (b.pick_ne hb) (sub_left_injective (h1.trans h2.symm))
  subst F'
  rfl

end
end ShiftFactor.Packet

-- LinkCount
namespace ShiftFactor
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {P : K[X]} {y : ℕ}
namespace Packet
variable {p : Plan} {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Packet false r c n)
  {A B : K[X]}

lemma fixed_mod (ha : A ∈ b.S) (hc : IsCoprime A B) (hp : IsCoprime A P) (hn : P ≠ 0)
    (t : K[X]) :
    ((b.links A B).filter (fun z => z.1=t ∧ P ∣ z.2.1)).card ≤
      Fintype.card K^(n-(b.y+P.natDegree)) := by
  rw [←b.pick_degree ha,←natDegree_mul (b.pick_ne ha) hn]
  refine injected_count (mul_ne_zero (b.pick_ne ha) hn)
    (fun z hz => (b.mem_links.mp (mem_filter.mp hz).1).2.1)
    ((b.proj_first ha).mono (filter_subset _ _)) ?_
  intro z hz u hu
  obtain ⟨hz,ht,hd⟩ := mem_filter.mp hz
  obtain ⟨hu,ht',hd'⟩ := mem_filter.mp hu
  refine hp.mul_dvd (hc.dvd_of_dvd_mul_left ?_) (dvd_sub hd hd')
  have h1 := (b.mem_links.mp hz).2.2.2
  have h2 := (b.mem_links.mp hu).2.2.2
  rw [ht] at h1
  rw [ht'] at h2
  refine ⟨z.2.2-u.2.2,?_⟩
  linear_combination h1-h2

def multiples (A B P : K[X]) :=
  (b.links A B).filter fun z => IsCoprime A P ∧ P ∣ z.2.1 ∧ P ∣ z.1

lemma both_count (ha : A ∈ b.S) (hc : IsCoprime A B) (hy : 2*b.y ≤ n) (hn : P ≠ 0)
    (hl : P.natDegree ≤ b.y) :
    (b.multiples A B P).card ≤ Fintype.card K^(n-2*P.natDegree) := by
  by_cases hp : IsCoprime A P
  · refine (card_cover (T:=(ball K b.y).filter (fun t => P ∣ t))
        (fun t => (b.links A B).filter (fun z => z.1=t ∧ P ∣ z.2.1))
        ?_ (fun t _ => b.fixed_mod ha hc hp hn t)).trans ?_
    · intro z hz
      obtain ⟨h,_,h1,h2⟩ := mem_filter.mp hz
      exact ⟨z.1,mem_filter.mpr ⟨(b.mem_links.mp h).1,h2⟩,mem_filter.mpr ⟨h,rfl,h1⟩⟩
    exact (Nat.mul_le_mul_right _ (divides_ball hn b.y)).trans_eq
      (by rw [←pow_add];congr 1;omega)
  simp [multiples,hp]

end Packet
end
end ShiftFactor

-- LargeLinks
namespace ShiftFactor.Packet
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Packet false r c n)
  {A B : K[X]}

def forbidden (A B : K[X]) (z : Node K) :=
  ¬IsCoprime A z.2.1 ∨ ¬IsCoprime B z.2.2 ∨
  ∃ P : K[X], P.Monic ∧ r.cut n < P.natDegree ∧ P.natDegree ≤ b.y ∧
    IsCoprime A P ∧ P ∣ z.2.1 ∧ P ∣ z.1

lemma projection_rare {I : Type} {T : Finset I} {d : I → K[X]}
    (hs : Stage r n) (ha : A ∈ b.S) (hi : Set.InjOn d T)
    (hm : ∀ z ∈ T, d z ∈ monics K n) :
    (T.filter (fun z => ¬IsCoprime A (d z))).card ≤
      b.y*Fintype.card K^(n-r.cut n) := by
  classical
  let U := largeFactors A (p.width (p.level n))
  refine (card_cover (T:=U) (N:=Fintype.card K^(n-r.cut n))
    (fun P => T.filter (fun z => P ∣ d z)) ?_ ?_).trans
    (Nat.mul_le_mul_right _ ((largeFactors_le (b.pick_ne ha) _).trans_eq (b.pick_degree ha)))
  · intro z hz
    obtain ⟨hz,hn⟩ := mem_filter.mp hz
    obtain ⟨P,hp,h1,h2⟩ := prime_obstruction (b.pick_ne ha) hn
    exact ⟨P,(mem_large (b.pick_ne ha)).mpr ⟨hp,h1,b.pick_large ha hp h1⟩,mem_filter.mpr ⟨hz,h2⟩⟩
  intro P hp
  obtain ⟨hp,_,hd⟩ := (mem_large (b.pick_ne ha)).mp hp
  refine (injected_count hp.2.ne_zero (fun z hz => hm z (mem_filter.mp hz).1)
    (hi.mono (filter_subset _ _)) (fun _ hx _ hy => dvd_sub (mem_filter.mp hx).2 (mem_filter.mp hy).2)
    ).trans (Nat.pow_le_pow_right Fintype.card_pos ?_)
  have := hs.room
  unfold Regime.cut
  omega

def div_fan (A B : K[X]) (k : ℕ) := (monics K k).biUnion (b.multiples A B)

lemma fan_count (ha : A ∈ b.S) (hc : IsCoprime A B) (hy : 2*b.y ≤ n)
    {k : ℕ} (hk : k ∈ Ioc (r.cut n) b.y) :
    (b.div_fan A B k).card ≤ Fintype.card K^(n-r.cut n) := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hk
  refine card_biUnion_le.trans ?_
  have h (P) (hp : P ∈ monics K k) :
      (b.multiples A B P).card ≤ Fintype.card K^(n-2*k) := by
    obtain ⟨hm,rfl⟩ := mem_monics.mp hp
    exact b.both_count ha hc hy hm.ne_zero hu
  refine (sum_le_sum h).trans ?_
  rw [sum_const,smul_eq_mul,monics_card,←pow_add]
  exact Nat.pow_le_pow_right Fintype.card_pos (by omega)

def rare (A B : K[X]) := (b.links A B).filter (b.forbidden A B)

lemma rare_count (hs : Stage r n) (ha : A ∈ b.S) (hb : B ∈ b.S) (hc : IsCoprime A B)
    (hy : 2*b.y ≤ n) :
    (b.rare A B).card ≤ 3*b.y * Fintype.card K^(n-r.cut n) := by
  let R := (b.links A B).filter fun z => ¬IsCoprime A z.2.1
  let S := (b.links A B).filter fun z => ¬IsCoprime B z.2.2
  let T := (Ioc (r.cut n) b.y).biUnion (b.div_fan A B)
  have hr := b.projection_rare hs ha (b.proj_first (B:=B) ha) (fun _ h => (b.mem_links.mp h).2.1)
  have hu := b.projection_rare hs hb (b.proj_second (A:=A) hb) (fun _ h => (b.mem_links.mp h).2.2.1)
  have ht : T.card ≤ b.y*Fintype.card K^(n-r.cut n) := by
    refine card_biUnion_le.trans ((sum_le_sum (fun k hk => b.fan_count ha hc hy hk)).trans ?_)
    rw [sum_const,smul_eq_mul,Nat.card_Ioc]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have he : b.rare A B ⊆ R ∪ (S ∪ T) := by
    intro z hz
    obtain ⟨hz,h⟩ := mem_filter.mp hz
    rcases h with h|h|⟨P,hp,h1,h2,h3⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,h⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hz,h⟩))
    exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr
      ⟨P.natDegree,mem_Ioc.mpr ⟨h1,h2⟩,mem_biUnion.mpr ⟨P,mem_monics.mpr ⟨hp,rfl⟩,
        mem_filter.mpr ⟨hz,h3⟩⟩⟩))
  exact (card_le_card he).trans ((card_union_le _ _).trans
    ((Nat.add_le_add hr ((card_union_le _ _).trans (Nat.add_le_add hu ht))).trans_eq (by ring)))

end
end ShiftFactor.Packet

-- LinkMass
namespace ShiftFactor
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ}
namespace Packet
variable (b : Packet false r c n) {A B : K[X]}

def charge (z : Node K) := tau z.2.1^2*tau z.2.2^2

lemma charge_pos (z : Node K) : 0 ≤ charge z := by unfold charge;positivity

lemma full_charge (hs : Stage r n) (ha : A ∈ b.S) (hb : B ∈ b.S) :
    ∑ z ∈ b.links A B, charge z ≤ (Fintype.card K:ℝ)^n*r.factor n := by
  refine le_trans (sum_two (m:=fun z : Node K => tau z.2.1^2) (n:=fun z => tau z.2.2^2)
    (R:=(Fintype.card K:ℝ)^n*divCost 4 n) ?_ ?_)
    (mul_le_mul_of_nonneg_left (hs.cost (by decide)) (by positivity))
  · simp only [←pow_mul]
    exact pull_moment (b.proj_first ha) (fun _ h => (b.mem_links.mp h).2.1) 4
  simp only [←pow_mul]
  exact pull_moment (b.proj_second hb) (fun _ h => (b.mem_links.mp h).2.2.1) 4

lemma rare_small (hs : Stage r n) (ha : A ∈ b.S) (hb : B ∈ b.S) (hc : IsCoprime A B)
    (hy : 2*b.y ≤ n) :
    (r.factor n^900)^2 * (b.rare A B).card ≤ (Fintype.card K:ℝ)^n := by
  have hz := hs.factor_pos
  have hu : r.cut n ≤ n := (Nat.le_add_left _ _).trans (hs.ap_room.trans (Nat.sub_le _ _))
  have h3 : 3*(b.y:ℝ) ≤ r.factor n^3 := by
    rw [pow_succ]
    gcongr
    · nlinarith [hs.factor_big]
    exact ((Nat.cast_le.mpr b.limit).trans (le_add_of_nonneg_right zero_le_one)).trans hs.n_size
  refine (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (b.rare_count hs ha hb hc hy)) (sq_nonneg _)).trans ?_
  push_cast
  rw [←mul_assoc,←pow_mul]
  have h1 : r.factor n^(900*2)*(3*b.y) ≤ (Fintype.card K:ℝ)^r.cut n := by
    rw [Regime.cut,r.factor_pow]
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
    rw [←pow_add]
    exact pow_le_pow_right₀ hs.factor_one (by decide)
  exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq
    (by rw [←pow_add,Nat.add_sub_of_le hu])

end Packet
end
end ShiftFactor

-- RareCharge
namespace ShiftFactor.Packet
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Packet false r c n)
  {A B : K[X]}

lemma rare_charge (hs : Stage r n) (ha : A ∈ b.S) (hb : B ∈ b.S) (hc : IsCoprime A B)
    (hy : 2*b.y ≤ n) :
    ∑ z ∈ b.rare A B, charge z ≤ (Fintype.card K:ℝ)^n/r.factor n^390 := by
  have hz := hs.factor_pos
  let N := (Fintype.card K:ℝ)^n
  have hn : 0 < N := by unfold N;positivity
  have h1 : (r.factor n^900)^2 * (b.rare A B).card ≤ N*r.factor n^510 :=
    (b.rare_small hs ha hb hc hy).trans (le_mul_of_one_le_right hn.le (one_le_pow₀ hs.factor_one))
  have h2 : N*divCost 8 n ≤ N*r.factor n^510 := mul_le_mul_of_nonneg_left hs.eighth hn.le
  have hh : r.factor n^900 * ∑ z ∈ b.rare A B, charge z ≤ N*r.factor n^510 := by
    refine sum_four (m:=fun z : Node K => tau z.2.1^2) (n:=fun z => tau z.2.2^2)
      (filter_subset (b.forbidden A B) (b.links A B)) h1 ?_ ?_
    · simp only [←pow_mul]
      exact (pull_moment (b.proj_first ha) (fun _ h => (b.mem_links.mp h).2.1) 8).trans h2
    simp only [←pow_mul]
    exact (pull_moment (b.proj_second hb) (fun _ h => (b.mem_links.mp h).2.2.1) 8).trans h2
  rw [show (900:ℕ)=510+390 from rfl,pow_add,mul_assoc,mul_comm N] at hh
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact le_of_mul_le_mul_left hh (by positivity)

def defects (A B : K[X]) :=
  if IsCoprime A B then b.rare A B else b.links A B

lemma overlap_small (hs : Stage r n) (ha : A ∈ b.S) :
    ((b.S.filter fun B => ¬IsCoprime A B).card:ℝ) ≤ b.Y/r.factor n^400 := by
  refine (b.overlap ha).trans ?_
  have h1 : (b.y:ℝ) ≤ r.factor n^1 := by
    rw [pow_one]
    exact ((Nat.cast_le.mpr b.limit).trans (le_add_of_nonneg_right zero_le_one)).trans hs.n_size
  have h2 : r.factor n^100000 ≤ (Fintype.card K:ℝ)^p.width (p.level n) := by
    rw [←r.factor_pow]
    exact pow_le_pow_right₀ r.rq1 hs.room
  have := hs.factor_pos
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left b.Y_pos.le (by positivity) h2)
    (Nat.cast_nonneg _)).trans (trade hs.factor_one b.Y_pos.le h1 (by decide))

lemma size_S : (b.S.card:ℝ) ≤ b.Y := by unfold Y;exact_mod_cast b.set_small

end
end ShiftFactor.Packet

-- DefectCost
namespace ShiftFactor
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section


namespace Packet
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Packet false r c n)
  {A B : K[X]}

lemma row_charge (hs : Stage r n) (ha : A ∈ b.S) (hy : 2*b.y ≤ n) :
    ∑ B ∈ b.S, ∑ z ∈ b.defects A B, charge z ≤
      (Fintype.card K:ℝ)^n*b.Y/r.factor n^389 := by
  let N := (Fintype.card K:ℝ)^n
  have hn : 0 < N := by unfold N; positivity
  have hz := hs.factor_pos
  have hy' := b.Y_pos
  have hh (B) (hb : B ∈ b.S) :
      ∑ z ∈ b.defects A B, charge z ≤
        N/r.factor n^390 + (if ¬IsCoprime A B then N*r.factor n else 0) := by
    unfold defects
    by_cases hc : IsCoprime A B
    · rw [ite_eq_left hc,ite_eq_right (not_not.mpr hc),add_zero]
      exact b.rare_charge hs ha hb hc hy
    rw [ite_eq_right hc,ite_eq_left hc]
    exact le_add_of_nonneg_of_le (by positivity) (b.full_charge hs ha hb)
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right b.size_S (by positivity))
    (mul_le_mul_of_nonneg_right (b.overlap_small hs ha) (by positivity))).trans ?_
  refine le_trans ?_ (add_save (k:=390) (by positivity) hs.factor_big (by decide))
  rw [←mul_div_assoc,mul_comm b.Y]
  refine add_le_add le_rfl ?_
  rw [div_mul_eq_mul_div,←mul_assoc,mul_comm b.Y,mul_comm _ (r.factor n),mul_div_assoc]
  exact trade hs.factor_one (by positivity) (i:=1) (by rw [pow_one]) (by decide)

lemma total_charge (hs : Stage r n) (hy : 2*b.y ≤ n) :
    ∑ A ∈ b.S, ∑ B ∈ b.S, ∑ z ∈ b.defects A B, charge z ≤
      (Fintype.card K:ℝ)^n*b.Y^2/r.factor n^389 := by
  have := b.Y_pos
  have := hs.factor_pos
  refine (sum_le_sum (fun A ha => b.row_charge hs ha hy)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right b.size_S (by positivity)).trans_eq (by ring)

end Packet
end
end ShiftFactor
