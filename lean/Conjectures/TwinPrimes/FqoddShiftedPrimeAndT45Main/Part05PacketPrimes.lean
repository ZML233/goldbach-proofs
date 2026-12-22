import Conjectures.TwinPrimes.FqoddShiftedPrimeAndT45Main.Part01Sheet
-- SPDX-License-Identifier: Apache-2.0

-- PacketPrimes
-- Batch
namespace ShiftFactor
open Polynomial Finset
open scoped Classical
noncomputable section
variable {side : Bool}

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}

structure Packet (side : Bool) (r : Regime p (Fintype.card K)) (c : ℝ) (n : ℕ) where
  a : ℕ
  j : ℕ
  s : K
  h : K[X]
  D : K[X]
  α : K[X] → ℝ
  β : K[X] → ℝ
  profile : Sheet r c n a j s h D α β
  flat : side=false → Flat r n j β
  room : side=true → r.reach n+D.natDegree+a ≤ j
  g : K[X]
  common : Common D (shift s h) g
  I : Finset (Fin (p.count (p.level n)))
  y : ℕ
  number : I.card = r.order n
  limit : y ≤ n
  bands : Segments (shift s h) (p.inventory (shift s h) n) (p.width (p.level n))
    (p.degree (p.level n)) p.C
  occupied : (picked (p.inventory (shift s h) n) I y).Nonempty

namespace Packet
variable {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Packet side r c n)

def H := shift b.s b.h
def X := sources K b.a b.j
def B := p.inventory b.H n
def S := picked b.B b.I b.y
def T := cofactors b.g n b.y
def Q := energy b.X b.s b.h b.D b.α b.β b.S b.T
def target :=
  (Fintype.card K:ℝ)^n*(Fintype.card K:ℝ)^b.y*normP b.g /
    (normP b.D^2*(Fintype.card K:ℝ)^(4*r.loss (r.order n)))

lemma sign_ne : b.s ≠ 0 := b.profile.admissible.2.2.1
lemma shift_ne : b.H ≠ 0 := b.profile.admissible.shift_degree.1
lemma shift_le : b.H.natDegree ≤ n := b.profile.admissible.shift_degree.2

lemma mem_pick {A : K[X]} (ha : A ∈ b.S) : A ∈ monics K b.y ∧ IsCoprime A b.H :=
  let h := b.bands.pick ha
  ⟨mem_monics.mpr ⟨h.1,h.2.1⟩,h.2.2⟩

lemma degrees : r.order n*p.width (p.level n) ≤ b.y ∧
    b.y ≤ r.order n*p.degree (p.level n) := by
  obtain ⟨A,hA⟩ := b.occupied
  obtain ⟨ha,hy⟩ := mem_filter.mp hA
  have hd := b.bands.degree ha
  rwa [b.number,hy] at hd

lemma output_mem (x : Point K) (hx : x ∈ b.X) : output b.s b.h b.D x ∈ monics K n :=
  b.profile.shift_mem _ (mem_product.mp hx).1 _ (mem_product.mp hx).2

lemma input_mem (x : Point K) (hx : x ∈ b.X) : input b.D x ∈ monics K n := by
  obtain ⟨hm,hf⟩ := mem_product.mp hx
  exact mon_product (mon_product (mem_monics.mpr ⟨b.profile.factor,rfl⟩) hm rfl)
    hf (by rw [add_comm b.D.natDegree]; exact b.profile.sizes)

lemma fee_le (x : Point K) : |fee b.α b.β x| ≤ 1 := by
  rw [fee,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (b.profile.short_le _)).trans (b.profile.long_le _)

end Packet
end
end ShiftFactor

-- FromEnergy
namespace ShiftFactor
open Polynomial Finset Filter
open scoped Classical
noncomputable section
variable {side : Bool}

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ}

lemma Packet.extracted_le (b : Packet side r c n) (hq : b.Q ≤ b.target)
    (γ : K[X] → ℝ) (hγ : ∀ F, |γ F| ≤ 1) :
    |extracted b.a b.j b.s b.h b.D b.α b.β b.S γ| ≤
      (Fintype.card K:ℝ)^(b.a+b.j)/(Fintype.card K:ℝ)^(2*r.loss (r.order n)) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  have hc := extracted_cs (α:=b.α) (β:=b.β) b.sign_ne b.common (fun _ h => b.mem_pick h)
    b.profile.shift_mem b.limit hγ
  refine hc.trans ((mul_le_mul_of_nonneg_left hq (by unfold normP;positivity)).trans_eq ?_)
  rw [target,mul_comm 4, pow_mul _ _ 4,mul_comm 2,pow_mul _ _ 2]
  rw [sq_factors (by positivity) (by positivity) (by unfold normP;positivity)
    (by unfold normP;positivity) (by positivity)]
  have hx : (Fintype.card K:ℝ)^n/normP b.D = (Fintype.card K:ℝ)^(b.a+b.j) := by
    rw [normP,div_eq_iff (by positivity),←pow_add]
    exact congrArg ((Fintype.card K:ℝ)^·) (by rw [add_right_comm];exact b.profile.sizes.symm)
  rw [hx]

end
end ShiftFactor

-- Recover
namespace ShiftFactor.Packet
open Finset Polynomial
open scoped Classical
noncomputable section
variable {side : Bool}

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Packet side r c n)
  {A L L' : K[X]} {x : Point K}

def decode (A L : K[X]) := (C b.s⁻¹*(A*L-b.h))/b.D
def layer (A L : K[X]) := b.X.filter fun x => A*L=output b.s b.h b.D x
def live (A : K[X]) := b.T.filter fun L => (b.layer A L).Nonempty
def mult (A L : K[X]) := ((b.layer A L).card : ℝ)

lemma mem_layer : x ∈ b.layer A L ↔ x ∈ b.X ∧ A*L=output b.s b.h b.D x := mem_filter

lemma mem_live : L ∈ b.live A ↔ L ∈ b.T ∧ ∃ x ∈ b.X, A*L=output b.s b.h b.D x := by
  simp only [live,mem_filter,Finset.Nonempty,mem_layer]

lemma decode_eq (e : A*L=output b.s b.h b.D x) : b.decode A L = x.1*x.2 := by
  rw [decode,e,output,shifted,add_sub_cancel_right,←mul_assoc,←map_mul,inv_mul_cancel₀ b.sign_ne,
    map_one,one_mul,mul_assoc,mul_div_cancel_left₀ _ b.profile.factor.ne_zero]

lemma recover (hx : L ∈ b.live A) : A*L=C b.s*(b.D*b.decode A L)+b.h := by
  obtain ⟨_,x,_,he⟩ := (b.mem_live.mp hx)
  rw [b.decode_eq he,he,output,shifted,mul_assoc b.D]

lemma decode_mem (hx : L ∈ b.live A) : b.decode A L ∈ monics K (b.a+b.j) := by
  obtain ⟨_,x,hx,he⟩ := b.mem_live.mp hx
  obtain ⟨hm,hf⟩ := mem_product.mp hx
  rw [b.decode_eq he]
  exact mon_product hm hf rfl

lemma decode_shift (hx : L ∈ b.live A) : A ∣ b.D*b.decode A L-b.H :=
  (affine_dvd b.sign_ne).mp ⟨L,(b.recover hx).symm⟩

lemma decode_unit (ha : A ∈ b.S) (hx : L ∈ b.live A) :
    IsCoprime A b.D ∧ IsCoprime A (b.decode A L) := by
  have hd := b.decode_shift hx
  have he : A ∣ (b.D*b.decode A L)*1-b.H := by rwa [mul_one]
  exact IsCoprime.mul_right_iff.mp (coprime_of_shift (b.mem_pick ha).2 he)

lemma decode_progression (ha : A ∈ b.S) :
    Progression (b.live A) (b.decode A) A (b.a+b.j) := by
  have hn := (mem_monics.mp (b.mem_pick ha).1).1.ne_zero
  refine ⟨hn,fun _ hL => b.decode_mem hL,?_,fun _ hl => (b.decode_unit ha hl).2,?_⟩
  · intro L hL R hR he
    apply mul_left_cancel₀ hn
    rw [b.recover hL,b.recover hR,he]
  intro L hL R hR
  apply (b.decode_unit ha hL).1.dvd_of_dvd_mul_left
  rw [mul_sub,←sub_sub_sub_cancel_right _ _ b.H]
  exact dvd_sub (b.decode_shift hL) (b.decode_shift hR)

lemma mult_le (A L : K[X]) : b.mult A L ≤ tau (b.decode A L) := by
  unfold mult tau
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.fst
  · intro x hx
    obtain ⟨hm,hf⟩ := mem_product.mp (b.mem_layer.mp hx).1
    rw [b.decode_eq (b.mem_layer.mp hx).2]
    have hm' := (mem_monics.mp hm).1
    exact (mem_divs (mul_ne_zero hm'.ne_zero (mem_monics.mp hf).1.ne_zero)).mpr
      ⟨hm',dvd_mul_right ..⟩
  · intro x hx z hz he
    have hn := (mem_monics.mp (mem_product.mp (b.mem_layer.mp hx).1).1).1.ne_zero
    have ht := (b.decode_eq (b.mem_layer.mp hx).2).symm.trans (b.decode_eq (b.mem_layer.mp hz).2)
    rw [←he] at ht
    exact Prod.ext he (mul_left_cancel₀ hn ht)

end
end ShiftFactor.Packet

-- FiberCost
namespace ShiftFactor
open Finset Polynomial
open scoped Classical
noncomputable section
variable {side : Bool}


namespace Packet
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n k : ℕ} (b : Packet side r c n)
  {A B L P : K[X]}

def volume := (Fintype.card K:ℝ)^(b.a+b.j)/(Fintype.card K:ℝ)^b.y

lemma pick_degree (ha : A ∈ b.S) : A.natDegree = b.y := (mem_monics.mp (b.mem_pick ha).1).2
lemma pick_ne (ha : A ∈ b.S) : A ≠ 0 := (mem_monics.mp (b.mem_pick ha).1).1.ne_zero

lemma mult_pos (A L : K[X]) : 0 ≤ b.mult A L := Nat.cast_nonneg _

lemma mult_moment (ha : A ∈ b.S) (hk : k ≠ 0) (hy : b.y*2^k ≤ b.a+b.j) :
    ∑ L ∈ b.T, b.mult A L ^ k ≤ b.volume*divCost k n := by
  have hs : ∑ L ∈ b.live A, b.mult A L^k = ∑ L ∈ b.T, b.mult A L^k := by
    refine sum_subset (filter_subset _ _) fun L hl hn => ?_
    have h0 : b.layer A L = ∅ :=
      not_nonempty_iff_eq_empty.mp fun he => hn (mem_filter.mpr ⟨hl,he⟩)
    rw [mult,h0,card_empty,Nat.cast_zero,zero_pow hk]
  rw [←hs]
  have he := (b.decode_progression ha).moment (k:=k) (by rw [b.pick_degree ha];exact hy)
  rw [normP,b.pick_degree ha] at he
  refine (sum_le_sum fun L _ => pow_le_pow_left₀ (b.mult_pos A L) (b.mult_le A L) k).trans
    (he.trans (mul_le_mul_of_nonneg_left (divCost_mono _ ?_) (by positivity)))
  have := b.profile.sizes
  omega

lemma rare_progression (ha : A ∈ b.S) (hp : P ≠ 0) (hl : b.y + P.natDegree ≤ b.a + b.j) :
    (((b.live A).filter (fun L => P ∣ b.decode A L)).card:ℝ) ≤ b.volume/normP P := by
  have he := (b.decode_progression ha).count hp (by rw [b.pick_degree ha];exact hl)
  rw [normP,b.pick_degree ha] at he
  exact he

end Packet
end
end ShiftFactor

-- CrossPrime
namespace ShiftFactor
open Polynomial Finset
open scoped Classical
noncomputable section
variable {side : Bool}

variable {K : Type} [Field K] {A B D F G H : K[X]}
namespace Packet
variable [Fintype K] [DecidableEq K] {p : Plan} {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ}
  (b : Packet side r c n) {x z : Point K} {L P : K[X]}

lemma left_monic (hx : x ∈ b.X) : x.1.Monic :=
  (mem_monics.mp (mem_product.mp hx).1).1

lemma right_monic (hx : x ∈ b.X) : x.2.Monic :=
  (mem_monics.mp (mem_product.mp hx).2).1

lemma rough_right (hx : fee b.α b.β x ≠ 0) : Rough (avoided r n b.s b.h) x.2 :=
  b.profile.support _ (right_ne_zero_of_mul hx)

lemma cross_eq (hx : x ∈ b.layer A L) (hz : z ∈ b.layer B L) :
    B*input b.D x-A*input b.D z=b.H*(B-A) := by
  have h1 := (b.mem_layer.mp hx).2
  have h2 := (b.mem_layer.mp hz).2
  unfold output shifted at h1 h2
  rw [←affine b.sign_ne] at h1 h2
  apply mul_left_cancel₀ (C_ne_zero.mpr b.sign_ne)
  unfold input H
  linear_combination -B*h1 + A*h2

lemma obstruction (hx : x ∈ b.X) (hz : z ∈ b.X)
    (h1 : fee b.α b.β x ≠ 0) (h2 : fee b.α b.β z ≠ 0) (hn : ¬cleanPair x z) :
    ∃ P, primeP P ∧ P ∣ x.1*x.2 ∧ P ∣ z.1*z.2 ∧ ¬P ∣ b.H ∧ r.barrier (r.order n) < P.natDegree := by
  have hp {P : K[X]} (hP : primeP P) {x : Point K} (h : fee b.α b.β x ≠ 0) (hd : P ∣ x.2) :
      (¬P ∣ b.H) ∧ r.barrier (r.order n) < P.natDegree := by
    have hu := b.rough_right h
    exact ⟨fun hh => hu _ ((mem_obstacle b.shift_ne).mpr ⟨hP,Or.inr hh⟩) hd,
      hu.large b.shift_ne hP hd⟩
  rcases not_and_or.mp hn with hn|hn
  · obtain ⟨P,hP,ha,hd⟩ := prime_obstruction (b.left_monic hx).ne_zero hn
    exact ⟨P,hP,dvd_mul_of_dvd_left ha _,dvd_mul_of_dvd_right hd _,hp hP h2 hd⟩
  obtain ⟨P,hP,ha,hd⟩ := prime_obstruction (b.left_monic hz).ne_zero hn
  exact ⟨P,hP,dvd_mul_of_dvd_right hd _,dvd_mul_of_dvd_left ha _,hp hP h1 hd⟩

lemma obstruction_dvd (hx : x ∈ b.layer A L) (hz : z ∈ b.layer B L)
    (h1 : fee b.α b.β x ≠ 0) (h2 : fee b.α b.β z ≠ 0) (hn : ¬cleanPair x z) :
    ∃ P, primeP P ∧ P ∣ B-A ∧ r.barrier (r.order n) < P.natDegree ∧ P ∣ b.decode A L := by
  obtain ⟨P,hP,hx',hz',hh,hl⟩ :=
    b.obstruction (b.mem_layer.mp hx).1 (b.mem_layer.mp hz).1 h1 h2 hn
  have ht := b.cross_eq hx hz
  simp only [input,mul_assoc b.D] at ht
  rw [b.decode_eq (b.mem_layer.mp hx).2]
  exact ⟨P,hP,prime_shift_diff hP ht (dvd_mul_of_dvd_right hx' _) (dvd_mul_of_dvd_right hz' _) hh,
    hl,hx'⟩

end Packet
end
end ShiftFactor

-- Force
namespace ShiftFactor
open Finset Polynomial
open scoped Classical
noncomputable section
variable {side : Bool}

variable {K : Type} [Field K] {D H g X : K[X]}
namespace Packet
variable [Fintype K] [DecidableEq K] {p : Plan} {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ}
  (b : Packet side r c n) {A B L P : K[X]} {x z : Point K}

def step := b.D/b.g
lemma step_monic : b.step.Monic := (quotient_monic b.profile.factor b.common.monic b.common.left).1
lemma step_deg : b.g.natDegree+b.step.natDegree=b.D.natDegree :=
  (quotient_monic b.profile.factor b.common.monic b.common.left).2.1

lemma force_diff (hx : x ∈ b.layer A L) (hz : z ∈ b.layer B L) : b.step ∣ B-A := by
  apply b.common.forces
  rw [show shift b.s b.h = b.H from rfl,←b.cross_eq hx hz]
  have ht (x : Point K) : b.D ∣ input b.D x :=
    (dvd_mul_right _ _).trans (dvd_mul_right ..)
  exact dvd_sub (dvd_mul_of_dvd_right (ht _) _) (dvd_mul_of_dvd_right (ht _) _)

lemma set_small : b.S.card ≤ Fintype.card K ^ b.y := by
  rw [←monics_card]
  exact card_le_card fun _ hA => (b.mem_pick hA).1

lemma class_small {R : K[X]} (hr : R ≠ 0) (A : K[X]) (hy : R.natDegree ≤ b.y) :
    ((b.S.filter (fun B => R ∣ B-A)).card:ℝ) ≤ (Fintype.card K:ℝ)^b.y/normP R := by
  have hc : (b.S.filter (fun B => R ∣ B-A)).card ≤ Fintype.card K^(b.y-R.natDegree) := by
    refine class_bound_count hr (fun _ h => (b.mem_pick (mem_filter.mp h).1).1) ?_
    intro F hf G hg
    rw [←sub_sub_sub_cancel_right F G A]
    exact dvd_sub (mem_filter.mp hf).2 (mem_filter.mp hg).2
  refine (by exact_mod_cast hc : _ ≤ (Fintype.card K:ℝ)^(b.y-R.natDegree)).trans ?_
  rw [normP,le_div_iff₀ (by positivity),←pow_add,Nat.sub_add_cancel hy]

lemma step_pairs (A : K[X]) (hy : b.D.natDegree ≤ b.y) :
    ((b.S.filter (fun B => b.step ∣ B-A)).card:ℝ) ≤
      (Fintype.card K:ℝ)^b.y*normP b.g/normP b.D := by
  have he := b.step_deg
  refine (b.class_small b.step_monic.ne_zero A (by omega)).trans_eq ?_
  rw [normP,normP,normP,←he,pow_add]
  field_simp

lemma diff_le (ha : A ∈ b.S) (hb : B ∈ b.S) : (B-A).natDegree ≤ b.y := by
  exact natDegree_sub_le .. |>.trans (max_le (b.pick_degree hb).le (b.pick_degree ha).le)

end Packet
end
end ShiftFactor

-- Cover
namespace ShiftFactor
open Finset Polynomial
open scoped Classical
noncomputable section
variable {side : Bool}

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {P F : K[X]} {w : ℕ}
namespace Packet
variable {p : Plan} {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ}
  (b : Packet side r c n) {A B L P : K[X]}

lemma pick_large (ha : A ∈ b.S) (hp : primeP P) (hd : P ∣ A) :
    p.width (p.level n) ≤ P.natDegree := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
  obtain ⟨i,hi,he⟩ := hp.2.prime.exists_mem_finset_dvd hd
  have ht := (ExtractAux.mem_choices.mp hv).1 i hi
  have hm := b.bands.primes i _ ht
  have heq := ExtractAux.eq_of_prime_dvd hp.1 hm.1 hm.2 hp.2.not_isUnit he
  rw [heq]
  exact (b.bands.prime_data _ _ ht).2.1

lemma overlap (ha : A ∈ b.S) :
    ((b.S.filter fun B => ¬IsCoprime A B).card:ℝ) ≤
      b.y*((Fintype.card K:ℝ)^b.y/(Fintype.card K:ℝ)^p.width (p.level n)) := by
  let U := largeFactors A (p.width (p.level n))
  have hs : b.S.filter (fun B => ¬IsCoprime A B) ⊆
      U.biUnion (fun P => b.S.filter (fun B => P ∣ B)) := by
    intro B hB
    obtain ⟨hb,hn⟩ := mem_filter.mp hB
    obtain ⟨P,hp,hd,he⟩ := prime_obstruction (b.pick_ne ha) hn
    exact mem_biUnion.mpr ⟨P,(mem_large (b.pick_ne ha)).mpr ⟨hp,hd,b.pick_large ha hp hd⟩,
      mem_filter.mpr ⟨hb,he⟩⟩
  have hlt : (U.card:ℝ) ≤ b.y := by
    exact_mod_cast
      ((largeFactors_le (b.pick_ne ha) _).trans_eq (b.pick_degree ha))
  have hq : 1 ≤ (Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos (α:=K)
  refine le_trans (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)) ?_
  rw [Nat.cast_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hlt (by positivity))
  rw [←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun P hP => ?_
  obtain ⟨hp,hd,hle⟩ := (mem_large (b.pick_ne ha)).mp hP
  have hu := b.class_small hp.2.ne_zero 0
    ((natDegree_le_of_dvd hd (b.pick_ne ha)).trans_eq (b.pick_degree ha))
  simp only [sub_zero,normP] at hu
  exact hu.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ hq hle))

end Packet
end
end ShiftFactor

-- PairSums
namespace ShiftFactor.Packet
open Polynomial Finset
open scoped Classical
noncomputable section
variable {side : Bool}

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ} (b : Packet side r c n)
  {A B L P : K[X]}

def pairFee (x z : Point K) := fee b.α b.β x * fee b.α b.β z

def localSum (A B L : K[X]) (R : Point K → Point K → Prop) :=
  ∑ x ∈ b.layer A L, ∑ z ∈ b.layer B L, if R x z then b.pairFee x z else 0

def cleanTotal (A B : K[X]) := ∑ L ∈ b.T, b.localSum A B L cleanPair
def dirty (A B L : K[X]) := b.localSum A B L fun x z => ¬ cleanPair x z
def dirtyTotal (A B : K[X]) := ∑ L ∈ b.T, b.dirty A B L
def allTotal (A B : K[X]) := ∑ L ∈ b.T, collision b.X b.s b.h b.D A B L b.α b.β

lemma pairFee_le (x z : Point K) : |b.pairFee x z| ≤ 1 := by
  rw [pairFee,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (b.fee_le _)).trans (b.fee_le _)

lemma localSum_le (A B L : K[X]) (R : Point K → Point K → Prop) :
    |b.localSum A B L R| ≤ b.mult A L*b.mult B L := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ b.layer A L, ∑ _z ∈ b.layer B L, (1:ℝ) := by
      refine sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
      split
      · exact b.pairFee_le x z
      norm_num
    _ = _ := by simp [mult]

lemma localSum_ne {R : Point K → Point K → Prop} (hn : b.localSum A B L R ≠ 0) :
    ∃ x ∈ b.layer A L, ∃ z ∈ b.layer B L, R x z ∧ fee b.α b.β x ≠ 0 ∧ fee b.α b.β z ≠ 0 := by
  obtain ⟨x,hx,h⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨z,hz,he⟩ := exists_ne_zero_of_sum_ne_zero h
  refine ⟨x,hx,z,hz,?_⟩
  split at he
  · exact ⟨by assumption,mul_ne_zero_iff.mp he⟩
  exact (he rfl).elim

lemma all_local (A B L : K[X]) :
    collision b.X b.s b.h b.D A B L b.α b.β =
      b.localSum A B L (fun _ _ => True) := by
  unfold localSum collision layer pairFee
  simp only [ite_true]
  rw [←sum_mul_sum,sum_filter,sum_filter]

lemma local_split (A B : K[X]) : b.allTotal A B = b.cleanTotal A B + b.dirtyTotal A B := by
  rw [allTotal,cleanTotal,dirtyTotal,←sum_add_distrib]
  refine sum_congr rfl fun L _ => ?_
  rw [b.all_local,dirty,localSum,localSum,localSum,←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [←sum_add_distrib]
  exact sum_congr rfl fun z _ => by by_cases h : cleanPair x z <;> simp [h]

lemma all_le (ha : A ∈ b.S) (hb : B ∈ b.S) (hy : b.y*4 ≤ b.a+b.j) :
    |b.allTotal A B| ≤ b.volume*divCost 2 n := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum ?_).trans (sum_two (b.mult_moment ha (by decide : (2:ℕ) ≠ 0) hy)
    (b.mult_moment hb (by decide) hy))
  intro L _
  rw [b.all_local]
  exact b.localSum_le ..

lemma dirty_force (hn : b.dirtyTotal A B ≠ 0) : b.step ∣ B-A := by
  obtain ⟨L,_,hl⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨x,hx,z,hz,_⟩ := b.localSum_ne (R:=fun x z => ¬cleanPair x z) hl
  exact b.force_diff hx hz

end
end ShiftFactor.Packet
