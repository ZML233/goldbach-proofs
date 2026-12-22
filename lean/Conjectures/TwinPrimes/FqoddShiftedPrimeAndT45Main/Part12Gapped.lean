import Conjectures.TwinPrimes.FqoddShiftedPrimeAndT45Main.Part08PacketMinor
import Conjectures.TwinPrimes.FqoddShiftedPrimeAndT45Main.Part11PacketMajor
import Conjectures.TwinPrimes.FqoddShiftedPrimeAndT45Main.Part04TwinLocal
import Conjectures.TwinPrimes.FqoddShiftedPrimeAndT45Main.Part03Zone
import Conjectures.TwinPrimes.FqoddShiftedPrimeAndT45Main.Part02LowerOrder
import Conjectures.TwinPrimes.FqoddShiftedPrimeAndT45Main.Part01Sheet
-- SPDX-License-Identifier: Apache-2.0

-- Gapped
namespace ShiftFactor
open Polynomial Finset Filter ExtractAux
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n a j z : ℕ} {s : K} {h H A B D F : K[X]}
  {α β : K[X] → ℝ} {lam : Bool}

def Clear (r : Regime p (Fintype.card K)) (n : ℕ) (H : K[X]) (α : K[X] → ℝ) :=
  ∀ M, α M ≠ 0 → Rough (obstacle H (r.barrier (r.order n))) M ∧
    ∀ i : Fin (p.count (p.level n)), ∀ P ∈ p.inventory H n i, ¬ P ∣ M

structure Gapped (r : Regime p (Fintype.card K)) (c : ℝ) (n a j : ℕ)
    (s : K) (h : K[X]) (α β : K[X] → ℝ) : Prop where
  shape_ok : shape 0 n 0 s h
  minA : c*n ≤ (a:ℝ)
  minJ : c*n ≤ (j:ℝ)
  sizes : a+j=n
  gap : r.reach n+a ≤ j
  left : ∀ M, |α M| ≤ 1
  right : ∀ F, |β F| ≤ 1
  left_clear : Clear r n (shift s h) α
  right_clear : Clear r n (shift s h) β
  oscillation : Flat r n a α ∨ Flat r n j β

lemma Clear.free (hα : Clear r n H α) {I : Finset (Fin (p.count (p.level n)))} {y : ℕ}
    (hA : A ∈ picked (p.inventory H n) I y) (hF : α F ≠ 0) : IsCoprime A F := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_filter.mp hA).1
  refine IsCoprime.prod_left fun i hi => ?_
  have hp := (mem_choices.mp hu).1 i hi
  exact (mem_band.mp hp).1.2.coprime_iff_not_dvd.mpr ((hα _ hF).2 i _ hp)

namespace Gapped
variable (g : Gapped r c n a j s h α β)
include g

lemma direct : Sheet r c n a j s h 1 α β := by
  refine ⟨g.shape_ok,g.minA,g.minJ,monic_one,by simp,?_,by simpa using g.sizes,
    g.left,g.right,fun _ hF => (g.right_clear _ hF).1⟩
  exact fun _ hp hd => False.elim (hp.2.not_isUnit (isUnit_of_dvd_one hd))

lemma reverse : Sheet r c n j a s h 1 β α := by
  refine ⟨g.shape_ok,g.minJ,g.minA,monic_one,by simp,?_,by simpa [add_comm] using g.sizes,
    g.right,g.left,fun _ hF => (g.left_clear _ hF).1⟩
  exact fun _ hp hd => False.elim (hp.2.not_isUnit (isUnit_of_dvd_one hd))

end Gapped

end
end ShiftFactor

-- FieldStage
namespace ShiftFactor
open Polynomial Finset Filter ExtractAux
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n a j z : ℕ} {s : K} {h H A B D F : K[X]}
  {α β : K[X] → ℝ} {lam : Bool}

structure FieldStage (r : Regime p (Fintype.card K)) (n : ℕ) : Prop extends WideStage r n where
  full : ∀ H : K[X], H ≠ 0 → H.natDegree ≤ n →
    Coverage H (p.inventory H n) (n/2) (n-n/2) p.η p.gain

theorem Regime.field_ready (r : Regime p (Fintype.card K)) :
    ∀ᶠ n : ℕ in atTop, FieldStage r n := by
  filter_upwards [r.after, p.supplies K (show (0:ℝ) < 1/4 by norm_num),
    eventually_ge_atTop 2] with n hs ht hn
  refine ⟨hs,fun H h0 hD => ht H h0 hD _ _ (by omega) ?_ ?_⟩
  · have hh : (n:ℝ) ≤ 4*↑(n/2) := by exact_mod_cast (show n ≤ 4*(n/2) by omega)
    linarith
  · have hh : (n:ℝ) ≤ 4*↑(n-n/2) := by exact_mod_cast (show n ≤ 4*(n-n/2) by omega)
    linarith

def Screened (r : Regime p (Fintype.card K)) (n : ℕ) (H : K[X]) (α : K[X] → ℝ) :=
  ∀ M, α M ≠ 0 → Rough (obstacle H (r.zone n)) M

lemma small_sub_obstacle (hH : H ≠ 0) (d : ℕ) : smallPrimes K d ⊆ obstacle H d := by
  intro P hp
  obtain ⟨h1,h2⟩ := mem_smallPrimes.mp hp
  exact (mem_obstacle hH).mpr ⟨h1,.inl h2⟩

namespace FieldStage
variable (t : FieldStage r n)
include t

lemma tests (hH : H ≠ 0) (hd : H.natDegree ≤ n) :
    Twin.Tests H (smallPrimes K (r.zone n)) (univ.biUnion (p.inventory H n)) n
      (r.zone n) (r.depth n) := by
  have hc := t.full H hH hd
  obtain ⟨_,_,box,_,_⟩ := hc.admissible
  refine ⟨small_primeSet K _,?_,box.unramified,fun _ hp =>
    le_trans (by norm_num) (box.big _ hp),fun _ hp => (mem_smallPrimes.mp hp).2,
    t.fits (by omega)⟩
  intro P hp
  refine mem_smallPrimes.mpr ⟨box.prime _ hp,?_⟩
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
  exact ((p.has_segments hc).prime_data i _ hi).2.2.trans t.layer

lemma clear (hH : H ≠ 0) (hd : H.natDegree ≤ n) (hα : Screened r n H α) :
    Clear r n H α := by
  intro M hm
  have he := hα M hm
  refine ⟨fun P hp => he P ?_,fun i P hp => he P ?_⟩
  · rw [mem_obstacle hH] at hp ⊢
    exact ⟨hp.1,hp.2.imp_left (fun h => h.trans t.barrier)⟩
  exact small_sub_obstacle hH _ ((t.tests hH hd).sub
    (mem_biUnion.mpr ⟨i,mem_univ _,hp⟩))

lemma few_missing (hH : H ≠ 0) (hd : H.natDegree ≤ n) :
    ((Twin.missed H (r.zone n) n (p.inventory H n) (r.order n)).card:ℝ) ≤
      2*(Fintype.card K:ℝ)^n / ((r.zone n:ℝ)+1) *
        ((p.unit:ℝ)^2 * (n:ℝ)^(-(1:ℝ)/2+p.ε)) := by
  exact (Twin.all_missed (t.full H hH hd) (t.tests hH hd) t.rank (r.order n)).trans
    (mul_le_mul_of_nonneg_left (p.decay_one t.pos rfl (r.enough n)) (by positivity))

end FieldStage

end
end ShiftFactor

-- LocalSavings
namespace ShiftFactor
open Polynomial Finset Filter ExtractAux
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n a j z : ℕ} {s : K} {h H A B D F : K[X]}
  {α β : K[X] → ℝ} {lam : Bool}

def StrongAP (r : Regime p (Fintype.card K)) (n j : ℕ) (f : K[X] → ℝ) :=
  Uniform f j (n+r.limit n)
    ((Fintype.card K:ℝ)^j/(Fintype.card K:ℝ)^(r.limit n+r.order n^3))

namespace FieldStage
open Avoid
variable (t : FieldStage r n) {J : Finset (K[X])}
include t

lemma expense (hs : J ⊆ smallPrimes K (r.zone n)) :
    Real.exp (2*∑ v ∈ indices (smallPrimes K (r.zone n)) J, cost v) ≤
      r.factor n^12 := by
  refine le_trans (Real.exp_le_exp.mpr ?_) t.exponent_bound
  linarith only [total hs,Twin.mass_small K (r.zone n)]

lemma count (hs : J ⊆ smallPrimes K (r.zone n)) :
    ((Sieve.support (indices (smallPrimes K (r.zone n)) J) (r.depth n)).card:ℝ) ≤
      (Fintype.card K:ℝ)^r.limit n*r.factor n^12 := by
  have ht := one_le_pow₀ r.rq1 (n:=r.zone n)
  rw [Regime.limit,mul_comm (r.depth n),pow_mul]
  refine (Bonferroni.count (w:=cost) (fun _ _ => cost_nonneg _) ht ?_ (r.depth n)).trans
    (mul_le_mul_of_nonneg_left (t.expense hs) (by positivity))
  intro v hv
  rw [cost,mul_one_div,normP,le_div_iff₀ (by positivity),one_mul]
  exact pow_le_pow_right₀ r.rq1 (mem_smallPrimes.mp (second_mem hs hv)).2

lemma tail_bound (hs : J ⊆ smallPrimes K (r.zone n)) :
    (2:ℝ)^r.depth n * (∑ S ∈ (indices (smallPrimes K (r.zone n)) J).powersetCard (r.depth n),
      ∏ v ∈ S, cost v) ≤ r.factor n^12 :=
  (Bonferroni.tail (w:=cost) (fun _ _ => cost_nonneg _) _).trans (t.expense hs)

lemma test_bound (hr : Rules H (smallPrimes K (r.zone n)) J) (hj : n ≤ 100*j)
    (hu : ∀ F ∈ monics K j, |α F| ≤ 1) (hf : StrongAP r n j α)
    {l : ℕ} (hd : D ≠ 0) (hl : D.natDegree+l ≤ n) (G M : K[X]) :
    |∑ F ∈ classSet D G j l with Rough (smallPrimes K (r.zone n)) F ∧ Rough J (M*F-H),
      α F| ≤ (Fintype.card K:ℝ)^j/r.factor n^100020 := by
  refine (hr.survey (d:=r.zone n) (t:=r.depth n) (fun _ hp => (mem_smallPrimes.mp hp).2)
    (by positivity) (show Uniform _ _ _ _ from hf) hu (t.fits_short hj) hd
    (Nat.add_le_add_right hl (r.limit n)) G M).trans ?_
  exact t.sieve_error (t.count hr.sub) (t.tail_bound hr.sub)

end FieldStage

end
end ShiftFactor

-- HitAlgebra
namespace ShiftFactor.Pattern
open Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {m : ℕ} {X : Type*} {T : Finset X} {f : X → ℝ} {v : X → Finset (Fin m)}
  {B : ℝ} {I J S : Finset (Fin m)}

lemma sdiff_switch (h : I ⊆ J) (hs : S ⊆ J) :
    I ⊆ J \ S ↔ S ⊆ J \ I := by
  constructor
  · exact fun hh i hi => mem_sdiff.mpr ⟨hs hi,fun he => (mem_sdiff.mp (hh he)).2 hi⟩
  exact fun hh i hi => mem_sdiff.mpr ⟨h hi,fun he => (mem_sdiff.mp (hh he)).2 hi⟩

lemma identity (I J : Finset (Fin m)) :
    (∑ S ∈ J.powerset with I ⊆ J \ S, (-1:ℝ)^S.card) = if I=J then 1 else 0 := by
  by_cases h : I ⊆ J
  · have he : J.powerset.filter (fun S => I ⊆ J \ S) = (J \ I).powerset := by
      ext S
      rw [mem_filter,mem_powerset,mem_powerset]
      exact ⟨fun hh => (sdiff_switch h hh.1).mp hh.2,fun hh =>
        ⟨hh.trans sdiff_subset,(sdiff_switch h (hh.trans sdiff_subset)).mpr hh⟩⟩
    rw [he]
    have hs := congrArg (Int.cast : ℤ → ℝ) (sum_powerset_neg_one_pow_card (x:=J \ I))
    have heq : J \ I=∅ ↔ I=J := by
      rw [sdiff_eq_empty_iff_subset]
      exact ⟨fun h' => Subset.antisymm h h',fun e => e ▸ Subset.rfl⟩
    simp only [Int.cast_sum,Int.cast_pow,Int.cast_neg,Int.cast_one,
      apply_ite (Int.cast : ℤ → ℝ),Int.cast_zero,heq] at hs ⊢
    exact hs
  rw [ite_eq_right (show I ≠ J from fun e => h (e ▸ Subset.rfl))]
  exact sum_eq_zero fun _ hs => (h ((mem_filter.mp hs).2.trans sdiff_subset)).elim

lemma split (T : Finset X) (f : X → ℝ) (v : X → Finset (Fin m)) (J : Finset (Fin m)) :
    (∑ x ∈ T with v x = J, f x) =
    ∑ S ∈ J.powerset, (-1:ℝ)^S.card * ∑ x ∈ T with v x ⊆ J \ S, f x := by
  simp_rw [sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm (s:=J.powerset)]
  refine sum_congr rfl fun x _ => ?_
  rw [←sum_filter,←sum_mul,identity,ite_mul,one_mul,zero_mul]

end
end ShiftFactor.Pattern

-- HitCount
namespace ShiftFactor.Pattern
open Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {m : ℕ} {X : Type*} {T : Finset X} {f : X → ℝ} {v : X → Finset (Fin m)}
  {B : ℝ} {I J S : Finset (Fin m)}

lemma one_pattern (hb : 0 ≤ B) (h : ∀ I : Finset (Fin m),
    |∑ x ∈ T with v x ⊆ I, f x| ≤ B) (J : Finset (Fin m)) :
    |∑ x ∈ T with v x = J, f x| ≤ (2:ℝ)^m*B := by
  rw [split]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _S ∈ J.powerset, B := by
      refine sum_le_sum fun S _ => ?_
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      exact h _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
      have hj : J.card ≤ m := by simpa using card_le_univ J
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hb

theorem select (hb : 0 ≤ B) (h : ∀ I : Finset (Fin m),
    |∑ x ∈ T with v x ⊆ I, f x| ≤ B) (k : ℕ) :
    |∑ x ∈ T with k ≤ (v x).card, f x| ≤ ((2:ℝ)^m)^2*B := by
  let U := univ.filter (fun J : Finset (Fin m) => k ≤ J.card)
  have hU : U.card ≤ 2^m := (card_filter_le _ _).trans_eq (by simp)
  have hm : ∀ x ∈ T.filter (fun x => k ≤ (v x).card), v x ∈ U :=
    fun _ hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  rw [←sum_fiberwise_of_maps_to hm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _J ∈ U, (2:ℝ)^m*B := by
      refine sum_le_sum fun J hJ => ?_
      have he : (T.filter (fun x => k ≤ (v x).card)).filter (fun x => v x=J) =
          T.filter (fun x => v x=J) := by
        ext x
        simp only [mem_filter]
        exact ⟨fun he => ⟨he.1.1,he.2⟩,fun he => ⟨⟨he.1,by rw [he.2];exact
          (mem_filter.mp hJ).2⟩,he.2⟩⟩
      rw [he]
      exact one_pattern hb h J
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,sq,mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hU) (by positivity)

end
end ShiftFactor.Pattern

-- SheetError
namespace ShiftFactor
open Polynomial Finset ExtractAux
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {a j n u w W : ℕ} {s : K} {h D : K[X]}
  {α β : K[X] → ℝ}

lemma Sheet.error (hp : Sheet r c n a j s h D α β)
    (hs : Segments (shift s h) (p.inventory (shift s h) n) w W p.C) (hj : 2*W ≤ j)
    (lam : Bool) (u : ℕ) :
    |p.piece lam n a j u s h D α β -
      bilinear a j s h D α β (rebuilt (p.inventory (shift s h) n) u lam)| ≤
      (Fintype.card K:ℝ)^(a+j)/(Fintype.card K:ℝ)^w *
        ((p.count (p.level n):ℝ)*p.C)*squareError (p.count (p.level n)) u n := by
  let t := p.count (p.level n)
  let q := (Fintype.card K:ℝ)
  let R := q^j/q^w*((t:ℝ)*p.C)*squareError t u n
  rw [Plan.piece,bilinear,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _M ∈ monics K a, R := by
      refine sum_le_sum fun M hM => ?_
      rw [←sum_sub_distrib]
      have hb (F) : |α M*β F| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hp.long_le F)).trans (hp.short_le M)
      have hv := hs.error_row hp.admissible.2.2.1 hj (M:=D*M) (hp.shift_mem M hM)
        (b:=fun F => α M*β F) hb u lam
      refine le_trans (le_of_eq (congrArg abs (sum_congr rfl ?_))) hv
      intro F hF
      rw [p.entry_trunc lam u hp.admissible.2.2.1 (hp.shift_mem M hM F hF),
        mul_sub,shifted]
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,monics_card,Nat.cast_pow,pow_add]
      unfold R q t
      ring

end
end ShiftFactor

-- Flip
namespace ShiftFactor.Packet
open Polynomial Finset Filter ExtractAux
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n a j z : ℕ} {s : K} {h H A B D F : K[X]}
  {α β : K[X] → ℝ} {lam : Bool}

variable (b : Packet true r c n) (g : Gapped r c n b.a b.j b.s b.h b.α b.β)
  (hd : b.D=1) (hf : Flat r n b.a b.α)

def turned : Packet false r c n where
  a := b.j
  j := b.a
  s := b.s
  h := b.h
  D := b.D
  α := b.β
  β := b.α
  profile := by rw [hd];exact g.reverse
  flat := fun _ => hf
  room := fun he => by cases he
  g := b.g
  common := b.common
  I := b.I
  y := b.y
  number := b.number
  limit := b.limit
  bands := b.bands
  occupied := b.occupied

def straight (hu : Flat r n b.j b.β) : Packet false r c n :=
  ⟨b.a,b.j,b.s,b.h,b.D,b.α,b.β,b.profile,fun _ => hu,(fun he => by cases he),
    b.g,b.common,b.I,b.y,b.number,b.limit,b.bands,b.occupied⟩

lemma fee_turn (x y : Point K) :
    (b.turned g hd hf).pairFee x.swap y.swap=b.pairFee x y := by
  simp only [pairFee,fee,turned,Prod.fst_swap,Prod.snd_swap]
  ring

lemma tied_turn (x y : Point K) (A B t : K[X]) :
    tie b.H b.D A B x.swap y.swap t ↔ tie b.H b.D A B x y t := by
  simp only [tie,input,Prod.fst_swap,Prod.snd_swap,mul_right_comm b.D x.2 x.1,
    mul_right_comm b.D y.2 y.1]

include g in
lemma valid_turn (ha : A ∈ b.S) (hb : B ∈ b.S) (x y : Point K) (hp : b.pairFee x y ≠ 0) :
    valid A B x.swap y.swap ↔ valid A B x y := by
  have hx := left_ne_zero_of_mul hp
  have hy := right_ne_zero_of_mul hp
  have h1 : IsCoprime A x.1 := g.left_clear.free ha (left_ne_zero_of_mul hx)
  have h2 : IsCoprime B y.1 := g.left_clear.free hb (left_ne_zero_of_mul hy)
  have h3 : IsCoprime A x.2 := g.right_clear.free ha (right_ne_zero_of_mul hx)
  have h4 : IsCoprime B y.2 := g.right_clear.free hb (right_ne_zero_of_mul hy)
  simp only [valid,Prod.fst_swap,Prod.snd_swap,h1,h2,h3,h4,and_self,and_true,cleanPair]
  exact ⟨fun h => ⟨h.2.symm,h.1.symm⟩,fun h => ⟨h.2.symm,h.1.symm⟩⟩

end
end ShiftFactor.Packet

-- TurnArcs
namespace ShiftFactor.Packet
open Polynomial Finset Filter ExtractAux
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n a j z : ℕ} {s : K} {h H A B D F : K[X]}
  {α β : K[X] → ℝ} {lam : Bool}

variable (b : Packet true r c n) (g : Gapped r c n b.a b.j b.s b.h b.α b.β)
  (hd : b.D=1) (hf : Flat r n b.a b.α)

lemma along_turn (ha : A ∈ b.S) (hb : B ∈ b.S) (x y : Point K) (W : K[X] → ℝ) :
    (b.turned g hd hf).along W A B x.swap y.swap = b.along W A B x y := by
  unfold along
  refine sum_congr rfl fun t _ => ?_
  rw [b.fee_turn]
  by_cases hp : b.pairFee x y=0
  · simp [hp,weigh]
  have he : (b.turned g hd hf).edge A B x.swap y.swap t ↔ b.edge A B x y t := by
    change valid A B x.swap y.swap ∧ tie b.H b.D A B x.swap y.swap t ↔ _
    rw [b.valid_turn g ha hb x y hp,b.tied_turn];rfl
  simp only [weigh,he]

lemma sum_turn (v : Point K → ℝ) :
    ∑ x ∈ (b.turned g hd hf).X, v x = ∑ x ∈ b.X, v x.swap := by
  change ∑ x ∈ sources K b.j b.a, v x = _
  simp only [X,sources,sum_product,Prod.swap_prod_mk]
  exact sum_comm

lemma arcs_turn (W : K[X] → ℝ) :
    (b.turned g hd hf).arcs W = b.arcs W := by
  unfold arcs
  refine sum_congr rfl fun A ha => sum_congr rfl fun B hb => ?_
  rw [b.sum_turn g hd hf]
  refine sum_congr rfl fun x _ => ?_
  rw [b.sum_turn g hd hf]
  exact sum_congr rfl fun y _ => b.along_turn g hd hf ha (b.mem_separate.mp hb).1 x y W

include g hd in
lemma dominant (hs : Stage r n) (hy : 2*b.y ≤ n) : |b.arcs b.phase| ≤ b.budget := by
  rcases g.oscillation with ht|ht
  · rw [←b.arcs_turn g hd ht]
    exact (b.turned g hd ht).major_bound hs hy
  exact (b.straight ht).major_bound hs hy

end
end ShiftFactor.Packet

-- SheetEnergy
namespace ShiftFactor
open Polynomial Finset Filter ExtractAux
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n a j z : ℕ} {s : K} {h H A B D F : K[X]}
  {α β : K[X] → ℝ} {lam : Bool}

def EnergyEstimate (r : Regime p (Fintype.card K)) (c : ℝ) (n : ℕ) :=
  ∀ b : Packet true r c n, Gapped r c n b.a b.j b.s b.h b.α b.β → b.D = 1 → b.Q ≤ b.target

theorem estimate_energy (r : Regime p (Fintype.card K)) (hc : 0<c) :
    ∀ᶠ n : ℕ in atTop, EnergyEstimate r c n := by
  obtain ⟨k,hk⟩ := r.prepared hc
  filter_upwards [hk,r.grows.eventually (eventually_ge_atTop (16*r.B+2)),
    Packet.prune (side:=true) r hc,Packet.degree_room (side:=true) r hc 2] with n ht hu hp hr b g hd
  have hy : 2*b.y ≤ n := by rw [mul_comm];have := (hr b).1;have := b.profile.sizes;omega
  have h1 := (le_abs_self _).trans (b.dominant g hd ht.stage hy)
  have h2 := (le_abs_self _).trans (b.minor_bound ht)
  have h3 := (le_abs_self _).trans (hp b)
  rw [b.arc_split b.phase] at h3
  linarith only [h1,h2,h3,b.target_room hu]

theorem Gapped.select (g : Gapped r c n a j s h α β) (he : EnergyEstimate r c n)
    (hs : Segments (shift s h) (p.inventory (shift s h) n) (p.width (p.level n))
      (p.degree (p.level n)) p.C)
    (I : Finset (Fin (p.count (p.level n)))) (hI : I.card = r.order n)
    (y : ℕ) (hy : y ≤ n) (γ : K[X] → ℝ) (hγ : ∀ F, |γ F| ≤ 1) :
    |extracted a j s h 1 α β (picked (p.inventory (shift s h) n) I y) γ| ≤
      (Fintype.card K:ℝ)^(a+j)/(Fintype.card K:ℝ)^(2*r.loss (r.order n)) := by
  obtain ⟨G,hG⟩ := exists_common (K:=K) monic_one (shift s h)
  rcases eq_empty_or_nonempty (picked (p.inventory (shift s h) n) I y) with hz|hz
  · rw [hz]
    simp only [extracted,bilinear,divisibleSum,filter_empty,sum_empty,mul_zero,sum_const_zero,abs_zero]
    positivity
  let b : Packet true r c n := ⟨a,j,s,h,1,α,β,g.direct,(fun h => by cases h),
    (fun _ => by simpa using g.gap),G,hG,I,y,hI,hy,hs,hz⟩
  exact b.extracted_le (he b g rfl) γ hγ

end
end ShiftFactor

-- Bonus
namespace ShiftFactor
open Filter
noncomputable section

variable {m u n : ℕ} {N Q A c : ℝ}

lemma fund_five (h : 2 ≤ N) (hn : (n:ℝ)+1 ≤ N) (hm : (2:ℝ)^m ≤ N)
    (hc : 0 ≤ c) (hc' : c ≤ N) (ha : 0 ≤ A) (hq : N^(u+10) ≤ Q) :
    A/Q*((m:ℝ)*c)*squareError m u n + (2:ℝ)^m*(n+1:ℝ)*(A/N^8) ≤ A/N^5 := by
  have h₁ : 0 < N := by linarith
  have ht : (m:ℝ) ≤ N := le_trans (by exact_mod_cast (Nat.lt_two_pow_self.le : m ≤ 2^m)) hm
  calc
    _ ≤ A/N^(u+10)*(N*N)*N^(u+2) + N*N*(A/N^8) := by
      have := error_price h hn hm u
      unfold squareError at *
      gcongr
    _ = 2*A/N^6 := by rw [pow_add N u 10,pow_add N u 2];field_simp;ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : 2 ≤ N := h
      calc
        _ ≤ N*A*N^5 := by gcongr
        _ = _ := by ring

namespace Regime
variable {p : Plan} {q : ℕ} (r : Regime p q)

lemma budget_five :
    ∀ᶠ n : ℕ in atTop, ∀ A : ℝ, 0 ≤ A →
      A/(q:ℝ)^p.width (p.level n) * ((p.count (p.level n):ℝ)*p.C)*
        squareError (p.count (p.level n)) (r.order n) n +
      (2:ℝ)^p.count (p.level n)*((n:ℝ)+1)*(A/(q:ℝ)^(2*r.loss (r.order n))) ≤
        A/((q:ℝ)^(r.B*r.order n))^5 := by
  filter_upwards [r.grows.eventually (eventually_ge_atTop 1),eventually_ge_atTop p.C,
    r.square_room] with n hu hn hw A ha
  have hn' : 1 ≤ n := p.cpos.trans hn
  have hn1 : (n:ℝ)+1 ≤ (q:ℝ)^(r.B*r.order n) := by exact_mod_cast r.small_n hu
  have hv : 2 ≤ (n:ℝ)+1 := by exact_mod_cast (show 2 ≤ n+1 by omega)
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast ((by decide : 1 ≤ 2).trans r.qlarge)
  rw [loss,show 2*(4*r.B*r.order n)=r.B*r.order n*8 by ring,
    pow_mul _ _ 8]
  refine fund_five (hv.trans hn1) hn1 (le_trans ?_ hn1) (by positivity) (le_trans ?_ hn1) ha ?_
  · exact_mod_cast (powerset_le p hn').trans (Nat.le_succ _)
  · exact_mod_cast hn.trans (Nat.le_succ _)
  rw [←pow_mul]
  exact pow_le_pow_right₀ hq hw

end Regime
end
end ShiftFactor

-- Bilinear
namespace ShiftFactor
open Polynomial Finset Filter ExtractAux
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n a j z : ℕ} {s : K} {h H A B D F : K[X]}
  {α β : K[X] → ℝ} {lam : Bool}

def Regime.hitSign (r : Regime p (Fintype.card K)) (n : ℕ) (lam : Bool)
    (s : K) (h M : K[X]) :=
  p.entry lam n (r.order n) s h 1 M

lemma Regime.hitProduct (r : Regime p (Fintype.card K)) (n : ℕ) (lam : Bool)
    (s : K) (h M F : K[X]) :
    r.hitSign n lam s h (M*F) = p.entry lam n (r.order n) s h M F := by
  simp only [hitSign,Plan.entry,Plan.hit,mask,Plan.Sparse,few,kernel,one_mul]
  split <;> simp_all only [ite_true,ite_false,not_false_eq_true]

def pair (a j : ℕ) (α β φ : K[X] → ℝ) :=
  ∑ M ∈ monics K a, ∑ F ∈ monics K j, α M * β F * φ (M*F)

def GapControl (r : Regime p (Fintype.card K)) (c : ℝ) (n : ℕ) :=
  ∀ (a j : ℕ) (s : K) (h : K[X]) (α β : K[X] → ℝ), Gapped r c n a j s h α β →
    ∀ lam : Bool, |pair a j α β (r.hitSign n lam s h)| ≤
      (Fintype.card K:ℝ)^n/((n:ℝ)+1)^5

theorem gap_control (r : Regime p (Fintype.card K)) (hc : 0<c) :
    ∀ᶠ n : ℕ in atTop, GapControl r c n := by
  filter_upwards [estimate_energy r hc,r.budget_five,p.supplies K hc,p.small_degree hc,
    r.grows.eventually (eventually_ge_atTop 1)] with n he hb hp hd hu a j s h α β g lam
  obtain ⟨h0,h1⟩ := g.shape_ok.shift_degree
  have hs := p.has_segments (hp _ h0 h1 _ _ g.sizes g.minA g.minJ)
  have hj : 2*p.degree (p.level n) ≤ j := by exact_mod_cast hd.trans g.minJ
  have h2 := g.direct.error hs hj lam (r.order n)
  have h3 := extracted_sum_bound (lam:=lam)
    (R:=(Fintype.card K:ℝ)^(a+j)/(Fintype.card K:ℝ)^(2*r.loss (r.order n)))
    (by positivity) g.direct.shift_mem (g.select he hs)
  have h4 := (abs_add_le _ _).trans ((add_le_add h2 h3).trans (hb _ (by positivity)))
  rw [sub_add_cancel,g.sizes] at h4
  simp only [pair,r.hitProduct]
  simp only [Plan.piece,one_mul] at h4
  refine h4.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast r.small_n hu) _

end
end ShiftFactor

-- HitSift
namespace ShiftFactor
open Polynomial Finset Filter ExtractAux
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n a j z : ℕ} {s : K} {h H A B D F : K[X]}
  {α β : K[X] → ℝ} {lam : Bool}

omit [Fintype K] in
lemma hits_subset {m : ℕ} {B : Fin m → Finset (K[X])} {I : Finset (Fin m)} :
    hits B F ⊆ I ↔ Rough ((univ \ I).biUnion B) F := by
  constructor
  · intro hs P hp hd
    obtain ⟨i,hi,hP⟩ := mem_biUnion.mp hp
    exact (mem_sdiff.mp hi).2 (hs (hit_of_prime hP hd))
  intro hs i hi
  by_contra hn
  obtain ⟨P,hp⟩ := card_pos.mp (mem_filter.mp hi).2
  obtain ⟨hP,hd⟩ := mem_filter.mp hp
  exact hs P (mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _,hn⟩,hP⟩) hd

namespace FieldStage
variable (t : FieldStage r n) {l : ℕ}
include t

lemma by_pattern (hH : H ≠ 0) (hD : H.natDegree ≤ n) (hj : n ≤ 100*j)
    (hu : ∀ F ∈ monics K j, |α F| ≤ 1) (hf : StrongAP r n j α)
    (hd : D ≠ 0) (hl : D.natDegree+l ≤ n) (G M : K[X]) (I : Finset (Fin (p.count (p.level n)))) :
    |∑ F ∈ (classSet D G j l).filter (Rough (smallPrimes K (r.zone n))) with
      hits (p.inventory H n) (M*F-H) ⊆ I, α F| ≤
      (Fintype.card K:ℝ)^j/r.factor n^100020 := by
  have box := t.tests hH hD
  have hs := biUnion_subset_biUnion_of_subset_left (p.inventory H n) (subset_univ (univ \ I))
  have hr : Avoid.Rules H (smallPrimes K (r.zone n)) ((univ \ I).biUnion (p.inventory H n)) :=
    ⟨box.prime,hs.trans box.sub,fun _ hp => box.unit _ (hs hp)⟩
  rw [filter_filter]
  have he : (classSet D G j l).filter (fun F => Rough (smallPrimes K (r.zone n)) F ∧
      hits (p.inventory H n) (M*F-H) ⊆ I) =
      (classSet D G j l).filter (fun F => Rough (smallPrimes K (r.zone n)) F ∧
        Rough ((univ \ I).biUnion (p.inventory H n)) (M*F-H)) :=
    filter_congr fun _ _ => and_congr_right fun _ => hits_subset
  rw [he]
  exact t.test_bound hr hj hu hf hd hl G M

lemma select_hits (hH : H ≠ 0) (hD : H.natDegree ≤ n) (hj : n ≤ 100*j)
    (hu : ∀ F ∈ monics K j, |α F| ≤ 1) (hf : StrongAP r n j α)
    (hd : D ≠ 0) (hl : D.natDegree+l ≤ n) (G M : K[X]) :
    |∑ F ∈ (classSet D G j l).filter (Rough (smallPrimes K (r.zone n))) with
      r.order n ≤ (hits (p.inventory H n) (M*F-H)).card, α F| ≤
      (Fintype.card K:ℝ)^j/r.factor n^100018 := by
  have hz := t.factor_pos
  refine (Pattern.select (v:=fun F => hits (p.inventory H n) (M*F-H)) (by positivity)
    (t.by_pattern hH hD hj hu hf hd hl G M) (r.order n)).trans ?_
  have hb : (2:ℝ)^p.count (p.level n) ≤ r.factor n := by
    refine le_trans ?_ t.n_size
    exact_mod_cast (Regime.powerset_le p t.pos).trans (Nat.le_succ _)
  exact scaled_mul t.factor_one (by positivity) (pow_le_pow_left₀ (by positivity) hb 2)
    (by decide)

end FieldStage

end
end ShiftFactor
