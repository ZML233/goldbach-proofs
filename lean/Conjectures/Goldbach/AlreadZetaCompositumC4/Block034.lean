import Conjectures.Goldbach.AlreadZetaCompositumC4.Block033
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block031
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block032
import Mathlib.Algebra.MvPolynomial.Coeff

section FileGBWeave
/-!
# 原列、混列与共同退化

按 (5.18) 的三类项展开。一次校正只含能到达两端的频率，
对角的一次校正要求频率严格更高。高次校正显式提取两个
相应的边变量。本地两类校正同乘一份变形因子。
-/
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor OAI.NumberTheory.Transcendence.Arith Finset
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] {A : Env X} {N : ℕ}
  (P : Mux K A J D N) {F B C : Type} [CommRing F] [CommRing B] [CommRing C]

abbrev Axis (D : Type) (N : ℕ) := Σ _i : D, Fin (N+1)
abbrev Part (D : Type) (N : ℕ) (F : Type) [CommRing F] := MvPolynomial (Axis D N) F

def nearSide (j : Fin N) (i a : D) : Prop :=
  i = a ∨ P.freq (j.val+1) i < P.freq (j.val+1) a

def connected (j : Fin N) (i k : D) : Prop :=
  (P.win k).cut = (P.win i).cut ∧ (P.freq (j.val+1) i = P.freq (j.val+1) k → i = k)

theorem self_connected (j : Fin N) (i : D) : P.connected j i i := ⟨rfl,fun _ => rfl⟩

structure Bank (D : Type) (N : ℕ) (F : Type) [CommRing F] where
  single : Fin N → D → D → D → Part D N F
  double : Fin N → D → D → D → D → Part D N F
  direct : Fin N → D → D → D → Part D N F
  dual : Fin N → D → D → D → Part D N F

namespace Bank
variable (U : Bank D N F) [Fintype D]

def V (i : D) (j : Fin (N+1)) : Part D N F := MvPolynomial.X ⟨i,j⟩

def linear (j : Fin N) (i k : D) : Part D N F :=
  ∑ a, if P.nearSide j i a ∧ P.nearSide j k a ∧
      (i = k → P.freq (j.val+1) k < P.freq (j.val+1) a)
    then V a j.succ * U.single j i k a else 0

def higher (j : Fin N) (i k : D) : Part D N F :=
  ∑ a, ∑ b, if P.nearSide j i a ∧ P.nearSide j k b
    then V a j.succ * V b j.succ * U.double j i k a b else 0

def start (j : Fin N) (i k : D) : Part D N F :=
  if i = k then V i j.succ else 0

def via (e : Part D N F →+* B) (u : B) (j : Fin N) (i k : D) :=
  if P.connected j i k then
    e (start j i k) + u * (e (U.linear P j i k) + e (U.higher P j i k))
  else 0

def revise (e : Part D N F →+* B) (u : B) (j : Fin N) (i : D) (x y : D → B) :=
  u * ∑ k, if (P.win k).cut = (P.win i).cut then
    ∑ a, e (V a j.succ) * (e (U.direct j i k a) * x k + e (U.dual j i k a) * y k)
  else 0

def jump (e : Part D N F →+* B) (u : B) (j : Fin N) (x y z : D → B) (i : D) :=
  x i + U.revise P e u j i x y + ∑ k, U.via P e u j i k * z k

def stream (e : Part D N F →+* B) (u : B) (x : Fin (N+1) → D → B) (y : Fin N → D → B)
    (j : Fin (N+1)) : D → B :=
  Fin.reverseInduction (motive := fun _ => D → B) (x (Fin.last N))
    (fun j => U.jump P e u j (x j.castSucc) (y j)) j

variable (e : Part D N F →+* B) (u : B) (x : Fin (N+1) → D → B) (y : Fin N → D → B)

theorem end_stream :
    U.stream P e u x y (Fin.last N) = x (Fin.last N) := by
  rw [stream,Fin.reverseInduction_last]

theorem step_stream (j : Fin N) :
    U.stream P e u x y j.castSucc =
      U.jump P e u j (x j.castSucc) (y j) (U.stream P e u x y j.succ) := by
  rw [stream,Fin.reverseInduction_castSucc]
  rfl

theorem map_via (g : B →+* C) (j : Fin N) (i k : D) :
    g (U.via P e u j i k) = U.via P (g.comp e) (g u) j i k := by
  simp only [via,apply_ite g,map_mul,map_add,map_zero,RingHom.comp_apply]

theorem map_revise (g : B →+* C) (j : Fin N) (i : D) (a b : D → B) :
    g (U.revise P e u j i a b) = U.revise P (g.comp e) (g u) j i (g ∘ a) (g ∘ b) := by
  simp only [revise,map_mul,map_sum,apply_ite g,map_zero,map_add,Function.comp_apply,
    RingHom.comp_apply]

theorem map_stream (g : B →+* C) (j : Fin (N+1)) (i : D) :
    g (U.stream P e u x y j i) =
      U.stream P (g.comp e) (g u) (fun j => g ∘ x j) (fun j => g ∘ y j) j i := by
  revert i
  induction j using Fin.reverseInduction with
  | last => intro i; rw [end_stream,end_stream]; rfl
  | cast j ih =>
    intro i
    rw [step_stream,step_stream,jump,jump]
    simp only [map_add,map_mul,map_sum,map_via,map_revise,ih,Function.comp_apply]

theorem via_zero (j : Fin N) (i k : D) :
    U.via P e 0 j i k = if i = k then e (V i j.succ) else 0 := by
  by_cases h : i = k
  · subst k
    simp only [via,start,P.self_connected,ite_true,eq_self,map_zero,zero_mul,add_zero]
  simp [via,start,h]

theorem old (j : Fin N) (i : D) :
    U.stream P e 0 x y j.castSucc i =
      x j.castSucc i + e (V i j.succ) * U.stream P e 0 x y j.succ i := by
  rw [step_stream,jump,revise,zero_mul,add_zero]
  simp only [via_zero,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

def headProd (e : Part D N F →+* B) (i : D) (j : Fin (N+1)) :=
  ∏ k ∈ Iic j, e (V i k)

theorem first_prod (i : D) : headProd e i 0 = e (V i 0) := by
  have h₀ : Iic (0 : Fin (N+1)) = {0} := by
    ext a
    simp only [mem_Iic,mem_singleton,Fin.le_def,Fin.ext_iff]
    change a.val ≤ 0 ↔ a.val = 0
    omega
  rw [headProd,h₀,prod_singleton]

theorem step_prod (i : D) (j : Fin N) :
    headProd e i j.succ = headProd e i j.castSucc * e (V i j.succ) := by
  rw [headProd,headProd,ic,prod_insert,mul_comm]
  rw [mem_Iic,Fin.le_def]
  change ¬ j.val+1 ≤ j.val
  omega

theorem original (i : D) :
    e (V i 0) * U.stream P e 0 x y 0 i = ∑ j, headProd e i j * x j i := by
  let f (j : Fin (N+1)) := headProd e i j * U.stream P e 0 x y j i
  have h (j : Fin N) : headProd e i j.castSucc * x j.castSucc i = f j.castSucc - f j.succ := by
    unfold f
    rw [old,step_prod,mul_add,mul_assoc,add_sub_cancel_right]
  have ht : (∑ j : Fin N, f j.castSucc) + f (Fin.last N) = f 0 + ∑ j : Fin N, f j.succ :=
    (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)
  have he : headProd e i (Fin.last N) * x (Fin.last N) i = f (Fin.last N) := by
    unfold f
    rw [end_stream]
  rw [Fin.sum_univ_castSucc]
  simp_rw [h]
  rw [sum_sub_distrib,he,← first_prod e i]
  change f 0 = _
  rw [sub_add_eq_add_sub,ht,add_sub_cancel_right]

end Bank
end OAI.NumberTheory.Beal.WindowPrice.Mux
end

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Bank
open Cone Gauss OAI.NumberTheory.Transcendence.Arith Finset Filter
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] {A : Env X} {N : ℕ} [Fintype D]
  {P : Mux K A J D N} {F B : Type} [Field F] [Field B]
  {e : Part D N F →+* B} {u : B} {p : PriceAt B} {b : ℝ}
  {T κ R d : ℝ} {ρ : D → Fin (N+1) → ℝ} {U : Bank D N F}

structure Small (U : Bank D N F) (p : PriceAt B) (b : ℝ) (e : Part D N F →+* B) : Prop where
  single : ∀ j i k a, Grade p b (-1) (e (U.single j i k a))
  double : ∀ j i k a c, Grade p b (-1) (e (U.double j i k a c))
  direct : ∀ j i k a, Grade p b (-1) (e (U.direct j i k a))
  dual : ∀ j i k a, Grade p b (-1) (e (U.dual j i k a))

structure Rated (P : Mux K A J D N) (U : Bank D N F) (p : PriceAt B) (b : ℝ)
    (e : Part D N F →+* B) (u : B) (T κ R d : ℝ) (ρ : D → Fin (N+1) → ℝ) : Prop where
  sep : P.Separated T κ R ρ d
  pos : 0 < b
  bound : 0 ≤ d
  small : U.Small p b e
  axis : ∀ i j, Grade p b (P.shifted T κ ρ i j) (e (V i j))
  knob : Grade p b (1-R) u

namespace Rated
variable (H : Rated P U p b e u T κ R d ρ)
include H

theorem linear_grade (j : Fin N) (i k : D) :
    Grade p b (P.allowance T κ R ρ j i k + R - 1) (e (U.linear P j i k)) := by
  rw [linear,map_sum]
  refine Grade.sum fun a _ => ?_
  split
  next hm =>
    rw [map_mul]
    refine ((H.axis a j.succ).times (H.small.single j i k a)).mono H.pos ?_
    have ht := H.sep.linear j i k a hm.1 hm.2.1 hm.2.2
    unfold rateAt at ht
    linarith only [ht]
  rw [map_zero]
  exact Grade.zero ..

theorem higher_grade (j : Fin N) (i k : D) :
    Grade p b (P.allowance T κ R ρ j i k + R - 1) (e (U.higher P j i k)) := by
  rw [higher,map_sum]
  refine Grade.sum fun a _ => ?_
  rw [map_sum]
  refine Grade.sum fun c _ => ?_
  split
  next hm =>
    rw [map_mul,map_mul]
    refine (((H.axis a j.succ).times (H.axis c j.succ)).times
      (H.small.double j i k a c)).mono H.pos ?_
    have ht := H.sep.pair H.bound j i k a c hm.1 hm.2
    unfold rateAt at ht
    linarith only [ht]
  rw [map_zero]
  exact Grade.zero ..

theorem via_grade (j : Fin N) (i k : D) :
    Grade p b (P.allowance T κ R ρ j i k) (U.via P e u j i k) := by
  rw [via]
  split
  · refine Grade.plus ?_ ((H.knob.times ((H.linear_grade j i k).plus
      (H.higher_grade j i k))).mono H.pos (by linarith))
    by_cases h : i = k
    · subst k
      rw [start,allowance,ite_eq_left rfl,ite_eq_left rfl]
      exact H.axis i j.succ
    rw [start,ite_eq_right h,map_zero]
    exact Grade.zero ..
  exact Grade.zero ..

theorem revise_grade (j : Fin N) (i : D) (x y : D → B) (hx : ∀ i, p.av (x i) ≤ 1)
    (hy : ∀ i, p.av (y i) ≤ 1) :
    Grade p b d (U.revise P e u j i x y) := by
  rw [revise]
  refine (H.knob.times (t := d+R-1) ?_).mono H.pos (by linarith)
  refine Grade.sum fun k _ => ?_
  split
  · refine Grade.sum fun a _ => ?_
    refine ((H.axis a j.succ).times (((H.small.direct j i k a).right (hx k)).plus
      ((H.small.dual j i k a).right (hy k)))).mono H.pos ?_
    linarith only [H.sep.high a j.succ]
  exact Grade.zero ..

theorem jump_bounded (j : Fin N) (i : D) (x y z : D → B)
    (hx : ∀ i, p.av (x i) ≤ 1) (hy : ∀ i, p.av (y i) ≤ 1) (hz : ∀ i, p.av (z i) ≤ 1) :
    p.av (U.jump P e u j x y z i) ≤ 1 := by
  rw [jump]
  refine (Grade.plus ((Grade.unit (hx i) b).plus
    ((H.revise_grade j i x y hx hy).mono H.pos H.bound)) ?_).bounded H.pos le_rfl
  exact Grade.sum fun k _ =>
    ((H.via_grade j i k).right (hz k)).mono H.pos (H.bound.trans (H.sep.low j i k))

theorem stream_bounded (x : Fin (N+1) → D → B) (y : Fin N → D → B)
    (hx : ∀ j i, p.av (x j i) ≤ 1) (hy : ∀ j i, p.av (y j i) ≤ 1) :
    ∀ j i, p.av (U.stream P e u x y j i) ≤ 1 := by
  refine Fin.reverseInduction ?_ ?_
  · rw [end_stream]
    exact hx _
  intro j ih
  rw [step_stream]
  exact fun i => H.jump_bounded j i _ _ _ (hx _) (hy _) ih

theorem carrier_bound (x : Fin (N+1) → D → B) (y : Fin N → D → B)
    (hx : ∀ j i, p.av (x j i) ≤ 1) (hy : ∀ j i, p.av (y j i) ≤ 1) (i : D) :
    p.av (e (V i 0) * U.stream P e u x y 0 i) ≤ 1 :=
  ((H.axis i 0).right (H.stream_bounded x y hx hy 0 i)).bounded H.pos
    ((add_nonneg H.bound H.sep.nonneg).trans (H.sep.high ..))

end Rated
end OAI.NumberTheory.Beal.WindowPrice.Mux.Bank
end

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Bank
open Cone Gauss OAI.NumberTheory.Transcendence.Arith Finset Filter
open Real (exp)
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] {A : Env X} {N : ℕ}
  {P : Mux K A J D N} {F B : Type} [Field F] [Field B]
  (U : Bank D N F) {p : PriceAt B} {b : ℝ} {T κ R d : ℝ} {ρ : D → Fin (N+1) → ℝ}

theorem small_of_constants (e : F →+* B) (he : ∀ c, p.av (e c) ≤ 1) (hb : 0 < b)
    (w : Axis D N → B) (hw : ∀ i, p.av (w i) ≤ 1) :
    U.Small p b (MvPolynomial.eval₂Hom e w) :=
  ⟨fun _ _ _ _ => Grade.unscaled he hb hw _,fun _ _ _ _ _ => Grade.unscaled he hb hw _,
    fun _ _ _ _ => Grade.unscaled he hb hw _,fun _ _ _ _ => Grade.unscaled he hb hw _⟩

variable [Fintype D]

theorem small_eventually [NumberField K] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    {v : FinPlace K} (L : ScaledModel v 0) (e : F →+* L.B) :
    ∀ᶠ k in L.u, ∀ w : Axis D N → L.B, (∀ i, (L.lab k).av (w i) ≤ 1) →
      U.Small (L.lab k).toPriceAt (L.b k) (MvPolynomial.eval₂Hom e w) := by
  let f (c : Fin N × D × D × D) := U.single c.1 c.2.1 c.2.2.1 c.2.2.2
  let g (c : Fin N × D × D × D × D) :=
    U.double c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2
  let a (c : Fin N × D × D × D) := U.direct c.1 c.2.1 c.2.2.1 c.2.2.2
  let r (c : Fin N × D × D × D) := U.dual c.1 c.2.1 c.2.2.1 c.2.2.2
  filter_upwards [simultaneous L one_pos e f,simultaneous L one_pos e g,
    simultaneous L one_pos e a,simultaneous L one_pos e r] with k hf hg ha hr
  intro w hw
  exact ⟨fun j i t z => hf (j,i,t,z) w hw,fun j i t z s => hg (j,i,t,z,s) w hw,
    fun j i t z => ha (j,i,t,z) w hw,fun j i t z => hr (j,i,t,z) w hw⟩

theorem knob_grade (hb : 0 < b) {u : B} (hR : 1 ≤ R)
    (hu : p.av u = exp ((R-1)/b)) : Grade p b (1-R) (1-u) := by
  rw [Grade,sub_eq_add_neg (1:B) u]
  refine (p.ultra ..).trans ?_
  rw [map_one,p.av.map_neg,hu]
  have he : -((1-R)/b) = (R-1)/b := by rw [← neg_div,neg_sub]
  rw [he]
  exact max_le (Real.one_le_exp (div_nonneg (sub_nonneg.mpr hR) hb.le)) le_rfl

theorem unit_vars {w : Axis D N → B} (hs : P.Separated T κ R ρ d) (hd : 0 ≤ d)
    (hb : 0 < b)
    (hw : ∀ i j, p.av (w ⟨i,j⟩) = exp (-(P.shifted T κ ρ i j / b))) :
    ∀ a, p.av (w a) ≤ 1 := by
  rintro ⟨i,j⟩
  rw [hw,Real.exp_le_one_iff,neg_nonpos]
  exact div_nonneg ((add_nonneg hd hs.nonneg).trans (hs.high ..)) hb.le

theorem rated {e : F →+* B} {w : Axis D N → B}
    (hs : P.Separated T κ R ρ d) (hd : 0 ≤ d) (hb : 0 < b)
    (hw : ∀ i j, p.av (w ⟨i,j⟩) = exp (-(P.shifted T κ ρ i j / b)))
    {u : B} (hR : 1 ≤ R) (hu : p.av u = exp ((R-1)/b))
    (hf : U.Small p b (MvPolynomial.eval₂Hom e w)) :
    Rated P U p b (MvPolynomial.eval₂Hom e w) (1-u) T κ R d ρ := by
  refine ⟨hs,hb,hd,hf,?_,knob_grade hb hR hu⟩
  intro i j
  rw [Grade,V,MvPolynomial.eval₂Hom_X']
  exact (hw i j).le

end OAI.NumberTheory.Beal.WindowPrice.Mux.Bank
end

/-!
# 每一页的实信号、噪声及其共轭输入

共轭只用于本地校正。递推的原式保留同一份噪声及原始的归属扇区。
-/
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Gauss OAI.NumberTheory.Transcendence.Arith Finset
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  (P : Mux K A J D N) {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
  (e f : K →+* F) {b : ℝ}

abbrev Packet (D X : Type) (b : ℝ) := D → X × Seed b

def parcel (j : Fin N) (x : P.Assign b) : Packet D X b :=
  fun i => (x.1 (P.page i j),x.2 ⟨i,j.castSucc,P.core i⟩)

def note (x : Packet D X b) (i : D) : F :=
  e ((P.win i).x (x i).1) + Seed.value F (x i).2

def echo (x : Packet D X b) (i : D) : F :=
  f ((P.win i).x (x i).1) + (Seed.value F (x i).2)⁻¹

def source (x : P.Assign b) (j : Fin (N+1)) (i : D) : F :=
  e (P.carrier true i j x.1) + Seed.value F (x.2 ⟨i,j,P.core i⟩)

def reflected (x : P.Assign b) (j : Fin N) := P.echo f (P.parcel j x)

theorem head_note (x : P.Assign b) (j : Fin N) :
    P.source e x j.castSucc = P.note e (P.parcel j x) := by
  funext i
  simp only [source,carrier,ite_true,Fin.lastCases_castSucc,note,parcel]

theorem last_note (x : P.Assign b) (i : D) :
    P.source e x (Fin.last N) i = Seed.value F (x.2 ⟨i,Fin.last N,P.core i⟩) := by
  simp [source,carrier]

theorem inv_seed (x : Seed b) : IsIntegral ℤ (Seed.value F x)⁻¹ := by
  obtain ⟨n,hn,h⟩ := (Seed.value_finOrder F x).exists_pow_eq_one
  exact IsIntegral.of_pow hn (by rw [inv_pow,h,inv_one]; exact isIntegral_one)

theorem note_int (x : Packet D X b) (i : D) : IsIntegral ℤ (P.note e x i) :=
  (((P.win i).x (x i).1).prop.map e.toIntAlgHom).add (Seed.value_integral ..)

theorem echo_int (x : Packet D X b) (i : D) : IsIntegral ℤ (P.echo f x i) :=
  (((P.win i).x (x i).1).prop.map f.toIntAlgHom).add (inv_seed _)

theorem source_int (x : P.Assign b) (j : Fin (N+1)) (i : D) : IsIntegral ℤ (P.source e x j i) :=
  ((P.carrier true i j x.1).prop.map e.toIntAlgHom).add (Seed.value_integral ..)

variable [Fintype D] [Fintype J]

theorem parcel_eq (j : Fin N) (i : D) {x y : P.Assign b}
    (h : (P.rigEnv b).rel (P.win i).cut.I x y) :
    P.note e (P.parcel j x) i = P.note e (P.parcel j y) i ∧
    P.echo f (P.parcel j x) i = P.echo f (P.parcel j y) i := by
  have hs := (P.win i).typed (h.1 (P.page i j))
  have hn := h.2 ⟨i,j.castSucc,P.core i⟩ (P.win i).cut.le
  simp only [note,echo,parcel,hs,hn,true_and]

theorem source_typed (i : D) (j : Fin (N+1)) :
    (P.rigEnv b).Typed (P.win i).cut.I (fun x => P.source e x j i) := by
  intro x y h
  change P.source e x j i = P.source e y j i
  cases j using Fin.lastCases with
  | last => rw [last_note,last_note,h.2 ⟨i,Fin.last N,P.core i⟩ (P.win i).cut.le]
  | cast j =>
    rw [head_note,head_note]
    exact (P.parcel_eq e e j i h).1

theorem echo_typed (i : D) (j : Fin N) :
    (P.rigEnv b).Typed (P.win i).cut.I (fun x => P.reflected f x j i) :=
  fun _ _ h => (P.parcel_eq f f j i h).2

end OAI.NumberTheory.Beal.WindowPrice.Mux
end

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Bank
open Cone Sensor Gauss OAI.NumberTheory.Transcendence.Arith Finset
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ} [Fintype D]
  (P : Mux K A J D N) {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
  (U : Bank D N F) (e f : K →+* F) {b : ℝ}
  {B C : Type} [CommRing B] [CommRing C]
  (a : F →+* B) (g : Part D N F →+* B) (u : B)

def localValue (j : Fin N) (i : D) (r : Packet D X b) :=
  U.revise P g u j i (a ∘ P.note e r) (a ∘ P.echo f r)

def pulse (x : P.Assign b) (j : Fin (N+1)) (i : D) :=
  U.stream P g u (fun j => a ∘ P.source e x j) (fun j => a ∘ P.reflected f x j) j i

def sensor (i : D) (x : P.Assign b) :=
  g (V i 0) * U.pulse P e f a g u x 0 i

theorem map_pulse (h : B →+* C) (x : P.Assign b) (j : Fin (N+1)) (i : D) :
    h (U.pulse P e f a g u x j i) =
    U.pulse P e f (h.comp a) (h.comp g) (h u) x j i := by
  rw [pulse,map_stream]
  rfl

theorem map_sensor (h : B →+* C) (i : D) (x : P.Assign b) :
    h (U.sensor P e f a g u i x) =
    U.sensor P e f (h.comp a) (h.comp g) (h u) i x := by
  rw [sensor,map_mul,map_pulse]
  rfl

theorem last_pulse (x : P.Assign b) (i : D) :
    U.pulse P e f a g u x (Fin.last N) i =
      a (Seed.value F (x.2 ⟨i,Fin.last N,P.core i⟩)) := by
  rw [pulse,end_stream,Function.comp_apply,last_note]

theorem pulse_step (x : P.Assign b) (j : Fin N) (i : D) :
    U.pulse P e f a g u x j.castSucc i =
      a (P.note e (P.parcel j x) i) +
      U.localValue P e f a g u j i (P.parcel j x) +
      ∑ k, U.via P g u j i k * U.pulse P e f a g u x j.succ k := by
  rw [pulse,step_stream,jump,P.head_note]
  rfl

theorem pulse_original (i : D) (x : P.Assign b) :
    U.sensor P e f a g 0 i x =
      ∑ j, headProd g i j * a (P.source e x j i) := by
  rw [sensor,pulse,original]
  rfl

variable [Fintype J]

theorem local_typed (j : Fin N) (i : D) :
    (P.rigEnv b).Typed (P.win i).cut.I
      (fun x => U.localValue P e f a g u j i (P.parcel j x)) := by
  intro x y h
  change U.localValue P e f a g u j i (P.parcel j x) = U.localValue P e f a g u j i (P.parcel j y)
  rw [localValue,localValue,revise,revise]
  refine congrArg (u * ·) (sum_congr rfl fun k _ => ?_)
  split
  next he =>
    have ha : (P.rigEnv b).rel (P.win k).cut.I x y := by rw [he];exact h
    obtain ⟨hp,hq⟩ := P.parcel_eq e f j k ha
    simp only [Function.comp_apply,hp,hq]
  rfl

theorem pulse_typed (j : Fin (N+1)) (i : D) :
    (P.rigEnv b).Typed (P.win i).cut.I (fun x => U.pulse P e f a g u x j i) := by
  revert i
  induction j using Fin.reverseInduction with
  | last =>
    intro i x y h
    change U.pulse P e f a g u x (Fin.last N) i = U.pulse P e f a g u y (Fin.last N) i
    rw [last_pulse,last_pulse,h.2 ⟨i,Fin.last N,P.core i⟩ (P.win i).cut.le]
  | cast j ih =>
    intro i x y h
    change U.pulse P e f a g u x j.castSucc i = U.pulse P e f a g u y j.castSucc i
    have hh := U.local_typed P e f a g u j i h
    dsimp only at hh
    rw [pulse_step,pulse_step,(P.parcel_eq e f j i h).1,hh]
    refine congrArg (_ + ·) (sum_congr rfl fun k _ => ?_)
    by_cases hc : P.connected j i k
    · have ha : (P.rigEnv b).rel (P.win k).cut.I x y := by rw [hc.1];exact h
      have hk := ih k ha
      dsimp only at hk
      rw [hk]
    rw [via,ite_eq_right hc,zero_mul,zero_mul]

end OAI.NumberTheory.Beal.WindowPrice.Mux.Bank
end

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Gauss Gauss.Deform OAI.NumberTheory.Transcendence.Arith Finset
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Finite X] [Nonempty X] [Fintype D] [Fintype J]
  (P : Mux K A J D N) {F : Type} [Field F] [CharZero F] [IsAlgClosed F]

def wire (F : Type) [Field F] (n : ℕ) :
    Part D N F →+* MvPolynomial (Extra (P.Nodes n)) F :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun a => edge (.inl a))

def portZero (n : ℕ) (i : D) : P.Nodes n := .inl ⟨i,0⟩

theorem wire_var (n : ℕ) (i : D) (j : Fin (N+1)) :
    P.wire F n (Bank.V i j) = edge (.inl ⟨i,j⟩) := by
  rw [wire,Bank.V,MvPolynomial.eval₂Hom_X']

variable (U : Bank D N F) (e f : K →+* F) (n : ℕ)

def Bank.inner (x : P.Assign n) (j : Fin (N+1)) (i : D) :=
  U.pulse P e f MvPolynomial.C (P.wire F n) (knob (P.Nodes n) F) x j i

def Bank.inlet (i : D) (x : P.Assign n) := U.inner P e f n x 0 i

def Bank.output (i : D) (x : P.Assign n) :=
  U.sensor P e f MvPolynomial.C (P.wire F n) (knob (P.Nodes n) F) i x

theorem Bank.carrier_eq :
    U.output P e f n = carriers (P.portZero n) (U.inlet P e f n) := by
  funext i x
  rw [Bank.output,Bank.sensor,P.wire_var]
  rfl

variable (T : ℝ)

def originalSignal (i : D) (x : P.Assign n) : MvPolynomial (P.Nodes n) F :=
  (P.rig e 1 T true n).signal MvPolynomial.C
    (PowerPrice.monomial P.factorsAt (PowerPrice.sig MvPolynomial.X)) i x

theorem close_prod (i : D) (j : Fin (N+1)) (a : Option (P.Piece i)) :
    PowerPrice.monomial P.factorsAt
      (PowerPrice.sig (MvPolynomial.X : P.Nodes n → MvPolynomial (P.Nodes n) F)) i (j,a) =
    Bank.headProd (close.comp (P.wire F n)) i j := by
  rw [PowerPrice.monomial,factorsAt,Bank.headProd]
  refine prod_congr rfl fun k _ => ?_
  rw [RingHom.comp_apply,wire_var,close_edge]
  rfl

set_option maxHeartbeats 710000 in
theorem Bank.specialize (h₁ : ∀ i, (P.win i).d = 1)
    (h₂ : ∀ i (a : P.Piece i), a = P.core i) (i : D) (x : P.Assign n) :
    close (U.output P e f n i x) = P.originalSignal e n T i x := by
  rw [Bank.output,Bank.map_sensor,close_knob,Bank.pulse_original,originalSignal,
    PowerPrice.Rig.signal]
  unfold Term
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_option,sum_eq_single_of_mem (P.core i) (mem_univ _)
    (fun a _ ha => (ha (h₂ i a)).elim)]
  rw [P.close_prod,P.close_prod,← mul_add]
  refine congrArg (_ * ·) ?_
  change close (MvPolynomial.C (P.source e x j i)) =
    MvPolynomial.C (e (P.carrier true i j x.1)) +
      MvPolynomial.C (e (P.win i).d * Seed.value F (x.2 ⟨i,j,P.core i⟩))
  rw [close,MvPolynomial.eval₂Hom_C,source,map_add,h₁]
  simp

end OAI.NumberTheory.Beal.WindowPrice.Mux
end

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Gauss Gauss.Deform OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Finset Filter
open Real (exp)
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Finite X] [Nonempty X] [Fintype D] [Fintype J]
  (P : Mux K A J D N) {F B : Type} [Field F] [CharZero F] [IsAlgClosed F] [Field B]
  (U : Bank D N F) (e f : K →+* F)
  (a : Arena F B) (T κ M : ℝ) (ρ : D → Fin (N+1) → ℝ) (n : ℕ)

def targetWeight : Extra (P.Nodes n) → ℝ := put (P.row_weight T κ ρ n) (-(κ/n*M))

def onAxis (d : Axis D N) :=
  a.x (P.targetWeight T κ M ρ n) (.inl (.inl d))

def diagonal := a.x (P.targetWeight T κ M ρ n) (.inr ())

def point : Part D N F →+* B :=
  MvPolynomial.eval₂Hom a.emb (P.onAxis a T κ M ρ n)

theorem point_eval :
    (a.eval (P.targetWeight T κ M ρ n)).comp (P.wire F n) = P.point a T κ M ρ n := by
  apply MvPolynomial.ringHom_ext
  · intro x
    rw [RingHom.comp_apply,wire,MvPolynomial.eval₂Hom_C,Arena.eval_C,point,MvPolynomial.eval₂Hom_C]
  · intro j
    rw [RingHom.comp_apply,wire,MvPolynomial.eval₂Hom_X',edge,Arena.eval_X,
      point,MvPolynomial.eval₂Hom_X']
    rfl

theorem Bank.evaluated (i : D) (x : P.Assign n) :
    a.eval (P.targetWeight T κ M ρ n) (U.output P e f n i x) =
      U.sensor P e f a.emb (P.point a T κ M ρ n) (1-P.diagonal a T κ M ρ n) i x := by
  have he : (a.eval (P.targetWeight T κ M ρ n)).comp MvPolynomial.C = a.emb :=
    RingHom.ext fun x => a.eval_C _ x
  rw [Bank.output,Bank.map_sensor,point_eval,he,knob,map_sub,map_one,Arena.eval_X]
  rfl

theorem onAxis_av {p : PriceAt B} (ha : a.Generic p) (i : D) (j : Fin (N+1)) :
    p.av (P.onAxis a T κ M ρ n ⟨i,j⟩) = exp (-(P.shifted T κ ρ i j/n)) := by
  rw [onAxis,ha.av_x]
  rfl

theorem point_av {p : PriceAt B} (ha : a.Generic p) (i : D) (j : Fin (N+1)) :
    p.av (P.point a T κ M ρ n (Bank.V i j)) = exp (-(P.shifted T κ ρ i j/n)) := by
  rw [point,Bank.V,MvPolynomial.eval₂Hom_X']
  exact P.onAxis_av a T κ M ρ n ha i j

theorem diagonal_av {p : PriceAt B} (ha : a.Generic p) :
    p.av (P.diagonal a T κ M ρ n) = exp ((κ*M+1-1)/n) := by
  rw [diagonal,ha.av_x]
  change exp (- -(κ/n*M)) = _
  rw [neg_neg,add_sub_cancel_right,div_mul_eq_mul_div]

variable {P e T κ M ρ} {S : Gauss.PriceSystem e} {d : ℝ}

def Bank.AtPrice (P : Mux K A J D N) (U : Bank D N F) (S : Gauss.PriceSystem e)
    (T κ M d : ℝ) (ρ : D → Fin (N+1) → ℝ) (n : ℕ) (p : PriceAt S.B) :=
  Bank.Rated P U p n (P.point S.arena T κ M ρ n)
    (1-P.diagonal S.arena T κ M ρ n) T κ (κ*M+1) d ρ

theorem Bank.at_cold (S : Gauss.PriceSystem e) {n : ℕ} (hn : 0 < n)
    (hE : P.Separated T κ (κ*M+1) ρ d) (hd : 0 ≤ d) (hm : 0 ≤ κ*M) :
    U.AtPrice P S T κ M d ρ n S.cold := by
  have hb : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hw := P.onAxis_av S.arena T κ M ρ n S.generic_cold
  refine U.rated hE hd hb hw (le_add_of_nonneg_left hm)
    (P.diagonal_av S.arena T κ M ρ n S.generic_cold) ?_
  refine U.small_of_constants _ ?_ hb _ (Bank.unit_vars hE hd hb hw)
  intro c
  rw [S.cold_emb]
  by_cases he : c = 0
  · rw [he,map_zero]; exact zero_le_one
  exact (trivAV_eq_one he).le

theorem Bank.at_zoom [Algebra.IsAlgebraic ℚ F] (Z : Zoom S) (v : FinPlace K)
    (hE : P.Separated T κ (κ*M+1) ρ d) (hd : 0 ≤ d) (hm : 0 ≤ κ*M) :
    ∀ᶠ k in Z.U, U.AtPrice P S T κ M d ρ (Z.b k) (S.lab (Z.cold v k)) := by
  filter_upwards [U.small_eventually (Z.coldLab v) S.arena.emb] with k hf
  have ha := S.generic_lab (Z.cold v k)
  have hw := P.onAxis_av S.arena T κ M ρ (Z.b k) ha
  exact U.rated hE hd (Z.b_pos_real k) hw (le_add_of_nonneg_left hm)
    (P.diagonal_av S.arena T κ M ρ (Z.b k) ha) (hf _ (Bank.unit_vars hE hd (Z.b_pos_real k) hw))

variable {U n} {p : PriceAt S.B}
  (H : U.AtPrice P S T κ M d ρ n p)
include H

theorem Bank.AtPrice.inside (x : P.Assign n) (j : Fin (N+1)) (i : D) :
    p.av (U.pulse P e f S.arena.emb (P.point S.arena T κ M ρ n)
      (1-P.diagonal S.arena T κ M ρ n) x j i) ≤ 1 := by
  unfold Bank.AtPrice at H
  exact H.stream_bounded _ _
    (fun j i => abv_le_one_of_isIntegral p.ultra ((P.source_int e x j i).map S.arena.emb.toIntAlgHom))
    (fun j i => abv_le_one_of_isIntegral p.ultra
      ((P.echo_int f (P.parcel j x) i).map S.arena.emb.toIntAlgHom)) j i

theorem Bank.AtPrice.sound (i : D) (x : P.Assign n) :
    p.av (S.arena.eval (P.targetWeight T κ M ρ n) (U.output P e f n i x)) ≤ 1 := by
  rw [Bank.evaluated]
  unfold Bank.AtPrice at H
  exact H.carrier_bound _ _
    (fun j i => abv_le_one_of_isIntegral p.ultra ((P.source_int e x j i).map S.arena.emb.toIntAlgHom))
    (fun j i => abv_le_one_of_isIntegral p.ultra
      ((P.echo_int f (P.parcel j x) i).map S.arena.emb.toIntAlgHom)) i

theorem Bank.AtPrice.local_score (j : Fin N) (i : D) (r : Packet D X n) :
    Grade p n d (U.localValue P e f S.arena.emb (P.point S.arena T κ M ρ n)
      (1-P.diagonal S.arena T κ M ρ n) j i r) := by
  unfold Bank.AtPrice at H
  exact H.revise_grade j i _ _
    (fun i => abv_le_one_of_isIntegral p.ultra ((P.note_int e r i).map S.arena.emb.toIntAlgHom))
    (fun i => abv_le_one_of_isIntegral p.ultra ((P.echo_int f r i).map S.arena.emb.toIntAlgHom))

end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end FileGBWeave

section FileGBCascade
/-!
# 有限层的高斯变换

在闭多圆盘内递推反馈矩阵与读数。只在各边的圆周上结算能量。
末层没有虚设的边，因而层数为零也使用同一递推。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Quadratic
open Matrix Finset
open scoped Classical Matrix BigOperators

abbrev ArrayVec (D : Type) (N : ℕ) := Fin (N+1) → Vec D

structure Chain (D : Type) [Fintype D] [DecidableEq D] (N : ℕ) where
  last : Mat D
  atStep : Fin N → Node D

namespace Chain
variable {D I : Type} [Fintype D] [DecidableEq D] {N : ℕ}
  (B : Chain D N) (d x : ArrayVec D N)

def lower (j : Fin (N+1)) : Mat D := Fin.lastCases B.last (fun i => (B.atStep i).L) j

theorem lower_last : B.lower (Fin.last N) = B.last := by rw [lower,Fin.lastCases_last]

theorem lower_step (j : Fin N) : B.lower j.castSucc = (B.atStep j).L := by
  rw [lower,Fin.lastCases_castSucc]

def back (j : Fin (N+1)) : Mat D :=
  Fin.reverseInduction (motive := fun _ => Mat D) 0
    (fun i Y => (B.atStep i).gate.turn (rotate (d i.succ) Y)) j

def feedback (j : Fin (N+1)) := rotate (d j) (B.back d j)

theorem back_last : B.back d (Fin.last N) = 0 := by rw [back,Fin.reverseInduction_last]

theorem back_step (j : Fin N) : B.back d j.castSucc =
    (B.atStep j).gate.turn (B.feedback d j.succ) := by
  rw [back,Fin.reverseInduction_castSucc]
  rfl

def signal (j : Fin (N+1)) : Vec D :=
  Fin.reverseInduction (motive := fun _ => Vec D) (x (Fin.last N))
    (fun i => (B.atStep i).step (B.back d i.succ) (B.lower i.succ)
      (d i.succ) (x i.castSucc)) j

theorem signal_last : B.signal d x (Fin.last N) = x (Fin.last N) := by
  rw [signal,Fin.reverseInduction_last]

theorem signal_step (j : Fin N) : B.signal d x j.castSucc =
    (B.atStep j).step (B.back d j.succ) (B.lower j.succ)
      (d j.succ) (x j.castSucc) (B.signal d x j.succ) := by
  rw [signal,Fin.reverseInduction_castSucc]
  rfl

def read (j : Fin (N+1)) := diagonal (d j) *ᵥ B.lower j *ᵥ B.signal d x j

def fee (j : Fin N) : ℂ :=
  (B.atStep j).gate.charge (B.read d x j.succ) (B.feedback d j.succ)
    ((B.atStep j).H *ᵥ x j.castSucc)

def tailFee : ℂ :=
  let y := B.last *ᵥ x (Fin.last N)
  star y ⬝ᵥ y

def bill (j : Fin (N+1)) : ℂ :=
  Fin.reverseInduction (motive := fun _ => ℂ) (B.tailFee x) (fun i y => y + B.fee d x i) j

theorem bill_last : B.bill d x (Fin.last N) = B.tailFee x := by
  rw [bill,Fin.reverseInduction_last]

theorem bill_step (j : Fin N) :
    B.bill d x j.castSucc = B.bill d x j.succ + B.fee d x j := by
  rw [bill,Fin.reverseInduction_castSucc]
  rfl

theorem telescope : B.bill d x 0 = B.tailFee x + ∑ j, B.fee d x j := by
  have he : (∑ i : Fin N, B.bill d x i.castSucc) + B.bill d x (Fin.last N) =
      B.bill d x 0 + ∑ i : Fin N, B.bill d x i.succ :=
    (Fin.sum_univ_castSucc (B.bill d x)).symm.trans (Fin.sum_univ_succ (B.bill d x))
  simp_rw [B.bill_step,B.bill_last,sum_add_distrib] at he
  exact add_right_cancel (he.symm.trans (by abel))

theorem feedback_zero (j : Fin (N+1)) : B.feedback 0 j = 0 := by
  simp only [feedback,rotate,Pi.zero_apply,diagonal_zero',zero_mul]

theorem read_zero (j : Fin (N+1)) : B.read 0 x j = 0 := by
  simp only [read,Pi.zero_apply,diagonal_zero',zero_mulVec]

theorem fee_zero (j : Fin N) :
    let y := (B.atStep j).H *ᵥ x j.castSucc
    B.fee 0 x j = (star y ⬝ᵥ y) - (y ⬝ᵥ (B.atStep j).gate.C *ᵥ y) := by
  rw [fee,B.read_zero,B.feedback_zero,Gate.charge_zero]

theorem good (hd : ∀ j i, ‖d j i‖ ≤ 1) (j : Fin (N+1)) : Interior (B.back d j) := by
  induction j using Fin.reverseInduction with
  | last => rw [back_last]; exact origin
  | cast j ih =>
    rw [back_step]
    exact (B.atStep j).gate.strict_turn (ih.rotate (hd _))

theorem strict (hd : ∀ j i, ‖d j i‖ ≤ 1) (j : Fin (N+1)) : Interior (B.feedback d j) :=
  (B.good d hd j).rotate (hd _)

theorem states (hd : ∀ j i, ‖d j i‖ = 1) (j : Fin (N+1)) :
    ∃ s : State D, s.W = B.lower j *ᵥ B.signal d x j ∧ s.X = B.back d j ∧
      s.Q = (B.bill d x j).re := by
  induction j using Fin.reverseInduction with
  | last =>
    rw [lower_last,signal_last,back_last,bill_last]
    exact ⟨State.seed _,rfl,rfl,rfl⟩
  | cast j ih =>
    obtain ⟨s,hW,hX,hQ⟩ := ih
    obtain ⟨t,ht,hm,ha⟩ := (B.atStep j).account _ _ _ s hX (hd j.succ) (x j.castSucc) _ hW
    rw [lower_step,signal_step,back_step,bill_step,Complex.add_re,← hQ]
    exact ⟨t,ht,hm,ha⟩

theorem at_top (hd : ∀ j i, ‖d j i‖ = 1) :
    ∃ s : State D, s.W = B.read d x 0 ∧ s.X = B.feedback d 0 ∧
      s.Q = (B.bill d x 0).re := by
  obtain ⟨s,hW,hX,hQ⟩ := B.states d x hd 0
  refine ⟨s.rotateBy (hd 0),congrArg (diagonal (d 0) *ᵥ ·) hW,
    congrArg (rotate (d 0)) hX,(s.same_energy (hd 0)).trans hQ⟩

def Respects (g : D → I) := Grouped g B.last ∧ ∀ j, (B.atStep j).Respects g

namespace Respects
variable {B} {g : D → I} (h : B.Respects g)
include h

theorem lower (j : Fin (N+1)) : Grouped g (B.lower j) := by
  cases j using Fin.lastCases with
  | last => rw [lower_last];exact h.1
  | cast j => rw [lower_step];exact (h.2 j).lower

theorem back (j : Fin (N+1)) : Grouped g (B.back d j) := by
  induction j using Fin.reverseInduction with
  | last => rw [back_last]; exact grouped_zero g
  | cast j ih =>
    rw [back_step]
    exact (h.2 j).1.turn (ih.rotate _)

end Respects
end Chain
end OAI.NumberTheory.Beal.Gauss.Quadratic
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Quadratic
open Matrix Finset
open scoped Classical Matrix BigOperators

variable {Ω D : Type} [TopologicalSpace Ω] [CompactSpace Ω] [Fintype D] [DecidableEq D]
  {N : ℕ} {A : Approximation.Algebra Ω}

theorem Node.closed_step (B : Node D) {X : Ω → Mat D} {d y : Ω → Vec D}
    (hx : A.regular X) (hd : A.vector d) (hy : A.vector y)
    (hi : ∀ z, Interior (rotate (d z) (X z))) (R : Mat D) (x : Vec D) :
    A.vector (fun z => B.step (X z) R (d z) x (y z)) := by
  simp_rw [B.apply_factor]
  have hm := B.gate.factor_closed hx hd hi
  have hw := (hd.diag.act ((A.fixed_matrix R).act hy)).add (A.fixed (B.H *ᵥ x))
  exact (A.fixed_matrix B.U).act (hw.add ((hd.diag.mul hm).act
    ((A.fixed (star (B.H *ᵥ x))).sub ((A.fixed_matrix B.gate.C).act hw))))

namespace Chain
variable (B : Chain D N) (x : ArrayVec D N)
  {d : Ω → ArrayVec D N} (ha : ∀ j, A.vector (fun z => d z j))
  (hd : ∀ z j i, ‖d z j i‖ ≤ 1)

include ha hd

theorem closed_back (j : Fin (N+1)) : A.regular (fun z => B.back (d z) j) := by
  induction j using Fin.reverseInduction with
  | last =>
    simp_rw [back_last]
    exact A.fixed_matrix 0
  | cast j ih =>
    simp_rw [back_step]
    exact (B.atStep j).gate.closed_turn (((ha _).diag.mul ih).mul (ha _).diag)
      (fun z => B.strict (d z) (hd z) _)

theorem closed_feedback (j : Fin (N+1)) : A.regular (fun z => B.feedback (d z) j) :=
  ((ha j).diag.mul (B.closed_back ha hd j)).mul (ha j).diag

theorem closed_factor (j : Fin N) :
    A.regular (fun z => (B.atStep j).gate.factor (B.back (d z) j.succ) (d z j.succ)) :=
  (B.atStep j).gate.factor_closed (B.closed_back ha hd j.succ) (ha _)
    (fun z => B.strict (d z) (hd z) _)

theorem closed_cross (j : Fin N) :
    A.regular (fun z => (B.atStep j).cross (B.back (d z) j.succ) (d z j.succ)) :=
  (B.closed_factor ha hd j).mul (A.fixed_matrix _)

theorem closed_local (j : Fin N) :
    A.regular (fun z => (B.atStep j).localPart (B.back (d z) j.succ) (d z j.succ)) :=
  (B.closed_cross ha hd j).mul (A.fixed_matrix _)

theorem closed_reflected (j : Fin N) :
    A.regular (fun z => (B.atStep j).reflected (B.back (d z) j.succ) (d z j.succ)) :=
  (B.closed_factor ha hd j).mul (A.fixed_matrix _)

theorem closed_signal (j : Fin (N+1)) : A.vector (fun z => B.signal (d z) x j) := by
  induction j using Fin.reverseInduction with
  | last =>
    simp_rw [signal_last]
    exact A.fixed _
  | cast j ih =>
    simp_rw [signal_step]
    exact (B.atStep j).closed_step (B.closed_back ha hd _) (ha _) ih
      (fun z => B.strict (d z) (hd z) _) _ _

theorem closed_read (j : Fin (N+1)) : A.vector (fun z => B.read (d z) x j) :=
  (ha j).diag.act ((A.fixed_matrix (B.lower j)).act (B.closed_signal x ha hd j))

theorem closed_fee (j : Fin N) : (fun z => B.fee (d z) x j) ∈ A.ring :=
  (B.atStep j).gate.closed_charge (B.closed_feedback ha hd j.succ)
    (fun z => B.strict (d z) (hd z) _) (B.closed_read x ha hd j.succ) _

theorem closed_bill (j : Fin (N+1)) : (fun z => B.bill (d z) x j) ∈ A.ring := by
  induction j using Fin.reverseInduction with
  | last =>
    simp_rw [bill_last]
    exact A.constant _
  | cast j ih =>
    simp_rw [bill_step]
    exact A.ring.add_mem ih (B.closed_fee x ha hd j)

end Chain
end OAI.NumberTheory.Beal.Gauss.Quadratic
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Quadratic.Chain
open Matrix Finset
open scoped Classical Matrix BigOperators

variable {D Ω Ω' : Type} [Fintype D] [DecidableEq D]
  [TopologicalSpace Ω] [TopologicalSpace Ω'] [CompactSpace Ω]
  {A : Approximation.Algebra Ω} {N : ℕ} (B : Chain D N)
  {d : Ω → ArrayVec D N} (ha : ∀ j, A.vector (fun z => d z j))
  (hd : ∀ z j i, ‖d z j i‖ ≤ 1) {f : Ω' → Ω} (hf : Continuous f)
  {x : Ω' → ArrayVec D N} (hx : ∀ j, Continuous (fun z => x z j))

include ha hd hf hx

theorem continuous_signal (j : Fin (N+1)) :
    Continuous (fun z => B.signal (d (f z)) (x z) j) := by
  induction j using Fin.reverseInduction with
  | last => simp_rw [signal_last]; exact hx _
  | cast j ih =>
    simp_rw [signal_step,Node.apply_factor]
    have hl := (B.closed_factor ha hd j).continuous.comp hf
    have ht := (ha j.succ).diag.continuous.comp hf
    have hu := hx j.castSucc
    simp only [Function.comp_def] at hl ht
    fun_prop

theorem continuous_fee (j : Fin N) :
    Continuous (fun z => B.fee (d (f z)) (x z) j) := by
  have hs := B.continuous_signal ha hd hf hx j.succ
  have hm := B.closed_feedback ha hd j.succ
  have hr := hm.continuous.comp hf
  have hl := ((B.atStep j).gate.closed_link hm
    (fun z => B.strict (d z) (hd z) j.succ)).continuous.comp hf
  have ht := (ha j.succ).diag.continuous.comp hf
  have hu := hx j.castSucc
  simp only [Function.comp_def] at hr hl ht
  unfold fee read Gate.charge Gate.solve Gate.shifted
  fun_prop

theorem continuous_bill (j : Fin (N+1)) :
    Continuous (fun z => B.bill (d (f z)) (x z) j) := by
  induction j using Fin.reverseInduction with
  | last =>
    simp_rw [bill_last]
    have h := hx (Fin.last N)
    simp only [tailFee]
    fun_prop
  | cast j ih =>
    simp_rw [bill_step]
    exact ih.add (B.continuous_fee ha hd hf hx j)

end OAI.NumberTheory.Beal.Gauss.Quadratic.Chain
end

/-!
# 原始噪声字母的两个矩

对整个直积字母表求和。每个素数的完整根网格贡献零，额外的那一个字母贡献一。
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Seed
open Filter Topology Finset
open scoped Classical BigOperators

variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]

theorem grid_sum {m k : ℕ} (z : F) (hz : IsPrimitiveRoot z (m-1))
    (hk : 0 < k) (hl : k < m-1) :
    ∑ a : Fin m, (z ^ (a.val-1)) ^ k = 1 := by
  cases m with
  | zero => omega
  | succ m =>
    rw [Nat.succ_sub_one] at hz hl
    have hu : (z^k)^m = 1 := by rw [pow_right_comm,hz.pow_eq_one,one_pow]
    have he : ∑ j ∈ range m, (z^k)^j = 0 := by
      have h := geom_sum_mul (z^k) m
      rw [hu,sub_self] at h
      exact (mul_eq_zero.mp h).resolve_right
        (sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt hk.ne' hl))
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Nat.zero_sub,pow_zero,one_pow,Fin.val_succ,Nat.add_sub_cancel]
    rw [← Fin.sum_univ_eq_sum_range] at he
    exact (congrArg (1 + ·) (sum_congr rfl fun j _ => pow_right_comm z j.val k)).trans
      (by rw [he,add_zero])

theorem slot_sum (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (p : Nat.Primes)
    {n k : ℕ} (hn : 1 ≤ n) (hk : 0 < k) (hk' : k ≤ 2) :
    ∑ a : Fin (q p n), slot F a ^ k = 1 := by
  have hd : 4 ≤ q p n := by
    calc
      4 = 2^2 := by decide
      _ ≤ p.val^2 := Nat.pow_le_pow_left p.property.two_le _
      _ ≤ _ := Nat.pow_le_pow_right p.property.pos (by omega)
  exact grid_sum _ (root_isPrimitiveRoot F p n) hk (by omega)

theorem seed_sum (F : Type) [Field F] [CharZero F] [IsAlgClosed F]
    {b : ℝ} [fi : Fintype (Seed b)] {k : ℕ}
    (hb : 1 ≤ cutoff b) (hk : 0 < k) (hk' : k ≤ 2) :
    ∑ a : Seed b, value F a ^ k = 1 := by
  letI : Fintype (Index b) := Fintype.ofFinite _
  let U := fun p : Index b => Fin (q p.val (cutoff b))
  have he : fi = (inferInstanceAs (Fintype (∀ p, U p))) := Subsingleton.elim _ _
  rw [he]
  simp_rw [value_eq,← Finset.prod_pow]
  have hx := Fintype.prod_sum (κ := U) (fun p a => slot F (p := p.val) (n := cutoff b) a ^ k)
  exact hx.symm.trans (prod_eq_one fun p _ => slot_sum F p.val hb hk hk')

theorem moment {b : ℝ} [Fintype (Seed b)] (σ : F →+* ℂ) {k : ℕ}
    (hb : 1 ≤ cutoff b) (hk : 0 < k) (hk' : k ≤ 2) :
    (𝔼 a : Seed b, σ (value F a) ^ k) = ((Nat.card (Seed b) : ℂ))⁻¹ := by
  rw [Fintype.expect_eq_sum_div_card,Nat.card_eq_fintype_card]
  simp_rw [← map_pow,← map_sum,seed_sum F hb hk hk',map_one,one_div]

theorem q_le_card {b : ℝ} (p : Index b) : q p.val (cutoff b) ≤ Nat.card (Seed b) := by
  let f := fun a : Fin (q p.val (cutoff b)) =>
    Function.update (fun u : Index b => (0 : Fin (q u.val (cutoff b)))) p a
  have hi : Function.Injective f := by
    intro a c h
    simpa [f] using congrFun h p
  simpa only [Seed,Nat.card_fin] using Nat.card_le_card_of_injective f hi

theorem large : Tendsto (fun b => Nat.card (Seed b)) atTop atTop := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  refine tendsto_atTop_mono' atTop ?_ ((tends_q p).comp tends_cutoff)
  filter_upwards [tends_cutoff.eventually (eventually_gt_atTop p.val)] with b hb
  exact q_le_card (b := b) ⟨p,hb⟩

theorem tiny : Tendsto (fun n : ℕ => ((Nat.card (Seed n) : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp (large.comp tendsto_natCast_atTop_atTop))

end OAI.NumberTheory.Beal.Seed
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Noise
open Filter Topology Finset
open scoped Classical BigOperators ComplexConjugate

variable {I A : Type} [Fintype I] [Fintype A] [Nonempty A]

theorem one_coord [Fintype (I → A)] (i : I) (p : A → ℂ) :
    (𝔼 x : I → A, p (x i)) = 𝔼 a, p a := by
  calc
    _ = 𝔼 a : A × ({j // j ≠ i} → A), p a.1 :=
      Fintype.expect_equiv (Equiv.piSplitAt i (fun _ => A)) _ _ (fun _ => rfl)
    _ = _ := by rw [← univ_product_univ,expect_product];simp

theorem pair_coord [Fintype (I → A)] {i j : I} (h : i ≠ j) (p q : A → ℂ) :
    (𝔼 x : I → A, p (x i) * q (x j)) = (𝔼 a, p a) * 𝔼 b, q b := by
  let k : {u // u ≠ i} := ⟨j,h.symm⟩
  calc
    _ = 𝔼 a : A × ({u // u ≠ i} → A), p a.1 * q (a.2 k) :=
      Fintype.expect_equiv (Equiv.piSplitAt i (fun _ => A)) _ _ (fun _ => rfl)
    _ = _ := by
      rw [← univ_product_univ,expect_product,← Fintype.expect_mul_expect p
        (fun x : {u // u ≠ i} → A => q (x k)),one_coord k q]

def turn (b : Bool) (z : ℂ) := if b then conj z else z

theorem turn_product {z : ℂ} (h : ‖z‖ = 1) (a b : Bool) :
    turn a z * turn b z = if a = b then turn a (z^2) else 1 := by
  have hz : z * conj z = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h];simp
  cases a <;> cases b <;> simp [turn,sq,hz,mul_comm (conj z) z]

structure Law (f : A → ℂ) (d : ℝ) : Prop where
  norm : ∀ a, ‖f a‖ = 1
  first : (𝔼 a, f a) = d
  second : (𝔼 a, (f a)^2) = d

theorem turn_mean (p : A → ℂ) {d : ℝ} (h : (𝔼 a, p a) = d) (b : Bool) :
    (𝔼 a, turn b (p a)) = d := by
  cases b
  · exact h
  have he := congrArg (conj : ℂ →+* ℂ) h
  rw [Fintype.expect_eq_sum_div_card,map_div₀,map_sum,map_natCast,Complex.conj_ofReal] at he
  rw [Fintype.expect_eq_sum_div_card]
  exact he

abbrev Label (I : Type) := Option (I × Bool)

def feature (i : Label I) (x : I → ℂ) : ℂ :=
  match i with
  | none => 1
  | some j => turn j.2 (x j.1)

def covariance (d : ℝ) : Label I → Label I → ℂ
  | none,none => 1
  | none,some _ => d
  | some _,none => d
  | some i,some j =>
      if i.1 = j.1 then (if i.2 = j.2 then d else 1) else (d:ℂ) * d

theorem covariance_continuous (i j : Label I) :
    Continuous (fun d : ℝ => covariance d i j) := by
  cases i <;> cases j <;> simp only [covariance]
  all_goals try split_ifs
  all_goals fun_prop

theorem Law.both [Fintype (I → A)] {f : A → ℂ} {d : ℝ} (h : Law f d) (i j : Label I) :
    (𝔼 x : I → A, feature i (f ∘ x) * feature j (f ∘ x)) = covariance d i j := by
  rcases i with _|⟨i,a⟩ <;> rcases j with _|⟨j,b⟩
  · simp [feature,covariance]
  · simp only [feature,one_mul,covariance,Function.comp_apply]
    exact (one_coord j (fun x => turn b (f x))).trans (turn_mean _ h.first b)
  · simp only [feature,mul_one,covariance,Function.comp_apply]
    exact (one_coord i (fun x => turn a (f x))).trans (turn_mean _ h.first a)
  simp only [feature,covariance,Function.comp_apply]
  by_cases he : i = j
  · subst j
    rw [if_pos rfl]
    simp_rw [turn_product (h.norm _) a b]
    split
    · exact (one_coord i (fun x => turn a ((f x)^2))).trans (turn_mean _ h.second a)
    exact Fintype.expect_const 1
  rw [if_neg he,pair_coord he (fun x => turn a (f x)) (fun x => turn b (f x)),
    turn_mean _ h.first a,turn_mean _ h.first b]

def grid (b : Bool × Bool) : ℂ :=
  (if b.1 then (-1:ℂ) else 1) * (if b.2 then Complex.I else 1)

theorem exact_grid : Law grid 0 := by
  constructor
  · rintro ⟨a,b⟩
    cases a <;> cases b <;> simp [grid]
  · rw [Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type]
    simp [Fintype.sum_bool,grid]
    <;> ring
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type]
  simp [Fintype.sum_bool,grid,Complex.I_sq]
  <;> ring

theorem actual {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    {b : ℝ} [Fintype (Seed b)] (σ : F →+* ℂ) (hb : 1 ≤ Seed.cutoff b) :
    Law (fun a : Seed b => σ (Seed.value F a)) (Nat.card (Seed b) : ℝ)⁻¹ := by
  refine ⟨fun _ => Seed.norm_embedding_value _ _ _,?_,?_⟩
  · simpa only [pow_one,Complex.ofReal_inv,Complex.ofReal_natCast] using
      Seed.moment σ hb (k := 1) (by decide) (by decide)
  simpa only [Complex.ofReal_inv,Complex.ofReal_natCast] using
    Seed.moment σ hb (k := 2) (by decide) (by decide)

end OAI.NumberTheory.Beal.Gauss.Noise
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Noise
open Filter Topology Finset
open scoped Classical BigOperators ComplexConjugate

variable {Ω I J : Type} [TopologicalSpace Ω] [Fintype I]

def Moment (g : Ω → (I → ℂ) → ℂ) : Prop :=
  ∃ p : ℝ → Ω → ℂ, Continuous (Function.uncurry p) ∧
    ∀ (A : Type) [Fintype A] [Nonempty A] (v : A → ℂ) (d : ℝ), Law v d →
      ∀ z, (𝔼 x : I → A, g z (v ∘ x)) = p d z

namespace Moment
variable {g h : Ω → (I → ℂ) → ℂ}

theorem basis (i j : Label I) :
    Moment (fun _ : Ω => fun x => feature i x * feature j x) := by
  refine ⟨fun d _ => covariance d i j,
    (covariance_continuous i j).comp continuous_fst,?_⟩
  intro A _ _ v d hv _
  exact hv.both i j

theorem constant {c : Ω → ℂ} (hc : Continuous c) :
    Moment (fun z => fun _ : I → ℂ => c z) :=
  ⟨fun _ z => c z,hc.comp continuous_snd,fun _ _ _ _ _ _ _ => Fintype.expect_const _⟩

theorem add (hg : Moment g) (hh : Moment h) :
    Moment (fun z x => g z x + h z x) := by
  obtain ⟨a,ha,ea⟩ := hg
  obtain ⟨b,hb,eb⟩ := hh
  refine ⟨fun d z => a d z+b d z,ha.add hb,?_⟩
  intro A _ _ v d hv z
  rw [expect_add_distrib,ea A v d hv,eb A v d hv]

theorem sub (hg : Moment g) (hh : Moment h) :
    Moment (fun z x => g z x - h z x) := by
  obtain ⟨a,ha,ea⟩ := hg
  obtain ⟨b,hb,eb⟩ := hh
  refine ⟨fun d z => a d z-b d z,ha.sub hb,?_⟩
  intro A _ _ v d hv z
  rw [expect_sub_distrib,ea A v d hv,eb A v d hv]

theorem scale {c : Ω → ℂ} (hc : Continuous c) (h : Moment g) :
    Moment (fun z x => c z * g z x) := by
  obtain ⟨a,ha,ea⟩ := h
  refine ⟨fun d z => c z*a d z,(hc.comp continuous_snd).mul ha,?_⟩
  intro A _ _ v d hv z
  rw [← Finset.mul_expect,ea A v d hv]

theorem sum (s : Finset J) (f : J → Ω → (I → ℂ) → ℂ) (h : ∀ i, Moment (f i)) :
    Moment (fun z x => ∑ i ∈ s, f i z x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact constant continuous_const
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a).add ih

theorem uniform [CompactSpace Ω] (hg : Moment g) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d in 𝓝 (0:ℝ), ∀ (A : Type) [Fintype A] [Nonempty A] (v : A → ℂ), Law v d →
      ∀ z, ‖(𝔼 x : I → A, g z (v ∘ x)) - 𝔼 x : I → Bool × Bool, g z (grid ∘ x)‖ < ε := by
  obtain ⟨p,hp,ep⟩ := hg
  have h : ∀ᶠ d in 𝓝 (0:ℝ), ∀ z ∈ (Set.univ : Set Ω), ‖p d z - p 0 z‖ < ε := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro z _
    have h₀ : Continuous (fun u : ℝ × Ω => p 0 u.2) :=
      hp.comp (continuous_const.prodMk continuous_snd)
    exact (((hp.sub h₀).norm.tendsto ((0:ℝ),z)).eventually
      (gt_mem_nhds (show ‖p 0 z-p 0 z‖ < ε by simpa using he)))
  filter_upwards [h] with d hd
  intro A _ _ v hv z
  rw [ep A v d hv,ep _ grid 0 exact_grid]
  exact hd z (Set.mem_univ _)

end Moment

inductive Affine (I Ω : Type) [TopologicalSpace Ω] :
    (Ω → (I → ℂ) → ℂ) → Prop
  | base (i : Label I) : Affine I Ω (fun _ x => feature i x)
  | add {f g} : Affine I Ω f → Affine I Ω g → Affine I Ω (fun z x => f z x + g z x)
  | scale {c : Ω → ℂ} {f} : Continuous c → Affine I Ω f →
      Affine I Ω (fun z x => c z * f z x)

namespace Affine
variable {g h : Ω → (I → ℂ) → ℂ}

theorem fixed {c : Ω → ℂ} (hc : Continuous c) :
    Affine I Ω (fun z _ => c z) := by
  simpa only [feature,mul_one] using scale hc (base (Ω := Ω) (I := I) none)

theorem letter (i : I) : Affine I Ω (fun _ x => x i) := base (some (i,false))

theorem sub (hg : Affine I Ω g) (hh : Affine I Ω h) :
    Affine I Ω (fun z x => g z x - h z x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using
    hg.add (scale (continuous_const (y := (-1:ℂ))) hh)

theorem conjugate (hg : Affine I Ω g) : Affine I Ω (fun z x => star (g z x)) := by
  induction hg with
  | base i =>
    rcases i with _|⟨i,b⟩
    · simpa [feature] using (base (Ω := Ω) (I := I) none)
    cases b
    · exact base (some (i,true))
    simpa [feature,turn,Complex.star_def] using (letter (Ω := Ω) i)
  | add _ _ ih jh =>
    simp only [star_add]
    exact ih.add jh
  | scale hc _ ih =>
    simp only [star_mul',Complex.star_def] at *
    exact scale hc.star ih

theorem sum (s : Finset J) (f : J → Ω → (I → ℂ) → ℂ) (h : ∀ i, Affine I Ω (f i)) :
    Affine I Ω (fun z x => ∑ i ∈ s, f i z x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact fixed continuous_const
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a).add ih

theorem first_product (i : Label I) (hh : Affine I Ω h) :
    Moment (fun z x => feature i x * h z x) := by
  induction hh with
  | base j => exact Moment.basis i j
  | add _ _ ih jh => simp only [mul_add];exact ih.add jh
  | @scale c f hc _ ih =>
    simp only [mul_left_comm (feature i _) (c _)]
    exact Moment.scale hc ih

theorem product (hg : Affine I Ω g) (hh : Affine I Ω h) :
    Moment (fun z x => g z x * h z x) := by
  induction hg with
  | base i => exact first_product i hh
  | add _ _ ih jh => simp only [add_mul];exact ih.add jh
  | scale hc _ ih => simp only [mul_assoc];exact Moment.scale hc ih

end Affine
end OAI.NumberTheory.Beal.Gauss.Noise
end

/-!
# 每份真实噪声在有限层中的二次矩

反馈矩阵只依赖相位。故每个读数对噪声与其共轭仿射，
所有能量项的平均都只依赖前二阶矩。再以同一解析函数校正平均费用。
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Quadratic
open Matrix Finset Noise Filter Topology
open scoped Classical Matrix BigOperators ComplexConjugate

variable {I D Ω : Type} [TopologicalSpace Ω] [Fintype I] [Fintype D]
  {N : ℕ} {A : Approximation.Algebra Ω}

def LinearNoise (x : Ω → (I → ℂ) → Vec D) : Prop :=
  ∀ i, Affine I Ω (fun z y => x z y i)

namespace LinearNoise
variable {x y : Ω → (I → ℂ) → Vec D}

theorem add (hx : LinearNoise x) (hy : LinearNoise y) :
    LinearNoise (fun z u => x z u + y z u) := fun i => (hx i).add (hy i)

theorem sub (hx : LinearNoise x) (hy : LinearNoise y) :
    LinearNoise (fun z u => x z u - y z u) := fun i => (hx i).sub (hy i)

theorem bar (hx : LinearNoise x) : LinearNoise (fun z u => star (x z u)) :=
  fun i => (hx i).conjugate

theorem act {X : Ω → Mat D} (hx : LinearNoise x) (hX : A.regular X) :
    LinearNoise (fun z u => X z *ᵥ x z u) := by
  intro i
  exact Affine.sum univ (fun j z u => X z i j * x z u j)
    fun j => Affine.scale (Approximation.Algebra.continuous_of_mem (hX i j)) (hx j)

theorem dot (hx : LinearNoise x) (hy : LinearNoise y) :
    Moment (fun z u => x z u ⬝ᵥ y z u) :=
  Moment.sum univ (fun i z u => x z u i * y z u i) (fun i => (hx i).product (hy i))

variable [DecidableEq D] [CompactSpace Ω]

theorem charge (G : Gate D) {X : Ω → Mat D} (ha : A.regular X)
    (hi : ∀ z, Interior (X z)) (hw : LinearNoise x) (hh : LinearNoise y) :
    Moment (fun z u => G.charge (x z u) (X z) (y z u)) := by
  have hs := hw.add (hh.add (hh.bar.act ha))
  have hu := (hs.act (G.closed_link ha hi)).act (A.fixed_matrix G.C)
  exact (((Moment.scale (continuous_const (y := (2:ℂ))) (hh.bar.dot hw)).add
    (hh.bar.dot hh)).add (hh.bar.dot (hh.bar.act ha))).sub (hs.dot hu)

theorem node (B : Node D) {X : Ω → Mat D} {d : Ω → Vec D}
    (ha : A.regular X) (hd : A.vector d) (hi : ∀ z, Interior (rotate (d z) (X z)))
    (R : Mat D) (hx : LinearNoise x) (hy : LinearNoise y) :
    LinearNoise (fun z u => B.step (X z) R (d z) (x z u) (y z u)) := by
  simp_rw [B.apply_factor]
  have hh := hx.act (A.fixed_matrix B.H)
  have hw := ((hy.act (A.fixed_matrix R)).act hd.diag).add hh
  have hu := hh.bar.sub (hw.act (A.fixed_matrix B.gate.C))
  exact (hw.add (hu.act (hd.diag.mul (B.gate.factor_closed ha hd hi)))).act (A.fixed_matrix B.U)

end LinearNoise

namespace Chain
variable [DecidableEq D] [CompactSpace Ω]
  (B : Chain D N) {d : Ω → ArrayVec D N} (ha : ∀ j, A.vector (fun z => d z j))
  (hd : ∀ z j i, ‖d z j i‖ ≤ 1)
  {x : (I → ℂ) → ArrayVec D N}
  (hx : ∀ j, LinearNoise (fun _ : Ω => fun u => x u j))

include ha hd hx

theorem affine (j : Fin (N+1)) :
    LinearNoise (fun z u => B.signal (d z) (x u) j) := by
  induction j using Fin.reverseInduction with
  | last => simp_rw [signal_last]; exact hx _
  | cast j ih =>
    simp_rw [signal_step]
    exact LinearNoise.node (B.atStep j) (B.closed_back ha hd _) (ha _)
      (fun z => B.strict (d z) (hd z) _) _ (hx _) ih

theorem fee_moment (j : Fin N) : Moment (fun z u => B.fee (d z) (x u) j) := by
  have hr := ((B.affine ha hd hx j.succ).act (A.fixed_matrix (B.lower j.succ))).act
    (ha j.succ).diag
  exact LinearNoise.charge (B.atStep j).gate (B.closed_feedback ha hd _)
    (fun z => B.strict (d z) (hd z) _) hr ((hx _).act (A.fixed_matrix _))

theorem moment (j : Fin (N+1)) : Moment (fun z u => B.bill (d z) (x u) j) := by
  induction j using Fin.reverseInduction with
  | last =>
    simp_rw [bill_last]
    have h := (hx (Fin.last N)).act (A.fixed_matrix B.last)
    exact h.bar.dot h
  | cast j ih =>
    simp_rw [bill_step]
    exact ih.add (B.fee_moment ha hd hx j)

theorem approximate_bill {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ (E : Type) [Fintype E] [Nonempty E] (v : E → ℂ), Law v r →
      ∀ z, ‖(𝔼 u : I → E, B.bill (d z) (x (v ∘ u)) 0) -
        𝔼 u : I → Bool × Bool, B.bill (d z) (x (grid ∘ u)) 0‖ < ε :=
  (B.moment ha hd hx 0).uniform he

end Chain
end OAI.NumberTheory.Beal.Gauss.Quadratic
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Quadratic
open Matrix Finset Noise Filter Topology
open scoped Classical Matrix BigOperators ComplexConjugate

variable {I D Ω X : Type} [TopologicalSpace Ω] [Fintype I] [Fintype D] [Fintype X]
  {N : ℕ} {A : Approximation.Algebra Ω}

theorem re_mean (f : X → ℂ) : (𝔼 x, f x).re = 𝔼 x, (f x).re := by
  rw [Fintype.expect_eq_sum_div_card,Complex.div_natCast_re,Complex.re_sum,
    Fintype.expect_eq_sum_div_card]

theorem closed_mean (f : Ω → X → ℂ) (h : ∀ x, (fun z => f z x) ∈ A.ring) :
    (fun z => 𝔼 x, f z x) ∈ A.ring := by
  have he : (fun z => 𝔼 x, f z x) =
      (∑ x, fun z => f z x) * (fun _ => (Fintype.card X:ℂ)⁻¹) := by
    funext z
    rw [Fintype.expect_eq_sum_div_card,div_eq_mul_inv,Pi.mul_apply,Finset.sum_apply]
  rw [he]
  exact A.ring.mul_mem (A.ring.sum_mem fun x _ => h x) (A.constant _)

namespace Chain
variable [DecidableEq D] [CompactSpace Ω] (B : Chain D N)
  (x : X → (I → ℂ) → ArrayVec D N)

def ideal (d : ArrayVec D N) :=
  𝔼 a, 𝔼 u : I → Bool × Bool, B.bill d (x a (grid ∘ u)) 0

def tilt (d : ArrayVec D N) := (B.ideal x 0 - B.ideal x d) / 2

def value (d : ArrayVec D N) (a : X) (u : I → ℂ) :=
  (B.tilt x d).re + (B.bill d (x a u) 0).re / 2

theorem tilt_zero : B.tilt x 0 = 0 := by rw [tilt,sub_self,zero_div]

theorem base (d : ArrayVec D N) :
    (B.tilt x d).re + (B.ideal x d).re / 2 = (B.ideal x 0).re / 2 := by
  rw [tilt,Complex.div_ofNat_re,Complex.sub_re]
  ring

variable {d : Ω → ArrayVec D N} (ha : ∀ j, A.vector (fun z => d z j))
  (hd : ∀ z j i, ‖d z j i‖ ≤ 1)

include ha hd

theorem closed_ideal : (fun z => B.ideal x (d z)) ∈ A.ring :=
  closed_mean _ fun a => closed_mean _ fun u => B.closed_bill (x a (grid ∘ u)) ha hd 0

theorem closed_tilt : (fun z => B.tilt x (d z)) ∈ A.ring := by
  simp only [tilt,div_eq_mul_inv]
  exact A.ring.mul_mem (A.ring.sub_mem (A.constant _) (B.closed_ideal x ha hd)) (A.constant _)

theorem closed_gain : (fun z => Complex.exp (B.tilt x (d z))) ∈ A.ring :=
  Approximation.Algebra.exponential (B.closed_tilt x ha hd)

variable [Nonempty X]

theorem mean_price (hx : ∀ a j, LinearNoise (fun _ : Ω => fun u => x a u j))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ (E : Type) [Fintype E] [Nonempty E] (v : E → ℂ), Law v r →
      ∀ z, (𝔼 a, 𝔼 u : I → E, B.value x (d z) a (v ∘ u)) ≤ (B.ideal x 0).re/2 + ε := by
  filter_upwards [eventually_all.mpr fun a => B.approximate_bill ha hd (hx a) he] with r hr
  intro E _ _ v hv z
  let u (a : X) := 𝔼 y : I → E, B.bill (d z) (x a (v ∘ y)) 0
  let w (a : X) := 𝔼 y : I → Bool × Bool, B.bill (d z) (x a (grid ∘ y)) 0
  have hh : (𝔼 a, ((u a).re - (w a).re)) ≤ ε := by
    refine expect_le univ_nonempty fun a _ => ?_
    rw [← Complex.sub_re]
    exact (Complex.re_le_norm _).trans (hr a E v hv z).le
  rw [expect_sub_distrib,← re_mean,← re_mean] at hh
  have h : (𝔼 a, 𝔼 y : I → E, B.value x (d z) a (v ∘ y)) =
      (B.tilt x (d z)).re + (𝔼 a, u a).re / 2 := by
    simp_rw [value,expect_add_distrib,Fintype.expect_const,← Finset.expect_div,
      ← re_mean]
    rfl
  rw [h,← B.base x (d z)]
  change (𝔼 a, u a).re - (B.ideal x (d z)).re ≤ ε at hh
  linarith only [hh,he]

end Chain
end OAI.NumberTheory.Beal.Gauss.Quadratic
end

/-!
# 闭多圆盘的变量和轴上的一致逼近

相位均已除以各轴半径，嵌入的原始多项式自变量仍使用未归一化的半径。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Gauss Gauss.Quadratic NumberField Filter Topology Finset
open Real (exp)
open scoped Classical BigOperators

abbrev Disk (D : Type) (N : ℕ) := Axis D N → Metric.closedBall (0 : ℂ) 1
abbrev Torus (D : Type) (N : ℕ) := Axis D N → Metric.sphere (0 : ℂ) 1

namespace Disk

variable {D K : Type} {N : ℕ} (ρ : D → Fin (N+1) → ℝ)

def zero : Disk D N := fun _ => ⟨0,by simp⟩

def scale (a : Axis D N) : ℂ := exp (ρ a.1 a.2)
def phase (z : Disk D N) (j : Fin (N+1)) (i : D) : ℂ := z ⟨i,j⟩

theorem scale_pos (a : Axis D N) : scale ρ a ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

theorem phase_le (z : Disk D N) (j : Fin (N+1)) (i : D) :
    ‖phase z j i‖ ≤ 1 := mem_closedBall_zero_iff.mp (z ⟨i,j⟩).property

theorem phase_zero : phase (D := D) (N := N) zero = 0 := rfl

def raw (a : Axis D N) : C(Disk D N,ℂ) :=
  ⟨fun z => scale ρ a * (z a).val,continuous_const.mul
    (continuous_subtype_val.comp (continuous_apply a))⟩

theorem raw_eq (z : Disk D N) (i : D) (j : Fin (N+1)) :
    raw ρ ⟨i,j⟩ z = scale ρ ⟨i,j⟩ * phase z j i := rfl

theorem raw_zero (a : Axis D N) : raw ρ a zero = 0 := mul_zero _

def circle (z : Torus D N) : Disk D N :=
  fun a => ⟨(z a).val,Metric.sphere_subset_closedBall (z a).property⟩

theorem circle_continuous : Continuous (circle (D := D) (N := N)) :=
  continuous_pi fun a => ((continuous_subtype_val.comp (continuous_apply a))).subtype_mk _

theorem circle_unit (z : Torus D N) (j : Fin (N+1)) (i : D) :
    ‖phase (circle z) j i‖ = 1 := mem_sphere_zero_iff_norm.mp (z ⟨i,j⟩).property

theorem cover (w : Axis D N → ℂ) (hw : ∀ i j, ‖w ⟨i,j⟩‖ = exp (ρ i j)) :
    ∃ z : Torus D N, (fun a => raw ρ a (circle z)) = w := by
  have h (a : Axis D N) : w a / scale ρ a ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_div,scale,Complex.norm_real,Real.norm_of_nonneg
      (Real.exp_pos _).le,hw,div_self (Real.exp_pos _).ne']
  refine ⟨fun a => ⟨_,h a⟩,?_⟩
  funext a
  exact mul_div_cancel₀ (w a) (scale_pos ρ a)

variable [Field K] [NumberField K] [IsTotallyComplex K] (σ : K →+* ℂ)

def algebra := Approximation.generated σ (raw ρ)

theorem normalized (j : Fin (N+1)) :
    (algebra ρ σ).vector (fun z => phase z j) := by
  intro i
  have he : (fun z => phase z j i) =
      (fun _ => (scale ρ ⟨i,j⟩)⁻¹) * (fun z => raw ρ ⟨i,j⟩ z) := by
    funext z
    rw [Pi.mul_apply,raw_eq,inv_mul_cancel_left₀ (scale_pos ρ _)]
  rw [he]
  exact (algebra ρ σ).ring.mul_mem ((algebra ρ σ).constant _)
    (Approximation.coordinate σ _ _)

end Disk
end OAI.NumberTheory.Beal.WindowPrice.Mux
end

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Disk
open Gauss Gauss.Quadratic NumberField Filter Topology Finset
open Real (exp)
open scoped Classical BigOperators

variable {D K F : Type} {N : ℕ} [Field K] [NumberField K] [IsTotallyComplex K]
  [Field F] (ρ : D → Fin (N+1) → ℝ) (σ : K →+* ℂ)

def probe (z : Disk D N) : Part D N K →+* ℂ :=
  MvPolynomial.eval₂Hom σ (fun a => raw ρ a z)

theorem probe_var (z : Disk D N) (i : D) (j : Fin (N+1)) :
    probe ρ σ z (Bank.V i j) = raw ρ ⟨i,j⟩ z := by
  rw [probe,Bank.V,MvPolynomial.eval₂Hom_X']

theorem probe_at_zero (p : Part D N K) :
    probe ρ σ zero p = σ p.constantCoeff := by
  have he : (fun a => raw ρ a zero) = fun _ => 0 := funext (raw_zero ρ)
  rw [probe,he,MvPolynomial.eval₂Hom_zero']
  rfl

theorem lift_probe (e : K →+* F) (τ : F →+* ℂ) (ht : τ.comp e = σ)
    (w : Axis D N → ℂ) (p : Part D N K) :
    MvPolynomial.eval₂Hom τ w (MvPolynomial.map e p) = MvPolynomial.eval₂Hom σ w p := by
  rw [MvPolynomial.eval₂Hom_map_hom,ht]

def Approaches (p : ℕ → Part D N K) (y : Disk D N → ℂ) : Prop :=
  ∀ z, Tendsto (fun t : ℕ × Disk D N => probe ρ σ t.2 (p t.1))
    (atTop ×ˢ 𝓝 z) (𝓝 (y z))

theorem exists_polys (y : Disk D N → ℂ) (hy : y ∈ (algebra ρ σ).ring) :
    ∃ p, Approaches ρ σ p y :=
  Approximation.approximate σ (raw ρ) hy

def polynomials (y : Disk D N → ℂ) : ℕ → Part D N K :=
  if h : y ∈ (algebra ρ σ).ring then (exists_polys ρ σ y h).choose else 0

theorem works {y : Disk D N → ℂ} (hy : y ∈ (algebra ρ σ).ring) :
    Approaches ρ σ (polynomials ρ σ y) y := by
  rw [polynomials,dif_pos hy]
  exact (exists_polys ρ σ y hy).choose_spec

variable {ρ σ} {y : Disk D N → ℂ} {p : ℕ → Part D N K}

private theorem along_pair {A B C D : Type} {l : Filter A} {m : Filter B} {n : Filter C}
    {k : Filter D} {f : A → B} {g : A → C} {q : B → C → D}
    (h : Tendsto (fun t : B × C => q t.1 t.2) (m ×ˢ n) k)
    (hf : Tendsto f l m) (hg : Tendsto g l n) :
    Tendsto (fun x => q (f x) (g x)) l k := h.comp (hf.prodMk hg)

theorem Approaches.along {A : Type} {l : Filter A} {n : A → ℕ}
    {x : A → Disk D N} {z : Disk D N} (h : Approaches ρ σ p y)
    (hn : Tendsto n l atTop) (hx : Tendsto x l (𝓝 z)) :
    Tendsto (fun t => probe ρ σ (x t) (p (n t))) l (𝓝 (y z)) :=
  along_pair (q := fun i a => probe ρ σ a (p i)) (h z) hn hx

theorem Approaches.atOrigin (h : Approaches ρ σ p y) :
    Tendsto (fun n => σ (p n).constantCoeff) atTop (𝓝 (y zero)) := by
  have hc := h.along (n := id) (x := fun _ : ℕ => zero) (z := zero)
    tendsto_id tendsto_const_nhds
  simpa only [id_eq,probe_at_zero] using hc

set_option maxHeartbeats 1700000 in
theorem Approaches.offset (h : Approaches ρ σ p y) (z : Disk D N) :
    Tendsto (fun t : ℕ × Disk D N =>
        probe ρ σ t.2 (p t.1) - σ (p t.1).constantCoeff)
      (atTop ×ˢ 𝓝 z) (𝓝 (y z-y zero)) :=
  (h z).sub (h.atOrigin.comp tendsto_fst)

end OAI.NumberTheory.Beal.WindowPrice.Mux.Disk
end

/-!
# 从逐层矩阵到许可的一次和二次混列

逐步对照两端的频率。对角的一次主项严格等于真实轴变量。
其余一次校正必须通过更高的轴，二次校正各自保留两端的轴因子。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Gauss Gauss.Quadratic NumberField Filter Topology Finset Matrix
open Real (exp)
open scoped Classical BigOperators Matrix

variable {K X J D I : Type} [Field K] {A : Env X} {N : ℕ}
  [Fintype D] [DecidableEq D] (P : Mux K A J D N)
  (B : Chain D N) (ρ : D → Fin (N+1) → ℝ) (c : ℝ)

structure Tracks (g : D → I) : Prop where
  blocks : B.Respects g
  match_cut : ∀ i k, g i = g k → (P.win k).cut = (P.win i).cut
  ports : ∀ j i k, g i = g k → P.connected j i k
  first : ∀ i, (exp c : ℂ) * B.lower 0 i i = Disk.scale ρ ⟨i,0⟩
  next : ∀ j i, (B.atStep j).U i i * B.lower j.succ i i = Disk.scale ρ ⟨i,j.succ⟩
  lower : ∀ i k, i ≠ k → B.lower 0 i k ≠ 0 → (P.base k).lo < (P.base i).lo
  left : ∀ j i a, (B.atStep j).U i a ≠ 0 → P.nearSide j i a
  right : ∀ (j : Fin N) k a, B.lower j.succ a k ≠ 0 → P.nearSide j k a

namespace Tracks
variable {P B ρ c} {g : D → I} (H : P.Tracks B ρ c g)

def pivot (B : Chain D N) (ρ : D → Fin (N+1) → ℝ) (j : Fin N) (i a : D) :=
  (B.atStep j).U i a / Disk.scale ρ ⟨a,j.succ⟩

def column (B : Chain D N) (ρ : D → Fin (N+1) → ℝ) (j : Fin N) (k a : D) :=
  B.lower j.succ a k / Disk.scale ρ ⟨a,j.succ⟩

def axis (B : Chain D N) (ρ : D → Fin (N+1) → ℝ)
    (j : Fin N) (i k a : D) (_z : Disk D N) :=
  pivot B ρ j i a * B.lower j.succ a k

def feedback (B : Chain D N) (j : Fin N) (z : Disk D N) :=
  (B.atStep j).cross (B.back (Disk.phase z) j.succ) (Disk.phase z j.succ)

def quadratic (B : Chain D N) (ρ : D → Fin (N+1) → ℝ)
    (j : Fin N) (i k a b : D) (z : Disk D N) :=
  -(pivot B ρ j i a * feedback B j z a b * column B ρ j k b)

def own (B : Chain D N) (ρ : D → Fin (N+1) → ℝ)
    (j : Fin N) (i k a : D) (z : Disk D N) :=
  -(pivot B ρ j i a * (B.atStep j).localPart (B.back (Disk.phase z) j.succ)
    (Disk.phase z j.succ) a k)

def dual (B : Chain D N) (ρ : D → Fin (N+1) → ℝ)
    (j : Fin N) (i k a : D) (z : Disk D N) :=
  pivot B ρ j i a * (B.atStep j).reflected (B.back (Disk.phase z) j.succ)
    (Disk.phase z j.succ) a k

variable (B ρ)

theorem head (z : Disk D N) (j : Fin N) (i a : D) :
    Disk.raw ρ ⟨a,j.succ⟩ z * pivot B ρ j i a =
      (B.atStep j).run (Disk.phase z j.succ) i a := by
  rw [Disk.raw_eq,pivot,Node.run,mul_diagonal]
  have hs := Disk.scale_pos ρ ⟨a,j.succ⟩
  field_simp

theorem foot (z : Disk D N) (j : Fin N) (k a : D) :
    Disk.raw ρ ⟨a,j.succ⟩ z * column B ρ j k a =
      Disk.phase z j.succ a * B.lower j.succ a k := by
  rw [Disk.raw_eq,column]
  have hs := Disk.scale_pos ρ ⟨a,j.succ⟩
  field_simp

variable {B ρ}
include H

theorem principal (z : Disk D N) (j : Fin N) (i : D) :
    (B.atStep j).run (Disk.phase z j.succ) i i * B.lower j.succ i i =
      Disk.raw ρ ⟨i,j.succ⟩ z := by
  rw [Disk.raw_eq,← H.next,Node.run,mul_diagonal]
  ring

theorem straight_item (z : Disk D N) (j : Fin N) (i k a : D) :
    (if P.nearSide j i a ∧ P.nearSide j k a ∧
        (i = k → P.freq (j.val+1) k < P.freq (j.val+1) a)
      then Disk.raw ρ ⟨a,j.succ⟩ z * axis B ρ j i k a z else 0) =
      (B.atStep j).run (Disk.phase z j.succ) i a * B.lower j.succ a k -
        (if a = i then (if i = k then Disk.raw ρ ⟨i,j.succ⟩ z else 0) else 0) := by
  by_cases h : i = k ∧ a = i
  · obtain ⟨rfl,rfl⟩ := h
    simp [H.principal]
  have he : (if a = i then (if i = k then Disk.raw ρ ⟨i,j.succ⟩ z else 0) else 0) = 0 := by
    split_ifs with hu hv
    · exact (h ⟨hv,hu⟩).elim
    all_goals rfl
  rw [he,sub_zero]
  split
  · rw [axis,← mul_assoc,head B ρ]
  next hm =>
    rw [Node.run,mul_diagonal]
    by_cases hu : (B.atStep j).U i a = 0
    · rw [hu,zero_mul,zero_mul]
    by_cases hl : B.lower j.succ a k = 0
    · rw [hl,mul_zero]
    exfalso
    refine hm ⟨H.left j i a hu,H.right j k a hl,fun e => ?_⟩
    exact (H.right j k a hl).resolve_left (fun f => h ⟨e,(e.trans f).symm⟩)

theorem higher_item (z : Disk D N) (j : Fin N) (i k a b : D) :
    (if P.nearSide j i a ∧ P.nearSide j k b
      then Disk.raw ρ ⟨a,j.succ⟩ z * Disk.raw ρ ⟨b,j.succ⟩ z * quadratic B ρ j i k a b z
      else 0) = -((B.atStep j).run (Disk.phase z j.succ) i a *
        feedback B j z a b * (Disk.phase z j.succ b * B.lower j.succ b k)) := by
  split
  · rw [quadratic,← head B ρ z j i a,← foot B ρ z j k b]
    ring
  next h =>
    rw [Node.run,mul_diagonal]
    by_cases hu : (B.atStep j).U i a = 0
    · simp [hu]
    by_cases hl : B.lower j.succ b k = 0
    · simp [hl]
    exact (h ⟨H.left j i a hu,H.right j k b hl⟩).elim

end Tracks
end OAI.NumberTheory.Beal.WindowPrice.Mux
end

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Tracks
open Cone Gauss Gauss.Quadratic NumberField Filter Topology Finset Matrix
open Real (exp)
open scoped Classical BigOperators Matrix

variable {K X J D I : Type} [Field K] [NumberField K] [IsTotallyComplex K] {A : Env X}
  {N : ℕ} [Fintype D] [DecidableEq D] {P : Mux K A J D N}
  (B : Chain D N) (ρ : D → Fin (N+1) → ℝ) (σ : K →+* ℂ)

def bank (n : ℕ) : Bank D N K where
  single j i k a := Disk.polynomials ρ σ (axis B ρ j i k a) n
  double j i k a b := Disk.polynomials ρ σ (quadratic B ρ j i k a b) n
  direct j i k a := Disk.polynomials ρ σ (own B ρ j i k a) n
  dual j i k a := Disk.polynomials ρ σ (dual B ρ j i k a) n

theorem quadratic_mem (j : Fin N) (i k a b : D) :
    quadratic B ρ j i k a b ∈ (Disk.algebra ρ σ).ring := by
  have h := B.closed_cross (Disk.normalized ρ σ) Disk.phase_le j
  let C := Disk.algebra ρ σ
  exact C.ring.neg_mem (C.ring.mul_mem
    (C.ring.mul_mem (C.constant (pivot B ρ j i a)) (h a b))
    (C.constant (column B ρ j k b)))

theorem own_mem (j : Fin N) (i k a : D) :
    own B ρ j i k a ∈ (Disk.algebra ρ σ).ring := by
  have h := B.closed_local (Disk.normalized ρ σ) Disk.phase_le j
  let C := Disk.algebra ρ σ
  exact C.ring.neg_mem (C.ring.mul_mem (C.constant (pivot B ρ j i a)) (h a k))

theorem dual_mem (j : Fin N) (i k a : D) :
    dual B ρ j i k a ∈ (Disk.algebra ρ σ).ring := by
  have h := B.closed_reflected (Disk.normalized ρ σ) Disk.phase_le j
  let C := Disk.algebra ρ σ
  exact C.ring.mul_mem (C.constant (pivot B ρ j i a)) (h a k)

variable {B ρ} {c : ℝ} {g : D → I} (H : P.Tracks B ρ c g)
  {L : Type} {l : Filter L} {n : L → ℕ} {x : L → Disk D N} {z : Disk D N}
  (hn : Tendsto n l atTop) (hx : Tendsto x l (𝓝 z))

include H hn hx

set_option maxHeartbeats 1700000 in
theorem straight_limit (j : Fin N) (i k : D) :
    Tendsto (fun t => Disk.probe ρ σ (x t) ((bank B ρ σ (n t)).linear P j i k)) l
      (𝓝 ((B.atStep j).straight (B.lower j.succ) (Disk.phase z j.succ) i k -
        (if i = k then Disk.raw ρ ⟨i,j.succ⟩ z else 0))) := by
  have he : (B.atStep j).straight (B.lower j.succ) (Disk.phase z j.succ) i k -
        (if i = k then Disk.raw ρ ⟨i,j.succ⟩ z else 0) =
      ∑ a, (if P.nearSide j i a ∧ P.nearSide j k a ∧
        (i = k → P.freq (j.val+1) k < P.freq (j.val+1) a)
      then Disk.raw ρ ⟨a,j.succ⟩ z * axis B ρ j i k a z else 0) := by
    simp_rw [H.straight_item]
    rw [sum_sub_distrib,Node.straight,Matrix.mul_apply]
    simp
  rw [he]
  simp only [Bank.linear,map_sum,apply_ite (Disk.probe _ _ _),map_mul,
    Disk.probe_var,map_zero,bank]
  refine tendsto_finsetSum _ fun a _ => ?_
  split
  · have hm : axis B ρ j i k a ∈ (Disk.algebra ρ σ).ring := (Disk.algebra ρ σ).constant _
    exact (((Disk.raw ρ ⟨a,j.succ⟩).continuous.tendsto _).comp hx).mul
      ((Disk.works ρ σ hm).along hn hx)
  exact tendsto_const_nhds

set_option maxHeartbeats 1700000 in
theorem higher_limit (j : Fin N) (i k : D) :
    Tendsto (fun t => Disk.probe ρ σ (x t) ((bank B ρ σ (n t)).higher P j i k)) l
      (𝓝 (-(B.atStep j).higher (B.back (Disk.phase z) j.succ) (B.lower j.succ)
        (Disk.phase z j.succ) i k)) := by
  have he : -(B.atStep j).higher (B.back (Disk.phase z) j.succ) (B.lower j.succ)
        (Disk.phase z j.succ) i k =
      ∑ a, ∑ b, (if P.nearSide j i a ∧ P.nearSide j k b
      then Disk.raw ρ ⟨a,j.succ⟩ z * Disk.raw ρ ⟨b,j.succ⟩ z * quadratic B ρ j i k a b z
      else 0) := by
    simp_rw [H.higher_item]
    conv => rhs; rw [Finset.sum_comm]
    rw [Node.higher,Matrix.mul_apply]
    simp only [mul_diagonal]
    simp only [feedback,Matrix.mul_apply,Finset.sum_mul,Finset.sum_neg_distrib,mul_assoc]
  rw [he]
  simp only [Bank.higher,map_sum,apply_ite (Disk.probe _ _ _),map_mul,
    Disk.probe_var,map_zero,bank]
  refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ?_
  split
  · exact ((((Disk.raw ρ ⟨a,j.succ⟩).continuous.tendsto _).comp hx).mul
      (((Disk.raw ρ ⟨b,j.succ⟩).continuous.tendsto _).comp hx)).mul
      ((Disk.works ρ σ (quadratic_mem B ρ σ j i k a b)).along hn hx)
  exact tendsto_const_nhds

end OAI.NumberTheory.Beal.WindowPrice.Mux.Tracks
end

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Tracks
open Cone Gauss Gauss.Quadratic NumberField Filter Topology Finset Matrix
open Real (exp)
open scoped Classical BigOperators Matrix

variable {K X J D I : Type} [Field K] [NumberField K] [IsTotallyComplex K] {A : Env X}
  {N : ℕ} [Fintype D] [DecidableEq D] {P : Mux K A J D N}
  {B : Chain D N} {ρ : D → Fin (N+1) → ℝ} (σ : K →+* ℂ)
  {c : ℝ} {g : D → I} (H : P.Tracks B ρ c g)
  {L : Type} {l : Filter L} {n : L → ℕ} {x : L → Disk D N} {z : Disk D N}
  (hn : Tendsto n l atTop) (hx : Tendsto x l (𝓝 z)) {u : L → ℂ} (hu : Tendsto u l (𝓝 1))

include H hn hx hu

set_option maxHeartbeats 1700000 in
theorem via_limit (j : Fin N) (i k : D) :
    Tendsto (fun t => (bank B ρ σ (n t)).via P (Disk.probe ρ σ (x t)) (u t) j i k) l
      (𝓝 (((B.atStep j).straight (B.lower j.succ) (Disk.phase z j.succ) -
        (B.atStep j).higher (B.back (Disk.phase z) j.succ) (B.lower j.succ)
          (Disk.phase z j.succ)) i k)) := by
  by_cases hm : P.connected j i k
  · have hs : Tendsto (fun t => Disk.probe ρ σ (x t) (Bank.start j i k)) l
        (𝓝 (if i = k then Disk.raw ρ ⟨i,j.succ⟩ z else 0)) := by
      simp only [Bank.start,apply_ite (Disk.probe _ _ _),Disk.probe_var,map_zero]
      split
      · exact ((Disk.raw ρ ⟨i,j.succ⟩).continuous.tendsto _).comp hx
      exact tendsto_const_nhds
    have he := hs.add (hu.mul ((H.straight_limit σ hn hx j i k).add
      (H.higher_limit σ hn hx j i k)))
    simp only [Bank.via,ite_eq_left hm,Matrix.sub_apply]
    rw [one_mul,← add_assoc,add_comm (if i = k then Disk.raw ρ ⟨i,j.succ⟩ z else 0),
      sub_add_cancel,← sub_eq_add_neg] at he
    exact he
  have hg : g i ≠ g k := fun he => hm (H.ports j i k he)
  have hl := H.blocks.lower j.succ
  have hb := H.blocks.back (Disk.phase z) j.succ
  have hs := (H.blocks.2 j).straight (d := Disk.phase z j.succ) hl i k hg
  have hi := (H.blocks.2 j).higher (d := Disk.phase z j.succ) hb hl i k hg
  simp only [Bank.via,ite_eq_right hm,Matrix.sub_apply,hs,hi,sub_zero]
  exact tendsto_const_nhds

set_option maxHeartbeats 1700000 in
omit hu in
theorem local_limit (j : Fin N) (i k : D) {v : Vec D} {w : L → Vec D}
    (hv : ∀ a, Tendsto (fun t => w t a) l (𝓝 (v a))) :
    Tendsto (fun t => if (P.win k).cut = (P.win i).cut then
      ∑ a, Disk.probe ρ σ (x t) (Bank.V a j.succ) *
        (Disk.probe ρ σ (x t) ((bank B ρ σ (n t)).direct j i k a) * w t k +
         Disk.probe ρ σ (x t) ((bank B ρ σ (n t)).dual j i k a) * star (w t) k) else 0) l
      (𝓝 ((((B.atStep j).run (Disk.phase z j.succ) *
        (B.atStep j).reflected (B.back (Disk.phase z) j.succ) (Disk.phase z j.succ)) i k) *
        star v k - (((B.atStep j).run (Disk.phase z j.succ) *
        (B.atStep j).localPart (B.back (Disk.phase z) j.succ) (Disk.phase z j.succ)) i k) *
        v k)) := by
  by_cases hm : (P.win k).cut = (P.win i).cut
  · simp only [ite_eq_left hm,Disk.probe_var,Matrix.mul_apply,Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine tendsto_finsetSum _ fun a _ => ?_
    have ho := ((Disk.works ρ σ (own_mem B ρ σ j i k a) z).comp (hn.prodMk hx)).mul (hv k)
    have hq := ((Disk.works ρ σ (dual_mem B ρ σ j i k a) z).comp (hn.prodMk hx)).mul (hv k).star
    have hr := (((Disk.raw ρ ⟨a,j.succ⟩).continuous.tendsto _).comp hx).mul (ho.add hq)
    have he :
        Disk.raw ρ ⟨a,j.succ⟩ z *
          (own B ρ j i k a z * v k + dual B ρ j i k a z * star (v k)) =
        (B.atStep j).run (Disk.phase z j.succ) i a *
          (B.atStep j).reflected (B.back (Disk.phase z) j.succ) (Disk.phase z j.succ) a k *
          star v k -
        (B.atStep j).run (Disk.phase z j.succ) i a *
          (B.atStep j).localPart (B.back (Disk.phase z) j.succ) (Disk.phase z j.succ) a k *
          v k := by
      rw [own,dual,← head B ρ z j i a]
      change _ = _ * star (v k) - _
      ring
    rw [← he]
    exact hr
  have hg : g i ≠ g k := fun he => hm (H.match_cut i k he)
  have hb := H.blocks.back (Disk.phase z) j.succ
  have hs := (H.blocks.2 j).reflected (d := Disk.phase z j.succ) hb i k hg
  have hi := (H.blocks.2 j).localPart (d := Disk.phase z j.succ) hb i k hg
  simp only [ite_eq_right hm,hs,hi,zero_mul,sub_zero]
  exact tendsto_const_nhds

theorem revise_limit (j : Fin N) (i : D) {v : Vec D} {w : L → Vec D}
    (hv : ∀ a, Tendsto (fun t => w t a) l (𝓝 (v a))) :
    Tendsto (fun t => (bank B ρ σ (n t)).revise P (Disk.probe ρ σ (x t))
      (u t) j i (w t) (star (w t))) l
    (𝓝 ((((B.atStep j).run (Disk.phase z j.succ) *
          (B.atStep j).reflected (B.back (Disk.phase z) j.succ) (Disk.phase z j.succ)) *ᵥ star v -
       ((B.atStep j).run (Disk.phase z j.succ) *
          (B.atStep j).localPart (B.back (Disk.phase z) j.succ) (Disk.phase z j.succ)) *ᵥ v) i)) := by
  have he := hu.mul (tendsto_finsetSum univ fun k _ => H.local_limit σ hn hx j i k hv)
  rw [one_mul,sum_sub_distrib] at he
  exact he

theorem stream_limit {y : L → ArrayVec D N} {w : ArrayVec D N}
    (hy : ∀ j i, Tendsto (fun t => y t j i) l (𝓝 (w j i))) (j : Fin (N+1)) (i : D) :
    Tendsto (fun t => (bank B ρ σ (n t)).stream P (Disk.probe ρ σ (x t))
      (u t) (y t) (fun a => star (y t a.castSucc)) j i) l
      (𝓝 (B.signal (Disk.phase z) w j i)) := by
  revert i
  induction j using Fin.reverseInduction with
  | last =>
    intro i
    simp_rw [Bank.end_stream,Chain.signal_last]
    exact hy _ _
  | cast j ih =>
    intro i
    simp_rw [Bank.step_stream,Chain.signal_step,Bank.jump,Node.step,Pi.add_apply]
    refine ((hy _ _).add ?_).add (tendsto_finsetSum _ fun k _ =>
      (H.via_limit σ hn hx hu j i k).mul (ih k))
    exact H.revise_limit σ hn hx hu j i (w := fun t => y t j.castSucc) (hy _)

end OAI.NumberTheory.Beal.WindowPrice.Mux.Tracks
end
end FileGBCascade

section FileGBHermite
/-!
# 有限多项式给出的高斯系数

每个多重指标只取到它的总次数。常数项为零保证此后所有截断给出同一系数。
有理系数通过环同态传入，因此也能直接在赋值整子环中构造。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Hermite
open MvPolynomial Finset
open scoped Classical BigOperators

variable {D R S : Type} [CommRing R] [CommRing S]

theorem product_at (p q : MvPolynomial D R) (m : D →₀ ℕ) :
    (p*q).coeff m = ∑ a ∈ Finset.HasAntidiagonal.antidiagonal m, p.coeff a.1 * q.coeff a.2 :=
  MvPolynomial.coeff_mul p q m

theorem sum_at (s : Finset ℕ) (p : ℕ → MvPolynomial D R) (m : D →₀ ℕ) :
    (∑ j ∈ s, p j).coeff m = ∑ j ∈ s, (p j).coeff m :=
  MvPolynomial.coeff_sum s p m

theorem scaled_at (c : R) (p : MvPolynomial D R) (m : D →₀ ℕ) :
    (C c * p).coeff m = c * p.coeff m :=
  MvPolynomial.coeff_C_mul m c p

theorem linear_at [Fintype D] (y : D → R) (m : D →₀ ℕ) (j : ℕ) :
    ((∑ i, y i • (X i : MvPolynomial D R))^j).coeff m =
      if m.degree = j then m.multinomial * m.prod (fun i t => y i ^ t) else 0 :=
  MvPolynomial.coeff_linearCombination_X_pow_of_fintype y m j

theorem disappear (p : MvPolynomial D R) (hp : p.constantCoeff = 0)
    (j : ℕ) (m : D →₀ ℕ) (h : m.degree < j) :
    (p ^ j).coeff m = 0 := by
  induction j generalizing m with
  | zero => omega
  | succ j ih =>
    rw [pow_succ,product_at]
    refine sum_eq_zero fun w hw => ?_
    have hdeg : w.1.degree + w.2.degree = m.degree := by
      rw [← map_add,Finset.HasAntidiagonal.mem_antidiagonal.mp hw]
    by_cases hz : w.2.degree = 0
    · rw [(Finsupp.degree_eq_zero_iff w.2).mp hz,show p.coeff 0 = 0 from hp,mul_zero]
    rw [ih w.1 (by omega),zero_mul]

def truncation (f : ℚ →+* R) (p : MvPolynomial D R) (l : ℕ) :=
  ∑ j ∈ range (l+1), C (f ((j.factorial : ℚ)⁻¹)) * p ^ j

theorem stable (f : ℚ →+* R) (p : MvPolynomial D R) (hp : p.constantCoeff = 0)
    (m : D →₀ ℕ) {l : ℕ} (hl : m.degree ≤ l) :
    (truncation f p m.degree).coeff m = (truncation f p l).coeff m := by
  rw [truncation,truncation,sum_at,sum_at]
  refine sum_subset (range_mono (Nat.add_le_add_right hl 1)) ?_
  intro j _ hj
  rw [mem_range] at hj
  rw [scaled_at,disappear p hp j m (by omega),mul_zero]

theorem map_truncation (f : ℚ →+* R) (h : R →+* S) (g : ℚ →+* S)
    (p : MvPolynomial D R) (l : ℕ) :
    MvPolynomial.map h (truncation f p l) = truncation g (MvPolynomial.map h p) l := by
  have he : h.comp f = g := Subsingleton.elim _ _
  have hc (q : ℚ) : h (f q) = g q := DFunLike.congr_fun he q
  simp only [truncation,map_sum,map_mul,map_pow,MvPolynomial.map_C,hc]

variable [Fintype D]

def phase (f : ℚ →+* R) (n : ℕ) (y : D → R) (Z : D → D → R) : MvPolynomial D R :=
  (∑ i, C (y i)*X i) - C (f ((2*(n:ℚ))⁻¹)) *
    (∑ i, ∑ j, C (Z i j)*X i*X j)

theorem no_constant (f : ℚ →+* R) (n : ℕ) (y : D → R) (Z : D → D → R) :
    (phase f n y Z).constantCoeff = 0 := by
  simp [phase]

theorem map_phase (f : ℚ →+* R) (h : R →+* S) (g : ℚ →+* S)
    (n : ℕ) (y : D → R) (Z : D → D → R) :
    MvPolynomial.map h (phase f n y Z) =
      phase g n (fun i => h (y i)) (fun i j => h (Z i j)) := by
  have he : h.comp f = g := Subsingleton.elim _ _
  have hc (q : ℚ) : h (f q) = g q := DFunLike.congr_fun he q
  simp only [phase,map_sum,map_mul,map_sub,MvPolynomial.map_C,MvPolynomial.map_X,hc]

def fac (m : D →₀ ℕ) := ∏ i, (m i).factorial

def term (f : ℚ →+* R) (n : ℕ) (m : D →₀ ℕ) (y : D → R) (Z : D → D → R) : R :=
  (fac m : R) * (truncation f (phase f n y Z) m.degree).coeff m

theorem map_term (f : ℚ →+* R) (h : R →+* S) (g : ℚ →+* S) (n : ℕ)
    (m : D →₀ ℕ) (y : D → R) (Z : D → D → R) :
    h (term f n m y Z) = term g n m (fun i => h (y i)) (fun i j => h (Z i j)) := by
  rw [term,map_mul,map_natCast,← coeff_map,map_truncation f h g,map_phase f h g]
  rfl

theorem fac_eq (m : D →₀ ℕ) : fac m * m.multinomial = m.degree.factorial := by
  rw [Finsupp.degree_eq_sum,← Finsupp.multinomial_of_support_subset (subset_univ m.support)]
  exact Nat.multinomial_spec univ m

theorem fac_pos (m : D →₀ ℕ) : 0 < fac m :=
  prod_pos fun _ _ => Nat.factorial_pos _

theorem specialize (f : ℚ →+* R) (n : ℕ) (m : D →₀ ℕ) (y : D → R) :
    term f n m y 0 = ∏ i, y i ^ m i := by
  have he : phase f n y 0 = ∑ i, y i • (X i : MvPolynomial D R) := by
    simp [phase,smul_eq_C_mul]
  rw [term,he,truncation,sum_at]
  simp_rw [scaled_at,linear_at]
  rw [sum_eq_single_of_mem m.degree (mem_range.mpr (lt_add_one _))]
  · rw [if_pos rfl,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have hf : (fac m : R) * (m.multinomial : R) * f ((m.degree.factorial : ℚ)⁻¹) = 1 := by
      rw [← Nat.cast_mul,fac_eq,← map_natCast f,← map_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),map_one]
    calc
      _ = ((fac m : R) * (m.multinomial : R) * f ((m.degree.factorial : ℚ)⁻¹)) *
          ∏ i, y i ^ m i := by ring
      _ = _ := by rw [hf,one_mul]
  intro j _ hj
  rw [if_neg hj.symm,mul_zero]

end OAI.NumberTheory.Beal.Gauss.Hermite
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Hermite
open Finset Filter Topology MvPolynomial
open Real (exp)
open scoped Classical BigOperators

def approx (x : ℂ) (l : ℕ) : ℂ := ∑ j ∈ range (l+1), x ^ j / j.factorial
def major (R : ℝ) (l : ℕ) : ℝ := ∑ j ∈ range (l+1), R ^ j / j.factorial

theorem major_limit (R : ℝ) : Tendsto (major R) atTop (𝓝 (exp R)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp R).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)

theorem approx_limit (x : ℂ) : Tendsto (approx x) atTop (𝓝 (Complex.exp x)) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.expSeries_div_hasSum_exp x).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)

theorem remainder {x : ℂ} {R : ℝ} (hx : ‖x‖ ≤ R) (l : ℕ) :
    ‖Complex.exp x - approx x l‖ ≤ exp R - major R l := by
  apply le_of_tendsto_of_tendsto ((approx_limit x).sub_const (approx x l)).norm
    ((major_limit R).sub_const (major R l))
  filter_upwards [eventually_ge_atTop l] with u hu
  simp only [approx,major]
  rw [← sum_Ico_eq_sub _ (Nat.add_le_add_right hu 1),
    ← sum_Ico_eq_sub _ (Nat.add_le_add_right hu 1)]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_div,norm_pow,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg x) hx _) (Nat.cast_nonneg _)

theorem approx_bound {x : ℂ} {R A : ℝ} (hx : ‖x‖ ≤ R) (ha : x.re ≤ A) (l : ℕ) :
    ‖approx x l‖ ≤ exp A + (exp R - major R l) := by
  refine (norm_le_norm_add_norm_sub (Complex.exp x) (approx x l)).trans
    (add_le_add ?_ (remainder hx l))
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr ha

variable {D : Type}

theorem evaluated_truncation (p : MvPolynomial D ℂ) (x : D → ℂ) (l : ℕ) :
    eval x (truncation (Rat.castHom ℂ) p l) = approx (eval x p) l := by
  rw [truncation,approx,map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul,eval_C,map_pow,map_inv₀,map_natCast,div_eq_mul_inv,mul_comm]

theorem expanded (p : MvPolynomial D ℂ) (x : D → ℂ) :
    eval x p = ∑ m ∈ p.support, mon m x * p.coeff m := by
  rw [eval_eq]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem bounded (p : MvPolynomial D ℂ) (r : D → ℝ) :
    ∃ R : ℝ, ∀ x : D → ℂ, (∀ i, ‖x i‖ = exp (r i)) → ‖eval x p‖ ≤ R := by
  refine ⟨∑ m ∈ p.support, exp (wt m r) * ‖p.coeff m‖,fun x hx => ?_⟩
  rw [expanded]
  refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun m _ => ?_)
  rw [norm_mul,show ‖mon m x‖ = exp (wt m r) from mon_radius (f := normHom) (x := x) hx m]

theorem projected (p : MvPolynomial D ℂ) (r : D → ℝ) (m : D →₀ ℕ)
    (C : ℝ) (h : ∀ x : D → ℂ, (∀ i, ‖x i‖ = exp (r i)) → ‖eval x p‖ ≤ C) :
    exp (wt m r) * ‖p.coeff m‖ ≤ C := by
  have he : (∑ j ∈ p.support, if j = m then p.coeff j else 0) = p.coeff m := by
    rw [sum_ite_eq']
    exact ite_eq_left_iff.mpr fun hm => (not_ne_iff.mp (mt mem_support_iff.mpr hm)).symm
  have hf := Slice.project r m id p.support C (fun j (_ : Unit) => p.coeff j)
    (fun x hx => by simpa only [id_eq,Fintype.sum_unique,← expanded] using h x hx)
  simpa only [id_eq,Fintype.sum_unique,he] using hf

set_option maxHeartbeats 650000 in
theorem exponential (p : MvPolynomial D ℂ) (hp : p.constantCoeff = 0)
    (r : D → ℝ) (m : D →₀ ℕ) (A : ℝ)
    (ha : ∀ x : D → ℂ, (∀ i, ‖x i‖ = exp (r i)) → (eval x p).re ≤ A) :
    exp (wt m r) * ‖(truncation (Rat.castHom ℂ) p m.degree).coeff m‖ ≤ exp A := by
  obtain ⟨R,hR⟩ := bounded p r
  have hl := ((major_limit R).const_sub (exp R)).const_add (exp A)
  rw [sub_self,add_zero] at hl
  apply ge_of_tendsto hl
  filter_upwards [eventually_ge_atTop m.degree] with l h
  rw [stable _ _ hp _ h]
  apply projected
  intro x hx
  rw [evaluated_truncation]
  exact approx_bound (hR x hx) (ha x hx) l

theorem coefficient [Fintype D] (n : ℕ) (m : D →₀ ℕ) (y : D → ℂ) (Z : D → D → ℂ)
    (r : D → ℝ) (A : ℝ) (ha : ∀ x : D → ℂ, (∀ i, ‖x i‖ = exp (r i)) →
      (eval x (phase (Rat.castHom ℂ) n y Z)).re ≤ A) :
    ‖term (Rat.castHom ℂ) n m y Z‖ ≤ fac m * exp (A - wt m r) := by
  rw [term,norm_mul,Complex.norm_natCast,Real.exp_sub]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact exponential _ (no_constant ..) r m A ha

end OAI.NumberTheory.Beal.Gauss.Hermite
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Hermite
open PowerPrice Finset MvPolynomial
open Real (exp log)
open scoped Classical BigOperators

theorem log_fac (k : ℕ) :
    log (k.factorial : ℝ) ≤ ((k : ℝ) + 1) * log k - k + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with h|h
    · subst k
      norm_num
    have hk : (0:ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have hk' : 0 < (k:ℝ) + 1 := by positivity
    have hu := Real.log_le_sub_one_of_pos (div_pos hk hk')
    rw [Real.log_div hk.ne' hk'.ne'] at hu
    have hv := mul_le_mul_of_nonneg_right hu hk'.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ hk'.ne',one_mul] at hv
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
      Real.log_mul hk'.ne' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
    linarith only [ih,hv]

def radial (b r : ℝ) (k : ℕ) := (log (b*r) + log k)/2

theorem radius_sq {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (k : ℕ) :
    exp (radial b r k)^2 / (2*(b*r)) ≤ ((k:ℝ)+1)/2 := by
  rw [sq,← Real.exp_add,radial,add_halves,Real.exp_add,Real.exp_log (mul_pos hb hr)]
  have he : exp (log k) ≤ (k:ℝ)+1 := by
    rcases eq_or_ne k 0 with h|h
    · simp [h]
    rw [Real.exp_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))]
    exact (lt_add_one _).le
  rw [div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left he (mul_pos hb hr).le).trans_eq (by ring)

theorem item {b : ℝ} (hb : 0 < b) (r : ℝ) {k l : ℕ} (hk : k < l) :
    log (k.factorial : ℝ) + (-b*pen r b k) + ((k:ℝ)+1)/2 - k*radial b r k ≤
      2 + log l := by
  have hl : log k ≤ log l := by
    rcases eq_or_ne k 0 with h|h
    · rw [h,Nat.cast_zero,Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_iff.mpr (Nat.zero_le k |>.trans_lt hk))
    exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)) (by exact_mod_cast hk.le)
  have he : (k:ℝ)*(log k - log (b*r) - 1) ≤ pen r b k * (2*b) := by
    rw [pen,div_mul_cancel₀ _ (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_max_right ..) (Nat.cast_nonneg _)
  rw [radial]
  linarith only [log_fac k,hl,he]

variable {D : Type} [Fintype D]

def expense (b r : ℝ) (m : D →₀ ℕ) := ∑ i, -b * pen r b (m i)
def circles (b r : ℝ) (m : D →₀ ℕ) := fun i => radial b r (m i)
def addend (m : D →₀ ℕ) := ∑ i, ((m i:ℝ)+1)/2
def overhead (D : Type) [Fintype D] (l : ℕ) := (Fintype.card D : ℝ)*(2+log l)

theorem combine {b : ℝ} (hb : 0 < b) (r : ℝ) {m : D →₀ ℕ} {l : ℕ} (h : ∀ i, m i < l) :
    log (fac m : ℝ) + expense b r m + addend m - wt m (circles b r m) ≤ overhead D l := by
  have he : wt m (circles b r m) = ∑ i, m i * radial b r (m i) :=
    Finsupp.sum_fintype m (fun i t => (t:ℝ) * radial b r (m i)) (by simp)
  rw [fac,Nat.cast_prod,Real.log_prod (fun i _ =>
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),expense,addend,he,
    ← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
  refine (sum_le_sum (s := univ) (fun i _ => item hb r (h i))).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,overhead]

def form (y : D → ℂ) (Z : D → D → ℂ) (w : D → ℂ) :=
  (∑ i, y i*w i) - (∑ i, ∑ j, Z i j*w i*w j)/2

def Dominates (r : ℝ) (y : D → ℂ) (Z : D → D → ℂ) (A : ℝ) : Prop :=
  ∀ w, (form y Z w).re ≤ A + ∑ i, ‖w i‖^2/(2*r)

theorem rescale {n : ℕ} (hn : 0 < n) (y : D → ℂ) (Z : D → D → ℂ) (w : D → ℂ) :
    eval (fun i => (n:ℂ)*w i) (phase (Rat.castHom ℂ) n y Z) = n * form y Z w := by
  have hn' : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [phase,map_sub,map_sum,map_mul,eval_C,eval_X,map_inv₀,map_ofNat,map_natCast,
    form,mul_sub]
  congr 1
  · rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  simp only [← mul_div_assoc,mul_sum,Finset.sum_div]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by field_simp <;> ring

theorem Dominates.circle {r A : ℝ} {y : D → ℂ} {Z : D → D → ℂ}
    (h : Dominates r y Z A) (hr : 0 < r) {n : ℕ} (hn : 0 < n)
    (m : D →₀ ℕ) (x : D → ℂ) (hx : ∀ i, ‖x i‖ = exp (circles n r m i)) :
    (eval x (phase (Rat.castHom ℂ) n y Z)).re ≤ n*A + addend m := by
  have hb : (0:ℝ) < n := Nat.cast_pos.mpr hn
  let w := fun i => x i / (n:ℂ)
  have he : (fun i => (n:ℂ)*w i) = x := by
    funext i
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')
  have hu := rescale hn y Z w
  rw [he] at hu
  rw [hu,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
  refine (mul_le_mul_of_nonneg_left (h w) hb.le).trans ?_
  rw [mul_add,mul_sum,addend]
  refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
  simp only [w,norm_div,Complex.norm_natCast,hx,circles]
  refine le_trans (le_of_eq ?_) (radius_sq hb hr (m i))
  field_simp <;> ring

set_option maxHeartbeats 600000 in
theorem estimate {r A : ℝ} {y : D → ℂ} {Z : D → D → ℂ}
    (h : Dominates r y Z A) (hr : 0 < r) {n : ℕ} (hn : 0 < n)
    {m : D →₀ ℕ} {l : ℕ} (hl : ∀ i, m i < l) :
    exp (expense n r m) * ‖term (Rat.castHom ℂ) n m y Z‖ ≤
      exp (n*A + overhead D l) := by
  have hb : (0:ℝ) < n := Nat.cast_pos.mpr hn
  refine (mul_le_mul_of_nonneg_left
    (coefficient n m y Z _ _ (h.circle hr hn m)) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_log (Nat.cast_pos.mpr (fac_pos m) : (0:ℝ) < fac m),
    ← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [combine hb r hl]

end OAI.NumberTheory.Beal.Gauss.Hermite
end
end FileGBHermite

section FileGBCubature
/-!
# 联合高斯系数的原值、整生成和带罚界

在同一个赋值空间中按所有原幂指标取系数。赋值子环中的所有元素均用同一组传感器。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Hermite
open Cone Deform PowerPrice Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Real (exp)
open scoped Classical BigOperators

variable {K F X ν D : Type} [Field F] [CharZero F] [Fintype D]

abbrev Poly (ν F : Type) [Field F] := MvPolynomial (Extra ν) F

structure Table (D ν X F : Type) [Field F] where
  y : D → X → Poly ν F
  Z : D → D → Poly ν F
  φ : Poly ν F

def rational (ν F : Type) [Field F] [CharZero F] : ℚ →+* Poly ν F :=
  MvPolynomial.C.comp (Rat.castHom F)

def exponents (k : D → ℕ) : D →₀ ℕ := Finsupp.equivFunOnFinite.symm k

theorem exponents_apply (k : D → ℕ) (i : D) : exponents k i = k i := rfl

namespace Table

variable (B : Table D ν X F) (n : ℕ)

def value (k : D → ℕ) (x : X) :=
  B.φ ^ n * term (rational ν F) n (exponents k) (fun i => B.y i x) B.Z

theorem eval_value (τ : F →+* ℂ) (z : Extra ν → ℂ) (k : D → ℕ) (x : X) :
    MvPolynomial.eval₂Hom τ z (B.value n k x) =
      MvPolynomial.eval₂Hom τ z B.φ ^ n *
      term (Rat.castHom ℂ) n (exponents k)
        (fun i => MvPolynomial.eval₂Hom τ z (B.y i x))
        (fun i j => MvPolynomial.eval₂Hom τ z (B.Z i j)) := by
  rw [value,map_mul,map_pow,map_term _ _ (Rat.castHom ℂ)]

theorem close_value (hz : ∀ i j, close (B.Z i j) = 0) (hp : close B.φ = 1)
    (k : D → ℕ) (x : X) :
    close (B.value n k x) = ∏ i, close (B.y i x) ^ k i := by
  have he : (fun i j => close (B.Z i j)) = 0 := funext fun i => funext (hz i)
  rw [value,map_mul,map_pow,hp,one_pow,one_mul,
    map_term _ _ (MvPolynomial.C.comp (Rat.castHom F)),he,specialize]
  rfl

variable [Field K] [NumberField K] [Finite ν] {e : K →+* F}
  (S : PriceSystem e) (w : ν → ℝ) (L : ℝ)
  (g : D → X → Poly ν F)

def Adapted : Prop :=
  (∀ i, B.y i ∈ envelope S.arena S.cold (put w (-L)) g) ∧
  (∀ i j, size S w L (B.Z i j) ≤ 1) ∧ size S w L B.φ ≤ 1

set_option maxHeartbeats 1000000 in
theorem generated (h : B.Adapted S w L g) (k : D → ℕ) :
    B.value n k ∈ envelope S.arena S.cold (put w (-L)) g := by
  let E := envelope S.arena S.cold (put w (-L)) g
  let q : ℚ →+* (X → Poly ν F) := RingHom.pi fun _ => rational ν F
  let f : ℚ →+* E := q.codRestrict E fun t =>
    envelope_const _ _ _ _ _ (size_C S w L (Rat.castHom F t))
  let y : D → E := fun i => ⟨B.y i,h.1 i⟩
  let Z : D → D → E := fun i j =>
    ⟨fun _ => B.Z i j,envelope_const _ _ _ _ _ (h.2.1 i j)⟩
  let p : E := ⟨fun _ => B.φ,envelope_const _ _ _ _ _ h.2.2⟩
  let a := p^n * term f n (exponents k) y Z
  have he : B.value n k = a.val := by
    funext x
    let u : E →+* Poly ν F := (Pi.evalRingHom (fun _ : X => Poly ν F) x).comp E.subtype
    change B.value n k x = u (p^n * term f n (exponents k) y Z)
    rw [map_mul,map_pow,map_term f u (rational ν F)]
    rfl
  rw [he]
  exact a.property

end Table

variable {τ : D → Type} (B : Table D (Var X τ) X F)
  (n : ℕ) (k : D → Fin (Nat.card X))

def tags (X : Type) {τ : D → Type} (k : D → Fin (Nat.card X)) :
    Poly (Var X τ) F :=
  ∏ i, mark edge i (k i)

def Table.entry (x : X) (k : D → Fin (Nat.card X)) :=
  tags X (τ := τ) (F := F) k * B.value n (fun i => (k i).val) x

theorem close_tags :
    close (tags X (τ := τ) (F := F) k) =
      ∏ i, (mark MvPolynomial.X i (k i) : MvPolynomial (Var X τ) F) := by
  rw [tags,map_prod]
  refine prod_congr rfl fun i _ => ?_
  unfold mark
  split
  · exact map_one _
  rw [close,edge,MvPolynomial.eval₂Hom_X']
  rfl

theorem Table.original (hz : ∀ i j, close (B.Z i j) = 0) (hp : close B.φ = 1)
    (x : X) :
    close (B.entry n x k) =
      ∏ i, (mark MvPolynomial.X i (k i) : MvPolynomial (Var X τ) F) *
        close (B.y i x) ^ (k i).val := by
  rw [entry,map_mul,close_tags,B.close_value n hz hp,prod_mul_distrib]

variable [Field K] [NumberField K] [∀ i, Finite (τ i)] {e : K →+* F}
  (S : PriceSystem e) (w : Var X τ → ℝ) (L : ℝ)
  (g : D → X → Poly (Var X τ) F)

theorem tags_mem (hw : ∀ i a, w (.inr (i,a)) = 0) :
    (fun _ : X => tags X (τ := τ) (F := F) k) ∈ envelope S.arena S.cold (put w (-L)) g := by
  apply envelope_const
  have he (i : D) : size S w L (mark edge i (k i)) = 1 := by
    unfold mark
    split
    · rw [size,map_one,map_one]
    rw [size_edge,hw,neg_zero,Real.exp_zero]
  unfold size at he
  rw [tags,map_prod,map_prod,prod_eq_one (fun i _ => he i)]

theorem Table.entry_mem (hw : ∀ i a, w (.inr (i,a)) = 0)
    (h : B.Adapted S w L g) :
    (fun x => B.entry n x k) ∈ envelope S.arena S.cold (put w (-L)) g :=
  (envelope ..).mul_mem (tags_mem k S w L g hw) (B.generated n S w L g h _)

end OAI.NumberTheory.Beal.Gauss.Hermite
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Hermite
open Cone Deform PowerPrice Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Real (exp)
open scoped Classical BigOperators

variable {F ν X D : Type} [Field F] [CharZero F] [Fintype D]
  {τ : D → Type}

namespace Table

variable (B : Table D ν X F) (σ : F →+* ℂ) (z : Extra ν → ℂ)

def Priced (r : ℝ) (x : X) (a : ℝ) : Prop :=
  ∃ H A : ℝ, ‖MvPolynomial.eval₂Hom σ z B.φ‖ ≤ exp H ∧
    Dominates r (fun i => MvPolynomial.eval₂Hom σ z (B.y i x))
      (fun i j => MvPolynomial.eval₂Hom σ z (B.Z i j)) A ∧ H + A ≤ a

variable {B σ z} {x : X} {a r : ℝ}

set_option maxHeartbeats 700000 in
theorem Priced.bound (h : B.Priced σ z r x a) (hr : 0 < r)
    {n : ℕ} (hn : 0 < n) (k : D → ℕ) {l : ℕ} (hk : ∀ i, k i < l) :
    exp (expense n r (exponents k)) * ‖MvPolynomial.eval₂Hom σ z (B.value n k x)‖ ≤
      exp (n*a + overhead D l) := by
  obtain ⟨H,A,hφ,hz,ha⟩ := h
  rw [eval_value,norm_mul,norm_pow,mul_left_comm]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hφ _)
    (estimate (m := exponents k) hz hr hn hk) (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) n)]

end Table

variable (σ : F →+* ℂ) {w : Var X τ → ℂ} {r : ℝ} {n : ℕ}
  (hw : ∀ i k, ‖w (.inr (i,k))‖ = exp (-(n:ℝ)*pen r n k.val))

include hw in
theorem tag_at (z : ℂ) (i : D) (k : Fin (Nat.card X)) :
    ‖MvPolynomial.eval₂Hom σ (put w z) (mark edge i k)‖ =
      exp (-(n:ℝ)*pen r n k.val) := by
  unfold mark
  split
  · rename_i h
    rw [map_one,norm_one,h,pen_zero,mul_zero,Real.exp_zero]
  rw [edge,MvPolynomial.eval₂Hom_X']
  exact hw i k

include hw in
theorem tags_at (z : ℂ) (k : D → Fin (Nat.card X)) :
    ‖MvPolynomial.eval₂Hom σ (put w z) (tags X k)‖ =
      exp (expense n r (exponents fun i => (k i).val)) := by
  rw [tags,map_prod,norm_prod,expense,Real.exp_sum]
  exact prod_congr rfl fun i _ => tag_at σ hw z i (k i)

include hw in
theorem Table.price {B : Table D (Var X τ) X F} {x : X} {a : ℝ} {z : ℂ}
    (hp : B.Priced σ (put w z) r x a) (hr : 0 < r) (hn : 0 < n)
    (k : D → Fin (Nat.card X)) :
    ‖MvPolynomial.eval₂Hom σ (put w z) (B.entry n x k)‖ ≤
      exp (n*a + overhead D (Nat.card X)) := by
  rw [Table.entry,map_mul,norm_mul,tags_at σ hw]
  exact hp.bound hr hn (fun i => (k i).val) (fun i => (k i).isLt)

def Table.Comparison [Fintype X] (B : Table D ν X F) (σ : F →+* ℂ) (z : Extra ν → ℂ)
    (r W R : ℝ) : Prop :=
  ∃ a : X → ℝ, (∀ x, 0 ≤ a x + W) ∧ (∀ x, B.Priced σ z r x (a x)) ∧ (𝔼 x, a x) ≤ R

theorem overhead_nonneg (D X : Type) [Fintype D] [Finite X] [Nonempty X] :
    0 ≤ overhead D (Nat.card X) := by
  unfold overhead
  have h := Real.log_nonneg (show (1:ℝ) ≤ Nat.card X by
    exact_mod_cast (Nat.card_pos (α := X)))
  positivity

include hw in
theorem Table.comparison_bound [Fintype X] [Nonempty X] {B : Table D (Var X τ) X F}
    {W R : ℝ} {z : ℂ} (h : B.Comparison σ (put w z) r W R) (hr : 0 < r) (hn : 0 < n) :
    ∃ b : X → ℝ, (∀ x, 0 ≤ b x + n*W) ∧
      (∀ x k, ‖MvPolynomial.eval₂Hom σ (put w z) (B.entry n x k)‖ ≤ exp (b x)) ∧
      (𝔼 x, b x) ≤ n*R + overhead D (Nat.card X) := by
  obtain ⟨a,ha,hb,hc⟩ := h
  refine ⟨fun x => n*a x + overhead D (Nat.card X),fun x => ?_,
    fun x => Table.price σ hw (hb x) hr hn,?_⟩
  · linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (ha x),overhead_nonneg D X]
  rw [Finset.expect_add_distrib,Fintype.expect_const,← Finset.mul_expect]
  exact add_le_add (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)) le_rfl

end OAI.NumberTheory.Beal.Gauss.Hermite
end

/-!
# 变分上界在正余量下的稳定性

将非齐次二次式多添一个实数坐标。新坐标非零时由配方给界，
新坐标为零时用严格收缩。在单位球面取紧致性，一次控制全部测试向量。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Quadratic
open Matrix Finset Hermite Filter Topology
open Real (exp)
open scoped Classical Matrix BigOperators

variable {D : Type} [Fintype D]

theorem pair_smul (a : ℝ) (x y : Vec D) : pair (a • x) y = a * pair x y := by
  rw [pair,smul_dotProduct,Complex.smul_re,smul_eq_mul,pair]

theorem smul_pair (a : ℝ) (x y : Vec D) : pair x (a • y) = a * pair x y := by
  rw [swap,pair_smul,swap]

theorem energy_smul (a : ℝ) (x : Vec D) : energy (a • x) = a^2 * energy x := by
  rw [energy,star_smul,star_trivial,pair_smul,smul_pair,energy,sq,mul_assoc]

namespace State
variable (s : State D)

def dilate (t : ℝ) : State D :=
  ⟨t • s.W,s.X,t • s.v,s.good,by rw [star_smul,star_trivial,mulVec_smul,← smul_add,← s.center]⟩

theorem dilate_Q (t : ℝ) : (s.dilate t).Q = t^2 * s.Q := by
  change pair (star (t • s.v)) (t • s.W) = _
  rw [star_smul,star_trivial,pair_smul,smul_pair,Q,sq,mul_assoc]

end State

def gap (r : ℝ) (y : Vec D) (Z : Mat D) (a : ℝ) (p : ℝ × Vec D) :=
  2*a*p.1^2 + energy p.2/r + pair p.2 (Z *ᵥ p.2) - 2*p.1*pair p.2 y

theorem gap_scale (r : ℝ) (y : Vec D) (Z : Mat D) (a t : ℝ) (p : ℝ × Vec D) :
    gap r y Z a (t • p) = t^2 * gap r y Z a p := by
  simp only [gap,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,energy_smul,mulVec_smul,
    pair_smul,smul_pair]
  ring

theorem State.gap_pos (s : State D) (c : ℝ) {a : ℝ} (ha : s.Q/2 < a)
    {p : ℝ × Vec D} (hp : p ≠ 0) :
    0 < gap (exp (-2*c)) (exp c • s.W) (exp (2*c) • s.X) a p := by
  obtain ⟨t,w⟩ := p
  have he : exp (-2*c) = ((exp c)^2)⁻¹ := by
    rw [neg_mul,Real.exp_neg,two_mul,Real.exp_add,sq]
  have he' : exp (2*c) = (exp c)^2 := by rw [two_mul,Real.exp_add,sq]
  simp only [gap,he,he',div_inv_eq_mul,smul_mulVec,smul_pair]
  rcases eq_or_ne t 0 with ht|ht
  · subst t
    have hw : w ≠ 0 := fun hw => hp (Prod.ext rfl hw)
    have hu := mul_pos (sq_pos_of_pos (Real.exp_pos c)) (s.good.positive w hw)
    linarith only [hu]
  have hu := (s.dilate t).upper (exp c • w)
  rw [s.dilate_Q,energy_smul] at hu
  change 2 * pair (exp c • w) (t • s.W) - pair (exp c • w) (s.X *ᵥ (exp c • w)) ≤ _ at hu
  rw [pair_smul,smul_pair,mulVec_smul,pair_smul,smul_pair] at hu
  linarith only [hu,mul_lt_mul_of_pos_right ha (sq_pos_of_ne_zero ht)]

theorem form_re (y : Vec D) (Z : Mat D) (w : Vec D) :
    (Hermite.form y (fun i j => Z i j) w).re = pair w y - pair w (Z *ᵥ w)/2 := by
  have he : (∑ i, ∑ j, Z i j*w i*w j) = w ⬝ᵥ Z *ᵥ w := by
    rw [dotProduct]
    refine sum_congr rfl fun i _ => ?_
    change _ = w i * (Z i ⬝ᵥ w)
    rw [dotProduct,mul_sum]
    exact sum_congr rfl fun j _ => by ring
  unfold Hermite.form
  rw [he,Complex.sub_re,Complex.div_ofNat_re,swap w y]
  rfl

theorem dominates_of_gap {r a : ℝ} {y : Vec D} {Z : Mat D}
    (h : ∀ p : ℝ × Vec D, ‖p‖ = 1 → 0 < gap r y Z a p) :
    Hermite.Dominates r y (fun i j => Z i j) a := by
  intro w
  let p : ℝ × Vec D := (1,w)
  have hp : p ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  have ht : ‖‖p‖⁻¹ • p‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖p‖⁻¹),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]
  have hh := h _ ht
  rw [gap_scale] at hh
  have hu := pos_of_mul_pos_right hh (sq_nonneg _)
  change 0 < 2*a*1^2 + energy w/r + pair w (Z *ᵥ w) - 2*1*pair w y at hu
  rw [form_re y Z w,← Finset.sum_div,← energy_eq]
  rw [show energy w/(2*r) = energy w/r/2 by ring]
  linarith only [hu]

end OAI.NumberTheory.Beal.Gauss.Quadratic
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Quadratic
open Matrix Finset Hermite Filter Topology
open Real (exp)
open scoped Classical Matrix BigOperators

variable {D I : Type} [Fintype D] {l : Filter I}

theorem gap_continuous (r : ℝ) :
    Continuous (fun t : Vec D × Mat D × ℝ × (ℝ × Vec D) =>
      gap r t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  unfold gap energy pair
  fun_prop

theorem State.stable (s : State D) (c : ℝ) {a : ℝ} (ha : s.Q/2 < a)
    {Y : I → Vec D} {Z : I → Mat D} {A : I → ℝ}
    (hy : Tendsto Y l (𝓝 (exp c • s.W))) (hz : Tendsto Z l (𝓝 (exp (2*c) • s.X)))
    (ht : Tendsto A l (𝓝 a)) :
    ∀ᶠ i in l, Hermite.Dominates (exp (-2*c)) (Y i) (fun j k => Z i j k) (A i) := by
  let S := Metric.sphere (0 : ℝ × Vec D) 1
  have h : ∀ᶠ i in l, ∀ u : S, 0 < gap (exp (-2*c)) (Y i) (Z i) (A i) u.val := by
    apply Approximation.across
    intro u
    have hu : u.val ≠ 0 := norm_ne_zero_iff.mp
      ((mem_sphere_zero_iff_norm.mp u.property).trans_ne one_ne_zero)
    have hf := (gap_continuous (D := D) (exp (-2*c))).tendsto
      (exp c • s.W,exp (2*c) • s.X,a,u.val)
    have hfst : Tendsto Prod.fst (l ×ˢ 𝓝 u) l := tendsto_fst
    have hlim := hf.comp ((hy.comp hfst).prodMk_nhds
      ((hz.comp hfst).prodMk_nhds ((ht.comp hfst).prodMk_nhds
        ((continuous_subtype_val.tendsto u).comp tendsto_snd))))
    exact hlim.eventually (lt_mem_nhds (s.gap_pos c ha hu))
  filter_upwards [h] with i hi
  exact dominates_of_gap fun p hp => hi ⟨p,mem_sphere_zero_iff_norm.mpr hp⟩

theorem State.price (s : State D) (c : ℝ) {ε : ℝ} (he : 0 < ε)
    {Y : I → Vec D} {Z : I → Mat D} {a : I → ℝ} {u : ℂ} {φ : I → ℂ} {H : I → ℝ}
    (hy : Tendsto Y l (𝓝 (exp c • s.W))) (hz : Tendsto Z l (𝓝 (exp (2*c) • s.X)))
    (ht : Tendsto a l (𝓝 s.Q)) (hφ : Tendsto φ l (𝓝 (Complex.exp u)))
    (hH : Tendsto H l (𝓝 u.re)) :
    ∀ᶠ i in l, ∃ h b : ℝ, ‖φ i‖ ≤ exp h ∧
      Hermite.Dominates (exp (-2*c)) (Y i) (fun j k => Z i j k) b ∧
      h + b ≤ H i + a i/2 + ε := by
  have hb := s.stable c (lt_add_of_pos_right _ (half_pos he)) hy hz
    ((ht.div_const 2).add_const (ε/2))
  have hh := (hH.add_const (ε/2)).rexp
  have he' : ‖Complex.exp u‖ < exp (u.re + ε/2) := by
    rw [Complex.norm_exp,Real.exp_lt_exp]
    exact lt_add_of_pos_right _ (half_pos he)
  filter_upwards [hb,hφ.norm.eventually_lt hh he'] with i hi hu
  exact ⟨H i + ε/2,a i/2 + ε/2,hu.le,hi,by linarith⟩

end OAI.NumberTheory.Beal.Gauss.Quadratic
end
end FileGBCubature
