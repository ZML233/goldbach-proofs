import Conjectures.Erdos.Oai14OrderTriple.Rectangular
import Conjectures.Erdos.Oai14OrderTriple.Scales2

/-
SPDX-License-Identifier: Apache-2.0
Transport of integral row observations to a frame, simultaneously over all coordinates.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix
open Finset Coeff OAI.NumberTheory.Transcendence.Arith
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {c : ℝ} {Z : ScaledModel v c}
    {W : World Z.series} {I : Sector} {P : Prism v.resPrime K} {b : Budget v.resPrime}
    (T : Frame Z.series P b) {g f : Strip b} {D : Band} {t d H : ℝ} {l m : ℕ}
    {X : Z.ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
namespace Frame
variable {x : W.Val (fun _ => α → 𝓞 K)}
lemma array_global (B : Matrix β α (𝓞 K)) :
    ∀ᶠ i in Z.U, ∀ z : α → 𝓞 K,
      T.C.array (B.map P.of).col i (fun j => T.global i (z j)) =
        fun k => T.global i ((B *ᵥ z) k) := by
  have hh : ∀ᶠ i in Z.U, ∀ k j, T.C.rep (P.of (B k j)) i = T.global i (B k j) :=
    eventually_all.mpr fun k => eventually_all.mpr fun j => T.compatible _
  filter_upwards [hh] with i hi z
  funext k
  rw [T.C.array_apply,Matrix.mulVec,dotProduct,map_sum]
  exact sum_congr rfl fun j _ => by rw [Matrix.col_apply,Matrix.map_apply,hi,map_mul]

lemma has_arrays (B : Matrix β α (𝓞 K)) (Q : β → BProbe Z.series I T.X)
    (ht : W.Typed I x) (ha : W.At 0 x)
    (hQ : ∀ k, W.Has (Q k).raw
      (T.push W (fun i w => (B *ᵥ x i w) k))) :
    W.Has ((product Q).pull (T.C.array (B.map P.of).col)).raw (T.pushVec W x) := by
  let z := fun i w => B *ᵥ x i w
  have ht' := ht.map (fun i y j => T.global i ((B *ᵥ y) j))
  have ha' := ha.map (fun i y j => T.global i ((B *ᵥ y) j))
  have he : W.Has (product Q).raw (T.pushVec W z) :=
    (T.has_product Q ht' ha').mpr hQ
  refine has_pull.mpr ⟨World.has_tap.mpr ⟨ht.map (fun i y j => T.global i (y j)),
    ha.map (fun i y j => T.global i (y j))⟩,he.congr ?_⟩
  filter_upwards [T.array_global B] with i hi
  exact funext fun w => (hi (x i w)).symm

end Frame

end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
Two sources of a common observation above a fixed floor, via an integral row basis.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix
open Finset Coeff OAI.NumberTheory.Transcendence.Arith
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {c : ℝ} {Z : ScaledModel v c}
    {W : World Z.series} {I : Sector} {P : Prism v.resPrime K} {b : Budget v.resPrime}
    (T : Frame Z.series P b) {g f : Strip b} {D : Band} {t d H : ℝ} {l m : ℕ}
    {X : Z.ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
namespace Frame
variable {x : W.Val (fun _ => α → 𝓞 K)}
open OrderTriple.Sweep Prism
lemma has_master {r : β → ℝ} (B : Matrix β α (𝓞 K)) (f : β → Strip b)
    (hf : ∀ j, (f j).Ceil (r j)) (ht : W.Typed I x) (ha : W.At 0 x)
    (hx : ∀ j, W.At (up (r j)) (fun i w => (B *ᵥ x i w) j)) :
    W.Has ((product fun j => T.F I (f j)).pull (T.C.array (B.map P.of).col)).raw
      (T.pushVec W x) := by
  refine T.has_arrays B _ ht ha fun j => ?_
  have h₁ := ht.map (fun i y => T.global i ((B *ᵥ y) j))
  have h₂ := (hx j).map (fun i y => T.global i y)
  exact (World.has_tap.mpr ⟨h₁,h₂⟩).mono (T.ceil_F I (f j) (hf j))

lemma has_selected [DecidableEq α] (e : β → α) (s : κ → Slot v.resPrime K)
    (w : κ → β → ℕ) (z : 𝓞 K) (ht : W.Typed I x) (ha : W.At 0 x)
    (hg : ∀ i j, W.Has (T.jet I (s i) (w i j) g).raw
      (T.push W (fun k y => z * x k y (e j)))) :
    W.Has ((T.jets I (relabel s β) (along w) g).pull
      (T.C.array (P.of z • chooseRow P κ e).col)).raw (T.pushVec W x) := by
  let B : Matrix (β × κ) α (𝓞 K) := Matrix.of fun y j => if j = e y.1 then z else 0
  have he : P.of z • chooseRow P κ e = B.map P.of := by
    ext y j
    simp only [scaled_entry,Matrix.map_apply,B,Matrix.of_apply,apply_ite P.of,map_zero]
  rw [he]
  refine T.has_arrays B _ ht ha fun j => ?_
  have h' : (fun i a => (B *ᵥ x i a) j) = fun i a => z * x i a (e j.1) := by
    funext i a
    simp [B,Matrix.mulVec,dotProduct,ite_mul]
  rw [h']
  exact hg j.2 j.1

end Frame

end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
Literal descent of a common read, with its floor retained as a parameter.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix
open Finset Coeff OAI.NumberTheory.Transcendence.Arith
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {c : ℝ} {Z : ScaledModel v c}
    {W : World Z.series} {I : Sector} {P : Prism v.resPrime K} {b : Budget v.resPrime}
    (T : Frame Z.series P b) {g f : Strip b} {D : Band} {t d H : ℝ} {l m : ℕ}
    {X : Z.ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
namespace Frame
variable {x : W.Val (fun _ => α → 𝓞 K)}
variable {T} {R : Source Z α} {r : ℝ}
def Redeem (I : Sector) (R : Source Z α) (d t : ℝ) (m : ℕ) [NeZero m] (r : ℝ) :=
  ∃ Q : BProbe Z.series I (Residues K α m), Q.Ceil t ∧ r ≤ Q.cap ∧
    ∀ (W : World Z.series) (x : W.Val (fun _ => α → 𝓞 K)), W.Typed I x → W.At (up d) x →
      R W x → (W.shift (-up d)).Has Q.raw (fun i w j => modO m (x i w j))

lemma Joint.descend (h : T.Joint I R d l f r) (hl : l ≤ b.n)
    (hs : f.Simple) (ht : 0 ≤ t) (hf : f.Ceil t) :
    Redeem I R d t (v.resPrime.val ^ l) r := by
  obtain ⟨Q,hQ,hk,hc,hg⟩ := h
  let hd := pow_dvd_pow v.resPrime.val hl
  have hsurj := reduce_surj (K:=K) (α:=α) (u:=Z.U) hd
  obtain ⟨Q',hQ',hc'⟩ := exists_descend ht (T.literal_ceil I ht hf hQ) _ hsurj _
    (T.literal_kill I hk) (reduce_kernel hd)
  refine ⟨Q',hc',?_,?_⟩
  · rwa [← cap_pull _ Q' hsurj,hQ',T.literal_cap I hs hQ]
  intro W x hx ha hr
  have ht' : (W.shift (-up d)).At 0 x := by rwa [World.shift_at,zero_sub,neg_neg]
  have h₁ := (T.pushes (World.shift_typed.mpr hx) ht' Q).mpr (hc W x hx ha hr)
  rw [← hQ'] at h₁
  have he (i : Z.ι) (y : α → 𝓞 K) : reduceAll K α hd i (fun j => modO _ (y j)) =
      fun j => modO _ (y j) := funext fun j => down_modO hd i (y j)
  simpa only [he] using (has_pull.mp h₁).2

end Frame

end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
Both the selected jet readings and the flag readings supply their meet at any allowed floor.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix
open Finset Coeff OAI.NumberTheory.Transcendence.Arith
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {c : ℝ} {Z : ScaledModel v c}
    {W : World Z.series} {I : Sector} {P : Prism v.resPrime K} {b : Budget v.resPrime}
    (T : Frame Z.series P b) {g f : Strip b} {D : Band} {t d H : ℝ} {l m : ℕ}
    {X : Z.ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
namespace Frame
variable {x : W.Val (fun _ => α → 𝓞 K)}
open OrderTriple.Sweep Prism

def Channels (W : World Z.series) (T : Frame Z.series P b) (I : Sector) (x : W.Val (fun _ => α → 𝓞 K))
    (s : κ → Slot v.resPrime K) (w : κ → β → ℕ) (e : β → α) (z : 𝓞 K)
    (B : Matrix α α (𝓞 K)) (D : Band) (d t : ℝ) (r : α → ℝ) :=
  (∀ i j, Given W T I (s i) (w i j) D (d+t) (fun k y => z * x k y (e j))) ∨
    ∀ j, W.At (up (d+r j)) (fun i y => (B *ᵥ x i y) j)

lemma shares_meet [DecidableEq α] (s : κ → Slot v.resPrime K) (w : κ → β → ℕ)
    (e : β → α) (z : 𝓞 K) (B : Matrix α α (𝓞 K)) (r : α → ℝ)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (he : D.hi*(d+t) ≤ b.energy)
    (a : α → Strip b) (ha : ∀ j, (a j).Ceil (r j))
    {R : Source Z α} (hR : ∀ W x, R W x → Channels W T I x s w e z B D d t r) :
    let M := (T.jets I (relabel s β) (along w) (Strip.rect b D t)).pull
      (T.C.array (P.of z • chooseRow P κ e).col)
    let Y := (product fun j => T.F I (a j)).pull (T.C.array (B.map P.of).col)
    T.Shares I R d (M ⊓ Y) := by
  intro M Y W x hx hf hr
  have hx' : (W.shift (-up d)).Typed I x := World.shift_typed.mpr hx
  have hf' : (W.shift (-up d)).At 0 x := by rwa [World.shift_at,zero_sub,neg_neg]
  rcases hR W x hr with h|h
  · refine (World.Has.mono (Q:=M.raw) ?_ (raw_mono inf_le_left))
    exact T.has_selected (g:=Strip.rect b D t) (x:=x) (W:=W.shift (-up d)) e s w z hx' hf' fun i j =>
      (h i j).after hd ht he (hx.map (fun _ y => z * y (e j))) (hf.map (fun _ y => z * y (e j)))
  refine (World.Has.mono (Q:=Y.raw) ?_ (raw_mono inf_le_right))
  refine T.has_master (x:=x) (W:=W.shift (-up d)) B a ha hx' hf' (fun j => ?_)
  rw [World.shift_at,sub_neg_eq_add,add_comm,← up_add]
  exact h j

end Frame

end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
A lower bound for the meet produces a joint read at fixed extra precision.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix
open Finset Coeff OAI.NumberTheory.Transcendence.Arith
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {c : ℝ} {Z : ScaledModel v c}
    {W : World Z.series} {I : Sector} {P : Prism v.resPrime K} {b : Budget v.resPrime}
    (T : Frame Z.series P b) {g f : Strip b} {D : Band} {t d H : ℝ} {l m : ℕ}
    {X : Z.ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
namespace Frame
variable {x : W.Val (fun _ => α → 𝓞 K)}
lemma joint_cost {s : κ → Slot v.resPrime K} {q : κ → ℕ}
    (hs : ∀ i, (s i).1 ≤ b.shifts) (hj : ∀ i, 2*q i ≤ b.n)
    (A : Matrix κ α P.R) (B : Matrix β α P.R) (a : β → Strip b)
    (hf : ∀ i,a i ≤ f) (e : κ → ℕ)
    (hl : ∀ i, f.Low (e i * threshold v.resPrime (s i).1))
    (hb : ∑ i,e i*q i ≤ l) {R : Source Z α} {r : ℝ} :
    let M := (T.jets I s q g).pull (T.C.array A.col)
    let Y := (product fun j => T.F I (a j)).pull (T.C.array B.col)
    T.Shares I R d (M ⊓ Y) → r ≤ (M ⊓ Y).cap → T.Joint I R d l f r := by
  intro M Y hc hg
  have hQ : M ⊓ Y ≤ product (fun _ => T.F I f) := inf_le_right.trans (T.taps_bound I B a hf)
  refine ⟨M ⊓ Y,hQ,?_,hc,hg⟩
  apply T.nsmul_pull I
  rw [Nat.cast_pow]
  exact T.digit_columns I hs hj A (g:=g) inf_le_left hQ e hl hb

end Frame

end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
The local algebraic data furnish a joint read on each deep enough rectangular band.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open NumberField Finset Real ProbeCalculus Cone ProbeCalculus.BProbe OAI.NumberTheory.Beal.Jets.Frame
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical Matrix
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β] [DecidableEq β]
    {K : Type} [Field K] [NumberField K] {v : FinPlace K} {P : Prism v.resPrime K}
    {m N l : ℕ} {s : κ → Slot v.resPrime K} {w : κ → α → ℕ} {e : α → β}
    {F : Matrix β β (𝓞 K)} {r : β → ℝ} {D : Band} {t d U : ℝ}
    {H : Type} [Fintype H] {γ : H → Type} [∀ i, Fintype (γ i)]
    {n : κ → (Σ h, γ h) → ℕ} {J : κ → Matrix (Σ h, γ h) α P.R}
open Prism
variable {c : ℝ} {Z : ScaledModel v c} {b : Budget v.resPrime}
    {I : Sector} {R : Source Z β} {T : Frame Z.series P b}
    (C : SlotCase P m N s w e F r U D n J)
lemma SlotCase.joint (hP : P.Supply) (hc : P.Comparable)
    (hm : m ≤ b.shifts) (hn : 2*N ≤ b.n)
    (hU : 0 ≤ U) (hd : 0 ≤ d) (ht : U ≤ t) (he : D.hi*(d+t) ≤ b.energy)
    (a : α × κ → ℕ) (ha : ∀ i, D.hi * U ≤ a i * threshold v.resPrime (s i.2).1)
    (hl : ∑ i,a i * along w i ≤ l)
    (z : 𝓞 K) (hz : ∀ i, P.ev (s i) (P.of z) ≠ 0) (hg : C.Enough (P.of z) t)
    (hR : ∀ W x, R W x → Channels W T I x s w e z F D d t r) :
    T.Joint I R d l (Strip.rect b D U) C.value := by
  let _ := LinearOrder.lift' (Fintype.equivFin κ) (Fintype.equivFin κ).injective
  have ht' := hU.trans ht
  have he' := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hd) D.hi_pos.le).trans he
  have hu := rect_raise he' hU ht
  have hr (j) := rect_raise he' (C.range j).1 ((C.range j).2.trans ht)
  have hs (i) := (C.shifts i).trans hm
  have hq (i) : 2*along w i ≤ b.n := (Nat.mul_le_mul_left _ (C.count _ _)).trans hn
  let f := fun j => Strip.rect b D (r j)
  refine T.joint_cost (s:=relabel s α) (q:=along w) (g:=Strip.rect b D t)
    (fun i => hs i.2) hq (P.of z • chooseRow P κ e) (F.map P.of) f
    (fun j => rect_subset hU (C.range j).2 le_rfl (hr j)) a
    (fun i => (hu.onBand.low hu.ceil).mono (ha i)) hl ?_ ?_
  · exact T.shares_meet s w e z F r hd ht' he f (fun j => (hr j).ceil) hR
  exact T.shared_gain I C.wiring C.sel hs hm C.order hn hq hP hc C.distinct (P.of z) hz
    (Strip.rect_flat ht' he').onBand (fun j => rect_high ht' he' (hg.1 j))
    C.u C.weights C.pure C.nz f (fun j => rect_subset ht' ((C.range j).2.trans ht) le_rfl (hr j))
    (fun j => rect_high (C.range j).1 (mul_le_mul_of_nonneg_left
      ((C.range j).2.trans ht) D.hi_pos.le |>.trans he') (C.room j)) C.inverse C.groups
        (fun i => rect_high ht' he' (hg.2 i))

end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
Eventual depth thresholds at every initial segment with a prescribed bound on the valuation.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open NumberField Finset Real ProbeCalculus Cone ProbeCalculus.BProbe OAI.NumberTheory.Beal.Jets.Frame
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical Matrix
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β] [DecidableEq β]
    {K : Type} [Field K] [NumberField K] {v : FinPlace K} {P : Prism v.resPrime K}
    {m N l : ℕ} {s : κ → Slot v.resPrime K} {w : κ → α → ℕ} {e : α → β}
    {F : Matrix β β (𝓞 K)} {r : β → ℝ} {D : Band} {t d U : ℝ}
    {H : Type} [Fintype H] {γ : H → Type} [∀ i, Fintype (γ i)]
    {n : κ → (Σ h, γ h) → ℕ} {J : κ → Matrix (Σ h, γ h) α P.R}
open Prism
variable {c : ℝ} {Z : ScaledModel v c} {b : Budget v.resPrime}
    {I : Sector} {R : Source Z β} {T : Frame Z.series P b}
    (C : SlotCase P m N s w e F r U D n J)
open OrderTriple.Scale Filter
def SmallPrefix (P : Prism v.resPrime K) (g : Rate) (x : P.R) :=
  ∀ i, P.ev i x ≠ 0 ∧ Limit g 51000 (P.w i x)

lemma fixed_sum {a : κ → ℕ} (s : κ → Slot v.resPrime K) (P : Prism v.resPrime K) :
    ∀ᶠ g : Rate in atTop, ∀ x : P.R, SmallPrefix P g x →
      Limit g 52000 (P.toll univ s a x) := by
  filter_upwards [eventual (∑ i, (a i:ℝ))] with g hg x hx
  have hh : 0 ≤ P.toll univ s a x := sum_nonneg fun _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (P.w_nonneg ..)
  apply (hg.mul (power g 51000)).widen.of hh
  rw [sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx _).2.le (Nat.cast_nonneg _)

lemma packet_threshold (s : κ → Slot v.resPrime K) (a : κ → ℕ) (P : Prism v.resPrime K)
    (D : Band) :
    ∀ᶠ g : Rate in atTop, ∀ x : P.R, SmallPrefix P g x → ∀ t : ℝ, MinPow g 60000 t →
    P.quadratic s (Prism.count a) + P.toll univ s a x ≤ D.lo*t := by
  filter_upwards [fixed_sum s P (a:=a),eventual (P.quadratic s (Prism.count a)),
    eventual_low D.pos] with g hg hh hl x hx t ht
  exact (hh.add (hg x hx)).to (hl.mul ht)

end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
Extra digit count for a fixed finite set of shifted slots and a fixed tap ceiling.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open NumberField Finset Real ProbeCalculus Cone ProbeCalculus.BProbe OAI.NumberTheory.Beal.Jets.Frame
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical Matrix
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β] [DecidableEq β]
    {K : Type} [Field K] [NumberField K] {v : FinPlace K} {P : Prism v.resPrime K}
    {m N l : ℕ} {s : κ → Slot v.resPrime K} {w : κ → α → ℕ} {e : α → β}
    {F : Matrix β β (𝓞 K)} {r : β → ℝ} {D : Band} {t d U : ℝ}
    {H : Type} [Fintype H] {γ : H → Type} [∀ i, Fintype (γ i)]
    {n : κ → (Σ h, γ h) → ℕ} {J : κ → Matrix (Σ h, γ h) α P.R}
open Prism
variable {c : ℝ} {Z : ScaledModel v c} {b : Budget v.resPrime}
    {I : Sector} {R : Source Z β} {T : Frame Z.series P b}
    (C : SlotCase P m N s w e F r U D n J)
def digitsFor (s : κ → Slot v.resPrime K) (D : Band) (U : ℝ) (i : α × κ) :=
  ⌈D.hi * U / threshold v.resPrime (s i.2).1⌉₊

def totalDigits (s : κ → Slot v.resPrime K) (w : κ → α → ℕ) (D : Band) (U : ℝ) :=
  ∑ i, digitsFor s D U i * along w i

omit [Fintype α] [Fintype κ] in
lemma digits_valid (s : κ → Slot v.resPrime K) (D : Band) (U : ℝ) (i : α × κ) :
    D.hi * U ≤ digitsFor s D U i * threshold v.resPrime (s i.2).1 :=
  (div_le_iff₀ (threshold_pos ..)).mp (Nat.le_ceil _)

end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
A single asymptotic threshold for all the packet and block terms in a fixed case.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open NumberField Finset Real ProbeCalculus Cone ProbeCalculus.BProbe OAI.NumberTheory.Beal.Jets.Frame
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical Matrix
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β] [DecidableEq β]
    {K : Type} [Field K] [NumberField K] {v : FinPlace K} {P : Prism v.resPrime K}
    {m N l : ℕ} {s : κ → Slot v.resPrime K} {w : κ → α → ℕ} {e : α → β}
    {F : Matrix β β (𝓞 K)} {r : β → ℝ} {D : Band} {t d U : ℝ}
    {H : Type} [Fintype H] {γ : H → Type} [∀ i, Fintype (γ i)]
    {n : κ → (Σ h, γ h) → ℕ} {J : κ → Matrix (Σ h, γ h) α P.R}
open Prism
variable {c : ℝ} {Z : ScaledModel v c} {b : Budget v.resPrime}
    {I : Sector} {R : Source Z β} {T : Frame Z.series P b}
    (C : SlotCase P m N s w e F r U D n J)
open OrderTriple.Scale Filter

omit [Fintype α] in
lemma block_threshold {A : α → κ → P.R} {q : κ → ℕ}
    (B : P.Paid m s q A d) (D : Band) :
    ∀ᶠ g : Rate in atTop, ∀ x : P.R, SmallPrefix P g x → ∀ t : ℝ, MinPow g 60000 t →
      B.lid x ≤ D.lo*t := by
  filter_upwards [fixed_sum s P (a:=q),eventual (P.ceiling s q B.z B.e),
    eventual_low D.pos] with g hg hh hl x hx t ht
  refine le_trans (le_of_eq ?_) (((hg x hx).add hh).to (hl.mul ht))
  rw [Paid.lid,ceiling,toll,ceiling,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [P.w_mul (hx _).1 (B.alive i),add_assoc,mul_add]

lemma SlotCase.soon :
    ∀ᶠ g : Rate in atTop, ∀ x : P.R, SmallPrefix P g x → ∀ t : ℝ, MinPow g 60000 t →
      C.Enough x t := by
  filter_upwards [eventually_all.mpr (fun j => packet_threshold s (fun k => w k j) P D),
    eventually_all.mpr (fun i => block_threshold (C.groups i) D)] with g hp hb x hx t ht
  exact ⟨fun j => hp j x hx t ht,fun i => hb i x hx t ht⟩

end OAI.NumberTheory.Beal.Jets
end

/-
SPDX-License-Identifier: Apache-2.0
The two sources of a common reading, indexed by nominal cells.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets.Frame OrderTriple.Sweep OrderTriple.Scale
open Real Finset Filter NumberField
open scoped BigOperators Classical Matrix
variable {ι κ α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    {K : Type} [Field K] [NumberField K] {v : FinPlace K} {P : Prism v.resPrime K}
    {f : ι → Band} {a : ι → Gal(K/ℚ) → α → ℕ}
    {e : α → β} {F : Matrix β β (𝓞 K)} {r : β → ℝ}
    {m N l : ℕ} {D E B : Band} {d t c U z y : ℝ}
    {Z : ScaledModel v c} {I : Sector} {b : Budget v.resPrime}
    {T : Frame Z.series P b} {M : Mosaic v.resPrime f} {A : ↥M.pieces}
    {W : World Z.series} {x : W.Val (fun _ => β → 𝓞 K)} {u : 𝓞 K}
def served (P : Prism v.resPrime K) (f : ι → Band) (a : ι → Gal(K/ℚ) → α → ℕ)
    (e : α → β) (N : ℕ) (Z : ScaledModel v c) (I : Sector)
    (u : 𝓞 K) (H : ℝ) : Source Z β := fun W x =>
  ∀ ⦃b⦄ ⦃T : Frame Z.series P b⦄, Ready T → 2*N ≤ b.n →
    ∀ i σ j, 0 < a i σ j → ∀ k ≤ b.shifts, ∀ D, lift v.resPrime k D ≤ f i →
      Given W T I (k,emb v σ) (a i σ j) D H (fun l w => u * x l w (e j))

def sources (P : Prism v.resPrime K) (f : ι → Band) (a : ι → Gal(K/ℚ) → α → ℕ)
    (e : α → β) (N : ℕ) (F : Matrix β β (𝓞 K)) (r : β → ℝ)
    (Z : ScaledModel v c) (I : Sector) (u : 𝓞 K) (d t : ℝ) : Source Z β := fun W x =>
  (W.Typed I x ∧ W.At 0 x ∧ served P f a e N Z I u (d+t) W x) ∨
    ∀ j, W.At (up (d+r j)) (fun i w => (F *ᵥ x i w) j)

def Mosaic.input (M : Mosaic v.resPrime f)
    (a : ι → Gal(K/ℚ) → α → ℕ) (A : ↥M.pieces) (i : M.Bundle A) := a i.1.val.2 i.2

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
A smaller rectangle inside a base piece inherits every required jet.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets.Frame OrderTriple.Sweep OrderTriple.Scale
open Real Finset Filter NumberField
open scoped BigOperators Classical Matrix
variable {ι κ α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    {K : Type} [Field K] [NumberField K] {v : FinPlace K} {P : Prism v.resPrime K}
    {f : ι → Band} {a : ι → Gal(K/ℚ) → α → ℕ}
    {e : α → β} {F : Matrix β β (𝓞 K)} {r : β → ℝ}
    {m N l : ℕ} {D E B : Band} {d t c U z y : ℝ}
    {Z : ScaledModel v c} {I : Sector} {b : Budget v.resPrime}
    {T : Frame Z.series P b} {M : Mosaic v.resPrime f} {A : ↥M.pieces}
    {W : World Z.series} {x : W.Val (fun _ => β → 𝓞 K)} {u : 𝓞 K}
omit [Fintype α] in
lemma Mosaic.channels (hT : Ready T) (hn : 2*N ≤ b.n) (hm : M.n ≤ b.shifts)
    (hd : D ≤ A.val) (h : sources P f a e N F r Z I u d t W x) :
    Channels W T I x (M.slot A) (M.input a A) e u F D d t r := by
  rcases h with ⟨ht,hz,h⟩|h
  · left
    rintro ⟨y,σ⟩ j
    have hs := y.val.1.isLt.le.trans hm
    have hy : lift v.resPrime y.val.1 D ≤ f y.val.2 :=
      fun _ h' => M.lies y (mem_lift.mpr (hd (mem_lift.mp h')))
    change Given W T I (y.val.1,emb v σ) (a y.val.2 σ j) D (d+t)
      (fun i w => u * x i w (e j))
    rcases (a y.val.2 σ j).eq_zero_or_pos with he|he
    · intro g _ _
      rw [he,T.jet_zero I hs,BProbe.raw_bot]
      exact World.has_tap.mpr ⟨ht.map (fun i v => T.global i (u * v (e j))),
        hz.map (fun i v => T.global i (u * v (e j)))⟩
    exact h hT hn _ _ _ he _ hs _ hy
  exact .inr h

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform capacity statements with a free top and a fixed number of extra digits.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets.Frame OrderTriple.Sweep OrderTriple.Scale
open Real Finset Filter NumberField
open scoped BigOperators Classical Matrix
variable {ι κ α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    {K : Type} [Field K] [NumberField K] {v : FinPlace K} {P : Prism v.resPrime K}
    {f : ι → Band} {a : ι → Gal(K/ℚ) → α → ℕ}
    {e : α → β} {F : Matrix β β (𝓞 K)} {r : β → ℝ}
    {m N l : ℕ} {D E B : Band} {d t c U z y : ℝ}
    {Z : ScaledModel v c} {I : Sector} {b : Budget v.resPrime}
    {T : Frame Z.series P b} {M : Mosaic v.resPrime f} {A : ↥M.pieces}
    {W : World Z.series} {x : W.Val (fun _ => β → 𝓞 K)} {u : 𝓞 K}
def Earns (P : Prism v.resPrime K) (f : ι → Band) (a : ι → Gal(K/ℚ) → α → ℕ)
    (e : α → β) (N : ℕ) (F : Matrix β β (𝓞 K)) (r : β → ℝ)
    (U : ℝ) (D : Band) (z : ℝ) :=
  ∀ᶠ l : ℕ in atTop, ∀ᶠ g : Rate in atTop,
    ∀ {d t : ℝ}, 0 ≤ d → U ≤ t → MinPow g 60000 t →
    ∀ (u : 𝓞 K), SmallPrefix P g (P.of u) →
    ∀ {c} (Z : ScaledModel v c) (I : Sector) {b : Budget v.resPrime} (T : Frame Z.series P b),
    Ready T → l ≤ b.n → l ≤ b.shifts → D.hi*(d+t) ≤ b.energy →
    T.Joint I (sources P f a e N F r Z I u d t) d l (Strip.rect b D U) z

omit [Fintype ι] [Fintype α] in
lemma Earns.lower (h : Earns P f a e N F r U D z) (hy : y ≤ z) :
    Earns P f a e N F r U D y := by
  filter_upwards [h] with l hl
  filter_upwards [hl] with g hg d t hd ht hm u hu c Z I b T hT hn hs he
  exact (hg hd ht hm u hu Z I T hT hn hs he).weaken le_rfl hy

def Approaches (P : Prism v.resPrime K) (f : ι → Band) (a : ι → Gal(K/ℚ) → α → ℕ)
    (e : α → β) (N : ℕ) (F : Matrix β β (𝓞 K)) (r : β → ℝ)
    (U : ℝ) (D : Band) (z : ℝ) :=
  ∀ ε : ℝ, 0 < ε → Earns P f a e N F r U D (z-ε)

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
Disjoint subbands can be observed together with the sum of their costs.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets.Frame OrderTriple.Sweep OrderTriple.Scale
open Real Finset Filter NumberField
open scoped BigOperators Classical Matrix
variable {ι κ α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    {K : Type} [Field K] [NumberField K] {v : FinPlace K} {P : Prism v.resPrime K}
    {f : ι → Band} {a : ι → Gal(K/ℚ) → α → ℕ}
    {e : α → β} {F : Matrix β β (𝓞 K)} {r : β → ℝ}
    {m N l : ℕ} {D E B : Band} {d t c U z y : ℝ}
    {Z : ScaledModel v c} {I : Sector} {b : Budget v.resPrime}
    {T : Frame Z.series P b} {M : Mosaic v.resPrime f} {A : ↥M.pieces}
    {W : World Z.series} {x : W.Val (fun _ => β → 𝓞 K)} {u : 𝓞 K}
variable [Fintype κ] {L : κ → Band} {q : κ → ℝ}
omit [Fintype ι] [Fintype α]

lemma Earns.join (hu : 0 ≤ U) (hi : ∀ i, L i ≤ D)
    (hs : ∀ i j, i ≠ j → ∀ r ∈ L i,r ∉ L j)
    (h : ∀ i, Earns P f a e N F r U (L i) (q i)) :
    Earns P f a e N F r U D (∑ i, q i) := by
  filter_upwards [eventually_all.mpr h] with l hl
  filter_upwards [eventually_all.mpr hl] with g hg d t hd ht hm u hu' c Z I b T hT hn hj he
  have hb (i) : (L i).hi*(d+t) ≤ b.energy := (mul_le_mul_of_nonneg_right
    (Band.le_iff.mp (hi i)).2 (add_nonneg hd (hu.trans ht))).trans he
  have hf (i) := rect_raise (hb i) hu (ht.trans (le_add_of_nonneg_left hd))
  exact Joint.join (fun i => hg i hd ht hm u hu' Z I T hT hn hj (hb i))
    (fun i => rect_subset hu le_rfl (hi i) (hf i)) fun i j hij =>
      (hf i).onBand.disjoint (hf j).onBand (Set.disjoint_left.mpr fun r => hs i j hij r)

lemma Approaches.join (hu : 0 ≤ U) (hi : ∀ i, L i ≤ D)
    (hs : ∀ i j, i ≠ j → ∀ r ∈ L i,r ∉ L j)
    (h : ∀ i, Approaches P f a e N F r U (L i) (q i)) :
    Approaches P f a e N F r U D (∑ i, q i) := by
  intro ε hε
  let δ := ε / (Fintype.card κ+1)
  have hd : 0 < δ := by unfold δ; positivity
  refine (Earns.join hu hi hs (fun i => h i δ hd)).lower ?_
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  apply sub_le_sub_left
  refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans ?_
  rw [show (↑(Fintype.card κ) + 1) * δ = ε from mul_div_cancel₀ _ (by positivity)]

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
Numerical and algebraic data on a fixed piece imply a uniform mixed-test credit.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets.Frame OrderTriple.Sweep OrderTriple.Scale
open Real Finset Filter NumberField
open scoped BigOperators Classical Matrix
variable {ι κ α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    {K : Type} [Field K] [NumberField K] {v : FinPlace K} {P : Prism v.resPrime K}
    {f : ι → Band} {a : ι → Gal(K/ℚ) → α → ℕ}
    {e : α → β} {F : Matrix β β (𝓞 K)} {r : β → ℝ}
    {m N l : ℕ} {D E B : Band} {d t c U z y : ℝ}
    {Z : ScaledModel v c} {I : Sector} {b : Budget v.resPrime}
    {T : Frame Z.series P b} {M : Mosaic v.resPrime f} {A : ↥M.pieces}
    {W : World Z.series} {x : W.Val (fun _ => β → 𝓞 K)} {u : 𝓞 K}
variable [DecidableEq β] {H : Type} [Fintype H] {γ : H → Type} [∀ i, Fintype (γ i)]
    {n : M.Bundle A → (Σ h, γ h) → ℕ} {J : M.Bundle A → Matrix (Σ h, γ h) α P.R}

lemma earns_case (C : SlotCase P M.n N (M.slot A) (M.input a A) e F r U D n J)
    (hp : Available v P) (hc : P.Comparable) (hu : 0 ≤ U) (hd : D ≤ A.val) :
    Earns P f a e N F r U D C.value := by
  filter_upwards [eventually_ge_atTop M.n,eventually_ge_atTop (2*N),
    eventually_ge_atTop (totalDigits (M.slot A) (M.input a A) D U)] with l hl hn hf
  filter_upwards [C.soon] with g hg d t hd' ht hm u hs c Z I b T hT hn' hl' he
  have hb := hn.trans hn'
  have hj := hl.trans hl'
  exact C.joint (hp.supply Z hT.pos) hc hj hb hu hd' ht he
    (digitsFor (M.slot A) D U) (digits_valid _ _ _) hf u (fun _ => (hs _).1)
    (hg _ hs t hm) fun _ _ => Mosaic.channels hT hb hj hd

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
Choice of the supporting frame after the uniform initial segment precision has been fixed.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets.Frame OrderTriple.Sweep OrderTriple.Scale
open Real Finset Filter NumberField
open scoped BigOperators Classical Matrix
variable {ι κ α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    {K : Type} [Field K] [NumberField K] {v : FinPlace K} {P : Prism v.resPrime K}
    {f : ι → Band} {a : ι → Gal(K/ℚ) → α → ℕ}
    {e : α → β} {F : Matrix β β (𝓞 K)} {r : β → ℝ}
    {m N l : ℕ} {D E B : Band} {d t c U z y : ℝ}
    {Z : ScaledModel v c} {I : Sector} {b : Budget v.resPrime}
    {T : Frame Z.series P b} {M : Mosaic v.resPrime f} {A : ↥M.pieces}
    {W : World Z.series} {x : W.Val (fun _ => β → 𝓞 K)} {u : 𝓞 K}
omit [Fintype ι] [Fintype α]
lemma Earns.redeem (h : Earns P f a e N F r U D z) (hp : Available v P)
    (hD : Period v.resPrime D) (hu : 0 ≤ U) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ g : Rate in atTop,
    ∀ {d t : ℝ}, 0 ≤ d → U ≤ t → MinPow g 60000 t →
    ∀ (u : 𝓞 K), SmallPrefix P g (P.of u) →
    ∀ {c}, 0 < c → ∀ (Z : ScaledModel v c) (I : Sector),
    Redeem I (sources P f a e N F r Z I u d t) d U (v.resPrime.val ^ l) z := by
  filter_upwards [h] with l hl
  filter_upwards [hl] with g hg d t hd ht hm u hu' c hc Z I
  obtain ⟨b,T,hT,he,hs,hn⟩ := available hp Z hc (D.hi*(d+t)) l l
  have hf := rect_raise he hu (ht.trans (le_add_of_nonneg_left hd))
  exact (hg hd ht hm u hu' Z I T hT hn hs he).descend hn ⟨_,hD,hf.onBand⟩ hu hf.ceil

lemma Approaches.lower (h : Approaches P f a e N F r U D z) (hy : y ≤ z) :
    Approaches P f a e N F r U D y :=
  fun ε hε => (h ε hε).lower (sub_le_sub hy le_rfl)

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
The logarithmic valuation bound holds simultaneously at all shifts and all usable initial segment depths.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets.Frame OrderTriple.Sweep OrderTriple.Scale
open Real Finset Filter NumberField
open scoped BigOperators Classical Matrix
variable {ι κ α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    {K : Type} [Field K] [NumberField K] {v : FinPlace K} {P : Prism v.resPrime K}
    {f : ι → Band} {a : ι → Gal(K/ℚ) → α → ℕ}
    {e : α → β} {F : Matrix β β (𝓞 K)} {r : β → ℝ}
    {m N l : ℕ} {D E B : Band} {d t c U z y : ℝ}
    {Z : ScaledModel v c} {I : Sector} {b : Budget v.resPrime}
    {T : Frame Z.series P b} {M : Mosaic v.resPrime f} {A : ↥M.pieces}
    {W : World Z.series} {x : W.Val (fun _ => β → 𝓞 K)} {u : 𝓞 K}
omit [Fintype ι] [Fintype α] [Fintype β]
lemma prefix_limit (P : Prism v.resPrime K) {D : ℕ} (hd : 0 < D) :
    ∀ᶠ g : Rate in atTop, ∀ m ≤ 2*g.n 50000, SmallPrefix P g (P.of (D^m : ℕ)) := by
  filter_upwards [eventual (-log ‖(D:ℂ_[v.resPrime])‖)] with g hg m hm i
  refine ⟨?_,?_⟩
  · rw [map_natCast,map_natCast]
    exact_mod_cast pow_ne_zero m hd.ne'
  have hb : Limit g 50001 ((2*g.n 50000:ℕ):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact (large g (x:=2)).mul (cast g 50000)
  have ht := hb.of (Nat.cast_nonneg (α:=ℝ) m) (Nat.cast_le.mpr hm)
  have ha : MinPow g 0 ((v.resPrime.val:ℝ)^i.1) := by
    exact (one_hi g).trans (one_le_pow₀ (by exact_mod_cast v.resPrime.prop.one_le))
  rw [Prism.w,map_natCast,map_natCast,Nat.cast_pow,norm_pow,log_pow,← mul_neg]
  exact ((ht.mul hg).div ha).widen

end OrderTriple.Atlas
end
