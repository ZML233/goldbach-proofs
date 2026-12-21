import Conjectures.Erdos.Oai14OrderTriple.TreeDigits
import Conjectures.Erdos.Oai14OrderTriple.TreeField

/-
SPDX-License-Identifier: Apache-2.0
Expand polynomial multiplication at every local initial segment, adapting Width/Algebra.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable (R : Low K D) (i : R.ι) {m b q : ℕ}
variable [NeZero q]

lemma sum_monomial (x : Fin q → 𝓞 K) (j : Fin q) (hb : b < m) :
    (∑ a : Fin (m*q), if idx q a = j then R.clip i b (mon R i x a) else 0) =
      R.clip i b (x j) := by
  have s1 (k : Fin m) (j : Fin q) :
      idx q (finProdFinEquiv (k,j)).val = j :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (k,j))
  have s3 (k : Fin m) (j : Fin q) :
      (finProdFinEquiv (k,j)).val / q = k.val :=
    congrArg (fun a => a.1.val) (finProdFinEquiv.symm_apply_apply (k,j))
  rw [← Equiv.sum_comp (finProdFinEquiv (m := m) (n := q)), Fintype.sum_prod_type,
    digit_rebuild R i (x j) hb]
  simp only [mon,splice,s1,s3,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]

lemma prefix_mul (x y : Fin q → 𝓞 K) {k : ℕ} (hk : k < m*q) :
    prefixD R i ((block R q).mul x y) k =
      ∑ a : Fin (m*q), ∑ b : Fin (m*q),
        part R i q k a b (splice R i x a) (splice R i y b) := by
  have hb : k/q < m := (Nat.div_lt_iff_lt_mul (NeZero.pos q)).mpr hk
  let C := R.clip i (k/q)
  let t := twist (block R q) (idx q k)
  have row (j : Fin q) :
      (∑ l, C (t j l) * (C (x j) * C (y l))) =
      ∑ b : Fin (m*q), C (t j (idx q b)) * (C (x j) * C (mon R i y b)) := by
    simp only [C,← sum_monomial R i y _ hb,Finset.mul_sum,mul_ite,mul_zero]
    rw [Finset.sum_comm]
    simp
  rw [prefixD,Width.mul_sum]
  simp only [map_sum,map_mul]
  change (∑ j, ∑ l, C (t j l) * (C (x j) * C (y l))) = _
  simp only [row]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [C,← sum_monomial R i x _ hb,Finset.sum_mul,Finset.mul_sum,ite_mul,zero_mul,
    mul_ite,mul_zero]
  rw [Finset.sum_comm]
  simp only [part,map_mul,mon,t]
  simp

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Pad a convolution of two vectors into a common finite rectangle.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}

def pad (x : Fin n → F) (j : ℕ) := if hj : j < n then x ⟨j,hj⟩ else 0

omit [Finite F] in
lemma pad_val (x : Fin n → F) (j : Fin n) : pad x j = x j := dite_eq_left j.isLt

def convPad (x y : Fin n → F) (k : Fin (2*n)) :=
  ∑ i : Fin n, ∑ j : Fin n, if i.val+j.val=k.val then x i * y j else 0

omit [Finite F] in
lemma pad_convolution {M : ℕ} (hn : n ≤ M) (x y : Fin n → F) (k : ℕ) :
    pad (convPad x y) k = ∑ i : Fin M, ∑ j : Fin M,
      if i.val+j.val=k then pad x i * pad y j else 0 := by
  have aux : pad (convPad x y) k = ∑ i : Fin n, ∑ j : Fin n,
      if i.val+j.val=k then x i * y j else 0 := by
    unfold pad
    split
    · rfl
    · rename_i hk
      symm
      exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => ite_eq_right (by omega)
  rw [aux]
  have hz (x : Fin n → F) (i : Fin M) (hi : i ∉ Set.range (Fin.castLE hn)) :
      pad x i = 0 := by
    apply dite_eq_right
    exact fun h => hi ⟨⟨i.val,h⟩,rfl⟩
  refine Fintype.sum_of_injective _ (Fin.castLE_injective hn) _ _ (fun i hi => ?_) (fun i => ?_)
  · simp [hz x i hi]
  refine Fintype.sum_of_injective _ (Fin.castLE_injective hn) _ _ (fun j hj => ?_) (fun j => ?_)
  · simp [hz y j hj]
  simp only [Fin.val_castLE,pad_val]

lemma pad_mask {x y : W.Val (fun _ => Fin n → F)}
    (hm : Masked W g H (x-y)) (k : ℕ) :
    Masked W g H (fun i w => pad (x i w) k - pad (y i w) k) := by
  by_cases hk : k < n
  · simp only [pad,hk,↓reduceDIte]
    exact (World.has_mask_pi (X:=fun (_ : Fin n) _ => F) g.mid_le _).mp hm ⟨k,hk⟩
  · simp only [pad,hk,↓reduceDIte,sub_zero]
    exact World.has_zero

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Simultaneous baseline taps and a hotter difference, with propagation through one sector split.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {c z δ ε : ℝ}

structure Dual (W : World L) (I : Sector) (t δ : ℝ) (x y : W.Val (fun _ => F)) : Prop where
  tx : W.Typed I x
  ty : W.Typed I y
  zx : W.At 0 x
  zy : W.At 0 y
  ax : W.At (up t) x
  diff : W.At (up (t+δ)) (x-y)

lemma flex_side {A : Type} {x : W.Val (fun _ => A)} {b : Bool}
    (ht : W.Typed (g.side b) x) (ha : W.At (up (t+ε)) x)
    (hz : W.At 0 x) (h₁ : t ≤ H) (he : 2*g.η*H ≤ ε) :
    Width.Side W g b (max t 0) x := by
  rcases le_total t 0 with ht'|ht'
  · rw [max_eq_right ht']
    exact cold_side ht hz
  · rw [max_eq_left ht']
    exact raised_side ht ha ht' h₁ he

omit [Field F] [Finite F] in
lemma combine_flex {x y : W.Val (fun _ => F)}
    (hx : W.Typed g.left x) (hy : W.Typed g.right y)
    (ax : W.At (up (s+ε)) x) (ay : W.At (up (t+ε)) y)
    (zx : W.At 0 x) (zy : W.At 0 y)
    (hs : s ≤ H) (ht : t ≤ H) (he : 2*g.η*H ≤ ε)
    (hh : 2*h ≤ s+t) (f : F → F → G) :
    Masked W g h (fun i w => f (x i w) (y i w)) :=
  (flex_side (b:=false) hx ax zx hs he).combine (flex_side (b:=true) hy ay zy ht he)
    (hh.trans (add_le_add (le_max_left ..) (le_max_left ..))) (fun _ => f)

omit [Finite F] in
lemma Dual.ay {x y : W.Val (fun _ => F)} (h : Dual W I t δ x y) (hd : 0 ≤ δ) :
    W.At (up t) y := by
  have h' := h.diff.cool (b:=up t) (by simp [hd])
  exact (h.ax.sub h').congr (.of_forall fun _ => funext fun _ => sub_sub_cancel _ _)

lemma dual_product {x x' y y' : W.Val (fun _ => F)}
    (hx : Dual W g.left (s+ε) (2*δ) x x') (hy : Dual W g.right (t+ε) (2*δ) y y')
    (hs : s+2*δ ≤ H) (ht : t+2*δ ≤ H) (he : 2*g.η*H ≤ ε)
    (hd : 0 ≤ δ) (hh : 2*h ≤ s+t) :
    Masked W g (h+δ) (fun i w => x i w * y i w - x' i w * y' i w) := by
  have d := hx.diff
  have d' := hy.diff
  rw [add_right_comm] at d d'
  have p := combine_flex (h:=h+δ) (hx.tx.sub hx.ty) hy.tx d hy.ax
    (hx.zx.sub hx.zy) hy.zx hs (by linarith) he (by linarith) (· * ·)
  have p' := combine_flex (h:=h+δ) hx.ty (hy.tx.sub hy.ty) (hx.ay (by positivity)) d'
    hx.zy (hy.zx.sub hy.zy) (by linarith) ht he (by linarith) (· * ·)
  refine (p.add p').congr (.of_forall fun i => funext fun w => ?_)
  simp only [Pi.add_apply,Pi.sub_apply]
  ring

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Falling ramps with a specified minimum step between adjacent digits.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {c z δ ε : ℝ}

lemma ramp_top (hz : 0 ≤ z) (c : ℝ) (n j : ℕ) : ramp c (-z) n j ≤ c := by
  rw [ramp,neg_mul,neg_div,← sub_eq_add_neg]
  exact sub_le_self _ (by positivity)

lemma ramp_gain (hn : 0 < n) (hz : δ*n ≤ z) (hd : 0 ≤ δ)
    {j k : ℕ} (hj : j < k) :
    ramp c (-z) n k + δ ≤ ramp c (-z) n j := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hj' : (j:ℝ)+1 ≤ k := by exact_mod_cast hj
  have hz' := mul_le_mul_of_nonneg_left hj' (show 0 ≤ z from le_trans (by positivity) hz)
  unfold ramp
  field_simp
  linarith

lemma ramp_lower (hz : 0 ≤ z) (c : ℝ) {j n : ℕ} (hj : j < n) :
    c-z ≤ ramp c (-z) n j := by
  simpa only [abs_neg,abs_of_nonneg hz] using (ramp_range (c:=c) (z:=-z) hj).1

lemma ramp_base (c z t : ℝ) (n j : ℕ) :
    ramp (c+t) z n j = ramp c z n j + t := by
  unfold ramp
  ring

lemma ramp_end (hn : 0 < n) (c z : ℝ) : ramp c (-z) n n = c-z := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold ramp
  rw [mul_div_cancel_right₀ _ hn'.ne',sub_eq_add_neg]

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Every term is available at the ordinary level and its error at a higher level.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable (R : Low K D) (i : R.ι) {m b q : ℕ}
variable [NeZero q]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {c z δ ε : ℝ}

lemma part_price {x x' y y' : W.Val (fun _ => R.k i)} {a b k : ℕ}
    (hx : Dual W g.left (ramp c (-z) n a+ε) (2*δ) x x')
    (hy : Dual W g.right (ramp c (-z) n b+ε) (2*δ) y y')
    (hn : 0 < n) (hz : δ*(↑(2*n : ℕ)) ≤ z) (hd : 0 ≤ δ)
    (hc : c+2*δ ≤ H) (he : 2*g.η*H ≤ ε) :
    Masked W g (ramp c (-z) (2*n) k)
      (fun j w => part R i q k a b (x j w) (y j w)) ∧
    Masked W g (ramp c (-z) (2*n) k + δ)
      (fun j w => part R i q k a b (x j w) (y j w) -
        R.insertLast i (k/q) (if a+b=k then x' j w * y' j w else 0)) := by
  have hz' : 0 ≤ z := le_trans (by positivity) hz
  have ha := ramp_top hz' c n a
  have hb := ramp_top hz' c n b
  have hh := ramp_half c (-z) n a b
  rcases lt_trichotomy (a+b) k with h|h|h
  · have hl := ramp_gain (c:=c) (by omega) hz hd h
    simp only [h.ne,↓reduceIte,map_zero,sub_zero]
    have hu := combine_flex (h:=ramp c (-z) (2*n) k+δ)
      hx.tx hy.tx hx.ax hy.ax hx.zx hy.zx (by linarith) (by linarith)
      he (by linarith) (part R i q k a b)
    exact ⟨masked_cool hu (by linarith),hu⟩
  · subst k
    refine ⟨combine_flex hx.tx hy.tx hx.ax hy.ax hx.zx hy.zx (by linarith) (by linarith)
      he hh.le (part R i q _ a b),?_⟩
    have hp := dual_product hx hy (by linarith) (by linarith) he hd hh.le
    refine (hp.mask_map g.mid_le (fun _ => R.insertLast i ((a+b)/q))).congr
      (.of_forall fun j => funext fun w => ?_)
    rw [part_equal R i rfl,map_sub,ite_eq_left rfl]
  · simp only [part_high R i h,Ne.symm h.ne,↓reduceIte,map_zero,sub_zero]
    exact ⟨World.has_zero,World.has_zero⟩

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Recover a digit and its error from an ordinary tap on each initial segment and the error tap on this initial segment.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable (R : Low K D) (i : R.ι) {m b q : ℕ}
variable [NeZero q]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {c z δ ε : ℝ}

variable {x : W.Val (fun _ => Fin q → 𝓞 K)} {k : ℕ}

lemma index_earlier {a : ℕ} (ha : a < k/q) :
    ∃ j < k, idx q j = idx q k ∧ j/q = a := by
  have hp := NeZero.pos q
  refine ⟨k % q+q*a,?_,?_,?_⟩
  · exact (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left ha hp) _).trans_eq (Nat.mod_add_div ..)
  · ext
    simp [idx,Nat.add_mul_mod_self_left]
  · rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (Nat.mod_lt k hp),zero_add]

lemma tap_digit (h : W.At (up t) (fun j w => prefixD R i (x j w) k)) :
    W.At (up t) (fun j w => splice R i (x j w) k) := by
  refine h.of_factors (.of_forall fun j w v hw => ?_)
  exact digit_congr R i hw le_rfl

lemma tap_earlier (h : ∀ l < k, W.At (up t) (fun j w => prefixD R i (x j w) l)) :
    W.At (up t) (fun j w => R.clip i (k/q)
      (composeD R i (k/q) (digit R i (x j w (idx q k))))) := by
  let z (l : ℕ) : W.Val (fun _ => 𝓞 K) := fun j w =>
    R.δ^l * R.rep i (digit R i (x j w (idx q k)) l)
  have hz (l : ℕ) (hl : l ∈ range (k/q)) : W.At (up t) (z l) := by
    obtain ⟨a,ha,e,e'⟩ := index_earlier (mem_range.mp hl)
    have hh := tap_digit R i (h a ha)
    simp only [splice,e,e'] at hh
    exact hh.map (fun _ v => R.δ^l * R.rep i v)
  refine ((World.at_sum hz).map (fun _ => R.clip i (k/q))).congr (.of_forall fun j => ?_)
  ext w
  simp [z,composeD,Finset.sum_apply]

lemma tap_difference {y : W.Val (fun _ => R.k i)}
    (h : ∀ l < k, W.At (up t) (fun j w => prefixD R i (x j w) l))
    (hy : W.At (up t) (fun j w => prefixD R i (x j w) k - R.insertLast i (k/q) (y j w))) :
    W.At (up t) ((fun j w => splice R i (x j w) k) - y) := by
  refine (hy.sub (tap_earlier R i h)).of_factors (.of_forall fun j w v hw => ?_)
  apply R.insertLast_inj i (k/q)
  simp only [Pi.sub_apply,prefixD] at hw
  rw [digit_last R i (x j w (idx q k)),digit_last R i (x j v (idx q k))] at hw
  simp only [Pi.sub_apply,splice,map_sub]
  convert hw using 1 <;> abel

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Sum the two termwise bounds across the common rectangle.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable (R : Low K D) (i : R.ι) {m b q : ℕ}
variable [NeZero q]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {c z δ ε : ℝ}

abbrev Track (W : World L) (I : Sector) (m : ℕ) (c z δ : ℝ)
    (x : W.Val (fun _ => Fin q → 𝓞 K)) (y : W.Val (fun _ => Fin n → R.k i)) :=
  ∀ j < m*q, Dual W I (ramp c (-z) n j) δ (fun a w => splice R i (x a w) j)
    (fun a w => pad (y a w) j)

lemma raw_prices {x x' : W.Val (fun _ => Fin q → 𝓞 K)}
    {y y' : W.Val (fun _ => Fin n → R.k i)}
    (hx : Track R i W g.left m (c+ε) z (2*δ) x y)
    (hy : Track R i W g.right m (c+ε) z (2*δ) x' y')
    (hn : 0 < n) (hm : n ≤ m*q) (hz : δ*(↑(2*n : ℕ)) ≤ z) (hd : 0 ≤ δ)
    (hc : c+2*δ ≤ H) (he : 2*g.η*H ≤ ε) {k : ℕ} (hk : k < m*q) :
    Masked W g (ramp c (-z) (2*n) k) (fun j w =>
      prefixD R i ((block R q).mul (x j w) (x' j w)) k) ∧
    Masked W g (ramp c (-z) (2*n) k + δ)
      (fun j w => prefixD R i ((block R q).mul (x j w) (x' j w)) k -
        R.insertLast i (k/q) (pad (convPad (y j w) (y' j w)) k)) := by
  have h (a b : Fin (m*q)) := part_price R i (q:=q) (k:=k) (a:=a) (b:=b) (W:=W) (g:=g) (c:=c) (ε:=ε)
    (x:=fun j w => splice R i (x j w) a) (x':=fun j w => pad (y j w) a)
    (y:=fun j w => splice R i (x' j w) b) (y':=fun j w => pad (y' j w) b)
    (by simpa only [ramp_base] using hx a a.isLt)
    (by simpa only [ramp_base] using hy b b.isLt) hn hz hd hc he
  simp only [prefix_mul R i _ _ hk,pad_convolution hm,map_sum,← Finset.sum_sub_distrib]
  constructor
  · exact masked_sum fun a _ => masked_sum fun b _ => (h a b).1
  · exact masked_sum fun a _ => masked_sum fun b _ => (h a b).2

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Use the observation on a shadow and the connection to the fresh field vector to recover ordinary taps.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable (R : Low K D) (i : R.ι) {m b q : ℕ}
variable [NeZero q]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {c z δ ε : ℝ}

abbrev Casts (W : World L) (g : Angle) (H : ℝ)
    (x x' : W.Val (fun _ => Fin q → 𝓞 K)) :=
  ∀ j, W.HasTapMod g.cut H 0 (fun a w => x a w j - x' a w j)

lemma cast_price {x u : W.Val (fun _ => Fin q → 𝓞 K)}
    {y v : W.Val (fun _ => Fin n → R.k i)}
    (ha : Casts W g H x u) (hb : Masked W g H (y-v))
    (hu : W.Typed g.mid u) (hv : W.Typed g.mid v)
    (hh : h ≤ H) (ht : t ≤ H) (k : ℕ)
    (hp : Masked W g h (fun j w => prefixD R i (x j w) k) ∧
      Masked W g t (fun j w => prefixD R i (x j w) k -
        R.insertLast i (k/q) (pad (y j w) k))) :
    W.At (up h) (fun j w => prefixD R i (u j w) k) ∧
      W.At (up t) (fun j w => prefixD R i (u j w) k -
        R.insertLast i (k/q) (pad (v j w) k)) := by
  have hA : Masked W g H (fun j w => prefixD R i (x j w) k - prefixD R i (u j w) k) := by
    refine ((ha (idx q k)).send_exact (fun _ => (R.clip i (k/q)).toAddMonoidHom)).congr
      (.of_forall fun j => funext fun w => ?_)
    exact map_sub (R.clip i (k/q)) _ _
  have hB := (pad_mask hb k).mask_map g.mid_le (fun _ => R.insertLast i (k/q))
  have hu' := hu.map (fun _ a => prefixD R i a k)
  have hv' := hv.map (fun _ a => R.insertLast i (k/q) (pad a k))
  constructor
  · refine masked_at (g:=g) ?_ hu'
    exact (hp.1.sub (masked_cool hA hh)).congr (.of_forall fun _ =>
      funext fun _ => by simp [Pi.sub_apply])
  · refine masked_at (g:=g) ?_ (hu'.sub hv')
    refine (hp.2.sub (masked_cool (hA.sub hB) ht)).congr
      (.of_forall fun j => funext fun w => ?_)
    simp only [Pi.sub_apply,map_sub]
    abel

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
One multiplication gate preserves all tracked digits at once.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable (R : Low K D) (i : R.ι) {m b q : ℕ}
variable [NeZero q]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {c z δ ε : ℝ}

lemma track_gate {x x' u : W.Val (fun _ => Fin q → 𝓞 K)}
    {y y' : W.Val (fun _ => Fin n → R.k i)}
    {v : W.Val (fun _ => Fin (2*n) → R.k i)}
    (hx : Track R i W g.left m (c+ε) z (2*δ) x y)
    (hy : Track R i W g.right m (c+ε) z (2*δ) x' y')
    (hn : 0 < n) (hm : n ≤ m*q) (hz : δ*(↑(2*n : ℕ)) ≤ z) (hd : 0 ≤ δ)
    (hc : c+2*δ ≤ H) (he : 2*g.η*H ≤ ε)
    (ha : Casts W g H (fun a w => (block R q).mul (x a w) (x' a w)) u)
    (hb : Masked W g H ((fun a w => convPad (y a w) (y' a w)) - v))
    (hu : W.Typed g.mid u) (hv : W.Typed g.mid v)
    (zu : W.At 0 u) (zv : W.At 0 v) :
    Track R i W g.mid m c z δ u v := by
  have hh (k : ℕ) := ramp_top (le_trans (by positivity) hz) c (2*n) k
  have taps (k : ℕ) (hk : k < m*q) := cast_price R i ha hb hu hv
    (h:=ramp c (-z) (2*n) k) (t:=ramp c (-z) (2*n) k+δ)
    (by linarith [hh k]) (by linarith [hh k]) k
    (raw_prices R i hx hy hn hm hz hd hc he hk)
  intro k hk
  refine ⟨hu.map (fun _ a => splice R i a k),hv.map (fun _ a => pad a k),
    zu.map (fun _ a => splice R i a k),zv.map (fun _ a => pad a k),
    tap_digit R i (taps k hk).1,tap_difference R i ?_ (taps k hk).2⟩
  intro j hj
  exact (taps j (hj.trans hk)).1.cool (by simpa using ramp_gain (c:=c) (by omega) hz hd hj)

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Abstract the literal integral shadows at all internal nodes of a tree.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable (R : Low K D) (i : R.ι) {m b q : ℕ}
variable [NeZero q]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {c z δ ε : ℝ}
variable {η : ℝ} {T l r : Layout}
variable {U : Fan η T I} {P : Board L (R.k i) T I n}

def Actual (W : World L) (H : ℝ) :
    {T : Layout} → {I : Sector} → Fan η T I →
    (T.Loc → W.Val (fun _ => Fin q → 𝓞 K)) → W.Val (fun _ => Fin q → 𝓞 K) → Prop
  | _, I, .tip _ _, x, a => a = x () ∧ W.Typed I a ∧ W.At 0 a
  | _, _, .join g _ U V, x, a =>
    W.Typed g.mid a ∧ W.At 0 a ∧ ∃ b d,
      Actual W H U (fun j => x (Sum.inl j)) b ∧ Actual W H V (fun j => x (Sum.inr j)) d ∧
      Casts W g H (fun j w => (block R q).mul (b j w) (d j w)) a

def bonus (T : Layout) (δ : ℝ) := 2^T.height * δ

lemma bonus_room (l r : Layout) (hd : 0 ≤ δ) :
    bonus l (2*δ) ≤ bonus (l.join r) δ ∧ bonus r (2*δ) ≤ bonus (l.join r) δ := by
  simp only [bonus,Layout.height,pow_succ,mul_assoc]
  constructor <;> gcongr <;> norm_num

lemma bonus_le (T : Layout) (hd : 0 ≤ δ) : δ ≤ bonus T δ := by
  exact le_mul_of_one_le_left hd (one_le_pow₀ (by norm_num))

abbrev Fed (W : World L) (P : Board L (R.k i) T I n) (m : ℕ) (c z ε δ : ℝ)
    (x : T.Loc → W.Val (fun _ => Fin q → 𝓞 K)) (y : W.Val (fun _ => P.pin.X)) :=
  ∀ a j, j < m*q →
    W.At (up (pitch T n c (-z) a j+T.height*ε)) (fun k w => splice R i (x a k w) j) ∧
    W.At (up (pitch T n c (-z) a j+T.height*ε+bonus T δ))
      ((fun k w => splice R i (x a k w) j) - (fun k w => P.src a (y k w) j))

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Coordinate the field computation with all actual shadows, using a uniform caller-specified margin.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable (R : Low K D) (i : R.ι) {m b q : ℕ}
variable [NeZero q]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {c z δ ε : ℝ}
variable {η : ℝ} {T l r : Layout}
variable {U : Fan η T I} {P : Board L (R.k i) T I n}

set_option maxHeartbeats 800000 in
lemma track_tree (hc : Circuit L (R.k i) η U P)
    (hn : 0 < n) (hm : n ≤ m*q) (hz : δ*n ≤ z) (hd : 0 ≤ δ)
    (hH : c+T.height*ε+bonus T δ ≤ H) (hw : 2*η*H ≤ ε) (he : 0 ≤ ε)
    {x : T.Loc → W.Val (fun _ => Fin q → 𝓞 K)} {a : W.Val (fun _ => Fin q → 𝓞 K)}
    {y : W.Val (fun _ => P.pin.X)}
    (ha : Actual R W H U x a) (hb : W.Sees (P.pin.base H) y)
    (hf : Fed R i W P m c z ε δ x y) :
    Track R i W I m c z δ a (fun j w => P.pin.out (y j w)) := by
  induction hc generalizing c δ a with
  | @tip I n =>
    rw [Actual] at ha
    obtain ⟨rfl,tx,zx⟩ := ha
    have ty := World.assigns_atom.mp hb.assigns
    intro j hj
    have h := hf () j hj
    simp only [pitch,Layout.count,Layout.depth,Layout.height,bonus,pow_zero,Nat.div_one,
      Nat.cast_zero,zero_mul,add_zero,one_mul] at h
    exact ⟨tx.map (fun _ a => splice R i a j),ty.1.map (fun _ a => pad a j),
      zx.map (fun _ a => splice R i a j),ty.2.map (fun _ a => pad a j),h.1,h.2⟩
  | @join l r g hg n V V' A B _ _ hl hr =>
    rw [Actual] at ha
    obtain ⟨ta,za,b,d,hab,had,hgate⟩ := ha
    obtain ⟨ho,hc⟩ := World.sees_sup.mp hb
    obtain ⟨ha,hb⟩ := World.sees_prod.mp (World.sees_left.mp ho).2
    obtain ⟨hass,hmk⟩ := (sees_connect (A.pin.conv_typed B.pin)).mp hc
    have ht := World.assigns_atom.mp (World.assigns_prod.mp hass).2
    obtain ⟨du,dv⟩ := depth_room l r he
    obtain ⟨bu,bv⟩ := bonus_room l r hd
    have hz' : (2*δ)*n ≤ z := by push_cast at hz; linarith
    have hL := hl (c:=c+ε) (by omega) (by omega) hz' (by positivity) (by linarith)
      hab ha (fun v j hj => by
        obtain ⟨h₁,h₂⟩ := hf (Sum.inl v) j hj
        refine ⟨h₁.cool ?_,h₂.cool ?_⟩ <;>
          simp only [temp_up,pitch,Layout.count_left,ramp] <;> intro <;> linarith)
    have hR := hr (c:=c+ε) (by omega) (by omega) hz' (by positivity) (by linarith)
      had hb (fun v j hj => by
        obtain ⟨h₁,h₂⟩ := hf (Sum.inr v) j hj
        refine ⟨h₁.cool ?_,h₂.cool ?_⟩ <;>
          simp only [temp_up,pitch,Layout.count_right,ramp] <;> intro <;> linarith)
    have hu : c+2*δ ≤ H := by
      linarith [bonus_le l (show 0 ≤ 2*δ by positivity),
        show 0 ≤ (l.height:ℝ)*ε by positivity]
    exact track_gate R i hL hR (by omega) (by omega) hz hd hu (by rwa [hg])
      hgate hmk ta ht.1 za ht.2

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform access to the out-of-range terms from a common minimum input level.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable (R : Low K D) (i : R.ι) {m b q : ℕ}
variable [NeZero q]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {c z δ ε : ℝ}
variable {η : ℝ} {T l r : Layout}
variable {U : Fan η T I} {P : Board L (R.k i) T I n}

lemma Board.start_pad (I : Sector) (L : Series u) (F : Type) [Field F] [Finite F]
    (v : Layout.tip.Loc) (x : (Board.start L I n F).pin.X) {j : ℕ}
    (hj : Layout.tip.count n v ≤ j) : (Board.start L I n F).src v x j = 0 := by
  simp [Layout.count,Layout.depth] at hj
  simp [Board.start,not_lt.mpr hj]

lemma Circuit.src_high {P : Board L F T I n} (hc : Circuit L F η U P)
    (x : P.pin.X) (a : T.Loc) {j : ℕ}
    (hj : T.count n a ≤ j) : P.src a x j = 0 := by
  induction hc with
  | tip => exact Board.start_pad _ _ _ _ _ hj
  | @join l r g hg n V V' A B _ _ hl hr =>
    change l.Loc ⊕ r.Loc at a
    cases a with
    | inl a => exact hl x.1.1 a (by rwa [Layout.count_left] at hj)
    | inr a => exact hr x.1.2 a (by rwa [Layout.count_right] at hj)

lemma Circuit.len_pos {P : Board L F T I n} (hc : Circuit L F η U P)
    (hn : 0 < n) (a : T.Loc) : 0 < T.count n a := by
  induction hc with
  | tip => simpa [Layout.count,Layout.depth]
  | @join l r g hg n V V' A B _ _ hl hr =>
    change l.Loc ⊕ r.Loc at a
    cases a with
    | inl a => rw [Layout.count_left]; exact hl (by omega) a
    | inr a => rw [Layout.count_right]; exact hr (by omega) a

lemma pitch_high {a : T.Loc} {j : ℕ} (hp : 0 < T.count n a) (hz : 0 ≤ z)
    (hj : T.count n a ≤ j) :
    pitch T n t (-z) a j ≤ t-z := by
  rw [pitch,← ramp_end hp]
  rcases hj.eq_or_lt with rfl|hy
  · exact le_rfl
  simpa using ramp_gain (c:=t) (δ:=0) hp (by simpa) le_rfl hy

lemma pitch_low {a : T.Loc} {j : ℕ} (hd : 0 ≤ δ) (hz : δ*n ≤ z)
    (hj : j < T.count n a) :
    t-z+δ ≤ pitch T n t (-z) a j := by
  have hs : δ*T.count n a ≤ z :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.div_le_self ..)) hd).trans hz
  have hn : 0 < T.count n a := by omega
  rw [pitch,← ramp_end hn]
  exact ramp_gain hn hs hd hj

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Fill the finite rectangle using ordinary letters and all input data at their common lower bound.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable (R : Low K D) (i : R.ι) {m b q : ℕ}
variable [NeZero q]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {c z δ ε : ℝ}
variable {η : ℝ} {T l r : Layout}
variable {U : Fan η T I} {P : Board L (R.k i) T I n}
variable {x : T.Loc → W.Val (fun _ => Fin q → 𝓞 K)} {a : W.Val (fun _ => Fin q → 𝓞 K)}
variable {y : W.Val (fun _ => P.pin.X)}

abbrev Receives (W : World L) (x : T.Loc → W.Val (fun _ => Fin q → 𝓞 K))
    (n : ℕ) (t z : ℝ) :=
  ∀ a j, j < T.count n a →
    W.At (up (pitch T n t (-z) a j)) (fun k w => splice R i (x a k w) j)

lemma feed_tree (hc : Circuit L (R.k i) η U P)
    (hn : 0 < n) (hz : 0 ≤ z) (hd : 0 ≤ δ)
    (ht : c+T.height*ε = t)
    (hl : Receives R i W x n t z)
    (hall : ∀ v, W.At (up (t-z+bonus T δ)) (x v))
    (hgap : ∀ v j, j < T.count n v →
      W.At (up (pitch T n t (-z) v j+bonus T δ))
        ((fun k w => splice R i (x v k w) j) - (fun k w => P.src v (y k w) j))) :
    Fed R i W P m c z ε δ x y := by
  intro v j _
  have e : pitch T n c (-z) v j + T.height*ε = pitch T n t (-z) v j := by
    subst t
    exact (ramp_base ..).symm
  rw [e]
  rcases lt_or_ge j (T.count n v) with hj|hj
  · exact ⟨hl v j hj,hgap v j hj⟩
  · have h := (hall v).map (fun _ w => splice R i w j)
    have hv := pitch_high (t:=t) (hc.len_pos hn v) hz hj
    have hb := hd.trans (bonus_le T hd)
    refine ⟨h.cool ?_,?_⟩
    · simp only [temp_up]; intro; linarith
    · simp only [hc.src_high _ v hj]
      change W.At _ (_ - (0 : W.Val (fun _ => R.k i)))
      rw [sub_zero]
      exact h.cool (by simp [hv])

lemma n_mul (n q : ℕ) [NeZero q] : n ≤ n*q := Nat.le_mul_of_pos_right n (NeZero.pos q)

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
With input differences secured, the actual observation supplies the entire field request.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable (R : Low K D) (i : R.ι) {m b q : ℕ}
variable [NeZero q]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {c z δ ε : ℝ}
variable {η : ℝ} {T l r : Layout}
variable {U : Fan η T I} {P : Board L (R.k i) T I n}
variable {x : T.Loc → W.Val (fun _ => Fin q → 𝓞 K)} {a : W.Val (fun _ => Fin q → 𝓞 K)}
variable {y : W.Val (fun _ => P.pin.X)}

abbrev ReceivesOut (W : World L) (a : W.Val (fun _ => Fin q → 𝓞 K)) (n : ℕ) (t z : ℝ) :=
  ∀ j : Fin n, W.At (up (ramp t (-z) n j)) (fun k w => splice R i (a k w) j)

lemma run_low (hc : Circuit L (R.k i) η U P)
    (hn : 0 < n) (hz : δ*n ≤ z) (hd : 0 ≤ δ) (hd' : δ = h+T.height*ε)
    (hH : t+bonus T δ ≤ H) (hw : 2*η*H ≤ ε) (he : 0 ≤ ε)
    (ha : Actual R W H U x a) (hb : W.Sees (P.pin.base H) y)
    (hl : Receives R i W x n t z) (hall : ∀ v, W.At (up (t-z+bonus T δ)) (x v))
    (hgap : ∀ v j, j < T.count n v → W.At (up H)
        ((fun k w => splice R i (x v k w) j) - (fun k w => P.src v (y k w) j)))
    (ho : ReceivesOut R i W a n (h+t) z) :
    W.Sees (P.request H (pitch T n t (-z)) (ramp (h+t) (-z) n)) y := by
  have hz₀ : 0 ≤ z := le_trans (by positivity) hz
  have hb₀ := hd.trans (bonus_le T hd)
  have hs (v : T.Loc) (j : ℕ) : pitch T n t (-z) v j ≤ t := ramp_top hz₀ .. 
  have hg (v : T.Loc) (j : ℕ) (hj : j < T.count n v) :=
    (hgap v j hj).cool (b:=up (pitch T n t (-z) v j + bonus T δ))
      (by simp only [temp_up]; intro; linarith [hs v j])
  have hf := feed_tree R i (m:=n) hc hn hz₀ hd (sub_add_cancel t (T.height*ε)) hl hall hg
  have hrun := track_tree R i hc hn (n_mul n q) hz hd (c:=t-T.height*ε) (by linarith)
    hw he ha hb hf
  refine P.sees_request.mpr ⟨(P.sees_load _).mpr ⟨hb,fun v j hj => ?_⟩,fun j => ?_⟩
  · have d := (hg v j hj).cool (b:=up (pitch T n t (-z) v j)) (by simp [hb₀])
    exact ((hl v j hj).sub d).congr (.of_forall fun _ => funext fun _ => by simp)
  · have d := (hrun j (j.isLt.trans_le (n_mul n q))).diff
    rw [← ramp_base,show t-T.height*ε+δ=h+t by linarith] at d
    simp only [pad_val] at d
    exact ((ho j).sub d).congr (.of_forall fun _ => funext fun _ => by simp)

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
A zero margin and a constant auxiliary assignment supply the upper estimate.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable (R : Low K D) (i : R.ι) {m b q : ℕ}
variable [NeZero q]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {c z δ ε : ℝ}
variable {η : ℝ} {T l r : Layout}
variable {U : Fan η T I} {P : Board L (R.k i) T I n}
variable {x : T.Loc → W.Val (fun _ => Fin q → 𝓞 K)} {a : W.Val (fun _ => Fin q → 𝓞 K)}
variable {y : W.Val (fun _ => P.pin.X)}

lemma run_high (hc : Circuit L (R.k i) η U P)
    (hn : 0 < n) (hz : 0 ≤ z)
    (hH : t+T.height*ε ≤ H) (hw : 2*η*H ≤ ε) (he : 0 ≤ ε)
    (ha : Actual R W H U x a)
    (hl : Receives R i W x n (t+T.height*ε) z)
    (hall : ∀ v, W.At (up (t+T.height*ε-z)) (x v)) :
    ReceivesOut R i W a n t z := by
  let v : P.pin.X := Classical.arbitrary _
  have hb := W.sees_const (P.pin.base H) (fun _ => v)
  have h₀ : bonus T 0 = 0 := mul_zero _
  have hf : Fed R i W P n t z ε 0 x (fun _ _ => v) := by
    refine feed_tree R i hc hn hz le_rfl rfl hl ?_ (fun l j hj => ?_)
    · rwa [h₀,add_zero]
    · rw [h₀,add_zero]
      exact (hl l j hj).sub (W.at_const _ (fun _ => P.src l v j))
  have hrun := track_tree R i hc hn (n_mul n q) (δ:=0) (by simpa) le_rfl
    (c:=t) (by rwa [h₀,add_zero]) hw he ha hb hf
  exact fun j => (hrun j (j.isLt.trans_le (n_mul n q))).ax

end OrderTriple.Tree
end
