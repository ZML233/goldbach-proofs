import Conjectures.Erdos.Oai14OrderTriple.SpectralPrice2
import Conjectures.Goldbach.FctBalanced.Entries

/-
SPDX-License-Identifier: Apache-2.0
The quartic cover, its reciprocal resultant and first jets.
The spectral and local arguments adapt Oai14OrderTriple by OpenAI and Goldbach.FctBalanced.
-/

/-
The four sheets under the sixth power cover for powerful neighbours.
The enumeration argument follows Goldbach.FctBalanced.Fibre.
-/
noncomputable section
namespace Neighbours
open OAI.NumberTheory.Beal.Cyclic Finset

abbrev Sheet := Fin 4
abbrev Index := Sheet × Bool
variable {K L : Type*} [Field K] [Field L]

def H (t : K) := t^2+18*t-27
def poly (y t : K) := (t-1)*(t-9)^3+64*y*t^3
def mark (w u : K) := (w-w^2*u)/(1-u)

structure Root (y t : K) : Prop where
  eqn : poly y t = 0
  nz : t ≠ 0

structure Point (y t u : K) : Prop extends Root y t where
  power : u^6 = t

structure Family (y : K) (t u : Sheet → K) : Prop where
  pt : ∀ j, Point y (t j) (u j)
  prod : ∏ j, t j = 729
  one : ∏ j, (t j-1) = 64*y
  nine : ∏ j, (t j-9) = 64*y*729

variable {w y t u : K}

lemma Root.square (h : Root y t) : H t ^ 2 = 64*(1-y)*t^3 := by
  unfold H
  have he := h.eqn
  unfold poly at he
  linear_combination he

lemma Root.mul (h : Root y t) : (t-1)*(t-9)^3 = -(64*y*t^3) :=
  eq_neg_of_add_eq_zero_left h.eqn

lemma Root.neqs [CharZero K] (h : Root y t) (hy : y ≠ 0) : t-1 ≠ 0 ∧ t-9 ≠ 0 := by
  have hn : (t-1)*(t-9)^3 ≠ 0 := h.mul.symm ▸ neg_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (by norm_num) hy) (pow_ne_zero _ h.nz))
  exact ⟨left_ne_zero_of_mul hn,fun e => hn (by simp [e])⟩

lemma Point.nonzero (h : Point y t u) : u ≠ 0 := fun e =>
  h.nz (by rw [← h.power,e]; norm_num)

lemma Point.denom [CharZero K] (h : Point y t u) (hy : y ≠ 0) : 1-u ≠ 0 := by
  intro e
  exact (h.neqs hy).1 (by rw [← h.power,← sub_eq_zero.mp e,one_pow,sub_self])

lemma Point.map (σ : K →+* L) (h : Point y t u) : Point (σ y) (σ t) (σ u) := by
  refine ⟨⟨?_,(map_ne_zero σ).mpr h.nz⟩,?_⟩
  · simpa [poly,map_ofNat] using congrArg σ h.eqn
  simpa using congrArg σ h.power

lemma map_mark (σ : K →+* L) (w u : K) :
    σ (mark w u) = mark (σ w) (σ u) := by simp [mark]

lemma Family.map {t u : Sheet → K} (σ : K →+* L) (h : Family y t u) :
    Family (σ y) (fun j => σ (t j)) (fun j => σ (u j)) := by
  refine ⟨fun j => (h.pt j).map σ,?_,?_,?_⟩
  · simpa [map_ofNat] using congrArg σ h.prod
  · simpa [map_ofNat] using congrArg σ h.one
  simpa [map_ofNat] using congrArg σ h.nine

private lemma enumerate (m : Multiset K) {n : ℕ} (hc : m.card = n) :
    ∃ a : Fin n → K, ∀ z, ∏ j, (z-a j) = (m.map (z-·)).prod := by
  classical
  have he : m.toList.length = n := by simp [hc]
  subst n
  refine ⟨fun j => m.toList.get (Fin.cast he.symm j),?_⟩
  intro z
  rw [← Fin.prod_ofFn]
  have h (l : List K) {n : ℕ} (h : l.length = n) :
      List.ofFn (fun j => z-l.get (Fin.cast h.symm j)) = l.map (z-·) := by
    subst n
    simp
  rw [h _ he]
  simp [← Multiset.prod_coe,← Multiset.map_coe]

open Polynomial in
private lemma choose_t [IsAlgClosed K] (y : K) :
    ∃ t : Sheet → K, ∀ z, ∏ j, (z-t j) = poly y z := by
  let G : K[X] := (28-64*C y)*X^3-270*X^2+972*X-729
  have hG : G.natDegree ≤ 3 := by
    unfold G
    compute_degree!
  let f : K[X] := X^4 - G
  have hf : f.Monic := monic_X_pow_sub (degree_le_natDegree.trans_lt
    (WithBot.coe_lt_coe.mpr (show G.natDegree < 4 by omega)))
  have hd : f.natDegree = 4 := by
    rw [show f = X^4 - G from rfl,natDegree_sub_eq_left_of_natDegree_lt (by
      rw [natDegree_X_pow]; omega),natDegree_X_pow]
  have hs := IsAlgClosed.splits f
  obtain ⟨t,ht⟩ := enumerate f.roots (hs.natDegree_eq_card_roots.symm.trans hd)
  refine ⟨t,fun z => ?_⟩
  rw [ht,← hs.eval_eq_prod_roots_of_monic hf]
  simp [f,G,poly]
  ring

lemma family [CharZero K] [IsAlgClosed K] (y : K) :
    ∃ t u : Sheet → K, Family y t u := by
  obtain ⟨t,ht⟩ := choose_t y
  choose u hu using fun j => IsAlgClosed.exists_pow_nat_eq (t j) (by decide : 0 < 6)
  have hp (z : K) : ∏ j, (t j-z) = poly y z := by
    rw [← ht]
    simp_rw [show ∀ s : K, s-z = -(z-s) by intro s; ring]
    rw [Finset.prod_neg,Finset.card_univ,Fintype.card_fin]
    norm_num
  refine ⟨t,u,?_,?_,?_,?_⟩
  · intro j
    have h := ht (t j)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)] at h
    exact ⟨⟨h.symm,fun hn => by norm_num [hn,poly] at h⟩,hu j⟩
  · have h := hp 0
    norm_num [poly] at h
    exact h
  · simpa [poly] using hp 1
  have h := hp 9
  norm_num [poly] at h
  exact h

end Neighbours
end

/-
Changing the cubic root of unity inverts the root coordinate.
The exceptional parameters are identified by factoring the reciprocal equations.
-/
noncomputable section
namespace Neighbours
open OAI.NumberTheory.Beal.Cyclic

structure Safe {K : Type*} [Field K] (y : K) : Prop where
  nz : y ≠ 0
  neg : 4*y ≠ 125
  first : 27*y ≠ 125
  second : 27*y ≠ -512

variable {K L : Type*} [Field K] [Field L] {y t u v s w z : K}

lemma Safe.map (σ : K →+* L) (h : Safe y) : Safe (σ y) := by
  refine ⟨(map_ne_zero σ).mpr h.nz,?_,?_,?_⟩
  · simpa [map_ofNat] using σ.injective.ne h.neg
  · simpa [map_ofNat] using σ.injective.ne h.first
  simpa [map_ofNat] using σ.injective.ne h.second

lemma Point.minus (h : Point y t u) : Point y t (-u) :=
  ⟨h.toRoot,by rw [Even.neg_pow (by decide : Even 6),h.power]⟩

lemma third (hw : Shape.hex.Root w) : w^2+w+1 = 0 := by
  change w^2+((1:ℕ):K)*w+1=0 at hw
  simpa using hw

lemma cube (hw : Shape.hex.Root w) : w^3 = 1 := by
  linear_combination (w-1)*third hw

lemma root_map (σ : K →+* L) (hw : Shape.hex.Root w) : Shape.hex.Root (σ w) := by
  change σ w ^ 2+((1:ℕ):L)*σ w+1=0
  simpa using congrArg σ (third hw)

variable [CharZero K]

omit [CharZero K] in
lemma fork (hw : Shape.hex.Root w) (hz : Shape.hex.Root z) (hne : w ≠ z) :
    w^2 = z ∧ z^2 = w := by
  have h : w+z+1 = 0 := (mul_eq_zero.mp
    (show (w-z)*(w+z+1)=0 by linear_combination third hw - third hz)).resolve_left
      (sub_ne_zero.mpr hne)
  constructor
  · linear_combination third hw - h
  linear_combination third hz - h

lemma no_reciprocal (hy : Safe y) (h : Root y t) (g : Root y s) : t*s ≠ 1 := by
  intro e
  have he := h.eqn
  have hg := g.eqn
  unfold poly at he hg
  have hv : (1-t)*(1-9*t)^3+64*y*t = 0 := by
    rw [show 1-t=t*(s-1) by rw [mul_sub,e,mul_one],
      show 1-9*t=t*(s-9) by rw [mul_sub,e]; ring]
    rw [show 64*y*t=64*y*t*(t*s)^3 by rw [e]; ring]
    linear_combination t^4*hg
  have hp : (t-1)*(t+1)*(27*t^2-46*t+27)*(27*t^2+10*t+27) = 0 := by
    linear_combination t^2*hv - he
  simp only [mul_eq_zero] at hp
  rcases hp with ((e|e)|e)|e
  · exact (h.neqs hy.nz).1 e
  · rw [show t = -1 by linear_combination e] at he
    apply hy.neg
    linear_combination -he/16
  · have hn : (27*y-125)*(64*t^3) = 0 := by
      linear_combination 27*he - (t^2+270*t+729)*e
    exact mul_ne_zero (sub_ne_zero.mpr hy.first)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ h.nz)) hn
  have hn : (27*y-(-512))*(64*t^3) = 0 := by
    linear_combination 27*he - (t^2-1242*t+729)*e
  exact mul_ne_zero (sub_ne_zero.mpr hy.second)
    (mul_ne_zero (by norm_num) (pow_ne_zero _ h.nz)) hn

lemma identifies (hy : Safe y) (hw : Shape.hex.Root w) (hz : Shape.hex.Root z)
    (h : Point y t u) (g : Point y s v) (he : mark w u = mark z v) : w = z := by
  by_contra hn
  obtain ⟨hwz,hzw⟩ := fork hw hz hn
  unfold mark at he
  replace he := (div_eq_div_iff (h.denom hy.nz) (g.denom hy.nz)).mp he
  rw [hwz,hzw] at he
  have hq : u*v = 1 := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (w-z)*(u*v-1) = 0 by linear_combination -he)).resolve_left (sub_ne_zero.mpr hn))
  exact no_reciprocal hy h.toRoot g.toRoot (by rw [← h.power,← g.power,← mul_pow,hq,one_pow])

end Neighbours
end

/-
Orders at a prime of the two neighbours and of one root of their quartic.
-/
noncomputable section
namespace Neighbours
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Real Finset
open SquareProfile (val align toll numer threes)

structure Entry {p : ℕ} [Fact p.Prime] (y : PadicAlgCl p) (x m : ℝ) : Prop where
  square : JExact (1-y) x (x-toll x)
  cube : JExact y m (m-toll m)
  sx : x = 0 ∨ 2 ≤ x
  sm : m = 0 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ 7 ≤ m
  pair : x = 0 ∨ m = 0
  binary : p = 2 → 2 ≤ x ∨ 3 ≤ m

variable {p : ℕ} [Fact p.Prime] {y t u : PadicAlgCl p} {x m a b d w z k : ℝ}

lemma Entry.x0 (e : Entry y x m) : 0 ≤ x := by rcases e.sx with h|h <;> linarith
lemma Entry.m0 (e : Entry y x m) : 0 ≤ m := by
  rcases e.sm with h|h|h|h|h|h <;> linarith

lemma Entry.xpos (e : Entry y x m) (h : 0 < m) : x = 0 :=
  e.pair.resolve_right (ne_of_gt h)

lemma Entry.mpos (e : Entry y x m) (h : 0 < x) : m = 0 :=
  e.pair.resolve_left (ne_of_gt h)

lemma Entry.ratY (e : Entry y x m) : JExact y m (m-1) := by
  apply e.cube.mono
  unfold toll
  split <;> linarith

lemma v8 (h : VExact p (2 : PadicAlgCl p) w) : VExact p (8 : PadicAlgCl p) (3*w) :=
  align (h.pow 3) (by norm_num) (by norm_num)

lemma v9 (h : VExact p (3 : PadicAlgCl p) z) : VExact p (9 : PadicAlgCl p) (2*z) :=
  align (h.pow 2) (by norm_num) (by norm_num)

lemma v64 (h : VExact p (2 : PadicAlgCl p) w) : VExact p (64 : PadicAlgCl p) (6*w) :=
  align (h.pow 6) (by norm_num) (by norm_num)

lemma v729 (h : VExact p (3 : PadicAlgCl p) z) : VExact p (729 : PadicAlgCl p) (6*z) :=
  align (h.pow 6) (by norm_num) (by norm_num)

structure Order (t : PadicAlgCl p) (d a b : ℝ) : Prop where
  root : VExact p t d
  one : VExact p (t-1) a
  nine : VExact p (t-9) b

lemma orders (e : Entry y x m) (h : Root y t) :
    Order t (padVal t) (padVal (t-1)) (padVal (t-9)) :=
  ⟨val h.nz,val (h.neqs e.cube.val.ne).1,val (h.neqs e.cube.val.ne).2⟩

lemma Order.rel (o : Order t d a b) (e : Entry y x m) (h : Root y t)
    (hw : VExact p (2 : PadicAlgCl p) w) : a+3*b = 6*w+m+3*d := by
  have hv := o.one.mul (o.nine.pow 3)
  rw [h.mul] at hv
  simpa using hv.unique (((v64 hw).mul e.cube.val).mul (o.root.pow 3)).neg

lemma Order.H (o : Order t d a b) (e : Entry y x m) (h : Root y t)
    (hw : VExact p (2 : PadicAlgCl p) w) :
    VExact p (Neighbours.H t) ((6*w+x+3*d)/2) := by
  have hv := ((v64 hw).mul e.square.val).mul (o.root.pow 3)
  rw [← h.square] at hv
  simpa using hv.of_pow (by decide)

lemma Order.d0 (o : Order t d a b) (e : Entry y x m) (h : Root y t) : 0 ≤ d := by
  by_contra! hn
  have ha := o.one.unique (o.root.sub_of_lt VExact.one.bound hn)
  have hb := o.nine.unique (o.root.sub_of_lt
    (show VBound p (9 : PadicAlgCl p) 0 by simpa using numer (p:=p) 9) hn)
  have hh := o.rel e h VExact.two
  split at hh <;> linarith [e.m0]

lemma Order.a0 (o : Order t d a b) (hd : 0 ≤ d) : 0 ≤ a :=
  o.one.bound_iff.mp ((o.root.bound.mono hd).sub VExact.one.bound)

lemma Order.b0 (o : Order t d a b) (hd : 0 ≤ d) : 0 ≤ b :=
  o.nine.bound_iff.mp ((o.root.bound.mono hd).sub (by simpa using numer (p:=p) 9))

lemma Order.aUnit (o : Order t d a b) (hd : 0 < d) : a = 0 := by
  have hv := VExact.one.neg.add_of_lt o.root.bound hd
  rw [add_comm,← sub_eq_add_neg] at hv
  exact o.one.unique hv

lemma Order.under (o : Order t d a b) (hz : VExact p (3 : PadicAlgCl p) z)
    (hd : d < 2*z) : b = d := o.nine.unique (o.root.sub_of_lt (v9 hz).bound hd)

lemma Order.over (o : Order t d a b) (hz : VExact p (3 : PadicAlgCl p) z)
    (hd : 2*z < d) : b = 2*z := by
  have hv := (v9 hz).neg.add_of_lt o.root.bound hd
  rw [add_comm,← sub_eq_add_neg] at hv
  exact o.nine.unique hv

lemma Order.cap (o : Order t d a b) (e : Entry y x m) (h : Root y t)
    (hz : VExact p (3 : PadicAlgCl p) z) (hz' : 0 ≤ z) : d ≤ 2*z := by
  by_contra! hn
  have ha := o.aUnit (by linarith)
  have hb := o.over hz hn
  have hh := o.rel e h VExact.two
  split at hh <;> linarith [e.m0]

lemma Order.unit (o : Order t d a b) (e : Entry y x m) (h : Root y t)
    (hp : p ≠ 3) : d = 0 := by
  have hv : VExact p (3 : PadicAlgCl p) 0 := by simpa [hp] using threes (p:=p)
  linarith [o.cap e h hv le_rfl, o.d0 e h]

lemma Order.apart (o : Order t d a b) (hw : VExact p (2 : PadicAlgCl p) w) :
    (a = b ∧ a ≤ 3*w) ∨ (a = 3*w ∧ 3*w < b) ∨ (b = 3*w ∧ 3*w < a) := by
  rcases lt_trichotomy a b with hv|hv|hv
  · have he := (o.one.sub_of_lt o.nine.bound hv).unique
      (align (v8 hw) (y:=(t-1)-(t-9)) (by ring) rfl)
    exact .inr (.inl ⟨he,he ▸ hv⟩)
  · refine .inl ⟨hv,?_⟩
    apply (v8 hw).bound_iff.mp
    rw [show (8:PadicAlgCl p) = t-1-(t-9) by ring]
    exact o.one.bound.sub (o.nine.bound.mono hv.le)
  have he := (o.nine.sub_of_lt o.one.bound hv).unique
    (align (v8 hw).neg (y:=(t-9)-(t-1)) (by ring) rfl)
  exact .inr (.inr ⟨he,he ▸ hv⟩)

end Neighbours
end

/-
Valuation cases for a root, including both ramified primes.
-/
noncomputable section
namespace Neighbours
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Real Finset
open SquareProfile (val align toll numer threes)
variable {p : ℕ} [Fact p.Prime] {y t : PadicAlgCl p} {x m a b d : ℝ}

lemma twoOdd (hp : p ≠ 2) : VExact p (2 : PadicAlgCl p) 0 := by
  simpa [hp] using VExact.two (p:=p)

lemma threeAt (hp : p = 3) : VExact p (3 : PadicAlgCl p) 1 := by
  simpa [hp] using threes (p:=p)

lemma twoAt (hp : p = 2) : VExact p (2 : PadicAlgCl p) 1 := by
  simpa [hp] using VExact.two (p:=p)

lemma Order.large (o : Order t d a b) (e : Entry y x m) (h : Root y t)
    (hp : 5 ≤ p) : d = 0 ∧ ((a = m ∧ b = 0) ∨ (a = 0 ∧ b = m/3)) := by
  have h2 := twoOdd (by omega : p ≠ 2)
  have hd := o.unit e h (by omega)
  have h₁ := o.rel e h h2
  refine ⟨hd,?_⟩
  have ha := o.a0 (by linarith)
  rcases o.apart h2 with v|v|v
  · exact .inl ⟨by linarith [v.1,v.2],by linarith [v.1,v.2]⟩
  · exact .inr ⟨by linarith [v.1],by linarith [v.1]⟩
  exact .inl ⟨by linarith [v.1],by linarith [v.1]⟩

lemma Order.lowTwo (o : Order t d a b) (e : Entry y x m) (h : Root y t)
    (hp : p = 2) (hm : m ≤ 6) : d = 0 ∧ a = (6+m)/4 ∧ b = (6+m)/4 := by
  have hd := o.unit e h (by omega)
  have h₁ := o.rel e h (twoAt hp)
  refine ⟨hd,?_⟩
  rcases o.apart (twoAt hp) with v|v|v
  · constructor <;> linarith [v.1]
  all_goals linarith [v.1,v.2]

lemma Order.highTwo (o : Order t d a b) (e : Entry y x m) (h : Root y t)
    (hp : p = 2) (hm : 6 < m) :
    d = 0 ∧ ((a = m-3 ∧ b = 3) ∨ (a = 3 ∧ b = 1+m/3)) := by
  have hd := o.unit e h (by omega)
  have h₁ := o.rel e h (twoAt hp)
  refine ⟨hd,?_⟩
  rcases o.apart (twoAt hp) with v|v|v
  · linarith [v.1,v.2]
  · right; constructor <;> linarith [v.1]
  left; constructor <;> linarith [v.1]

lemma Order.three_core (o : Order t d a b) (e : Entry y x m) (h : Root y t)
    (hp : p = 3) :
    (d < 3/2 → x = d) ∧ (3/2 < d → x = 6-3*d) ∧ (d = 3/2 → 3/2 ≤ x) := by
  have h2 := twoOdd (by omega : p ≠ 2)
  have h3 := threeAt hp
  have hv := o.H e h h2
  have h₁ : VExact p (t^2) (2*d) := by simpa using o.root.pow 2
  have h₂ : VExact p (18*t) (2+d) := by
    apply align ((h2.mul (v9 h3)).mul o.root) <;> norm_num
  have h₃ : VExact p (27:PadicAlgCl p) 3 := by
    apply align (h3.pow 3) <;> norm_num
  refine ⟨fun hl => ?_,fun hl => ?_,fun hl => ?_⟩
  · have he := (h₁.add_of_lt h₂.bound (by linarith)).sub_of_lt h₃.bound (by linarith)
    linarith [hv.unique he]
  · have he := h₃.neg.add_of_lt (h₁.bound.add_min h₂.bound) (lt_min (by linarith) (by linarith))
    rw [add_comm,← sub_eq_add_neg] at he
    linarith [hv.unique he]
  have hs : VBound p (Neighbours.H t) 3 :=
    ((h₁.bound.mono (by linarith)).add (h₂.bound.mono (by linarith))).sub h₃.bound
  linarith [hv.bound_iff.mp hs]

lemma Order.threeX (o : Order t d a b) (e : Entry y x m) (h : Root y t)
    (hp : p = 3) (hx : 0 < x) : d = 3/2 ∧ a = 0 ∧ b = 3/2 := by
  obtain ⟨h₁,h₂,_⟩ := o.three_core e h hp
  have hx' := e.sx.resolve_left (ne_of_gt hx)
  have hd : d = 3/2 := by
    rcases lt_trichotomy d (3/2) with h|h|h
    · linarith [h₁ h]
    · exact h
    linarith [h₂ h]
  exact ⟨hd,o.aUnit (by linarith),(o.under (threeAt hp) (by linarith)).trans hd⟩

lemma Order.threeY (o : Order t d a b) (e : Entry y x m) (h : Root y t)
    (hp : p = 3) (hx : x = 0) :
    (d = 0 ∧ a = m ∧ b = 0) ∨ (d = 2 ∧ a = 0 ∧ b = 2+m/3) := by
  obtain ⟨h₁,h₂,h₃⟩ := o.three_core e h hp
  have hh := o.rel e h (twoOdd (by omega))
  rcases lt_trichotomy d (3/2) with h|h|h
  · have hd := h₁ h
    have hb := o.under (threeAt hp) (by linarith)
    left; exact ⟨by linarith, by linarith, by linarith⟩
  · linarith [h₃ h]
  have hd := h₂ h
  have ha := o.aUnit (by linarith)
  right; exact ⟨by linarith,ha,by linarith⟩

end Neighbours
end

/-
Two estimates for implicit differentiation. The square and cube expressions
have the same coefficient after clearing one factor of the root coordinate.
-/
noncomputable section
namespace Neighbours
open OAI.NumberTheory.Beal
open SquareProfile (align exactJet lift_power solve_power cancel numer)
variable {p : ℕ} [Fact p.Prime] {y t S : PadicAlgCl p} {x m a b d w z k q r l n f : ℝ}
  {da db dt dh : ℝ} {j : Jet p} {v : ℂ_[p]}

lemma sixtyFour (hw : VExact p (2 : PadicAlgCl p) w) (hc : w ≤ q)
    (hs : JExact S f (f-q)) : JExact (64*S) (6*w+f) (6*w+f-q) := by
  have hu : JExact (2 : PadicAlgCl p) w (w-q) :=
    (show JBound (2 : PadicAlgCl p) 0 0 by simpa using JBound.natCast (p:=p) 2).exact hw
      |>.mono (by linarith)
  have hb : JExact (64:PadicAlgCl p) (6*w) (6*w-q) := by
    convert hu.pow_loss 6 using 1
    norm_num
  exact hb.mul_loss hs

lemma derivative_cube (t S : PadicAlgCl p) (h : (t-1)*(t-9)^3 = S*t^3) :
    ((t-9)^3 + (t-1)*3*(t-9)^2 - S*3*t^2)*t = H t * (t-9)^2 := by
  unfold H
  linear_combination 3*h

lemma derivative_square (t S : PadicAlgCl p) (h : H t ^ 2 = S*t^3) :
    (2*H t*(2*t+18)-S*3*t^2)*t = H t * (t-9)^2 := by
  unfold H at *
  linear_combination 3*h

lemma implicit_cube (o : Order t d a b)
    (hz : VExact p (3 : PadicAlgCl p) z) (hh : VExact p (H t) k)
    (hs : JExact S f r) (he : (t-1)*(t-9)^3 = S*t^3)
    (hA : j.Proxy (t-1) v da) (hB : j.Proxy (t-9) v db) (hT : j.Proxy t v dt)
    (h₀ : l ≤ a+3*b) (h₁ : l ≤ da+3*b) (h₂ : l ≤ a+z+2*b+db)
    (h₃ : l ≤ r+3*d) (h₄ : l ≤ f+z+2*d+dt)
    (ht : k+2*b+n ≤ l+d) : VBound p v n := by
  have h3 : VBound p ((3:ℕ) : PadicAlgCl p) z := by simpa using hz.bound
  have hl := lift_power 3 o.one.bound o.nine.bound hA.err hB.err h3 (l:=l)
    (by norm_num; assumption) (by norm_num; assumption) (by norm_num; assumption)
  have hr := solve_power hs.val.bound o.root.bound (hs.der j) hT.err h3 (l:=l)
    (by norm_num; linarith [hs.le]) (by norm_num; assumption) (by norm_num; assumption)
  rw [he] at hl
  have hb := (hr.sub hl).mul o.root.coe.bound
  have hv := (hh.mul (o.nine.pow 2)).coe
  refine cancel hv (hb.congr ?_) (by push_cast; linarith only [ht])
  rw [← derivative_cube t S he]
  simp only [PadicComplex.coe_eq,map_mul,map_sub,map_add,map_pow,map_one,map_ofNat]
  norm_num
  ring

lemma implicit_square (o : Order t d a b)
    (hw : VExact p (2 : PadicAlgCl p) w) (hz : VExact p (3 : PadicAlgCl p) z)
    (hh : VExact p (H t) k) (hs : JExact S f r) (he : H t ^ 2 = S*t^3)
    (hH : j.Proxy (H t) ((↑(2*t+18 : PadicAlgCl p))*v) dh)
    (hT : j.Proxy t v dt)
    (h₀ : l ≤ 2*k) (h₁ : l ≤ w+k+dh)
    (h₂ : l ≤ r+3*d) (h₃ : l ≤ f+z+2*d+dt)
    (ht : k+2*b+n ≤ l+d) : VBound p v n := by
  have h2 : VBound p ((2:ℕ) : PadicAlgCl p) w := by simpa using hw.bound
  have h3 : VBound p ((3:ℕ) : PadicAlgCl p) z := by simpa using hz.bound
  have hl := solve_power (JExact.one (p:=p)).val.bound hh.bound (JExact.one.der j)
    hH.err h2 (l:=l) (by norm_num; assumption) (by norm_num; assumption)
    (by norm_num; linarith)
  have hr := solve_power hs.val.bound o.root.bound (hs.der j) hT.err h3 (l:=l)
    (by norm_num; linarith [hs.le]) (by norm_num; assumption) (by norm_num; assumption)
  rw [one_mul,he] at hl
  have hb := (hr.sub hl).mul o.root.coe.bound
  have hv := (hh.mul (o.nine.pow 2)).coe
  refine cancel hv (hb.congr ?_) (by push_cast; linarith only [ht])
  rw [← derivative_square t S he]
  simp only [PadicComplex.coe_eq,map_mul,map_sub,map_add,map_pow,map_one,map_ofNat]
  norm_num
  ring

end Neighbours
end

/-
Changing the centre of a first jet and differentiating the square numerator.
-/
noncomputable section
namespace Neighbours
open OAI.NumberTheory.Beal
open SquareProfile (constant scaled_const numer)
variable {p : ℕ} [Fact p.Prime] {t : PadicAlgCl p} {a b c d w z l : ℝ}
  {v : ℂ_[p]}

lemma scaleEight (j : Jet p) (hw : VExact p (2:PadicAlgCl p) w) (hw' : 0 ≤ w) :
    j.Proxy (8:PadicAlgCl p) 0 (2*w) := by
  simpa using scaled_const (q:=2) j 8 2 1 (by simpa using hw) hw' (by decide)

lemma scaleNine (j : Jet p) (hz : VExact p (3:PadicAlgCl p) z) (hz' : 0 ≤ z) :
    j.Proxy (9:PadicAlgCl p) 0 z := by
  simpa using scaled_const (q:=3) j 9 1 1 (by simpa using hz) hz' (by decide)

lemma scaleCube (j : Jet p) (hp : p = 3) : j.Proxy (27:PadicAlgCl p) 0 3 := by
  have hv := threeAt hp
  have hd : VBound p (j.D (3:PadicAlgCl p)) 0 := by simpa using (JBound.natCast 3).der j
  have hs : VBound p ((3:ℂ_[p])*(↑(3:PadicAlgCl p) : ℂ_[p])^2*j.D 3) 3 := by
    have hh := (hv.coe.bound.mul (hv.coe.bound.pow 2)).mul hd
    norm_num [PadicComplex.coe_eq,map_ofNat] at hh ⊢
    exact hh
  have hr := (j.proxy hv.bound).pow 3
  norm_num at hr
  exact ⟨hr.val,by rw [sub_zero]; exact (hr.der_iff le_rfl).mpr hs⟩

lemma fromA (j : Jet p) (ha : VBound p (t-1) a) (ha' : 0 ≤ a) :
    j.Proxy t (j.D (t-1)) 0 := by
  simpa using (j.proxy (ha.mono ha')).add Jet.Proxy.one

lemma toA (j : Jet p) (ht : j.Proxy t v d) (hd : 0 ≤ d) :
    j.Proxy (t-1) v 0 := by
  simpa using (ht.mono hd).sub Jet.Proxy.one

lemma AtoB (j : Jet p) (ha : VBound p (t-1) a) (hw : VExact p (2:PadicAlgCl p) w)
    (hw' : 0 ≤ w) (hl : l ≤ a) (hl' : l ≤ 2*w) :
    j.Proxy (t-9) (j.D (t-1)) l := by
  have h := (j.proxy (ha.mono hl)).sub ((scaleEight j hw hw').mono hl')
  rwa [show t-1-8 = t-9 by ring,sub_zero] at h

lemma BtoA (j : Jet p) (hb : VBound p (t-9) b) (hw : VExact p (2:PadicAlgCl p) w)
    (hw' : 0 ≤ w) (hl : l ≤ b) (hl' : l ≤ 2*w) :
    j.Proxy (t-1) (j.D (t-9)) l := by
  have h := (j.proxy (hb.mono hl)).add ((scaleEight j hw hw').mono hl')
  rwa [show t-9+8 = t-1 by ring,add_zero] at h

lemma fromB (j : Jet p) (hb : VBound p (t-9) b) (hz : VExact p (3:PadicAlgCl p) z)
    (hz' : 0 ≤ z) (hl : l ≤ b) (hl' : l ≤ z) :
    j.Proxy t (j.D (t-9)) l := by
  simpa using (j.proxy (hb.mono hl)).add ((scaleNine j hz hz').mono hl')

lemma toB (j : Jet p) (ht : VBound p t d) (hz : VExact p (3:PadicAlgCl p) z)
    (hz' : 0 ≤ z) (hl : l ≤ d) (hl' : l ≤ z) :
    j.Proxy (t-9) (j.D t) l := by
  simpa using (j.proxy (ht.mono hl)).sub ((scaleNine j hz hz').mono hl')

private lemma jetH (j : Jet p) (ht : VBound p t d)
    (h₁ : j.Proxy (18:PadicAlgCl p) 0 c) (h₂ : j.Proxy (27:PadicAlgCl p) 0 l)
    (hl : l ≤ 2*d) (hl' : l ≤ c+d) :
    j.Proxy (H t) ((↑(2*t+18:PadicAlgCl p))*j.D t) l := by
  have hh := j.proxy ht
  have he := (((hh.pow 2).mono (show l ≤ _ by simpa using hl)).add
    ((h₁.mul hh).mono hl')).sub h₂
  unfold H
  convert he using 1
  norm_num [PadicComplex.coe_eq,map_ofNat]
  ring

lemma unitH (j : Jet p) (ht : VBound p t 0) :
    j.Proxy (H t) ((↑(2*t+18:PadicAlgCl p))*j.D t) 0 :=
  jetH (c:=0) j ht (by simpa using constant j 18) (by simpa using constant j 27)
    (by norm_num) (by norm_num)

lemma threeH (j : Jet p) (hp : p = 3) (ht : VBound p t (3/2)) :
    j.Proxy (H t) ((↑(2*t+18:PadicAlgCl p))*j.D t) (5/2) :=
  jetH (c:=1) j ht
    (by simpa using scaled_const (q:=3) j 18 1 2 (by simpa using threeAt hp) (by norm_num : (0:ℝ) ≤ 1) (by decide))
    ((scaleCube j hp).mono (by norm_num)) (by norm_num) (by norm_num)

lemma twoH (j : Jet p) (hp : p = 2) (ha : VBound p (t-1) (3/2)) :
    j.Proxy (H t) ((↑(2*t+18:PadicAlgCl p))*j.D (t-1)) 2 := by
  have hw := twoAt hp
  have h₂ : j.Proxy (20:PadicAlgCl p) 0 1 := by
    simpa using scaled_const (q:=2) j 20 1 5 (by simpa using hw) (by norm_num : (0:ℝ) ≤ 1)
      (by decide)
  have hh := j.proxy ha
  have he := (((hh.pow 2).mono (show (2:ℝ) ≤ _ by norm_num)).add
    ((h₂.mul hh).mono (by norm_num))).sub ((scaleEight j hw (by norm_num)).mono (by norm_num))
  unfold H
  convert he using 1 <;> norm_num [PadicComplex.coe_eq,map_ofNat] <;> ring

end Neighbours
end

/-
Local regularity on and above the square branch.
-/
noncomputable section
namespace Neighbours
open OAI.NumberTheory.Beal
open SquareProfile (toll threes)
variable {p : ℕ} [Fact p.Prime] {y t : PadicAlgCl p} {x a : ℝ}

lemma square_ordinary (o : Order t 0 a 0) (e : Entry y x 0) (h : Root y t)
    (hp : p ≠ 2) : JExact t 0 0 := by
  have hw := twoOdd hp
  have hz := threes (p:=p)
  have hs : (0:ℝ) ≤ if p = 3 then 1 else 0 := by split <;> norm_num
  have hu := sixtyFour hw (show 0 ≤ toll x by unfold toll; split <;> norm_num) e.square
  have hx := e.x0
  have ht : x/2 ≤ x-toll x := by
    unfold toll
    split
    · linarith
    rcases e.sx with h|h
    · contradiction
    linarith
  refine ⟨o.root,fun j => ?_⟩
  apply implicit_square o hw hz (o.H e h hw) hu h.square (unitH j o.root.bound)
    (j.proxy o.root.bound) (l:=x/2) <;> linarith

lemma square_three (o : Order t (3/2) 0 (3/2)) (e : Entry y x 0) (h : Root y t)
    (hp : p = 3) (hx : 2 ≤ x) : JExact t (3/2) (3/4) := by
  have hw := twoOdd (by omega : p ≠ 2)
  have hz := threeAt hp
  have hs := sixtyFour hw (show (0:ℝ) ≤ 1 by norm_num)
    (e.square.mono (show x-1 ≤ _ by unfold toll; split <;> linarith))
  refine ⟨o.root,fun j => ?_⟩
  apply implicit_square o hw hz (o.H e h hw) hs h.square (threeH j hp o.root.bound)
    (j.proxy o.root.bound) (l:=x/2+9/2) <;> linarith

lemma square_two (o : Order t 0 (3/2) (3/2)) (e : Entry y x 0) (h : Root y t)
    (hp : p = 2) : JExact (t-1) (3/2) 0 := by
  have hw := twoAt hp
  have hz : VExact p (3:PadicAlgCl p) 0 := by simpa [hp] using threes (p:=p)
  have hs := sixtyFour hw le_rfl
    (e.square.mono (show x-1 ≤ _ by unfold toll; split <;> linarith))
  have hx := (e.binary hp).resolve_right (by norm_num)
  refine ⟨o.one,fun j => ?_⟩
  apply implicit_square o hw hz (o.H e h hw) hs h.square (twoH j hp o.one.bound)
    (fromA j o.one.bound (by norm_num)) (l:=x/2+6) <;> linarith

end Neighbours
end

/-
Local regularity on the simple and triple sheets above the cube branch.
-/
noncomputable section
namespace Neighbours
open OAI.NumberTheory.Beal
open SquareProfile (toll threes)
variable {p : ℕ} [Fact p.Prime] {y t : PadicAlgCl p} {m a b z : ℝ}

lemma cube_odd_A (o : Order t 0 m 0) (e : Entry y 0 m) (h : Root y t)
    (hp : p ≠ 2) : JExact (t-1) m (m-1) := by
  have hw := twoOdd hp
  have hz := threes (p:=p)
  have hs : (0:ℝ) ≤ if p = 3 then 1 else 0 := by split <;> norm_num
  have hu := (sixtyFour hw (by norm_num) e.ratY).neg
  have he : (t-1)*(t-9)^3 = -(64*y)*t^3 := by rw [h.mul,neg_mul]
  refine ⟨o.one,fun j => ?_⟩
  apply implicit_cube o hz (o.H e h hw) hu he (j.proxy o.one.bound)
    (AtoB j o.one.bound hw le_rfl e.m0 (by norm_num)) (fromA j o.one.bound e.m0)
    (l:=m-1) <;> linarith

lemma cube_odd_B (o : Order t (2*z) 0 (2*z+m/3)) (e : Entry y 0 m) (h : Root y t)
    (hp : p ≠ 2) (hz : VExact p (3:PadicAlgCl p) z) (hz0 : 0 ≤ z) :
    JExact t (2*z) z := by
  have hw := twoOdd hp
  have hn : (0:ℝ) ≤ toll m := by unfold toll; split <;> norm_num
  have hm : toll m ≤ m/3 := by
    rcases e.sm with h|h|h|h|h|h <;> unfold toll <;> split <;> linarith
  have hv := e.m0
  have hu := (sixtyFour hw hn e.cube).neg
  have he : (t-1)*(t-9)^3 = -(64*y)*t^3 := by rw [h.mul,neg_mul]
  refine ⟨o.root,fun j => ?_⟩
  apply implicit_cube o hz (o.H e h hw) hu he
    (toA j (j.proxy o.root.bound) (by linarith))
    (toB j o.root.bound hz hz0 (l:=z) (by linarith) le_rfl) (j.proxy o.root.bound)
    (l:=6*z+2*m/3) <;> linarith

lemma cube_two (o : Order t 0 a b) (e : Entry y 0 m) (h : Root y t)
    (hp : p = 2) (ha : 2 ≤ a) :
    JExact (t-1) a (a+min b 3-4) := by
  have hw := twoAt hp
  have hz : VExact p (3:PadicAlgCl p) 0 := by simpa [hp] using threes (p:=p)
  have hu := (sixtyFour hw le_rfl e.ratY).neg
  have he : (t-1)*(t-9)^3 = -(64*y)*t^3 := by rw [h.mul,neg_mul]
  have hf := o.rel e h hw
  have h₁ : min b 3 ≤ b := min_le_left _ _
  have h₂ : min b 3 ≤ 3 := min_le_right _ _
  refine ⟨o.one,fun j => ?_⟩
  apply implicit_cube o hz (o.H e h hw) hu he (j.proxy o.one.bound)
    (AtoB j o.one.bound hw (by norm_num) ha (by norm_num))
    (fromA j o.one.bound (by linarith)) (l:=a+2*b+min b 3-1) <;> linarith

end Neighbours
end

/-
The two signs of the cubic coordinate above the simple sheet. Differentiating
in the translated variable retains the depth of contact at the branch.
-/
noncomputable section
namespace Neighbours
open OAI.NumberTheory.Beal
open SquareProfile (val constant align)
variable {p : ℕ} [Fact p.Prime] {y t u z : PadicAlgCl p} {a b c d r s w : ℝ}

lemma Point.power3 (h : Point y t u) : (u^3)^2 = t := by rw [← pow_mul]; exact h.power

lemma Point.vcubed (h : Point y t u) (ht : VExact p t d) :
    VExact p (u^3) (d/2) := by
  rw [← h.power3] at ht
  simpa using ht.of_pow (by decide)

lemma Point.jcubed (h : Point y t u) (ht : JExact t d (d-r))
    (hw : VExact p (2:PadicAlgCl p) w) : JExact (u^3) (d/2) (d/2-r-w) := by
  rw [← h.power3] at ht
  have he := ht.of_pow (n:=2) (b:=w) (by simpa using hw)
  simpa using he

lemma shift_der (h : JExact (z^2-1) a d) (hw : VExact p (2:PadicAlgCl p) w)
    (hz : VExact p z 0) (hv : VBound p (z-1) c)
    (hc : 0 ≤ c) (h₁ : w+r ≤ c) (h₂ : w+r ≤ d) :
    JBound (z-1) c r := by
  refine ⟨hv,fun j => ?_⟩
  have h0 : j.Proxy (2:PadicAlgCl p) 0 0 := by simpa using constant j 2
  have ht := j.proxy hv
  have hp : j.Proxy (z^2-1) (↑(2*z:PadicAlgCl p)*j.D (z-1)) c := by
    have hh := ((ht.pow 2).mono (show c ≤ _ by push_cast; linarith)).add
      ((h0.mul ht).mono (by linarith))
    convert hh using 1 <;> norm_num [PadicComplex.coe_eq,map_ofNat] <;> ring
  apply (hw.mul hz).coe.cancel_left
  rw [add_zero]
  exact (hp.der_iff h₁).mp ((h.der j).mono h₂)

lemma sign_orders (hw : VExact p (2:PadicAlgCl p) w)
    (ht : VExact p (z^2-1) a) :
    (a ≤ 2*w ∧ VExact p (z-1) (a/2) ∧ VExact p (z+1) (a/2)) ∨
    (2*w < a ∧ (VExact p (z-1) (a-w) ∨ VExact p (z+1) (a-w))) := by
  have he : z^2-1 = (z-1)*(z+1) := by ring
  rw [he] at ht
  obtain ⟨r,hr⟩ := VExact.exists (p:=p) (left_ne_zero_of_mul ht.ne)
  obtain ⟨s,hs⟩ := VExact.exists (p:=p) (right_ne_zero_of_mul ht.ne)
  have ha := ht.unique (hr.mul hs)
  have hi : z+1 - (z-1) = 2 := by ring
  rcases lt_trichotomy r s with v|v|v
  · have h := (hr.sub_of_lt hs.bound v).unique (align hw.neg (by ring) rfl)
    exact .inr ⟨by linarith,.inr (align hs rfl (by linarith))⟩
  · have h : r ≤ w := hw.bound_iff.mp (by rw [← hi]; exact (hs.bound.mono v.le).sub hr.bound)
    exact .inl ⟨by linarith,align hr rfl (by linarith),align hs rfl (by linarith)⟩
  have h := (hs.sub_of_lt hr.bound v).unique (align hw hi rfl)
  exact .inr ⟨by linarith,.inl (align hr rfl (by linarith))⟩

lemma Point.short (h : Point y t u) (ht : VExact p t 0)
    (hw : VExact p (2:PadicAlgCl p) w) (hj : JExact (t-1) a d)
    (hc : 0 ≤ c) (h₀ : 2*c ≤ a) (hw' : c ≤ w)
    (h₁ : w+r ≤ c) (h₂ : w+r ≤ d) : JBound (u^3-1) c r := by
  have hz : VExact p (u^3) 0 := by simpa using h.vcubed ht
  rw [← h.power3] at hj
  refine shift_der hj hw hz ?_ hc h₁ h₂
  rcases sign_orders hw hj.val with ⟨_,hu,_⟩|⟨ha,hu|hu⟩
  · exact hu.bound.mono (by linarith)
  · exact hu.bound.mono (by linarith)
  have hv := (hu.bound.mono (show c ≤ a-w by linarith)).sub (hw.bound.mono hw')
  exact hv.congr (by ring)

lemma Point.active (h : Point y t u) (ht : VExact p t 0)
    (hw : VExact p (2:PadicAlgCl p) w) (hj : JExact (t-1) a (a-1))
    (ha : 2*w < a) (hw' : 0 ≤ w) (hw'' : w ≤ 1) :
    JBound (u^3-1) (a-w) (a-w-1) ∨ JBound ((-u)^3-1) (a-w) (a-w-1) := by
  have hz : VExact p (u^3) 0 := by simpa using h.vcubed ht
  rw [← h.power3] at hj
  rcases (sign_orders hw hj.val).resolve_left (fun e => (not_le.mpr ha) e.1) with ⟨_,hu|hu⟩
  · left
    exact shift_der hj hw hz hu.bound (by linarith) (by linarith) (by linarith)
  right
  rw [show (-u)^3 = -(u^3) by ring]
  have he : JExact ((-(u^3))^2-1) a (a-1) := by rw [neg_sq]; exact hj
  have hv := hu.neg.bound
  rw [show -(u^3+1) = -(u^3)-1 by ring] at hv
  exact shift_der he hw hz.neg hv (by linarith) (by linarith) (by linarith)

end Neighbours
end
