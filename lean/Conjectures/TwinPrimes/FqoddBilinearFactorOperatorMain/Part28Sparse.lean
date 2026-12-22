import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part27Rank
-- SPDX-License-Identifier: Apache-2.0

-- Sparse
namespace ShiftFactor.Box
open Finset Function
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators

variable {P : Type} {V : P → Type} {n m : ℕ} {A B G : Finset P} {f g : Env V → ℝ}

inductive Sparse (G : Finset P) (n : ℕ) : (Env V → ℝ) → Prop
| atom (E : Finset P) (a : Env V) (hd : Disjoint E G) (h : E.card ≤ n) :
    Sparse G n (flag E a)
| scale (c : ℝ) {f : Env V → ℝ} (hf : Sparse G n f) : Sparse G n (fun x => c*f x)
| add {f g : Env V → ℝ} (hf : Sparse G n f) (hg : Sparse G n g) : Sparse G n (fun x => f x+g x)
| const (c : ℝ) : Sparse G n (fun _ => c)

lemma Sparse.sum {I : Type} {S : Finset I} {F : I → Env V → ℝ}
    (hf : ∀ i ∈ S, Sparse G n (F i)) : Sparse G n (fun x => ∑ i ∈ S, F i x) := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty];exact .const 0
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact .add (hf i (mem_insert_self _ _)) (ih fun j hj => hf j (mem_insert_of_mem hj))

lemma Sparse.mono (hf : Sparse A n f) (hs : G ⊆ A) (hl : n ≤ m) : Sparse G m f := by
  induction hf with
  | atom E a hd h => exact .atom E a (hd.mono_right hs) (h.trans hl)
  | scale c _ ih => exact .scale c ih
  | add _ _ ih jh => exact .add ih jh
  | const c => exact .const c

variable [DecidableEq P]

lemma Sparse.reads (hf : Sparse G n f) [Fintype P] : Reads (univ \ G) f := by
  induction hf with
  | atom E a hd _ =>
    refine (reads_flag E a).mono ?_
    exact fun i hi => mem_sdiff.mpr ⟨mem_univ i,disjoint_left.mp hd hi⟩
  | scale c _ ih => exact fun _ _ h => congrArg (c*·) (ih h)
  | add _ _ ih jh => exact ih.add jh
  | const _ => exact fun _ _ _ => rfl

lemma Sparse.paste_free (hf : Sparse G n f) [Fintype P] (a x : Env V) : f (paste G a x) = f x :=
  hf.reads.paste sdiff_disjoint x a

lemma Sparse.paste (hf : Sparse B n f) (G : Finset P) (b : Env V) :
    Sparse G n (fun x => f (Box.paste G b x)) := by
  induction hf with
  | atom E a _ h =>
    simp only [flag_paste]
    exact .scale _ (.atom _ a sdiff_disjoint ((card_le_card sdiff_subset).trans h))
  | scale c _ ih => exact .scale c ih
  | add _ _ ih jh => exact .add ih jh
  | const c => exact .const c

lemma Sparse.mul_flag (hf : Sparse G n f) (a : Env V) (ha : Disjoint A G)
    (hl : A.card ≤ m) : Sparse G (m+n) (fun x => flag A a x*f x) := by
  induction hf with
  | atom B b hb h =>
    simp only [flag_mul]
    exact .scale _ (.atom _ _ (disjoint_union_left.mpr ⟨ha,hb⟩)
      ((card_union_le _ _).trans (Nat.add_le_add hl h)))
  | scale c _ ih => simp only [mul_left_comm _ c];exact .scale c ih
  | add _ _ ih jh => simp only [mul_add];exact .add ih jh
  | const c => simp only [mul_comm _ c];exact .scale c (.atom _ _ ha (by omega))

lemma Sparse.mul (hf : Sparse G n f) (hg : Sparse G m g) :
    Sparse G (n+m) (fun x => f x*g x) := by
  induction hf with
  | atom _ a hd h => exact hg.mul_flag a hd h
  | scale c _ ih => simp only [mul_assoc];exact .scale c ih
  | add _ _ ih jh => simp only [add_mul];exact .add ih jh
  | const c => exact .scale c (hg.mono (Subset.refl G) (by omega))

lemma Sparse.step (hf : Sparse B n f) (a b : Env V) (hl : (B \ G).card ≤ m) :
    Sparse G (m+n) (fun x => flag B b (Box.paste G a x)*f (Box.paste G a x)) := by
  simp only [flag_paste,mul_assoc]
  exact .scale _ ((hf.paste G a).mul_flag b sdiff_disjoint hl)

end
end ShiftFactor.Box

-- Expand
namespace ShiftFactor.Box
open Finset Function
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators

variable {P : Type} [DecidableEq P] [Fintype P] {V : P → Type} [∀ i, Fintype (V i)]
  [∀ i, Nonempty (V i)] {n : ℕ} {G : Finset P} {f : Env V → ℝ}

def layers (P : Type) [DecidableEq P] [Fintype P] (n : ℕ) :=
  univ.filter (fun E : Finset P => E.card ≤ n)

@[simp] lemma mem_layers {E : Finset P} : E ∈ layers P n ↔ E.card ≤ n := by simp [layers]

structure Expansion (G : Finset P) (n : ℕ) (f : Env V → ℝ) (U : Finset P → Env V → ℝ) :
    Prop where
  pure : ∀ E, Pure E (U E)
  free : ∀ E, ¬Disjoint E G → ∀ x, U E x=0
  sum : ∀ x, f x=∑ E ∈ layers P n, U E x

lemma Sparse.expand (hf : Sparse G n f) :
    ∃ U, Expansion G n f U := by
  induction hf with
  | atom E a hd hn =>
    let U (S : Finset P) (x : Env V) : ℝ :=
      if S ⊆ E then prob V (E \ S)*osc S a x else 0
    refine ⟨U,?_,?_,?_⟩
    · intro S
      by_cases h : S ⊆ E
      · simp only [U,ite_eq_left h]
        exact (osc_pure S a).scale _
      simp only [U,ite_eq_right h]
      exact Pure.zero _
    · intro S h x
      exact ite_eq_right fun hs => h (hd.mono_left hs)
    intro x
    have h : E.powerset ⊆ layers P n :=
      fun _ hs => mem_layers.mpr ((card_le_card (mem_powerset.mp hs)).trans hn)
    rw [osc_expand,←sum_subset h (f:=fun S => U S x)
      (fun S _ hs => ite_eq_right fun he => hs (mem_powerset.mpr he))]
    exact sum_congr rfl fun _ hs => (ite_eq_left (mem_powerset.mp hs)).symm
  | scale c _ ih =>
    obtain ⟨U,hu⟩ := ih
    exact ⟨fun E x => c*U E x,fun E => (hu.pure E).scale c,
      fun E h x => by rw [hu.free E h,mul_zero],fun x => by rw [hu.sum,mul_sum]⟩
  | add _ _ ih jh =>
    obtain ⟨U,hu⟩ := ih
    obtain ⟨W,hw⟩ := jh
    exact ⟨fun E x => U E x+W E x,fun E => (hu.pure E).add (hw.pure E),
      fun E h x => by rw [hu.free E h,hw.free E h,add_zero],
      fun x => by rw [hu.sum,hw.sum,sum_add_distrib]⟩
  | const c =>
    refine ⟨fun E _ => if E=∅ then c else 0,?_,?_,?_⟩
    · intro E
      by_cases h : E=∅
      · subst E;simp only [↓reduceIte];exact Pure.const _
      simp only [ite_eq_right h];exact Pure.zero _
    · intro E h _
      exact ite_eq_right fun he => h (by simp [he])
    intro x
    simp

variable {U : Finset P → Env V → ℝ}

lemma Expansion.energy (hu : Expansion G n f U) :
    𝔼 x, (f x)^2=∑ E ∈ layers P n, 𝔼 x, (U E x)^2 := by
  simp only [hu.sum,sq,sum_mul_sum,expect_sum_comm]
  refine sum_congr rfl fun E he => sum_eq_single_of_mem E he ?_
  exact fun F _ h => (hu.pure E).orthogonal (hu.pure F) h.symm

lemma Sparse.energy (hf : Sparse G n f) (a : Env V) :
    𝔼 x, flag G a x*(f x)^2=prob V G * 𝔼 x, (f x)^2 := by
  simp only [sq]
  exact flag_independent (hf.reads.mul hf.reads)
    (disjoint_union_right.mpr ⟨sdiff_disjoint.symm,sdiff_disjoint.symm⟩) a

end
end ShiftFactor.Box

-- Gates
namespace ShiftFactor.Box
open Finset Function
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators

variable {P : Type} [DecidableEq P] {V : P → Type} {A B E F : Finset P}
  {a b : Env V} {f g : Env V → ℝ}

def gates (A B : Finset P) (a b x : Env V) : ℝ := flag A a x*flag B b x

omit [DecidableEq P] in
lemma gates_comm (A B : Finset P) (a b x : Env V) :
    gates A B a b x=gates B A b a x := mul_comm _ _

omit [DecidableEq P] in
lemma gates_nonneg (A B : Finset P) (a b x : Env V) :
    0 ≤ gates A B a b x := mul_nonneg (flag_nonneg _ _ _) (flag_nonneg _ _ _)

lemma flag_union (A B : Finset P) (a x : Env V) : flag (A ∪ B) a x=flag A a x*flag B a x := by
  have h : Agree (A ∪ B) a x ↔ Agree A a x ∧ Agree B a x := by
    exact ⟨fun hh => ⟨hh.sub subset_union_left,hh.sub subset_union_right⟩,fun ⟨h1,h2⟩ i hi =>
      (mem_union.mp hi).elim (h1 i) (h2 i)⟩
  simp only [flag,h,ite_mul,one_mul,zero_mul,←ite_and]

lemma gate_split (A B : Finset P) (a b x : Env V) :
    gates A B a b x=flag (B ∩ A) b a * (flag A a x*flag (B \ A) b x) := by
  unfold gates
  by_cases h : Agree A a x
  · have hh := flag_paste B A b a x
    rw [paste_of h] at hh
    rw [hh,mul_left_comm]
  rw [flag_off h,zero_mul,zero_mul,mul_zero]

variable [Fintype P] [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]

def seen (D E : Finset P) (b x : Env V) : ℝ :=
  prob V (D \ E)*flag (D ∩ E) b x

omit [Fintype P] in
lemma seen_nonneg (D E : Finset P) (b x : Env V) : 0 ≤ seen D E b x :=
  mul_nonneg (prob_pos V _).le (flag_nonneg _ _ _)

lemma seen_expect (hf : Reads E f) (D : Finset P) (b : Env V) :
    𝔼 x, flag D b x*f x = 𝔼 x, seen D E b x*f x := by
  have h (x : Env V) : flag D b x=flag (D \ E) b x * flag (D ∩ E) b x := by
    rw [←flag_union,sdiff_union_inter]
  simp only [h,seen,mul_assoc,←mul_expect]
  exact flag_independent ((reads_flag _ b).mul hf)
    (disjoint_union_right.mpr ⟨sdiff_disjoint.mono_right inter_subset_right,sdiff_disjoint⟩) b

lemma gate_expect (hf : Reads E f) (hd : Disjoint E A) (a b : Env V) (B : Finset P) :
    𝔼 x, gates A B a b x*f x =
    flag (B ∩ A) b a * (prob V A * 𝔼 x, seen (B \ A) E b x*f x) := by
  simp only [gate_split,mul_assoc,←mul_expect]
  rw [flag_independent ((reads_flag _ b).mul hf)
    (disjoint_union_right.mpr ⟨sdiff_disjoint.symm,hd.symm⟩),seen_expect hf]

lemma gate_le (hf : Reads E f) (hd : Disjoint E A) (a b : Env V) (B : Finset P) :
    𝔼 x, gates A B a b x*(f x)^2 ≤ prob V A * 𝔼 x, seen (B \ A) E b x*(f x)^2 := by
  have h : Reads E (fun x => (f x)^2) := fun _ _ h => congrArg (·^2) (hf h)
  rw [gate_expect h hd]
  exact mul_le_of_le_one_left (mul_nonneg (prob_pos V _).le
    (expect_nonneg fun _ _ => mul_nonneg (seen_nonneg ..) (sq_nonneg _))) (flag_le_one ..)

lemma gate_constant (hf : Reads E f) (hd : Disjoint E A) (he : Disjoint E B) (a b : Env V) :
    𝔼 x, gates A B a b x*f x = (𝔼 x, gates A B a b x)*𝔼 x, f x := by
  simp only [gates,flag_mul,mul_assoc,←mul_expect,avg_flag]
  rw [flag_independent hf (disjoint_union_left.mpr ⟨hd.symm,he.symm⟩)]

lemma gate_avg (A B : Finset P) (a b : Env V) :
    𝔼 x, gates A B a b x=flag (B ∩ A) b a * (prob V A*prob V (B \ A)) := by
  simp only [gate_split,←mul_expect,flag_independent (reads_flag _ b) sdiff_disjoint.symm,avg_flag]

end
end ShiftFactor.Box

-- Match
namespace ShiftFactor.Box
open Finset Function
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators

variable {P : Type} [DecidableEq P] {A B E F : Finset P} {r : ℝ} {u : ℕ}

def matched (A B E F : Finset P) :=
  Disjoint E A ∧ Disjoint F B ∧ E \ B=F \ A

def price (r : ℝ) (D E : Finset P) := if Disjoint E D then r⁻¹ else r

lemma matched.flip (h : matched A B E F) : matched B A F E := ⟨h.2.1,h.1,h.2.2.symm⟩

lemma matched.count (hc : (A \ B).card ≤ u) (E : Finset P) (S : Finset (Finset P)) :
    (S.filter (matched A B E)).card ≤ 2^u := by
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0<2) hc)
  rw [←card_powerset]
  apply card_le_card_of_injOn (fun F => F ∩ A)
  · intro F h
    have hh := (mem_filter.mp h).2
    refine mem_powerset.mpr fun i hi => ?_
    obtain ⟨hf,ha⟩ := mem_inter.mp hi
    exact mem_sdiff.mpr ⟨ha,disjoint_left.mp hh.2.1 hf⟩
  intro F h T h' he
  have hf := (mem_filter.mp h).2
  have ht := (mem_filter.mp h').2
  exact (sdiff_union_inter F A).symm.trans
    ((congrArg₂ (· ∪ ·) (hf.2.2.symm.trans ht.2.2) he).trans (sdiff_union_inter T A))

lemma price_pos (hr : 0<r) (D E : Finset P) : 0 < price r D E := by
  unfold price
  split <;> positivity

lemma matched.price (h : matched A B E F) (hne : E ≠ F) (hr : 1≤r) :
    1 ≤ Box.price r (B \ A) E * Box.price r (A \ B) F := by
  have hn : 0<r := lt_of_lt_of_le zero_lt_one hr
  have ha (E F A B : Finset P) (ha : matched A B E F) (hd : Disjoint E (B \ A)) :
      E \ B = E := by
    apply sdiff_eq_self_of_disjoint
    exact disjoint_left.mpr fun _ hi hb => disjoint_left.mp hd hi
      (mem_sdiff.mpr ⟨hb,disjoint_left.mp ha.1 hi⟩)
  unfold Box.price
  split
  · rename_i he
    split
    · rename_i hf
      exact (hne ((ha _ _ _ _ h he).symm.trans (h.2.2.trans (ha _ _ _ _ h.flip hf)))).elim
    exact (inv_mul_cancel₀ hn.ne').ge
  split
  · exact (mul_inv_cancel₀ hn.ne').ge
  exact one_le_mul_of_one_le_of_one_le hr hr

lemma weighted_double {u v : ℝ} (hu : 0<u) (h : 1≤u*v) (a b : ℝ) :
    2*|a*b| ≤ u*a^2+v*b^2 := by
  apply le_of_mul_le_mul_left _ hu
  rw [abs_mul]
  have he : (0:ℝ) ≤ (u*v-1)*b^2 := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _)
  nlinarith only [he,sq_nonneg (u*|a|-|b|),congrArg (u^2*·) (sq_abs a),sq_abs b]

variable [Fintype P] {V : P → Type} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
  {n : ℕ} {U W : Finset P → Env V → ℝ} {f g : Env V → ℝ}

def cross (A B : Finset P) (a b : Env V) (f g : Env V → ℝ) :=
  𝔼 x, gates A B a b x*(f x*g x)

omit [∀ i, Nonempty (V i)] in
lemma cross_comm (A B : Finset P) (a b : Env V) (f g : Env V → ℝ) :
    cross A B a b f g=cross B A b a g f := by
  unfold cross
  exact expect_congr rfl fun x _ => by rw [gates_comm,mul_comm (f x)]

lemma survive (hu : Expansion A n f U) (hw : Expansion B n g W) (a b : Env V)
    (hh : cross A B a b (U E) (W F) ≠ 0) : Disjoint E A ∧ E \ B ⊆ F \ A := by
  have hd : Disjoint E A := by
    by_contra he
    exact hh (by simp [cross,hu.free E he])
  have hs : E ⊆ A ∪ B ∪ F := by
    by_contra he
    apply hh
    refine Eq.trans ?_ ((hu.pure E).vanish (((reads_flag A a).mul
      (reads_flag B b)).mul (hw.pure F).reads) he)
    unfold cross gates
    exact expect_congr rfl fun x _ => mul_left_comm _ _ _
  refine ⟨hd,?_⟩
  intro i hi
  obtain ⟨he,hb⟩ := mem_sdiff.mp hi
  have ha := disjoint_left.mp hd he
  exact mem_sdiff.mpr ⟨(mem_union.mp (hs he)).resolve_left fun ht =>
    hb ((mem_union.mp ht).resolve_left ha),ha⟩

lemma cross_matched (hu : Expansion A n f U) (hw : Expansion B n g W) (a b : Env V)
    (hh : cross A B a b (U E) (W F) ≠ 0) : matched A B E F := by
  have hl := survive hu hw a b hh
  rw [cross_comm] at hh
  have hr := survive hw hu b a hh
  exact ⟨hl.1,hr.1,Subset.antisymm hl.2 hr.2⟩

lemma cross_same (hu : Expansion A n f U) (hw : Expansion B n g W) (a b : Env V) (E : Finset P) :
    cross A B a b (U E) (W E) = (𝔼 x, gates A B a b x)*𝔼 x, U E x*W E x := by
  by_cases he : Disjoint E A
  · by_cases ht : Disjoint E B
    · exact gate_constant (f:=fun x => U E x * W E x)
        (fun _ _ h => congrArg₂ _ ((hu.pure E).reads h) ((hw.pure E).reads h)) he ht a b
    simp [cross,hw.free E ht]
  simp [cross,hu.free E he]

end
end ShiftFactor.Box

-- Charge
namespace ShiftFactor.Box
open Finset Function
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators

variable {P : Type} [DecidableEq P] [Fintype P] {V : P → Type}
  [∀ i, Fintype (V i)] {A B E F : Finset P} {r : ℝ} {u n : ℕ}
  {U W : Finset P → Env V → ℝ} {f g : Env V → ℝ}

def deviation (A B : Finset P) (a b : Env V) (f g : Env V → ℝ) :=
  cross A B a b f g-(𝔼 x, gates A B a b x)*𝔼 x, f x*g x

def toll (r : ℝ) (A B E : Finset P) (b : Env V) (f : Env V → ℝ) :=
  price r (B \ A) E * (prob V A * 𝔼 x, seen (B \ A) E b x*(f x)^2)

def cost (r : ℝ) (A B E F : Finset P) (b : Env V) (f : Env V → ℝ) :=
  if matched A B E F then toll r A B E b f else 0

lemma dev_expand (hu : Expansion A n f U) (hw : Expansion B n g W) (a b : Env V) :
    deviation A B a b f g =
      ∑ E ∈ layers P n, ∑ F ∈ layers P n, deviation A B a b (U E) (W F) := by
  unfold deviation cross
  simp only [hu.sum,hw.sum,sum_mul_sum]
  simp only [mul_sum,expect_sum_comm,sum_sub_distrib]

variable [∀ i, Nonempty (V i)]

lemma toll_nonneg (hr : 0<r) (A B E : Finset P) (b : Env V) (f : Env V → ℝ) :
    0 ≤ toll r A B E b f :=
  mul_nonneg (price_pos hr _ _).le (mul_nonneg (prob_pos V _).le
    (expect_nonneg fun _ _ => mul_nonneg (seen_nonneg ..) (sq_nonneg _)))

lemma cost_nonneg (hr : 0<r) (A B E F : Finset P) (b : Env V) (f : Env V → ℝ) :
    0 ≤ cost r A B E F b f := by
  unfold cost
  split
  · exact toll_nonneg hr _ _ _ _ _
  exact le_rfl

lemma cost_sum (hr : 0<r) (hc : (A \ B).card ≤ u) (E : Finset P) (S : Finset (Finset P))
    (b : Env V) (f : Env V → ℝ) :
    ∑ F ∈ S, cost r A B E F b f ≤ (2:ℝ)^u * toll r A B E b f := by
  unfold cost
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast matched.count hc E S) (toll_nonneg hr ..)

lemma dev_bound (hr : 1≤r) (hu : Expansion A n f U) (hw : Expansion B n g W) (a b : Env V)
    (E F : Finset P) :
    2*|deviation A B a b (U E) (W F)| ≤
      cost r A B E F b (U E)+cost r B A F E a (W F) := by
  have hp : 0<r := lt_of_lt_of_le zero_lt_one hr
  have hn := add_nonneg (cost_nonneg hp A B E F b (U E)) (cost_nonneg hp B A F E a (W F))
  unfold deviation
  by_cases he : E=F
  · subst F
    rwa [cross_same hu hw,sub_self,abs_zero,mul_zero]
  rw [(hu.pure E).orthogonal (hw.pure F) he,mul_zero,sub_zero]
  by_cases hc : cross A B a b (U E) (W F) = 0
  · rwa [hc,abs_zero,mul_zero]
  have hm := cross_matched hu hw a b hc
  rw [cost,cost,ite_eq_left hm,ite_eq_left hm.flip]
  have hs := hm.price he hr
  have hl := price_pos hp (B \ A) E
  have ht := price_pos hp (A \ B) F
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (gate_le (hu.pure E).reads hm.1 a b B) hl.le)
    (mul_le_mul_of_nonneg_left (gate_le (hw.pure F).reads hm.2.1 b a A) ht.le))
  unfold cross
  refine (mul_le_mul_of_nonneg_left (abs_expect_le _ _) (by norm_num : (0:ℝ)≤2)).trans ?_
  rw [mul_expect,mul_expect,mul_expect,←expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  have hx := gates_nonneg A B a b x
  rw [gates_comm B,abs_mul,abs_of_nonneg hx,mul_left_comm (2:ℝ),mul_left_comm (price ..),
    mul_left_comm (price r (A \ B) F),←mul_add]
  exact mul_le_mul_of_nonneg_left (weighted_double hl hs _ _) hx

end
end ShiftFactor.Box

-- Board
namespace ShiftFactor.Box
open Finset Function
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators

structure Board (I : Type) {P : Type} (V : P → Type) where
  S : Finset I
  G : I → Finset P
  label : I → Env V
  M : I → I → ℝ

variable {P I : Type} [DecidableEq P] [Fintype P] {V : P → Type}
  [∀ i, Fintype (V i)] {A B : Finset P} {r R : ℝ} {u n : ℕ}
  {U W : Finset P → Env V → ℝ} {f g : Env V → ℝ}

namespace Board

def work (d : Board I V) (v : I → Env V → ℝ) :=
  ∑ i ∈ d.S, prob V (d.G i) * 𝔼 x, (v i x)^2

def light (d : Board I V) (r : ℝ) (E : Finset P) (i j : I) (x : Env V) :=
  |d.M i j| * (price r (d.G j \ d.G i) E * seen (d.G j \ d.G i) E (d.label j) x)

def RowOk (d : Board I V) (n : ℕ) (r R : ℝ) :=
  ∀ i ∈ d.S, ∀ E : Finset P, E.card ≤ n → Disjoint E (d.G i) → ∀ x,
    (∑ j ∈ d.S, d.light r E i j x) ≤ R

def neighbors (d : Board I V) (u : ℕ) :=
  ∀ i ∈ d.S, ∀ j ∈ d.S, d.M i j ≠ 0 → (d.G i \ d.G j).card ≤ u

def symm (d : Board I V) := ∀ i ∈ d.S, ∀ j ∈ d.S, d.M i j=d.M j i

def bill (d : Board I V) (r : ℝ) (n : ℕ) (i j : I) (U : Finset P → Env V → ℝ) :=
  ∑ E ∈ layers P n, |d.M i j| *toll r (d.G i) (d.G j) E (d.label j) (U E)

def loss (d : Board I V) (i j : I) (f g : Env V → ℝ) :=
  d.M i j * deviation (d.G i) (d.G j) (d.label i) (d.label j) f g

variable [∀ i, Nonempty (V i)] {d : Board I V} {i j : I}

lemma pair_cost (hr : 1≤r) (ha : (A \ B).card ≤ u) (hb : (B \ A).card ≤ u)
    (hu : Expansion A n f U) (hw : Expansion B n g W) (a b : Env V) :
    2*|deviation A B a b f g| ≤
    (2:ℝ)^u*((∑ E ∈ layers P n, toll r A B E b (U E))+
      ∑ F ∈ layers P n, toll r B A F a (W F)) := by
  have hp := lt_of_lt_of_le zero_lt_one hr
  rw [dev_expand hu hw]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ)≤2)).trans ?_
  have h (E : Finset P) :
      2*|∑ F ∈ layers P n, deviation A B a b (U E) (W F)| ≤
        ∑ F ∈ layers P n, (cost r A B E F b (U E)+cost r B A F E a (W F)) := by
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ)≤2)).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun F _ => dev_bound hr hu hw a b E F
  rw [mul_sum]
  refine (sum_le_sum fun E _ => h E).trans ?_
  simp only [sum_add_distrib,mul_add,mul_sum]
  refine add_le_add (sum_le_sum fun E _ => cost_sum hp ha E _ _ _) ?_
  rw [sum_comm]
  exact sum_le_sum fun F _ => cost_sum hp hb F _ _ _

lemma edge_cost (hr : 1≤r) (hd : d.symm) (hn : d.neighbors u) (hi : i ∈ d.S) (hj : j ∈ d.S)
    (hu : Expansion (d.G i) n f U) (hw : Expansion (d.G j) n g W) :
    2*|d.loss i j f g| ≤ (2:ℝ)^u*(d.bill r n i j U + d.bill r n j i W) := by
  unfold loss bill
  rw [←hd i hi j hj]
  by_cases he : d.M i j=0
  · simp [he]
  rw [abs_mul,mul_left_comm,←mul_sum,←mul_sum,←mul_add,mul_left_comm ((2:ℝ)^u)]
  exact mul_le_mul_of_nonneg_left (pair_cost hr (hn i hi j hj he) (hn j hj i hi
    (by rwa [←hd i hi j hj])) hu hw _ _) (abs_nonneg _)

end Board

end
end ShiftFactor.Box

-- Row
namespace ShiftFactor.Box.Board
open Finset
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {P I : Type} [DecidableEq P] [Fintype P] {V : P → Type}
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] {r R C : ℝ} {u n : ℕ}
  {d : Board I V} {i j : I} {E : Finset P} {U W : I → Finset P → Env V → ℝ}
  {f g : I → Env V → ℝ}

omit [∀ i, Nonempty (V i)] in
lemma toll_sum (d : Board I V) (r : ℝ) (i : I) (E : Finset P) (w : Env V → ℝ) :
    ∑ j ∈ d.S, |d.M i j| * toll r (d.G i) (d.G j) E (d.label j) w =
    prob V (d.G i) * 𝔼 x, (∑ j ∈ d.S, d.light r E i j x)*(w x)^2 := by
  simp only [toll,light,sum_mul,expect_sum_comm,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_assoc,←mul_expect]
  ring

lemma RowOk.sum_bound (hr : d.RowOk n r R) (hi : i ∈ d.S)
    (hu : Expansion (d.G i) n (f i) (U i)) (he : E ∈ layers P n) :
    ∑ j ∈ d.S, |d.M i j| * toll r (d.G i) (d.G j) E (d.label j) (U i E) ≤
    R*(prob V (d.G i) * 𝔼 x, (U i E x)^2) := by
  rw [toll_sum,mul_left_comm R,mul_expect _ _ R]
  refine mul_le_mul_of_nonneg_left (expect_le_expect fun x _ => ?_) (prob_pos V _).le
  by_cases hd : Disjoint E (d.G i)
  · exact mul_le_mul_of_nonneg_right (hr i hi E (mem_layers.mp he) hd x) (sq_nonneg _)
  simp [hu.free E hd]

lemma RowOk.bill_bound (hr : d.RowOk n r R)
    (hu : ∀ i, Expansion (d.G i) n (f i) (U i)) :
    ∑ i ∈ d.S, ∑ j ∈ d.S, d.bill r n i j (U i) ≤ R*d.work f := by
  unfold work bill
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [sum_comm,(hu i).energy,mul_sum,mul_sum]
  exact sum_le_sum fun _ he => hr.sum_bound hi (hu i) he

lemma loss_bound (hr : 1≤r) (hd : d.symm) (hn : d.neighbors u) (hc : d.RowOk n r R)
    (hf : ∀ i, Sparse (d.G i) n (f i)) (hg : ∀ i, Sparse (d.G i) n (g i)) :
    2*|∑ i ∈ d.S, ∑ j ∈ d.S, d.loss i j (f i) (g j)| ≤
    (2:ℝ)^u*R*(d.work f+d.work g) := by
  choose U hu using fun i => (hf i).expand
  choose W hw using fun i => (hg i).expand
  have h (i : I) (hi : i ∈ d.S) :
      2*|∑ j ∈ d.S, d.loss i j (f i) (g j)| ≤
      (2:ℝ)^u*((∑ j ∈ d.S, d.bill r n i j (U i))+
        ∑ j ∈ d.S, d.bill r n j i (W j)) := by
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ)≤2)).trans ?_
    rw [mul_sum,←sum_add_distrib,mul_sum]
    exact sum_le_sum fun _ hj => edge_cost hr hd hn hi hj (hu _) (hw _)
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ)≤2)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum h).trans ?_
  rw [←mul_sum,sum_add_distrib,mul_assoc ((2:ℝ)^u),mul_add R]
  refine mul_le_mul_of_nonneg_left (add_le_add (hc.bill_bound hu) ?_) (by positivity)
  rw [sum_comm]
  exact hc.bill_bound hw

end
end ShiftFactor.Box.Board

-- Static
namespace ShiftFactor.Box.Board
open Finset
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {P I : Type} [DecidableEq P] [Fintype P] {V : P → Type}
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] {r R C : ℝ} {u n : ℕ}
  {d : Board I V} {i j : I} {E : Finset P} {U W : I → Finset P → Env V → ℝ}
  {f g : I → Env V → ℝ}

def weight (d : Board I V) (v : I → ℝ) := ∑ i ∈ d.S, prob V (d.G i) * (v i)^2

def common (d : Board I V) (i j : I) :=
  𝔼 x, gates (d.G i) (d.G j) (d.label i) (d.label j) x

def scalar (d : Board I V) (v w : I → ℝ) :=
  ∑ i ∈ d.S, ∑ j ∈ d.S, d.M i j*(d.common i j*(v i*w j))

def Static (d : Board I V) (C : ℝ) :=
  ∀ v w, 2*|d.scalar v w| ≤ C*(d.weight v+d.weight w)

def form (d : Board I V) (f g : I → Env V → ℝ) :=
  ∑ i ∈ d.S, ∑ j ∈ d.S, d.M i j *
    cross (d.G i) (d.G j) (d.label i) (d.label j) (f i) (g j)

def Controlled (d : Board I V) (n : ℕ) (C : ℝ) :=
  ∀ f g : I → Env V → ℝ, (∀ i, Sparse (d.G i) n (f i)) → (∀ i, Sparse (d.G i) n (g i)) →
    2*|d.form f g| ≤ C*(d.work f+d.work g)

omit [∀ i, Nonempty (V i)] in
lemma scalar_identity (d : Board I V) (f g : I → Env V → ℝ) :
    d.form f g=(𝔼 x, d.scalar (fun i => f i x) (fun i => g i x))+
      ∑ i ∈ d.S, ∑ j ∈ d.S, d.loss i j (f i) (g j) := by
  unfold form scalar common loss deviation
  simp only [expect_sum_comm,←mul_expect,←sum_add_distrib]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

omit [∀ i, Nonempty (V i)] in
lemma Static.expectation (hc : d.Static C) (f g : I → Env V → ℝ) :
    2*|𝔼 x, d.scalar (fun i => f i x) (fun i => g i x)| ≤ C*(d.work f+d.work g) := by
  refine (mul_le_mul_of_nonneg_left (abs_expect_le _ _) (by norm_num : (0:ℝ)≤2)).trans ?_
  rw [mul_expect]
  refine (expect_le_expect fun x _ => hc (fun i => f i x) (fun i => g i x)).trans_eq ?_
  unfold work weight
  simp only [←mul_expect,expect_sum_comm,expect_add_distrib]

omit [∀ i, Nonempty (V i)] in
lemma work_nonneg (d : Board I V) (f : I → Env V → ℝ) : 0≤d.work f :=
  sum_nonneg fun _ _ => mul_nonneg
    (prod_nonneg fun _ _ => by unfold chance; positivity)
    (expect_nonneg fun _ _ => sq_nonneg _)

theorem control {B : ℝ} (hr : 1≤r) (hd : d.symm) (hn : d.neighbors u)
    (hc : d.RowOk n r R) (hs : d.Static C) (hb : C+2^u*R ≤ B) : d.Controlled n B := by
  intro f g hf hg
  rw [scalar_identity]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num : (0:ℝ)≤2)).trans ?_
  rw [mul_add]
  refine (add_le_add (hs.expectation f g) (loss_bound hr hd hn hc hf hg)).trans ?_
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right hb (add_nonneg (d.work_nonneg _) (d.work_nonneg _))

end
end ShiftFactor.Box.Board

-- Advance
namespace ShiftFactor.Box.Board
open Finset
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {P I : Type} [DecidableEq P] [Fintype P] {V : P → Type}
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] {r R C : ℝ} {u n : ℕ}
  {d : Board I V} {i j : I} {E : Finset P} {U W : I → Finset P → Env V → ℝ}
  {f g : I → Env V → ℝ}

def feed (d : Board I V) (f : I → Env V → ℝ) (i : I) (x : Env V) :=
  ∑ j ∈ d.S, d.M i j*(flag (d.G j) (d.label j) x*f j x)

def move (d : Board I V) (f : I → Env V → ℝ) (i : I) (x : Env V) :=
  if i ∈ d.S then d.feed f i (paste (d.G i) (d.label i) x) else 0

omit [∀ i, Nonempty (V i)] [∀ i, Fintype (V i)] [Fintype P] in
lemma move_on {x : Env V} (hi : i ∈ d.S) (hx : Agree (d.G i) (d.label i) x) :
    d.move f i x=d.feed f i x := by rw [move,ite_eq_left hi,paste_of hx]

omit [∀ i, Nonempty (V i)] [∀ i, Fintype (V i)] [Fintype P] in
lemma move_sparse (hs : d.symm) (hn : d.neighbors u) (hf : ∀ i, Sparse (d.G i) n (f i))
    (i : I) : Sparse (d.G i) (u+n) (d.move f i) := by
  unfold move
  by_cases hi : i ∈ d.S
  · simp only [ite_eq_left hi,feed]
    apply Sparse.sum
    intro j hj
    by_cases he : d.M i j=0
    · simp only [he,zero_mul];exact .const 0
    exact .scale _ ((hf j).step _ _ (hn j hj i hi (by rwa [←hs i hi j hj])))
  simp only [ite_eq_right hi]
  exact .const 0

omit [∀ i, Nonempty (V i)] in
lemma form_feed (d : Board I V) (f g : I → Env V → ℝ) :
    d.form f g=∑ i ∈ d.S, 𝔼 x, flag (d.G i) (d.label i) x*(f i x*d.feed g i x) := by
  unfold form feed cross gates
  simp only [mul_sum,expect_sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [mul_expect]
  exact expect_congr rfl fun _ _ => by ring

lemma form_move {m : ℕ} (h : ∀ i, Sparse (d.G i) m (d.move f i)) (B : ℝ) :
    d.form (d.move f) (fun i x => B*f i x)=B*d.work (d.move f) := by
  rw [form_feed,work,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [←(h i).energy (d.label i),mul_expect]
  refine expect_congr rfl fun x _ => ?_
  by_cases hx : Agree (d.G i) (d.label i) x
  · rw [move_on hi hx]
    have hh : d.feed (fun j x => B*f j x) i x=B*d.feed f i x := by
      rw [feed,feed,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [hh];ring
  rw [flag_off hx,zero_mul,zero_mul,mul_zero]

omit [∀ i, Nonempty (V i)] in
lemma work_scale (d : Board I V) (B : ℝ) (f : I → Env V → ℝ) :
    d.work (fun i x => B*f i x)=B^2*d.work f := by
  simp only [work,mul_pow,←mul_expect,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma Controlled.step {m : ℕ} (hc : d.Controlled n C) (hp : 0<C)
    (hf : ∀ i, Sparse (d.G i) m (f i)) (hs : d.symm) (hn : d.neighbors u) (he : u+m ≤ n) :
    d.work (d.move f) ≤ C^2*d.work f := by
  have h := move_sparse hs hn hf
  have hh := hc _ _ (fun i => (h i).mono (Subset.refl _) he)
    (fun i => Sparse.scale C ((hf i).mono (Subset.refl _) (show m ≤ n by omega)))
  rw [form_move h,work_scale,abs_of_nonneg (mul_nonneg hp.le (d.work_nonneg _)),
    mul_left_comm (2:ℝ)] at hh
  linarith only [le_of_mul_le_mul_left hh hp]

end
end ShiftFactor.Box.Board

-- Walk
namespace ShiftFactor.Box.Board
open Finset
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {P I : Type} [DecidableEq P] [Fintype P] {V : P → Type}
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] {r R C : ℝ} {u n : ℕ}
  {d : Board I V} {i j : I} {E : Finset P} {U W : I → Finset P → Env V → ℝ}
  {f g : I → Env V → ℝ}

def walk (d : Board I V) (i : I) : ℕ → I → Env V → ℝ
| 0 => fun j _ => if j=i then 1 else 0
| t+1 => d.move (d.walk i t)

def column (d : Board I V) (i : I) (t : ℕ) (x : Env V) :=
  ∑ j ∈ d.S, flag (d.G j) (d.label j) x*(d.walk i t j x)^2

omit [∀ i, Nonempty (V i)] [∀ i, Fintype (V i)] [Fintype P] in
lemma column_nonneg (d : Board I V) (i : I) (t : ℕ) (x : Env V) : 0 ≤ d.column i t x :=
  sum_nonneg fun _ _ => mul_nonneg (flag_nonneg ..) (sq_nonneg _)

omit [∀ i, Nonempty (V i)] [∀ i, Fintype (V i)] [Fintype P] in
lemma walk_sparse (hs : d.symm) (hn : d.neighbors u) (i : I) (t : ℕ) (j : I) :
    Sparse (d.G j) (u*t) (d.walk i t j) := by
  induction t generalizing j with
  | zero => rw [walk];exact .const _
  | succ t ih =>
    rw [walk,Nat.mul_succ,add_comm]
    exact move_sparse hs hn ih j

omit [∀ i, Nonempty (V i)] [∀ i, Fintype (V i)] [Fintype P] in
lemma column_sparse {m : ℕ} (hs : d.symm) (hn : d.neighbors u)
    (hc : ∀ j ∈ d.S, (d.G j).card ≤ m) (i : I) (t : ℕ) :
    Sparse ∅ (m+(u*t+u*t)) (d.column i t) := by
  unfold column
  apply Sparse.sum
  intro j hj
  have h := (walk_sparse hs hn i t j).mono (empty_subset _) (le_refl _)
  simp only [sq]
  exact (h.mul h).mul_flag _ (disjoint_empty_right _) (hc j hj)

lemma column_expect (hs : d.symm) (hn : d.neighbors u) (i : I) (t : ℕ) :
    𝔼 x, d.column i t x=d.work (d.walk i t) := by
  unfold column work
  rw [expect_sum_comm]
  exact sum_congr rfl fun j _ => (walk_sparse hs hn i t j).energy _

lemma seed_bound (d : Board I V) (i : I) :
    d.work (d.walk i 0) ≤ prob V (d.G i) := by
  by_cases hi : i ∈ d.S
  · rw [work,walk,sum_eq_single_of_mem i hi]
    · simp
    intro j _ h
    simp [h]
  have hz : d.work (d.walk i 0)=0 := by
    unfold work
    refine sum_eq_zero fun j hj => ?_
    have he : j ≠ i := fun h => hi (h ▸ hj)
    simp [walk,he]
  rw [hz]
  exact (prob_pos V _).le

theorem Controlled.column {t : ℕ} (hc : d.Controlled n C) (hp : 0<C)
    (hs : d.symm) (hn : d.neighbors u) (he : u*t ≤ n) (i : I) :
    𝔼 x, d.column i t x ≤ (C^2)^t*prob V (d.G i) := by
  rw [column_expect hs hn]
  induction t with
  | zero => rw [pow_zero,one_mul];exact d.seed_bound i
  | succ t ih =>
    rw [Nat.mul_succ] at he
    rw [walk,pow_succ',mul_assoc]
    exact (hc.step hp (walk_sparse hs hn i t) hs hn (by omega)).trans
      (mul_le_mul_of_nonneg_left (ih (by omega)) (sq_nonneg C))

end
end ShiftFactor.Box.Board
