import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.TupleLaws
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-
Adapted from the proof by Matija Bucić, BabaiDiameter/Support.lean.
https://github.com/mbucic4/polynomial-diameter-palomar/tree/9834e442632fb44b1041533d8567e115e70bf31a
Apache License 2.0, distributed in the repository LICENSE.
https://www.apache.org/licenses/LICENSE-2.0
Mathematics by Matija Bucić, Fankang He and Filip Kučerák,
https://hexagonmath.org/2612.04299v2 (CC BY 4.0).

Modified for this contribution. Ported to Mathlib 4.36, with reorganized
modules, revised declarations and proofs, and condensed documentation.
-/
namespace BabaiDiameter

section

open LayerNorm
namespace Ten
noncomputable section

def threshold (L : ℝ) := Real.exp (-1000 * L^2)

end
end Ten

end

section

namespace Ten
open Finset LowDegree Law

theorem overlap {X : Type*} [Fintype X] [Nonempty X] (a b : X → ℝ)
    (ha : ∀ z, 0 ≤ a z) (hb : ∀ z, 0 ≤ b z)
    (hea : ∑ z, |a z - (Fintype.card X : ℝ)⁻¹| ≤ 1/8)
    (heb : ∑ z, |b z - (Fintype.card X : ℝ)⁻¹| ≤ 1/8) :
    1 / (2 * (Fintype.card X : ℝ)) ≤ ∑ z, a z * b z := by
  let c := (Fintype.card X : ℝ)⁻¹
  let d (z : X) := min (a z) (b z)
  have hn : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmass : 3/4 ≤ ∑ z, d z := calc
    _ ≤ ∑ z, (c - |a z - c| - |b z - c|) := by
      unfold c
      rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ hn.ne']
      linarith only [hea,heb]
    _ ≤ _ := by
      refine sum_le_sum fun z _ => le_min ?_ ?_
      · linarith only [neg_le_abs (a z - c), abs_nonneg (b z - c)]
      · linarith only [neg_le_abs (b z - c), abs_nonneg (a z - c)]
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ : X => (1 : ℝ)) d
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at hcs
  have hprod : (∑ z, d z ^ 2) ≤ ∑ z, a z * b z := by
    refine sum_le_sum fun z _ => ?_
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _)
      (le_min (ha z) (hb z)) (ha z)
  rw [div_le_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ (by norm_num) hmass 2, hcs,
    mul_le_mul_of_nonneg_left hprod hn.le]

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

theorem image_nonneg (p : Prob V) (x y : Tuple V k) : 0 ≤ p.imageMass x y := by
  refine sum_nonneg fun g _ => ?_
  split
  · exact p.nonneg _
  · exact le_rfl

theorem image_indicator (p : Prob V) (x y : Tuple V k) :
    p.imageMass x y = p.E (fun g => if onTuple k g x = y then (1 : ℝ) else 0) := by
  simp only [Prob.imageMass, Prob.E, mul_ite, mul_one, mul_zero]

theorem reverse_image (p : Prob V) (x y : Tuple V k) :
    p.reverse.imageMass x y = p.imageMass y x := by
  apply Fintype.sum_equiv (Equiv.inv _)
  intro g
  change (if onTuple k g x = y then p.w g⁻¹ else 0) =
    (if onTuple k g⁻¹ y = x then p.w g⁻¹ else 0)
  have he : onTuple k g x = y ↔ onTuple k g⁻¹ y = x := by
    constructor
    · intro h
      rw [← h, ← onTuple_mul, inv_mul_cancel, onTuple_one]
    · intro h
      rw [← h, ← onTuple_mul, mul_inv_cancel, onTuple_one]
  simp only [he]

theorem collision (p : Prob V) (x y : Tuple V k) :
    (p.thenP p.reverse).imageMass x y = ∑ z, p.imageMass x z * p.imageMass y z := by
  have h (z : Tuple V k) :
      p.reverse.E (fun g => if onTuple k g z = y then (1 : ℝ) else 0) = p.imageMass y z :=
    (image_indicator p.reverse z y).symm.trans (reverse_image p z y)
  rw [image_indicator, Prob.E_thenP]
  simp only [onTuple_mul, h]
  exact p.E_image x (p.imageMass y)

theorem mixing {S : Finset (Equiv.Perm V)} {k R : ℕ} {p : Prob V}
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hp : p.Supported S R) (he : p.Err k (1/8)) :
    ∃ u : Prob V, u.Supported S (2*R) ∧ ∀ x y : Tuple V k,
      1 / (2 * (Fintype.card (Tuple V k) : ℝ)) ≤ u.imageMass x y := by
  refine ⟨p.thenP p.reverse, ?_, ?_⟩
  · rw [two_mul]
    exact hp.thenP (hp.reverse hs)
  · intro x y
    let : Nonempty (Tuple V k) := ⟨x⟩
    rw [collision]
    have herr := (Prob.err_iff p k _).mp he
    exact overlap _ _ (image_nonneg p x) (image_nonneg p y) (herr x) (herr y)

end Ten

end

section

namespace Ten
open Finset LowDegree WordBall BoundaryDecay StepBridge Law Law.Prob
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {W U F k q D m : ℕ} {σ : Prob V} {b : ℝ}

def Good (w : Prob V) (k : ℕ) (b : ℝ) : Prop :=
  ∀ i < k, ∃ a : Tuple V i → ℝ, (∀ x, 0 ≤ a x) ∧ av a ≤ b / k ∧ Envelope w i a

theorem budget (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hF : ∀ g ∈ ball S (2*W), g ≠ 1 → (fixed g).card ≤ F)
    (hk : k ≤ m) (hm : (m:ℝ) ≤ 49/100 * (Fintype.card V:ℝ))
    (hd : 2 ≤ D) (hD : D ≤ Fintype.card V)
    (hinv : ∀ g, σ.w g⁻¹ = σ.w g) (hmix : Accuracy.Accurate D σ.w)
    (hnum : ∀ i < k, ∃ p δ r : ℝ, 0 < δ ∧ 0 ≤ r ∧
      singleRate S W m i F + δ ≤ r^2 ∧
      (max (2*Real.exp (-10*D)) (LayerNorm.beta m i (D-2)))^2 *
        ((F:ℝ)+(Fintype.card V:ℝ)^((1:ℝ)+m-exponent S W)) ≤ p*δ^2 ∧
      (k:ℝ)*((q:ℝ)*p + r^q*Real.sqrt (Fintype.card V)) ≤ b) :
    Good (chunk S W σ q) k b := by
  have hhalf : 2*m ≤ Fintype.card V := by
    have h : 2*(m:ℝ) ≤ Fintype.card V := by linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]
    exact_mod_cast h
  intro i hi
  obtain ⟨p,δ,r,hδ,hr,hrate,hnum',hfinal⟩ := hnum i hi
  obtain ⟨a,ha,hav,hpoint⟩ := one_point_envelope hs hF (hi.le.trans hk)
    (by omega : m ≤ Fintype.card V) (by omega) hd hD σ hinv hmix p δ r hδ hr hrate hnum' q
  refine ⟨a,ha,hav.trans ?_,hpoint⟩
  rw [le_div_iff₀ (show (0:ℝ) < k by exact_mod_cast Nat.zero_lt_of_lt hi),mul_comm]
  exact hfinal

theorem length_bound (hσ : σ.Supported S U) (W q : ℕ) :
    (chunk S W σ q).Supported S (q*(W+U)) := by
  induction q with
  | zero =>
    intro g hg
    have he : g = 1 := by by_contra h; simp [chunk,ident,h] at hg
    rw [he]
    exact one_mem _ _
  | succ q ih =>
    rw [chunk,show (q+1)*(W+U) = U+W+q*(W+U) by ring]
    exact (hσ.thenP (onBall_support S W)).thenP ih

theorem small_radius {L : ℝ} (hL : 100000000 ≤ L) (hk : (k:ℝ) ≤ 5*L^4)
    (hq : q = ⌈100*L⌉₊) (W U : ℕ) :
    ((2*(k*(q*(W+U))) : ℕ) : ℝ) ≤ 1010 * ((W:ℝ)+U) * L^5 := by
  have h : 0 ≤ L := by linarith
  have hc : (q:ℝ) ≤ 101*L := by
    rw [hq]
    exact (Nat.ceil_lt_add_one (show 0 ≤ 100*L by positivity)).le.trans (by linarith)
  push_cast
  calc
    _ ≤ 2*(5*L^4*(101*L*((W:ℝ)+U))) := by gcongr
    _ = _ := by ring

end
end Ten

end

section

open Finset LowDegree Law Law.Prob StepBridge TupleSplit
namespace Ten
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {w : Prob V} {i k R : ℕ} {e b : ℝ} {a : Tuple V i → ℝ}

def meanTV (w : Prob V) (i : ℕ) := av (fun y : Tuple V i => Ten.dist w y)

lemma av_mono {A : Type*} [Fintype A] {f g : A → ℝ} (h : ∀ x, f x ≤ g x) :
    av f ≤ av g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => h x) (by positivity)

lemma av_add {A : Type*} [Fintype A] (f g : A → ℝ) :
    av (fun x => f x + g x) = av f + av g := by
  rw [av,sum_add_distrib,mul_add]
  rfl

theorem Single.transfer (hw : Single w i a) (hi : i < Fintype.card V)
    (ha : ∀ y, 0 ≤ a y) (B : (Tuple V (i+1) → ℝ) → ℝ) (hB : Monotone B)
    (hpre : ∀ g, unitTest g → B (fun y => g (left y)) ≤ av g + e)
    {f : Tuple V (i+1) → ℝ} (hf : unitTest f) :
    B (fun y => evalRow w y f) ≤ av f + (e + av a) := by
  let g := fun x => min (evalRow w x (bar f) + a x) 1
  have hg : unitTest g := fun x => ⟨le_min
    (add_nonneg (unit_eval w (unit_bar hi hf) x).1 (ha x)) zero_le_one,min_le_right _ _⟩
  have h1 (y : Tuple V (i+1)) : evalRow w y f ≤ g (left y) := by
    refine le_min ?_ (unit_eval w hf y).2
    linarith only [(abs_le.mp (hw f hf y)).2]
  have h2 : av g ≤ av (fun x => evalRow w x (bar f) + a x) :=
    av_mono fun _ => min_le_left _ _
  rw [av_add,av_eval,av_bar] at h2
  exact (hB h1).trans ((hpre g hg).trans (by linarith only [h2]))

theorem Single.independent (hw : Single w i a) (hi : i < Fintype.card V)
    (ha : ∀ y, 0 ≤ a y) (p : Prob V) (y : Tuple V (i+1)) :
    Ten.dist (p.thenP w) y ≤ Ten.dist p (left y) + av a := by
  apply dist_le
  intro f hf
  rw [eval_then]
  refine hw.transfer hi ha (evalRow p y) ?_ ?_ hf
  · intro g h hgh
    exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hgh _) (p.nonneg u)
  · intro g hg
    exact eval_le p (left y) hg

lemma total_le (k : ℕ) (hb : 0 ≤ b) : (k:ℝ) * (b / k) ≤ b := by
  by_cases hk : k = 0
  · simpa [hk] using hb
  · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk)]

theorem Good.every (hw : Good w k b) (hk : k ≤ Fintype.card V) (hb : 0 ≤ b)
    (hR : w.Supported S R) :
    ∃ p : Prob V, p.Supported S (k*R) ∧ ∀ y : Tuple V k, Ten.dist p y ≤ b := by
  have aux (j : ℕ) (hj : j ≤ k) :
      ∃ p : Prob V, p.Supported S (j*R) ∧ ∀ y : Tuple V j, Ten.dist p y ≤ (j:ℝ)*(b/k) := by
    induction j with
    | zero =>
      refine ⟨ident V,?_,fun y => by rw [dist_zero,Nat.cast_zero,zero_mul]⟩
      intro g hg
      have he : g = 1 := by by_contra h; simp [ident,h] at hg
      rw [he]
      exact WordBall.one_mem _ _
    | succ j ih =>
      obtain ⟨p,hp,hp'⟩ := ih (by omega)
      obtain ⟨a,ha,havg,henv⟩ := hw j hj
      have hi : j < Fintype.card V := by omega
      rw [Nat.succ_mul]
      refine ⟨p.thenP w,hp.thenP hR,fun y => ?_⟩
      refine ((single hi henv).independent hi ha p y).trans ?_
      rw [Nat.cast_succ,add_mul,one_mul]
      exact add_le_add (hp' _) havg
  obtain ⟨p,hp,hp'⟩ := aux k le_rfl
  exact ⟨p,hp,fun y => (hp' y).trans (total_le k hb)⟩

end
end Ten

end

section

open Finset LowDegree Law Law.Prob BoundaryDecay StepBridge Ten

namespace WordBall
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {W U D : ℕ} {σ : Prob V}

lemma two_le (n : ℕ) (hL : 100000000 ≤ Real.log (n:ℝ)) : 2 ≤ n := by
  by_contra! h
  have h1 : (n:ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
  linarith only [hL,Real.log_nonpos (Nat.cast_nonneg n) h1]

theorem lemma_ten_one (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hT : 100000 * Real.log (Fintype.card V) ≤ exponent S W)
    (hT' : exponent S W ≤ 5 * Real.log (Fintype.card V)^4)
    (hD : D = ⌊(1-eta) * exponent S W⌋₊)
    {F : ℝ} (hF : Real.log (Fintype.card V)^20 ≤ F)
    (hF' : F ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000))
    (hfix : ∀ g ∈ ball S (2*W), g ≠ 1 → ((fixed g).card:ℝ) ≤ F)
    (hσ : σ.Supported S U) (hinv : ∀ g, σ.w g⁻¹ = σ.w g)
    (hmix : Accuracy.Accurate D σ.w) :
    let m := ⌊exponent S W-1⌋₊
    let k := m - ⌈10000 * Real.log F⌉₊
    ∃ (R : ℕ) (u : Prob V), (R:ℝ) ≤ 1010 * ((W:ℝ)+U) * Real.log (Fintype.card V)^5 ∧
      u.Supported S R ∧ ∀ x y : Tuple V k,
        1 / (2 * (Fintype.card (Tuple V k):ℝ)) ≤ u.imageMass x y := by
  intro m k
  have hn := two_le _ hL
  have ht : 2 ≤ exponent S W := by linarith only [hL,hT]
  obtain ⟨hm,hhalf,hmt,htn⟩ := sizes hs h hn ht m rfl
  have hcap : ∀ g ∈ ball S (2*W), g ≠ 1 → (fixed g).card ≤ ⌊F⌋₊ :=
    fun g hg he => Nat.le_floor (hfix g hg he)
  have hmF := le_fixed_cap hs hcap hn hm hmt
  have hd : 2 ≤ D := by
    rw [hD]
    apply Nat.le_floor
    norm_num [eta]
    linarith only [hT,hL]
  have hd' : D ≤ Fintype.card V := by
    rw [hD]
    refine Nat.cast_le (α:=ℝ) |>.mp ((Nat.floor_le ?_).trans ?_)
    · norm_num [eta]
      linarith only [ht]
    · unfold eta
      linarith only [htn,ht]
  have hkm : k ≤ m := Nat.sub_le _ _
  let q := ⌈100 * Real.log (Fintype.card V)⌉₊
  have hg : Good (chunk S W σ q) k (1/16) := by
    refine budget hs hcap hkm hhalf hd hd' hinv hmix ?_
    intro i hi
    exact small_nums hn hL hT hT' hF hF' rfl hD rfl rfl hd hhalf hmF hi
  obtain ⟨p,hp,herr⟩ := hg.every (hkm.trans hm) (by norm_num) (length_bound hσ W q)
  have he : p.Err k (1/8) := by
    rw [err_iff]
    intro x
    have hrow := herr x
    unfold Ten.dist imageMass at hrow
    linarith only [hrow]
  obtain ⟨u,hu,hmix'⟩ := Ten.mixing hs hp he
  have hk : (k:ℝ) ≤ 5 * Real.log (Fintype.card V)^4 :=
    (Nat.cast_le.mpr hkm).trans (hmt.le.trans hT')
  exact ⟨_,u,small_radius (q:=q) hL hk rfl W U,hu,hmix'⟩

end
end WordBall

end

section

open Finset LowDegree WordBall Law Law.Prob BabaiDiameter.Complement
namespace Eleven
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {j s U : ℕ} {p : Prob V}

lemma suffix_card (x : Tuple V j) (s : ℕ) :
    Fintype.card (Tuple ↥(outside x) s) = (Fintype.card V-j).descFactorial s := by
  rw [label_card,Complement.card]

lemma full_card (V : Type*) [Fintype V] (j s : ℕ) :
    Fintype.card (Tuple V (j+s)) =
      Fintype.card (Tuple V j) * (Fintype.card V-j).descFactorial s := by
  rw [label_card,label_card,Nat.mul_comm]
  simpa only [Nat.add_sub_cancel_left] using
    (Nat.descFactorial_mul_descFactorial (n:=Fintype.card V) (Nat.le_add_right j s)).symm

def imagesOf (S : Finset (Equiv.Perm V)) (U : ℕ) (x : Tuple V j) :=
  (ball S U).image (fun g => onTuple j g x)

lemma many_images (hp : p.Supported S U) (x : Tuple V j) (hd : Ten.dist p x < 1/2) :
    Fintype.card (Tuple V j) < 2 * (imagesOf S U x).card := by
  let A := imagesOf S U x
  let f (y : Tuple V j) := if y ∈ A then (1:ℝ) else 0
  have he : Ten.evalRow p x f = 1 := by
    rw [Ten.evalRow,E,← p.total]
    refine sum_congr rfl fun g _ => ?_
    by_cases hg : p.w g = 0
    · simp [hg]
    · have hA : onTuple j g x ∈ A := mem_image.mpr ⟨g,hp g hg,rfl⟩
      simp [f,hA]
  have hu : Ten.av f = (A.card:ℝ) / Fintype.card (Tuple V j) := by
    simp only [Ten.av,f,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
      nsmul_eq_mul,mul_one,div_eq_inv_mul]
  have ht := Ten.eval_le p x (f:=f) (by intro y; unfold f; split <;> norm_num)
  rw [he,hu] at ht
  have ha : 0 < (Fintype.card (Tuple V j):ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have h : (1:ℝ)/2 < (A.card:ℝ) / Fintype.card (Tuple V j) := by linarith only [hd,ht]
  rw [lt_div_iff₀ ha] at h
  have h' : (Fintype.card (Tuple V j):ℝ) < 2*A.card := by linarith only [h]
  exact_mod_cast h'

end
end Eleven

end

section

namespace Eleven
open LowDegree Finset Law Law.Prob BabaiDiameter.Complement InvariantEntries TupleSplit

variable {V : Type*} [Fintype V] [DecidableEq V] {j s : ℕ}

def complete (x : Tuple V j) (z : Tuple ↥(outside x) s) : Tuple V (j+s) :=
  TupleSplit.join x (lift x z)
    ⟨(lift x z).injective,fun a => mem_outside.mp (z a).property⟩

lemma left_complete (x : Tuple V j) (z : Tuple ↥(outside x) s) :
    left (complete x z) = x := left_join _ _ _

lemma right_complete (x : Tuple V j) (z : Tuple ↥(outside x) s) :
    right (complete x z) = (lift x z : Fin s → V) := right_join _ _ _

lemma lift_injective (x : Tuple V j) :
    Function.Injective (lift (s := s) x) := by
  intro z t h
  apply Function.Embedding.ext
  intro a
  exact Subtype.ext (congrArg (fun u : Tuple V s => u a) h)

omit [Fintype V] [DecidableEq V] in
lemma split_ext {u v : Tuple V (j+s)}
    (hl : left u = left v) (hr : right u = right v) : u = v := by
  apply Function.Embedding.ext
  intro i
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
  cases a with
  | inl b => exact congrArg (fun x : Tuple V j => x b) hl
  | inr b => exact congrFun hr b

theorem move_outside (x y : Tuple V j) (h : Equiv.Perm V)
    (hh : onTuple j h x = y) (v : Tuple ↥(outside x) s) :
    ∃ t : Tuple ↥(outside y) s, lift y t = onTuple s h (lift x v) := by
  subst y
  have ho (a : Fin s) : h (v a).val ∈ outside (onTuple j h x) := by
    apply mem_outside.mpr
    intro b he
    exact mem_outside.mp (v a).property b (h.injective he)
  refine ⟨⟨fun a => ⟨h (v a).val,ho a⟩,?_⟩,rfl⟩
  intro a b he
  exact v.injective (Subtype.ext (h.injective (congrArg Subtype.val he)))

lemma move_complete (x y : Tuple V j) (z : Tuple ↥(outside x) s)
    (v : Tuple ↥(outside y) s) (g : Equiv.Perm V) :
    onTuple (j+s) g (complete x z) = complete y v ↔
      onTuple j g x = y ∧ onTuple s g (lift x z) = lift y v := by
  constructor
  · intro he
    have hl := congrArg (left (i := j) (r := s)) he
    have hr := congrArg (right (i := j) (r := s)) he
    rw [left_act,left_complete,left_complete] at hl
    rw [right_act,right_complete,right_complete] at hr
    exact ⟨hl,Function.Embedding.ext (congrFun hr)⟩
  · rintro ⟨hl,hr⟩
    apply split_ext
    · rw [left_act,left_complete,left_complete,hl]
    · rw [right_act,right_complete,right_complete]
      exact congrArg (fun t : Tuple V s => (t : Fin s → V)) hr

theorem mass_complete (p : Prob V) (x y : Tuple V j) (z : Tuple ↥(outside x) s)
    (v : Tuple ↥(outside y) s) :
    p.imageMass (complete x z) (complete y v) =
      ∑ g, if onTuple j g x = y ∧ onTuple s g (lift x z) = lift y v then p.w g else 0 := by
  simp only [imageMass, move_complete]

theorem marginal (p : Prob V) (x y : Tuple V j) (z : Tuple ↥(outside x) s) :
    (∑ v : Tuple ↥(outside y) s, p.imageMass (complete x z) (complete y v)) =
      p.imageMass x y := by
  simp only [mass_complete]
  rw [sum_comm,imageMass]
  apply sum_congr rfl
  intro g _
  by_cases hg : onTuple j g x = y
  · obtain ⟨t,ht⟩ := move_outside x y g hg z
    rw [ite_eq_left hg, sum_eq_single t]
    · exact ite_eq_left ⟨hg,ht.symm⟩
    · intro v _ hvt
      exact ite_eq_right (fun h => hvt (lift_injective y (h.2.symm.trans ht.symm)))
    · simp
  · simp [hg]

end Eleven

end

section

open Finset LowDegree Law Law.Prob WordBall BabaiDiameter.Complement
namespace Eleven
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {j s : ℕ} {ε : ℝ}

abbrev Rest (x : Tuple V j) (s : ℕ) := Tuple ↥(outside x) s

def count (V : Type*) [Fintype V] (j : ℕ) : ℝ := Fintype.card (Tuple V j)
def width (V : Type*) [Fintype V] (j s : ℕ) : ℝ := (Fintype.card V-j).descFactorial s

omit [DecidableEq V] in
lemma width_pos (hs : j+s ≤ Fintype.card V) : 0 < width V j s := by
  unfold width
  rw [Nat.cast_pos,Nat.descFactorial_pos]
  omega

lemma full_size (V : Type*) [Fintype V] (j s : ℕ) :
    (Fintype.card (Tuple V (j+s)) : ℝ) = count V j * width V j s := by
  rw [full_card,Nat.cast_mul]
  rfl

lemma rest_size (x : Tuple V j) (s : ℕ) :
    (Fintype.card (Rest x s) : ℝ) = width V j s := by
  rw [suffix_card]
  rfl

lemma rest_exists (x : Tuple V j) (hs : j+s ≤ Fintype.card V) :
    Nonempty (Rest x s) := by
  apply Fintype.card_pos_iff.mp
  rw [suffix_card,Nat.descFactorial_pos]
  omega

def cost (p : Prob V) (s : ℕ) (x y : Tuple V j) : ℝ :=
  ∑ z : Rest x s, ∑ v : Rest y s,
    |p.imageMass (complete x z) (complete y v) - (count V j * width V j s)⁻¹|

lemma mass_error (p : Prob V) (x y : Tuple V j) (z : Rest x s)
    {γ : ℝ} (hb : 0 < width V j s)
    (hentry : ∀ v : Rest y s, |count V j * width V j s *
      p.imageMass (complete x z) (complete y v) - 1| ≤ γ) :
    |count V j * p.imageMass x y - 1| ≤ γ := by
  have ha := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=univ) fun v _ => hentry v)
  rw [sum_sub_distrib,← mul_sum,marginal,sum_const,sum_const,card_univ,nsmul_eq_mul,
    nsmul_eq_mul,rest_size,mul_one,mul_comm (count V j),mul_assoc,← mul_sub_one,abs_mul,
    abs_of_pos hb] at ha
  exact (mul_le_mul_iff_right₀ hb).mp ha

end
end Eleven

end

section

namespace Eleven
open Finset LowDegree Law Law.Prob

variable {V : Type*} [Fintype V] [DecidableEq V] {i k : ℕ}

theorem relative_mono {p : Prob V} {δ : ℝ} (hi : i ≤ k) (hk : k ≤ Fintype.card V)
    (h : ∀ x y : Tuple V k, |(Fintype.card (Tuple V k):ℝ)*p.imageMass x y - 1| ≤ δ) :
    ∀ x y : Tuple V i, |(Fintype.card (Tuple V i):ℝ)*p.imageMass x y - 1| ≤ δ := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hi
  intro x y
  obtain ⟨z⟩ := rest_exists x hk
  apply mass_error p x y z (width_pos hk)
  intro v
  rw [← full_size]
  exact h (complete x z) (complete y v)

end Eleven

end

section

open Finset LowDegree Law Law.Prob Eleven BabaiDiameter.Complement InvariantEntries
namespace WordBall

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {U j k r : ℕ} {p : Prob V}

def StabilizerMixing (S : Finset (Equiv.Perm V)) (U j r : ℕ) : Prop :=
  ∃ x : Tuple V j, Fintype.card (Tuple V j) < 2 * (imagesOf S U x).card ∧
    ∃ u : Prob V, u.Supported S (2*U) ∧ (∀ g, u.w g ≠ 0 → ∀ t, g (x t) = x t) ∧
      ∃ w : Prob ↥(outside x),
        (∀ h, w.w h ≠ 0 → ∃ g : Equiv.Perm V, u.w g ≠ 0 ∧
          ∀ a : ↥(outside x), (h a).val = g a.val) ∧
        ∀ s ≤ 2*r, ∀ z v : Tuple ↥(outside x) s,
          w.imageMass z v = u.imageMass (lift x z) (lift x v) ∧
          |(Fintype.card (Tuple ↥(outside x) s):ℝ) * w.imageMass z v - 1| ≤
            ((Fintype.card V-j:ℕ):ℝ)^(-5:ℝ) ∧
          1 / (2 * (Fintype.card (Tuple ↥(outside x) s):ℝ)) ≤ w.imageMass z v

end WordBall

end

end BabaiDiameter

namespace BabaiDiameter

section

open Finset
namespace Twelve
noncomputable section

variable {X : Type*} [Fintype X]

def cls (E : Setoid X) (x : X) : Finset X := by
  classical
  exact univ.filter (fun y => E.r x y)

lemma mem_cls (E : Setoid X) (x y : X) : y ∈ cls E x ↔ E.r x y := by
  simp [cls]

def weight (E : Setoid X) (x : X) : ℝ := ((cls E x).card:ℝ)⁻¹

def kernel (E : Setoid X) (x y : X) : ℝ := by
  classical
  exact if E.r x y then weight E x else 0

def blocks (E : Setoid X) : ℝ := ∑ x, weight E x

def orbits (L : List (Equiv.Perm X)) : Setoid X where
  r x y := ∀ P : X → Prop, (∀ g ∈ L, ∀ z, P z ↔ P (g z)) → (P x ↔ P y)
  iseqv := ⟨fun _ _ _ => Iff.rfl,fun h P hP => (h P hP).symm,
    fun h k P hP => (h P hP).trans (k P hP)⟩

omit [Fintype X] in
lemma gen_rel {L : List (Equiv.Perm X)} {g : Equiv.Perm X} (hg : g ∈ L) (x : X) :
    (orbits L).r x (g x) := fun _ hP => hP _ hg x

end
end Twelve

end

section

open Finset
namespace Twelve
noncomputable section
variable {X : Type*} [Fintype X]

def mix (E : Setoid X) (g : Equiv.Perm X) (x y : X) : ℝ :=
  ∑ z, kernel E x z * kernel E (g z) (g y)

end
end Twelve

end

section

open Finset Law Law.Prob LowDegree
namespace Twelve
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

def score (K : X → X → ℝ) (g : Equiv.Perm X) : ℝ :=
  ∑ x, ∑ y, K x y * K (g x) (g y)

def orderedPair (x y : X) (h : x ≠ y) : Tuple X 2 where
  toFun i := if i = 0 then x else y
  inj' := by
    intro i j he
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · exact hi.trans hj.symm
    · exact (h (by simpa only [hi, hj, ↓reduceIte] using he)).elim
    · exact (h (by simpa only [hi, hj, ↓reduceIte] using he.symm)).elim
    · omega

end
end Twelve

end

section

namespace Twelve
noncomputable section

def powerAt (i : ℕ) := min ((3/2 : ℝ)^i / 10000) 1

lemma log_two_bounds : 1/2 ≤ Real.log 2 ∧ Real.log 2 ≤ 5/6 := by
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
  rw [Real.log_inv] at hl
  have hu := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4/3)
  have hv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3/2)
  have he : Real.log (4/3) + Real.log (3/2) = Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  exact ⟨by linarith only [hl], by linarith only [hu,hv,he]⟩

lemma complement (n j : ℕ) (hn : 2 ≤ n) (hL : 100000000 ≤ Real.log n)
    (hu : (j : ℝ) ≤ (n : ℝ)^((999 : ℝ)/1000)+1) :
    let N := n-j
    2 ≤ N ∧ (n : ℝ)^((999 : ℝ)/1000) < (N : ℝ) ∧
      (n : ℝ)/2 ≤ (N : ℝ)-1 ∧ Real.log n - 1/1000 ≤ Real.log N := by
  intro N
  have hn' : 0 < (n : ℝ) := by positivity
  have hbig : 100000000 ≤ (n : ℝ) := by
    have h := Real.add_one_le_exp (Real.log n)
    rw [Real.exp_log hn'] at h
    linarith only [hL,h]
  have hF : 100000 * (n : ℝ)^((999 : ℝ)/1000) ≤ n := by
    rw [Real.rpow_def_of_pos hn']
    calc
      _ ≤ Real.exp (Real.log n / 1000) * Real.exp (Real.log n * (999/1000)) :=
        mul_le_mul_of_nonneg_right
          (by linarith only [hL,Real.add_one_le_exp (Real.log n / 1000)]) (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_add,show Real.log n / 1000 + Real.log n * (999/1000) = Real.log n
          by ring,Real.exp_log hn']
  have hj : 10000 * (j : ℝ) ≤ n := by linarith only [hbig,hF,hu]
  have hjn : j ≤ n := by
    have hh : (j : ℝ) ≤ n := by linarith only [hj,hbig]
    exact_mod_cast hh
  have he : (N : ℝ) = n - (j : ℝ) := Nat.cast_sub hjn
  have hN : (2 : ℝ) ≤ N := by linarith only [he,hbig,hj]
  have hp : 0 < (N : ℝ) := by linarith only [hN]
  refine ⟨by exact_mod_cast hN, by linarith only [he,hbig,hj,hF],
    by linarith only [he,hbig,hj],?_⟩
  have hr : (n : ℝ)/N ≤ 1 + 1/1000 := by
    rw [div_le_iff₀ hp]
    linarith only [he,hbig,hj]
  have hl := Real.log_le_sub_one_of_pos (div_pos hn' hp)
  rw [Real.log_div hn'.ne' hp.ne'] at hl
  linarith only [hr,hl]

lemma index_size (j : ℕ) (L : ℝ) (hL : 100000000 ≤ L) (hl : L ≤ j) :
    let t := ⌊L/2000⌋₊
    1000*t ≤ j ∧ 1 ≤ t ∧ (4*(t+1) : ℝ) ≤ L^12 ∧
      L/10000 + 3 ≤ (t : ℝ)*Real.log 2 ∧
      2*((t : ℝ)*Real.log 2) + L * (999/1000) ≤ L - L/10000 - 3 := by
  intro t
  have ht : (t : ℝ) ≤ L/2000 := Nat.floor_le (by linarith only [hL])
  have ht' : L/2000 < (t : ℝ)+1 := Nat.lt_floor_add_one _
  have hlow := mul_le_mul_of_nonneg_left log_two_bounds.1 (Nat.cast_nonneg t)
  have hupp := mul_le_mul_of_nonneg_left log_two_bounds.2 (Nat.cast_nonneg t)
  have hp : L ≤ L^12 := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ L by linarith only [hL])
      (show (1 : ℕ) ≤ 12 by decide)
  refine ⟨?_,?_,by linarith only [ht,hL,hp],
    by linarith only [hlow,ht',hL],by linarith only [hupp,ht,hL]⟩
  · have h : 1000*(t : ℝ) ≤ j := by linarith only [ht,hL,hl]
    exact_mod_cast h
  · have h : (1 : ℝ) ≤ t := by linarith only [ht',hL]
    exact_mod_cast h

theorem sizes (n j : ℕ) (hn : 2 ≤ n) (hL : 100000000 ≤ Real.log n)
    (hl : Real.log n ≤ (j : ℝ)) (hu : (j : ℝ) ≤ (n : ℝ)^((999 : ℝ)/1000)+1) :
    let L := Real.log n
    let N := n-j
    let t := ⌊L/2000⌋₊
    let M : ℕ := 2^t
    let F := (n : ℝ)^((999 : ℝ)/1000)
    2*t ≤ j ∧ 1 ≤ t ∧ 2 ≤ N ∧ F < (N : ℝ) ∧ 1000000 ≤ Real.log N ∧
      (4*(t+1) : ℝ) ≤ L^12 ∧
      (N : ℝ)/M + (M : ℝ)^2*F ≤ 1 + ((N : ℝ)-1)*(N : ℝ)^(-(1 : ℝ)/10000) := by
  intro L N t M F
  obtain ⟨hN,hF,hhalf,hlog⟩ := complement n j hn hL hu
  obtain ⟨hj,ht,ht',hlo,hhi⟩ := index_size j L hL hl
  change 1000*t ≤ j at hj
  refine ⟨by omega, ht, hN, hF, by linarith only [hlog,hL], ht', ?_⟩
  have hn' : 0 < (n : ℝ) := by positivity
  have hN' : 0 < (N : ℝ) := by exact_mod_cast (show 0 < n-j by omega)
  have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hM : (M : ℝ) = Real.exp ((t : ℝ)*Real.log 2) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
    unfold M
    push_cast
    rfl
  let E := Real.exp (L - L/10000 - 3)
  have he : Real.exp L = n := Real.exp_log hn'
  have h₁ : (N : ℝ)/M ≤ E := by
    rw [hM]
    refine (div_le_div_of_nonneg_right hNn (Real.exp_pos _).le).trans ?_
    rw [← he, ← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by linarith only [hlo])
  have h₂ : (M : ℝ)^2*F ≤ E := by
    have hf : F = Real.exp (L * (999/1000)) := Real.rpow_def_of_pos hn' _
    rw [hM,hf,sq,← Real.exp_add,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hhi])
  have h₃ : 4*E ≤ (n : ℝ) * Real.exp (-L/10000) := calc
    _ ≤ Real.exp 3 * E := mul_le_mul_of_nonneg_right
      (by linarith only [Real.add_one_le_exp 3]) (Real.exp_pos _).le
    _ = _ := by
      unfold E
      rw [← he,← Real.exp_add,← Real.exp_add]; congr 1; ring
  have h₄ : Real.exp (-L/10000) ≤ (N : ℝ)^(-(1 : ℝ)/10000) := by
    rw [Real.rpow_def_of_pos hN',Real.exp_le_exp]
    unfold L
    linarith only [Real.log_le_log hN' hNn]
  refine (add_le_add h₁ h₂).trans (le_trans ?_ (le_add_of_nonneg_left zero_le_one))
  refine le_trans ?_ (mul_le_mul hhalf h₄ (Real.exp_pos _).le
    (by linarith only [hhalf,hn']))
  linarith only [h₃]

lemma factorial_log (j d : ℕ) (hj : 100000000 ≤ j) (hd : 2*(j/3) ≤ d) :
    (j : ℝ) * Real.log j ≤ 8 * Real.log d.factorial := by
  let u := j/3
  have hu : 4 ≤ u := by unfold u; omega
  have hju : j ≤ 4*u := by unfold u; omega
  have hud : 2*u ≤ d := hd
  have hu' : (4 : ℝ) ≤ u := by exact_mod_cast hu
  have hju' : (j : ℝ) ≤ 4*u := by exact_mod_cast hju
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hjsq : (j : ℝ) ≤ (u : ℝ)^2 := by nlinarith only [hu',hju']
  have hl := Real.log_le_log (by linarith only [hj'] : 0 < (j : ℝ)) hjsq
  rw [Real.log_pow] at hl
  push_cast at hl
  have hpow : u^u ≤ d.factorial := calc
    _ ≤ (d+1-u)^u := Nat.pow_le_pow_left (by omega) _
    _ ≤ d.descFactorial u := Nat.pow_sub_le_descFactorial d u
    _ ≤ (d-u).factorial * d.descFactorial u :=
      Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ = _ := Nat.factorial_mul_descFactorial (by omega)
  have hlog : Real.log ((u : ℝ)^u) ≤ Real.log d.factorial :=
    Real.log_le_log (by positivity) (by exact_mod_cast hpow)
  rw [Real.log_pow] at hlog
  have hh := mul_le_mul hju' hl (Real.log_nonneg hj') (by positivity)
  linarith only [hh,hlog]

lemma log_j (j : ℕ) (hj : 100000000 ≤ j) : 16 ≤ Real.log j := by
  have hj' : (100000000 : ℝ) ≤ j := by exact_mod_cast hj
  apply (Real.le_log_iff_exp_le (by positivity : 0 < (j : ℝ))).mpr
  calc
    _ = (Real.exp 1)^16 := by rw [Real.exp_one_pow]; norm_num
    _ ≤ (3 : ℝ)^16 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 16
    _ ≤ _ := by linarith only [hj']

theorem conclusion (n j C B : ℕ) (hn : 2 ≤ n) (hL : 100000000 ≤ Real.log n)
    (hl : Real.log n ≤ (j : ℝ)) (hu : (j : ℝ) ≤ (n : ℝ)^((999 : ℝ)/1000)+1)
    (hC : 1 ≤ C) (hc : (j - 2*⌊Real.log n/2000⌋₊).factorial ≤ n*C^25)
    (hB : n.descFactorial j * C ≤ 2*B) :
    (j : ℝ)*Real.log n + (1/1000 : ℝ)*j*Real.log j ≤ Real.log B := by
  obtain ⟨hN,_,_,hlog⟩ := complement n j hn hL hu
  have ht := (index_size j _ hL hl).1
  let d := j - 2*⌊Real.log n/2000⌋₊
  have hd : 2*(j/3) ≤ d := by unfold d; omega
  have hj : 100000000 ≤ j := by
    have hh : (100000000 : ℝ) ≤ j := hL.trans hl
    exact_mod_cast hh
  have hfac := factorial_log j d hj hd
  have hdesc : 0 < n.descFactorial j := Nat.descFactorial_pos.mpr (by omega)
  have hB' : 0 < B := by
    have hh := (Nat.mul_pos hdesc (show 0 < C from hC)).trans_le hB
    omega
  have hfact : Real.log d.factorial ≤ Real.log ((n : ℝ) * (C : ℝ)^25) := by
    have hp := Nat.factorial_pos d
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show d.factorial ≤ n*C^25 from hc)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hfact
  push_cast at hfact
  have hcnt : Real.log ((n.descFactorial j : ℝ) * C) ≤ Real.log (2 * (B : ℝ)) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hB)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num)
    (by positivity)] at hcnt
  have hfall : (j : ℝ) * (Real.log n - 1/1000) ≤ Real.log (n.descFactorial j) := by
    have hprev : (n-j)^j ≤ n.descFactorial j :=
      (Nat.pow_le_pow_left (show n-j ≤ n+1-j by omega) _).trans
        (Nat.pow_sub_le_descFactorial n j)
    have hh : Real.log (((n-j : ℕ) : ℝ)^j) ≤ Real.log (n.descFactorial j) := by
      have hp : 0 < n-j := by omega
      exact Real.log_le_log (by positivity) (by exact_mod_cast hprev)
    rw [Real.log_pow] at hh
    exact (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg j)).trans hh
  have hlarge := mul_le_mul_of_nonneg_left (log_j j hj) (Nat.cast_nonneg j)
  linarith only [hfac,hfact,hcnt,hfall,hlarge,hl,hL,log_two_bounds.2]

end
end Twelve

end

section

open Finset Law LowDegree
namespace Twelve
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

def PairMix (p : Prob X) : Prop :=
  ∀ x y : Tuple X 2, |(Fintype.card (Tuple X 2) : ℝ)*p.imageMass x y - 1| ≤
        (Fintype.card X : ℝ)^(-2 : ℝ)

def ratio (L : List (Equiv.Perm X)) : ℝ :=
  (blocks (orbits L) - 1) / ((Fintype.card X:ℝ) - 1)

end
end Twelve

end

section

namespace Twelve

section
variable (t d : ℕ) [NeZero t]

def generator (b : Bool) : Equiv.Perm ((Fin t × Bool) ⊕ Fin d) :=
  let cycle : Equiv.Perm (Fin t × Bool) := {
    toFun := fun p => (p.1 + 1, if p.1 = 0 ∧ b = true then !p.2 else p.2)
    invFun := fun p => (p.1 - 1, if p.1 - 1 = 0 ∧ b = true then !p.2 else p.2)
    left_inv := by
      rintro ⟨i,c⟩
      by_cases h : i = 0 ∧ b = true <;> simp [h]
    right_inv := by
      rintro ⟨i,c⟩
      refine Prod.ext (sub_add_cancel _ _) ?_
      by_cases h : i - 1 = 0 ∧ b = true <;> simp [h]
  }
  Equiv.sumCongr cycle (Equiv.refl _)

lemma generator_inl (b c : Bool) (i : Fin t) :
    generator t d b (.inl (i,c)) =
      .inl (i+1, if i = 0 ∧ b = true then !c else c) := rfl

def readBit : ((Fin t × Bool) ⊕ Fin d) → Bool
  | .inl p => p.2
  | .inr _ => false

def run (l : List Bool) : Equiv.Perm ((Fin t × Bool) ⊕ Fin d) :=
  (l.reverse.map (generator t d)).prod

lemma run_cons (b : Bool) (l : List Bool) :
    run t d (b :: l) = run t d l * generator t d b := by
  simp [run, List.prod_append]

lemma tail_preserves (l : List Bool) (i : Fin t) (c : Bool)
    (hl : i.val + l.length + 1 ≤ t) :
    readBit t d (run t d l (.inl (i+1,c))) = c := by
  induction l generalizing i with
  | nil => rfl
  | cons b l ih =>
    rw [List.length_cons] at hl
    have hv : (i+1).val = i.val + 1 :=
      Fin.val_add_one_of_lt' (i := i) (by omega)
    have hn : i+1 ≠ 0 := by
      intro he
      rw [he,Fin.val_zero] at hv
      omega
    rw [run_cons,Equiv.Perm.mul_apply,generator_inl,ite_eq_right (fun h => hn h.1)]
    exact ih (i+1) (by omega)

lemma read_head (b : Bool) (l : List Bool) (hl : (b::l).length ≤ t) :
    readBit t d (run t d (b::l) (.inl (0,false))) = b := by
  rw [run_cons,Equiv.Perm.mul_apply,generator_inl]
  have he : (if (0:Fin t) = 0 ∧ b = true then !false else false) = b := by
    cases b <;> simp
  rw [he]
  exact tail_preserves t d l 0 b (by simpa using hl)

lemma run_inj (u v : List Bool) (he : u.length = v.length) (hu : u.length ≤ t)
    (h : run t d u = run t d v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v <;> simp_all
  | cons b u ih =>
    cases v with
    | nil => simp at he
    | cons c v =>
      have hb : b = c := by
        rw [← read_head t d b u hu,h,read_head t d c v (he ▸ hu)]
      subst c
      rw [run_cons,run_cons] at h
      have hl : u.length = v.length := Nat.succ.inj he
      exact congrArg (List.cons b) (ih v hl (Nat.le_of_succ_le hu)
        (mul_right_cancel h))

end

theorem binary_words (t d : ℕ) (ht : 1 ≤ t) :
    ∃ h : Bool → Equiv.Perm ((Fin t × Bool) ⊕ Fin d),
      (∀ b v, h b (.inr v) = .inr v) ∧
      ∃ words : (Fin t → Bool) → List Bool, (∀ w, (words w).length ≤ t) ∧
        Function.Injective (fun w => ((words w).map h).prod) := by
  let : NeZero t := ⟨by omega⟩
  refine ⟨generator t d,fun _ _ => rfl,fun w => (List.ofFn w).reverse,
    fun w => by simp,?_⟩
  intro u v he
  apply List.ofFn_injective
  exact run_inj t d _ _ (by simp) (by simp) he

end Twelve

end

section

namespace Twelve
open Finset LowDegree WordBall

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {U j : ℕ}

theorem full_action (hs : ∀ g ∈ S, g⁻¹ ∈ S) (x : Tuple V j)
    (hx : Fintype.card (Tuple V j) < 2*(Eleven.imagesOf S U x).card)
    (τ : Equiv.Perm (Fin j)) :
    ∃ g ∈ WordBall.ball S (2*U), ∀ a, g (x a) = x (τ a) := by
  let A := Eleven.imagesOf S U x
  let reindex : Tuple V j → Tuple V j := fun y => τ.toEmbedding.trans y
  have hi : Function.Injective reindex := by
    intro y z he
    apply Function.Embedding.ext
    intro b
    obtain ⟨a,rfl⟩ := τ.surjective b
    exact congrArg (fun u : Tuple V j => u a) he
  have hpos : 0 < (A ∩ A.image reindex).card := by
    have he := card_union_add_card_inter A (A.image reindex)
    rw [card_image_of_injective _ hi] at he
    have hu := card_le_univ (A ∪ A.image reindex)
    change Fintype.card (Tuple V j) < 2*A.card at hx
    omega
  obtain ⟨y,hy⟩ := card_pos.mp hpos
  obtain ⟨ha,hb⟩ := mem_inter.mp hy
  obtain ⟨a,haS,rfl⟩ := mem_image.mp ha
  obtain ⟨z,hz,he⟩ := mem_image.mp hb
  obtain ⟨b,hbS,rfl⟩ := mem_image.mp hz
  refine ⟨b⁻¹*a,quotient_mem hs haS hbS,?_⟩
  intro c
  have hc : b (x (τ c)) = a (x c) := congrArg (fun u : Tuple V j => u c) he
  change b.symm (a (x c)) = _
  rw [← hc,b.symm_apply_apply]

end Twelve

end

section

namespace Twelve
open LowDegree Finset WordBall BabaiDiameter.Complement

section
variable {α β : Type*}

def onRight (α : Type*) (a : Equiv.Perm β) : Equiv.Perm (α ⊕ β) :=
  Equiv.sumCongr (Equiv.refl _) a

lemma disjoint_actions (a : Equiv.Perm β) (h : Equiv.Perm (α ⊕ β))
    (hf : ∀ y, h (.inr y) = .inr y) (u : α ⊕ β) :
    onRight α a (h u) = h (onRight α a u) := by
  cases u with
  | inr y =>
    rw [hf]
    exact (hf (a y)).symm
  | inl x =>
    change onRight α a (h (.inl x)) = h (.inl x)
    cases he : h (.inl x) with
    | inl z => rfl
    | inr y => exact (Sum.inl_ne_inr (h.injective (he.trans (hf y).symm))).elim

lemma word_action (e : α → β) (H : Bool → Equiv.Perm α)
    (h : Bool → Equiv.Perm β) (he : ∀ b u, h b (e u) = e (H b u))
    (l : List Bool) (u : α) :
    (l.map h).prod (e u) = e ((l.map H).prod u) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons,List.prod_cons,Equiv.Perm.mul_apply,ih,he]
    rfl

end

variable {V : Type*} [Fintype V] [DecidableEq V] {j U : ℕ}
  {S : Finset (Equiv.Perm V)}

lemma preserves_outside (x : Tuple V j) (h : Equiv.Perm V)
    (τ : Equiv.Perm (Fin j)) (he : ∀ l, h (x l) = x (τ l)) (a : V) :
    a ∈ outside x ↔ h a ∈ outside x := by
  rw [mem_outside,mem_outside]
  constructor
  · intro ha k
    obtain ⟨l,rfl⟩ := τ.surjective k
    exact fun hh => ha l (h.injective (hh.trans (he l).symm))
  · intro ha l hh
    exact ha (τ l) ((congrArg h hh).trans (he l))

theorem seeds (hs : ∀ g ∈ S, g⁻¹ ∈ S) (x : Tuple V j)
    (hx : Fintype.card (Tuple V j) < 2*(Eleven.imagesOf S U x).card)
    (t : ℕ) (ht : 1 ≤ t) (htj : 2*t ≤ j) :
    ∃ (h : Bool → Equiv.Perm V) (g : Bool → Equiv.Perm ↥(outside x))
      (v : Equiv.Perm (Fin (j-2*t)) → Equiv.Perm V) (words : (Fin t → Bool) → List Bool),
      (∀ b, h b ∈ ball S (2*U)) ∧
      (∀ b a, (g b a).val = h b a.val) ∧
      Function.Injective v ∧
      (∀ a, v a ∈ ball S (2*U)) ∧
      (∀ a b l, v a (h b (x l)) = h b (v a (x l))) ∧
      (∀ w, (words w).length ≤ t) ∧
      Function.Injective (fun w => ((words w).map h).prod) ∧
      (∀ a, ∃ τ : Equiv.Perm (Fin j), ∀ l, v a (x l) = x (τ l)) := by
  let A := (Fin t × Bool) ⊕ Fin (j-2*t)
  let e : A ≃ Fin j := Fintype.equivOfCardEq (by
    simp only [A,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega)
  let act (σ : Equiv.Perm A) : Equiv.Perm (Fin j) := e.symm.trans (σ.trans e)
  let L (σ : Equiv.Perm A) := Classical.choose (full_action hs x hx (act σ))
  have hmem (σ : Equiv.Perm A) : L σ ∈ ball S (2*U) :=
    (Classical.choose_spec (full_action hs x hx (act σ))).1
  have hact (σ : Equiv.Perm A) (l : Fin j) : L σ (x l) = x (act σ l) :=
    (Classical.choose_spec (full_action hs x hx (act σ))).2 l
  have hL (σ : Equiv.Perm A) (u : A) : L σ (x (e u)) = x (e (σ u)) := by
    rw [hact]
    simp [act]
  have hLi : Function.Injective L := by
    intro σ τ he
    apply Equiv.ext
    intro u
    apply e.injective
    apply x.injective
    rw [← hL,← hL,he]
  obtain ⟨H,hfix,words,hlen,hinj⟩ := binary_words t (j-2*t) ht
  let g (b : Bool) : Equiv.Perm ↥(outside x) :=
    (L (H b)).subtypeEquiv (preserves_outside x _ (act (H b)) (hact (H b)))
  let R := onRight (Fin t × Bool) (β := Fin (j-2*t))
  refine ⟨fun b => L (H b),g,fun a => L (R a),words,fun _ => hmem _,
    fun _ _ => rfl,?_,fun _ => hmem _,?_,hlen,?_,fun a => ⟨act (R a),hact _⟩⟩
  · intro a b hab
    apply Equiv.ext
    intro y
    exact Sum.inr.inj (congrArg (fun f : Equiv.Perm A => f (.inr y)) (hLi hab))
  · intro a b l
    obtain ⟨u,rfl⟩ := e.surjective l
    rw [hL,hL,hL,hL]
    exact congrArg (fun y => x (e y)) (disjoint_actions a (H b) (hfix b) u)
  · intro w w' he
    apply hinj
    apply Equiv.ext
    intro u
    apply e.injective
    apply x.injective
    have hw := word_action (fun y : A => x (e y)) H (fun b => L (H b))
      (fun b => hL (H b)) (words w) u
    have hw' := word_action (fun y : A => x (e y)) H (fun b => L (H b))
      (fun b => hL (H b)) (words w') u
    exact hw.symm.trans ((congrArg (fun f : Equiv.Perm V => f (x (e u))) he).trans hw')

end Twelve

end

section

open Finset LowDegree WordBall BabaiDiameter.Complement BoundaryDecay
namespace Twelve
noncomputable section

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    {S : Finset (Equiv.Perm V)} {U j : ℕ}

def Connected (x : Tuple V j) (H : List (Equiv.Perm V)) : Prop :=
  ∀ P : ↥(outside x) → Prop,
    (∀ h ∈ H, ∀ a b : ↥(outside x), h a.val = b.val → (P a ↔ P b)) →
    ∀ a b, P a ↔ P b

def stab (S : Finset (Equiv.Perm V)) (U : ℕ) (x : Tuple V j) :=
  (ball S (8*U)).filter (fun g => onTuple j g x = x)

def comm (v h : Equiv.Perm V) := (v*h)⁻¹ * (h*v)

end
end Twelve

end

section

open Finset LowDegree WordBall BabaiDiameter.Complement BoundaryDecay
namespace Twelve
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {U t j : ℕ}

lemma word_length {h : Bool → Equiv.Perm V} (hb : ∀ b, h b ∈ ball S (2*U))
    (l : List Bool) : (l.map h).prod ∈ ball S (2*U*l.length) := by
  induction l with
  | nil => exact one_mem _ _
  | cons b l ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,List.map_cons,List.prod_cons]
    exact mul_mem (hb b) ih

end
end Twelve

end

section

open Finset LowDegree Law WordBall BabaiDiameter.Complement
namespace Twelve
noncomputable section
variable {V ι : Type*} [Fintype V] [DecidableEq V]
    {j U : ℕ} {S : Finset (Equiv.Perm V)}

def ShortLifts (S : Finset (Equiv.Perm V)) (U : ℕ) (x : Tuple V j)
    (p : Prob ↥(outside x)) : Prop :=
  ∀ g, p.w g ≠ 0 → ∃ a ∈ ball S U, (∀ l, a (x l) = x l) ∧
    ∀ z : ↥(outside x), (g z).val = a z.val

end
end Twelve

end

section

open Finset
namespace Thirteen
noncomputable section

abbrev Letter := Fin 3
abbrev Path := List Letter
abbrev Edge := Letter × Path
abbrev Tree := Finset Edge

def visit : Path → Tree
  | [] => ∅
  | i::w => insert (i,w) (visit w)

def valid (T : Tree) : Path → Prop
  | [] => True
  | i::w => (i,w) ∈ T

def Closed (T : Tree) : Prop := ∀ e ∈ T, valid T e.2

def fiber (T : Tree) (i : Letter) := T.filter (fun e => e.1 = i)

variable {X : Type*} [Fintype X] [DecidableEq X] {T : Tree} {x : X}

abbrev Assignment (T : Tree) (x : X) := ↥T ↪ ↥(univ.erase x)

def atPath (a : Assignment T x) : Path → X
  | [] => x
  | i::w => if h : (i,w) ∈ T then (a ⟨(i,w),h⟩).val else x

lemma at_edge (a : Assignment T x) {i : Letter} {w : Path} (h : (i,w) ∈ T) :
    atPath a (i::w) = (a ⟨(i,w),h⟩).val := by simp [atPath,h]

lemma edge_ne (a : Assignment T x) {i : Letter} {w : Path} (h : (i,w) ∈ T) :
    atPath a (i::w) ≠ x := by
  rw [at_edge a h]
  exact (mem_erase.mp (a ⟨(i,w),h⟩).property).1

lemma path_injective (a : Assignment T x) {u v : Path} (hu : valid T u) (hv : valid T v)
    (he : atPath a u = atPath a v) : u = v := by
  cases u with
  | nil =>
    cases v with
    | nil => rfl
    | cons j v => exact (edge_ne a hv he.symm).elim
  | cons i u =>
    cases v with
    | nil => exact (edge_ne a hu he).elim
    | cons j v =>
      rw [at_edge a hu,at_edge a hv] at he
      have h : (i,u) = (j,v) := congrArg Subtype.val (a.injective (Subtype.ext he))
      exact congrArg (fun e : Edge => e.1 :: e.2) h

def run (g : Letter → Equiv.Perm X) (w : Path) (x : X) := (w.map g).prod x

end
end Thirteen

end

end BabaiDiameter

namespace BabaiDiameter

section

open Finset
namespace Thirteen
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X] {x : X} {T : Tree}

lemma member {i : Letter} (e : ↥(fiber T i)) : (i,e.val.2) ∈ T := by
  obtain ⟨he,hi⟩ := mem_filter.mp e.property
  have heq : (i,e.val.2) = e.val := Prod.ext hi.symm rfl
  rw [heq]
  exact he

lemma parent (ht : Closed T) {i : Letter} (e : ↥(fiber T i)) : valid T e.val.2 :=
  ht e.val (mem_filter.mp e.property).1

lemma same_edge {i : Letter} {e f : ↥(fiber T i)} (h : e.val.2 = f.val.2) : e = f :=
  Subtype.ext (Prod.ext ((mem_filter.mp e.property).2.trans
    (mem_filter.mp f.property).2.symm) h)

def sources (ht : Closed T) (a : Assignment T x) (i : Letter) : ↥(fiber T i) ↪ X where
  toFun e := atPath a e.val.2
  inj' e f he := same_edge (path_injective a (parent ht e) (parent ht f) he)

def targets (a : Assignment T x) (i : Letter) : ↥(fiber T i) ↪ X where
  toFun e := atPath a (i::e.val.2)
  inj' e f he := same_edge (List.cons.inj (path_injective a
    (show valid T (i::e.val.2) from member e)
    (show valid T (i::f.val.2) from member f) he)).2

def fits (a : Assignment T x) (i : Letter) (s : Equiv.Perm X) : Prop :=
  ∀ e : ↥(fiber T i), s (atPath a e.val.2) = atPath a (i::e.val.2)

end
end Thirteen

end

section

open Finset LowDegree Law Law.Prob
open scoped Classical
namespace Thirteen
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

def Relative (p : Prob X) (k : ℕ) : Prop :=
  ∀ u v : Tuple X k, |(Fintype.card (Tuple X k):ℝ) * p.imageMass u v - 1| ≤
    (Fintype.card X:ℝ)^(-5:ℝ)

def draw (p : Prob X) (g : Letter → Equiv.Perm X) : ℝ := ∏ i, p.w (g i)

end
end Thirteen

end

section

open Finset Law
open scoped Classical
namespace Thirteen
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] {x : X} {T : Tree} {k r : ℕ}

def contribution (p : Prob X) (a : Assignment T x) (g : Letter → Equiv.Perm X) : ℝ :=
  if ∀ i, fits a i (g i) then draw p g else 0

end
end Thirteen

end

section

open LowDegree BabaiDiameter.Complement Law Twelve Thirteen
namespace WordBall
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {j r U k : ℕ}

def FourOnComplement (S : Finset (Equiv.Perm V)) (U j : ℕ) : Prop :=
  ∃ x : Tuple V j, Fintype.card (Tuple V j) < 2*(Eleven.imagesOf S U x).card ∧
    ∃ L : List (Equiv.Perm V), L.length = 4 ∧
      (∀ g ∈ L, g ∈ ball S (2*U) ∧ ∀ i, g (x i) = x i) ∧ Connected x L ∧
      ∀ a b : ↥(outside x), ∃ g : Equiv.Perm V,
        g ∈ Subgroup.closure {s | s ∈ L} ∧ g a.val = b.val

end WordBall

end

section

namespace Fourteen
open Finset WordBall LowDegree BoundaryDecay
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {W : ℕ} {g h : Equiv.Perm V} {X Y : Finset V}

def central (S : Finset (Equiv.Perm V)) (W : ℕ) (h : Equiv.Perm V)
    (X : Finset V) : Finset (Equiv.Perm V) :=
  (ball S (2*W)).filter fun g => g*h = h*g ∧ ∀ z ∈ X, g z = z

theorem mem_central : g ∈ central S W h X ↔
    g ∈ ball S (2*W) ∧ g*h = h*g ∧ ∀ z ∈ X, g z = z := mem_filter

def restrictions (C : Finset (Equiv.Perm V)) (U : Finset V) : Finset (↥U → V) :=
  C.image (fun g z => g z.val)

lemma central_anti (hx : X ⊆ Y) : central S W h Y ⊆ central S W h X := by
  intro g hg
  obtain ⟨hb,hc,hf⟩ := mem_central.mp hg
  exact mem_central.mpr ⟨hb,hc,fun z hz => hf z (hx hz)⟩

theorem central_fixed (hg : g ∈ central S W h X) (x : V) (hx : x ∈ fixed h) :
    g x ∈ fixed h := by
  have hc := (mem_central.mp hg).2.1
  have he : g (h x) = h (g x) := congrArg (fun a : Equiv.Perm V => a x) hc
  exact mem_filter.mpr ⟨mem_univ _,he.symm.trans (congrArg g (mem_filter.mp hx).2)⟩

end
end Fourteen

end

section

namespace Fourteen
open Finset WordBall LowDegree BoundaryDecay
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Equiv.Perm V)} {W k ℓ : ℕ}

def fixers (S : Finset (Equiv.Perm V)) (W : ℕ) (p : Tuple V k) :=
  (ball S (3*W)).filter (fun g => ∀ i, g (p i) = p i)

theorem fixer_count
    (ht : ∀ p q : Tuple V k, ∃ g ∈ ball S W, ∀ i, g (p i) = q i) (p : Tuple V k) :
    (fixers S W p).card * (Fintype.card V).descFactorial k ≤ (ball S (4*W)).card := by
  choose v hv he using ht p
  let A := fixers S W p
  let f : ↥A × Tuple V k → ↥(ball S (4*W)) :=
    fun b => ⟨v b.2 * b.1.val, ball_mono (by omega : W + 3*W ≤ 4*W)
      (WordBall.mul_mem (hv _) (mem_filter.mp b.1.property).1)⟩
  have hval (b : ↥A × Tuple V k) (i : Fin k) : (f b).val (p i) = b.2 i := by
    change v b.2 (b.1.val (p i)) = _
    rw [(mem_filter.mp b.1.property).2 i, he]
  have hinj : Function.Injective f := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    have hxy : x = y := Function.Embedding.ext fun i =>
      (hval (a,x) i).symm.trans ((congrArg (fun z => z.val (p i)) h).trans (hval (b,y) i))
    subst y
    have hmul : v x * a.val = v x * b.val := congrArg Subtype.val h
    exact Prod.ext (Subtype.ext (mul_left_cancel hmul)) rfl
  have hc := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,WordBall.label_card] at hc
  exact hc

omit [Fintype V] [DecidableEq V] in

lemma commute {a b h : Equiv.Perm V}
    (he : a⁻¹ * (h*a) = b⁻¹ * (h*b)) : (a*b⁻¹)*h = h*(a*b⁻¹) := by
  suffices ((a*b⁻¹)*h)*b = (h*(a*b⁻¹))*b from mul_right_cancel this
  simp only [mul_assoc, inv_mul_cancel, mul_one]
  rw [← he, mul_inv_cancel_left]

theorem lower_count {A : Type*} [Fintype A]
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : Equiv.Perm V) (hh : h ∈ ball S W)
    (X : Finset V) (p : Tuple V k) (v : A → Equiv.Perm V)
    (hv : ∀ a, v a ∈ ball S W) (hinj : Function.Injective v)
    (hX : ∀ a, ∀ z ∈ X, v a z = z)
    (hf : ∀ a i, h (v a (p i)) = v a (p i)) :
    Fintype.card A ≤ (central S W h X).card * (fixers S W p).card := by
  let w (a : A) := (v a)⁻¹ * (h * v a)
  have hw (a : A) : w a ∈ fixers S W p := by
    refine mem_filter.mpr ⟨ball_mono (by omega : W+(W+W) ≤ 3*W)
      (WordBall.mul_mem (inv_mem hs (hv a)) (WordBall.mul_mem hh (hv a))),?_⟩
    intro i
    change (v a).symm (h (v a (p i))) = _
    rw [hf,Equiv.symm_apply_apply]
  let Q := univ.image w
  have hex (q : ↥Q) : ∃ a, w a = q.val := by
    obtain ⟨a,_,ha⟩ := mem_image.mp q.property
    exact ⟨a,ha⟩
  choose rep hrep using hex
  let pick (a : A) : ↥Q := ⟨w a,mem_image_of_mem w (mem_univ a)⟩
  let u (a : A) := v (rep (pick a))
  have hcentral (a : A) : v a * (u a)⁻¹ ∈ central S W h X := by
    refine mem_central.mpr ⟨ball_mono (by omega : W+W ≤ 2*W)
      (WordBall.mul_mem (hv a) (inv_mem hs (hv _))),commute (hrep (pick a)).symm,?_⟩
    intro z hz
    change v a ((u a).symm z) = z
    rw [show (u a).symm z = z from (u a).symm_apply_eq.mpr (hX _ z hz).symm, hX _ z hz]
  let code (a : A) : ↥(central S W h X) × ↥(fixers S W p) :=
    (⟨v a * (u a)⁻¹,hcentral a⟩,⟨w a,hw a⟩)
  have hcode : Function.Injective code := by
    intro a b he
    have hw' : w a = w b := congrArg (fun c => c.2.val) he
    have hp : pick a = pick b := Subtype.ext hw'
    have heq : v a * (u a)⁻¹ = v b * (u b)⁻¹ := congrArg (fun c => c.1.val) he
    unfold u at heq
    rw [hp] at heq
    exact hinj (mul_right_cancel heq)
  have hc := Fintype.card_le_of_injective code hcode
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe] at hc
  exact hc

theorem upper_count {B : Type*} [DecidableEq B]
    (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (ht : ∀ p q : Tuple V k, ∃ g ∈ ball S W, ∀ i, g (p i) = q i)
    (p : Tuple V k) (C : Finset (Equiv.Perm V)) (hc : ∀ g ∈ C, g ∈ ball S (2*W))
    (label : Equiv.Perm V → B)
    (hlabel : ∀ a ∈ C, ∀ b ∈ C, label a = label b → ∀ i, a (p i) = b (p i)) :
    C.card ≤ (C.image label).card * (fixers S W p).card := by
  let R := C.image label
  have hex (y : ↥R) : ∃ g ∈ ball S W,
      ∀ a ∈ C, label a = y.val → ∀ i, g (p i) = a (p i) := by
    obtain ⟨b,hb,he⟩ := mem_image.mp y.property
    obtain ⟨g,hg,hgp⟩ := ht p (onTuple k b p)
    exact ⟨g,hg,fun a ha hy i => (hgp i).trans (hlabel b hb a ha (he.trans hy.symm) i)⟩
  choose v hv he using hex
  let r (a : ↥C) : ↥R := ⟨label a.val,mem_image_of_mem label a.property⟩
  have hfix (a : ↥C) : (v (r a))⁻¹ * a.val ∈ fixers S W p := by
    refine mem_filter.mpr ⟨ball_mono (by omega : W+2*W ≤ 3*W)
      (WordBall.mul_mem (inv_mem hs (hv _)) (hc _ a.property)),?_⟩
    intro i
    exact (v (r a)).symm_apply_eq.mpr (he (r a) a.val a.property rfl i).symm
  let code (a : ↥C) : ↥R × ↥(fixers S W p) :=
    (r a,⟨(v (r a))⁻¹ * a.val,hfix a⟩)
  have hinj : Function.Injective code := by
    intro a b h
    have hr : r a = r b := congrArg Prod.fst h
    have hm : (v (r a))⁻¹ * a.val = (v (r b))⁻¹ * b.val := congrArg (fun z => z.2.val) h
    rw [hr] at hm
    exact Subtype.ext (mul_left_cancel hm)
  have hcount := Fintype.card_le_of_injective code hinj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at hcount
  exact hcount

def assemble {X Y : Finset V} (e : ↥X ⊕ Fin ℓ ≃ Fin k)
    (hY : ∀ y ∈ Y, y ∉ X) (z : Tuple ↥Y ℓ) : Tuple V k :=
  e.symm.toEmbedding.trans
    { toFun := Sum.elim Subtype.val (fun i => (z i).val)
      inj' := by
        rintro (x|i) (y|j) h
        · exact congrArg Sum.inl (Subtype.ext h)
        · change x.val = (z j).val at h
          exact (hY _ (z j).property (h ▸ x.property)).elim
        · change (z i).val = y.val at h
          exact (hY _ (z i).property (h.symm ▸ y.property)).elim
        · exact congrArg Sum.inr (z.injective (Subtype.ext h)) }

omit [Fintype V] [DecidableEq V] in
theorem assemble_left {X Y : Finset V} (e : ↥X ⊕ Fin ℓ ≃ Fin k)
    (hY : ∀ y ∈ Y, y ∉ X) (z : Tuple ↥Y ℓ) (x : ↥X) :
    assemble e hY z (e (.inl x)) = x.val := by
  change Sum.elim Subtype.val (fun i => (z i).val) (e.symm (e (.inl x))) = x.val
  rw [Equiv.symm_apply_apply]
  rfl

omit [Fintype V] [DecidableEq V] in
theorem assemble_right {X Y : Finset V} (e : ↥X ⊕ Fin ℓ ≃ Fin k)
    (hY : ∀ y ∈ Y, y ∉ X) (z : Tuple ↥Y ℓ) (i : Fin ℓ) :
    assemble e hY z (e (.inr i)) = (z i).val := by
  change Sum.elim Subtype.val (fun i => (z i).val) (e.symm (e (.inr i))) = (z i).val
  rw [Equiv.symm_apply_apply]
  rfl

def record {U : Finset V} (u : Tuple ↥U ℓ) (g : Equiv.Perm V) : Fin ℓ → V :=
  fun i => g (u i).val

omit [Fintype V] in

theorem record_bounds (C : Finset (Equiv.Perm V)) (U : Finset V)
    (u : Tuple ↥U ℓ) (hi : ∀ g ∈ C, ∀ a ∈ U, g a ∈ U) :
    (C.image (record u)).card ≤ U.card^ℓ ∧
    (C.image (record u)).card ≤ (restrictions C U).card := by
  constructor
  · let φ (z : Fin ℓ → ↥U) := fun i => (z i).val
    have hsub : C.image (record u) ⊆ univ.image φ := by
      intro y hy
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨fun i => ⟨g (u i).val,hi g hg _ (u i).property⟩,mem_univ _,rfl⟩
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  · let ψ (a : ↥U → V) := fun i => a (u i)
    have hsub : C.image (record u) ⊆ (restrictions C U).image ψ := by
      intro y hy
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨fun a => g a.val,mem_image_of_mem _ hg,rfl⟩
    exact (card_le_card hsub).trans card_image_le

theorem central_count (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : Equiv.Perm V) (hh : h ∈ ball S W)
    (ht : ∀ p q : Tuple V k, ∃ g ∈ ball S W, ∀ i, g (p i) = q i)
    (X U : Finset V) (hx : X ⊆ fixed h) (ha : X.card ≤ k)
    (hu : U ⊆ fixed h \ X) (hsize : k-X.card ≤ U.card)
    (hi : ∀ g ∈ central S W h X, ∀ a ∈ U, g a ∈ U) :
    ∃ M : ℕ, ((fixed h).card-X.card).descFactorial (k-X.card) *
        ((Fintype.card V).descFactorial k)^2 ≤ M * (ball S (4*W)).card^2 ∧
      M ≤ U.card^(k-X.card) ∧ M ≤ (restrictions (central S W h X) U).card := by
  let l := k-X.card
  let C := central S W h X
  let Y := fixed h \ X
  let e : ↥X ⊕ Fin l ≃ Fin k := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe]
    exact Nat.add_sub_of_le ha)
  obtain ⟨u⟩ : Nonempty (Tuple ↥U l) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin,Fintype.card_coe]; exact hsize)
  have hU : ∀ y ∈ U, y ∉ X := fun _ hy => (mem_sdiff.mp (hu hy)).2
  have hY : ∀ y ∈ Y, y ∉ X := fun _ hy => (mem_sdiff.mp hy).2
  let p := assemble e hU u
  let q (z : Tuple ↥Y l) := assemble e hY z
  let M := (C.image (record u)).card
  refine ⟨M,?_,record_bounds C U u hi⟩
  choose v hv he using fun z => ht p (q z)
  have hleft (z : Tuple ↥Y l) (x : ↥X) : v z x.val = x.val := by
    have hh' := he z (e (.inl x))
    unfold p q at hh'
    rwa [assemble_left,assemble_left] at hh'
  have hright (z : Tuple ↥Y l) (i : Fin l) : v z (u i).val = (z i).val := by
    have hh' := he z (e (.inr i))
    unfold p q at hh'
    rwa [assemble_right,assemble_right] at hh'
  have hinj : Function.Injective v := by
    intro a b hab
    apply Function.Embedding.ext
    intro i
    apply Subtype.ext
    rw [← hright,← hright,hab]
  have hfix (z : Tuple ↥Y l) (i : Fin k) : h (v z (p i)) = v z (p i) := by
    rw [he]
    unfold q
    obtain ⟨x|a,rfl⟩ := e.surjective i
    · rw [assemble_left]
      exact (mem_filter.mp (hx x.property)).2
    · rw [assemble_right]
      exact (mem_filter.mp (mem_sdiff.mp (z a).property).1).2
  have hlo := lower_count hs h hh X p v hv hinj (fun z x hx => hleft z ⟨x,hx⟩) hfix
  rw [WordBall.label_card,Fintype.card_coe] at hlo
  have hycard : Y.card = (fixed h).card - X.card := card_sdiff_of_subset hx
  rw [hycard] at hlo
  have hup : C.card ≤ M * (fixers S W p).card := by
    refine upper_count hs ht p C (fun _ hg => (mem_central.mp hg).1) (record u) ?_
    intro a ha b hb hab i
    unfold p
    obtain ⟨x|j,rfl⟩ := e.surjective i
    · rw [assemble_left,(mem_central.mp ha).2.2 _ x.property,
        (mem_central.mp hb).2.2 _ x.property]
    · rw [assemble_right]
      exact congrFun hab j
  have hcard := fixer_count ht p
  calc
    _ ≤ (M * (fixers S W p).card * (fixers S W p).card) *
        ((Fintype.card V).descFactorial k)^2 :=
      Nat.mul_le_mul_right _ (hlo.trans (Nat.mul_le_mul_right _ hup))
    _ = M * ((fixers S W p).card * (Fintype.card V).descFactorial k)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left M (Nat.pow_le_pow_left hcard 2)

end
end Fourteen

end

section

namespace Fourteen
open Real

lemma room {k n : ℕ} (hk : 100000000 ≤ k) (hn : k^3 ≤ n) :
    10000001*k ≤ n := by
  calc
    _ ≤ k*k := Nat.mul_le_mul_right _ (by omega)
    _ = k^2 := (sq _).symm
    _ ≤ k^3 := pow_le_pow_right₀ (by omega : 1 ≤ k) (by decide)
    _ ≤ n := hn

lemma log_gap {n k : ℕ} (hk : 100000000 ≤ k) (hn : k^3 ≤ n) :
    log n - 1/10000000 ≤ log ((n-k:ℕ):ℝ) := by
  have hs := room hk hn
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hd : 0 < ((n-k:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hr : (n:ℝ) / ((n-k:ℕ):ℝ) ≤ 1 + 1/10000000 := by
    apply (div_le_iff₀ hd).mpr
    rw [Nat.cast_sub (show k ≤ n by omega)]
    have hs' : 10000001*(k:ℝ) ≤ n := by exact_mod_cast hs
    linarith only [hs']
  have h := log_le_sub_one_of_pos (div_pos hn0 hd)
  rw [log_div hn0.ne' hd.ne'] at h
  linarith only [h,hr]

lemma fall_log (n k a : ℕ) (hk : 100000000 ≤ k) (hn : k^3 ≤ n)
    (ha : a ≤ k) :
    ((k-a:ℕ):ℝ) * (log n - 1/10000000) ≤ log ((n-a).descFactorial (k-a)) := by
  have hs := room hk hn
  have hd : 0 < ((n-k:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : (n-k)^(k-a) ≤ (n-a).descFactorial (k-a) :=
    (Nat.pow_le_pow_left (show n-k ≤ n-a+1-(k-a) by omega) _).trans
      (Nat.pow_sub_le_descFactorial (n-a) (k-a))
  have h : log (((n-k:ℕ):ℝ)^(k-a)) ≤ log ((n-a).descFactorial (k-a)) :=
    log_le_log (by positivity) (by exact_mod_cast hpow)
  rw [log_pow] at h
  exact (mul_le_mul_of_nonneg_left (log_gap hk hn) (Nat.cast_nonneg _)).trans h

theorem restriction_bound (n f k a B M : ℕ) (hk : 100000000 ≤ k)
    (hf : k^3 ≤ f) (hfn : f ≤ n) (ha : 4*a ≤ 3*k) (hB : 0 < B)
    (hlog : Real.log B ≤ (k:ℝ)*Real.log n + (1/10000000:ℝ)*k*Real.log f)
    (hcount : (f-a).descFactorial (k-a) * (n.descFactorial k)^2 ≤ M * B^2) :
    (f:ℝ)^(((k-a:ℕ):ℝ) - (1/1000000:ℝ)*k) ≤ M := by
  have hf' := room hk hf
  have hf0 : 0 < (f:ℝ) := Nat.cast_pos.mpr (by omega)
  have hF : 0 < (f-a).descFactorial (k-a) := Nat.descFactorial_pos.mpr (by omega)
  have hN : 0 < n.descFactorial k := Nat.descFactorial_pos.mpr (by omega)
  have hM : 0 < M := by
    by_contra! h
    have hp := (Nat.mul_pos hF (pow_pos hN 2)).trans_le hcount
    rw [show M = 0 by omega,zero_mul] at hp
    exact lt_irrefl _ hp
  have hc : log (((f-a).descFactorial (k-a):ℝ) * (n.descFactorial k:ℝ)^2) ≤
      log ((M:ℝ)* (B:ℝ)^2) := log_le_log (by positivity) (by exact_mod_cast hcount)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,Nat.cast_ofNat] at hc
  have h₁ := fall_log f k a hk hf (by omega)
  have h₂ := fall_log n k 0 hk (hf.trans hfn) (Nat.zero_le _)
  rw [Nat.sub_zero,Nat.sub_zero] at h₂
  have hflog : 1 ≤ log f := (le_log_iff_exp_le hf0).mpr
    (exp_one_lt_three.le.trans (by exact_mod_cast (show 3 ≤ f by omega)))
  have hlarge := mul_le_mul_of_nonneg_left hflog (Nat.cast_nonneg k)
  have hka : ((k-a:ℕ):ℝ) ≤ k := Nat.cast_le.mpr (Nat.sub_le _ _)
  rw [rpow_def_of_pos hf0]
  apply (le_log_iff_exp_le (Nat.cast_pos.mpr hM)).mp
  linarith only [hc,h₁,h₂,hlog,hlarge,hka,Nat.cast_nonneg (α := ℝ) k]

theorem large_orbit (f k a u M : ℕ) (hk : 100000000 ≤ k) (hf : k^3 ≤ f)
    (ha : 4*a ≤ 3*k)
    (hM : (f:ℝ)^(((k-a:ℕ):ℝ) - (1/1000000:ℝ)*k) ≤ M)
    (hu : M ≤ u^(k-a)) :
    (f:ℝ)^((9999:ℝ)/10000) ≤ u := by
  have hs := room hk hf
  have hf1 : (1:ℝ) ≤ f := by exact_mod_cast (show 1 ≤ f by omega)
  have hka : (k:ℝ) ≤ 4*((k-a:ℕ):ℝ) := by exact_mod_cast (show k ≤ 4*(k-a) by omega)
  apply le_of_pow_le_pow_left₀ (show k-a ≠ 0 by omega) (Nat.cast_nonneg _)
  rw [← rpow_mul_natCast (Nat.cast_nonneg _)]
  refine (rpow_le_rpow_of_exponent_le hf1 ?_).trans (hM.trans ?_)
  · linarith only [hka,Nat.cast_nonneg (α := ℝ) (k-a)]
  · exact_mod_cast hu

theorem large_image (f k a u M : ℕ) (hk : 100000000 ≤ k) (hf : k^3 ≤ f)
    (ha : 100000*a ≤ k) (huf : u ≤ f)
    (hM : (f:ℝ)^(((k-a:ℕ):ℝ) - (1/1000000:ℝ)*k) ≤ M) :
    (u:ℝ)^((9998:ℝ)/10000*k) ≤ M := by
  have hs := room hk hf
  have hf1 : (1:ℝ) ≤ f := by exact_mod_cast (show 1 ≤ f by omega)
  have ha' : 100000*(a:ℝ) ≤ k := by exact_mod_cast ha
  refine (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr huf) (by positivity)).trans
    ((rpow_le_rpow_of_exponent_le hf1 ?_).trans hM)
  rw [Nat.cast_sub (show a ≤ k by omega)]
  linarith only [ha',Nat.cast_nonneg (α := ℝ) k]

end Fourteen

end

section

namespace Fourteen
open Finset LowDegree

variable {V : Type*}

lemma generated_restriction (C : Finset (Equiv.Perm V)) (Y : Finset V)
    (P : Finset (Equiv.Perm ↥Y))
    (hgen : ∀ g ∈ C, ∃ s ∈ P, ∀ y : ↥Y, (s y).val = g y.val)
    (g : Equiv.Perm V) (hg : g ∈ Subgroup.closure (C : Set (Equiv.Perm V))) :
    ∃ s ∈ Subgroup.closure (P : Set (Equiv.Perm ↥Y)), ∀ y : ↥Y, (s y).val = g y.val := by
  let G := Subgroup.closure (P : Set (Equiv.Perm ↥Y))
  refine Subgroup.closure_induction
    (p := fun a _ => ∃ s ∈ G, ∀ y : ↥Y, (s y).val = a y.val) ?_ ?_ ?_ ?_ hg
  · intro a ha
    obtain ⟨s,hs,he⟩ := hgen a ha
    exact ⟨s, Subgroup.subset_closure hs, he⟩
  · exact ⟨1,G.one_mem,fun _ => rfl⟩
  · rintro a b _ _ ⟨s,hs,he⟩ ⟨t,ht,hf⟩
    refine ⟨s*t,G.mul_mem hs ht,fun y => ?_⟩
    rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,he,hf]
  · rintro a _ ⟨s,hs,he⟩
    refine ⟨s⁻¹,G.inv_mem hs,fun y => ?_⟩
    apply a.injective
    change a (s.symm y).val = a (a.symm y.val)
    rw [← he,s.apply_symm_apply,a.apply_symm_apply]

theorem induced_action [Fintype V] [DecidableEq V] (C : Finset (Equiv.Perm V)) (Y : Finset V)
    (hp : ∀ g ∈ C, ∀ a ∈ Y, g a ∈ Y)
    (ht : ∀ p q : Tuple ↥Y 9, ∃ g ∈ Subgroup.closure (C : Set (Equiv.Perm V)),
      ∀ i, g (p i).val = (q i).val) :
    ∃ P : Finset (Equiv.Perm ↥Y),
      (∀ s, s ∈ P ↔ ∃ g ∈ C, ∀ y : ↥Y, (s y).val = g y.val) ∧
      P.card = (restrictions C Y).card ∧
      ∀ p q : Tuple ↥Y 9, ∃ g ∈ Subgroup.closure (P : Set (Equiv.Perm ↥Y)),
        ∀ i, g (p i) = q i := by
  classical
  let P := univ.filter (fun s : Equiv.Perm ↥Y => ∃ g ∈ C, ∀ y : ↥Y, (s y).val = g y.val)
  have hP (s : Equiv.Perm ↥Y) : s ∈ P ↔ ∃ g ∈ C, ∀ y : ↥Y, (s y).val = g y.val := by
    simp only [P,mem_filter,mem_univ,true_and]
  have hgen (g : Equiv.Perm V) (hg : g ∈ C) : ∃ s ∈ P, ∀ y : ↥Y, (s y).val = g y.val := by
    let f : ↥Y → ↥Y := fun y => ⟨g y.val,hp g hg y.val y.property⟩
    have hi : Function.Injective f := fun _ _ he => Subtype.ext (g.injective (congrArg Subtype.val he))
    let s := Equiv.ofBijective f hi.bijective_of_finite
    exact ⟨s,(hP s).mpr ⟨g,hg,fun _ => rfl⟩,fun _ => rfl⟩
  refine ⟨P,hP,?_,?_⟩
  · let R : Equiv.Perm ↥Y → (↥Y → V) := fun s y => (s y).val
    have hi : Function.Injective R := by
      intro s t he
      exact Equiv.ext (fun y => Subtype.ext (congrFun he y))
    have him : P.image R = restrictions C Y := by
      ext f
      constructor
      · intro hf
        obtain ⟨s,hs,rfl⟩ := mem_image.mp hf
        obtain ⟨g,hg,he⟩ := (hP s).mp hs
        exact mem_image.mpr ⟨g,hg,(funext he).symm⟩
      · intro hf
        obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
        obtain ⟨s,hs,he⟩ := hgen g hg
        exact mem_image.mpr ⟨s,hs,funext he⟩
    rw [← him,card_image_of_injective _ hi]
  · intro p q
    obtain ⟨g,hg,he⟩ := ht p q
    obtain ⟨s,hs,hf⟩ := generated_restriction C Y P hgen g hg
    exact ⟨s,hs,fun i => Subtype.ext ((hf (p i)).trans (he i))⟩

end Fourteen

end

section

namespace Fourteen
open Finset LowDegree
noncomputable section
variable {V : Type*} [DecidableEq V] {X Y Z : Finset V}
    {G : Subgroup (Equiv.Perm V)}

def pin (G : Subgroup (Equiv.Perm V)) (Z : Finset V) : Subgroup (Equiv.Perm V) where
  carrier := {g | g ∈ G ∧ ∀ a ∈ Z, g a = a}
  one_mem' := ⟨G.one_mem,fun _ _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨hg,hg'⟩ ⟨hh,hh'⟩
    refine ⟨G.mul_mem hg hh,fun a ha => ?_⟩
    rw [Equiv.Perm.mul_apply,hh' _ ha,hg' _ ha]
  inv_mem' := by
    rintro g ⟨hg,hg'⟩
    refine ⟨G.inv_mem hg,fun a ha => ?_⟩
    exact g.symm_apply_eq.mpr (hg' _ ha).symm

omit [DecidableEq V] in
lemma mem_pin {g : Equiv.Perm V} : g ∈ pin G Z ↔ g ∈ G ∧ ∀ a ∈ Z, g a = a := Iff.rfl

def invariant (G : Subgroup (Equiv.Perm V)) (Y : Finset V) : Prop :=
  ∀ g ∈ G, ∀ a ∈ Y, g a ∈ Y

def moves (G : Subgroup (Equiv.Perm V)) (Y : Finset V) : Prop :=
  ∀ a ∈ Y, ∀ b ∈ Y, ∃ g ∈ G, g a = b

lemma pin_invariant (hy : invariant G Y) (Z : Finset V) :
    invariant (pin G Z) (Y \ Z) := by
  intro g hg a ha
  obtain ⟨hg,hz⟩ := mem_pin.mp hg
  obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
  exact mem_sdiff.mpr ⟨hy _ hg _ ha,fun h => hn (g.injective (hz (g a) h) ▸ h)⟩

lemma invariant_diff (hy : invariant G Y) (hz : invariant G Z) : invariant G (Y \ Z) := by
  intro g hg a ha
  obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
  refine mem_sdiff.mpr ⟨hy _ hg _ ha,fun h => hn ?_⟩
  simpa only [show g⁻¹ (g a) = a from g.symm_apply_apply a] using hz g⁻¹ (G.inv_mem hg) (g a) h

lemma split_action (hy : invariant G Y) (ht : ¬ moves G Y) :
    ∃ A : Finset V, A ⊆ Y ∧ A.Nonempty ∧ (Y \ A).Nonempty ∧ invariant G A := by
  classical
  unfold moves at ht
  push Not at ht
  obtain ⟨x,hx,y,hy',hne⟩ := ht
  let A := Y.filter fun z => ∃ g ∈ G, g x = z
  refine ⟨A,filter_subset _ _,⟨x,mem_filter.mpr ⟨hx,1,G.one_mem,rfl⟩⟩,
    ⟨y,mem_sdiff.mpr ⟨hy',?_⟩⟩,?_⟩
  · intro h
    obtain ⟨g,hg,he⟩ := (mem_filter.mp h).2
    exact hne g hg he
  · intro g hg z hz
    obtain ⟨hz,h,hh,rfl⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hy _ hg _ hz,g*h,G.mul_mem hg hh,rfl⟩

lemma small_piece (hy : invariant G Y) (ht : ¬ moves G Y) :
    ∃ A : Finset V, A ⊆ Y ∧ A.Nonempty ∧ 2*A.card ≤ Y.card ∧ invariant G A := by
  obtain ⟨A,hs,ha,hb,hi⟩ := split_action hy ht
  by_cases h : 2*A.card ≤ Y.card
  · exact ⟨A,hs,ha,h,hi⟩
  · refine ⟨Y \ A,sdiff_subset,hb,?_,invariant_diff hy hi⟩
    rw [card_sdiff_of_subset hs]
    omega

theorem nine_of_pin (hy : invariant G Y)
    (ht : ∀ Z ⊆ Y, Z.card ≤ 8 → moves (pin G Z) (Y \ Z))
    (p q : Tuple ↥Y 9) :
    ∃ g ∈ G, ∀ i, g (p i).val = (q i).val := by
  have aux (s : Finset (Fin 9)) : ∃ g ∈ G, ∀ i ∈ s, g (p i).val = (q i).val := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,G.one_mem,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨g,hg,he⟩ := ih
      let Z := s.image fun j => (q j).val
      have hz : Z ⊆ Y := by
        intro a ha
        obtain ⟨j,_,rfl⟩ := mem_image.mp ha
        exact (q j).property
      have hn : Z.card ≤ 8 := by
        have hs := card_le_univ (insert i s)
        rw [card_insert_of_notMem hi,Fintype.card_fin] at hs
        exact card_image_le.trans (by omega)
      have ha : g (p i).val ∈ Y \ Z := by
        refine mem_sdiff.mpr ⟨hy g hg _ (p i).property,?_⟩
        intro h
        obtain ⟨j,hj,hj'⟩ := mem_image.mp h
        have hji := p.injective (Subtype.ext (g.injective ((he j hj).trans hj')))
        exact hi (hji ▸ hj)
      have hb : (q i).val ∈ Y \ Z := by
        refine mem_sdiff.mpr ⟨(q i).property,?_⟩
        intro h
        obtain ⟨j,hj,hj'⟩ := mem_image.mp h
        exact hi (q.injective (Subtype.ext hj') ▸ hj)
      obtain ⟨u,hu,hu'⟩ := ht Z hz hn _ ha _ hb
      obtain ⟨hu,hfix⟩ := mem_pin.mp hu
      refine ⟨u*g,G.mul_mem hu hg,?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|h
      · exact hu'
      · rw [Equiv.Perm.mul_apply,he j h,hfix _ (mem_image_of_mem _ h)]
  obtain ⟨g,hg,he⟩ := aux univ
  exact ⟨g,hg,fun i => he i (mem_univ _)⟩

end
end Fourteen

end

section

open Finset
namespace Fourteen

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem avoid_pair (G : Subgroup (Equiv.Perm V)) (Y : Finset V)
    (hp : ∀ g ∈ G, ∀ a ∈ Y, g a ∈ Y)
    (ht : ∀ a ∈ Y, ∀ b ∈ Y, ∃ g ∈ G, g a = b)
    {u v : V} (hu : u ∈ Y) (hv : v ∈ Y)
    (D : Finset V) (hD : D ⊆ Y) (hsmall : 2*D.card < Y.card) :
    ∃ g ∈ G, g u ∉ D ∧ g v ∉ D := by
  classical
  let f (z : V) : ℝ := if z ∈ D then 1 else 0
  have hsum (a : V) (ha : a ∈ Y) :
      (∑ g : G, f (g.val a)) = (Fintype.card G : ℝ) * (D.card / (Y.card : ℝ)) := by
    let act (g : G) : ↥Y := ⟨g.val a, hp _ g.property a ha⟩
    have hbal : Conjugation.Balanced act := by
      intro b c
      obtain ⟨h,hh,he⟩ := ht b.val b.property c.val c.property
      refine ⟨Equiv.mulLeft (⟨h,hh⟩ : G), fun g => ?_⟩
      constructor
      · intro hgb
        exact Subtype.ext ((congrArg h (congrArg Subtype.val hgb)).trans he)
      · intro hgc
        exact Subtype.ext (h.injective ((congrArg Subtype.val hgc).trans he.symm))
    have hs : (∑ z : ↥Y, f z.val) = (D.card : ℝ) := by
      rw [univ_eq_attach, sum_attach]
      simp only [f, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hD,
        sum_const, nsmul_eq_mul, mul_one]
    have h := Conjugation.sum_balanced hbal (fun z => f z.val)
    rw [hs, Fintype.card_coe] at h
    exact h
  by_contra! hall
  have hbad : (∑ _g : G, (1 : ℝ)) ≤ ∑ g : G, (f (g.val u) + f (g.val v)) := by
    apply sum_le_sum
    intro g _
    by_cases h : g.val u ∈ D
    · unfold f
      rw [ite_eq_left h]
      split <;> norm_num
    · have h' : g.val v ∈ D := hall g.val g.property h
      simp [f,h,h']
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one, sum_add_distrib,
      hsum u hu, hsum v hv] at hbad
  have hG : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hY : 0 < (Y.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨u,hu⟩)
  have hsize : 2 * (D.card : ℝ) < Y.card := by exact_mod_cast hsmall
  have hhalf : (D.card : ℝ) / Y.card < 1/2 := (div_lt_iff₀ hY).mpr (by linarith)
  linarith only [hbad,mul_lt_mul_of_pos_left hhalf hG]

omit [Fintype V] in

theorem stable_image (G : Subgroup (Equiv.Perm V)) (u : V) (B : Finset V)
    (hi : ∀ g ∈ G, g u = u → ∀ a ∈ B, g a ∈ B)
    {g k : Equiv.Perm V} (hg : g ∈ G) (hk : k ∈ G) (hfix : k (g u) = g u)
    {z : V} (hz : z ∈ B.image g) : k z ∈ B.image g := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  have hbase : (g⁻¹ * (k*g)) u = u := by
    change g.symm (k (g u)) = u
    rw [hfix, Equiv.symm_apply_apply]
  have hmem := hi _ (G.mul_mem (G.inv_mem hg) (G.mul_mem hk hg)) hbase a ha
  exact mem_image.mpr ⟨_,hmem,g.apply_symm_apply (k (g a))⟩

theorem amplify (G : Subgroup (Equiv.Perm V)) (Y : Finset V)
    (hp : ∀ g ∈ G, ∀ a ∈ Y, g a ∈ Y)
    (ht : ∀ a ∈ Y, ∀ b ∈ Y, ∃ g ∈ G, g a = b)
    (u : V) (hu : u ∈ Y) (B : Finset V) (hb : B.Nonempty)
    (hsub : B ⊆ Y.erase u)
    (hi : ∀ g ∈ G, g u = u → ∀ a ∈ B, g a ∈ B)
    (m : ℕ) (hn : 4*m < Y.card) :
    ∃ A U : Finset V, A ⊆ Y ∧ A.card = m ∧ U ⊆ Y \ A ∧ m ≤ U.card ∧
      U.card ≤ m * B.card ∧ ∀ g ∈ G, (∀ a ∈ A, g a = a) → ∀ z ∈ U, g z ∈ U := by
  induction m with
  | zero => exact ⟨∅,∅,by simp⟩
  | succ m ih =>
    obtain ⟨A,U,hA,hAc,hU,hlower,hupper,hstable⟩ := ih (by omega)
    obtain ⟨v,hv⟩ := hb
    obtain ⟨hne,hvY⟩ := mem_erase.mp (hsub hv)

    obtain ⟨D,hD,hDc⟩ := exists_subset_card_eq hlower
    have hDY : D ⊆ Y := fun _ hz => (mem_sdiff.mp (hU (hD hz))).1
    have hsize : 2 * (A ∪ D).card < Y.card := by
      have hsum := card_union_le A D
      omega
    obtain ⟨g,hg,htail,hhead⟩ :=
      avoid_pair G Y hp ht hu hvY (A ∪ D) (union_subset hA hDY) hsize
    have hgu : g u ∉ A := fun h => htail (mem_union_left _ h)
    have hgv : g v ∉ D := fun h => hhead (mem_union_right _ h)
    let A' := insert (g u) A
    let U' := (U ∪ B.image g) \ A'
    have hUY : U ∪ B.image g ⊆ Y := by
      apply union_subset
      · exact fun _ hz => (mem_sdiff.mp (hU hz)).1
      · intro z hz
        obtain ⟨b,hb',rfl⟩ := mem_image.mp hz
        exact hp g hg b (mem_erase.mp (hsub hb')).2
    refine ⟨A',U',insert_subset (hp g hg u hu) hA,?_,?_,?_,?_,?_⟩
    · unfold A'
      rw [card_insert_of_notMem hgu, hAc]
    · intro z hz
      exact mem_sdiff.mpr ⟨hUY (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩
    · have hincl : insert (g v) D ⊆ U' := by
        apply insert_subset
        · refine mem_sdiff.mpr ⟨mem_union_right _ (mem_image_of_mem g hv),?_⟩
          intro h
          rcases mem_insert.mp h with he | ha
          · exact hne (g.injective he)
          · exact hhead (mem_union_left _ ha)
        · intro z hz
          refine mem_sdiff.mpr ⟨mem_union_left _ (hD hz),?_⟩
          intro h
          rcases mem_insert.mp h with he | ha
          · exact htail (mem_union_right _ (he ▸ hz))
          · exact (mem_sdiff.mp (hU (hD hz))).2 ha
      have hc := card_le_card hincl
      rwa [card_insert_of_notMem hgv, hDc] at hc
    · rw [Nat.succ_mul]
      exact (card_le_card (sdiff_subset : U' ⊆ U ∪ B.image g)).trans
        ((card_union_le _ _).trans (Nat.add_le_add hupper card_image_le))
    · intro k hk hfix z hz
      obtain ⟨hzU,hzA⟩ := mem_sdiff.mp hz
      refine mem_sdiff.mpr ⟨?_,?_⟩
      · rcases mem_union.mp hzU with h | h
        · exact mem_union_left _ (hstable k hk (fun a ha => hfix a (mem_insert_of_mem ha)) z h)
        · exact mem_union_right _
            (stable_image G u B hi hg hk (hfix _ (mem_insert_self _ _)) h)
      · intro h
        have he : k z = z := k.injective (hfix _ h)
        exact hzA (he ▸ h)

end Fourteen

end

section

namespace Fourteen
open Finset
noncomputable section

def cost (a n : ℕ) := 2^a * n^9

lemma cost_smaller {a n m : ℕ} (h : m < n) : cost a m < cost a n :=
  Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h (by decide : 9 ≠ 0)) (by positivity)

lemma cost_half {a b n m : ℕ} (hn : 0 < n) (hb : b ≤ a+8) (h : 2*m ≤ n) :
    cost b m < cost a n := by
  by_cases hm : m = 0
  · subst m
    change 0 < 2^a * n^9
    positivity
  calc
    cost b m ≤ 2^(a+8) * m^9 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
    _ < 2^(a+9) * m^9 := Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)) (by positivity)
    _ = 2^a * (2*m)^9 := by rw [pow_add,mul_pow,mul_assoc]
    _ ≤ cost a n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

lemma cost_size (a n f k : ℕ) (hn : 1 ≤ n) (hf : 1 ≤ f)
    (h : cost a n ≤ cost 0 f) (hk : 100000000 * Real.log f ≤ (k:ℝ)) :
    (a:ℝ) ≤ 1000 * Real.log f ∧ 100000*a ≤ k := by
  have hf' : (1:ℝ) ≤ f := by exact_mod_cast hf
  have hlog := Real.log_nonneg hf'
  have hnat : 2^a ≤ f^9 := by
    have ha : 2^a ≤ cost a n := Nat.le_mul_of_pos_right _ (by positivity)
    simpa [cost] using ha.trans h
  have hreal : (2:ℝ)^a ≤ (f:ℝ)^9 := by exact_mod_cast hnat
  have ht := Real.log_le_log (by positivity) hreal
  rw [Real.log_pow,Real.log_pow] at ht
  have hl : (1:ℝ)/2 ≤ Real.log 2 := by
    have hb := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at hb
    linarith only [hb]
  have ha : (a:ℝ) ≤ 1000 * Real.log f := by
    push_cast at ht
    linarith only [hlog,ht,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg a)]
  exact ⟨ha,by exact_mod_cast (show (100000:ℝ)*a ≤ k by linarith only [ha,hk])⟩

lemma cube_bound (k f : ℕ) (hf : (k:ℝ) ≤ (f:ℝ)^((1:ℝ)/3)) : k^3 ≤ f := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg k) hf 3
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg f),
    show (1:ℝ)/3*(↑(3:ℕ):ℝ) = 1 by norm_num,Real.rpow_one] at h
  exact_mod_cast h

lemma gap_size (k f : ℕ) (hk : 100000000 ≤ k) (hf : k^3 ≤ f) :
    (k:ℝ)^2 < (f:ℝ)^((9999:ℝ)/10000) := by
  have hk' : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  calc
    (k:ℝ)^2 = (k:ℝ)^((2:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
    _ < (k:ℝ)^(((3:ℕ):ℝ)*((9999:ℝ)/10000)) :=
      Real.rpow_lt_rpow_of_exponent_lt hk' (by norm_num)
    _ = ((k:ℝ)^3)^((9999:ℝ)/10000) := by
      rw [Real.rpow_mul (Nat.cast_nonneg k),Real.rpow_natCast]
    _ ≤ (f:ℝ)^((9999:ℝ)/10000) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hf) (by norm_num)

theorem minimize {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finset V → Finset V → Prop) (F : Finset V) (h : P ∅ F) :
    ∃ X Y, P X Y ∧ ∀ A B, P A B → cost X.card Y.card ≤ cost A.card B.card := by
  classical
  let s := (univ : Finset (Finset V × Finset V)).filter (fun q => P q.1 q.2)
  obtain ⟨⟨X,Y⟩,hm,hmin⟩ := exists_min_image s
    (fun q => cost q.1.card q.2.card) ⟨(∅,F),mem_filter.mpr ⟨mem_univ _,h⟩⟩
  exact ⟨X,Y,(mem_filter.mp hm).2,fun A B hp => hmin (A,B) (mem_filter.mpr ⟨mem_univ _,hp⟩)⟩

end
end Fourteen

end

end BabaiDiameter

namespace BabaiDiameter

section

namespace Fourteen
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
    {J : Finset V → Subgroup (Equiv.Perm V)} {X Y Z F : Finset V} {k : ℕ}

def descends (J : Finset V → Subgroup (Equiv.Perm V)) : Prop :=
  ∀ X T, J (X ∪ T) ≤ pin (J X) T

def gap (J : Finset V → Subgroup (Equiv.Perm V)) (F : Finset V) (k : ℕ) : Prop :=
  ∀ X ⊆ F, 4*X.card ≤ 3*k → ∀ U ⊆ F \ X, k-X.card ≤ U.card →
    invariant (J X) U → k^2 < U.card

omit [Fintype V] in
lemma pin_union {G : Subgroup (Equiv.Perm V)} :
    pin G (X ∪ Z) ≤ pin (pin G X) Z := by
  intro g hg
  obtain ⟨h,hf⟩ := mem_pin.mp hg
  exact mem_pin.mpr ⟨mem_pin.mpr ⟨h,fun a ha => hf a (mem_union_left _ ha)⟩,
    fun a ha => hf a (mem_union_right _ ha)⟩

omit [Fintype V] in
lemma rem_subset {T U : Finset V} (hy : Y ⊆ F \ X) (hu : U ⊆ Y \ T) :
    U ⊆ F \ (X ∪ T) := by
  intro z hz
  obtain ⟨ha,hb⟩ := mem_sdiff.mp (hu hz)
  obtain ⟨hc,hd⟩ := mem_sdiff.mp (hy ha)
  exact mem_sdiff.mpr ⟨hc,fun h => (mem_union.mp h).elim hd hb⟩

theorem exclude_small (hj : descends J) (hgap : gap J F k) (hk : 100 ≤ k)
    (hx : X ⊆ F) (ha : 100000*X.card ≤ k) (hy : Y ⊆ F \ X)
    (hn : k^2 < Y.card) (hi : invariant (J X) Y) (hz : Z ⊆ Y) (hs : Z.card ≤ 7)
    (ht : moves (pin (J X) Z) (Y \ Z))
    (u : V) (hu : u ∈ Y \ Z) (B : Finset V) (hb : B.Nonempty)
    (hsub : B ⊆ (Y \ Z).erase u)
    (hstab : ∀ g ∈ pin (J X) Z, g u = u → ∀ a ∈ B, g a ∈ B) :
    k ≤ B.card := by
  by_contra! hsmall
  let m := (k+1)/2
  have hroom : 4*m < (Y \ Z).card := by
    rw [card_sdiff_of_subset hz]
    have hsq : 100*k ≤ k^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hk
    unfold m
    omega
  obtain ⟨A,U,hA,hc,hU,hl,hh,hpres⟩ :=
    amplify _ _ (pin_invariant hi Z) ht u hu B hb hsub hstab m hroom
  let T := Z ∪ A
  have hty : T ⊆ Y := union_subset hz (hA.trans sdiff_subset)
  have hxf : X ∪ T ⊆ F := union_subset hx (hty.trans (hy.trans sdiff_subset))
  have hA' : A ⊆ X ∪ T := subset_union_right.trans subset_union_right
  have hm : m ≤ (X ∪ T).card := hc ▸ card_le_card hA'
  have hcap : 4*(X ∪ T).card ≤ 3*k := by
    have hu' := card_union_le X T
    have ht' : T.card ≤ Z.card + A.card := card_union_le _ _
    unfold m at hc
    omega
  have hsU : U ⊆ Y \ T := by
    intro x h
    obtain ⟨hyz,hna⟩ := mem_sdiff.mp (hU h)
    obtain ⟨hy',hnz⟩ := mem_sdiff.mp hyz
    exact mem_sdiff.mpr ⟨hy',fun h => (mem_union.mp h).elim hnz hna⟩
  have hlow : k - (X ∪ T).card ≤ U.card := by
    unfold m at hm hl
    omega
  have hp : invariant (J (X ∪ T)) U := by
    intro g hg
    obtain ⟨hg',hfix⟩ := mem_pin.mp (pin_union (X:=Z) (Z:=A) (hj X T hg))
    exact hpres g hg' hfix
  have hbad := hgap (X ∪ T) hxf hcap U (rem_subset hy hsU) hlow hp
  have hm' : m ≤ k := by unfold m; omega
  exact hbad.not_ge (hh.trans ((Nat.mul_le_mul hm' hsmall.le).trans_eq (sq k).symm))

end
end Fourteen

end

end BabaiDiameter
