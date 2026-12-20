import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Enumeration
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.IntegralBounds

/- Finite comparisons for the profile tests and encoded rate coefficients. -/

noncomputable section
open scoped BigOperators Classical
open Finset Filter
open Conjectures.QuadraticPrimes.LpfBaselineAux
open Conjectures.QuadraticPrimes.LpfBaselineRootPhases
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Conjectures.QuadraticPrimes.RedAForcedClass
open Conjectures.QuadraticPrimes.RedAForcedSieve
open Conjectures.QuadraticPrimes.RedASquarefreeMod
open Conjectures.QuadraticPrimes.RedASquarefreeSieve
open Conjectures.QuadraticPrimes.RedASquarefreeChebyshev

namespace Conjectures.QuadraticPrimes.MarkedCofactor

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Aero

abbrev Field := ℕ → ℕ → ℝ

def blade (M : Field) : Prop :=
  (∀ p q, M p q = M q p) ∧ (∀ p, M p p = 0) ∧ (∀ p q, 0 ≤ M p q)

def dot (A : Parts) (f y : ℕ → ℝ) := ∑ p ∈ A, f p * y p

def fee (A : Parts) (M : Field) (y : ℕ → ℝ) :=
  (∑ p ∈ A, y p * dot A (M p) y) / 2

def slope (A : Parts) (M : Field) (f y : ℕ → ℝ) (p : ℕ) :=
  f p - dot A (M p) y

def slide (y : ℕ → ℝ) (i j : ℕ) (d : ℝ) : ℕ → ℝ :=
  fun p => y p + (if i=p then d else 0) - (if j=p then d else 0)

variable {A : Parts} {M : Field} {i j : ℕ} {f y : ℕ → ℝ} {d : ℝ}

lemma dot_slide (hi : i ∈ A) (hj : j ∈ A) (f y : ℕ → ℝ) (d : ℝ) :
    dot A f (slide y i j d) = dot A f y + f i * d - f j * d := by
  simp only [dot,slide,mul_sub,mul_add,mul_ite,mul_zero,sum_sub_distrib,sum_add_distrib,
    sum_ite_eq,ite_eq_left hi,ite_eq_left hj]

lemma fee_slide (hM : blade M) (hi : i ∈ A) (hj : j ∈ A) (y : ℕ → ℝ) (d : ℝ) :
    fee A M (slide y i j d) =
      fee A M y + (dot A (M i) y - dot A (M j) y)*d - M i j*d^2 := by
  let v := slide y i j d
  let z := fun p => dot A (M p) y
  have h₁ : (∑ p ∈ A, v p * dot A (M p) v) =
      dot A z v + dot A (M i) v * d - dot A (M j) v * d := by
    simp only [dot,sum_mul,←sum_add_distrib,←sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    change v p * dot A (M p) v = z p * v p + M i p * v p * d - M j p * v p * d
    dsimp only [v,z]
    rw [dot_slide hi hj,hM.1 p i,hM.1 p j]
    ring
  have h₂ : (∑ p ∈ A, y p * dot A (M p) y) = dot A z y := by
    exact sum_congr rfl fun p _ => mul_comm _ _
  unfold fee
  rw [h₁,h₂]
  unfold v
  rw [dot_slide hi hj,dot_slide hi hj,dot_slide hi hj,hM.2.1,hM.2.1,hM.1 j i]
  unfold z
  ring

lemma slide_better (hM : blade M) (hi : i ∈ A) (hj : j ∈ A) (hd : 0 ≤ d)
    (h : slope A M f y j ≤ slope A M f y i) :
    dot A f y - fee A M y ≤ dot A f (slide y i j d) - fee A M (slide y i j d) := by
  rw [dot_slide hi hj,fee_slide hM hi hj]
  unfold slope at h
  linarith only [mul_le_mul_of_nonneg_right h hd,mul_nonneg (hM.2.2 i j) (sq_nonneg d)]

end Aero
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Aero

variable {A : Parts} {M : Field} {i j : ℕ} {f y : ℕ → ℝ}

def middle (A : Parts) (y : ℕ → ℝ) :=
  A.filter (fun p => 0 < y p ∧ y p < 1)

def cube (A : Parts) (y : ℕ → ℝ) := ∀ p ∈ A, 0 ≤ y p ∧ y p ≤ 1

lemma move_one (hM : blade M) (hy : cube A y)
    (hi : i ∈ middle A y) (hj : j ∈ middle A y) (hne : i ≠ j)
    (hs : slope A M f y j ≤ slope A M f y i) :
    ∃ v : ℕ → ℝ, cube A v ∧ (∑ p ∈ A, v p) = ∑ p ∈ A, y p ∧
      (middle A v).card < (middle A y).card ∧ dot A f y - fee A M y ≤ dot A f v - fee A M v := by
  obtain ⟨hi',hi₁,hi₂⟩ := mem_filter.mp hi
  obtain ⟨hj',hj₁,hj₂⟩ := mem_filter.mp hj
  let d := min (1-y i) (y j)
  let v := slide y i j d
  have hd : 0 < d := lt_min (sub_pos.mpr hi₂) hj₁
  have ha : d ≤ 1-y i := min_le_left ..
  have hb : d ≤ y j := min_le_right ..
  have vi : v i = y i+d := by simp [v,slide,hne.symm]
  have vj : v j = y j-d := by simp [v,slide,hne]
  have vn (p : ℕ) (hp : p ≠ i) (hq : p ≠ j) : v p = y p := by
    simp [v,slide,hp.symm,hq.symm]
  refine ⟨v,?_,?_,card_lt_card ⟨?_,?_⟩,slide_better hM hi' hj' hd.le hs⟩
  · intro p hp
    by_cases h₁ : p = i
    · rw [h₁,vi]
      exact ⟨(add_pos hi₁ hd).le, by linarith only [ha]⟩
    by_cases h₂ : p = j
    · rw [h₂,vj]
      exact ⟨sub_nonneg.mpr hb,(sub_le_self _ hd.le).trans hj₂.le⟩
    rw [vn p h₁ h₂]
    exact hy p hp
  · simpa only [v,dot,one_mul,add_sub_cancel_right] using dot_slide hi' hj' (fun _ => 1) y d
  · intro p hp
    by_cases h₁ : p = i
    · exact h₁.symm ▸ hi
    by_cases h₂ : p = j
    · exact h₂.symm ▸ hj
    simpa only [middle,mem_filter,vn p h₁ h₂] using hp
  · intro hx
    have ht := (mem_filter.mp (hx hi)).2.2
    have hu := (mem_filter.mp (hx hj)).2.1
    rw [vi] at ht
    rw [vj] at hu
    exact (not_lt_of_ge (le_refl d)) (lt_min (by linarith only [ht]) (by linarith only [hu]))

theorem balance (hM : blade M) (hy : cube A y) (f : ℕ → ℝ) :
    ∃ v : ℕ → ℝ, cube A v ∧ (∑ p ∈ A, v p) = ∑ p ∈ A, y p ∧
      (middle A v).card ≤ 1 ∧ dot A f y - fee A M y ≤ dot A f v - fee A M v := by
  suffices ∀ n : ℕ, ∀ z : ℕ → ℝ, cube A z → (middle A z).card ≤ n →
      ∃ v : ℕ → ℝ, cube A v ∧ (∑ p ∈ A, v p) = ∑ p ∈ A, z p ∧
        (middle A v).card ≤ 1 ∧ dot A f z - fee A M z ≤ dot A f v - fee A M v from
    this _ y hy le_rfl
  intro n
  induction n with
  | zero => exact fun z hz h => ⟨z,hz,rfl,by omega,le_rfl⟩
  | succ n ih =>
    intro z hz h
    by_cases hc : (middle A z).card ≤ 1
    · exact ⟨z,hz,rfl,hc,le_rfl⟩
    obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp (lt_of_not_ge hc)
    have larger := le_total (slope A M f z p) (slope A M f z q)
    obtain ⟨w,hw,he,hm,hg⟩ := larger.elim (move_one hM hz hq hp hne.symm) (move_one hM hz hp hq hne)
    obtain ⟨v,hv,he',hm',hg'⟩ := ih w hw (by omega)
    exact ⟨v,hv,he'.trans he,hm',hg.trans hg'⟩

end Aero
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Aero

variable {A T : Parts} {M : Field} {p : ℕ} {y : ℕ → ℝ}

def tip (A T : Parts) (p : ℕ) (a : ℝ) (y : ℕ → ℝ) :=
  T ⊆ A ∧ p ∈ A \ T ∧ 0 ≤ a ∧ a ≤ 1 ∧
    (∀ q ∈ A, y q = (if q ∈ T then 1 else 0) + (if q=p then a else 0))

lemma tip_exists (hy : cube A y) (ha : A.Nonempty) (hm : (middle A y).card ≤ 1) :
    ∃ T p, tip A T p (y p) y := by
  have hu : ∃ p ∈ A, ∀ q ∈ middle A y, q = p := by
    rcases (middle A y).eq_empty_or_nonempty with h|⟨p,hp⟩
    · obtain ⟨p,hp⟩ := ha
      exact ⟨p,hp,by simp [h]⟩
    exact ⟨p,(mem_filter.mp hp).1,fun q h => card_le_one.mp hm _ h _ hp⟩
  obtain ⟨p,hp,h⟩ := hu
  let T := (A.erase p).filter (fun q => y q = 1)
  refine ⟨T,p,(filter_subset ..).trans (erase_subset ..),mem_sdiff.mpr ⟨hp,by simp [T]⟩,
    (hy p hp).1,(hy p hp).2,?_⟩
  intro q hq
  by_cases e : q = p
  · subst q
    simp [T]
  have hs : y q = 0 ∨ y q = 1 := by
    by_contra! hc
    exact e (h q (mem_filter.mpr ⟨hq,lt_of_le_of_ne (hy q hq).1 (Ne.symm hc.1),
      lt_of_le_of_ne (hy q hq).2 hc.2⟩))
  rcases hs with hs|hs <;> simp [T,hs,hq,e]

lemma tip.dot {a : ℝ} (h : tip A T p a y) (f : ℕ → ℝ) :
    Aero.dot A f y = (∑ q ∈ T, f q) + f p * a := by
  obtain ⟨ht,hp,_,_,he⟩ := h
  unfold Aero.dot
  have hh : A.filter (fun q => q ∈ T) = T := by
    ext q
    simp only [mem_filter,and_iff_right_of_imp fun h => ht h]
  rw [sum_congr rfl (fun q hq => congrArg (f q * ·) (he q hq))]
  simp only [mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,←sum_filter,hh]
  rw [show A.filter (fun q => q=p) = {p} from by
    ext q
    simp only [mem_filter,mem_singleton]
    exact and_iff_right_of_imp (fun h => h.symm ▸ (mem_sdiff.mp hp).1)]
  rw [sum_singleton]

lemma tip.sum {a : ℝ} (h : tip A T p a y) :
    (∑ q ∈ A, y q) = (T.card:ℝ)+a := by
  simpa only [Aero.dot,one_mul,sum_const,nsmul_eq_mul,mul_one] using h.dot (fun _ => 1)

lemma tip.fee {a : ℝ} (h : tip A T p a y) (hm : blade M) :
    Aero.fee A M y = (∑ i ∈ T, ∑ j ∈ T, M i j) / 2 + (∑ i ∈ T, M p i)*a := by
  have he : (∑ i ∈ A, y i * Aero.dot A (M i) y) =
      Aero.dot A (fun i => Aero.dot A (M i) y) y := sum_congr rfl fun i _ => mul_comm _ _
  rw [Aero.fee,he,h.dot]
  simp only [h.dot,sum_add_distrib,←sum_mul,hm.2.1,zero_mul,add_zero]
  rw [show (∑ i ∈ T, M i p) = ∑ i ∈ T, M p i from sum_congr rfl fun i _ => hm.1 i p]
  ring

end Aero
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Aero

def unitPair (i j : ℕ) := [min i j,max i j]

def toll (D : Support) (W : Angle) (U : List ℕ) := if U ∈ D then W U else 0

def adjust (D : Support) (W : Angle) (i j : ℕ) := toll D W (unitPair i j)

def stripe (f : ℕ → ℕ) (M : ℕ → ℕ → ℤ) : Field :=
  fun p q => if p=q then 0 else M (f p) (f q)

def good (D : Support) (W : Angle) :=
  ∀ L ∈ D, 0 ≤ W L ∧ (W L ≠ 0 → L.length = 2)

variable {D : Support} {W : Angle} {A : Parts} {p q : ℕ} {M : Field}

lemma good.blade (h : good D W) (f : ℕ → ℕ) : blade (stripe f (adjust D W)) := by
  refine ⟨fun p q => ?_,fun p => by simp [stripe],fun p q => ?_⟩
  · simp only [stripe,adjust,unitPair,min_comm (f q) (f p),max_comm (f q) (f p),eq_comm (a := q) (b := p)]
  simp only [stripe,adjust,toll]
  split
  · exact le_rfl
  split
  next he => exact_mod_cast (h _ he).1
  simp

lemma fee_insert (hM : blade M) (hp : p ∉ A) (y : ℕ → ℝ) :
    fee (insert p A) M y = fee A M y + y p * dot A (M p) y := by
  have he (q : ℕ) : dot (insert p A) (M q) y = M q p * y p + dot A (M q) y := by
    rw [dot,sum_insert hp,dot]
  have he' : (∑ q ∈ A, y q * (M q p * y p)) = y p * dot A (M p) y := by
    rw [dot,mul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [hM.1 q p]
    ring
  simp only [fee,sum_insert hp,he,hM.2.1,zero_mul,mul_add,sum_add_distrib,he']
  ring

lemma key_singleton (f : ℕ → ℕ) (p : ℕ) : key f {p} = [f p] := by
  simp [key]

lemma key_pair (f : ℕ → ℕ) (hne : p ≠ q) :
    key f {p,q} = unitPair (f p) (f q) := by
  rcases le_total (f p) (f q) with h|h
  · rw [key_min f (by simpa) (by simpa),key_singleton,unitPair,min_eq_left h,max_eq_right h]
  rw [show ({p,q}:Parts) = {q,p} from pair_comm ..,
    key_min f (by simpa using hne.symm) (by simpa),key_singleton,unitPair,min_eq_right h,max_eq_left h]

lemma single_sum (A : Parts) (v : Parts → ℝ) (h : ∀ T ⊆ A, T.card ≠ 1 → v T = 0) :
    (∑ T ∈ A.powerset, v T) = ∑ q ∈ A, v {q} := by
  let I := A.image (fun p => ({p} : Parts))
  have hi : I ⊆ A.powerset := by
    intro T ht
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
    exact mem_powerset.mpr (singleton_subset_iff.mpr hq)
  rw [← sum_subset hi (f:=v) (by
    intro T ht hh
    have hT := mem_powerset.mp ht
    apply h T hT
    intro hc
    obtain ⟨q,rfl⟩ := card_eq_one.mp hc
    exact hh (mem_image.mpr ⟨q,hT (mem_singleton_self _),rfl⟩))]
  exact sum_image (by intro a _ b _ he;simpa using he)

end Aero
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Aero

variable {D : Support} {W : Angle}

lemma good.zero (hw : good D W) {L : List ℕ} (h : L.length ≠ 2) :
    toll D W L = 0 := by
  by_cases he : L ∈ D
  · rw [toll,ite_eq_left he]
    exact by_contra fun hn => h ((hw _ he).2 hn)
  exact ite_eq_right he

lemma fee_sum (hw : good D W) (A : Parts) (f : ℕ → ℕ) (y : ℕ → ℝ) :
    fee A (stripe f (adjust D W)) y =
      ∑ T ∈ A.powerset, (toll D W (key f T):ℝ)*mon y T := by
  induction A using Finset.induction_on with
  | empty =>
    have hh := hw.zero (L := key f ∅) (by simp [key_length])
    simp [fee,hh]
  | @insert p A hp ih =>
    rw [fee_insert (hw.blade f) hp,sum_powerset_insert hp,ih]
    congr 1
    rw [single_sum A _ (by
      intro T ht h
      have hp' : p ∉ T := fun hh => hp (ht hh)
      rw [hw.zero (by rw [key_length,card_insert_of_notMem hp'];omega),Int.cast_zero,zero_mul])]
    rw [dot,mul_sum]
    refine sum_congr rfl fun q hq => ?_
    have hne : p ≠ q := fun h => hp (h.symm ▸ hq)
    rw [stripe,ite_eq_right hne,key_pair f hne,mon,prod_insert (by simpa),prod_singleton]
    unfold adjust
    ring

def due (D : Support) (W : Angle) (u : UnitLen) (X : ℕ) (A : Parts) :=
  fee A (stripe (fun p => label u (score X p)) (adjust D W)) (fraction u X)

def quoteAt (A : Parts) (n : ℕ) (a : Menu) (z : ℝ) :=
  ∑ T ∈ A.powerset, ∑ r ∈ range (n+1), a r T * z^r

lemma due_nn (hw : good D W) (u : UnitLen) (X : ℕ) (A : Parts) : 0 ≤ due D W u X A := by
  rw [due,fee_sum hw]
  refine sum_nonneg fun T _ => mul_nonneg ?_ (prod_nonneg fun p _ => (fraction_range u X p).1)
  unfold toll
  split
  next h => exact_mod_cast (hw _ h).1
  simp

lemma quoteAt_eq (hw : good D W) (u : UnitLen) (X n : ℕ) (P : ℕ → Bank) (A : Parts) (z : ℝ) :
    quoteAt A n (figure u X D P W) z =
      priceAt n (combined D P (profileKey u X A)) u X A z - due D W u X A := by
  have eq (T : Parts) :
      (∑ r ∈ range (n+1), figure u X D P W r T * z^r) =
      (∑ r ∈ range (n+1), menu u X D P r T * z^r) -
        (toll D W (profileKey u X T):ℝ) * mon (fraction u X) T := by
    by_cases h : profileKey u X T ∈ D
    · simp only [sum_range_succ',figure,menu,toll,ite_eq_left h,Nat.succ_ne_zero,
        ite_false,add_zero,ite_true,pow_zero,mul_one]
      ring
    simp [figure,menu,toll,h]
  rw [priceAt_sum,due,fee_sum hw,quoteAt]
  simp only [eq,sum_sub_distrib]
  rw [sum_comm]
  simp only [← sum_mul,column_sum]
  rfl

end Aero
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Aero

open Screen
abbrev Ang := ℕ → ℕ → ℤ

def bill (M : Ang) (U : List ℕ) (i : ℕ) := (U.map (M i)).sum

def twice (M : Ang) (U : List ℕ) := (U.map fun i => bill M U i - M i i).sum

def reserve (R : ℕ → Plane) (M : Ang) (U : List ℕ) (r : ℕ) : Plane :=
  ⟨2*((R r).base + (U.map (R r).slope).sum) + (if r=0 then 1-twice M U else 0),
    fun _ => 0⟩

def drift (R : ℕ → Plane) (M : Ang) (U : List ℕ) (i r : ℕ) :=
  2*((R r).slope i - (if r=0 then bill M U i else 0))

variable {A T : Parts} {M : Ang} {f : ℕ → ℕ} {p : ℕ} {y : ℕ → ℝ} {a : ℝ}

lemma bill_eq (M : Ang) (f : ℕ → ℕ) (T : Parts) (i : ℕ) :
    (bill M (key f T) i:ℝ) = ∑ q ∈ T, (M i (f q):ℝ) := by
  rw [bill,key_map,Int.cast_sum]

lemma twice_eq (M : Ang) (f : ℕ → ℕ) (T : Parts) :
    (twice M (key f T):ℝ) = ∑ i ∈ T, ∑ j ∈ T, stripe f M i j := by
  rw [twice,key_map,Int.cast_sum]
  apply sum_congr rfl
  intro i hi
  rw [Int.cast_sub,bill_eq]
  have he (j : ℕ) : stripe f M i j = (M (f i) (f j):ℝ) -
      (if i=j then (M (f i) (f j):ℝ) else 0) := by
    unfold stripe
    split <;> simp
  simp only [he,sum_sub_distrib,sum_ite_eq,ite_eq_left hi]

lemma tip.cost (ht : tip A T p a y) (hM : blade (stripe f M)) :
    Aero.fee A (stripe f M) y =
      (twice M (key f T):ℝ)/2 + (bill M (key f T) (f p):ℝ)*a := by
  rw [ht.fee hM,twice_eq,bill_eq]
  congr 2
  exact sum_congr rfl fun i hi =>
    ite_eq_right (show p ≠ i from fun h => (mem_sdiff.mp ht.2.1).2 (h.symm ▸ hi))

lemma reserve_val (n : ℕ) (R : ℕ → Plane) (M : Ang) (f : ℕ → ℕ)
    (T : Parts) (z : ℝ) :
    intercept n (reserve R M (key f T)) z =
      2*(intercept n R z + ∑ q ∈ T, Lift.rate n R (f q) z) + 1 - twice M (key f T) := by
  have aux (r : ℕ) : (↑(reserve R M (key f T) r).base:ℝ) * z^r =
      2*((R r).base*z^r + (∑ q ∈ T, ((R r).slope (f q):ℝ)*z^r)) +
        (if r=0 then (1:ℝ)-twice M (key f T) else 0) := by
    simp only [reserve,key_map,Int.cast_add,Int.cast_mul,Int.cast_sum,Int.cast_ite,
      Int.cast_zero,Int.cast_sub,Int.cast_one,Int.cast_ofNat,←sum_mul]
    split
    next hr => rw [hr,pow_zero]; ring
    ring
  simp only [intercept,aux,sum_add_distrib,←mul_sum,sum_ite_eq',mem_range,
    Nat.zero_lt_succ,ite_true,Lift.rate]
  rw [sum_comm (s := T)]
  ring

lemma drift_val (n : ℕ) (R : ℕ → Plane) (M : Ang) (U : List ℕ) (i : ℕ) (z : ℝ) :
    (∑ r ∈ range (n+1), (drift R M U i r:ℝ)*z^r) =
      2*(Lift.rate n R i z - bill M U i) := by
  simp only [drift,Int.cast_mul,Int.cast_ofNat,Int.cast_sub,Int.cast_ite,Int.cast_zero,
    mul_assoc,←mul_sum,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',mem_range,
    Nat.zero_lt_succ,ite_true,pow_zero,mul_one,Lift.rate]

end Aero
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Aero

open Screen
def wide : ℤ := 2^255

structure Stats (M : Ang) (R : ℕ → Plane) (L : List ℕ) : Prop where
  count : L.length ≤ 17
  base : ∀ r ≤ 5, |(R r).base| ≤ 10^23
  slope : ∀ i ∈ L, ∀ r ≤ 5, |(R r).slope i| ≤ 10^23
  cost : ∀ i j, |M i j| ≤ 10^17

variable {M : Ang} {R : ℕ → Plane} {L U : List ℕ} {i : ℕ}

lemma list17 {f : ℕ → ℤ} {B : ℤ} (hb : 0 ≤ B) (hl : U.length ≤ 17)
    (hf : ∀ j ∈ U, |f j| ≤ B) : |(U.map f).sum| ≤ 17*B := by
  refine (list_bound B f hf).trans (mul_le_mul_of_nonneg_right ?_ hb)
  exact_mod_cast hl

lemma Stats.bill (h : Stats M R L) (hu : U.length ≤ 17) (i : ℕ) :
    |Aero.bill M U i| ≤ 17*10^17 :=
  list17 (by decide) hu (fun j _ => h.cost i j)

lemma Stats.twice (h : Stats M R L) (hu : U.length ≤ 17) :
    |Aero.twice M U| ≤ 17*(17*10^17+10^17) := by
  exact list17 (by decide) hu fun j _ =>
    (abs_sub ..).trans (add_le_add (h.bill hu j) (h.cost j j))

lemma Stats.small (h : Stats M R L) (hu : U.length ≤ 17) (hs : ∀ j ∈ U, j ∈ L)
    (hi : i ∈ L) :
    Small 5 (10^26) (reserve R M U) (drift R M U i) [] := by
  constructor
  · intro r hr
    have ha := list17 (by decide : (0:ℤ) ≤ 10^23) hu (fun j hj => h.slope j (hs j hj) r hr)
    have hb := h.base r hr
    have hc := h.twice hu
    simp only [reserve]
    rw [abs_le] at ha hb hc ⊢
    split <;> omega
  · intro r hr
    have ha := h.slope i hi r hr
    have hb := h.bill hu i
    rw [drift]
    rw [abs_le] at ha hb ⊢
    split <;> omega
  · simp

end Aero
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Aero

open Screen
variable {n : ℕ} {w P l b c e : ℤ} {R : ℕ → Plane} {M : Ang}

def across (n : ℕ) (w P l b : ℤ) (R : ℕ → Plane) (i : ℕ) :=
  Screen.point n w P l b (fun r => (R r).slope i)

lemma point_reserve (n : ℕ) (w P l b : ℤ) (R : ℕ → Plane) (M : Ang) (U : List ℕ) :
    Screen.point n w P l b (fun r => (reserve R M U r).base) =
      2*(Screen.point n w P l b (fun r => (R r).base) + (U.map (across n w P l b R)).sum) +
        (1-twice M U)*(P+P*w)^n := by
  have eq : (∑ r ∈ range (n+1),
      (U.map (R r).slope).sum * ((P+P*w)^(n-r)*(l+b*w)^r)) = (U.map (across n w P l b R)).sum := by
    induction U with
    | nil => simp
    | cons i U ih =>
      simp only [List.map_cons,List.sum_cons,add_mul,sum_add_distrib,ih,across,Screen.point,map_sum_eq]
  simp only [Screen.point,map_sum_eq,reserve,add_mul,mul_assoc,ite_mul,zero_mul,sum_add_distrib,
    ←mul_sum,sum_ite_eq',mem_range,Nat.zero_lt_succ,ite_true,Nat.sub_zero,pow_zero,mul_one]
  rw [eq]

lemma point_drift (n : ℕ) (w P l b : ℤ) (R : ℕ → Plane) (M : Ang) (U : List ℕ) (i : ℕ) :
    Screen.point n w P l b (drift R M U i) =
      2*(across n w P l b R i - bill M U i*(P+P*w)^n) := by
  simp only [across,Screen.point,map_sum_eq,drift,mul_assoc,sub_mul,ite_mul,zero_mul,sum_sub_distrib,
    ←mul_sum,sum_ite_eq',mem_range,Nat.zero_lt_succ,ite_true,Nat.sub_zero,pow_zero,mul_one]

def confirm (n : ℕ) (H P l b c e : ℤ) (R : ℕ → Plane) (M : Ang) (U : List ℕ) (i : ℕ) :=
  let w := 2*H
  let B := P+P*w
  let V := across n w P l b R
  let K := Screen.point n w P l b (fun r => (R r).base)
  let Z := B*(2*(K+(U.map V).sum)+(2-twice M U)*B^n)
  passes H (n+2) (Z + (c+e*w)*(2*(V i - bill M U i*B^n)))

lemma confirm_eq (n : ℕ) (H P l b c e : ℤ) (R : ℕ → Plane) (M : Ang) (U : List ℕ) (i : ℕ) :
    confirm n H P l b c e R M U i =
      passes H (n+2) (Screen.value n H P l b c e (reserve R M U) (drift R M U i) []) := by
  simp only [confirm,Screen.value,List.map_nil,List.sum_nil,add_zero,point_reserve,point_drift]
  congr 1
  ring

end Aero
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Aero

abbrev Twins := List ℕ × List ℕ

def splits : ℕ → List ℕ → List Twins
  | 0,L => [([],L)]
  | _+1,[] => []
  | m+1,i::L =>
      ((splits m L).map fun w => (i::w.1,w.2)) ++
      (((splits (m+1) L).filter fun w => decide (i ∉ w.1)).map fun w => (w.1,i::w.2))

variable {T A : Parts} {p : ℕ} {f : ℕ → ℕ} {m i : ℕ} {L : List ℕ}

lemma peel_min (h : key f A = i::L) (hp : p ∈ A) (he : f p = i) :
    key f (A.erase p) = L := by
  rw [key_erase f hp,h,he,List.erase_cons_head]

lemma peel_key (h : key f A = i::L) (hp : p ∈ T) (he : f p = i) (ht : T ⊆ A) :
    key f T = i :: key f (T.erase p) := by
  have he' := key_min f (notMem_erase p T) (fun q hq => by
    have hs := key_sorted f A
    rw [h] at hs
    have hk := (key_mem f A (f q)).mpr ⟨q,ht (mem_erase.mp hq).2,rfl⟩
    rw [h,List.mem_cons] at hk
    rw [he]
    exact hk.elim (fun e => e.symm.le) ((List.pairwise_cons.mp hs).1 _))
  rw [insert_erase hp,he] at he'
  exact he'

lemma splits_mem (f : ℕ → ℕ) (ht : T ⊆ A) (hc : T.card = m) (he : key f A = L) :
    (key f T,key f (A \ T)) ∈ splits m L := by
  induction L generalizing m A T with
  | nil =>
    have h₁ : A = ∅ := card_eq_zero.mp (by rw [←key_length f A,he];rfl)
    subst A
    have h₂ : T = ∅ := subset_empty.mp ht
    subst T
    simp [← hc,splits,key]
  | cons i L ih =>
    cases m with
    | zero =>
      have hh := card_eq_zero.mp hc
      subst T
      simp [splits,he,show key f ∅ = [] by simp [key]]
    | succ m =>
      rw [splits,List.mem_append]
      by_cases hx : i ∈ key f T
      · left
        obtain ⟨p,hp,ep⟩ := (key_mem f T i).mp hx
        have hm : (T.erase p).card = m := by rw [card_erase_of_mem hp,hc]; omega
        have hm' : A.erase p \ T.erase p = A \ T := by
          ext j
          by_cases hj : j=p
          · subst j; simp [hp]
          simp [hj]
        exact List.mem_map.mpr ⟨_,ih (erase_subset_erase p ht) hm (peel_min he (ht hp) ep),
          by rw [hm',←peel_key he hp ep ht]⟩
      right
      obtain ⟨p,hp,ep⟩ := (key_mem f A i).mp (by rw [he];simp)
      have hn : p ∉ T := fun h => hx ((key_mem f T i).mpr ⟨p,h,ep⟩)
      have hs : T ⊆ A.erase p :=
        fun j hj => mem_erase.mpr ⟨fun h => hn (h ▸ hj),ht hj⟩
      have hm' : A.erase p \ T = (A \ T).erase p := by
        ext j
        simp [and_assoc]
      have hd := peel_key he (mem_sdiff.mpr ⟨hp,hn⟩) ep (sdiff_subset : A \ T ⊆ A)
      exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨ih hs hc (peel_min he hp ep),decide_eq_true hx⟩,
        by rw [hm',←hd]⟩

end Aero
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Aero

variable {A T : Parts} {p m : ℕ} {y : ℕ → ℝ} {a : ℝ}

lemma tip_above (ht : tip A T p 0 y) (hc : T.card = m+1) :
    ∃ U : Parts, ∃ q t, U.card = m ∧ tip A U q t y := by
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < T.card by omega)
  refine ⟨T.erase q,q,1,by rw [card_erase_of_mem hq,hc];omega,
    (erase_subset ..).trans ht.1,mem_sdiff.mpr ⟨ht.1 hq,notMem_erase q T⟩,zero_le_one,le_rfl,?_⟩
  intro i hi
  by_cases h : i=q
  · subst i
    simp [ht.2.2.2.2 _ hi,hq]
  simp [ht.2.2.2.2 _ hi,h]

lemma tip_below (ht : tip A T p 1 y) (hc : T.card+1 = m) (hm : m < A.card) :
    ∃ U : Parts, ∃ q t, U.card = m ∧ tip A U q t y := by
  have hp := mem_sdiff.mp ht.2.1
  have hs : insert p T ⊆ A := insert_subset hp.1 ht.1
  have he : (insert p T).card = m := by rw [card_insert_of_notMem hp.2,hc]
  obtain ⟨q,hq⟩ := card_pos.mp
    (show 0 < (A \ insert p T).card by rw [card_sdiff_of_subset hs,he]; omega)
  refine ⟨insert p T,q,0,he,hs,hq,le_rfl,zero_le_one,?_⟩
  intro i hi
  by_cases h : i=p
  · subst i
    simp [ht.2.2.2.2 _ hi,hp.2]
  simp [ht.2.2.2.2 _ hi,h]

lemma tip_on (hy : cube A y) (hm : (middle A y).card ≤ 1) (hk : m < A.card)
    (hs : (m:ℝ) ≤ ∑ p ∈ A, y p) (hb : (∑ p ∈ A, y p) ≤ m+1) :
    ∃ U : Parts, ∃ q t, U.card = m ∧ tip A U q t y := by
  obtain ⟨T,p,ht⟩ := tip_exists hy (card_pos.mp (Nat.zero_le m |>.trans_lt hk)) hm
  have h₁ := ht.2.2.1
  have h₂ := ht.2.2.2.1
  rw [ht.sum] at hs hb
  rcases lt_trichotomy T.card m with h|h|h
  · have hi : (T.card:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt h
    have he : (T.card:ℝ)+1 = m := by linarith only [hi,hs,h₂]
    rw [show y p = 1 by linarith only [he,hs,h₂]] at ht
    exact tip_below ht (by exact_mod_cast he) hk
  · exact ⟨T,p,_,h,ht⟩
  have hi : (m:ℝ)+1 ≤ T.card := by exact_mod_cast Nat.succ_le_of_lt h
  have he : (T.card:ℝ) = m+1 := by linarith only [hi,hb,h₁]
  rw [show y p = 0 by linarith only [he,hb,h₁]] at ht
  exact tip_above ht (by exact_mod_cast he)

end Aero
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Aero

open Screen
variable {n : ℕ} {P l b c e : ℤ} {R : ℕ → Plane} {t : ℕ → ℤ} {x y z a : ℝ}

lemma solo (hP : 0 < P) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : (l:ℝ)*x+b*y=P*z) (ha : (c:ℝ)*x+e*y=P*a) (hxy : x+y=1)
    (hc : Screen.clear n P l b c e R t []) :
    intercept n R z + a*(∑ r ∈ range (n+1), (t r:ℝ)*z^r) ≤ -1 := by
  have ht : ∀ k ≤ n+1, gate n P l b R k + project n P l b c e t k ≤ 0 := by
    simpa only [Screen.clear,List.map_nil,List.sum_nil,add_zero] using hc
  have h := homogeneous_nonpos hx hy ht
  have h₀ : (P:ℝ)*x+P*y=P*(1:ℝ) := by rw [←mul_add,hxy]
  have hG : homogeneous (n+1) (gate n P l b R) x y =
      (P:ℝ)^(n+1)*(intercept n R z + 1) := by
    unfold gate
    rw [homogeneous_add,homogeneous_project _ _ _ _ _ _ _ _ _ _ _ hz h₀ hxy,
      homogeneous_coeff (Nat.zero_le n) _ _ _ _ _ _ _ _ _ hz h₀ hxy]
    unfold intercept
    ring
  rw [homogeneous_add,hG,homogeneous_project _ _ _ _ _ _ _ _ _ _ _ hz ha hxy] at h
  have hp : (0:ℝ) < P := by exact_mod_cast hP
  apply le_of_mul_le_mul_left _ (pow_pos hp (n+1))
  linarith only [h]

variable {M : Ang} {A T : Parts} {p : ℕ} {f : ℕ → ℕ} {v : ℕ → ℝ}

lemma tip.right (ht : tip A T p a v) (hm : blade (stripe f M))
    (hP : 0 < P) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : (l:ℝ)*x+b*y=P*z) (ha : (c:ℝ)*x+e*y=P*a) (hxy : x+y=1)
    (hc : Screen.clear n P l b c e (reserve R M (key f T)) (drift R M (key f T) (f p)) []) :
    intercept n R z + Aero.dot A (fun q => Lift.rate n R (f q) z) v -
      Aero.fee A (stripe f M) v ≤ -1 := by
  have h := solo hP hx hy hz ha hxy hc
  rw [reserve_val,drift_val] at h
  rw [ht.dot,ht.cost hm]
  linarith only [h]

end Aero
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Aero

open Screen
abbrev den : ℕ := 60000
abbrev target : ℕ := 3132000
def gap (L : List ℕ) := Screen.depth L den target

def residual (L : List ℕ) (a m : ℕ) := (↑(gap L - a - den*m) : ℤ)*3

def browse (R : ℕ → Plane) (M : Ang) (L : List ℕ) (a b m : ℕ) :=
  decide (m < L.length ∧ b+den*m ≤ gap L ∧ gap L ≤ a+den*(m+1)) &&
  (splits m L).all fun u => u.2.dedup.all fun i =>
    confirm 5 wide (den*3:ℤ) a b (residual L a m) (residual L b m) R M u.1 i

variable {R : ℕ → Plane} {M : Ang} {L : List ℕ} {a b m : ℕ} {T A : Parts} {p : ℕ} {f : ℕ → ℕ}

lemma residual_le (L : List ℕ) (a m : ℕ) :
    |residual L a m| ≤ 3*(target:ℤ) := by
  have hh : gap L ≤ target := Nat.sub_le ..
  rw [residual,abs_of_nonneg (by positivity)]
  omega

lemma box (L : List ℕ) (a b m : ℕ) (ha : a ≤ b) (hb : b ≤ gap L) :
    Screen.Scope (den*3:ℤ) a b (residual L a m) (residual L b m) (2*(target:ℤ)*3) := by
  refine ⟨by decide,?_,?_⟩
  · have hh : gap L ≤ target := Nat.sub_le ..
    rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    omega
  have h₁ := residual_le L a m
  have h₂ := residual_le L b m
  omega

lemma browse_clear (h : Stats M R L) (ha : a ≤ b) (hb : b ≤ gap L)
    (hg : browse R M L a b m) (he : key f A = L) (ht : T ⊆ A)
    (hc : T.card = m) (hp : p ∈ A \ T) :
    Screen.clear 5 (den*3:ℤ) a b (residual L a m) (residual L b m)
      (reserve R M (key f T)) (drift R M (key f T) (f p)) [] := by
  have hm : (key f T).length ≤ 17 := by
    rw [key_length]
    exact (card_le_card ht).trans (by rw [← key_length f A,he]; exact h.count)
  have hs : ∀ j ∈ key f T, j ∈ L := by
    intro j hj
    obtain ⟨q,hq,eq⟩ := (key_mem f T j).mp hj
    rw [←he]
    exact (key_mem ..).mpr ⟨q,ht hq,eq⟩
  have hi : f p ∈ L := he ▸ (key_mem f A _).mpr ⟨p,(mem_sdiff.mp hp).1,rfl⟩
  apply clear_of_passes (H := wide) (box L a b m ha hb) (by decide : (0:ℤ) ≤ 10^26)
    (h.small hm hs hi) (by decide +kernel)
  rw [←confirm_eq]
  have hv := List.all_eq_true.mp ((Bool.and_eq_true ..).mp hg).2 _ (splits_mem f ht hc he)
  exact List.all_eq_true.mp hv _ (List.mem_dedup.mpr ((key_mem ..).mpr ⟨p,hp,rfl⟩))

end Aero
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Aero

open Screen
variable {R : ℕ → Plane} {M : Ang} {L : List ℕ} {a b m : ℕ} {T A : Parts} {p : ℕ} {f : ℕ → ℕ}
  {z : ℝ} {v : ℕ → ℝ}

lemma resid_cast (ha : a+den*m ≤ gap L) :
    (residual L a m:ℝ) = ((gap L:ℝ) - a - den*m)*3 := by
  have hb : a ≤ gap L := by omega
  rw [residual,Int.cast_mul,Int.cast_natCast,Nat.cast_sub (show den*m ≤ gap L-a by omega),
    Nat.cast_sub hb,Nat.cast_mul,Int.cast_ofNat]

set_option maxHeartbeats 1200000 in
lemma on_edge (h : Stats M R L) (hg : browse R M L a b m)
    (he : key f A = L) (hc : cube A v) (hm : blade (stripe f M))
    (hd : (gap L:ℝ) = den*((∑ q ∈ A, v q)+3*z))
    (ha : (a:ℝ) ≤ (den:ℝ)*3*z) (hb : (den:ℝ)*3*z ≤ b) :
    intercept 5 R z + dot A (fun q => Lift.rate 5 R (f q) z) v - fee A (stripe f M) v ≤ -1 := by
  have h₁ : a ≤ b := by exact_mod_cast ha.trans hb
  obtain ⟨h₂,h₃,h₄⟩ := of_decide_eq_true ((Bool.and_eq_true ..).mp hg).1
  have h₅ : m < A.card := by rw [← key_length f A,he]; exact h₂
  have h₆ : (b:ℝ)+den*m ≤ gap L := by exact_mod_cast h₃
  have h₇ : (gap L:ℝ) ≤ a+den*(m+1) := by exact_mod_cast h₄
  let g := fun q => Lift.rate 5 R (f q) z
  obtain ⟨w,hw,hw',hj,hk⟩ := balance hm hc g
  have hl : (m:ℝ) ≤ ∑ q ∈ A, w q := by
    rw [hw']
    norm_num [den] at hd hb h₆
    linarith only [hd,hb,h₆]
  have hu : (∑ q ∈ A, w q) ≤ m+1 := by
    rw [hw']
    norm_num [den] at hd ha h₇
    linarith only [hd,ha,h₇]
  obtain ⟨U,q,t,hm',ht⟩ := tip_on hw hj h₅ hl hu
  obtain ⟨i,hi,x,y,hx,hy,hxy,hz⟩ := tile_point (by decide : 0 < 1) ha hb
  have hi' : i=0 := by omega
  subst i
  simp only [Nat.cast_one,Nat.cast_zero,zero_mul,one_mul,zero_add,add_zero,add_sub_cancel] at hz
  rw [←hw',ht.sum,hm'] at hd
  have hh := browse_clear h h₁ (by omega) hg he ht.1 hm' ht.2.1
  have hr : (residual L a m:ℝ)*x + (residual L b m:ℝ)*y =
      ((↑((den:ℤ)*3)):ℝ)*t := by
    rw [resid_cast (by omega : a+den*m ≤ gap L),resid_cast h₃]
    push_cast
    linear_combination 3*((gap L:ℝ)-den*m)*hxy + 3*hd - 3*hz
  have hn : (a:ℝ)*x+b*y = ((↑((den:ℤ)*3)):ℝ)*z := by
    push_cast
    norm_num [den] at hz
    exact hz
  have he' := ht.right hm (by decide : (0:ℤ) < den*3) hx hy hn hr hxy hh
  unfold g at hk
  linarith only [he',hk]

end Aero
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
open Columns.Grid
namespace Screen

def piece (c : ℤ) (v : ℕ → ℤ) : ℕ → ℤ
  | 0 => v 0
  | k+1 => piece c v k + v (k+1) * c^(k+1)

theorem piece_eq (c : ℤ) (v : ℕ → ℤ) (k : ℕ) : piece c v k = block c k v := by
  induction k with
  | zero => simp [piece,block]
  | succ k ih => rw [piece,ih,block,block,sum_range_succ _ (k+1)]

def verifyRow (n d : ℕ) (H A : ℤ) (P : ℕ → Bank) (t : Book) (U : List ℕ) :=
  ((List.range (n+1)).all fun r =>
    let p := P r U
    decide (|p.base| ≤ A) && (List.range (d+1)).all (fun i => decide (|p.slope i| ≤ A))) &&
  decide (Book.entry U t = piece (2*H) (item n U (fun r => P r U)) (lastSlot n d))

def verifyTable (n d : ℕ) (H A : ℤ) (P : ℕ → Bank) (t : Book) (D : Support) :=
  D.all (verifyRow n d H A P t)

variable {n d m : ℕ} {H A : ℤ} {D E : Support} {P : ℕ → Bank} {t : Book}

lemma verify_append (h : verifyTable n d H A P t D) (h' : verifyTable n d H A P t E) :
    verifyTable n d H A P t (D++E) := by
  simp only [verifyTable,List.all_append,Bool.and_eq_true]
  exact ⟨h,h'⟩

theorem verify_ready (hA : 0 ≤ A) (hb : ((m:ℤ)+1)*(2^m*A) < H)
    (hs : Book.sound D d m [] t) (h : verifyTable n d H A P t D) :
    Ready n d m H A D P t := by
  simp only [verifyTable,verifyRow,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    List.mem_range,Nat.lt_succ_iff,piece_eq] at h
  exact ⟨⟨fun L hL r hr => ((h L hL).1 r hr).1,fun L hL r hr => ((h L hL).1 r hr).2⟩,
    hA,hb,hs,fun L hL => (h L hL).2⟩

end Screen
end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Aero
open Screen Packed
def limb : ℤ := 2^95
def member (L : List ℕ) : Bool :=
  decide (L.sum ≤ 30 ∧ L.length ≤ 5 ∧ L.Pairwise (· ≤ ·) ∧ ∀ j ∈ L, 3 ≤ j ∧ j < 31)

lemma member_eq (a : ℤ) (L : List ℕ) :
    (decide (a=0) || member L) = decide (a=0 ∨ L ∈ allKeys) := by
  have h : L ∈ allKeys ↔ L.sum ≤ 30 ∧ L.length ≤ 5 ∧ L.Pairwise (· ≤ ·) ∧ ∀ j ∈ L, 3 ≤ j ∧ j < 31 := by
    rw [allKeys,support,mem_cells,sorted]
    exact ⟨fun ⟨a,b,c,d⟩ => ⟨c,b,a,d⟩, fun ⟨a,b,c,d⟩ => ⟨c,b,a,d⟩⟩
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,member,decide_eq_true_eq,h]

def valid : ℕ → List ℕ → Book → Bool
  | _,_,.leaf => true
  | 0,P,.node a _ => decide (a=0) || member P
  | m+1,P,.node a g => (decide (a=0) || member P) &&
      (List.range 31).all (fun i => valid m (P ++ [i]) (g i))

lemma valid_eq (m : ℕ) (P : List ℕ) (t : Book) :
    valid m P t = Book.sound allKeys 30 m P t := by
  induction m generalizing P t with
  | zero => cases t <;> simp only [valid,Book.sound,member_eq]
  | succ m ih => cases t <;> simp only [valid,Book.sound,member_eq,ih]


def compact (W : Angle) (i j : ℕ) :=
  let U := unitPair i j
  if member U then W U else 0

lemma member_iff (L : List ℕ) : member L ↔ L ∈ allKeys := by
  have h := member_eq 1 L
  simpa using Bool.eq_iff_iff.mp h

lemma compact_eq (W : Angle) : compact W = adjust allKeys W := by
  funext i j
  simp only [compact,adjust,toll,member_iff]

def pureAngle (W : Angle) (D : Support) :=
  D.all fun L => decide (0 ≤ W L ∧ (W L ≠ 0 → L.length=2) ∧ W L ≤ 10^17)

lemma pureAngle_ok {W : Angle} (h : pureAngle W allKeys) :
    good allKeys W ∧ ∀ i j, |compact W i j| ≤ 10^17 := by
  simp only [pureAngle,List.all_eq_true,decide_eq_true_eq] at h
  have hw : good allKeys W := fun L hL => ⟨(h _ hL).1,(h _ hL).2.1⟩
  refine ⟨hw,fun i j => ?_⟩
  rw [compact_eq,adjust,toll]
  split
  next he => rw [abs_of_nonneg (h _ he).1]; exact (h _ he).2.2
  decide

end Aero
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Packed

inductive Register
  | vac
  | node (point plan : ℕ) (next : ℕ → Register)

def Register.row : List ℕ → Register → ℕ × ℕ
  | _,.vac => (0,0)
  | [],.node u v _ => (u,v)
  | k::L,.node _ _ g => row L (g k)

def digits (z i : ℕ) : ℤ :=
  let x := (z >>> (56*i)) % 72057594037927936
  if x < 36028797018963968 then x else (x:ℤ)-72057594037927936

def Register.block (t : Register) (b : Bool) (r : ℕ) (L : List ℕ) : Plane :=
  let off := 1 + (L.length+1) *
    (if b && decide (L.length ≤ 2 ∧ 0 < r) then r+5 else r)
  let f := digits (row L t).1
  ⟨f off,fun i => if i ∈ L then f (off+1+L.idxOf i) else 0⟩

def Register.rates (t : Register) : Rates :=
  ⟨t.block,fun L => digits (row L t).1 0⟩

def decode (c : ℕ) : Guide :=
  if c=0 then .basic else if c<8 then .single c else .linked (c-8)

def Register.plan (t : Register) : Plan :=
  fun L r => decode (((row L t).2 >>> (4*r)) % 16)

def Register.success (t : Register) (D : Support) (v : ℤ) :=
  Passed t.rates t.plan D v

instance (t : Register) (D : Support) (v : ℤ) : Decidable (t.success D v) :=
  inferInstanceAs (Decidable (Passed t.rates t.plan D v))

lemma Register.success.add {t : Register} {D E : Support} {v w : ℤ}
    (h : t.success D v) (h' : t.success E w) : t.success (D++E) (v+w) :=
  Passed.add h h'

end Packed
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Aero

open Screen

def beginAt (lowCase : Bool) (L : List ℕ) : ℕ :=
  max (gap L - den*L.length) (if lowCase then 0 else 86991)

def zone (M : Ang) (R : ℕ → Plane) (L : List ℕ) (a b : ℕ) :=
  ∀ (u : UnitLen) (X : ℕ) (A : Parts), profileKey u X A = L →
    blade (stripe (fun p => label u (score X p)) M) →
    ∀ z : ℝ, 0 ≤ z → L.sum + (∑ p ∈ A, fraction u X p) + 3*z = target/(den:ℝ) →
      (a:ℝ) ≤ (den:ℝ)*3*z → (den:ℝ)*3*z ≤ b →
      priceAt 5 R u X A z - fee A (stripe (fun p => label u (score X p)) M) (fraction u X) ≤ -1

variable {R : ℕ → Plane} {M : Ang} {L : List ℕ} {a b i m : ℕ} {A : Parts} {u : UnitLen} {X : ℕ}
  {z : ℝ}

lemma gap_eq (he : L.sum + (∑ p ∈ A, fraction u X p) + 3*z = target/(den:ℝ))
    (hz : 0 ≤ z) :
    (gap L:ℝ) = (den:ℝ)*((∑ p ∈ A, fraction u X p)+3*z) := by
  have hh : 0 ≤ ∑ p ∈ A, fraction u X p := sum_nonneg fun _ _ => (fraction_range ..).1
  have hs : den*L.sum ≤ target := by
    have hr : (den:ℝ)*L.sum ≤ target := by norm_num [target,den] at he ⊢; linarith only [he,hh,hz]
    exact_mod_cast hr
  rw [gap,Screen.depth,Nat.cast_sub hs,Nat.cast_mul]
  norm_num [target,den] at he ⊢
  linarith only [he]

lemma zone_browse (h : Stats M R L) (ht : browse R M L a b m) : zone M R L a b := by
  intro u X A hL hm z hz he ha hb
  exact on_edge h ht hL (fun q _ => fraction_range u X q) hm (gap_eq he hz) ha hb

lemma zone_regular (h : Stats M R L) (ha : a ≤ b) (hb : b ≤ gap L)
    (ht : run 5 3 den target wide R L a b i) : zone M R L a b := by
  have hs : Small 5 (10^23) R (focus R L i) L := by
    refine ⟨h.base,fun r hr => ?_,h.slope⟩
    rw [focus]
    split
    · exact h.slope _ ‹_› r hr
    decide
  have hn : ((L.length:ℤ)+1)*(2*spreadCost 5 (2*(target:ℤ)*3) (10^23))+
      (2*(target:ℤ)*3)^(5+1) < wide := by
    have hh : (L.length:ℤ)+1 ≤ 18 := by have := h.count; omega
    apply lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_right hh
      (show (0:ℤ) ≤ 2*spreadCost 5 (2*target*3) (10^23) by decide)) _)
    decide +kernel
  have hg := slab_sufficient (by decide : 0 < 3) (by decide : 0 < den)
    (show b ≤ Screen.depth L den target from hb)
    (clear_of_passes (room (by decide) (by decide) ha hb) (by decide : (0:ℤ) ≤ 10^23)
      hs hn ht)
  intro u X A hL hm z hz he hl hu
  apply LE.le.trans _ (hg u X A hL z hz (by simpa only [Nat.cast_ofNat] using he)
    (by simpa only [Nat.cast_ofNat] using hl) (by simpa only [Nat.cast_ofNat] using hu))
  exact sub_le_self _ (div_nonneg (sum_nonneg fun p _ =>
    mul_nonneg (fraction_range ..).1 (sum_nonneg fun q _ =>
      mul_nonneg (hm.2.2 p q) (fraction_range ..).1)) (by norm_num))

end Aero
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Aero

open Screen
abbrev Direction := List (ℕ × ℕ)

def leg (M : Ang) (R : ℕ → Plane) (L : List ℕ) (a b i : ℕ) :=
  if i<32 then run 5 3 den target wide R L a b i else browse R M L a b (i-32)

def lineUp (M : Ang) (R : ℕ → Plane) (L : List ℕ) : ℕ → Direction → Bool
  | a,[] => decide (gap L < a)
  | a,(b,i)::ps =>
      decide (a ≤ b ∧ b ≤ gap L) && leg M R L a b i &&
        (if ps.isEmpty then decide (b = gap L) else lineUp M R L b ps)

def certifiedAt (M : Ang) (R : ℕ → Plane) (L : List ℕ) (lowCase : Bool) :=
  zone M R L (beginAt lowCase L) (gap L)

variable {R : ℕ → Plane} {M : Ang} {L : List ℕ} {a b i : ℕ} {ps : Direction}

lemma leg_sound (h : Stats M R L) (ha : a ≤ b) (hb : b ≤ gap L) (ht : leg M R L a b i) :
    zone M R L a b := by
  unfold leg at ht
  split at ht
  · exact zone_regular h ha hb ht
  exact zone_browse h ht

lemma lineUp_sound (h : Stats M R L) (hv : lineUp M R L a ps) :
    zone M R L a (gap L) := by
  induction ps generalizing a with
  | nil =>
    intro u X A hL hm z hz he hl hu
    rw [lineUp,decide_eq_true_eq] at hv
    exact False.elim ((not_le.mpr hv) (by exact_mod_cast hl.trans hu))
  | cons w ps ih =>
    obtain ⟨b,i⟩ := w
    rw [lineUp,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨⟨⟨ha,hb⟩,ht⟩,hs⟩ := hv
    have hx := leg_sound h ha hb ht
    cases ps with
    | nil =>
      simp only [List.isEmpty_nil,ite_true,decide_eq_true_eq] at hs
      exact hs ▸ hx
    | cons w ps =>
      simp only [List.isEmpty_cons, Bool.false_eq_true,ite_false] at hs
      intro u X A hL hm z hz he hl hu
      rcases le_total ((den:ℝ)*3*z) b with hr|hr
      · exact hx u X A hL hm z hz he hl hr
      exact ih hs u X A hL hm z hz he hr hu

lemma bounds {u : UnitLen} {X : ℕ} {A : Parts} {z : ℝ} {lowCase : Bool}
    (hL : profileKey u X A = L) (hz : 0 ≤ z)
    (he : L.sum + (∑ q ∈ A, fraction u X q) + 3*z = target/(den:ℝ))
    (hc : lowCase = false → (86991:ℝ) ≤ (den:ℝ)*3*z) :
    (beginAt lowCase L:ℝ) ≤ (den:ℝ)*3*z ∧ (den:ℝ)*3*z ≤ gap L := by
  have hh := gap_eq he hz
  have hf : 0 ≤ ∑ q ∈ A, fraction u X q := sum_nonneg fun _ _ => (fraction_range ..).1
  have hu : (∑ q ∈ A, fraction u X q) ≤ (L.length:ℝ) := by
    rw [← hL,profileKey,key_length]
    simpa using sum_le_sum (s := A) (fun q _ => (fraction_range u X q).2)
  constructor
  · rw [beginAt,Nat.cast_max,max_le_iff]
    constructor
    · by_cases h : den*L.length ≤ gap L
      · rw [Nat.cast_sub h,Nat.cast_mul]
        linarith only [hh,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg den : (0:ℝ) ≤ den)]
      rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
      positivity
    cases lowCase
    · simpa using hc rfl
    simp only [ite_true,Nat.cast_zero]
    positivity
  linarith only [hh,mul_nonneg (Nat.cast_nonneg den : (0:ℝ) ≤ den) hf]

end Aero
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Aero

open Screen Packed

abbrev Atlas := Bool → Book
abbrev Packet := List ℕ × ℕ × ℕ

def unroll : ℕ → ℕ → Direction
  | 0,_ => []
  | n+1,t =>
    if t=0 then [] else (Nat.mod t 4194304, Nat.mod (t >>> 22) 64) :: unroll n (t >>> 28)

def checkSide (M : Ang) (t : Atlas) (L : List ℕ) (b : Bool) (w : ℕ) :=
  lineUp M (unpack 5 30 limb (t b) L) L (beginAt b L) (unroll 12 w)

def through (M : Ang) (t : Atlas) (P : List Packet) :=
  P.all fun p => (decide (p.1.length ≤ 17) && (p.1.all fun i => decide (0 < i ∧ i ≤ 30))) &&
    checkSide M t p.1 false p.2.1 && checkSide M t p.1 true p.2.2

def panorama (a : Rates) (D : Support) :=
  ∀ L ∈ D, ∀ b : Bool, certifiedAt (adjust allKeys a.angle)
    (combined allKeys (a.sheets b) L) L b

structure Layout (a : Rates) (t : Atlas) : Prop where
  ok : ∀ b, Screen.Ready 5 30 17 limb (10^17) allKeys (a.sheets b) (t b)
  clean : pureAngle a.angle allKeys

variable {a : Rates} {t : Atlas} {L : List ℕ} {b : Bool} {m : ℕ} {f : ℕ → ℕ} {A : Parts}
  {P : List Packet} {E F : Support}

lemma Layout.matching (h : Layout a t) (hl : L.length ≤ 17)
    (hd : ∀ i ∈ L, 0 < i ∧ i ≤ 30) (he : key f A = L) (b : Bool) :
    Within 5 L (unpack 5 30 limb (t b) L) (combined allKeys (a.sheets b) L) ∧
    Stats (compact a.angle) (unpack 5 30 limb (t b) L) L := by
  have hw := (h.ok b).unpack_eq hl (fun i hi => (hd i hi).2) (fun i hi => (hd i hi).1) he
  have hc := (h.ok b).bound.bound (h.ok b).nonneg hl
  have h₁ : (2:ℤ)^17*10^17 ≤ 10^23 := by decide
  refine ⟨hw,hl,?_,?_,(pureAngle_ok h.clean).2⟩
  · intro r hr
    rw [hw.base _ hr]
    exact (hc.base L (by simp) r hr).trans h₁
  intro i hi r hr
  rw [hw.slope i hi r hr]
  exact (hc.slope L (by simp) r hr i (hd _ hi).2).trans h₁

lemma Layout.cert (h : Layout a t) (hl : L.length ≤ 17) (hd : ∀ i ∈ L, 0 < i ∧ i ≤ 30)
    (hs : checkSide (compact a.angle) t L b m) :
    certifiedAt (adjust allKeys a.angle) (combined allKeys (a.sheets b) L) L b := by
  intro u X U he hm z hz heq ha hb
  obtain ⟨hw,ht⟩ := h.matching hl hd he b
  rw [←hw.price he z]
  have hg := lineUp_sound ht hs
  rw [compact_eq] at hg
  exact hg u X U he hm z hz heq ha hb

lemma Layout.clearance (h : Layout a t) (hs : through (compact a.angle) t P) :
    panorama a (P.map Prod.fst) := by
  intro L hL b
  obtain ⟨⟨K,x,y⟩,hk,rfl⟩ := List.mem_map.mp hL
  have hv := List.all_eq_true.mp hs (K,x,y) hk
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hv
  cases b
  · exact h.cert hv.1.1.1 hv.1.1.2 hv.1.2
  exact h.cert hv.1.1.1 hv.1.1.2 hv.2

lemma panorama.merge (h : panorama a E) (h' : panorama a F) : panorama a (E++F) := by
  intro L hL
  exact (List.mem_append.mp hL).elim (h L) (h' L)

end Aero
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine

namespace Packed
def forceN (i : ℕ) (f : ℕ → Word) : Word :=
  match (i+1)/1 with
  | 0 => Word.const 0
  | j+1 => f j

def forceTint (d : Tint) (f : Tint → Word) :=
  match d with
  | .clear i => forceN i fun j => f (.clear j)
  | .mark b i r => forceN i fun j => forceN r fun k =>
    if b then f (.mark true j k) else f (.mark false j k)

def forceList (L : List ℕ) (f : List ℕ → Word) :=
  match L with
  | [] => f []
  | i::xs => forceN i fun j =>
    if xs.isEmpty then f [j] else f (j::xs)

def forceRole (d : Role) (f : Role → Word) :=
  match d with
  | .wide => f .wide
  | .thin => f .thin
  | .basic => f .basic
  | .block => f .block

def shelve (X : Tint → ℕ → List ℕ → Loader) (m : ℕ) (e : Patch) :=
  forceN m fun h => forceRole e.rate fun rate =>
  forceTint e.east.dust fun d => forceTint e.west.dust fun a =>
  forceN e.east.tags.length fun l => forceN e.east.tags.sum fun s =>
  forceList e.west.tags fun t =>
    swift 50 rate d h l s (X a h t)

lemma forceN_eq (i : ℕ) (f : ℕ → Word) : forceN i f = f i := by simp [forceN]
lemma forceList_eq (L : List ℕ) (f : List ℕ → Word) : forceList L f = f L := by
  match L with
  | [] => rfl
  | [_] => rw [forceList,forceN_eq]; rfl
  | _::_::_ => rw [forceList,forceN_eq]; rfl

lemma forceTint_eq (d : Tint) (f : Tint → Word) : forceTint d f = f d := by
  cases d with
  | clear i => rw [forceTint,forceN_eq]
  | mark b i r => cases b <;> simp [forceTint,forceN_eq]

lemma forceRole_eq (d : Role) (f : Role → Word) : forceRole d f = f d := by cases d <;> rfl

lemma shelve_eq (X : Tint → ℕ → List ℕ → Loader) (m : ℕ) (e : Patch) :
    shelve X m e = swift 50 e.rate e.east.dust m e.east.tags.length e.east.tags.sum
      (X e.west.dust m e.west.tags) := by
  simp only [shelve,forceN_eq,forceRole_eq,forceTint_eq,forceList_eq]

end Packed
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine

namespace Packed
namespace Rack

def western (_H m : ℕ) (e : Patch) := shelve raw m e
def eastern (_H m : ℕ) (e : Patch) := shelve rimOp m e

def certified (H m : ℕ) (e : Patch) (g : Mark) (L : List ℕ) : Bool :=
  decide (highest m e ≤ H ∧ e.west.tags.length ≤ 1) &&
  legal (western H m e) (signboard m e g L) &&
    (mute e g || legal (eastern H m e) (rims m e g))

def subtotal (H m : ℕ) (e : Patch) (g : Mark) (L : List ℕ) :=
  get m e.east.tags.length (western H m e) (signboard m e g L) +
    if mute e g then 0 else get m e.east.tags.length (eastern H m e) (rims m e g)

def coin (H m : ℕ) (e : Patch) (g : Mark) (L : List ℕ) (v : ℕ) : ℤ :=
  (100000 * subtotal H m e g L) / (units H m e * v)

def readyPay (m : ℕ) (g : Mark) (d : Guide) (L : List ℕ) (b : Bool) : ℕ → Bool
  | 0 => certified 50 m (d.base L) g L
  | r+1 => (List.range (r+1)).all fun i => certified 50 m (d.chip L b r i) g L

def reward (m : ℕ) (g : Mark) (d : Guide) (L : List ℕ) (b : Bool) : ℕ → ℤ
  | 0 => coin 50 m (d.base L) g L (d.divisor L)
  | r+1 => ((List.range (r+1)).map fun i =>
      (r.choose i:ℤ) * coin 50 m (d.chip L b r i) g L (d.divisor L)).sum

def granted (m : ℕ) (g : Mark) (d : Guide) (L : List ℕ) (b : Bool) (r : ℕ) :=
  silent g L || (d.accepted g L b r && readyPay m g d L b r)

def wages (m : ℕ) (g : Mark) (d : Guide) (L : List ℕ) (b : Bool) (r : ℕ) :=
  if silent g L then (0:ℤ) else reward m g d L b r

def permits (a : Rates) (p : Plan) (L : List ℕ) (b : Bool) (r : ℕ) :=
  granted (tier L) (a.mark L b r) (pathAt p L b r) L b r

def profit (a : Rates) (p : Plan) (L : List ℕ) (b : Bool) (r : ℕ) :=
  wages (tier L) (a.mark L b r) (pathAt p L b r) L b r

def honest (a : Rates) (p : Plan) (L : List ℕ) :=
  permits a p L false 0 && (List.range 5).all fun i =>
    permits a p L false (i+1) && permits a p L true (i+1)

def revenue (a : Rates) (p : Plan) (L : List ℕ) :=
  profit a p L false 0 + ((List.range 5).map fun i =>
    profit a p L false (i+1) + profit a p L true (i+1)).sum

def tested (a : Rates) (p : Plan) (D : Support) :=
  D.all (honest a p)

def yieldOf (a : Rates) (p : Plan) (D : Support) :=
  (D.map (revenue a p)).sum

def Passed (a : Rates) (p : Plan) (D : Support) (v : ℤ) :=
  tested a p D = true ∧ yieldOf a p D = v

instance (a : Rates) (p : Plan) (D : Support) (v : ℤ) : Decidable (Passed a p D v) :=
  inferInstanceAs (Decidable (tested a p D = true ∧ yieldOf a p D = v))

variable {a : Rates} {p : Plan} {L : List ℕ} {D F : Support} {v w : ℤ}


def check (t : Register) (D : Support) (v : ℤ) := Passed t.rates t.plan D v

instance (t : Register) (D : Support) (v : ℤ) : Decidable (check t D v) :=
  inferInstanceAs (Decidable (Passed t.rates t.plan D v))

lemma western_ok (m : ℕ) (e : Patch) : western 50 m e = Packed.western 50 m e := shelve_eq ..
lemma eastern_ok (m : ℕ) (e : Patch) : eastern 50 m e = Packed.eastern 50 m e := shelve_eq ..

lemma certified_eq (m : ℕ) (e : Patch) (g : Mark) (L : List ℕ) :
    certified 50 m e g L = Packed.certified 50 m e g L := by
  simp only [certified,Packed.certified,western_ok,eastern_ok]

lemma coin_eq (m : ℕ) (e : Patch) (g : Mark) (L : List ℕ) (k : ℕ) :
    coin 50 m e g L k = Packed.coin 50 m e g L k := by
  simp only [coin,Packed.coin,subtotal,Packed.subtotal,western_ok,eastern_ok]

lemma ready_eq (m : ℕ) (g : Mark) (d : Guide) (L : List ℕ) (b : Bool) (r : ℕ) :
    readyPay m g d L b r = Packed.readyPay m g d L b r := by
  cases r <;> simp only [readyPay,Packed.readyPay,certified_eq]

lemma reward_eq (m : ℕ) (g : Mark) (d : Guide) (L : List ℕ) (b : Bool) (r : ℕ) :
    reward m g d L b r = Packed.reward m g d L b r := by
  cases r <;> simp only [reward,Packed.reward,coin_eq]

lemma check_eq (t : Register) (D : Support) (v : ℤ) : check t D v = t.success D v := by
  have hh : honest t.rates t.plan = Packed.honest t.rates t.plan := by
    funext L
    simp only [honest,Packed.honest,permits,Packed.permits,granted,Packed.granted,ready_eq]
  have hr : revenue t.rates t.plan = Packed.revenue t.rates t.plan := by
    funext L
    simp only [revenue,Packed.revenue,profit,Packed.profit,wages,Packed.wages,reward_eq]
  simp only [check,Register.success,Passed,Packed.Passed,tested,Packed.tested,yieldOf,
    Packed.yieldOf,hh,hr]

lemma approved {t : Register} (h : check t D v) : t.success D v :=
  (check_eq ..) ▸ h

end Rack
end Packed
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine

namespace Packed

def grade : List ℕ → ℕ
  | [] => 0
  | i::L => i*32^L.length + grade L

def ordinary (D : Support) := D.mergeSort fun u v => decide (grade u ≤ grade v)

lemma Register.success.perm {t : Register} {D E : Support} {v : ℤ}
    (h : t.success D v) (he : D.Perm E) : t.success E v := by
  obtain ⟨ha,hb⟩ := h
  constructor
  · apply List.all_eq_true.mpr
    intro l hl
    exact List.all_eq_true.mp ha l (he.mem_iff.mpr hl)
  unfold yieldOf at hb ⊢
  rw [← (he.map _).sum_eq,hb]

lemma Register.success.entire {t : Register} {D : Support} {v : ℤ}
    (h : t.success D v) (he : ordinary D = ordinary allKeys) : t.success allKeys v := by
  apply h.perm
  have ha : (ordinary D).Perm D := List.mergeSort_perm ..
  have hb : (ordinary allKeys).Perm allKeys := List.mergeSort_perm ..
  rw [he] at ha
  exact ha.symm.trans hb
end Packed
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine

namespace Packed
namespace Group

def meld : ℕ → Support → Support → Support
  | 0, U,V => U++V
  | _+1, [],V => V
  | _+1, U,[] => U
  | n+1, i::U,j::V =>
    if grade i ≤ grade j then i::meld n U (j::V)
    else j::meld n (i::U) V

lemma meld_perm (n : ℕ) (U V : Support) : (meld n U V).Perm (U++V) := by
  induction n generalizing U V with
  | zero => rw [meld]
  | succ n ih =>
    cases U with
    | nil => simp [meld]
    | cons i U =>
      cases V with
      | nil => simp [meld]
      | cons j V =>
        rw [meld]
        split
        · exact List.Perm.cons _ (ih _ _)
        exact (List.Perm.cons j (ih _ _)).trans List.perm_middle.symm

def layer : List Support → List Support
  | [] => []
  | [U] => [U]
  | U::V::xs => meld (U.length+V.length) U V :: layer xs

lemma layer_perm (X : List Support) : (layer X).flatten.Perm X.flatten := by
  induction X using layer.induct with
  | case1 => rfl
  | case2 U => rfl
  | case3 U V xs ih =>
    rw [layer,List.flatten_cons,List.flatten_cons,List.flatten_cons,←List.append_assoc]
    exact (meld_perm ..).append ih

def gather : ℕ → List Support → Support
  | 0,X => X.flatten
  | n+1,X => gather n (layer X)

lemma gather_perm (n : ℕ) (X : List Support) : (gather n X).Perm X.flatten := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih => exact (ih _).trans (layer_perm X)

def collect (D : Support) := gather 12 (D.map (fun x => [x]))

lemma collect_perm (D : Support) : (collect D).Perm D := by
  have he : (D.map (fun x => [x])).flatten = D := by
    induction D with
    | nil => rfl
    | cons i D ih => simp [ih]
  have h := gather_perm 12 (D.map (fun x => [x]))
  rw [he] at h
  exact h

lemma paid {t : Register} {D : Support} {v : ℤ} (h : t.success D v)
    (he : collect D = collect allKeys) : t.success allKeys v := by
  have hd := collect_perm D
  rw [he] at hd
  exact h.perm (hd.symm.trans (collect_perm _))

end Group
end Packed
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

end Conjectures.QuadraticPrimes.MarkedCofactor

end
