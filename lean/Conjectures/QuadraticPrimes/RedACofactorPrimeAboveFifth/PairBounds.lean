import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Separation

/- Bounds on the omitted pairs and on their contribution to the weighted sum. -/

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
def feature (n : ℕ) (a : Menu) (A : Parts) (z : ℝ) :=
  ∑ r ∈ range (n+1), a r A * z^r

def totalTag (n : ℕ) (a : Menu) (U : Parts) (z : ℝ) :=
  ∑ A ∈ U.powerset, feature n a A z

def fractionOf (w z : ℝ) := if z = 0 then 1 else w/z

lemma ratio_bounds {z w : ℝ} (hl : 0 ≤ w) (hh : w ≤ z) :
    0 ≤ fractionOf w z ∧ fractionOf w z ≤ 1 := by
  unfold fractionOf
  split
  · exact ⟨zero_le_one,le_rfl⟩
  next h =>
    have hz := lt_of_le_of_ne (hl.trans hh) (Ne.symm h)
    exact ⟨div_nonneg hl hz.le,(div_le_one hz).mpr hh⟩

lemma ratio_full (z : ℝ) : fractionOf z z = 1 := by
  unfold fractionOf
  split
  · rfl
  next h => exact div_self h

lemma ratio_mul {z w : ℝ} (hl : 0 ≤ w) (hh : w ≤ z) : fractionOf w z * z = w := by
  unfold fractionOf
  split
  · next h => linarith
  next h => exact div_mul_cancel₀ _ h

lemma split_feature (n : ℕ) (a b : Menu) (A : Parts) {z w : ℝ} (hl : 0 ≤ w) (hh : w ≤ z)
    (he : a 0 A = b 0 A) :
    chordPrice n a b A z w =
      (1-fractionOf w z)*feature n a A z + fractionOf w z * feature n b A z := by
  simp only [chordPrice,feature,sum_range_succ',pow_zero,mul_one,mul_add,mul_sum]
  rw [add_add_add_comm (∑ _ ∈ range n, _) _ (∑ _ ∈ range n, _),←sum_add_distrib]
  rw [add_comm (a 0 A)]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [pow_succ]
    linear_combination (a (i+1) A * z^i - b (i+1) A * z^i) * ratio_mul hl hh
  rw [he]
  ring

lemma request_price (n : ℕ) (a b : Menu) (U : Parts) {z w : ℝ} (hl : 0 ≤ w) (hh : w ≤ z)
    (he : a 0 = b 0) :
    request U n a b z w =
      (1-fractionOf w z)*totalTag n a U z + fractionOf w z * totalTag n b U z := by
  rw [request,totalTag,totalTag,mul_sum,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun A _ => split_feature n a b A hl hh (congrFun he A)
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
variable {X j n r : ℕ} {u : UnitLen} {c : ℝ} {A B T : Parts} {a b : Menu}

def misses (X : ℕ) (c : ℝ) (n : ℕ) (a b : Menu) (A B : Parts) :=
  (B = ∅ → 0 ≤ a 0 A) ∧
  ∀ r < n, B.card ≤ r+1 →
    (0 ≤ a (r+1) A ∨ ∀ p ∈ B, score X p < c) ∧
    (0 ≤ b (r+1) A ∨ ∀ p ∈ B, c ≤ score X p)

lemma missed_blend (hj : 0 < j) (hc : c ≤ grain u j)
    (hm : misses X c n a b A B) (hr : r < n) :
    0 ≤ blend u j X c r (a (r+1) A) (b (r+1) A) B := by
  unfold blend
  by_cases hl : r+1 < B.card
  · rw [diff_large u j X _ B hl,tuned_large hj hc hl]
    simp
  obtain ⟨ha,hb⟩ := hm.2 r hr (not_lt.mp hl)
  apply add_nonneg
  · rcases ha with ha | ha
    · exact mul_nonneg ha (sub_nonneg.mpr (tuned_upper hj hc _ _ _))
    rw [tuned_alone ha hc]
    simp
  rcases hb with hb | hb
  · exact mul_nonneg hb (tuned_nn hj _ _ _ _ _)
  rw [tuned_zero hb]
  simp

lemma missed_duet (hj : 0 < j) (hc : c ≤ grain u j) (hm : misses X c n a b A B) :
    0 ≤ duet u j X c n a b A B := by
  apply mul_nonneg (mon_nn (score_nn _) _)
  apply add_nonneg _ (sum_nonneg fun _ hr => missed_blend hj hc hm (mem_range.mp hr))
  rw [diff_zero]
  by_cases hh : B = ∅
  · rw [ite_eq_left hh,mul_one]
    exact hm.1 hh
  simp [hh]

lemma missed_large (hj : 0 < j) (hc : c ≤ grain u j) (hn : n < B.card) :
    duet u j X c n a b A B = 0 := by
  unfold duet
  rw [diff_large u j X 0 B (lt_of_le_of_lt (Nat.zero_le n) hn),mul_zero,zero_add]
  suffices h : (∑ r ∈ range n, blend u j X c r (a (r+1) A) (b (r+1) A) B) = 0 by
    rw [h,mul_zero]
  apply sum_eq_zero
  intro r hr
  have hs : r+1 < B.card := lt_of_le_of_lt (mem_range.mp hr) hn
  unfold blend
  rw [diff_large u j X _ B hs,tuned_large hj hc hs]
  simp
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
variable {X j n r : ℕ} {u : UnitLen} {c C : ℝ} {A B T : Parts} {a b : Menu}

def normalized (X n : ℕ) (C : ℝ) (a : Menu) (A : Parts) :=
  ∀ r ≤ n, |a r A| ≤ C * mon (score X) A

def tariff (u : UnitLen) (j n : ℕ) :=
  weight (powder u j 0) + ∑ r ∈ range n, weight (powder u j (r+1))

lemma tariff_pos (u : UnitLen) (j n : ℕ) : 0 < tariff u j n := by
  unfold tariff
  exact add_pos_of_pos_of_nonneg (weight_pos _) (sum_nonneg fun _ _ => (weight_pos _).le)

lemma blend_bound (hj : 0 < j) (hc : c ≤ grain u j) (hb : grain u j ≤ 2)
    (hB : ∀ p ∈ B, score X p < grain u j) {D a b : ℝ} (ha : |a| ≤ D) (hd : |b| ≤ D) :
    |blend u j X c r a b B| ≤ D * weight (powder u j (r+1)) := by
  have hw : diff u j X (r+1) B ≤ weight (powder u j (r+1)) :=
    (le_abs_self _).trans (eval_bound _ _ _ (fun p hp => ((hB p hp).le.trans hb)))
  have h₀ := sub_nonneg.mpr (tuned_upper hj hc r X B)
  have h₁ := tuned_nn hj u X c r B
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg h₀,abs_of_nonneg h₁]
  refine (add_le_add (mul_le_mul_of_nonneg_right ha h₀) (mul_le_mul_of_nonneg_right hd h₁)).trans ?_
  rw [←mul_add,sub_add_cancel]
  exact mul_le_mul_of_nonneg_left hw ((abs_nonneg _).trans ha)

lemma together_bounded (hj : 0 < j) (hc : c ≤ grain u j) (hb : grain u j ≤ 2)
    (ha : normalized X n C a (tall X (grain u j) T))
    (hd : normalized X n C b (tall X (grain u j) T)) :
    |together u j X c n a b T| ≤ (C * tariff u j n) * mon (score X) T := by
  let A := tall X (grain u j) T
  let B := low X (grain u j) T
  let D := C * mon (score X) A
  have hB : ∀ p ∈ B, score X p < grain u j := fun _ h => (low_iff.mp h).2
  have h₀ : |a 0 A * diff u j X 0 B| ≤ D * weight (powder u j 0) := by
    rw [abs_mul]
    exact mul_le_mul (ha 0 (Nat.zero_le _)) (eval_bound _ _ _ (fun p hp => (hB p hp).le.trans hb))
      (abs_nonneg _) ((abs_nonneg _).trans (ha 0 (Nat.zero_le _)))
  have he : (C * tariff u j n) * mon (score X) T = mon (score X) B * (D * tariff u j n) := by
    rw [←split_mon X (grain u j) T (score X)]
    change C * _ * (mon (score X) A * mon (score X) B) = _
    unfold D
    ring
  rw [he,together,duet,abs_mul,abs_of_nonneg (mon_nn (score_nn X) B)]
  apply mul_le_mul_of_nonneg_left _ (mon_nn (score_nn X) B)
  rw [tariff,mul_add,mul_sum]
  refine (abs_add_le _ _).trans (add_le_add h₀ ((abs_sum_le_sum_abs _ _).trans ?_))
  apply sum_le_sum
  intro r hr
  exact blend_bound hj hc hb hB (ha _ (mem_range.mp hr)) (hd _ (mem_range.mp hr))
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser

namespace Lot
variable {L R : Lot} {P Q : Parts} {C τ l r : ℝ} {X z : ℕ} {A : Strip}

structure Route (L R : Lot) (P Q : Parts) (X : ℕ) (C l r : ℝ) : Prop where
  left : L.Fits P X C l
  right : R.Fits P X C r
  leftQ : L.excludes Q
  rightQ : R.excludes Q
  diff : ∀ S ∈ L.data, ∀ T ∈ R.data, Disjoint S T
  cover : (l ≤ level ∧ 20001/100000 + r ≤ 1/4) ∨
    (20001/100000 + l ≤ level ∧ r ≤ 1/4 ∧
      ∀ T ∈ R.data, ∃ p ∈ T, (X:ℝ)^(1/5:ℝ) ≤ p)

def package (L R : Lot) (A : Strip) (X : ℕ) (w : ℕ → ℝ) :=
  ovals A X w * (L.pay w * R.pay w)

lemma Route.factor (h : Route L R (stock z X τ) (A.set X) X C l r)
    (hx : 1 < X) (hu : A.b ≤ 20001/100000) (hq : A.set X ⊆ stock z X τ) :
    Factorable X z τ C (package L R A X) := by
  have hb : ∀ q ∈ A.set X, score X q ≤ 20001/100000 := by
    intro q hq'
    obtain ⟨hs,hp⟩ := mem_filter.mp hq'
    exact ((score_le hp.pos hx _).mpr (mem_Ioc.mp hs).2).trans hu
  rcases h.cover with ⟨hl,hr⟩|⟨hl,hr,hmed⟩
  · have hl' : L.Fits (stock z X τ) X C level :=
      { h.left with len := fun T ht => (h.left.len T ht).trans hl }
    refine ⟨_,_,L.plain,R.join (A.set X),_,_,hl'.plain_tag,
      h.right.join_tag h.rightQ hq (fun q hq' => (add_le_add (hb q hq') le_rfl).trans hr),?_,?_,?_⟩
    · rintro T ht ⟨q,S⟩ hs
      obtain ⟨hq',hs'⟩ := mem_product.mp hs
      exact disjoint_insert_right.mpr ⟨disjoint_right.mp (h.leftQ T ht) hq',h.diff T ht S hs'⟩
    · rintro ⟨q,S⟩ hs
      exact ⟨q,mem_insert_self _ _,(A.bounds hx (mem_product.mp hs).1).2.1⟩
    intro w
    rw [package,join_cost h.rightQ,ovals]
    unfold pay
    ring
  have hr' : R.Fits (stock z X τ) X C (1/4) :=
    { h.right with len := fun T ht => (h.right.len T ht).trans hr }
  refine ⟨_,_,L.join (A.set X),R.plain,_,_,
    h.left.join_tag h.leftQ hq (fun q hq' => (add_le_add (hb q hq') le_rfl).trans hl),
    hr'.plain_tag,?_,hmed,?_⟩
  · rintro ⟨q,S⟩ hs T ht
    obtain ⟨hq',hs'⟩ := mem_product.mp hs
    exact disjoint_insert_left.mpr ⟨disjoint_right.mp (h.rightQ T ht) hq',h.diff S hs' T ht⟩
  intro w
  rw [package,join_cost h.leftQ,ovals]
  unfold pay
  ring

end Lot

end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser

namespace Lot
variable {L R : Lot} {P Q : Parts} {C τ l r : ℝ} {X z n m q : ℕ} {A : Strip}

lemma pay_rest (h : ∀ S ∈ L.data, S ⊆ pool z X) (he : L.excludes Q)
    (hq : q ∈ Q) (hp : Nat.Prime q) (hn : n^2+1 = q*m) :
    L.pay (onSet (n^2+1).primeFactors) = L.pay (onSet (actual z X m)) := by
  have h0 : n^2+1 ≠ 0 := by omega
  have hm : m ≠ 0 := by rintro rfl; simp at hn
  apply sum_congr rfl
  intro S hs
  apply congrArg (fun w => L.price S * w)
  apply prod_congr rfl
  intro p ht
  have hv := h S hs ht
  have hpr := (pool_mem.mp hv).1
  have hd : p ≠ q := fun e => disjoint_left.mp (he S hs) ht (e.symm ▸ hq)
  have H : p ∣ n^2+1 ↔ p ∣ m := by
    rw [hn,hpr.dvd_mul]
    exact or_iff_right (hpr.coprime_iff_not_dvd.mp ((Nat.coprime_primes hpr hp).mpr hd))
  simp [onSet,actual,Nat.mem_primeFactors,hpr,H,hv,hm]

lemma Route.on_actual (h : Route L R (stock z X τ) (A.set X) X C l r)
    (hx : 1 < X) (n : ℕ) :
    package L R A X (onSet (n^2+1).primeFactors) =
      bonus z X A (addUp (L.ticket R)) n := by
  rw [package,marker_on A hx,bonus,sum_mul]
  apply sum_congr rfl
  intro q hq
  by_cases hd : q ∣ n^2+1
  · obtain ⟨m,he⟩ := hd
    have hp := (A.bounds hx hq).1
    rw [remainder_eq z X hp.pos he,ticket_pay,
      pay_rest (fun T ht => (h.left.sub T ht).trans stock_sub) h.leftQ hq hp he,
      pay_rest (fun T ht => (h.right.sub T ht).trans stock_sub) h.rightQ hq hp he]
  simp [divides,hd]

lemma Route.model (L R : Lot) (A : Strip) (X : ℕ) :
    package L R A X dens = L.pay dens * R.pay dens * A.mass X := by
  rw [package,mul_comm]; rfl

end Lot

end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser

variable {Z γ : ℝ} {e : ℕ → ℕ → MeasureFn}
structure Valued (e : ℕ → ℕ → MeasureFn) (Z γ : ℝ) : Prop where
  pos : 0 ≤ Z
  bound : ∀ z : ℕ, ∀ᶠ X : ℕ in atTop, ∀ U ⊆ pool z X, size X U ≤ 3 → addUp (e z X) U ≤ Z
  price : ∀ A : Strip, A.b ≤ 20001/100000 → ∀ y : ℕ,
    ∃ (L : ℕ → Law) (v : ℕ → ℝ), Stable y L ∧ Tendsto v atTop (nhds γ) ∧
    ∀ᶠ X : ℕ in atTop, v X * A.mass X = L X dens ∧
      ∀ n : ℕ, L X (onSet (n^2+1).primeFactors) =
        bonus (sfMod y) X A (addUp (e (sfMod y) X)) n

lemma Valued.earns (h : Valued e Z γ) : Earns Z γ (fun z X => addUp (e z X)) := by
  apply of_law h.bound
  intro A ha y δ hd
  obtain ⟨L,v,hs,hv,hh⟩ := h.price A ha y
  refine ⟨L,hs,?_⟩
  filter_upwards [hh,hv.eventually_const_lt (sub_lt_self γ hd)] with X hx h'
  rw [←hx.1]
  exact ⟨mul_le_mul_of_nonneg_right h'.le (sum_nonneg fun _ _ => dens_nn _),
    fun n _ => (hx.2 n).le⟩

lemma valued_sum {α : Type} (D : Finset α) (e : α → ℕ → ℕ → MeasureFn)
    (Z γ : α → ℝ) (h : ∀ i ∈ D, Valued (e i) (Z i) (γ i)) :
    Valued (fun z X T => ∑ i ∈ D, e i z X T) (∑ i ∈ D, Z i) (∑ i ∈ D, γ i) := by
  have he (z X : ℕ) (U : Parts) :
      addUp (fun T => ∑ i ∈ D, e i z X T) U = ∑ i ∈ D, addUp (e i z X) U := sum_comm
  refine ⟨sum_nonneg (fun i hi => (h i hi).pos),?_,?_⟩
  · intro z
    have ht : ∀ᶠ X : ℕ in atTop, ∀ i ∈ D, ∀ U ⊆ pool z X, size X U ≤ 3 → addUp (e i z X) U ≤ Z i :=
      (Filter.eventually_all_finset D).mpr fun i hi => (h i hi).bound z
    filter_upwards [ht] with X hx U hu hs
    rw [he]
    exact sum_le_sum fun i hi => hx i hi U hu hs
  intro A ha y
  choose! L v hL hv hV using fun i hi => (h i hi).price A ha y
  refine ⟨fun X w => ∑ i ∈ D, L i X w,fun X => ∑ i ∈ D, v i X,
    stable_sum D L hL,tendsto_finsetSum D hv,?_⟩
  filter_upwards [(Filter.eventually_all_finset D).mpr hV] with X hx
  refine ⟨?_,?_⟩
  · rw [sum_mul]
    exact sum_congr rfl fun i hi => (hx i hi).1
  intro n
  refine (sum_congr rfl (fun i hi => (hx i hi).2 n)).trans ?_
  simp only [bonus,he,mul_sum]
  rw [sum_comm]

end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser

namespace Lot

variable {X z m : ℕ} {τ d C : ℝ} {L : Lot} {U : Parts}

lemma Fits.pay_bound (h : L.Fits (stock z X τ) X C d) (ht : 0 < τ)
    (hm : 3/τ ≤ m) (hc : 0 ≤ C) (hu : size X U ≤ 3) :
    |L.pay (onSet U)| ≤ 2^m*C := by
  let S := U ∩ stock z X τ
  have hs : S ⊆ stock z X τ := inter_subset_right
  have hb : (S.card:ℝ) * τ ≤ size X S := by
    simpa [size] using (sum_le_sum (s := S) (f := fun _ => τ) (g := score X)
      fun _ hp => (stock_mem.mp (hs hp)).2.le)
  have hm' : S.card ≤ m := by
    have hu' : size X S ≤ 3 := (Profile.size_le inter_subset_left).trans hu
    exact_mod_cast ((le_div_iff₀ ht).mpr (hb.trans hu')).trans hm
  have he : L.pay (onSet U) = ∑ T ∈ L.data with T ⊆ U, L.price T := by
    rw [pay,Batch.cost,sum_filter]
    apply sum_congr rfl
    intro T _
    simp [onSet_hit,hit,plain]
  have hf : {T ∈ L.data | T ⊆ U} ⊆ S.powerset :=
    fun T hT => mem_powerset.mpr (subset_inter (mem_filter.mp hT).2 (h.sub T (mem_filter.mp hT).1))
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun T hT => h.bound T (mem_filter.mp hT).1)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hc
  have hcard := card_le_card hf
  rw [card_powerset] at hcard
  exact_mod_cast hcard.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hm')

lemma strip_stock {A : Strip} (z : ℕ) (hu : τ ≤ 1/5) :
    ∀ᶠ X : ℕ in atTop, A.set X ⊆ stock z X τ := by
  have ht := (tendsto_rpow_atTop A.a_pos).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_gt_atTop (1:ℕ),ht.eventually_ge_atTop (z:ℝ)] with X hx hz
  intro p hp
  obtain ⟨he,hpp⟩ := mem_filter.mp hp
  obtain ⟨hl,hh⟩ := mem_Ioc.mp he
  have ha : A.a < score X p := by rwa [←not_le,score_le hpp.pos hx,not_le]
  have hm := ((score_le hpp.pos hx _).mpr hh).trans A.hb
  rw [stock_mem,pool_mem]
  refine ⟨⟨hpp,?_,?_⟩,hu.trans_lt (A.ha.trans ha)⟩
  · exact (Nat.le_floor hz).trans_lt hl
  have hh' := (score_le hpp.pos hx 1).mp (hm.trans (by norm_num))
  rw [Real.rpow_one,Nat.floor_natCast] at hh'
  exact hh'.trans (Nat.le_self_pow (by omega) _)

end Lot

end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
variable {y z : ℕ} {τ c : ℝ} {M : ℕ → Parts} {v : Side}

def labelled (z : ℕ) (τ c : ℝ) (v : Side) :=
  ∃ (D : Finset (ℝ × ℝ)) (F : Finset (List ℕ)) (f : ℕ → ℕ → ℕ)
    (u : List ℕ → Side),
    fitsCost D ∧ (∀ L ∈ F, separated L.length (u L)) ∧
    ∀ᶠ X : ℕ in atTop, ∀ T ⊆ stock z X τ,
      (key (f X) T ∈ F → accessible (stock z X τ) (f X) T X D c) ∧
      v X T = if key (f X) T ∈ F then u (key (f X) T) X T else 0

lemma strip_interval {A : Strip} (ha : A.b ≤ c) {X : ℕ} (hx : 1 < X) :
    ∀ q ∈ A.set X, 1/5 ≤ score X q ∧ score X q ≤ c := by
  intro q hq
  obtain ⟨he,hpp⟩ := mem_filter.mp hq
  obtain ⟨hl,hh⟩ := mem_Ioc.mp he
  have h : A.a < score X q := by rwa [←not_le,score_le hpp.pos hx,not_le]
  exact ⟨A.ha.le.trans h.le,((score_le hpp.pos hx _).mpr hh).trans ha⟩

theorem labelled.stable (h : labelled z τ c v) (hz : sfMod y ≤ z) (ht : 0 < τ)
    (ht' : τ ≤ 1/5) {A : Strip} (ha : A.b ≤ c) :
    Stable y (fun X => books (stock z X τ) (A.set X) (v X)) := by
  obtain ⟨D,F,f,u,hD,hs,he⟩ := h
  let w := fun L X => collectKey (f X) L (u L X)
  have hi : ∀ L ∈ F, Stable y (fun X => books (stock z X τ) (A.set X) (w L X)) := by
    intro L hL
    have hc : 0 ≤ c := (A.a_pos.trans A.hab).le.trans ha
    apply (hs L hL).stable hz ht hc hD
    filter_upwards [Lot.strip_stock (A:=A) z ht',eventually_gt_atTop (1:ℕ),he] with X hq hx hv
    refine ⟨hq,strip_interval ha hx,fun T hT hkey => (hv T hT).1 ?_⟩
    rwa [hkey]
  have hk := stable_sum_books F w (fun X => stock z X τ) A.set hi
  apply stable_bound
  intro ε hε
  filter_upwards [hk.bound hε,he] with X hX hv
  have hX' : books (stock z X τ) (A.set X) (v X) =
      books (stock z X τ) (A.set X) (fun T => ∑ L ∈ F, w L X T) := by
    apply books_agree
    intro T hT
    rw [(hv T hT).2]
    simp only [w,collectKey,sum_ite_eq]
  rw [hX']
  exact hX
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
namespace Scope

variable {B : ℝ}

theorem approved {N K ε v Z I b t₀ : ℝ} {H : ℕ → MeasureFn}
    (ht₀ : 0 < t₀) (p : Majorant ε Z v H) (hp : v < I)
    (hn : 7/4 < N) (hn' : N < 9/5) {κ : ℝ} (hk : 0 < κ) (hk' : κ ≤ N - 7/4)
    (ha : 2-N+κ/2 ≤ b) (hb₀ : b ≤ 20001/100000) (hb : 0 < B)
    (hdata : ∀ τ : ℝ, 0 < τ → τ ≤ t₀ →
      ∃ (d e : ℕ → ℕ → MeasureFn),
      (∀ z : ℕ, labelled z τ b (e z)) ∧
      ∀ z : ℕ, ∀ᶠ X : ℕ in atTop,
        Contract (stock z X τ) X N K κ B (d z X) (e z X) (H X) ∧
        I ≤ balance (stock z X τ) (d z X)) :
    ∃ A : Strip, A.b < 1/4 ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℕ in atTop,
      δ * X ≤ ((A.candidates K X).card : ℝ) := by
  apply priced (lt_min ht₀ (by norm_num : (0:ℝ) < 1/5)) p hp hn hn' hk hk' ha hb₀ hb
  intro τ ht ht'
  obtain ⟨h₀,h₁⟩ := le_min_iff.mp ht'
  obtain ⟨d,e,h,he⟩ := hdata τ ht h₀
  exact ⟨d,e,fun A ha y => (h (sfMod y)).stable le_rfl ht h₁ ha,he⟩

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
abbrev Chosen := Parts → Prop

def acquire (X : ℕ) (p : Chosen) (g : MeasureFn) (T : Parts) :=
  if size X T ≤ level ∨ p T then g T else 0

def supplement (p : Chosen) (g : MeasureFn) (T : Parts) :=
  if p T then g T else 0

lemma agree_acquire (X : ℕ) (p : Chosen) (g : MeasureFn) (P : Parts) :
    agree P X (acquire X p g) (supplement p g) := by
  intro T _ ht
  simp [acquire,supplement,not_le.mpr ht]

variable {X j n : ℕ} {u : UnitLen} {c C K N κ : ℝ} {P T : Parts}
  {a b : Menu} {p : Chosen} {H g : MeasureFn}

structure Eligible (P : Parts) (u : UnitLen) (j X : ℕ) (c : ℝ)
    (n : ℕ) (C : ℝ) (a b : Menu) (p : Chosen) : Prop where
  first : ∀ A ⊆ tall X (grain u j) P, normalized X n C a A
  second : ∀ A ⊆ tall X (grain u j) P, normalized X n C b A
  cap : ∀ T ⊆ P, p T → size X T ≤ 3
  long : ∀ T ⊆ P, level < size X T → ¬p T →
    misses X c n a b (tall X (grain u j) T) (low X (grain u j) T)

theorem Eligible.contract (hj : 0 < j) (hc : c ≤ grain u j) (hb : grain u j ≤ 2)
    (hg : Eligible P u j X c n C a b p) (hv : covered P X N K κ H (together u j X c n a b)) :
    Contract P X N K κ (C * tariff u j n)
      (acquire X p (together u j X c n a b)) (supplement p (together u j X c n a b)) H := by
  have he : absolute P X (C * tariff u j n) (together u j X c n a b) :=
    fun T ht => together_bounded hj hc hb
      (hg.first _ (filter_subset_filter _ ht)) (hg.second _ (filter_subset_filter _ ht))
  refine ⟨?_,?_,?_,agree_acquire _ _ _ _,_,?_,hv⟩
  · intro T ht
    unfold acquire
    split
    · exact he T ht
    rw [abs_zero]
    exact (abs_nonneg _).trans (he T ht)
  · intro T ht
    unfold supplement
    split
    · exact he T ht
    rw [abs_zero]
    exact (abs_nonneg _).trans (he T ht)
  · intro T ht hw
    apply hg.cap T ht
    by_contra hn
    exact hw (ite_eq_right hn)
  intro T ht
  unfold acquire
  split
  · exact le_rfl
  next hn =>
    exact missed_duet hj hc (hg.long T ht (lt_of_not_ge (not_or.mp hn).1) (not_or.mp hn).2)

lemma acquire_sum (X : ℕ) (p : Chosen) (g : MeasureFn) (P : Parts) :
    balance P (acquire X p g) =
      (∑ T ∈ short X level P, g T * mon dens T) +
      ∑ T ∈ P.powerset.filter (fun T => level < size X T ∧ p T), g T * mon dens T := by
  rw [balance,short,sum_filter,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro T _
  by_cases ht : size X T ≤ level
  · simp [acquire,ht,not_lt.mpr ht]
  simp [acquire,ht,lt_of_not_ge ht,ite_mul]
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
variable {T U A B S : Parts} {f g : ℕ → ℕ} {X Y k : ℕ}
  {L : List ℕ} {δ a b c : ℝ} {u : UnitLen}

lemma matchingSplit (hd : Disjoint A B) (he : key f T = key g (A ∪ B)) :
    ∃ S U, Disjoint S U ∧ S ∪ U = T ∧ key f S = key g A ∧ key f U = key g B := by
  have hp : ∃ S ⊆ T, key f S = key g A := by
    have hh : 1 ≤ chooseCount (key f T) (key g A) := by
      rw [he]
      exact count_one subset_union_left _
    by_contra! hn
    rw [count_eq,sum_eq_zero (fun S hs => ite_eq_right (hn S (mem_powerset.mp hs)))] at hh
    norm_num at hh
  obtain ⟨S,hS,hs⟩ := hp
  have hst : Disjoint S (T \ S) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  refine ⟨S,T \ S,hst,union_sdiff_of_subset hS,hs,?_⟩
  have hi := key_disp f hst
  rw [union_sdiff_of_subset hS,he,key_disp g hd,hs] at hi
  have hu := (add_left_cancel hi).symm
  have hv : (T \ S).val.map f = B.val.map g := by
    simpa only [key,Multiset.sort_eq] using hu
  rw [key,key,hv]

def mark (u : UnitLen) (X p : ℕ) := label u (score X p)

lemma mark_card (h : key f T = key g A) : T.card = A.card := by
  rw [←key_length f T,← key_length g A,h]

lemma mark_range (u : UnitLen) (X : ℕ) (T : Parts) :
    u.val * ((key (mark u X) T).sum : ℝ) ≤ size X T ∧
    size X T ≤ u.val * ((key (mark u X) T).sum : ℝ) + T.card * u.val := by
  have he : ((key (mark u X) T).sum : ℝ) = ∑ p ∈ T, (mark u X p : ℝ) := by
    unfold key
    rw [← Multiset.sum_coe,Multiset.sort_eq]
    simp
  rw [he,mul_sum,← nsmul_eq_mul,← sum_const,←sum_add_distrib]
  constructor
  · exact sum_le_sum fun p _ => (in_label u (score_nn X p)).1
  apply sum_le_sum
  intro p _
  have h := (in_label u (score_nn X p)).2
  rw [mul_add,mul_one] at h
  exact h.le

lemma mark_close (hu : k * u.val ≤ δ) (h : key (mark u X) T = key (mark u Y) A)
    (hk : A.card ≤ k) : size Y A - δ ≤ size X T ∧ size X T ≤ size Y A + δ := by
  obtain ⟨h₁,h₂⟩ := mark_range u X T
  rw [h] at h₁ h₂
  rw [mark_card h] at h₂
  have hs := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) u.pos.le).trans hu
  obtain ⟨h₃,h₄⟩ := mark_range u Y A
  constructor <;> linarith only [h₁,h₂,h₃,h₄,hs]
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
variable {P T U A B S : Parts} {f g : ℕ → ℕ} {X Y k : ℕ}
  {L : List ℕ} {δ a b c : ℝ} {u : UnitLen} {d : ℝ × ℝ}

def gapChoice (k : ℕ) (δ c : ℝ) (X : ℕ) (A B : Parts) (d : ℝ × ℝ) :=
  Disjoint A B ∧ (A ∪ B).card ≤ k ∧
  Band d.1 d.2 ∧ d.1 ≤ level ∧
    ((22/25 + δ ≤ size X A ∧ size X A + δ ≤ d.1 ∧ size X B + δ ≤ d.2-c) ∨
     (17/25 + δ ≤ size X A ∧ size X A + δ ≤ d.1-c ∧
        9/50 + δ ≤ size X B ∧ size X B + δ ≤ d.2))

def possibleKey (u : UnitLen) (k : ℕ) (δ c : ℝ) (L : List ℕ) (d : ℝ × ℝ) :=
  ∃ X A B, key (mark u X) (A ∪ B) = L ∧ gapChoice k δ c X A B d

def passages (k : ℕ) (δ c : ℝ) (X : ℕ) (T : Parts) :=
  ∃ A B d, A ∪ B = T ∧ gapChoice k δ c X A B d

lemma gapChoice.limited (h : gapChoice k δ c X A B d) (hd : 0 ≤ δ) (hc : 0 ≤ c) :
    size X (A ∪ B) ≤ 2 := by
  have ha := h.2.2.2.1
  have hb := h.2.2.1.right
  rw [size_join h.1]
  unfold level at ha
  rcases h.2.2.2.2 with ⟨_,h₁,h₂⟩|⟨_,h₁,_,h₂⟩ <;> linarith

lemma gapChoice.transport (h : gapChoice k δ c X A B d) (hu : k * u.val ≤ δ)
    (hs : key (mark u Y) S = key (mark u X) A)
    (ht : key (mark u Y) T = key (mark u X) B) :
    usable P (mark u Y) S T Y d.1 d.2 c := by
  have h₁ : A.card ≤ k := (card_le_card subset_union_left).trans h.2.1
  have h₂ : B.card ≤ k := (card_le_card subset_union_right).trans h.2.1
  rcases h.2.2.2.2 with ⟨hl,ha,hb⟩|⟨hl,ha,hr,hb⟩
  · left
    constructor
    · intro V _ hV
      obtain ⟨hs₁,hs₂⟩ := mark_close hu (hV.trans hs) h₁
      exact ⟨by linarith,hs₂.trans ha⟩
    intro V _ hV
    exact ⟨size_nn _ _,(mark_close hu (hV.trans ht) h₂).2.trans hb⟩
  right
  constructor
  · intro V _ hV
    obtain ⟨hs₁,hs₂⟩ := mark_close hu (hV.trans hs) h₁
    exact ⟨by linarith,hs₂.trans ha⟩
  intro V _ hV
  obtain ⟨hs₁,hs₂⟩ := mark_close hu (hV.trans ht) h₂
  exact ⟨by linarith,hs₂.trans hb⟩

lemma possibleKey.witness (h : possibleKey u k δ c L d) (hu : k * u.val ≤ δ)
    (ht : key (mark u Y) T = L) :
    ∃ S B, Disjoint S B ∧ S ∪ B = T ∧ usable P (mark u Y) S B Y d.1 d.2 c := by
  obtain ⟨X,A,B,he,hg⟩ := h
  obtain ⟨S,U,hd,hh,hS,hU⟩ := matchingSplit hg.1 (ht.trans he.symm)
  exact ⟨S,U,hd,hh,hg.transport hu hS hU⟩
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
variable {T A B : Parts} {X k n : ℕ} {L : List ℕ}
  {δ c : ℝ} {u : UnitLen} {d : ℝ × ℝ}

lemma label_cell (hu : 2 ≤ u.val*n) (ht : size X T ≤ 2) (hk : T.card ≤ k) :
    key (mark u X) T ∈ cells (n+1) k n 0 := by
  have hh : (key (mark u X) T).sum ≤ n := by
    have he := (mark_range u X T).1.trans (ht.trans hu)
    exact_mod_cast (le_of_mul_le_mul_left he u.pos)
  apply in_cells (key_sorted _ _) (by rw [key_length]; exact hk) hh
  intro i hi
  apply Nat.lt_succ_of_le
  exact (List.single_le_sum (fun _ _ => Nat.zero_le _) _ hi).trans hh

lemma possibilities (u : UnitLen) (k : ℕ) (hδ : 0 ≤ δ) (hc : 0 ≤ c) :
    ∃ F : Finset (List ℕ), ∀ L, L ∈ F ↔ ∃ d, possibleKey u k δ c L d := by
  obtain ⟨n,hn⟩ := exists_nat_ge (2/u.val)
  have he : 2 ≤ u.val*n := by rw [mul_comm]; exact (div_le_iff₀ u.pos).mp hn
  refine ⟨(cells (n+1) k n 0).toFinset.filter (fun L => ∃ d, possibleKey u k δ c L d),?_⟩
  intro L
  rw [mem_filter,List.mem_toFinset]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨d,X,A,B,rfl,hg⟩ := h
  exact label_cell he (hg.limited hδ hc) hg.2.1

lemma budget_options {F : Finset (List ℕ)}
    (h : ∀ L ∈ F, ∃ d, possibleKey u k δ c L d) :
    ∃ D, fitsCost D ∧ ∀ L ∈ F, ∃ d ∈ D, possibleKey u k δ c L d := by
  classical
  choose! g hg using h
  refine ⟨F.image g,?_,fun L hL => ⟨g L,mem_image_of_mem _ hL,hg L hL⟩⟩
  intro d hd
  obtain ⟨L,hL,rfl⟩ := mem_image.mp hd
  obtain ⟨X,A,B,_,hv⟩ := hg L hL
  exact ⟨hv.2.2.1,hv.2.2.2.1⟩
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
variable {X Y k : ℕ} {δ c τ : ℝ} {u : UnitLen} {T : Parts}

lemma passage_cap (hu : (k:ℝ) * u.val ≤ δ) (hδ : δ ≤ 1) (hc : 0 ≤ c)
    (he : ∃ d, possibleKey u k δ c (key (mark u X) T) d) :
    size X T ≤ 3 := by
  obtain ⟨d,Y,A,B,hL,hg⟩ := he
  have ht := mark_close hu hL.symm hg.2.1
  have hd : 0 ≤ δ := (mul_nonneg (Nat.cast_nonneg _) u.pos.le).trans hu
  linarith only [ht.2,hg.limited hd hc,hδ]

theorem arrangements (k : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hc : 0 ≤ c) (g : Side)
    (hg : ∀ m, separated m g) (z : ℕ) (τ : ℝ) :
    ∃ p : ℕ → Chosen,
      labelled z τ c (fun X => supplement (p X) (g X)) ∧
      (∀ X T, passages k δ c X T → p X T) ∧
      (∀ X T, p X T → size X T ≤ 3) := by
  let u : UnitLen := ⟨δ/((k:ℝ)+1),by positivity⟩
  have hu : k * u.val ≤ δ := by
    dsimp only [u]
    rw [←mul_div_assoc]
    exact (div_le_iff₀ (by positivity : 0 < (k:ℝ)+1)).mpr (by linarith)
  obtain ⟨F,hF⟩ := possibilities u k hδ.le hc
  obtain ⟨D,hD,h⟩ := budget_options (fun L => (hF L).mp)
  let p : ℕ → Chosen := fun X T => key (mark u X) T ∈ F
  refine ⟨p,⟨D,F,mark u,fun _ => g,hD,fun L _ => hg _,?_⟩,?_,?_⟩
  · apply Eventually.of_forall
    intro X T _
    refine ⟨?_,?_⟩
    swap
    · by_cases hT : p X T
      · simp [supplement,hT,show key (mark u X) T ∈ F from hT]
      simp [supplement,hT,show key (mark u X) T ∉ F from hT]
    intro hv
    obtain ⟨d,hd,hw⟩ := h _ hv
    exact ⟨d,hd,hw.witness hu rfl⟩
  · intro X T ht
    obtain ⟨A,B,d,rfl,hh⟩ := ht
    exact (hF _).mpr ⟨d,X,A,B,rfl,hh⟩
  intro X T ht
  exact passage_cap hu hδ' hc ((hF _).mp ht)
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
variable {k X : ℕ} {N K v ε Z I c B δ κ t₀ τ : ℝ} {H g : Side}
  {P T : Parts} {f : MeasureFn} {q p : Chosen}

lemma purchase_mono (hh : ∀ T ⊆ P, level < size X T → ¬q T → 0 ≤ f T)
    (hp : ∀ T ⊆ P, level < size X T → q T → p T) :
    balance P (acquire X q f) ≤ balance P (acquire X p f) := by
  apply sum_le_sum
  intro T hT
  apply mul_le_mul_of_nonneg_right _ (mon_nn dens_nn T)
  have ht := mem_powerset.mp hT
  unfold acquire
  by_cases h : size X T ≤ level
  · simp [h]
  have hl := lt_of_not_ge h
  by_cases he : q T
  · simp [he,hp T ht hl he]
  by_cases hd : p T
  · simpa only [h,he,hd,or_true,or_false,ite_false,ite_true] using hh T ht hl he
  simp [h,hd,he]

structure recoverable (P : Parts) (X k : ℕ) (δ c N K κ B I : ℝ) (f H : MeasureFn) : Prop where
  limit : absolute P X B f
  control : covered P X N K κ H f
  missing : ∀ T ⊆ P, level < size X T → ¬passages k δ c X T → 0 ≤ f T
  lower : I ≤ balance P (acquire X (passages k δ c X) f)

lemma recoverable.purchase (h : recoverable P X k δ c N K κ B I f (H X))
    (hp : ∀ T, passages k δ c X T → p T) (hs : ∀ T, p T → size X T ≤ 3) :
    Contract P X N K κ B (acquire X p f) (supplement p f) (H X) ∧
      I ≤ balance P (acquire X p f) := by
  refine ⟨⟨?_,?_,?_,agree_acquire _ _ _ _,f,?_,h.control⟩,
    h.lower.trans (purchase_mono h.missing (fun T _ _ => hp T))⟩
  · intro T ht
    unfold acquire
    split
    · exact h.limit T ht
    rw [abs_zero]
    exact (abs_nonneg _).trans (h.limit T ht)
  · intro T ht
    unfold supplement
    split
    · exact h.limit T ht
    rw [abs_zero]
    exact (abs_nonneg _).trans (h.limit T ht)
  · intro T _ hw
    apply hs
    by_contra hn
    exact hw (ite_eq_right hn)
  intro T ht
  unfold acquire
  split
  · exact le_rfl
  next hn =>
    exact h.missing T ht (lt_of_not_ge (not_or.mp hn).1) (mt (hp T) (not_or.mp hn).2)

theorem recuperate (ht₀ : 0 < t₀) (p : Majorant ε Z v H) (hp : v < I)
    (hn : 7/4 < N) (hn' : N < 9/5) (hk : 0 < κ) (hk' : κ ≤ N - 7/4)
    (ha : 2-N+κ/2 ≤ c) (hc : c ≤ 20001/100000) (hb : 0 < B)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hg : ∀ m, separated m g)
    (h : ∀ τ : ℝ, 0 < τ → τ ≤ t₀ → ∀ z : ℕ, ∀ᶠ X : ℕ in atTop,
      recoverable (stock z X τ) X k δ c N K κ B I (g X) (H X)) :
    ∃ A : Strip, A.b < 1/4 ∧ ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℕ in atTop,
      η * X ≤ ((A.candidates K X).card : ℝ) := by
  apply approved ht₀ p hp hn hn' hk hk' ha hc hb
  intro τ ht ht'
  have hh : 0 ≤ c := by linarith only [ha,hn',hk]
  choose q hq hq' htq using (fun z => arrangements k hd hd' hh g hg z τ)
  refine ⟨(fun z X => acquire X (q z X) (g X)),(fun z X => supplement (q z X) (g X)),hq,?_⟩
  intro z
  filter_upwards [h τ ht ht' z] with X hx
  exact hx.purchase (hq' z X) (htq z X)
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
variable {k X i : ℕ} {T : Parts} {L : List ℕ} {f : ℕ → ℕ}

def matchesLabel (f : ℕ → ℕ → ℕ) (L : List ℕ) (X : ℕ) (T : Parts) : ℝ :=
  if key (f X) T = L then 1 else 0

lemma match_cons (hs : sorted (i :: L)) {p : ℕ} (hp : p ∈ T) (hi : f p = i) :
    key f (T.erase p) = L ↔ key f T = i :: L := by
  constructor
  · intro hh
    have he : ∀ q ∈ T.erase p, f p ≤ f q := by
      intro q hq
      rw [hi]
      apply (List.pairwise_cons.mp hs).1 (f q)
      rw [←hh,key_mem]
      exact ⟨q,hq,rfl⟩
    have hk := key_min f (notMem_erase p T) he
    rwa [insert_erase hp,hh,hi] at hk
  intro h
  rw [key_erase f hp,hi,h,List.erase_cons_head]

lemma match_sum (f : ℕ → ℕ → ℕ) (X : ℕ) (T : Parts) (hs : sorted (i :: L)) :
    shear (fun Y p => if f Y p = i then 1 else 0) (matchesLabel f L) X T =
    ((i::L).count i : ℝ) * matchesLabel f (i::L) X T := by
  let v := matchesLabel f (i::L) X T
  have he : shear (fun Y p => if f Y p = i then 1 else 0) (matchesLabel f L) X T =
      ∑ _p ∈ T.filter (fun p => f X p = i), v := by
    rw [shear,sum_filter]
    apply sum_congr rfl
    intro p hp
    by_cases h : f X p = i
    · simp only [v,matchesLabel,h,ite_true,one_mul,match_cons hs hp h]
    simp [h]
  rw [he,sum_const,nsmul_eq_mul,←key_count]
  by_cases heq : key (f X) T = i::L
  · rw [heq]
  simp [v,matchesLabel,heq]

lemma separated.label (k : ℕ) (f : ℕ → ℕ → ℕ) (L : List ℕ) :
    separated k (matchesLabel f L) := by
  induction L with
  | nil =>
    apply Tensor.equal (separated.empty k)
    intro X A B _ _ _
    have he : key (f X) (A ∪ B) = [] ↔ A ∪ B = ∅ := by
      rw [←List.length_eq_zero_iff,key_length,card_eq_zero]
    simp only [matchesLabel,he]
  | cons i L ih =>
    by_cases hs : sorted (i::L)
    · have hh := (tame.fixed 1).cut fun X p => f X p = i
      have hi : ((i::L).count i : ℝ) ≠ 0 := by simp; positivity
      apply Tensor.equal ((separated.fixed k (((i::L).count i : ℝ)⁻¹)).mul (ih.shear hh))
      intro X A B _ _ _
      dsimp only
      rw [match_sum _ _ _ hs,inv_mul_cancel_left₀ hi]
    apply Tensor.equal (separated.fixed k 0)
    intro X A B _ _ _
    have he : key (f X) (A ∪ B) ≠ i::L := fun h => hs (h ▸ key_sorted _ _)
    simp [matchesLabel,he]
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
abbrev Angle := List ℕ → ℤ

def figure (u : UnitLen) (X : ℕ) (D : Support) (P : ℕ → Bank) (W : Angle) : Menu :=
  fun r A => if profileKey u X A ∈ D then
    (P r (profileKey u X A)).atParts u (score X) A +
      (if r = 0 then -(W (profileKey u X A):ℝ) * mon (fraction u X) A else 0)
    else 0

lemma tame.fraction (u : UnitLen) : tame (Lift.fraction u) := by
  refine ⟨1,zero_lt_one,?_⟩
  intro X p _
  rw [abs_of_nonneg (fraction_range u X p).1]
  exact (fraction_range u X p).2

lemma particle_rate (u : UnitLen) (w : ℕ → ℝ) :
    tame (fun X q => delta u w (score X q)) := by
  obtain ⟨C,hC,hh⟩ := tame.score
  let I := range (label u C+1)
  refine ⟨(∑ i ∈ I, |w i|)+1,by positivity,?_⟩
  intro X p hp
  have hi : label u (score X p) ∈ I := by
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    exact div_le_div_of_nonneg_right ((le_abs_self _).trans (hh X p hp)) u.pos.le
  have hs := single_le_sum (f:=fun i => |w i|) (fun i _ => abs_nonneg _) hi
  change |w (label u (score X p)) * fraction u X p| ≤ _
  rw [abs_mul,abs_of_nonneg (fraction_range u X p).1]
  exact (mul_le_of_le_one_right (abs_nonneg _) (fraction_range u X p).2).trans
    (hs.trans (le_add_of_nonneg_right zero_le_one))

lemma separated.atParts (k : ℕ) (u : UnitLen) (v : Plane) :
    separated k (fun X T => v.atParts u (score X) T) :=
  (separated.fixed k (v.base : ℝ)).add
    (separated.total k (particle_rate u (fun i => (v.slope i : ℝ))))

lemma separated.sum {α : Type} (k : ℕ) (D : Finset α) (F : α → Side)
    (h : ∀ i ∈ D, separated k (F i)) :
    separated k (fun X T => ∑ i ∈ D, F i X T) :=
  Tensor.sum D (fun i X A B => F i X (A ∪ B)) h

lemma separated.figure (k : ℕ) (u : UnitLen) (D : Support) (P : ℕ → Bank)
    (W : Angle) (r : ℕ) : separated k (fun X T => Scope.figure u X D P W r T) := by
  let F : List ℕ → Side := fun L X T =>
    matchesLabel (mark u) L X T * ((P r L).atParts u (score X) T +
      (if r = 0 then -(W L:ℝ)*mon (fraction u X) T else 0))
  have he : ∀ L ∈ D.toFinset, separated k (F L) := by
    intro L _
    refine (separated.label k (mark u) L).mul ((separated.atParts k u (P r L)).add ?_)
    by_cases hr : r = 0
    · simp only [hr,ite_true]
      exact (separated.fixed k _).mul (separated.prod k (tame.fraction u))
    simp only [hr,ite_false]
    exact separated.fixed k 0
  apply Tensor.equal (separated.sum k D.toFinset F he)
  intro X A B _ _ _
  simp only [F,matchesLabel,ite_mul,one_mul,zero_mul,sum_ite_eq,List.mem_toFinset,
    Scope.figure,profileKey]
  rfl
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
variable {k : ℕ} {f g : Side}

lemma separated.sub (hf : separated k f) (hg : separated k g) :
    separated k (fun X T => f X T - g X T) := by
  apply Tensor.equal (hf.add ((separated.fixed k (-1)).mul hg))
  intro X A B _ _ _
  simp [sub_eq_add_neg]

lemma separated.blend (hf : separated k f) (hg : separated k g)
    (u : UnitLen) (j : ℕ) (c : ℝ) (r : ℕ) :
    separated k (fun X T => Scope.blend u j X c r (f X T) (g X T) (low X (grain u j) T)) := by
  have hd := (separated.powder k u j (r+1)).restrict (fun X p => score X p < grain u j)
  have hw := (accent_price k c u j r).restrict (fun X p => score X p < grain u j)
  exact (hf.mul (hd.sub hw)).add (hg.mul hw)

lemma separated.together (u : UnitLen) (j : ℕ) (c : ℝ) (n : ℕ) (a b : ℕ → Menu)
    (ha : ∀ r, separated k (fun X T => a X r T))
    (hb : ∀ r, separated k (fun X T => b X r T)) :
    separated k (fun X => Scope.together u j X c n (a X) (b X)) := by
  have h₀ := (separated.prod k tame.score).restrict (fun X p => score X p < grain u j)
  have h₁ := (ha 0).restrict (fun X p => grain u j ≤ score X p)
  have h₂ := (separated.powder k u j 0).restrict (fun X p => score X p < grain u j)
  let F : ℕ → Side := fun r X T => Scope.blend u j X c r
    (a X (r+1) (tall X (grain u j) T)) (b X (r+1) (tall X (grain u j) T))
    (low X (grain u j) T)
  have hs : ∀ r ∈ range n, separated k (F r) := by
    intro r _
    exact ((ha (r+1)).restrict (fun X p => grain u j ≤ score X p)).blend
      ((hb (r+1)).restrict (fun X p => grain u j ≤ score X p)) u j c r
  exact h₀.mul ((h₁.mul h₂).add (separated.sum k (range n) F hs))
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
variable {A B T P U : Parts} {z X p : ℕ} {r : ℝ} {w : ℕ → ℝ}

def asMass (X : ℕ) (P : Parts) (f : MeasureFn) (r : ℝ) :=
  ∑ T ∈ short X r P, mon (wt X) T * f T

lemma lost_one (hw : ∀ p, 0 ≤ w p) (P : Parts) (p : ℕ) :
    (∑ T ∈ P.powerset, if p ∈ T then mon w T else 0) ≤
      w p * ∑ T ∈ P.powerset, mon w T := by
  rw [←sum_filter,mul_sum]
  let D := P.powerset.filter (fun T => p ∈ T)
  let d := fun T : Parts => T.erase p
  have he : ∀ T ∈ D, insert p (d T) = T :=
    fun T hT => insert_erase (mem_filter.mp hT).2
  have hi : Set.InjOn d D := by
    intro S hS T hT h
    exact (he S hS).symm.trans ((congrArg (insert p) h).trans (he T hT))
  have hsub : D.image d ⊆ P.powerset := by
    intro V hV
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hV
    exact mem_powerset.mpr ((erase_subset p T).trans (mem_powerset.mp (mem_filter.mp hT).1))
  refine LE.le.trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun T _ _ => mul_nonneg (hw _) (mon_nn hw T)))
  rw [sum_image hi]
  exact sum_le_sum fun T hT => le_of_eq
    (mul_prod_erase T w (mem_filter.mp hT).2).symm

lemma lost_all (hw : ∀ p, 0 ≤ w p) (P A : Parts) :
    (∑ T ∈ P.powerset, if Disjoint T A then 0 else mon w T) ≤
      (∑ p ∈ A, w p) * ∑ T ∈ P.powerset, mon w T := by
  rw [sum_mul]
  refine LE.le.trans ?_ (sum_le_sum fun p (_ : p ∈ A) => lost_one hw P p)
  rw [sum_comm]
  apply sum_le_sum
  intro T _
  by_cases hd : Disjoint T A
  · rw [ite_eq_left hd]
    exact sum_nonneg fun p _ => ite_nonneg (mon_nn hw T) le_rfl
  obtain ⟨p,hp,hA⟩ := not_disjoint_iff.mp hd
  rw [ite_eq_right hd]
  apply LE.le.trans _ (single_le_sum (f:=fun q => if q ∈ T then mon w T else 0)
    (fun q _ => ite_nonneg (mon_nn hw T) le_rfl) hA)
  rw [ite_eq_left hp]

lemma mass_sdiff (P A : Parts) (X : ℕ) (r : ℝ) (hr : r ≤ 1) (R : Program) :
    |asMass X P (eval (score X) R) r - asMass X (P \ A) (eval (score X) R) r| ≤
      (∑ p ∈ A, wt X p) * (∑ T ∈ P.powerset, mon (wt X) T) * weight R := by
  have he : short X r (P \ A) = (short X r P).filter (fun T => Disjoint T A) := by
    ext T
    simp only [mem_filter,short_mem,subset_sdiff]
    tauto
  unfold asMass
  rw [he,sum_filter,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine LE.le.trans ?_ (mul_le_mul_of_nonneg_right (lost_all (wt_nn X) P A) (weight_pos R).le)
  rw [sum_mul]
  refine LE.le.trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show short X r P ⊆ P.powerset from filter_subset _ _)
    (fun T _ _ => mul_nonneg (ite_nonneg le_rfl (mon_nn (wt_nn X) _)) (weight_pos R).le))
  apply sum_le_sum
  intro T hT
  by_cases hd : Disjoint T A
  · simp [hd]
  have hp : ∀ p ∈ T, score X p ≤ 2 := by
    intro p hp
    exact (single_le_sum (f:=score X) (fun _ _ => score_nn _ _) hp).trans
      ((short_mem.mp hT).2.trans (hr.trans (by norm_num)))
  rw [ite_eq_right hd,ite_eq_right hd,sub_zero,abs_mul,abs_of_nonneg (mon_nn (wt_nn X) _)]
  exact mul_le_mul_of_nonneg_left (eval_bound _ _ _ hp) (mon_nn (wt_nn X) T)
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
variable {x a b s t q : ℝ} {n : ℕ}

lemma cap_expand (x y : ℝ) (n : ℕ) :
    (x+y)^n / (n.factorial:ℝ) =
      ∑ j ∈ range (n+1), (x^j/(j.factorial:ℝ)) * (y^(n-j)/((n-j).factorial:ℝ)) := by
  rw [add_pow,sum_div]
  apply sum_congr rfl
  intro j hj
  have hk : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  have he := (Nat.cast_inj (R := ℝ)).mpr (Nat.choose_mul_factorial_mul_factorial hk)
  rw [Nat.cast_mul,Nat.cast_mul] at he
  have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (j.factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((n-j).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  rw [← he]
  ring

lemma cap_inside (hb : 0 ≤ b) (ht : t ≤ a-b*q) (x : ℝ) (n : ℕ) :
    (if x ≤ q then cap t n (a-b*x) else 0) =
      ∑ j ∈ range (n+1), b^j * cap t (n-j) (a-b*q) * cap x j q := by
  by_cases hx : x ≤ q
  · have hh : t ≤ a-b*x := ht.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hx hb) _)
    simp only [hx,cap,hh,ht,ite_true]
    rw [show a - b*x - t = b*(q-x) + (a-b*q-t) by ring,cap_expand]
    exact sum_congr rfl fun _ _ => by rw [mul_pow]; ring
  simp [cap,hx]

lemma cap_cross (hb : 0 < b) (ht : a-b*q < t) (x : ℝ) (n : ℕ) :
    (if x ≤ q then cap t n (a-b*x) else 0) =
      b^n * cap x n ((a-t)/b) := by
  have he : t ≤ a-b*x ↔ x ≤ (a-t)/b := by
    rw [le_div_iff₀ hb]
    constructor <;> intro h <;> nlinarith
  by_cases hx : x ≤ (a-t)/b
  · have hy : x ≤ q := hx.trans (by rw [div_le_iff₀ hb]; nlinarith)
    simp only [hy,cap,he,hx,ite_true]
    rw [←mul_div_assoc,←mul_pow,mul_sub,mul_div_cancel₀ _ hb.ne']
    ring
  simp [cap,he,hx]

def upperPrimitive (s : ℝ) (m : ℕ) (t : ℝ) (n : ℕ) (a b q : ℝ) :=
  if t ≤ a-b*q then
    ∑ j ∈ range (n+1), b^j * cap t (n-j) (a-b*q) * cap s (m+j) q
  else if 0 < b then b^n * cap s (m+n) ((a-t)/b) else 0

def swept (z X : ℕ) (f : MeasureFn) (t : ℝ) (n : ℕ) (a b q : ℝ) :=
  ∑ T ∈ (pool z X).powerset, mon (wt X) T * f T *
    (if size X T ≤ q then cap t n (a-b * size X T) else 0)

lemma swept_inside (z X : ℕ) (f : MeasureFn) (hb : 0 ≤ b) (ht : t ≤ a-b*q) (n : ℕ) :
    swept z X f t n a b q =
      ∑ j ∈ range (n+1), b^j * cap t (n-j) (a-b*q) * Columns.slice z X f j q := by
  simp only [swept,cap_inside hb ht,Columns.slice,totalAt,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma swept_cross (z X : ℕ) (f : MeasureFn) (hb : 0 < b) (ht : a-b*q < t) (n : ℕ) :
    swept z X f t n a b q =
      b^n * Columns.slice z X f n ((a-t)/b) := by
  simp only [swept,cap_cross hb ht,Columns.slice,totalAt,mul_sum]
  exact sum_congr rfl fun _ _ => by ring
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
variable {z : ℕ} {s t a b q : ℝ} {m : ℕ} {f : Side}

lemma slice_flow (h : Asymptotic z f s m) (hp : ∀ X T, 0 ≤ f X T)
    (hs : 0 ≤ s) (hq : q ≤ 1) (j : ℕ) :
    Tendsto (fun X => Columns.slice z X (f X) j q) atTop (nhds (cap s (m+j) q)) := by
  by_cases h₀ : 0 ≤ q
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [h _ (half_pos he)] with X hX
    rw [Real.dist_eq]
    exact (slice_bound hs (half_pos he).le (hp X) hX j q h₀ hq).trans_lt (half_lt_self he)
  have hn : ∀ X T, ¬size X T ≤ q :=
    fun X T ht => h₀ ((size_nn X T).trans ht)
  have hq' : ¬s ≤ q := fun V => h₀ (hs.trans V)
  simp only [Columns.slice,totalAt,cap,hq',hn,ite_false,mul_zero,sum_const_zero]
  exact tendsto_const_nhds

lemma swept_flow (h : Asymptotic z f s m) (hp : ∀ X T, 0 ≤ f X T)
    (hs : 0 ≤ s) (hb : 0 ≤ b) (hq : q ≤ 1) (t : ℝ) (n : ℕ) :
    Tendsto (fun X => swept z X (f X) t n a b q) atTop
      (nhds (upperPrimitive s m t n a b q)) := by
  unfold upperPrimitive
  by_cases ht : t ≤ a-b*q
  · simp only [ht,ite_true,swept_inside _ _ _ hb ht]
    exact tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul
      (slice_flow h hp hs hq j)
  rw [ite_eq_right ht]
  by_cases h₁ : 0 < b
  · have hr : (a-t)/b ≤ 1 := by
      apply le_trans _ hq
      rw [div_le_iff₀ h₁]
      nlinarith
    simp only [h₁,ite_true,swept_cross _ _ _ h₁ (lt_of_not_ge ht)]
    exact tendsto_const_nhds.mul (slice_flow h hp hs hr n)
  have hz := le_antisymm (not_lt.mp h₁) hb
  simp only [hz,zero_mul,sub_zero] at ht
  simp only [lt_irrefl,ite_false,hz,swept,zero_mul,sub_zero,cap,ht,mul_zero,sum_const_zero,ite_self]
  exact tendsto_const_nhds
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
variable {z X : ℕ} {l q a b : ℝ} {A : Parts}

lemma mass_omit_limit (z : ℕ) (R : Program) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ A ⊆ pool z X, size X A ≤ 1 → ∀ r ≤ (1:ℝ),
      |asMass X (pool z X \ A) (eval (score X) R) r -
        asMass X (pool z X) (eval (score X) R) r| ≤ δ := by
  have hh := weight_pos R
  let ε := δ/(Real.exp 4 * weight R)
  have he : 0 < ε := by unfold ε; positivity
  filter_upwards [vanishing z he,pool_total z] with X hv ht
  intro A hA hs r hr
  rw [abs_sub_comm]
  apply (mass_sdiff _ _ X r hr R).trans
  apply LE.le.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (hv A hA hs) ht (sum_nonneg fun _ _ => mon_nn (wt_nn X) _) he.le) hh.le)
  rw [mul_assoc]
  exact (div_mul_cancel₀ _ (ne_of_gt (mul_pos (Real.exp_pos _) hh))).le

set_option maxHeartbeats 600000 in
lemma basis_mixed (z : ℕ) (L : Shape) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ A ⊆ pool z X, size X A ≤ 1 → ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      |asMass X (pool z X \ A) (basis (score X) L) r - cap (Columns.cut L) (Columns.degree L) r| ≤ δ := by
  filter_upwards [basis_asymptotic z L _ (half_pos hd),
    mass_omit_limit z [(1,L)] (half_pos hd)] with X hx hv
  intro A hA hs r hr hr'
  have hh := hv A hA hs r hr'
  simp only [eval,one_mul,add_zero] at hh
  exact (abs_sub_le _ _ _).trans
    ((add_le_add hh (hx r hr hr')).trans_eq (add_halves δ))

def archRange (X : ℕ) (P : Parts) (l q : ℝ) :=
  (short X q P).filter fun A => l < size X A

lemma arch_mem (X : ℕ) (P : Parts) (l q : ℝ) (A : Parts) :
    A ∈ archRange X P l q ↔ A ⊆ P ∧ l < size X A ∧ size X A ≤ q := by
  simp only [archRange,mem_filter,short_mem]
  tauto

def crossing (X : ℕ) (P : Parts) (l q a b : ℝ) (f g : MeasureFn) :=
  ∑ A ∈ archRange X P l q,
    mon (wt X) A * f A * asMass X (P \ A) g (a-b * size X A)

lemma arch_identity (z X : ℕ) (hl : l ≤ q) (a b : ℝ) (f : MeasureFn) (t : ℝ) (n : ℕ) :
    (∑ A ∈ archRange X (pool z X) l q,
      mon (wt X) A * f A * cap t n (a-b * size X A)) =
    swept z X f t n a b q - swept z X f t n a b l := by
  have he : archRange X (pool z X) l q =
      (pool z X).powerset.filter (fun A => l < size X A ∧ size X A ≤ q) := by
    ext A
    rw [arch_mem,mem_filter,mem_powerset]
  rw [he,sum_filter,swept,swept,←sum_sub_distrib]
  apply sum_congr rfl
  intro T _
  by_cases hT : size X T ≤ l
  · simp [hT,hT.trans hl,not_lt.mpr hT]
  simp [hT,lt_of_not_ge hT, mul_ite]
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
variable {z X : ℕ} {l q a b : ℝ}

structure JoinBand (l q a b : ℝ) : Prop where
  low : l ≤ q
  high : q ≤ 1
  rate : 0 ≤ b
  first : 0 ≤ a-b*q
  last : a-b*l ≤ 1

def bridgeValue (L R : Shape) (l q a b : ℝ) :=
  upperPrimitive (Columns.cut L) (Columns.degree L) (Columns.cut R) (Columns.degree R) a b q -
  upperPrimitive (Columns.cut L) (Columns.degree L) (Columns.cut R) (Columns.degree R) a b l

set_option maxHeartbeats 900000 in
lemma bridge_limit (z : ℕ) (L R : Shape) (h : JoinBand l q a b) :
    Tendsto (fun X => crossing X (pool z X) l q a b (basis (score X) L) (basis (score X) R))
      atTop (nhds (bridgeValue L R l q a b)) := by
  let C := Real.exp 4 * weight [(1,L)]
  have hc : 0 < C := mul_pos (Real.exp_pos _) (weight_pos _)
  have hf := swept_flow (a:=a) (basis_asymptotic z L) (fun _ _ => basis_nn _ _ _)
    (cut_nn L) h.rate h.high (Columns.cut R) (Columns.degree R)
  have hg := swept_flow (a:=a) (basis_asymptotic z L) (fun _ _ => basis_nn _ _ _)
    (cut_nn L) h.rate (h.low.trans h.high) (Columns.cut R) (Columns.degree R)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := ε/2/C
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [basis_mixed z R hd, pool_total z,
    Metric.tendsto_nhds.mp (hf.sub hg) _ (half_pos he)] with X hx hp ht
  rw [Real.dist_eq] at ht ⊢
  rw [← arch_identity z X h.low] at ht
  refine (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_le_of_lt ?_ ht).trans_eq (add_halves ε))
  unfold crossing
  rw [←sum_sub_distrib]
  let I := archRange X (pool z X) l q
  have hI : I ⊆ (pool z X).powerset := fun A ha =>
    mem_powerset.mpr ((arch_mem _ _ _ _ _).mp ha).1
  have hb : (∑ A ∈ I, mon (wt X) A) ≤ Real.exp 4 :=
    (sum_le_sum_of_subset_of_nonneg hI (fun A _ _ => mon_nn (wt_nn X) A)).trans hp
  have hc' : (∑ A ∈ I, mon (wt X) A * (weight [(1,L)]*δ)) ≤ ε/2 := by
    rw [←sum_mul]
    refine (mul_le_mul_of_nonneg_right hb (mul_pos (weight_pos _) hd).le).trans ?_
    rw [←mul_assoc]
    exact (mul_div_cancel₀ _ hc.ne').le
  refine (abs_sum_le_sum_abs _ _).trans (LE.le.trans ?_ hc')
  apply sum_le_sum
  intro A hA
  obtain ⟨ha,hl,hq⟩ := (arch_mem _ _ _ _ _).mp hA
  have hh := hq.trans h.high
  have h₀ := h.first.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hq h.rate) a)
  have h₁ := (sub_le_sub_left (mul_le_mul_of_nonneg_left hl.le h.rate) a).trans h.last
  have he : ∀ p ∈ A, score X p ≤ 2 := fun p hA =>
    (single_le_sum (f:=score X) (fun _ _ => score_nn _ _) hA).trans (hh.trans (by norm_num))
  have hs := eval_bound (score X) [(1,L)] A he
  simp only [eval,one_mul,add_zero] at hs
  rw [←mul_sub,mul_assoc,abs_mul,abs_of_nonneg (mon_nn (wt_nn X) _),abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hs (hx _ ha hh _ h₀ h₁)
    (abs_nonneg _) (weight_pos _).le) (mon_nn (wt_nn X) _)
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
variable {z X : ℕ} {l q a b : ℝ} {P : Parts}

def basisGain (l q a b : ℝ) (L : Shape) : Program → ℝ
  | [] => 0
  | (α,R)::S => α * bridgeValue L R l q a b + basisGain l q a b L S

def dualGain (l q a b : ℝ) : Program → Program → ℝ
  | [],_ => 0
  | (α,L)::F,G => α * basisGain l q a b L G + dualGain l q a b F G

lemma crossing_first (X : ℕ) (P : Parts) (l q a b c : ℝ) (f g w : MeasureFn) :
    crossing X P l q a b (fun T => c*f T+g T) w =
      c * crossing X P l q a b f w + crossing X P l q a b g w := by
  rw [crossing,crossing,crossing,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun T _ => by ring

lemma crossing_second (X : ℕ) (P : Parts) (l q a b c : ℝ) (f g w : MeasureFn) :
    crossing X P l q a b w (fun T => c*f T+g T) =
      c * crossing X P l q a b w f + crossing X P l q a b w g := by
  have hm (A : Parts) (t : ℝ) : asMass X A (fun T => c*f T+g T) t =
      c * asMass X A f t + asMass X A g t := by
    rw [asMass,asMass,asMass,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [crossing,crossing,crossing,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by rw [hm]; ring

lemma basis_approach (z : ℕ) (L : Shape) (G : Program) (h : JoinBand l q a b) :
    Tendsto (fun X => crossing X (pool z X) l q a b (basis (score X) L) (eval (score X) G))
      atTop (nhds (basisGain l q a b L G)) := by
  induction G with
  | nil =>
    simp only [eval,crossing,asMass,mul_zero,sum_const_zero,basisGain]
    exact tendsto_const_nhds
  | cons c G ih =>
    obtain ⟨v,R⟩ := c
    simp only [eval,crossing_second,basisGain]
    exact (tendsto_const_nhds.mul (bridge_limit z L R h)).add ih

lemma dual_approach (z : ℕ) (F G : Program) (h : JoinBand l q a b) :
    Tendsto (fun X => crossing X (pool z X) l q a b (eval (score X) F) (eval (score X) G))
      atTop (nhds (dualGain l q a b F G)) := by
  induction F with
  | nil =>
    simp only [eval,crossing,mul_zero,zero_mul,sum_const_zero,dualGain]
    exact tendsto_const_nhds
  | cons c F ih =>
    obtain ⟨v,L⟩ := c
    simp only [eval,crossing_first,dualGain]
    exact (tendsto_const_nhds.mul (basis_approach z L G h)).add ih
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
variable {X z k : ℕ} {C c δ v τ : ℝ} {g : Side}

def account (k : ℕ) (δ c : ℝ) (X : ℕ) (P : Parts) (f : MeasureFn) :=
  balance P (acquire X (passages k δ c X) f)

lemma account_remove (ht : 0 < τ) (ht' : τ ≤ 1) (z : ℕ) (k : ℕ) (δ c C : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ f : MeasureFn, absolute (pool z X) X C f →
      account k δ c X (pool z X) f - account k δ c X (stock z X τ) f ≤
        C * (2 * τ * Real.exp 4) := by
  filter_upwards [pool_total z,mass_bound z ht] with X hu hm
  intro f hf
  have he : (stock z X τ).powerset =
      (pool z X).powerset.filter (fun T => Disjoint T (band z X τ)) := by
    ext T
    simp only [stock,mem_powerset,mem_filter,subset_sdiff]
  have hb := (abs_le.mp (hm τ ht.le ht')).2
  have hb' : (∑ p ∈ band z X τ, wt X p) ≤ 2*τ := by
    change mass z X τ ≤ _
    linarith only [hb]
  have hc : 0 ≤ C := by
    have h := hf ∅ (empty_subset _)
    simpa only [mon,prod_empty,mul_one] using (abs_nonneg _).trans h
  have hsum := (lost_all (wt_nn X) (pool z X) (band z X τ)).trans
    (mul_le_mul hb' hu (sum_nonneg fun _ _ => mon_nn (wt_nn X) _) (by positivity))
  rw [account,account,balance,balance,he,sum_filter,←sum_sub_distrib]
  refine LE.le.trans ?_ (mul_le_mul_of_nonneg_left hsum hc)
  rw [mul_sum]
  apply sum_le_sum
  intro T hT
  by_cases hd : Disjoint T (band z X τ)
  · simp [hd]
  rw [ite_eq_right hd,ite_eq_right hd,sub_zero]
  by_cases hp : size X T ≤ level ∨ passages k δ c X T
  · rw [acquire,ite_eq_left hp]
    have he' : mon (wt X) T = mon (score X) T * mon dens T := by
      simp [mon,wt,prod_mul_distrib]
    rw [he',←mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hf T (mem_powerset.mp hT)))
      (mon_nn dens_nn T)
  rw [acquire,ite_eq_right hp,zero_mul]
  exact mul_nonneg hc (mon_nn (wt_nn X) _)

structure Earns (k : ℕ) (δ c : ℝ) (g : Side) (v : ℝ) : Prop where
  missed : ∀ X T, level < size X T → ¬passages k δ c X T → 0 ≤ g X T
  minimum : ∀ z : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    v-ε ≤ account k δ c X (pool z X) (g X)

theorem Earns.density {N K ε Z t₀ κ charge : ℝ} {H : Side}
    (h : Earns k δ c g v) (ht₀ : 0 < t₀) (p : Majorant ε Z charge H) (hp : charge < v)
    (hn : 7/4 < N) (hn' : N < 9/5) (hk : 0 < κ) (hk' : κ ≤ N - 7/4)
    (ha : 2-N+κ/2 ≤ c) (hc : c ≤ 20001/100000) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hg : ∀ m, separated m g) (hC : 0 < C)
    (hb : ∀ X T, |g X T| ≤ C * mon (score X) T)
    (hv : ∀ τ : ℝ, 0 < τ → τ ≤ t₀ → ∀ z : ℕ, ∀ᶠ X : ℕ in atTop,
      covered (stock z X τ) X N K κ (H X) (g X)) :
    ∃ A : Strip, A.b < 1/4 ∧ ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℕ in atTop,
      η * X ≤ ((A.candidates K X).card : ℝ) := by
  let d := (v-charge)/3
  have he : 0 < d := by unfold d; linarith
  have hs : charge < v - 2*d := by unfold d; linarith
  have ht : 0 < min t₀ (min 1 (d / (C * (2 * Real.exp 4)))) := by positivity
  apply recuperate (k:=k) ht p hs hn hn' hk hk' ha hc hC hd hd' hg
  intro τ ht hτ z
  rw [le_min_iff,le_min_iff] at hτ
  have hl : C * (2 * τ * Real.exp 4) ≤ d := by
    have hi := (le_div_iff₀ (by positivity : 0 < C * (2 * Real.exp 4))).mp hτ.2.2
    linarith only [hi]
  filter_upwards [h.minimum z d he, account_remove ht hτ.2.1 z k δ c C,
    hv τ ht hτ.1 z] with X hi hw hf
  refine ⟨fun T _ => hb X T,hf,fun T _ => h.missed X T,?_⟩
  have hw' := (hw (g X) (fun T _ => hb X T)).trans hl
  change v - 2*d ≤ account k δ c X (stock z X τ) (g X)
  linarith only [hw',hi]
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
variable {X : ℕ} {A B P T : Parts} {l q a b : ℝ}

lemma split_totals (P : Parts) (h : Parts → Parts → ℝ) :
    (∑ T ∈ P.powerset, ∑ A ∈ T.powerset, h A (T \ A)) =
      ∑ A ∈ P.powerset, ∑ B ∈ (P \ A).powerset, h A B := by
  rw [sum_sigma',sum_sigma']
  let i := fun Z : (Σ _ : Parts, Parts) => (⟨Z.2,Z.1 \ Z.2⟩ : Σ _ : Parts, Parts)
  let j := fun Z : (Σ _ : Parts, Parts) => (⟨Z.1 ∪ Z.2,Z.1⟩ : Σ _ : Parts, Parts)
  refine sum_bij' (fun Z _ => i Z) (fun Z _ => j Z) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨T,A⟩ hT
    simp only [i,mem_sigma,mem_powerset] at *
    exact ⟨hT.2.trans hT.1,sdiff_subset_sdiff hT.1 (Subset.refl A)⟩
  · rintro ⟨A,B⟩ hA
    simp only [j,mem_sigma,mem_powerset] at *
    exact ⟨union_subset hA.1 (hA.2.trans sdiff_subset),subset_union_left⟩
  · rintro ⟨T,A⟩ hT
    simp only [mem_sigma,mem_powerset] at hT
    simp only [j,i,union_sdiff_of_subset hT.2]
  rintro ⟨A,B⟩ hA
  change Parts at A B
  simp only [mem_sigma,mem_powerset,subset_sdiff] at hA
  have hh : (A ∪ B) \ A = B := by
    apply Finset.ext
    intro p
    rw [Finset.mem_sdiff,Finset.mem_union]
    exact ⟨fun ⟨h,hn⟩ => h.resolve_left hn,fun hp =>
      ⟨Or.inr hp,disjoint_left.mp hA.2.2 hp⟩⟩
  simp only [j,i,hh]

def weave (l q a b : ℝ) (X : ℕ) (f g : MeasureFn) (T : Parts) :=
  ∑ A ∈ T.powerset,
    if (l < size X A ∧ size X A ≤ q) ∧ size X (T \ A) ≤ a-b * size X A then
      f A * g (T \ A) else 0

lemma mon_realized (X : ℕ) (R : Program) (A : Parts) :
    realized X R A * mon dens A = mon (wt X) A * eval (score X) R A := by
  rw [realized,mul_right_comm]
  simp only [mon,wt,prod_mul_distrib]

lemma balance_weave (P : Parts) (X : ℕ) (l q a b : ℝ) (R S : Program) :
    balance P (weave l q a b X (realized X R) (realized X S)) =
      crossing X P l q a b (eval (score X) R) (eval (score X) S) := by
  let H : Parts → Parts → ℝ := fun A B =>
    if (l < size X A ∧ size X A ≤ q) ∧ size X B ≤ a-b * size X A then
      (realized X R A * mon dens A) * (realized X S B * mon dens B) else 0
  have hh : balance P (weave l q a b X (realized X R) (realized X S)) =
      ∑ T ∈ P.powerset, ∑ A ∈ T.powerset, H A (T \ A) := by
    apply sum_congr rfl
    intro T _
    rw [weave,sum_mul]
    apply sum_congr rfl
    intro A hA
    have hd : Disjoint A (T \ A) := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
    have he : mon dens T = mon dens A * mon dens (T \ A) := by
      unfold mon
      rw [←prod_union hd,union_sdiff_of_subset (mem_powerset.mp hA)]
    unfold H
    rw [he]
    split <;> ring
  rw [hh,split_totals,crossing,archRange,sum_filter,short,sum_filter]
  apply sum_congr rfl
  intro A _
  by_cases h : l < size X A ∧ size X A ≤ q
  · simp only [H,h,true_and,ite_true,mon_realized,asMass,short,sum_filter,mul_sum,
      mul_ite,mul_zero]
  by_cases hh : size X A ≤ q
  · have h' : ¬l < size X A := fun g => h ⟨g,hh⟩
    simp [H,h']
  simp [H,hh]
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
variable {X z k : ℕ} {v w l q a b δ c : ℝ} {f g : Side}

def Returns (f : Side) (v : ℝ) :=
  ∀ z, Tendsto (fun X => balance (pool z X) (f X)) atTop (nhds v)

lemma balance_add (P : Parts) (f g : MeasureFn) :
    balance P (fun T => f T+g T) = balance P f + balance P g := by
  simp only [balance,add_mul,sum_add_distrib]

lemma balance_sub (P : Parts) (f g : MeasureFn) :
    balance P (fun T => f T-g T) = balance P f - balance P g := by
  simp only [balance,sub_mul,sum_sub_distrib]

lemma balance_scale (P : Parts) (w : ℝ) (f : MeasureFn) :
    balance P (fun T => w*f T) = w * balance P f := by
  simp only [balance,mul_assoc,mul_sum]

lemma Returns.add (hf : Returns f v) (hg : Returns g w) :
    Returns (fun X T => f X T + g X T) (v+w) := by
  intro z
  simp only [balance_add]
  exact (hf z).add (hg z)

lemma Returns.sub (hf : Returns f v) (hg : Returns g w) :
    Returns (fun X T => f X T - g X T) (v-w) := by
  intro z
  simp only [balance_sub]
  exact (hf z).sub (hg z)

lemma Returns.scale (hf : Returns f v) (w : ℝ) :
    Returns (fun X T => w*f X T) (w*v) := by
  intro z
  simp only [balance_scale]
  exact tendsto_const_nhds.mul (hf z)

lemma Returns.equal (hf : Returns f v) (h : ∀ X T, f X T = g X T) (he : v = w) :
    Returns g w := (show f = g from funext fun X => funext (h X)) ▸ he ▸ hf

lemma Returns.zero : Returns (fun _ _ => 0) 0 := by
  intro z
  simp only [balance,zero_mul,sum_const_zero]
  exact tendsto_const_nhds

lemma Returns.sum {α : Type} (D : Finset α) (F : α → Side) (v : α → ℝ)
    (h : ∀ i ∈ D, Returns (F i) (v i)) :
    Returns (fun X T => ∑ i ∈ D, F i X T) (∑ i ∈ D, v i) := by
  intro z
  have he : ∀ X, balance (pool z X) (fun T => ∑ i ∈ D, F i X T) =
      ∑ i ∈ D, balance (pool z X) (F i X) := by
    intro X
    simp only [balance,sum_mul]
    rw [sum_comm]
  simp only [he]
  exact tendsto_finsetSum D fun i hi => h i hi z

lemma Returns.weave (h : JoinBand l q a b) (R S : Program) :
    Returns (fun X => Scope.weave l q a b X (realized X R) (realized X S))
      (dualGain l q a b R S) := by
  intro z
  simp only [balance_weave]
  exact dual_approach z R S h

lemma Returns.earns (hf : Returns f v) (hv : w ≤ v) (hg : ∀ X T, f X T ≤ g X T)
    (hm : ∀ X T, level < size X T → ¬passages k δ c X T → 0 ≤ g X T ∧ f X T ≤ 0) :
    Earns k δ c g w := by
  refine ⟨fun X T ht hn => (hm X T ht hn).1,?_⟩
  intro z ε he
  filter_upwards [(hf z).eventually (eventually_ge_nhds ((sub_lt_self w he).trans_le hv))] with X hx
  apply hx.trans
  exact sum_le_sum fun T _ => mul_le_mul_of_nonneg_right
    (show f X T ≤ acquire X (passages k δ c X) (g X) T by
      unfold acquire
      split
      · exact hg X T
      next hn => exact (hm X T (lt_of_not_ge (not_or.mp hn).1) (not_or.mp hn).2).2)
    (mon_nn dens_nn T)
end Scope
end Rosser

end Lift
end Profile

end Conjectures.QuadraticPrimes.MarkedCofactor

end
