import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.ExtendedRange

/- Rearrangement of prime sums and approximation of their weighted averages. -/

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

variable {u : UnitLen} {j X m : ℕ} {a : Menu} {f H e : MeasureFn} {N K κ ε : ℝ}

def addUp (e : MeasureFn) (U : Parts) := ∑ T ∈ U.powerset, e T

def uncapped (u : UnitLen) (j X m : ℕ) (a : Menu) (T : Parts) :=
  Lift.bill u j X m a (tall X (grain u j) T) (low X (grain u j) T)

structure Permitted (u : UnitLen) (j X m : ℕ) (a : Menu) (e : MeasureFn) : Prop where
  pos : ∀ T, 0 ≤ e T
  fits : ∀ T, e T ≠ 0 → level < size X T ∧ ∀ p ∈ T, score X p ≤ level
  within : ∀ T, level < size X T → (∀ p ∈ T, score X p ≤ level) →
    e T ≤ uncapped u j X m a T

lemma Permitted.addUp_bound (h : Permitted u j X m a e)
    (hc : Controls u j X m a f) (U : Parts) (hu : ∀ p ∈ U, score X p ≤ level) :
    evaluate X f U + addUp e U ≤ quote u j X m a U := by
  rw [←quote_sum,evaluate,short,sum_filter,addUp,←sum_add_distrib]
  apply sum_le_sum
  intro T ht
  split
  · next h₁ =>
      have hz : e T = 0 := Classical.byContradiction fun ne => not_lt.mpr h₁ (h.fits T ne).1
      rw [hz,add_zero]
      exact hc.1 T h₁
  · next h₁ =>
      rw [zero_add]
      exact h.within T (lt_of_not_ge h₁) (fun p hp => hu p (mem_powerset.mp ht hp))

lemma Permitted.zero (h : Permitted u j X m a e) (hn : N ≤ 9/5)
    (U : Parts) (hu : size X U ≤ N) (p : ℕ) (hp : p ∈ U) (hv : level < score X p) :
    addUp e U = 0 := by
  apply sum_eq_zero
  intro T ht
  by_contra ne
  have hh := h.fits T ne
  have hnp : p ∉ T := fun hm => not_lt.mpr (hh.2 p hm) hv
  have he : size X (U.erase p) + score X p = size X U := sum_erase_add _ _ hp
  have hs := Profile.size_le (X := X) (show T ⊆ U.erase p from
    fun q hq => mem_erase.mpr ⟨fun eq => hnp (eq ▸ hq),mem_powerset.mp ht hq⟩)
  unfold level at *
  linarith only [he,hs,hh.1,hv,hn,hu]

lemma Permitted.tender (h : Permitted u j X m a e) (hc : Controls u j X m a f)
    (hn : N ≤ 9/5) (hη : level-4*ε ≤ ceiling) (hh : ∀ T, 0 ≤ H T)
    (hvis : ∀ U, N-κ ≤ size X U → size X U ≤ N → (∀ p ∈ U, score X p ≤ level) →
      quote u j X m a U ≤ 0)
    (hgiant : ∀ T, N-K-2*κ ≤ size X T → size X T ≤ N-level →
      quote u j X m a T ≤ reward X ε H T) :
    Tender X N K κ f H (addUp e) := by
  refine ⟨fun U hl hu hv => (h.addUp_bound hc U hv).trans (hvis U hl hu hv),h.zero hn,?_,
    fun _ => sum_nonneg (fun T _ => h.pos T)⟩
  intro T hl hu
  refine ((hc.test hn hvis hgiant).shortfall T hl hu).trans (mul_le_mul_of_nonneg_right ?_ (hh T))
  rw [Sift.price,ask]
  apply max_le
  · unfold ceiling level at *
    linarith only [hu,hn]
  linarith only [hη]

end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid


variable {u : UnitLen} {j m n : ℕ} {D : Support} {P : ℕ → Bank}
    {N K κ ε v C d : ℝ} {H : ℕ → MeasureFn}

theorem with_extra {η Z γ : ℝ} {e : ℕ → ℕ → MeasureFn}
    (hZ : 0 ≤ Z) (hE : Earns Z γ (fun z X => addUp (e z X)))
    (he : ∀ z : ℕ, ∀ᶠ X : ℕ in atTop, Permitted u j X n (menu u X D P) (e z X)) (hη : level-4*η ≤ ceiling)
    (ha : 2-N+κ/2 ≤ 20001/100000) (hmin : 1/4 ≤ N-K-2*κ)
    (b : Bounds u j n D P N K κ η H)
    (p : Majorant ε C v H) (hn : 7/4 < N) (hn' : N < 9/5) (hk : 0 < κ)
    (hk' : κ ≤ N - 7/4) (hj : 0 < j) (hm : Even m)
    (hu : u.val*d = level) (h : Regular j m D)
    (hp : v < income d j m n D P + γ) :
    ∃ A : Strip, A.b < 1/4 ∧ ∃ e : ℝ, 0 < e ∧ ∀ᶠ X : ℕ in atTop, e * X ≤ ((A.candidates K X).card : ℝ) := by
  let R := expansion u j m n D P
  have hR : v < gain R + γ := (expansion_vol u hj m n D P hu).symm ▸ hp
  obtain ⟨I,hI,hI'⟩ := exists_between (sub_lt_iff_lt_add.mpr hR)
  apply promoted hZ hE p (sub_lt_iff_lt_add.mp hI) hn hn' hk hk' ha hmin (weight_pos R)
  intro z
  filter_upwards [(eval_average z R).eventually (lt_mem_nhds hI'),he z] with X hX hx
  have hc := controls_expansion u X n h hm P (b.long X)
  have ht := hx.tender hc hn'.le hη (p.nn X) (b.visible X) (b.giant X)
  refine ⟨eval (score X) R,ht,?_,le_of_lt hX⟩
  intro T ht
  apply eval_bound
  intro q hq
  have he := Profile.size_le (X := X) (singleton_subset_iff.mpr hq)
  rw [single_size] at he
  exact he.trans ((short_mem.mp ht).2.trans (by norm_num [level]))


end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser

variable {A : Strip} {y X q : ℕ}
def ovals (A : Strip) (X : ℕ) (w : ℕ → ℝ) := ∑ q ∈ A.set X, w q

lemma marker_on (A : Strip) (hx : 1 < X) (n : ℕ) :
    ovals A X (onSet (n^2+1).primeFactors) = ∑ q ∈ A.set X, divides q n := by
  apply sum_congr rfl
  intro q hq
  simp [onSet,divides,Nat.mem_primeFactors,(A.bounds hx hq).1]

lemma marker_stable (A : Strip) (y : ℕ) : Stable y (ovals A) := by
  apply stable_bound
  intro ε he
  filter_upwards [A.observed_average y he,A.coprime y,eventually_gt_atTop (1:ℕ)] with X ho hc hx
  have ha : Admissible y X {1} (A.set X) (fun _ => 1) (fun _ => 1) := by
    constructor
    · intro m hm
      have r := mem_singleton.mp hm
      subst m
      have hh := Real.one_le_rpow (by exact_mod_cast hx.le : (1:ℝ) ≤ X)
        (by norm_num : (0:ℝ) ≤ 999999/1000000)
      simpa using hh
    intro q hq
    obtain ⟨hp,hl,hu⟩ := A.bounds hx hq
    exact ⟨hp,hl,hu,hc _ hq,by norm_num⟩
  have hh := ho _ _ ha (by simp [normWeight,dens,rho_one])
  rw [A.obs_eq] at hh
  simp only [massNorm,sum_singleton,partSum,one_mul,dens,rho_one,Nat.cast_one,div_one] at hh
  rw [residue]
  simp_rw [marker_on A hx]
  exact hh

lemma stable_sub {f g : ℕ → Law} (hf : Stable y f) (hg : Stable y g) :
    Stable y (fun X w => f X w - g X w) := by
  unfold Stable at *
  have he := hf.sub hg
  rw [sub_zero] at he
  apply he.congr'
  filter_upwards with X
  rw [←sub_div]
  congr 1
  simp only [residue,rowSum,mul_sub,sum_sub_distrib,sub_mul]
  ring

end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser

variable {A : Strip} {y z X q : ℕ} {Z γ : ℝ} {E : ℕ → ℕ → MeasureFn}

def bonus (z X : ℕ) (A : Strip) (e : MeasureFn) (n : ℕ) :=
  ∑ q ∈ A.set X, divides q n * e (remainder z X n q)

lemma reserve_eq (A : Strip) (hx : 5 ≤ X) {n : ℕ} (hn : n ∈ Ioc X (2*X))
    {e : MeasureFn} (hb : ∀ U ⊆ pool z X, size X U ≤ 3 → e U ≤ Z) :
    (∑ q ∈ A.set X, reserve z X Z e n q) =
    Z * ovals A X (onSet (n^2+1).primeFactors) - bonus z X A e n := by
  have hx1 : 1 < X := by omega
  rw [marker_on A hx1,bonus,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro q hq
  by_cases h : q ∣ n^2+1
  · obtain ⟨m,he⟩ := h
    have hp := (A.bounds hx1 hq).1.pos
    have hm : 0 < m := Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at he; omega
    have hd : m ∣ n^2+1 := he.symm ▸ dvd_mul_left _ _
    have hu := value_bound hx (mem_Ioc.mp hn).2
    have hl := (Nat.le_of_dvd (by positivity) hd).trans (hu.1.trans hu.2)
    have ht := hb _ (actual_sub z X m) (actual_le z hx1 hm hl)
    rw [reserve,divides,ite_eq_left (show q ∣ n^2+1 from ⟨m,he⟩),remainder_eq z X hp he,
      max_eq_right (sub_nonneg.mpr ht),one_mul,one_mul,mul_one]
  simp [reserve,divides,h]

lemma funds_arith {Q U Z γ δ t l x : ℝ} (h : Q - (Z*x-U)*t ≤ δ*l/4*t)
    (hu : (γ-δ/2)*x ≤ U) (hl : l/2 ≤ x) (hd : 0 < δ) (ht : 0 ≤ t) :
    Q ≤ (Z-γ+δ)*x*t := by
  linarith only [h,mul_le_mul_of_nonneg_right hu ht,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hd.le) ht]

theorem of_law (hb : ∀ z : ℕ, ∀ᶠ X : ℕ in atTop,
    ∀ U ⊆ pool z X, size X U ≤ 3 → E z X U ≤ Z)
    (h : ∀ A : Strip, A.b ≤ 20001/100000 → ∀ y : ℕ, ∀ δ : ℝ, 0 < δ →
      ∃ L : ℕ → Law, Stable y L ∧ ∀ᶠ X : ℕ in atTop,
        (γ-δ)*A.mass X ≤ L X dens ∧ ∀ n ∈ Ioc X (2*X),
          L X (onSet (n^2+1).primeFactors) ≤ bonus (sfMod y) X A (E (sfMod y) X) n) :
    Earns Z γ E := by
  intro A ha y δ hd
  obtain ⟨L,hL,hv⟩ := h A ha y _ (half_pos hd)
  let J := fun X w => Z * ovals A X w - L X w
  have he : Stable y J := stable_sub (stable_mul (marker_stable A y) Z) hL
  have hlim := A.limit_pos
  filter_upwards [eventually_ge_atTop (5:ℕ),A.lower,hb (sfMod y),hv,
    he.bound (by positivity : 0 < δ*A.limit/4)] with X hx hl hB hw hj
  have h₁ : rowSum y X (fun n => ∑ q ∈ A.set X, reserve (sfMod y) X Z (E (sfMod y) X) n q) ≤
      rowSum y X (fun n => J X (onSet (n^2+1).primeFactors)) := by
    apply sum_le_sum
    intro n hn
    apply mul_le_mul_of_nonneg_left _ (sfWeight_nonneg _ _ _)
    dsimp only [J]
    rw [reserve_eq A hx hn hB]
    exact sub_le_sub le_rfl (hw.2 n hn)
  refine h₁.trans ?_
  have h₂ := (abs_le.mp hj).2
  have ht := (total_pos (by omega : 0 < X)).le
  refine funds_arith ?_ hw.1 hl hd ht
  unfold residue at h₂
  simp only [J] at h₂
  rw [show ovals A X dens = A.mass X from rfl] at h₂
  exact h₂

end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser

namespace Batch
variable {α β : Type} {X z m : ℕ} {u D C τ : ℝ}
  {F : Batch α} {G : Batch β} {a : α → Parts} {b : β → Parts}

lemma Tagged.to_regular (h : F.Tagged (stock z X τ) X C D a) (hd : D ≤ 1)
    (ht : 0 < τ) (hm : 1/τ ≤ m) (hc : 0 ≤ C) :
    F.Regular (stock z X τ) (2^m*C) :=
  regular_of_code F a h.sub (fun i hi =>
    stock_card (h.sub i hi) ((h.small i hi).trans hd) ht hm)
    h.inside h.unique hc h.bounded

lemma crossed (hf : F.Tagged (stock z X τ) X C level a)
    (hg : G.Tagged (stock z X τ) X C (1/4) b)
    (hs : ∀ i ∈ F.entries, ∀ k ∈ G.entries, Disjoint (F.entry i) (G.entry k))
    (ht : ∀ k ∈ G.entries, ∃ p ∈ G.entry k, (X:ℝ)^(1/5:ℝ) ≤ p)
    (hτ : 0 < τ) (hm : 1/τ ≤ m) (hc : 0 ≤ C) :
    Cross F G (stock z X τ) X (2^m*C) := by
  refine ⟨hf.to_regular (by norm_num [level]) hτ hm hc,
    hg.to_regular (by norm_num) hτ hm hc,?_,?_,?_⟩
  · intro A ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact hf.small i hi
  · intro B hb
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hb
    exact ⟨hg.small k hk,ht k hk⟩
  intro A ha B hb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hb
  exact hs i hi k hk

end Batch

def Factorable (X z : ℕ) (τ C : ℝ) (f : Law) :=
  ∃ (α β : Type) (F : Batch α) (G : Batch β) (a : α → Parts) (b : β → Parts),
    F.Tagged (stock z X τ) X C level a ∧
    G.Tagged (stock z X τ) X C (1/4) b ∧
    (∀ i ∈ F.entries, ∀ k ∈ G.entries, Disjoint (F.entry i) (G.entry k)) ∧
    (∀ k ∈ G.entries, ∃ p ∈ G.entry k, (X:ℝ)^(1/5:ℝ) ≤ p) ∧
    (∀ w, f w = F.cost w * G.cost w)

lemma factored {z y : ℕ} {τ C : ℝ} {f : ℕ → Law}
    (hz : sfMod y ≤ z) (hτ : 0 < τ) (hc : 0 < C)
    (h : ∀ᶠ X : ℕ in atTop, Factorable X z τ C (f X)) :
    Stable y f := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/τ)
  apply stable_bound
  intro ε he
  filter_upwards [h,stock_total z hτ,
    Batch.uniform hz (Real.exp 4/τ) (by positivity : 0 < 2^m*C) he] with X hx hd hu
  obtain ⟨α,β,F,G,a,b,hf,hg,hs,ht,heq⟩ := hx
  rw [funext heq]
  exact hu _ stock_sub hd _ _ _ _ (Batch.crossed hf hg hs ht hτ hm.le hc.le)

end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser

structure Lot where
  data : Finset Parts
  price : MeasureFn

namespace Lot
variable (L R : Lot)

def plain : Batch Parts where
  entries := L.data
  entry := id
  rate := L.price

def join (Q : Parts) : Batch (ℕ × Parts) where
  entries := Q ×ˢ L.data
  entry i := insert i.1 i.2
  rate i := L.price i.2

def pay (w : ℕ → ℝ) := L.plain.cost w

def ticket (T : Parts) :=
  ∑ S ∈ L.data, ∑ B ∈ R.data, if S ∪ B = T then L.price S * R.price B else 0

def excludes (Q : Parts) := ∀ T ∈ L.data, Disjoint T Q

structure Fits (P : Parts) (X : ℕ) (C d : ℝ) : Prop where
  sub : ∀ S ∈ L.data, S ⊆ P
  len : ∀ S ∈ L.data, size X S ≤ d
  bound : ∀ S ∈ L.data, |L.price S| ≤ C

variable {L R : Lot} {C a d : ℝ} {P Q : Parts} {X : ℕ}

lemma Fits.plain_tag (h : L.Fits P X C d) : L.plain.Tagged P X C d id :=
  ⟨h.sub,h.len,fun _ _ => Subset.rfl,fun _ _ _ _ he _ => he,h.bound⟩

lemma Fits.join_tag (h : L.Fits P X C d) (he : L.excludes Q) (hq : Q ⊆ P)
    (hm : ∀ q ∈ Q, score X q + d ≤ a) :
    (L.join Q).Tagged P X C a (fun i => {i.1}) := by
  constructor
  · intro t ht
    obtain ⟨h₁,h₂⟩ := mem_product.mp ht
    exact insert_subset (hq h₁) (h.sub _ h₂)
  · intro t ht
    obtain ⟨h₁,h₂⟩ := mem_product.mp ht
    change size X (insert t.1 t.2) ≤ a
    rw [size,sum_insert (disjoint_right.mp (he _ h₂) h₁)]
    exact (add_le_add le_rfl (h.len _ h₂)).trans (hm _ h₁)
  · exact fun _ _ => singleton_subset_iff.mpr (mem_insert_self _ _)
  · rintro ⟨p,S⟩ hp ⟨q,T⟩ hq' hc hq''
    have h₀ : p = q := singleton_inj.mp hq''
    subst q
    change insert p S = insert p T at hc
    replace hc := congrArg (fun V : Parts => V.erase p) hc
    have hs := mem_product.mp hp
    have ht := mem_product.mp hq'
    have h₁ : p ∉ S := disjoint_right.mp (he _ hs.2) hs.1
    have h₂ : p ∉ T := disjoint_right.mp (he _ ht.2) ht.1
    simp only [erase_insert h₁,erase_insert h₂] at hc
    rw [hc]
  exact fun i hi => h.bound _ (mem_product.mp hi).2

lemma join_cost (h : L.excludes Q) (w : ℕ → ℝ) :
    (L.join Q).cost w = (∑ q ∈ Q, w q) * L.pay w := by
  rw [Batch.cost,join,sum_product,pay,Batch.cost,sum_mul]
  apply sum_congr rfl
  intro q hq
  rw [mul_sum]
  apply sum_congr rfl
  intro T ht
  change L.price T * mon w (insert q T) = w q * (L.price T * mon w T)
  rw [mon,prod_insert (disjoint_right.mp (h _ ht) hq),mon,mul_left_comm]

lemma ticket_pay (L R : Lot) (U : Parts) :
    addUp (L.ticket R) U = L.pay (onSet U) * R.pay (onSet U) := by
  unfold addUp ticket pay Batch.cost
  simp only [plain,onSet_hit,sum_mul,mul_sum]
  rw [sum_comm,sum_comm (s := R.data)]
  apply sum_congr rfl
  intro T ht
  rw [sum_comm]
  apply sum_congr rfl
  intro B hb
  simp only [sum_ite_eq,mem_powerset,union_subset_iff,id_eq]
  by_cases h : T ⊆ U <;> by_cases k : B ⊆ U <;> simp [hit,h,k]

end Lot

end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
namespace Scope
variable {A B P : Parts} {q : ℕ}

def keep (left : Bool) (M N A : Parts) :=
  Disjoint A M ∧ (if left then A ⊆ N else Disjoint A N)

def side (left : Bool) (M N A : Parts) :=
  avoid M A * if left then select N A else avoid N A

lemma side_eq (left : Bool) (M N A : Parts) :
    side left M N A = if keep left M N A then (4:ℝ)^A.card else 0 := by
  have he : (4:ℝ)^A.card = 2^A.card * 2^A.card := by rw [←mul_pow]; norm_num
  cases left
  · by_cases h : Disjoint A M <;> by_cases h' : Disjoint A N <;>
      simp [keep,side,avoid,h,h',he]
  by_cases h : Disjoint A M <;> by_cases h' : A ⊆ N <;>
    simp [keep,side,avoid,select,h,h',he]

lemma two_color (ha : A ⊆ P) (hb : B ⊆ P) (hq : q ∈ P) :
    (∑ M ∈ P.powerset, ∑ N ∈ P.powerset,
      select M {q} * side true M N A * side false M N B) =
    ((2:ℝ)^P.card)^2 * (if Disjoint A B ∧ q ∉ A ∪ B then 1 else 0) := by
  have eq (M N : Parts) :
      select M {q} * side true M N A * side false M N B =
        select M {q} * (avoid M A * avoid M B) * (select N A * avoid N B) := by
    simp only [side, Bool.false_eq_true, ↓reduceIte]
    ring
  simp_rw [eq,← mul_sum,picks ha hb]
  by_cases h : Disjoint A B
  · have he (M : Parts) : avoid M A * avoid M B = avoid M (A ∪ B) := by
      by_cases h₁ : Disjoint A M <;> by_cases h₂ : Disjoint B M <;>
        simp [avoid,h₁,h₂,card_union_of_disjoint h,pow_add]
    simp_rw [he]
    rw [←sum_mul,picks (singleton_subset_iff.mpr hq) (union_subset ha hb)]
    by_cases hv : q ∈ A ∪ B <;> simp [h,hv,disjoint_singleton_left,sq]
  simp [h]

def cut (left : Bool) (M N : Parts) (L : Lot) : Lot where
  data := L.data.filter (keep left M N)
  price A := L.price A * 4^A.card

lemma cut_data {L : Lot} {left : Bool} {M N : Parts} :
    A ∈ (cut left M N L).data ↔ A ∈ L.data ∧ keep left M N A :=
  mem_filter

lemma cut_pay (L : Lot) (left : Bool) (M N : Parts) (w : ℕ → ℝ) :
    (cut left M N L).pay w = ∑ A ∈ L.data, side left M N A * (L.price A * mon w A) := by
  simp only [Lot.pay,Lot.plain,Batch.cost,cut,id_eq,sum_filter,side_eq]
  apply sum_congr rfl
  intro A _
  split <;> ring

end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
namespace Scope
variable {X z : ℕ} {a b C τ l r : ℝ} {m : ℕ}
  {P Q M N : Parts} {L R : Lot}

lemma clearQ (L : Lot) (s : Bool) (M N Q : Parts) :
    (cut s M N L).excludes (Q ∩ M) :=
  fun _ h => (cut_data.mp h).2.1.mono_right inter_subset_right

lemma clearLR (L R : Lot) (M N : Parts) :
    ∀ S ∈ (cut true M N L).data, ∀ T ∈ (cut false M N R).data, Disjoint S T := by
  intro S hS T hT
  have hs : S ⊆ N := (cut_data.mp hS).2.2
  have ht : Disjoint T N := (cut_data.mp hT).2.2
  exact ht.symm.mono_left hs

lemma sized (h : L.Fits (stock z X τ) X C a) (ht : 0 < τ) (hm : 1/τ ≤ m)
    (ha : a ≤ 1) (hc : 0 ≤ C) (M N : Parts) (s : Bool) :
    (cut s M N L).Fits (stock z X τ) X (C * 4^m) a := by
  constructor
  · exact fun _ h' => h.sub _ (cut_data.mp h').1
  · exact fun _ h' => h.len _ (cut_data.mp h').1
  intro T hT
  have hu := (cut_data.mp hT).1
  have h' := stock_card (h.sub T hu) ((h.len T hu).trans ha) ht hm
  change |L.price T * 4^T.card| ≤ _
  rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 4^T.card by positivity)]
  exact mul_le_mul (h.bound T hu) (pow_le_pow_right₀ (by norm_num) h') (by positivity) hc

structure Span (L : Lot) (P : Parts) (X : ℕ) (C l a : ℝ) : Prop extends L.Fits P X C a where
  lo : ∀ T ∈ L.data, l ≤ size X T

lemma Span.cut (h : Span L (stock z X τ) X C l a) (ht : 0 < τ) (hm : 1/τ ≤ m)
    (ha : a ≤ 1) (hc : 0 ≤ C) (M N : Parts) (s : Bool) :
    Span (cut s M N L) (stock z X τ) X (C * 4^m) l a :=
  ⟨sized h.toFits ht hm ha hc M N s,fun T hT => h.lo T (cut_data.mp hT).1⟩

lemma Span.join_has (h : Span L P X C l a) (he : L.excludes Q)
    (hq : ∀ q ∈ Q, r ≤ score X q) :
    ∀ i ∈ (L.join Q).entries, r + l ≤ size X ((L.join Q).entry i) := by
  rintro ⟨q,T⟩ hu
  obtain ⟨hu',hT⟩ := mem_product.mp hu
  change _ ≤ size X (insert q T)
  rw [size, sum_insert (disjoint_right.mp (he T hT) hu')]
  exact add_le_add (hq q hu') (h.lo T hT)

lemma cross_of_tags {α β : Type} {F : Batch α} {G : Batch β} {u : α → Parts} {v : β → Parts}
    (hf : F.Tagged (stock z X τ) X C a u) (hg : G.Tagged (stock z X τ) X C b v)
    (ha : a ≤ 1) (hb : b ≤ 1)
    (hl : ∀ i ∈ F.entries, 22/25 ≤ size X (F.entry i))
    (hr : ∀ i ∈ G.entries, 9/50 ≤ size X (G.entry i))
    (hd : ∀ i ∈ F.entries, ∀ j ∈ G.entries, Disjoint (F.entry i) (G.entry j))
    (ht : 0 < τ) (hm : 1/τ ≤ m) (hc : 0 ≤ C) :
    Cross F G (stock z X τ) X (2^m*C) a b := by
  refine ⟨hf.to_regular ha ht hm hc,hg.to_regular hb ht hm hc,?_,?_,?_⟩
  · rintro A hA
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hA
    exact ⟨hl i hi,hf.small i hi⟩
  · rintro A hA
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hA
    exact ⟨hr i hi,hg.small i hi⟩
  intro A hA B hB
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hA
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hB
  exact hd i hi j hj

end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
namespace Scope
variable {X z y m : ℕ} {a b c C τ ε : ℝ} {P Q : Parts} {L R : Lot}

def mixed (Q : Parts) (L R : Lot) : Law :=
  fun w => (∑ q ∈ Q, w q) * (L.pay w * R.pay w)

structure Controls (P Q : Parts) (L R : Lot) (X : ℕ) (C a b c : ℝ) : Prop where
  marker : Q ⊆ P
  interval : ∀ q ∈ Q, 1/5 ≤ score X q ∧ score X q ≤ c
  sep : L.excludes Q ∧ R.excludes Q ∧ ∀ S ∈ L.data, ∀ T ∈ R.data, Disjoint S T
  cases :
    (Span L P X C (22/25) a ∧ Span R P X C 0 (b-c)) ∨
    (Span L P X C (17/25) (a-c) ∧ Span R P X C (9/50) b)

lemma Controls.represented (h : Controls (stock z X τ) Q L R X C a b c)
    (ha : a ≤ 1) (hb : b ≤ 1) (ht : 0 < τ) (hm : 1/τ ≤ m) (hc : 0 ≤ C) :
    ∃ (α β : Type) (F : Batch α) (G : Batch β),
      Cross F G (stock z X τ) X (2^m*C) a b ∧
      mixed Q L R = fun w => F.cost w * G.cost w := by
  obtain ⟨hl,hr,hd⟩ := h.sep
  have lo : ∀ q ∈ Q, 1/5 ≤ score X q := fun q hq => (h.interval q hq).1
  rcases h.cases with ⟨hf,hg⟩|⟨hf,hg⟩
  · have hs := hg.join_has hr lo
    refine ⟨_,_,L.plain,R.join Q,cross_of_tags hf.plain_tag
      (hg.join_tag hr h.marker (a := b) (fun q hq => by linarith [(h.interval q hq).2]))
      ha hb hf.lo ?_ ?_ ht hm hc,?_⟩
    · exact fun i hi => (by norm_num : (9:ℝ)/50 ≤ 1/5+0).trans (hs i hi)
    · rintro S hS ⟨q,T⟩ ht'
      obtain ⟨hq,hT⟩ := mem_product.mp ht'
      exact disjoint_insert_right.mpr ⟨disjoint_right.mp (hl S hS) hq,hd S hS T hT⟩
    funext w
    rw [mixed,Lot.join_cost hr]
    unfold Lot.pay
    ring
  have hs := hf.join_has hl lo
  refine ⟨_,_,L.join Q,R.plain,cross_of_tags
    (hf.join_tag hl h.marker (a := a) (fun q hq => by linarith [(h.interval q hq).2]))
    hg.plain_tag ha hb ?_ hg.lo ?_ ht hm hc,?_⟩
  · exact fun i hi => (by norm_num : (22:ℝ)/25 ≤ 1/5+17/25).trans (hs i hi)
  · rintro ⟨q,S⟩ hs' T hT
    obtain ⟨hq,hS⟩ := mem_product.mp hs'
    exact disjoint_insert_left.mpr ⟨disjoint_right.mp (hr T hT) hq,hd S hS T hT⟩
  funext w
  rw [mixed,Lot.join_cost hl]
  unfold Lot.pay
  ring

end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
namespace Scope
variable {X z y m : ℕ} {a b c C τ ε : ℝ} {P Q : Parts} {L R : Lot}

structure Supply (P Q : Parts) (L R : Lot) (X : ℕ) (C a b c : ℝ) : Prop where
  marker : Q ⊆ P
  interval : ∀ q ∈ Q, 1/5 ≤ score X q ∧ score X q ≤ c
  cases :
    (Span L P X C (22/25) a ∧ Span R P X C 0 (b-c)) ∨
    (Span L P X C (17/25) (a-c) ∧ Span R P X C (9/50) b)

lemma Supply.in_range (h : Supply P Q L R X C a b c) :
    (∀ S ∈ L.data, S ⊆ P) ∧ (∀ T ∈ R.data, T ⊆ P) := by
  rcases h.cases with ⟨hL,hR⟩|⟨hL,hR⟩ <;> exact ⟨hL.sub,hR.sub⟩

lemma Supply.mask (h : Supply (stock z X τ) Q L R X C a b c)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : 0 ≤ c)
    (ht : 0 < τ) (hm : 1/τ ≤ m) (hC : 0 ≤ C) (M N : Parts) :
    Controls (stock z X τ) (Q ∩ M) (cut true M N L) (cut false M N R) X (C * 4^m) a b c := by
  refine ⟨inter_subset_left.trans h.marker, fun q hq => h.interval q (mem_inter.mp hq).1,
    ⟨clearQ L true M N Q,clearQ R false M N Q,clearLR L R M N⟩,?_⟩
  rcases h.cases with ⟨hL,hR⟩|⟨hL,hR⟩
  · exact Or.inl ⟨hL.cut ht hm ha hC ..,hR.cut ht hm ((sub_le_self _ hc).trans hb) hC ..⟩
  exact Or.inr ⟨hL.cut ht hm ((sub_le_self _ hc).trans ha) hC ..,hR.cut ht hm hb hC ..⟩

def triple (Q : Parts) (L R : Lot) : Law :=
  fun w => ∑ q ∈ Q, ∑ A ∈ L.data, ∑ B ∈ R.data,
    if Disjoint A B ∧ q ∉ A ∪ B then w q * (L.price A * mon w A) * (R.price B * mon w B) else 0

def colored (Q : Parts) (L R : Lot) (M N : Parts) : Law :=
  fun w => 2 * mixed (Q ∩ M) (cut true M N L) (cut false M N R) w

lemma colored_eq (Q M N : Parts) (L R : Lot) (w : ℕ → ℝ) :
    colored Q L R M N w = ∑ q ∈ Q, ∑ A ∈ L.data, ∑ B ∈ R.data,
      (select M {q} * side true M N A * side false M N B) *
        (w q * (L.price A * mon w A) * (R.price B * mon w B)) := by
  have he : 2 * (∑ q ∈ Q ∩ M, w q) = ∑ q ∈ Q, select M {q} * w q := by
    rw [←filter_mem_eq_inter,sum_filter,mul_sum]
    apply sum_congr rfl
    intro q _
    by_cases hq : q ∈ M <;> simp [select,hq]
  rw [colored,mixed,←mul_assoc,he,cut_pay,cut_pay,sum_mul]
  apply sum_congr rfl
  intro q _
  rw [←mul_assoc,mul_sum (s := L.data),sum_mul]
  apply sum_congr rfl
  intro A _
  rw [mul_sum]
  apply sum_congr rfl
  intro B _
  ring

lemma sum_permute {α : Type} (P : Parts) (D : Finset α) (f : Parts → Parts → α → ℝ) :
    (∑ M ∈ P.powerset, ∑ N ∈ P.powerset, ∑ i ∈ D, f M N i) =
      ∑ i ∈ D, ∑ M ∈ P.powerset, ∑ N ∈ P.powerset, f M N i := by
  simp_rw [sum_comm (s := P.powerset) (t := D)]

lemma Supply.sum_eq (h : Supply P Q L R X C a b c) (w : ℕ → ℝ) :
    (∑ M ∈ P.powerset, ∑ N ∈ P.powerset, colored Q L R M N w) =
      ((2:ℝ)^P.card)^2 * triple Q L R w := by
  simp_rw [colored_eq]
  unfold triple
  rw [sum_permute,mul_sum]
  apply sum_congr rfl
  intro q hq
  rw [sum_permute,mul_sum]
  apply sum_congr rfl
  intro A hA
  rw [sum_permute,mul_sum]
  apply sum_congr rfl
  intro B hB
  simp only [←sum_mul,two_color (h.in_range.1 _ hA) (h.in_range.2 _ hB) (h.marker hq)]
  split <;> ring

end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
namespace Scope
variable {z y : ℕ} {a b c C τ : ℝ}

theorem averaged (hz : sfMod y ≤ z) (w : Band a b) (ha : a ≤ level)
    (hc : 0 ≤ c) (hτ : 0 < τ) (hC : 0 < C) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ Q L R, Supply (stock z X τ) Q L R X C a b c →
      |residue y X (triple Q L R)| ≤ ε * total X := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/τ)
  have ha' := ha.trans (show level ≤ 1 by norm_num [level])
  have hb' := w.right.trans (show (1:ℝ)/2 ≤ 1 by norm_num)
  have hK : 0 < (2:ℝ)^m*(C*4^m) := by positivity
  filter_upwards [uniform hz w ha hK (half_pos he)] with X hx
  intro Q L R h
  let P := stock z X τ
  have hs (M N : Parts) : |residue y X (colored Q L R M N)| ≤ ε * total X := by
    have hg := h.mask ha' hb' hc hτ hm.le hC.le M N
    obtain ⟨α,β,F,G,hd,hq⟩ := hg.represented ha' hb' hτ hm.le (by positivity)
    have ht := hx _ stock_sub α β F G hd
    unfold colored
    rw [hq,residue_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [ht]
  have hr : residue y X (fun w => ∑ M ∈ P.powerset, ∑ N ∈ P.powerset, colored Q L R M N w) =
      ((2:ℝ)^P.card)^2 * residue y X (triple Q L R) := by
    rw [←residue_mul]
    exact congrArg (residue y X) (funext h.sum_eq)
  simp only [residue_sum] at hr
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < ((2:ℝ)^P.card)^2)).mp
  replace hr := congrArg (fun v : ℝ => |v|) hr
  rw [abs_mul,abs_of_nonneg (sq_nonneg ((2:ℝ)^P.card))] at hr
  rw [←hr]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun M _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun N _ => hs M N)).trans ?_
  simp only [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem stable {Q : ℕ → Parts} {L R : ℕ → Lot}
    (hz : sfMod y ≤ z) (w : Band a b) (ha : a ≤ level) (hc : 0 ≤ c)
    (hτ : 0 < τ) (hC : 0 < C)
    (h : ∀ᶠ X : ℕ in atTop, Supply (stock z X τ) (Q X) (L X) (R X) X C a b c) :
    Stable y (fun X => triple (Q X) (L X) (R X)) := by
  apply stable_bound
  intro ε he
  filter_upwards [h,averaged hz w ha hc hτ hC he] with X hx hu
  exact hu _ _ _ hx

end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
def clear (z X n q : ℕ) := (actual z X (n^2+1)).erase q

def quota (z X : ℕ) (Z : ℝ) (E : MeasureFn) (n q : ℕ) :=
  divides q n * max 0 (Z - E (clear z X n q))

lemma quota_nn (z X : ℕ) (Z : ℝ) (E : MeasureFn) (n q : ℕ) :
    0 ≤ quota z X Z E n q := by
  unfold quota divides
  split <;> positivity

lemma clear_eq (z X : ℕ) {n q m : ℕ} (hqp : Nat.Prime q) (he : n^2+1 = q*m)
    (hqm : q ∉ actual z X m) : clear z X n q = actual z X m := by
  have hm : m ≠ 0 := by rintro rfl; simp at he
  have heq : actual z X (n^2+1) = ({q} ∩ pool z X) ∪ actual z X m := by
    rw [he,actual,actual,Nat.primeFactors_mul hqp.ne_zero hm,Nat.Prime.primeFactors hqp,
      union_inter_distrib_right]
  rw [clear, heq]
  ext p
  simp only [mem_erase,mem_union,mem_inter,mem_singleton]
  constructor
  · exact fun ⟨h,u⟩ => u.resolve_left (fun v => h v.1)
  intro h
  exact ⟨fun e => hqm (e ▸ h),Or.inr h⟩

variable {A : Strip} {y z X q : ℕ} {Z γ : ℝ} {E : ℕ → ℕ → MeasureFn}

def netBonus (z X : ℕ) (A : Strip) (e : MeasureFn) (n : ℕ) :=
  ∑ q ∈ A.set X, divides q n * e (clear z X n q)

lemma quota_eq (A : Strip) (hx : 5 ≤ X) {n : ℕ} (hn : n ∈ Ioc X (2*X))
    {e : MeasureFn} (hb : ∀ U ⊆ pool z X, size X U ≤ 3 → e U ≤ Z) :
    (∑ q ∈ A.set X, quota z X Z e n q) =
    Z * ovals A X (onSet (n^2+1).primeFactors) - netBonus z X A e n := by
  have hx1 : 1 < X := by omega
  rw [marker_on A hx1,netBonus,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro q hq
  by_cases h : q ∣ n^2+1
  · have hu := value_bound hx (mem_Ioc.mp hn).2
    have hi : clear z X n q ⊆ actual z X (n^2+1) := erase_subset _ _
    have ht := hb _ (hi.trans (actual_sub z X _)) ((Profile.size_le hi).trans
      (actual_le z hx1 (by omega : 0 < n^2+1) (hu.1.trans hu.2)))
    rw [quota,divides,ite_eq_left h,max_eq_right (sub_nonneg.mpr ht),one_mul,one_mul,mul_one]
  simp [quota,divides,h]

def Collect (A : Strip) (Z γ : ℝ) (E : ℕ → ℕ → MeasureFn) :=
  ∀ y : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℕ in atTop,
    rowSum y X (fun n => ∑ q ∈ A.set X, quota (sfMod y) X Z (E (sfMod y) X) n q) ≤
      (Z-γ+δ)*A.mass X*total X

theorem collect_of_law (A : Strip) (hb : ∀ z : ℕ, ∀ᶠ X : ℕ in atTop,
    ∀ U ⊆ pool z X, size X U ≤ 3 → E z X U ≤ Z)
    (h : ∀ y : ℕ, ∀ δ : ℝ, 0 < δ →
      ∃ L : ℕ → Law, Stable y L ∧ ∀ᶠ X : ℕ in atTop,
        (γ-δ)*A.mass X ≤ L X dens ∧ ∀ n ∈ Ioc X (2*X),
          L X (onSet (n^2+1).primeFactors) ≤ netBonus (sfMod y) X A (E (sfMod y) X) n) :
    Collect A Z γ E := by
  intro y δ hd
  obtain ⟨L,hL,hv⟩ := h y _ (half_pos hd)
  let J := fun X w => Z * ovals A X w - L X w
  have he : Stable y J := stable_sub (stable_mul (marker_stable A y) Z) hL
  have hlim := A.limit_pos
  filter_upwards [eventually_ge_atTop (5:ℕ),A.lower,hb (sfMod y),hv,
    he.bound (by positivity : 0 < δ*A.limit/4)] with X hx hl hB hw hj
  have h₁ : rowSum y X (fun n => ∑ q ∈ A.set X, quota (sfMod y) X Z (E (sfMod y) X) n q) ≤
      rowSum y X (fun n => J X (onSet (n^2+1).primeFactors)) := by
    apply sum_le_sum
    intro n hn
    apply mul_le_mul_of_nonneg_left _ (sfWeight_nonneg _ _ _)
    dsimp only [J]
    rw [quota_eq A hx hn hB]
    exact sub_le_sub le_rfl (hw.2 n hn)
  refine h₁.trans ?_
  have h₂ := (abs_le.mp hj).2
  have ht := (total_pos (by omega : 0 < X)).le
  refine funds_arith ?_ hw.1 hl hd ht
  unfold residue at h₂
  simp only [J] at h₂
  rw [show ovals A X dens = A.mass X from rfl] at h₂
  exact h₂


end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
namespace Mesh
variable (G : Mesh) {y X : ℕ} {C v δ B N κ K Z : ℝ} {A : Strip} {H : ℕ → MeasureFn}
lemma assigned {E : MeasureFn} (h : G.Fine) (hx : 5 ≤ X) (hA : ∀ n ∈ Ioc X (2*X), ∀ q ∈ A.set X, ∀ m : ℕ,
    n^2+1 = q*m → Squarefree (n^2+1) →
      N-κ ≤ size X (actual (sfMod y) X m) ∧ size X (actual (sfMod y) X m) ≤ N)
    (hh : ∀ T, 0 ≤ H X T) (hb : 0 < B)
    (ht : (∑ T ∈ (pool (sfMod y) X).powerset, mon (wt X) T) ≤ Real.exp 4)
    (hv : ∀ k ∈ Icc G.u G.M, heap (G.bins X) k ⊆ stock (sfMod y) X G.tau)
    (hearn : rowSum y X (fun n => ∑ q ∈ A.set X, quota (sfMod y) X Z E n q) ≤
      C*A.mass X*total X)
    (hs : rowSum y X (fun n => ∑ q ∈ A.set X, G.tax (sfMod y) X (H X) n q) ≤
      (v+δ)*A.mass X*total X)
    {f : MeasureFn} (hg : ∀ T ∈ short X level (pool (sfMod y) X), |f T| ≤ B)
    (hm : v+2*δ+C ≤ model (sfMod y) X f)
    (hn : ∀ U ⊆ pool (sfMod y) X, N-κ ≤ size X U → size X U ≤ N →
      (∀ p ∈ U, score X p ≤ K) → ∀ q, q ∉ U →
      evaluate X f U ≤ G.umbrella X q (stock (sfMod y) X G.tau) (H X) U + (Z - E U)) :
    Nonempty (Grant A K (δ/Profile.bound B) y X) := by
  let z := sfMod y
  have hp : 0 < Profile.bound B := mul_pos (Real.exp_pos 4) hb
  have hx1 : 1 < X := by omega
  refine ⟨⟨Profile.support z X,coefficient X (normalize B f),?_,normalized_norm hb ht hg,
    (fun n q => (G.tax z X (H X) n q + quota z X Z E n q)/Profile.bound B),?_,?_,?_,?_⟩⟩
  · intro m hm'
    obtain ⟨h0,hu,hc⟩ := support_ok (le_refl (sfMod y)) hx1 hm'
    exact ⟨h0,hu,hc,coefficient_le (normalized hb hg) hm'⟩
  · exact fun n q => div_nonneg (add_nonneg (G.tax_nn h hh _ _ _ _) (quota_nn ..)) hp.le
  · have ha : 0 ≤ A.mass X := sum_nonneg fun p _ => dens_nn _
    have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm ha)
      (total_pos (by omega : 0 < X)).le
    have he' : rowSum y X (fun n => ∑ q ∈ A.set X, (G.tax z X (H X) n q + quota z X Z E n q)/Profile.bound B) =
        rowSum y X (fun n => ∑ q ∈ A.set X, (G.tax z X (H X) n q + quota z X Z E n q))/Profile.bound B := by
      simp only [rowSum,←sum_div,←mul_div_assoc]
    rw [normalized_mean,he',div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
      div_mul_eq_mul_div,←sub_div,div_le_div_iff_of_pos_right hp]
    unfold z
    simp only [rowSum,sum_add_distrib,mul_add] at hearn hs ⊢
    linarith only [he,hs,hearn]
  · intro n hn' q hq hd
    obtain ⟨m,he⟩ := hd
    have hq0 := (A.bounds hx1 hq).1.pos
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun hz => by rw [hz,mul_zero] at he; omega
    have hd' : m ∣ n^2+1 := he.symm ▸ dvd_mul_left _ _
    have hu := value_bound hx (mem_Ioc.mp hn').2
    have hl := (Nat.le_of_dvd (by positivity) hd').trans (hu.1.trans hu.2)
    rw [normalized_sum hq0 hm0 he,div_le_one hp]
    exact score_bound hb.le (actual_le z hx1 hm0 hl) (fun T hT =>
      hg T (short_mem.mpr ⟨(short_mem.mp hT).1.trans (actual_sub z X m),(short_mem.mp hT).2⟩))
  intro n hn' q hq hd hsq hm'
  obtain ⟨m,he⟩ := hd
  have hqp := (A.bounds hx1 hq).1
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun hz => by rw [hz,mul_zero] at he; omega
  have hqm : q ∉ actual z X m := by
    intro hh'
    have hd' := (Nat.mem_primeFactors.mp (mem_inter.mp hh').1).2.1
    have hdiv : q*q ∣ n^2+1 := by rw [he]; exact mul_dvd_mul_left _ hd'
    exact hqp.not_isUnit (hsq q hdiv)
  rw [normalized_sum hqp.pos hm0 he,G.tax_eq h _ hv hqp he,div_le_div_iff_of_pos_right hp]
  obtain ⟨hl,hu⟩ := hA n hn' q hq m he hsq
  rw [quota,divides,ite_eq_left (show q ∣ n^2+1 from ⟨m,he⟩),one_mul,clear_eq z X hqp he hqm]
  exact le_trans (hn _ (actual_sub _ _ _) hl hu (actual_small hx1 he hm') q hqm) (add_le_add le_rfl (le_max_right _ _))

end Mesh

variable {κ B N K ε C v I : ℝ} {H : ℕ → MeasureFn}

theorem assign {γ b t₀ : ℝ} (ht₀ : 0 < t₀) (p : Majorant ε C v H) (hp : v < I+γ)
    (_hn : 7/4 < N) (hn' : N < 9/5) (hk : 0 < κ) (_hk' : κ ≤ N - 7/4)
    (ha : 2-N+κ/2 ≤ b) (hb₀ : b ≤ 20001/100000) (hb : 0 < B)
    (hsell : ∀ A : Strip, A.b ≤ b → ∀ τ : ℝ, 0 < τ → τ ≤ t₀ →
      ∃ (Z : ℝ) (E : ℕ → ℕ → MeasureFn), 0 ≤ Z ∧ Collect A Z γ E ∧
        ∀ z : ℕ, ∀ᶠ X : ℕ in atTop, ∃ f, Limited X z τ N K κ B f (H X) (E z X) ∧
          I ≤ model z X f) :
    ∃ A : Strip, A.b < 1/4 ∧ ∃ e : ℝ, 0 < e ∧ ∀ᶠ X : ℕ in atTop, e * X ≤ ((A.candidates K X).card : ℝ) := by
  let δ := (I+γ-v)/4
  have hd : 0 < δ := div_pos (sub_pos.mpr hp) (by norm_num)
  let L := penalty κ B
  have hL : 0 < L := by unfold L penalty Profile.bound; positivity
  have he := p.precision
  let t := min (min (1/1000000:ℝ) ε) (min ((ε/2)^6/18) (δ/(2*L)))
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨G,hf,hg,_⟩ := Mesh.choose_mesh (lt_min ht₀ ht)
  obtain ⟨hgt,hg⟩ := le_min_iff.mp hg
  unfold t at hg
  simp only [le_min_iff] at hg
  obtain ⟨⟨hG,hG'⟩,hprec,hbudget⟩ := hg
  have hs : 18*G.tau ≤ (ε/2)^6 := by linarith only [hprec]
  have hloss : L * (2*G.tau) ≤ δ := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*L)).mp hbudget]
  let A : Strip := ⟨2-N+κ/4,2-N+κ/2,by linarith,by linarith,by linarith⟩
  have ha' : A.b ≤ 20001/100000 := ha.trans hb₀
  obtain ⟨Z,E,hZ,hE,h⟩ := hsell A ha G.tau G.tpos hgt
  have hp' : 0 < Profile.bound (B+L+Z) := mul_pos (Real.exp_pos _) (by positivity)
  have hd' := div_pos hd hp'
  refine ⟨A,ha'.trans_lt (by norm_num),_,div_pos (mul_pos hd' A.limit_pos) (by norm_num),
    positive A hd' ?_⟩
  intro y
  let z := sfMod y
  have ht' := G.tax_bound hG hf (le_refl (sfMod y)) ha' (le_max_left 1 C) hd p.nn
    (fun X T => (p.cap X T).trans (le_max_right 1 C)) (p.budget z G.tau G.tpos hG' hs)
  filter_upwards [eventually_ge_atTop (5:ℕ), h z,actual_size A z (by positivity : 0 < κ/4),
    pool_total z,ht',hE y _ hd,G.bundled z A hG,atom_mean z G.tpos (hG.trans (by norm_num [level]))]
    with X hx hg ha'' ht hu hr hv ha₀
  obtain ⟨g,hprop,hi⟩ := hg
  have ha₁ : ∀ n ∈ Ioc X (2*X), ∀ q ∈ A.set X, ∀ m : ℕ, n^2+1 = q*m → Squarefree (n^2+1) →
      N-κ ≤ size X (actual z X m) ∧ size X (actual z X m) ≤ N := by
    intro n hn'' q hq m he hsq
    obtain ⟨h1,h2⟩ := ha'' n hn'' q hq m he hsq
    dsimp only [A] at h1 h2
    constructor <;> linarith
  refine G.assigned hG hx ha₁ (p.nn X) (add_pos_of_pos_of_nonneg (add_pos hb hL) hZ) ht hv.2 hr hu
    (prepaid_bound hZ (retain_bd hk hb hprop.small G.tau)) ?_ ?_
  · rw [prepaid_model,retain_model]
    have hle := (mul_le_mul_of_nonneg_left ha₀ hL.le).trans hloss
    unfold L δ at *
    linarith only [hle,hi]
  intro U hs' hl hu' hall q hq
  rw [prepaid_eval]
  have hh := hprop.paid G hG (by omega) hk hb (p.nn X) U hs' hq hl hu' hall
  linarith only [hh]


end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
namespace Scope
variable {X z n q : ℕ} {P Q : Parts} {τ : ℝ}

def books (P Q : Parts) (e : MeasureFn) : Law :=
  fun w => ∑ q ∈ Q, w q * ∑ T ∈ P.powerset, if q ∉ T then e T * mon w T else 0

def selection (P : Parts) (e : MeasureFn) (U : Parts) :=
  ∑ T ∈ (U ∩ P).powerset, e T

def balance (P : Parts) (e : MeasureFn) :=
  ∑ T ∈ P.powerset, e T * mon dens T

lemma eval_q (hp : P ⊆ pool z X) (e : MeasureFn) (U : Parts) (q : ℕ) :
    (∑ T ∈ P.powerset, if q ∉ T then e T * mon (onSet U) T else 0) =
      selection P e ((U ∩ pool z X).erase q) := by
  have h : (((U ∩ pool z X).erase q) ∩ P).powerset =
      P.powerset.filter (fun T => q ∉ T ∧ T ⊆ U) := by
    ext T
    simp only [mem_powerset,mem_filter]
    constructor
    · intro hu
      refine ⟨hu.trans inter_subset_right,fun hq =>
        (mem_erase.mp (mem_inter.mp (hu hq)).1).1 rfl,fun _ h =>
          (mem_inter.mp (mem_erase.mp (mem_inter.mp (hu h)).1).2).1⟩
    rintro ⟨h₁,h₂,h₃⟩ p h
    exact mem_inter.mpr ⟨mem_erase.mpr ⟨fun he => h₂ (he ▸ h),
      mem_inter.mpr ⟨h₃ h,hp (h₁ h)⟩⟩,h₁ h⟩
  rw [selection,h,sum_filter]
  apply sum_congr rfl
  intro T _
  rw [onSet_hit]
  by_cases hq : q ∈ T <;> by_cases ht : T ⊆ U <;> simp [hit,hq,ht]

lemma books_on (hp : P ⊆ pool z X) (A : Strip) (hx : 1 < X) (e : MeasureFn) (n : ℕ) :
    books P (A.set X) e (onSet (n^2+1).primeFactors) =
      netBonus z X A (selection P e) n := by
  apply sum_congr rfl
  intro q hq
  have hv := (A.bounds hx hq).1
  rw [eval_q hp]
  simp only [onSet,divides,clear,actual,Nat.mem_primeFactors,hv,true_and,
    Nat.succ_ne_zero,ne_eq,not_false_eq_true,and_true]

lemma exclusion (P Q : Parts) (e : MeasureFn) :
    (∑ q ∈ Q, dens q) * balance P e - books P Q e dens =
      ∑ T ∈ P.powerset, (e T * mon dens T) * (∑ q ∈ Q ∩ T, dens q) := by
  rw [balance,books,sum_mul,←sum_sub_distrib]
  simp only [mul_sum,←sum_sub_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  rw [←filter_mem_eq_inter,sum_filter]
  apply sum_congr rfl
  intro q _
  by_cases h : q ∈ T <;> simp [h]
  ring

end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
namespace Scope
variable {X z : ℕ} {P Q : Parts} {τ C D γ : ℝ} {e : MeasureFn} {k : ℕ}

def variation (P : Parts) (e : MeasureFn) :=
  ∑ T ∈ P.powerset, |e T| * mon dens T * T.card

lemma variation_bound (hC : 0 ≤ C) (hb : ∀ T ⊆ P, |e T| ≤ C)
    (hk : ∀ T ⊆ P, e T ≠ 0 → T.card ≤ k) (hd : (∑ p ∈ P, dens p) ≤ D) :
    variation P e ≤ C * Real.exp D * k := by
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((mon_total dens_nn P).trans (Real.exp_le_exp.mpr hd)) hC)
    (Nat.cast_nonneg k))
  rw [variation,mul_sum,sum_mul]
  apply sum_le_sum
  intro T ht
  have hn := mon_nn dens_nn T
  by_cases h : e T = 0
  · rw [h,abs_zero,zero_mul,zero_mul]
    positivity
  have hs := mem_powerset.mp ht
  exact mul_le_mul (mul_le_mul_of_nonneg_right (hb T hs) hn) (Nat.cast_le.mpr (hk T hs h))
    (Nat.cast_nonneg _) (mul_nonneg hC hn)

lemma books_lower (A : Strip) (hx : 1 < X) (hb : variation P e ≤ C) :
    A.mass X * balance P e - books P (A.set X) e dens ≤ 2/(X:ℝ)^(1/5:ℝ) * C := by
  rw [Strip.mass,exclusion]
  let c := 2/(X:ℝ)^(1/5:ℝ)
  have hc : 0 ≤ c := by unfold c; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left hb hc)
  rw [variation,mul_sum]
  apply sum_le_sum
  intro T _
  have h₀ : (∑ q ∈ A.set X ∩ T, dens q) ≤ (T.card:ℝ) * c := by
    refine (sum_le_sum (fun q hq => ?_ : ∀ q ∈ A.set X ∩ T, dens q ≤ c)).trans ?_
    · have hv := A.bounds hx (mem_inter.mp hq).1
      exact prime_dens_small hv.1 hv.2.1 hx
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right)) hc
  have hv := mon_nn dens_nn T
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self (e T)) hv) h₀
    (sum_nonneg (fun i _ => dens_nn _)) (mul_nonneg (abs_nonneg _) hv)).trans ?_
  unfold c
  exact le_of_eq (by ring)

lemma limit_discount (A : Strip) {δ : ℝ} (hd : 0 < δ) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, 2/(X:ℝ)^(1/5:ℝ) * C ≤ δ*A.mass X := by
  have ht := (tendsto_rpow_atTop (show (0:ℝ)<1/5 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h : 0 < δ*(A.limit/2) := mul_pos hd (half_pos A.limit_pos)
  filter_upwards [eventually_gt_atTop (0:ℕ), A.lower,ht.eventually_ge_atTop (2*C/(δ*(A.limit/2)))]
    with X hx hl he
  have hx₀ := (div_le_iff₀ h).mp he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hd.le)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (X:ℝ)^(1/5:ℝ)),mul_comm (δ*_)]
  exact hx₀

end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
namespace Scope
variable {τ B C γ : ℝ} {k : ℕ} {e : ℕ → ℕ → MeasureFn}

def receipts (τ : ℝ) (e : ℕ → ℕ → MeasureFn) (z X : ℕ) :=
  selection (stock z X τ) (e z X)

set_option maxHeartbeats 750000 in
theorem proceeds (A : Strip) (ht : 0 < τ) (hc : 0 ≤ C)
    (hb : ∀ z : ℕ, ∀ᶠ X : ℕ in atTop,
      ∀ T ⊆ stock z X τ, |e z X T| ≤ C ∧ (e z X T ≠ 0 → T.card ≤ k))
    (hu : ∀ z : ℕ, ∀ᶠ X : ℕ in atTop, ∀ U ⊆ pool z X, size X U ≤ 3 →
      receipts τ e z X U ≤ B)
    (hs : ∀ y : ℕ, Stable y (fun X => books (stock (sfMod y) X τ) (A.set X) (e (sfMod y) X)))
    (hg : ∀ z : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℕ in atTop,
      γ-δ ≤ balance (stock z X τ) (e z X)) : Collect A B γ (receipts τ e) := by
  apply collect_of_law A hu
  intro y δ hd
  let z := sfMod y
  let W := C * Real.exp (Real.exp 4/τ) * k
  refine ⟨(fun X => books (stock z X τ) (A.set X) (e z X)),hs y,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℕ),hb z,hg z _ (half_pos hd),stock_total z ht,
    limit_discount A (half_pos hd) W] with X hx he hm hu' hv
  refine ⟨?_,fun n _ => (books_on (z:=z) (P:=stock z X τ) stock_sub A hx (e z X) n).le⟩
  have hd' : variation (stock z X τ) (e z X) ≤ W :=
    variation_bound hc (fun T hT => (he T hT).1) (fun T hT => (he T hT).2) hu'
  have hp : 0 ≤ A.mass X := sum_nonneg fun _ _ => dens_nn _
  have hh := mul_le_mul_of_nonneg_left hm hp
  change _ ≤ books (stock z X τ) (A.set X) (e z X) dens
  linarith only [hh, hv, books_lower A hx hd']

theorem pass {N K ε v Z I b t₀ : ℝ} {H : ℕ → MeasureFn}
    (ht₀ : 0 < t₀) (p : Majorant ε Z v H) (hp : v < I+γ)
    (hn : 7/4 < N) (hn' : N < 9/5) {κ : ℝ} (hk : 0 < κ) (hk' : κ ≤ N - 7/4)
    (ha : 2-N+κ/2 ≤ b) (hb₀ : b ≤ 20001/100000) (hb : 0 < B)
    (hdata : ∀ τ : ℝ, 0 < τ → τ ≤ t₀ →
      ∃ (e : ℕ → ℕ → MeasureFn) (C : ℝ) (k : ℕ) (J : ℝ),
      0 ≤ C ∧ 0 ≤ J ∧
      (∀ z : ℕ, ∀ᶠ X : ℕ in atTop,
        ∀ T ⊆ stock z X τ, |e z X T| ≤ C ∧ (e z X T ≠ 0 → T.card ≤ k)) ∧
      (∀ z : ℕ, ∀ᶠ X : ℕ in atTop, ∀ U ⊆ pool z X, size X U ≤ 3 → receipts τ e z X U ≤ J) ∧
      (∀ A : Strip, A.b ≤ b → ∀ y : ℕ,
        Stable y (fun X => books (stock (sfMod y) X τ) (A.set X) (e (sfMod y) X))) ∧
      (∀ z : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℕ in atTop, γ-δ ≤ balance (stock z X τ) (e z X)) ∧
      ∀ z : ℕ, ∀ᶠ X : ℕ in atTop, ∃ f, Limited X z τ N K κ B f (H X) (receipts τ e z X) ∧
        I ≤ model z X f) :
    ∃ A : Strip, A.b < 1/4 ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℕ in atTop,
      δ * X ≤ ((A.candidates K X).card : ℝ) := by
  apply assign ht₀ p hp hn hn' hk hk' ha hb₀ hb
  intro A hu τ ht ht'
  obtain ⟨e,C,k,J,hC,hJ,he,hu',hs,hg,hf⟩ := hdata τ ht ht'
  exact ⟨J,receipts τ e,hJ,proceeds A ht hC he hu' (hs A hu) hg,hf⟩

end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
variable {Z : ℝ} {γ : ℕ → ℕ → ℝ} {E : ℕ → ℕ → MeasureFn}
def Flexible (A : Strip) (Z : ℝ) (γ : ℕ → ℕ → ℝ) (E : ℕ → ℕ → MeasureFn) :=
  ∀ y : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℕ in atTop,
    rowSum y X (fun n => ∑ q ∈ A.set X, quota (sfMod y) X Z (E (sfMod y) X) n q) ≤
      (Z-γ (sfMod y) X+δ)*A.mass X*total X

theorem flexible_of_law (A : Strip) (hb : ∀ z : ℕ, ∀ᶠ X : ℕ in atTop,
    ∀ U ⊆ pool z X, size X U ≤ 3 → E z X U ≤ Z)
    (h : ∀ y : ℕ, ∀ δ : ℝ, 0 < δ →
      ∃ L : ℕ → Law, Stable y L ∧ ∀ᶠ X : ℕ in atTop,
        (γ (sfMod y) X-δ)*A.mass X ≤ L X dens ∧ ∀ n ∈ Ioc X (2*X),
          L X (onSet (n^2+1).primeFactors) ≤ netBonus (sfMod y) X A (E (sfMod y) X) n) :
    Flexible A Z γ E := by
  intro y δ hd
  obtain ⟨L,hL,hv⟩ := h y _ (half_pos hd)
  let J := fun X w => Z * ovals A X w - L X w
  have he : Stable y J := stable_sub (stable_mul (marker_stable A y) Z) hL
  have hlim := A.limit_pos
  filter_upwards [eventually_ge_atTop (5:ℕ),A.lower,hb (sfMod y),hv,
    he.bound (by positivity : 0 < δ*A.limit/4)] with X hx hl hB hw hj
  have h₁ : rowSum y X (fun n => ∑ q ∈ A.set X, quota (sfMod y) X Z (E (sfMod y) X) n q) ≤
      rowSum y X (fun n => J X (onSet (n^2+1).primeFactors)) := by
    apply sum_le_sum
    intro n hn
    apply mul_le_mul_of_nonneg_left _ (sfWeight_nonneg _ _ _)
    dsimp only [J]
    rw [quota_eq A hx hn hB]
    exact sub_le_sub le_rfl (hw.2 n hn)
  refine h₁.trans ?_
  have h₂ := (abs_le.mp hj).2
  have ht := (total_pos (by omega : 0 < X)).le
  refine funds_arith ?_ hw.1 hl hd ht
  unfold residue at h₂
  simp only [J] at h₂
  rw [show ovals A X dens = A.mass X from rfl] at h₂
  exact h₂


variable {κ B N K ε C v I : ℝ} {H : ℕ → MeasureFn}

theorem settle_totals {b t₀ : ℝ} (ht₀ : 0 < t₀) (p : Majorant ε C v H) (hp : v < I)
    (_hn : 7/4 < N) (hn' : N < 9/5) (hk : 0 < κ) (_hk' : κ ≤ N - 7/4)
    (ha : 2-N+κ/2 ≤ b) (hb₀ : b ≤ 20001/100000) (hb : 0 < B)
    (hsell : ∀ A : Strip, A.b ≤ b → ∀ τ : ℝ, 0 < τ → τ ≤ t₀ →
      ∃ (Z : ℝ) (γ : ℕ → ℕ → ℝ) (E : ℕ → ℕ → MeasureFn), 0 ≤ Z ∧ Flexible A Z γ E ∧
        ∀ z : ℕ, ∀ᶠ X : ℕ in atTop, ∃ f, Limited X z τ N K κ B f (H X) (E z X) ∧
          I ≤ model z X f + γ z X) :
    ∃ A : Strip, A.b < 1/4 ∧ ∃ e : ℝ, 0 < e ∧ ∀ᶠ X : ℕ in atTop, e * X ≤ ((A.candidates K X).card : ℝ) := by
  let δ := (I-v)/4
  have hd : 0 < δ := div_pos (sub_pos.mpr hp) (by norm_num)
  let L := penalty κ B
  have hL : 0 < L := by unfold L penalty Profile.bound; positivity
  have he := p.precision
  let t := min (min (1/1000000:ℝ) ε) (min ((ε/2)^6/18) (δ/(2*L)))
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨G,hf,hg,_⟩ := Mesh.choose_mesh (lt_min ht₀ ht)
  obtain ⟨hgt,hg⟩ := le_min_iff.mp hg
  unfold t at hg
  simp only [le_min_iff] at hg
  obtain ⟨⟨hG,hG'⟩,hprec,hbudget⟩ := hg
  have hs : 18*G.tau ≤ (ε/2)^6 := by linarith only [hprec]
  have hloss : L * (2*G.tau) ≤ δ := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*L)).mp hbudget]
  let A : Strip := ⟨2-N+κ/4,2-N+κ/2,by linarith,by linarith,by linarith⟩
  have ha' : A.b ≤ 20001/100000 := ha.trans hb₀
  obtain ⟨Z,γ,E,hZ,hE,h⟩ := hsell A ha G.tau G.tpos hgt
  have hp' : 0 < Profile.bound (B+L+Z) := mul_pos (Real.exp_pos _) (by positivity)
  have hd' := div_pos hd hp'
  refine ⟨A,ha'.trans_lt (by norm_num),_,div_pos (mul_pos hd' A.limit_pos) (by norm_num),
    positive A hd' ?_⟩
  intro y
  let z := sfMod y
  have ht' := G.tax_bound hG hf (le_refl (sfMod y)) ha' (le_max_left 1 C) hd p.nn
    (fun X T => (p.cap X T).trans (le_max_right 1 C)) (p.budget z G.tau G.tpos hG' hs)
  filter_upwards [eventually_ge_atTop (5:ℕ), h z,actual_size A z (by positivity : 0 < κ/4),
    pool_total z,ht',hE y _ hd,G.bundled z A hG,atom_mean z G.tpos (hG.trans (by norm_num [level]))]
    with X hx hg ha'' ht hu hr hv ha₀
  obtain ⟨g,hprop,hi⟩ := hg
  have ha₁ : ∀ n ∈ Ioc X (2*X), ∀ q ∈ A.set X, ∀ m : ℕ, n^2+1 = q*m → Squarefree (n^2+1) →
      N-κ ≤ size X (actual z X m) ∧ size X (actual z X m) ≤ N := by
    intro n hn'' q hq m he hsq
    obtain ⟨h1,h2⟩ := ha'' n hn'' q hq m he hsq
    dsimp only [A] at h1 h2
    constructor <;> linarith
  refine G.assigned hG hx ha₁ (p.nn X) (add_pos_of_pos_of_nonneg (add_pos hb hL) hZ) ht hv.2 hr hu
    (prepaid_bound hZ (retain_bd hk hb hprop.small G.tau)) ?_ ?_
  · rw [prepaid_model,retain_model]
    have hle := (mul_le_mul_of_nonneg_left ha₀ hL.le).trans hloss
    unfold L δ at *
    linarith only [hle,hi]
  intro U hs' hl hu' hall q hq
  rw [prepaid_eval]
  have hh := hprop.paid G hG (by omega) hk hb (p.nn X) U hs' hq hl hu' hall
  linarith only [hh]



end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
namespace Scope
variable {X z y : ℕ} {a b c C τ : ℝ} {P Q : Parts} {L R : Lot}

def deal (L R : Lot) (T : Parts) :=
  ∑ S ∈ L.data, ∑ U ∈ R.data, if S ∪ U = T then
    (if Disjoint S U then L.price S * R.price U else 0) else 0

lemma books_deal (hL : ∀ S ∈ L.data, S ⊆ P) (hR : ∀ T ∈ R.data, T ⊆ P) :
    books P Q (deal L R) = triple Q L R := by
  funext w
  unfold books triple
  apply sum_congr rfl
  intro q _
  have he : ∀ S ∈ L.data, ∀ U ∈ R.data, S ∪ U ∈ P.powerset :=
    fun S hs U hu => mem_powerset.mpr (union_subset (hL S hs) (hR U hu))
  have hn : ∀ e : MeasureFn, (∑ T ∈ P.powerset, if q ∉ T then e T * mon w T else 0) =
      ∑ T ∈ P.powerset, e T * (if q ∉ T then mon w T else 0) := by
    intro e
    simp only [mul_ite,mul_zero]
  rw [hn]
  unfold deal
  simp only [sum_mul]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro S hS
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro U hU
  simp only [ite_mul,zero_mul,sum_ite_eq,ite_eq_left (he S hS U hU)]
  by_cases hsu : Disjoint S U
  · by_cases hq : q ∈ S ∪ U
    · simp [hq]
    simp only [hsu,hq,not_false_eq_true,and_self,↓reduceIte,mon,prod_union hsu]
    ring
  simp [hsu]

theorem deal_stable {Q : ℕ → Parts} {L R : ℕ → Lot}
    (hz : sfMod y ≤ z) (w : Band a b) (ha : a ≤ level) (hc : 0 ≤ c)
    (hτ : 0 < τ) (hC : 0 < C)
    (h : ∀ᶠ X : ℕ in atTop, Supply (stock z X τ) (Q X) (L X) (R X) X C a b c) :
    Stable y (fun X => books (stock z X τ) (Q X) (deal (L X) (R X))) := by
  apply stable_bound
  intro ε he
  filter_upwards [h,(stable hz w ha hc hτ hC h).bound he] with X hx hv
  rw [books_deal hx.in_range.1 hx.in_range.2]
  exact hv

lemma books_sum {α : Type} (P Q : Parts) (I : Finset α) (v : α → MeasureFn) :
    books P Q (fun T => ∑ i ∈ I, v i T) = fun w => ∑ i ∈ I, books P Q (v i) w := by
  funext w
  unfold books
  rw [sum_comm (s := I)]
  apply sum_congr rfl
  intro q _
  rw [←mul_sum,sum_comm (s := I)]
  congr 1
  apply sum_congr rfl
  intro T _
  by_cases hq : q ∈ T <;> simp [hq,sum_mul]

lemma stable_sum_books {α : Type} (I : Finset α) (f : α → ℕ → MeasureFn) (P Q : ℕ → Parts)
    (h : ∀ i ∈ I, Stable y (fun X => books (P X) (Q X) (f i X))) :
    Stable y (fun X => books (P X) (Q X) (fun T => ∑ i ∈ I, f i X T)) := by
  have he : (fun X => books (P X) (Q X) (fun T => ∑ i ∈ I, f i X T)) =
      (fun X w => ∑ i ∈ I, books (P X) (Q X) (f i X) w) :=
    funext fun X => books_sum (P X) (Q X) I (fun i => f i X)
  rw [he]
  exact stable_sum I (fun i X => books (P X) (Q X) (f i X)) h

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
variable {A B S T P U : Parts} {f : ℕ → ℕ}

def chooseCount (L J : List ℕ) : ℝ :=
  foldSubs L (fun W => if W=J then 1 else 0)

lemma count_eq (f : ℕ → ℕ) (T : Parts) (J : List ℕ) :
    chooseCount (key f T) J = ∑ S ∈ T.powerset, if key f S = J then (1:ℝ) else 0 := by
  simp only [chooseCount,fold_identity,Int.cast_ite,Int.cast_one,Int.cast_zero]

lemma count_one (h : S ⊆ T) (f : ℕ → ℕ) :
    1 ≤ chooseCount (key f T) (key f S) := by
  rw [count_eq,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (show 1 ≤ (T.powerset.filter (fun V => key f V = key f S)).card from
    card_pos.mpr ⟨S,mem_filter.mpr ⟨mem_powerset.mpr h,rfl⟩⟩)

lemma key_disp (f : ℕ → ℕ) (h : Disjoint A B) :
    (↑(key f (A ∪ B)) : Multiset ℕ) = (↑(key f A) : Multiset ℕ) + ↑(key f B) := by
  have he : ∀ V : Parts, (↑(key f V) : Multiset ℕ) = V.val.map f :=
    fun V => Multiset.sort_eq _ _
  rw [he,he,he,← disjUnion_eq_union A B h]
  exact Multiset.map_add ..

lemma key_of_multiset (h : (↑(key f A) : Multiset ℕ) = ↑(key f B)) :
    key f A = key f B := by
  have he : A.val.map f = B.val.map f := by simpa only [key,Multiset.sort_eq] using h
  rw [key,key,he]

lemma complement_eq (hf : key f S = key f A) (hs : S ⊆ T) (hd : Disjoint A B) :
    key f (T \ S) = key f B ↔ key f T = key f (A ∪ B) := by
  have he := key_disp f (show Disjoint S (T \ S) from
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h)
  rw [union_sdiff_of_subset hs,hf] at he
  constructor
  · intro h
    apply key_of_multiset
    rw [he,h,key_disp f hd]
  intro h
  rw [h,key_disp f hd] at he
  exact key_of_multiset (add_left_cancel he.symm)

def classLot (P : Parts) (f : ℕ → ℕ) (J : List ℕ) (x : ℝ) : Lot where
  data := P.powerset.filter (fun T => key f T = J)
  price _ := x

lemma in_lot {J : List ℕ} {x : ℝ} :
    S ∈ (classLot P f J x).data ↔ S ⊆ P ∧ key f S = J := by
  simp only [classLot,mem_filter,mem_powerset]

lemma first_unique {x y : ℝ} {J : List ℕ} (hT : T ⊆ P) :
    (∑ U ∈ (classLot P f J y).data,
      if S ∪ U = T then (if Disjoint S U then x * y else 0) else 0) =
      if S ⊆ T ∧ key f (T \ S) = J then x*y else 0 := by
  have he (U : Parts) : S ∪ U = T ∧ Disjoint S U ↔ S ⊆ T ∧ U = T \ S := by
    constructor
    · rintro ⟨rfl,hd⟩
      refine ⟨subset_union_left,?_⟩
      apply Finset.ext
      intro q
      exact ⟨fun hh => mem_sdiff.mpr ⟨mem_union_right _ hh,fun h => disjoint_left.mp hd h hh⟩,
        fun hh => (mem_union.mp (mem_sdiff.mp hh).1).resolve_left (mem_sdiff.mp hh).2⟩
    rintro ⟨hs,rfl⟩
    exact ⟨union_sdiff_of_subset hs,disjoint_left.mpr fun q h hh => (mem_sdiff.mp hh).2 h⟩
  simp_rw [← ite_and,he]
  by_cases hs : S ⊆ T
  · simp only [hs,true_and,sum_ite_eq',in_lot,sdiff_subset.trans hT]
  simp [hs]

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

variable {T A B P Q : Parts} {f : ℕ → ℕ} {x y : ℝ}

lemma price_eq (hT : T ⊆ P) (hd : Disjoint A B) (f : ℕ → ℕ) (x y : ℝ) :
    deal (classLot P f (key f A) x) (classLot P f (key f B) y) T =
    if key f T = key f (A ∪ B) then chooseCount (key f T) (key f A) * (x*y) else 0 := by
  let h := key f T = key f (A ∪ B)
  have he : deal (classLot P f (key f A) x) (classLot P f (key f B) y) T =
    ∑ S ∈ P.powerset.filter (fun S => key f S = key f A),
      if S ⊆ T ∧ h then x*y else 0 := by
    unfold deal
    apply sum_congr rfl
    intro S hS
    change (∑ U ∈ (classLot P f (key f B) y).data, if S ∪ U = T then (if Disjoint S U then x * y else 0) else 0) = _
    rw [first_unique (x:=x) (y:=y) hT]
    by_cases hs : S ⊆ T
    · simp only [hs,true_and,complement_eq (in_lot.mp hS).2 hs hd,h]
    simp [hs]
  rw [he]
  unfold h
  by_cases hh : key f T = key f (A ∪ B)
  · have hc : (P.powerset.filter (fun S => key f S = key f A)).filter (fun S => S ⊆ T) =
        T.powerset.filter (fun S => key f S = key f A) := by
      ext S
      simp only [mem_filter,mem_powerset]
      exact ⟨fun ⟨⟨_,g⟩,b⟩ => ⟨b,g⟩,fun ⟨b,g⟩ => ⟨⟨b.trans hT,g⟩,b⟩⟩
    rw [ite_eq_left hh,count_eq]
    simp only [hh,and_true,←sum_filter,hc,sum_const,nsmul_eq_mul,mul_one]
  simp [hh]

def portion (f : ℕ → ℕ) (L : List ℕ) (x : ℝ) (T : Parts) :=
  if key f T = L then x else 0

lemma normalized_price (hT : T ⊆ P) (hd : Disjoint A B) (f : ℕ → ℕ) (x : ℝ) :
    portion f (key f (A ∪ B)) x T =
    deal (classLot P f (key f A) (x / chooseCount (key f (A ∪ B)) (key f A)))
      (classLot P f (key f B) 1) T := by
  rw [price_eq hT hd,portion]
  split
  · next he =>
    rw [he,mul_one,mul_div_cancel₀]
    exact (lt_of_lt_of_le zero_lt_one (count_one subset_union_left f)).ne'
  rfl

lemma books_agree {e e' : MeasureFn} (h : ∀ T ⊆ P, e T = e' T) :
    books P Q e = books P Q e' := by
  funext w
  apply sum_congr rfl
  intro q _
  congr 1
  apply sum_congr rfl
  intro T hT
  rw [h T (mem_powerset.mp hT)]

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

variable {P Q A B T : Parts} {X y z : ℕ} {f : ℕ → ℕ}
  {L : List ℕ} {a b c C x τ l : ℝ} {D : Finset (ℝ × ℝ)}

def within (P : Parts) (f : ℕ → ℕ) (A : Parts) (X : ℕ) (l a : ℝ) :=
  ∀ S ⊆ P, key f S = key f A → l ≤ size X S ∧ size X S ≤ a

def usable (P : Parts) (f : ℕ → ℕ) (A B : Parts) (X : ℕ) (a b c : ℝ) :=
  (within P f A X (22/25) a ∧ within P f B X 0 (b-c)) ∨
  (within P f A X (17/25) (a-c) ∧ within P f B X (9/50) b)

def fitsCost (D : Finset (ℝ × ℝ)) :=
  ∀ d ∈ D, Band d.1 d.2 ∧ d.1 ≤ level

def accessible (P : Parts) (f : ℕ → ℕ) (T : Parts) (X : ℕ) (D : Finset (ℝ × ℝ)) (c : ℝ) :=
  ∃ d ∈ D, ∃ A B, Disjoint A B ∧ A ∪ B = T ∧ usable P f A B X d.1 d.2 c

lemma classSpan (h : within P f A X l a) (hx : |x| ≤ C) :
    Span (classLot P f (key f A) x) P X C l a := by
  refine ⟨⟨fun S hs => (in_lot.mp hs).1,?_,fun _ _ => hx⟩,?_⟩
  · intro S hs
    exact (h S (in_lot.mp hs).1 (in_lot.mp hs).2).2
  intro S hs
  exact (h S (in_lot.mp hs).1 (in_lot.mp hs).2).1

lemma represented (hC : 1 ≤ C) (hx : |x| ≤ C) (hQ : Q ⊆ P)
    (hq : ∀ q ∈ Q, 1/5 ≤ score X q ∧ score X q ≤ c)
    (ht : accessible P f T X D c) :
    ∃ d ∈ D, ∃ L R, Supply P Q L R X C d.1 d.2 c ∧
      books P Q (portion f (key f T) x) = triple Q L R := by
  obtain ⟨d,hd,A,B,hs,rfl,h⟩ := ht
  let v := x / chooseCount (key f (A ∪ B)) (key f A)
  have hv : |v| ≤ C := by
    have he := count_one (T:=A ∪ B) (S:=A) subset_union_left f
    unfold v
    rw [abs_div,abs_of_pos (lt_of_lt_of_le zero_lt_one he)]
    exact (div_le_self (abs_nonneg x) he).trans hx
  have hw : |(1:ℝ)| ≤ C := by rwa [abs_one]
  let L := classLot P f (key f A) v
  let R := classLot P f (key f B) 1
  have hl : Supply P Q L R X C d.1 d.2 c := by
    refine ⟨hQ,hq,?_⟩
    rcases h with ⟨hl,hr⟩|⟨hl,hr⟩
    · exact .inl ⟨classSpan hl hv,classSpan hr hw⟩
    exact .inr ⟨classSpan hl hv,classSpan hr hw⟩
  refine ⟨d,hd,L,R,hl,?_⟩
  rw [←books_deal hl.in_range.1 hl.in_range.2]
  exact books_agree fun _ hT => normalized_price hT hs f x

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
variable {P Q : Parts} {X y z : ℕ} {f : ℕ → ℕ}
  {L : List ℕ} {c C x τ : ℝ} {D : Finset (ℝ × ℝ)}

lemma vanished (h : ¬∃ T ⊆ P, key f T = L) (x : ℝ) :
    residue y X (books P Q (portion f L x)) = 0 := by
  have he : books P Q (portion f L x) = books P Q (fun _ => 0) := by
    apply books_agree
    intro T hT
    exact ite_eq_right fun g => h ⟨T,hT,g⟩
  rw [he]
  simp [residue,books,rowSum]

lemma class_stable {M : ℕ → Parts} {g : ℕ → ℕ → ℕ} {v : ℕ → ℝ}
    (hz : sfMod y ≤ z) (hτ : 0 < τ) (hc : 0 ≤ c) (hD : fitsCost D)
    (hC : 1 ≤ C) (h : ∀ᶠ X : ℕ in atTop,
      M X ⊆ stock z X τ ∧ (∀ q ∈ M X, 1/5 ≤ score X q ∧ score X q ≤ c) ∧ |v X| ≤ C ∧
      (∀ T ⊆ stock z X τ, key (g X) T = L → accessible (stock z X τ) (g X) T X D c)) :
    Stable y (fun X => books (stock z X τ) (M X) (portion (g X) L (v X))) := by
  apply stable_bound
  intro ε he
  have hC' := zero_lt_one.trans_le hC
  have ha := (Filter.eventually_all_finset D).mpr fun d hd =>
    averaged hz (hD d hd).1 (hD d hd).2 hc hτ hC' he
  filter_upwards [h,ha,eventually_gt_atTop 0] with X hx hf hp
  by_cases hL : ∃ T ⊆ stock z X τ, key (g X) T = L
  · obtain ⟨T,hT,ht⟩ := hL
    obtain ⟨d,hd,L',R',hs,hw⟩ := represented hC hx.2.2.1 hx.1 hx.2.1 (hx.2.2.2 T hT ht)
    rw [←ht,hw]
    exact hf d hd _ _ _ hs
  rw [vanished hL,abs_zero]
  exact (mul_pos he (total_pos hp)).le

end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
namespace Scope
variable {τ B C : ℝ} {k : ℕ} {e : ℕ → ℕ → MeasureFn}

theorem variable_proceeds (A : Strip) (ht : 0 < τ) (hc : 0 ≤ C)
    (hb : ∀ z : ℕ, ∀ᶠ X : ℕ in atTop,
      ∀ T ⊆ stock z X τ, |e z X T| ≤ C ∧ (e z X T ≠ 0 → T.card ≤ k))
    (hu : ∀ z : ℕ, ∀ᶠ X : ℕ in atTop, ∀ U ⊆ pool z X, size X U ≤ 3 →
      receipts τ e z X U ≤ B)
    (hs : ∀ y : ℕ, Stable y (fun X => books (stock (sfMod y) X τ) (A.set X) (e (sfMod y) X)))
    : Flexible A B (fun z X => balance (stock z X τ) (e z X)) (receipts τ e) := by
  apply flexible_of_law A hu
  intro y δ hd
  let z := sfMod y
  let W := C * Real.exp (Real.exp 4/τ) * k
  refine ⟨(fun X => books (stock z X τ) (A.set X) (e z X)),hs y,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℕ),hb z,stock_total z ht,
    limit_discount A (half_pos hd) W] with X hx he hu' hv
  refine ⟨?_,fun n _ => (books_on (z:=z) (P:=stock z X τ) stock_sub A hx (e z X) n).le⟩
  have hd' : variation (stock z X τ) (e z X) ≤ W :=
    variation_bound hc (fun T hT => (he T hT).1) (fun T hT => (he T hT).2) hu'
  have hp : 0 ≤ A.mass X := sum_nonneg fun _ _ => dens_nn _
  have hh := mul_nonneg hp hd.le
  change _ ≤ books (stock z X τ) (A.set X) (e z X) dens
  dsimp only [z] at *
  linarith only [hh, hv, books_lower A hx hd']

theorem settle {N K ε v Z I b t₀ : ℝ} {H : ℕ → MeasureFn}
    (ht₀ : 0 < t₀) (p : Majorant ε Z v H) (hp : v < I)
    (hn : 7/4 < N) (hn' : N < 9/5) {κ : ℝ} (hk : 0 < κ) (hk' : κ ≤ N - 7/4)
    (ha : 2-N+κ/2 ≤ b) (hb₀ : b ≤ 20001/100000) (hb : 0 < B)
    (hdata : ∀ τ : ℝ, 0 < τ → τ ≤ t₀ →
      ∃ (e : ℕ → ℕ → MeasureFn) (C : ℝ) (k : ℕ) (J : ℝ),
      0 ≤ C ∧ 0 ≤ J ∧
      (∀ z : ℕ, ∀ᶠ X : ℕ in atTop,
        ∀ T ⊆ stock z X τ, |e z X T| ≤ C ∧ (e z X T ≠ 0 → T.card ≤ k)) ∧
      (∀ z : ℕ, ∀ᶠ X : ℕ in atTop, ∀ U ⊆ pool z X, size X U ≤ 3 → receipts τ e z X U ≤ J) ∧
      (∀ A : Strip, A.b ≤ b → ∀ y : ℕ,
        Stable y (fun X => books (stock (sfMod y) X τ) (A.set X) (e (sfMod y) X))) ∧
      ∀ z : ℕ, ∀ᶠ X : ℕ in atTop, ∃ f, Limited X z τ N K κ B f (H X) (receipts τ e z X) ∧
        I ≤ model z X f + balance (stock z X τ) (e z X)) :
    ∃ A : Strip, A.b < 1/4 ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℕ in atTop,
      δ * X ≤ ((A.candidates K X).card : ℝ) := by
  apply settle_totals ht₀ p hp hn hn' hk hk' ha hb₀ hb
  intro A hu τ ht ht'
  obtain ⟨e,C,k,J,hC,hJ,he,hu',hs,hf⟩ := hdata τ ht ht'
  exact ⟨J,_,receipts τ e,hJ,variable_proceeds A ht hC he hu' (hs A hu),hf⟩

end Scope

end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
namespace Scope

variable {T U P : Parts} {z X : ℕ} {τ C : ℝ} {d e : MeasureFn}

def absolute (P : Parts) (X : ℕ) (C : ℝ) (d : MeasureFn) :=
  ∀ T ⊆ P, |d T| ≤ C * mon (score X) T

lemma absolute.deduct (hd : absolute P X C d) (he : absolute P X C e) :
    absolute P X (2*C) (d-e) := by
  intro T hT
  exact (abs_sub _ _).trans ((add_le_add (hd T hT) (he T hT)).trans
    (by rw [← add_mul,two_mul]))

lemma absolute.price (hd : absolute P X C d) (hc : 0 ≤ C) (hu : size X U ≤ 3) :
    selection P d U ≤ Profile.bound C := by
  have h : (∑ T ∈ (U ∩ P).powerset, mon (score X) T) ≤ Real.exp 4 := by
    apply (mon_total (score_nn X) _).trans
    apply Real.exp_le_exp.mpr
    have hi : size X (U ∩ P) ≤ size X U :=
      sum_le_sum_of_subset_of_nonneg inter_subset_left (fun p _ _ => score_nn X p)
    exact hi.trans (hu.trans (by norm_num))
  rw [Profile.bound,mul_comm]
  refine LE.le.trans ?_ (mul_le_mul_of_nonneg_left h hc)
  rw [mul_sum]
  exact sum_le_sum fun T hT =>
    (le_abs_self _).trans (hd T ((mem_powerset.mp hT).trans inter_subset_right))

def net (z X : ℕ) (τ : ℝ) (d e : MeasureFn) :=
  encode z X τ (d-e)

lemma net_bound (hc : 0 ≤ C)
    (hd : absolute (stock z X τ) X C d) (he : absolute (stock z X τ) X C e)
    (ht : 0 < τ) (ht' : τ ≤ 1) (T : Parts) :
    |net z X τ d e T| ≤ 2*C := by
  unfold net encode
  split
  · next h =>
    have hp := lt_of_lt_of_le (pow_pos ht _) (score_lower ht ht' h (le_refl T.card))
    rw [abs_div,abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr (hd.deduct he T h)
  rw [abs_zero]
  positivity

def agree (P : Parts) (X : ℕ) (d e : MeasureFn) :=
  ∀ T ⊆ P, level < size X T → d T = e T

lemma mean_net (ht : 0 < τ) (ht' : τ ≤ 1) (h : agree (stock z X τ) X d e) :
    model z X (net z X τ d e) + balance (stock z X τ) e = balance (stock z X τ) d := by
  rw [net,encode_mean ht ht',balance,balance,short,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro T hT
  rw [Pi.sub_apply]
  split
  · ring
  next hh => rw [zero_add,h T (mem_powerset.mp hT) (lt_of_not_ge hh)]

lemma eval_net (ht : 0 < τ) (ht' : τ ≤ 1) (h : agree (stock z X τ) X d e) (U : Parts) :
    evaluate X (net z X τ d e) U + selection (stock z X τ) e U =
      selection (stock z X τ) d U := by
  rw [evaluate,net,short,sum_filter,selection,selection]
  have hi : (U ∩ stock z X τ).powerset = U.powerset.filter (· ⊆ stock z X τ) := by
    ext T
    simp only [mem_powerset,mem_filter,subset_inter_iff]
  rw [hi,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro T _
  rw [encode_eq ht ht']
  by_cases hT : T ⊆ stock z X τ
  · simp only [hT,ite_true,Pi.sub_apply]
    split
    · exact sub_add_cancel _ _
    next hh => rw [zero_add,h T hT (lt_of_not_ge hh)]
  simp [hT]

end Scope
end Rosser

end Lift
end Profile

end Conjectures.QuadraticPrimes.MarkedCofactor

end
