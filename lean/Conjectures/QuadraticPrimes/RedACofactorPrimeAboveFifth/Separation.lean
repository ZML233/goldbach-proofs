import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Average

/- Separable tests of pairs of marked factors. -/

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
namespace Scope

variable {U T P : Parts} {X z : ℕ} {N K κ B τ : ℝ} {H d e g : MeasureFn}

def possible (X : ℕ) (H : MeasureFn) (U : Parts) (v : ℝ) : Prop :=
  v ≤ 0 ∨ ∃ p ∈ U, 4/5 < score X p ∧
    1/4 ≤ size X (U.erase p) ∧ size X (U.erase p) ≤ level ∧
      v ≤ ask (size X (U.erase p)) * H (U.erase p)

def covered (P : Parts) (X : ℕ) (N K κ : ℝ) (H g : MeasureFn) : Prop :=
  ∀ U ⊆ P, N-2*κ ≤ size X U → size X U ≤ N → (∀ p ∈ U, score X p ≤ K) →
    possible X H U (∑ T ∈ U.powerset, g T)

lemma available_of_possible {v w : ℝ}
    (h : possible X H (U ∩ stock z X τ) v) (hw : w ≤ v) :
    Available X z τ H U w := by
  rcases h with h|⟨p,hp,hs,ht,hu,hv⟩
  · exact .inl (hw.trans h)
  right
  refine ⟨p,(mem_inter.mp hp).1,hs,?_⟩
  have he : U.erase p ∩ stock z X τ = (U ∩ stock z X τ).erase p := by
    ext q
    simp only [mem_inter,mem_erase,and_assoc]
  dsimp only
  rw [he]
  exact ⟨ht,hu,hw.trans hv⟩

structure Contract (P : Parts) (X : ℕ) (N K κ B : ℝ) (d e H : MeasureFn) : Prop where
  base : absolute P X B d
  extra : absolute P X B e
  cap : ∀ T ⊆ P, e T ≠ 0 → size X T ≤ 3
  exactLong : agree P X d e
  offer : ∃ g, (∀ T ⊆ P, d T ≤ g T) ∧ covered P X N K κ H g

lemma Contract.limited (ht : 0 < τ) (ht' : τ ≤ 1) (hb : 0 < B) (hn : N < 9/5)
    (h : Contract (stock z X τ) X N K κ B d e H) :
    Limited X z τ N K κ (2*B) (net z X τ d e) H (selection (stock z X τ) e) := by
  refine ⟨fun T _ => net_bound hb.le h.base h.extra ht ht' T,?_,?_⟩
  · intro U _ _ hu _
    rw [eval_net ht ht' h.exactLong]
    apply (h.base.price hb.le (hu.trans (hn.le.trans (by norm_num)))).trans
    exact mul_le_mul_of_nonneg_left (by linarith only [hb]) (Real.exp_pos _).le
  intro U hu hl hh hf hc
  rw [eval_net ht ht' h.exactLong]
  obtain ⟨g,hg,hp⟩ := h.offer
  have hu' : size X (U ∩ stock z X τ) ≤ size X U := Profile.size_le inter_subset_left
  have hl' : N-2*κ ≤ size X (U ∩ stock z X τ) := by
    linarith only [dust_eq hu τ,hl,hc]
  apply available_of_possible (hp _ inter_subset_right hl' (hu'.trans hh)
    (fun p hp => hf p (mem_inter.mp hp).1))
  exact sum_le_sum fun T hT => hg T ((mem_powerset.mp hT).trans inter_subset_right)

lemma Contract.allowance (ht : 0 < τ) (hb : 0 < B)
    (h : Contract (stock z X τ) X N K κ B d e H)
    {k : ℕ} (hk : 3/τ ≤ k) {T : Parts} (hT : T ⊆ stock z X τ) :
    |e T| ≤ Profile.bound B ∧ (e T ≠ 0 → T.card ≤ k) := by
  by_cases he : e T = 0
  · rw [he,abs_zero]
    exact ⟨mul_nonneg (Real.exp_pos _).le hb.le,fun g => (g rfl).elim⟩
  have ht' := h.cap T hT he
  have hc : (T.card:ℝ)*τ ≤ size X T := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun p hp => (stock_mem.mp (hT hp)).2.le
  have hm : mon (score X) T ≤ Real.exp 4 := by
    apply LE.le.trans _ ((mon_total (score_nn X) T).trans
      (Real.exp_le_exp.mpr (ht'.trans (by norm_num))))
    exact single_le_sum (f:=mon (score X)) (fun t _ => mon_nn (score_nn X) t)
      (mem_powerset.mpr (Subset.refl T))
  have hh := ((le_div_iff₀ ht).mpr (hc.trans ht')).trans hk
  rw [Profile.bound,mul_comm]
  exact ⟨(h.extra T hT).trans (mul_le_mul_of_nonneg_left hm hb.le),
    fun _ => by exact_mod_cast hh⟩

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

theorem priced {N K ε v Z I b t₀ : ℝ} {H : ℕ → MeasureFn}
    (ht₀ : 0 < t₀) (p : Majorant ε Z v H) (hp : v < I)
    (hn : 7/4 < N) (hn' : N < 9/5) {κ : ℝ} (hk : 0 < κ) (hk' : κ ≤ N - 7/4)
    (ha : 2-N+κ/2 ≤ b) (hb₀ : b ≤ 20001/100000) (hb : 0 < B)
    (hdata : ∀ τ : ℝ, 0 < τ → τ ≤ t₀ →
      ∃ (d e : ℕ → ℕ → MeasureFn),
      (∀ A : Strip, A.b ≤ b → ∀ y : ℕ,
        Stable y (fun X => books (stock (sfMod y) X τ) (A.set X) (e (sfMod y) X))) ∧
      ∀ z : ℕ, ∀ᶠ X : ℕ in atTop,
        Contract (stock z X τ) X N K κ B (d z X) (e z X) (H X) ∧
        I ≤ balance (stock z X τ) (d z X)) :
    ∃ A : Strip, A.b < 1/4 ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℕ in atTop,
      δ * X ≤ ((A.candidates K X).card : ℝ) := by
  apply settle (lt_min ht₀ zero_lt_one) p hp hn hn' hk hk' ha hb₀ (by positivity : 0 < 2*B)
  intro τ ht ht'
  obtain ⟨h₀,h₁⟩ := le_min_iff.mp ht'
  obtain ⟨d,e,hs,hh⟩ := hdata τ ht h₀
  obtain ⟨k,hk₀⟩ := exists_nat_ge (3/τ)
  have hf : 0 ≤ Profile.bound B := mul_nonneg (Real.exp_pos _).le hb.le
  refine ⟨e,Profile.bound B,k,Profile.bound B,hf,hf,?_,?_,hs,?_⟩
  · intro z
    filter_upwards [hh z] with X hx
    exact fun _ hT => hx.1.allowance ht hb hk₀ hT
  · intro z
    filter_upwards [hh z] with X hx
    exact fun _ _ hU => hx.1.extra.price hb.le hU
  intro z
  filter_upwards [hh z] with X hx
  refine ⟨_,hx.1.limited ht h₁ hb hn',?_⟩
  rw [mean_net ht h₁ hx.1.exactLong]
  exact hx.2

end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
namespace Scope

abbrev Side := ℕ → MeasureFn
abbrev PairPrice := ℕ → Parts → Parts → ℝ

def domain (k X : ℕ) (A : Parts) := A.card ≤ k ∧ A ⊆ pool 0 X

def mild (k : ℕ) (u : Side) := ∃ C : ℝ, 0 < C ∧ ∀ X A, domain k X A → |u X A| ≤ C

inductive Tensor (k : ℕ) : PairPrice → Prop where
  | pure (u v : Side) (hu : mild k u) (hv : mild k v) :
      Tensor k (fun X A B => u X A * v X B)
  | add {f g : PairPrice} (hf : Tensor k f) (hg : Tensor k g) :
      Tensor k (fun X A B => f X A B + g X A B)
  | equal {f g : PairPrice} (hf : Tensor k f)
      (h : ∀ X A B, domain k X A → domain k X B → Disjoint A B → f X A B = g X A B) :
      Tensor k g

variable {k : ℕ} {u v : Side} {f g : PairPrice}

lemma mild.fixed (k : ℕ) (x : ℝ) : mild k (fun _ _ => x) :=
  ⟨|x|+1, by positivity,fun _ _ _ => le_add_of_nonneg_right zero_le_one⟩

lemma mild.mul (hu : mild k u) (hv : mild k v) : mild k (fun X A => u X A * v X A) := by
  obtain ⟨C,hC,h⟩ := hu
  obtain ⟨D,hD,h'⟩ := hv
  refine ⟨C*D,mul_pos hC hD,fun X A ha => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (h X A ha) (h' X A ha) (abs_nonneg _) hC.le

lemma Tensor.fixed (k : ℕ) (x : ℝ) : Tensor k (fun _ _ _ => x) :=
  (Tensor.pure _ _ (mild.fixed k x) (mild.fixed k 1)).equal fun _ _ _ _ _ _ => mul_one x

lemma Tensor.left (hu : mild k u) : Tensor k (fun X A _ => u X A) :=
  (Tensor.pure _ _ hu (mild.fixed k 1)).equal fun _ _ _ _ _ _ => mul_one _

lemma Tensor.right (hu : mild k u) : Tensor k (fun X _ B => u X B) :=
  (Tensor.pure _ _ (mild.fixed k 1) hu).equal fun _ _ _ _ _ _ => one_mul _

lemma Tensor.mul_pure (hf : Tensor k f) (hu : mild k u) (hv : mild k v) :
    Tensor k (fun X A B => f X A B * (u X A * v X B)) := by
  induction hf with
  | pure a b ha hb =>
    apply (Tensor.pure _ _ (ha.mul hu) (hb.mul hv)).equal
    intro X A B _ _ _
    ring
  | add _ _ ih ig =>
    apply (ih.add ig).equal
    intro X A B _ _ _
    rw [add_mul]
  | equal _ h ih =>
    apply ih.equal
    intro X A B ha hb hd
    rw [h X A B ha hb hd]

lemma Tensor.mul (hf : Tensor k f) (hg : Tensor k g) :
    Tensor k (fun X A B => f X A B * g X A B) := by
  induction hg with
  | pure _ _ hu hv => exact hf.mul_pure hu hv
  | add _ _ ih ig =>
    apply (ih.add ig).equal
    intro X A B _ _ _
    rw [mul_add]
  | equal _ h ih =>
    apply ih.equal
    intro X A B ha hb hd
    rw [h X A B ha hb hd]

lemma Tensor.pow (hf : Tensor k f) (r : ℕ) :
    Tensor k (fun X A B => f X A B ^ r) := by
  induction r with
  | zero => simpa only [pow_zero] using Tensor.fixed k 1
  | succ r ih => simpa only [pow_succ] using ih.mul hf

lemma Tensor.sum {α : Type} (D : Finset α) (p : α → PairPrice)
    (h : ∀ i ∈ D, Tensor k (p i)) :
    Tensor k (fun X A B => ∑ i ∈ D, p i X A B) := by
  classical
  induction D using Finset.induction_on with
  | empty => simpa only [sum_empty] using Tensor.fixed k 0
  | @insert i D hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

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
variable {X y z k : ℕ} {P Q A B T U S : Parts} {f : ℕ → ℕ} {u v : MeasureFn}
  {g h : Parts → Parts → ℝ} {a b c l C τ : ℝ}

def tapped (P : Parts) (f : ℕ → ℕ) (A : Parts) (u : MeasureFn) : Lot :=
  ⟨(classLot P f (key f A) 1).data,u⟩

def fair (P : Parts) (f : ℕ → ℕ) (A B : Parts) (g : Parts → Parts → ℝ) (T : Parts) :=
  ∑ S ∈ (classLot P f (key f A) 1).data, ∑ U ∈ (classLot P f (key f B) 1).data,
    if S ∪ U = T then (if Disjoint S U then g S U else 0) else 0

lemma domain_of_key (hP : P ⊆ pool 0 X) (hA : A.card ≤ k)
    (hs : S ∈ (classLot P f (key f A) 1).data) : domain k X S := by
  refine ⟨?_,((in_lot (x:=1)).mp hs).1.trans hP⟩
  rwa [←key_length f S,((in_lot (x:=1)).mp hs).2,key_length]

lemma fair_eq (hd : A.card ≤ k) (he : B.card ≤ k) (hP : P ⊆ pool 0 X)
    (hs : ∀ S U, domain k X S → domain k X U → Disjoint S U → g S U = h S U) :
    fair P f A B g = fair P f A B h := by
  funext T
  apply sum_congr rfl
  intro S hS
  apply sum_congr rfl
  intro U hU
  by_cases hsu : Disjoint S U
  · rw [hs S U (domain_of_key hP hd hS) (domain_of_key hP he hU) hsu]
  simp [hsu]

lemma tapped_span (h : within P f A X l a) (hP : P ⊆ pool 0 X) (hA : A.card ≤ k)
    (hx : ∀ S, domain k X S → |u S| ≤ C) : Span (tapped P f A u) P X C l a := by
  refine ⟨⟨fun S hs => ((in_lot (x:=1)).mp hs).1,?_,fun S hs => hx S (domain_of_key hP hA hs)⟩,?_⟩
  · intro S hs
    exact (h S ((in_lot (x:=1)).mp hs).1 ((in_lot (x:=1)).mp hs).2).2
  intro S hs
  exact (h S ((in_lot (x:=1)).mp hs).1 ((in_lot (x:=1)).mp hs).2).1

lemma stock_zero (z X : ℕ) (τ : ℝ) : stock z X τ ⊆ pool 0 X := by
  intro p hp
  obtain ⟨h₀,_,h₂⟩ := pool_mem.mp (stock_sub hp)
  exact pool_mem.mpr ⟨h₀,h₀.pos,h₂⟩

lemma fair_add (P Q : Parts) (f : ℕ → ℕ) (A B : Parts) (g h : Parts → Parts → ℝ) (y X : ℕ) :
    residue y X (books P Q (fair P f A B (fun S U => g S U + h S U))) =
    residue y X (books P Q (fair P f A B g)) + residue y X (books P Q (fair P f A B h)) := by
  have hf : ∀ T, fair P f A B (fun S U => g S U + h S U) T =
      fair P f A B g T + fair P f A B h T := by
    intro T
    simp only [fair,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> simp
  have hg : ∀ w, books P Q (fair P f A B (fun S U => g S U + h S U)) w =
      books P Q (fair P f A B g) w + books P Q (fair P f A B h) w := by
    intro w
    simp only [books,hf,add_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro q _
    rw [←mul_add,←sum_add_distrib]
    congr 1
    exact sum_congr rfl fun _ _ => by split_ifs <;> simp
  simp only [residue,rowSum,hg,mul_add,add_mul,sum_add_distrib]
  ring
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
variable {X y z k : ℕ} {a b c τ ε : ℝ} {g : PairPrice}

def uniformFair (y z k : ℕ) (τ a b c : ℝ) (g : PairPrice) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ (f : ℕ → ℕ) (Q A B : Parts),
    Q ⊆ stock z X τ → (∀ q ∈ Q, 1/5 ≤ score X q ∧ score X q ≤ c) →
    A.card ≤ k → B.card ≤ k → usable (stock z X τ) f A B X a b c →
    |residue y X (books (stock z X τ) Q (fair (stock z X τ) f A B (g X)))| ≤ ε * total X

lemma Tensor.uniform (hg : Tensor k g) (hz : sfMod y ≤ z) (ht : 0 < τ)
    (hw : Band a b) (ha : a ≤ level) (hc : 0 ≤ c) :
    uniformFair y z k τ a b c g := by
  induction hg with
  | pure u v hu hv =>
    obtain ⟨C,hC,hu⟩ := hu
    obtain ⟨D,hD,hv⟩ := hv
    intro ε he
    filter_upwards [averaged hz hw ha hc ht (add_pos hC hD) he] with X hx
    intro f Q A B hQ hq hA hB h
    have hl : Supply (stock z X τ) Q (tapped (stock z X τ) f A (u X))
        (tapped (stock z X τ) f B (v X)) X (C+D) a b c := by
      have hu' : ∀ S, domain k X S → |u X S| ≤ C+D :=
        fun S hS => (hu X S hS).trans (le_add_of_nonneg_right hD.le)
      have hv' : ∀ S, domain k X S → |v X S| ≤ C+D :=
        fun S hS => (hv X S hS).trans (le_add_of_nonneg_left hC.le)
      refine ⟨hQ,hq,?_⟩
      rcases h with ⟨hl,hr⟩|⟨hl,hr⟩
      · exact .inl ⟨tapped_span hl (stock_zero _ _ _) hA hu',
          tapped_span hr (stock_zero _ _ _) hB hv'⟩
      exact .inr ⟨tapped_span hl (stock_zero _ _ _) hA hu',
        tapped_span hr (stock_zero _ _ _) hB hv'⟩
    have h' := hx _ _ _ hl
    rw [← books_deal hl.in_range.1 hl.in_range.2] at h'
    exact h'
  | add _ _ ih ig =>
    intro ε he
    filter_upwards [ih _ (half_pos he), ig _ (half_pos he)] with X hi hj
    intro f Q A B hQ hq hA hB h
    rw [fair_add]
    refine (abs_add_le _ _).trans ((add_le_add (hi f Q A B hQ hq hA hB h)
      (hj f Q A B hQ hq hA hB h)).trans ?_)
    rw [← add_mul,add_halves]
  | equal _ heq ih =>
    intro ε he
    filter_upwards [ih _ he] with X hi
    intro f Q A B hQ hq hA hB h
    rw [←fair_eq hA hB (stock_zero _ _ _) (heq X)]
    exact hi f Q A B hQ hq hA hB h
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
variable {P Q A B T : Parts} {f : ℕ → ℕ} {e : MeasureFn}

def collectKey (f : ℕ → ℕ) (L : List ℕ) (e : MeasureFn) (T : Parts) :=
  if key f T = L then e T else 0

lemma fair_union (hp : T ⊆ P) (hd : Disjoint A B) (f : ℕ → ℕ) (e : MeasureFn) :
    fair P f A B (fun S U => e (S ∪ U)) T =
      chooseCount (key f (A ∪ B)) (key f A) * collectKey f (key f (A ∪ B)) e T := by
  have h : fair P f A B (fun S U => e (S ∪ U)) T =
      deal (classLot P f (key f A) (e T)) (classLot P f (key f B) 1) T := by
    apply sum_congr rfl
    intro S _
    apply sum_congr rfl
    intro U _
    by_cases he : S ∪ U = T
    · simp only [he,ite_true,classLot,mul_one]
    simp [he]
  rw [h,price_eq hp hd,collectKey,mul_one]
  split
  · next he => rw [he]
  exact (mul_zero _).symm

lemma fair_bound (hd : Disjoint A B) (P Q : Parts) (y X : ℕ) (f : ℕ → ℕ) (e : MeasureFn) :
    |residue y X (books P Q (collectKey f (key f (A ∪ B)) e))| ≤
    |residue y X (books P Q (fair P f A B (fun S U => e (S ∪ U))))| := by
  let w := chooseCount (key f (A ∪ B)) (key f A)
  have hw : 1 ≤ w := count_one subset_union_left f
  have h : books P Q (fair P f A B (fun S U => e (S ∪ U))) =
      fun row => w * books P Q (collectKey f (key f (A ∪ B)) e) row := by
    funext row
    unfold books
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    rw [mul_left_comm w, mul_sum _ _ w]
    congr 1
    apply sum_congr rfl
    intro T hT
    rw [fair_union (mem_powerset.mp hT) hd]
    split
    · exact mul_assoc _ _ _
    simp
  rw [h,residue_mul,abs_mul,abs_of_pos (zero_lt_one.trans_le hw)]
  exact le_mul_of_one_le_left (abs_nonneg _) hw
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
variable {y z : ℕ} {τ c : ℝ} {L : List ℕ} {D : Finset (ℝ × ℝ)}
  {M : ℕ → Parts} {g : ℕ → ℕ → ℕ} {e : Side}

lemma collect_empty {X : ℕ} {P Q : Parts} {f : ℕ → ℕ}
    (h : ¬∃ T ⊆ P, key f T = L) (v : MeasureFn) :
    residue y X (books P Q (collectKey f L v)) = 0 := by
  have he : books P Q (collectKey f L v) = books P Q (fun _ => 0) := by
    apply books_agree
    intro T hT
    exact ite_eq_right fun g => h ⟨T,hT,g⟩
  rw [he]
  simp [residue,books,rowSum]

def separated (k : ℕ) (e : Side) :=
  Tensor k (fun X A B => e X (A ∪ B))

lemma separated.stable (hs : separated L.length e)
    (hz : sfMod y ≤ z) (hτ : 0 < τ) (hc : 0 ≤ c) (hD : fitsCost D)
    (h : ∀ᶠ X : ℕ in atTop, M X ⊆ stock z X τ ∧
      (∀ q ∈ M X, 1/5 ≤ score X q ∧ score X q ≤ c) ∧
      (∀ T ⊆ stock z X τ, key (g X) T = L → accessible (stock z X τ) (g X) T X D c)) :
    Stable y (fun X => books (stock z X τ) (M X) (collectKey (g X) L (e X))) := by
  apply stable_bound
  intro ε he
  have ha := (Filter.eventually_all_finset D).mpr fun d hd =>
    Tensor.uniform hs hz hτ (hD d hd).1 (hD d hd).2 hc ε he
  filter_upwards [h,ha,eventually_gt_atTop 0] with X hx hf hp
  by_cases hL : ∃ T ⊆ stock z X τ, key (g X) T = L
  · obtain ⟨T,hT,ht⟩ := hL
    obtain ⟨d,hd,A,B,hab,hunion,hu⟩ := hx.2.2 T hT ht
    have hc' : (A ∪ B).card = L.length := by rw [hunion,← ht,key_length]
    have hv := hf d hd (g X) (M X) A B hx.1 hx.2.1
      ((card_le_card subset_union_left).trans hc'.le)
      ((card_le_card subset_union_right).trans hc'.le) hu
    rw [← ht,← hunion]
    exact (fair_bound hab _ _ _ _ _ _).trans hv
  rw [collect_empty hL,abs_zero]
  exact (mul_pos he (total_pos hp)).le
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
variable {k X : ℕ} {u v : Side} {g : PairPrice} {w : ℕ → ℕ → ℝ} {S A : Parts}

def tame (w : ℕ → ℕ → ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ X p, p ∈ pool 0 X → |w X p| ≤ C

lemma domain.sub (h : domain k X A) (hs : S ⊆ A) : domain k X S :=
  ⟨(card_le_card hs).trans h.1,hs.trans h.2⟩

def shear (w : ℕ → ℕ → ℝ) (v : Side) (X : ℕ) (A : Parts) :=
  ∑ p ∈ A, w X p * v X (A.erase p)

lemma mild.shear (hv : mild k v) (hw : tame w) : mild k (shear w v) := by
  obtain ⟨C,hC,h⟩ := hv
  obtain ⟨D,hD,j⟩ := hw
  refine ⟨(k+1:ℝ)*(D*C),by positivity,?_⟩
  intro X A ha
  apply (abs_sum_le_sum_abs _ _).trans
  have he := Nat.cast_le (α:=ℝ) |>.mpr ha.1
  refine (sum_le_card_nsmul _ _ (D*C) ?_).trans ?_
  swap
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (he.trans (le_add_of_nonneg_right zero_le_one)) (mul_pos hD hC).le
  intro p hp
  rw [abs_mul]
  exact mul_le_mul (j X p (ha.2 hp)) (h X _ (ha.sub (erase_subset p A))) (abs_nonneg _) hD.le

def shearBoth (w : ℕ → ℕ → ℝ) (g : PairPrice) (X : ℕ) (A B : Parts) :=
  (∑ p ∈ A, w X p * g X (A.erase p) B) + (∑ p ∈ B, w X p * g X A (B.erase p))

lemma Tensor.shearBoth (hg : Tensor k g) (hw : tame w) : Tensor k (shearBoth w g) := by
  induction hg with
  | pure a b ha hb =>
    apply ((Tensor.pure _ _ (ha.shear hw) hb).add (Tensor.pure _ _ ha (hb.shear hw))).equal
    intro X A B _ _ _
    simp only [shear,Scope.shearBoth,sum_mul,mul_sum,mul_assoc]
    congr 1
    apply sum_congr rfl
    intro p _
    ring
  | add _ _ ih ig =>
    apply (ih.add ig).equal
    intro X A B _ _ _
    simp only [Scope.shearBoth,mul_add,sum_add_distrib]
    ring
  | equal _ h ih =>
    apply ih.equal
    intro X A B ha hb hd
    unfold Scope.shearBoth
    congr 1
    · refine sum_congr rfl fun p _ => ?_
      rw [h X _ _ (ha.sub (erase_subset p A)) hb (hd.mono_left (erase_subset p A))]
    refine sum_congr rfl fun p _ => ?_
    rw [h X _ _ ha (hb.sub (erase_subset p B)) (hd.mono_right (erase_subset p B))]

lemma separated.shear (hv : separated k v) (hw : tame w) : separated k (Scope.shear w v) := by
  apply (Tensor.shearBoth hv hw).equal
  intro X A B ha hb hd
  unfold Scope.shear shearBoth
  rw [sum_union hd]
  congr 1
  · refine sum_congr rfl fun p hp => ?_
    have hh := disjoint_left.mp hd hp
    have he : (A ∪ B).erase p = A.erase p ∪ B := by
      ext q
      by_cases h : q = p
      · simp [h,hh]
      simp [h]
    rw [he]
  refine sum_congr rfl fun p hp => ?_
  have hh := disjoint_right.mp hd hp
  have he : (A ∪ B).erase p = A ∪ B.erase p := by
    ext q
    by_cases h : q = p
    · simp [h,hh]
    simp [h]
  rw [he]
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
variable {k : ℕ} {f g : Side} {w : ℕ → ℕ → ℝ} {t : PairPrice}

lemma separated.fixed (k : ℕ) (v : ℝ) : separated k (fun _ _ => v) := Tensor.fixed k v

lemma separated.mul (h : separated k f) (h' : separated k g) :
    separated k (fun X T => f X T * g X T) := Tensor.mul h h'

lemma separated.add (h : separated k f) (h' : separated k g) :
    separated k (fun X T => f X T + g X T) := Tensor.add h h'

lemma separated.total (k : ℕ) (h : tame w) :
    separated k (fun X A => ∑ p ∈ A, w X p) := by
  apply Tensor.equal ((separated.fixed k 1).shear h)
  intro X A B _ _ _
  simp [Scope.shear]

lemma tame.fixed (v : ℝ) : tame (fun _ _ => v) :=
  ⟨|v|+1,by positivity,fun _ _ _ => le_add_of_nonneg_right zero_le_one⟩

lemma tame.score : tame score := by
  refine ⟨3,by norm_num,?_⟩
  intro X p hp
  obtain ⟨hq,_,hle⟩ := pool_mem.mp hp
  have hx : 1 < X := by
    by_contra! h
    have ht := hq.two_le
    interval_cases X <;> norm_num at hle <;> omega
  rw [abs_of_nonneg (score_nn X p),score_le hq.pos hx,show (3:ℝ) = ↑(3:ℕ) by norm_num,
    Real.rpow_natCast,←Nat.cast_pow,Nat.floor_natCast]
  exact hle

lemma tame.cut (h : tame w) (p : ℕ → ℕ → Prop) [∀ X q, Decidable (p X q)] :
    tame (fun X q => if p X q then w X q else 0) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun X q hq => ?_⟩
  dsimp only
  split
  · exact h X q hq
  rw [abs_zero]
  exact hC.le

lemma Tensor.restrict (h : Tensor k t) (p : ℕ → ℕ → Prop) [∀ X q, Decidable (p X q)] :
    Tensor k (fun X A B => t X (A.filter (p X)) (B.filter (p X))) := by
  induction h with
  | pure a b ha hb =>
    obtain ⟨C,hC,ha⟩ := ha
    obtain ⟨D,hD,hb⟩ := hb
    exact Tensor.pure (fun X A => a X (A.filter (p X))) (fun X B => b X (B.filter (p X)))
      ⟨C,hC,fun X A hA => ha X _ (hA.sub (filter_subset _ _))⟩
      ⟨D,hD,fun X B hB => hb X _ (hB.sub (filter_subset _ _))⟩
  | add _ _ ih ig => exact ih.add ig
  | equal _ hh ih =>
    apply ih.equal
    intro X A B ha hb hd
    exact hh X _ _ (ha.sub (filter_subset _ _)) (hb.sub (filter_subset _ _))
      (hd.mono (filter_subset _ _) (filter_subset _ _))

lemma separated.restrict (h : separated k f) (p : ℕ → ℕ → Prop) [∀ X q, Decidable (p X q)] :
    separated k (fun X T => f X (T.filter (p X))) := by
  apply (Tensor.restrict h p).equal
  intro X A B _ _ _
  simp only [filter_union]

lemma separated.empty (k : ℕ) : separated k (fun _ T => if T = ∅ then 1 else 0) := by
  let a : Side := fun _ A => if A = ∅ then 1 else 0
  have h : mild k a := by
    refine ⟨1,zero_lt_one,fun X A _ => ?_⟩
    unfold a
    split <;> norm_num
  apply (Tensor.pure _ _ h h).equal
  intro X A B _ _ _
  simp only [a,union_eq_empty]
  by_cases hA : A = ∅ <;> by_cases hB : B = ∅ <;> simp [hA,hB]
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
variable {k : ℕ} {w : ℕ → ℕ → ℝ}

lemma separated.prod (k : ℕ) (h : tame w) :
    separated k (fun X T => mon (w X) T) := by
  obtain ⟨C,hC,hw⟩ := h
  have h : mild k (fun X T => mon (w X) T) := by
    refine ⟨(C+1)^k,by positivity,fun X T ht => ?_⟩
    simp only [mon,abs_prod]
    calc
      _ ≤ ∏ _p ∈ T, (C+1) := by
        exact prod_le_prod₀ (fun p _ => abs_nonneg _)
          (fun p hp => (hw X p (ht.2 hp)).trans (le_add_of_nonneg_right zero_le_one))
      _ ≤ _ := by
        rw [prod_const]
        exact pow_le_pow_right₀ (le_add_of_nonneg_left hC.le) ht.1
  apply (Tensor.pure _ _ h h).equal
  intro X A B _ _ hd
  exact (prod_union hd).symm

lemma separated.powder (k : ℕ) (u : UnitLen) (j r : ℕ) :
    separated k (fun X T => diff u j X r T) := by
  induction r with
  | zero =>
    apply Tensor.equal (separated.empty k)
    intro X A B _ _ _
    exact (diff_zero _ _ _ _).symm
  | succ r ih =>
    have ht := (tame.fixed 1).cut (fun X p => score X p < grain u j)
    have hs := separated.total k tame.score
    apply Tensor.equal ((separated.fixed k (1/grain u j)).mul ((hs.mul ih).add (ih.shear ht)))
    intro X A B _ _ _
    simp only [Scope.shear,ite_mul,one_mul,zero_mul,diff_step,size]

lemma separated.dustRate (k : ℕ) (u : UnitLen) (j r : ℕ) :
    separated k (fun X T => mon (score X) (low X (grain u j) T) *
        diff u j X r (low X (grain u j) T)) :=
  ((separated.prod k tame.score).mul (separated.powder k u j r)).restrict
    (fun X p => score X p < grain u j)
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
variable {X : ℕ} {U T : Parts}

def noteMass (X : ℕ) (w : ℕ → ℝ) (T : Parts) := ∑ p ∈ T, score X p * w p

def accent (X : ℕ) (w : ℕ → ℝ) (f : MeasureFn) (T : Parts) :=
  noteMass X w T * f T + ∑ p ∈ T, f (T.erase p) * w p

lemma accent_eval (X : ℕ) (U : Parts) (w : ℕ → ℝ) (f : MeasureFn) :
    (∑ T ∈ U.powerset, mon (score X) T * accent X w f T) =
      noteMass X w U * ∑ T ∈ U.powerset, mon (score X) T * f T := by
  have hu : short X (size X U) U = U.powerset := by
    exact filter_true_of_mem (fun _ ht => Profile.size_le (mem_powerset.mp ht))
  have hh := inc_with X (score X) (size X U) U f w
  rw [hu] at hh
  simp only [accent,mul_add,sum_add_distrib]
  rw [hh,←sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro T hT
  have hs := mem_powerset.mp hT
  have he : ((U \ T).filter fun p => score X p ≤ size X U - size X T) = U \ T := by
    apply filter_true_of_mem
    intro p hp
    have hm := mem_sdiff.mp hp
    have hi := Profile.size_le (X := X) (insert_subset hm.1 hs)
    rw [size, sum_insert hm.2] at hi
    exact le_sub_iff_add_le.mpr hi
  have hi : noteMass X w U = noteMass X w (U \ T) + noteMass X w T :=
    (sum_sdiff hs).symm
  rw [hi,Profile.term,he]
  unfold noteMass
  ring

def sound (c : ℝ) (X p : ℕ) : ℝ := if score X p < c then 1 else 0

lemma sound_eq (X : ℕ) (c : ℝ) (T : Parts) :
    noteMass X (sound c X) T = size X (low X c T) := by
  simp only [noteMass,sound,size,low,sum_filter,mul_ite,mul_one,mul_zero]

def tuned (u : UnitLen) (j X : ℕ) (c : ℝ) (r : ℕ) :=
  fun T => (1/grain u j) * accent X (sound c X) (diff u j X r) T

lemma tuned_eval (u : UnitLen) (j X : ℕ) (c : ℝ) (r : ℕ) (U : Parts)
    (h : ∀ p ∈ U, score X p < grain u j) :
    (∑ T ∈ U.powerset, mon (score X) T * tuned u j X c r T) =
      (size X (low X c U) / grain u j) * (size X U / grain u j)^r := by
  have he : (∑ T ∈ U.powerset, mon (score X) T * tuned u j X c r T) =
      1/grain u j * ∑ T ∈ U.powerset, mon (score X) T *
        accent X (sound c X) (diff u j X r) T := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he,accent_eval,sound_eq,powder_sum u j X r U h]
  ring

lemma accent_price (k : ℕ) (c : ℝ) (u : UnitLen) (j r : ℕ) :
    separated k (fun X T => tuned u j X c r T) := by
  have hw : tame (sound c) := (tame.fixed 1).cut (fun X p => score X p < c)
  have hm := separated.total k (tame.score.cut (fun X p => score X p < c))
  have hd := separated.powder k u j r
  apply Tensor.equal ((separated.fixed k (1/grain u j)).mul ((hm.mul hd).add (hd.shear hw)))
  intro X A B _ _ _
  simp only [tuned,accent,sound,noteMass,shear,mul_ite,mul_one,mul_zero,ite_mul,one_mul,zero_mul]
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
variable {u : UnitLen} {X j r : ℕ} {c : ℝ} {B : Parts}

lemma tuned_nn (hj : 0 < j) (u : UnitLen) (X : ℕ) (c : ℝ) (r : ℕ) (B : Parts) :
    0 ≤ tuned u j X c r B := by
  rw [tuned,accent,sound_eq]
  refine mul_nonneg (div_nonneg zero_le_one (grain_pos u hj).le)
    (add_nonneg (mul_nonneg (size_nn _ _) (diff_nn _ _ _ _ _)) ?_)
  exact sum_nonneg fun p _ => mul_nonneg (diff_nn _ _ _ _ _)
    (ite_nonneg zero_le_one le_rfl)

lemma tuned_upper (hj : 0 < j) (hc : c ≤ grain u j) (r X : ℕ) (B : Parts) :
    tuned u j X c r B ≤ diff u j X (r+1) B := by
  rw [tuned,accent,sound_eq,diff_step]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg zero_le_one (grain_pos u hj).le)
  apply add_le_add (mul_le_mul_of_nonneg_right (Profile.size_le (filter_subset _ _))
    (diff_nn _ _ _ _ _))
  apply sum_le_sum
  intro p _
  unfold sound
  by_cases hp : score X p < c
  · simp [hp,hp.trans_le hc]
  rw [ite_eq_right hp,mul_zero]
  exact ite_nonneg (diff_nn _ _ _ _ _) le_rfl

lemma tuned_zero (h : ∀ p ∈ B, c ≤ score X p) (u : UnitLen) (j r : ℕ) :
    tuned u j X c r B = 0 := by
  have hh : ∀ p ∈ B, sound c X p = 0 := fun p hp => ite_eq_right (not_lt.mpr (h p hp))
  unfold tuned accent noteMass
  rw [sum_eq_zero (fun p hp => by rw [hh p hp,mul_zero]),
    sum_eq_zero (fun p hp => by rw [hh p hp,mul_zero])]
  ring

lemma tuned_alone (h : ∀ p ∈ B, score X p < c) (hc : c ≤ grain u j) (r : ℕ) :
    tuned u j X c r B = diff u j X (r+1) B := by
  have hh : ∀ p ∈ B, sound c X p = 1 := fun p hp => ite_eq_left (h p hp)
  rw [tuned,accent,diff_step]
  congr 1
  have he : noteMass X (sound c X) B = size X B := by
    exact sum_congr rfl fun p hp => by rw [hh p hp,mul_one]
  rw [he]
  congr 1
  exact sum_congr rfl fun p hp => by rw [hh p hp,mul_one,ite_eq_left ((h p hp).trans_le hc)]

lemma tuned_large (hj : 0 < j) (hc : c ≤ grain u j) (hB : r+1 < B.card) :
    tuned u j X c r B = 0 :=
  le_antisymm ((tuned_upper hj hc r X B).trans_eq (diff_large u j X _ B hB))
    (tuned_nn hj _ _ _ _ _)

lemma tuned_witness (h : tuned u j X c r B ≠ 0) : ∃ p ∈ B, score X p < c := by
  by_contra! hn
  exact h (tuned_zero hn _ _ _)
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
def blend (u : UnitLen) (j X : ℕ) (c : ℝ) (r : ℕ) (a b : ℝ) (B : Parts) :=
  a * (diff u j X (r+1) B - tuned u j X c r B) + b * tuned u j X c r B

def duet (u : UnitLen) (j X : ℕ) (c : ℝ) (n : ℕ) (a b : Menu) (A B : Parts) :=
  mon (score X) B *
    (a 0 A * diff u j X 0 B + ∑ r ∈ range n, blend u j X c r (a (r+1) A) (b (r+1) A) B)

def chordPrice (n : ℕ) (a b : Menu) (A : Parts) (z w : ℝ) :=
  a 0 A + ∑ r ∈ range n, (a (r+1) A * (z-w) + b (r+1) A * w) * z^r

def together (u : UnitLen) (j X : ℕ) (c : ℝ) (n : ℕ) (a b : Menu) (T : Parts) :=
  duet u j X c n a b (tall X (grain u j) T) (low X (grain u j) T)

def request (U : Parts) (n : ℕ) (a b : Menu) (z w : ℝ) :=
  ∑ A ∈ U.powerset, chordPrice n a b A z w

variable {X j n r : ℕ} {u : UnitLen} {c : ℝ} {A B : Parts}

lemma blend_eval (h : ∀ p ∈ B, score X p < grain u j) (c a b : ℝ) (r : ℕ) :
    (∑ T ∈ B.powerset, mon (score X) T * blend u j X c r a b T) =
    (a * (size X B / grain u j - size X (low X c B) / grain u j) +
      b * (size X (low X c B) / grain u j)) * (size X B / grain u j)^r := by
  have he (T : Parts) : mon (score X) T * blend u j X c r a b T =
      a * (mon (score X) T * diff u j X (r+1) T) +
      (b-a) * (mon (score X) T * tuned u j X c r T) := by
    unfold blend
    ring
  simp only [he,sum_add_distrib,← mul_sum,powder_sum u j X _ B h,tuned_eval u j X c r B h,pow_succ]
  ring

lemma duet_eval (h : ∀ p ∈ B, score X p < grain u j) (c : ℝ) (n : ℕ) (a b : Menu) (A : Parts) :
    (∑ T ∈ B.powerset, duet u j X c n a b A T) =
    chordPrice n a b A (size X B / grain u j) (size X (low X c B) / grain u j) := by
  simp only [duet,mul_add,sum_add_distrib,mul_sum,chordPrice]
  congr 1
  · have hh := congrArg (fun x => a 0 A * x) (powder_sum u j X 0 B h)
    simp only [mul_sum,pow_zero,mul_one] at hh
    apply Eq.trans _ hh
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [sum_comm]
  exact sum_congr rfl fun r _ => blend_eval h _ _ _ _

lemma together_eval (u : UnitLen) (j X : ℕ) (c : ℝ) (n : ℕ) (a b : Menu) (T : Parts) :
    (∑ S ∈ T.powerset, together u j X c n a b S) =
      request (tall X (grain u j) T) n a b
        (size X (low X (grain u j) T) / grain u j)
        (size X (low X c (low X (grain u j) T)) / grain u j) := by
  unfold together request
  rw [split_sum]
  exact sum_congr rfl fun A _ => duet_eval (fun p hp => (low_iff.mp hp).2) c n a b A
end Scope
end Rosser

end Lift
end Profile

end Conjectures.QuadraticPrimes.MarkedCofactor

end
