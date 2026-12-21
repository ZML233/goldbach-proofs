import Mathlib

import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.TriangleLogSaving.By17

/- Use the twisted sum estimate from GrhProgressionError and the prime
   population estimate from TriangleLogSaving.By17. We first give the
   finite random sampling argument, then derive its row estimates. -/

namespace LegWindow
noncomputable section
open Filter Finset
open scoped Classical Topology
open ArithmeticFunction GoldbachSmoothing

/- A stopped expansion isolates the small sets of coordinates. The remaining
   terms have many centered factors. A singleton point in their moment
   expansion forces cancellation independently at each such coordinate. -/
section
variable {α Ω ι : Type} [Fintype Ω]

def av (f : Ω → ℝ) := (∑ x, f x)/(Fintype.card Ω)
def pr (E : Ω → Prop) := av fun x => if E x then 1 else 0

lemma av_c [Nonempty Ω] (r : ℝ) : av (fun _ : Ω => r) = r := by
  have hn := Fintype.card_pos (α := Ω)
  simp only [av,sum_const,card_univ,nsmul_eq_mul]
  field_simp

lemma av_le {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (by positivity)

lemma av_bdd [Nonempty Ω] {f : Ω → ℝ} {a : ℝ} (h : ∀ x, |f x| ≤ a) : |av f| ≤ a := by
  have ht := av_le (g := fun _ => a) h
  rw [av_c] at ht
  rw [av,abs_div,abs_of_nonneg (Nat.cast_nonneg (Fintype.card Ω) : (0:ℝ) ≤ _)]
  exact (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans ht

lemma av_sub (f g : Ω → ℝ) : av (fun x => f x - g x) = av f - av g := by
  simp only [av,sum_sub_distrib,sub_div]

lemma av_mul (a : ℝ) (f : Ω → ℝ) : av (fun x => a * f x) = a * av f := by
  simp only [av,← mul_sum,mul_div_assoc]

lemma av_sum (S : Finset ι) (f : Ω → ι → ℝ) :
    av (fun x => ∑ i ∈ S, f x i) = ∑ i ∈ S, av (fun x => f x i) := by
  unfold av
  rw [sum_comm,sum_div]

lemma av_prod [Fintype ι] [DecidableEq ι] (f : ι → Ω → ℝ) :
    av (fun x : ι → Ω => ∏ i, f i (x i)) = ∏ i, av (f i) := by
  unfold av
  rw [← Fintype.prod_sum f,Fintype.card_fun,prod_div_distrib,prod_const,card_univ,Nat.cast_pow]

lemma pr_card (E : Ω → Prop) :
    pr E = (((univ.filter E).card:ℝ)/Fintype.card Ω) := by
  simp only [pr,av,sum_boole]

set_option maxHeartbeats 1600000 in
lemma pr_union (E : Ω → Prop) (S : Finset ι) (F : ι → Ω → Prop) {a : ℝ}
    (hc : ∀ x, E x → ∃ i ∈ S, F i x) (hb : ∀ i ∈ S, pr (F i) ≤ a) :
    pr E ≤ S.card*a := by
  calc
    _ ≤ av (fun x => ∑ i ∈ S, if F i x then (1:ℝ) else 0) := by
      apply av_le
      intro x
      split
      next he =>
        obtain ⟨i,hi,hf⟩ := hc x he
        exact le_trans (le_of_eq (ite_eq_left hf).symm)
          (single_le_sum (f := fun i => if F i x then (1:ℝ) else 0)
            (fun _ _ => by split <;> simp) hi)
      next => exact sum_nonneg fun _ _ => by split <;> simp
    _ ≤ _ := by
      rw [av_sum]
      exact (sum_le_card_nsmul _ _ a hb).trans_eq (by rw [nsmul_eq_mul])

lemma pr_moment {m : ℕ} (hm : Even m) (f : Ω → ℝ) {a : ℝ} (ha : 0 < a) :
    pr (fun x => a < |f x|) ≤ av (fun x => f x ^ m) / a^m := by
  rw [le_div_iff₀ (pow_pos ha _),mul_comm,pr,← av_mul]
  apply av_le
  intro x
  split
  next h => rw [mul_one,← hm.pow_abs (f x)]; exact pow_le_pow_left₀ ha.le h.le _
  next => rw [mul_zero]; exact hm.pow_nonneg _
end

section
variable {α Ω : Type} [Fintype Ω]
variable {m : ℕ} {δ : ℝ}

structure RandomRow (g : α → Ω → ℝ) (m : ℕ) (δ : ℝ) : Prop where
  dp : 0 ≤ δ
  ds : δ ≤ 1
  binary : ∀ p x, g p x = 0 ∨ g p x = 4
  near : ∀ S : Finset α, S.card ≤ m →
    |av (fun x => ∏ p ∈ S, g p x) - 1| ≤ δ

variable {g : α → Ω → ℝ}

lemma collapse (h : RandomRow g m δ) (p : α) (x : Ω) (S : Finset α) (hp : p ∈ S) :
    g p x * ∏ q ∈ S, g q x = 4 * ∏ q ∈ S, g q x := by
  rcases h.binary p x with e|e
  · rw [prod_eq_zero hp e,mul_zero,mul_zero]
  · rw [e]

variable [DecidableEq α]

lemma repeated {ι : Type} (h : RandomRow g m δ) (f : ι → α)
    (T : Finset ι) (x : Ω) :
    ∏ i ∈ T, g (f i) x = 4^(T.card-(T.image f).card)*∏ p ∈ T.image f, g p x := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,image_insert,ih]
    by_cases he : f i ∈ T.image f
    · rw [insert_eq_of_mem he,Nat.succ_sub (card_image_le),pow_succ]
      rw [mul_left_comm,collapse h _ _ _ he,mul_assoc]
    · rw [card_insert_of_notMem he,prod_insert he,Nat.add_sub_add_right,mul_left_comm]

lemma raw_row (h : RandomRow g m δ) (f : Fin m → α) :
    |av (fun x => ∏ i, g (f i) x)| ≤ 4^(m-(univ.image f).card)*(1+δ) := by
  have hs := h.near (univ.image f) (by simpa using (card_image_le (s:=univ) (f:=f)))
  simp_rw [repeated h f univ,card_univ,Fintype.card_fin]
  rw [av_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 4^(m-(univ.image f).card))]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr (by
    obtain ⟨_,_⟩ := abs_le.mp hs
    constructor <;> linarith)) (by positivity)
end

def single {α : Type} {m : ℕ} (f : Fin m → α) := ∃ i, ∀ j, f j = f i → j = i

section
variable {α Ω : Type} [Fintype Ω] {m : ℕ} {δ : ℝ} {g : α → Ω → ℝ}

lemma centered_triv [Nonempty Ω] (h : RandomRow g m δ) (f : Fin m → α) :
    |av (fun x => ∏ i, (g (f i) x-1))| ≤ 16^m := by
  apply av_bdd
  intro x
  rw [Finset.abs_prod]
  refine le_trans (b := ∏ _ : Fin m, (16:ℝ))
    (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => ?_)) (by simp)
  rcases h.binary (f i) x with e|e <;> rw [e] <;> norm_num

variable [DecidableEq α]

set_option maxHeartbeats 1600000 in
lemma single_avg (h : RandomRow g m δ) (f : Fin m → α) (i : Fin m)
    (hi : ∀ j, f j = f i → j = i) {T : Finset (Fin m)} (ht : i ∉ T) :
    |av (fun x => (g (f i) x - 1)*∏ j ∈ T, g (f j) x)| ≤ 4^m*(2*δ) := by
  let S := T.image f
  have hx : f i ∉ S := by
    intro he
    obtain ⟨j,hj,he⟩ := mem_image.mp he
    exact ht ((hi j he) ▸ hj)
  have ht' : T.card < m := by
    simpa using card_lt_card (show T ⊂ univ from
      ⟨subset_univ _,fun e => ht (e (mem_univ _))⟩)
  have hc : S.card < m := card_image_le.trans_lt ht'
  have h1 := h.near S hc.le
  have h2 := h.near (insert (f i) S) (by rw [card_insert_of_notMem hx]; omega)
  have he (x : Ω) : (g (f i) x-1)*∏ j ∈ T, g (f j) x =
      4^(T.card-S.card)*((∏ p ∈ insert (f i) S, g p x) - ∏ p ∈ S, g p x) := by
    rw [repeated h f T,prod_insert hx]
    unfold S
    ring
  simp_rw [he]
  rw [av_mul,av_sub,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 4^(T.card-S.card))]
  apply mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) _ (abs_nonneg _) (by positivity)
  refine (abs_sub_le _ 1 _).trans ?_
  rw [abs_sub_comm 1,two_mul]
  exact add_le_add h2 h1

set_option maxHeartbeats 1600000 in
lemma centered_single (h : RandomRow g m δ) (f : Fin m → α) (hf : single f) :
    |av (fun x => ∏ i, (g (f i) x-1))| ≤ 16^m*δ := by
  obtain ⟨i,hi⟩ := hf
  let S := univ.erase i
  have he (x : Ω) : ∏ j, (g (f j) x - 1) =
      ∑ T ∈ S.powerset, (-1)^T.card * ((g (f i) x-1)*∏ j ∈ S \ T, g (f j) x) := by
    rw [← mul_prod_erase _ _ (mem_univ i),prod_sub (fun j => g (f j) x)
      (fun _ => (1:ℝ)) S,mul_sum]
    exact sum_congr rfl (fun T _ => by rw [prod_const_one]; ring)
  have hn := h.dp
  simp_rw [he]
  rw [av_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (4^m*(2*δ))
    (fun T _ => ?_)).trans ?_)
  · rw [av_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact single_avg h f i hi (fun he => (notMem_erase _ _) (mem_sdiff.mp he).1)
  · have hm : 1 ≤ m := Nat.zero_lt_of_lt i.isLt
    have hs : S.card ≤ m := by simpa using card_le_univ S
    rw [nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
    calc
      _ ≤ 2^m*(4^m*(2^m*δ)) := by
        have h2 : (2:ℝ) ≤ 2^m := le_self_pow₀ (by norm_num) (by omega : m ≠ 0)
        gcongr; norm_num
      _ = _ := by rw [← mul_assoc,← mul_assoc,← mul_pow,← mul_pow]; norm_num

lemma many (f : Fin m → α) (h : ¬single f) : 2*(univ.image f).card ≤ m := by
  have hc := sum_fiberwise_of_maps_to (s := univ) (g := f) (t := univ.image f)
    (fun i hi => mem_image_of_mem _ hi) (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin] at hc
  calc
    _ = ∑ _ ∈ univ.image f, (2:ℕ) := by simp [mul_comm]
    _ ≤ _ := (sum_le_sum (fun a ha => ?_)).trans_eq hc
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  have he : ∃ j, f j = f i ∧ j ≠ i := by
    by_contra! hn
    exact h ⟨i,hn⟩
  obtain ⟨j,hj,hne⟩ := he
  exact one_lt_card.mpr ⟨j,by simp [hj],i,by simp,hne⟩
end

section
variable {α : Type} [Fintype α] [DecidableEq α] {X : ℝ} {m : ℕ}

def supp (f : Fin m → α) := univ.image f
omit [Fintype α] in
lemma supp_le (f : Fin m → α) : (supp f).card ≤ m := by
  simpa [supp] using (card_image_le (s:=univ) (f:=f))

lemma tuples (U : Finset α) :
    (univ.filter (fun f : Fin m → α => supp f = U)).card ≤ U.card^m := by
  let S := univ.filter (fun f : Fin m → α => supp f = U)
  let toU : S → (Fin m → U) := fun f i => ⟨f.val i,by
    have e := (mem_filter.mp f.property).2
    rw [← e]
    exact mem_image_of_mem _ (mem_univ _)⟩
  have hi : Function.Injective toU := by
    intro f g h
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,S] using
    Fintype.card_le_of_injective toU hi

set_option maxHeartbeats 1600000 in
lemma support_cost (m : ℕ) (hx : 0 < X) (hc : (Fintype.card α:ℝ) ≤ X) :
    (∑ f : Fin m → α, 1/X^(supp f).card) ≤ (m+1:ℝ)*m^m := by
  let w := fun f : Fin m → α => 1/X^(supp f).card
  let D := fun f : Fin m → α => (supp f).card
  have hz : ∀ f ∈ (univ : Finset (Fin m → α)), D f ∈ range (m+1) :=
    fun f _ => mem_range.mpr (Nat.lt_succ_of_le (supp_le f))
  change ∑ f, w f ≤ _
  rw [← sum_fiberwise_of_maps_to hz w]
  refine (sum_le_card_nsmul _ _ ((m:ℝ)^m) (fun d hd => ?_)).trans_eq
    (by simp [nsmul_eq_mul])
  let S := univ.filter (fun f : Fin m → α => D f = d)
  have hm : d ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hd)
  have he : ∀ f ∈ S, supp f ∈ (univ : Finset α).powersetCard d :=
    fun f hf => mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hf).2⟩
  have hs : (S.card:ℝ) ≤ X^d*(m:ℝ)^m := by
    have h1 : S.card ≤ (univ : Finset α).card^d*m^m := by
      calc
        _ = ∑ f ∈ S, (1:ℕ) := by simp
        _ = _ := (sum_fiberwise_of_maps_to he (fun _ => (1:ℕ))).symm
        _ ≤ ((univ : Finset α).powersetCard d).card*m^m := by
          refine (sum_le_card_nsmul _ _ (m^m) (fun U hu => ?_)).trans_eq (by simp)
          simp only [sum_const,nsmul_eq_mul,mul_one]
          have ht := card_le_card (filter_subset_filter (fun f : Fin m → α => supp f = U)
            (subset_univ S))
          refine ht.trans ((tuples U).trans ?_)
          rw [(mem_powersetCard.mp hu).2]
          exact Nat.pow_le_pow_left hm _
        _ ≤ _ := by rw [card_powersetCard]; exact Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)
    rw [card_univ] at h1
    exact (show (S.card:ℝ) ≤ (Fintype.card α:ℝ)^d*(m:ℝ)^m by exact_mod_cast h1).trans (by gcongr)
  have hs' : ∑ f ∈ S, w f = S.card*(1/X^d) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl (fun f hf => by
      change (1:ℝ)/X^(D f) = _
      rw [(mem_filter.mp hf).2])
  rw [hs']
  exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq (by field_simp)
end

section
variable {α Ω ι : Type} [Fintype Ω] [Nonempty Ω] [Fintype ι] [DecidableEq ι]
variable {m : ℕ} {δ : ℝ}

def cut (S T : Finset ι) (z : ι → ℝ) :=
  (∏ i ∈ S, (z i - 1)) * ∏ i ∈ T, z i

lemma separate (S T : Finset ι) (hd : Disjoint S T) (a b : ι → ℝ) :
    (∏ i, if i ∈ S then a i else if i ∈ T then b i else 1) =
      (∏ i ∈ S, a i) * ∏ i ∈ T, b i := by
  have h1 : univ.filter (fun i => i ∈ S) = S := by ext; simp
  have h2 : (univ.filter (fun i => i ∉ S)).filter (fun i => i ∈ T) = T := by
    ext i
    simp
    exact fun e => fun h => disjoint_left.mp hd h e
  rw [prod_ite,h1,← prod_filter,h2]

variable [DecidableEq α] {g : ι → α → Ω → ℝ}
def term (S T : Finset ι) (g : ι → α → Ω → ℝ) (p : α) (r : ι → Ω) :=
  cut S T (fun i => g i p (r i))

omit [DecidableEq α] in
set_option maxHeartbeats 1600000 in
lemma term_avg (S T : Finset ι) (hd : Disjoint S T) (f : Fin m → α) :
    av (fun r => ∏ j, term S T g (f j) r) =
      (∏ i ∈ S, av (fun r => ∏ j, (g i (f j) r-1))) *
        ∏ i ∈ T, av (fun r => ∏ j, g i (f j) r) := by
  let w := fun i (r : Ω) => if i ∈ S then ∏ j, (g i (f j) r - 1)
    else if i ∈ T then ∏ j, g i (f j) r else 1
  have e (r : ι → Ω) : (∏ j, term S T g (f j) r) = ∏ i, w i (r i) := by
    unfold term cut w
    rw [separate S T hd,prod_mul_distrib,prod_comm (t := S),prod_comm (t := T)]
  have e' (i : ι) : av (w i) = if i ∈ S then av (fun r => ∏ j, (g i (f j) r-1))
      else if i ∈ T then av (fun r => ∏ j, g i (f j) r) else 1 := by
    by_cases hs : i ∈ S
    · simp [w,hs]
    by_cases ht : i ∈ T <;> simp [w,hs,ht,av_c]
  simp_rw [e]
  rw [av_prod]
  simp_rw [e']
  exact separate S T hd _ _

lemma moment_row (h : ∀ i, RandomRow (g i) m δ)
    (S T : Finset ι) (hd : Disjoint S T) (f : Fin m → α)
    (c : ℝ) (hc : ∀ i, |av (fun r => ∏ j, (g i (f j) r-1))| ≤ 16^m*c) :
    |av (fun r => ∏ j, term S T g (f j) r)| ≤
      (16^m*c)^S.card * ((4:ℝ)^(m-(supp f).card)*(1+δ))^T.card := by
  rw [term_avg S T hd f,abs_mul,Finset.abs_prod,Finset.abs_prod,
    ← prod_const (s := S),← prod_const (s := T)]
  apply mul_le_mul _ _ (prod_nonneg (fun _ _ => abs_nonneg _))
  · by_cases hs : S.Nonempty
    · obtain ⟨i,_⟩ := hs
      exact prod_nonneg fun _ _ => (abs_nonneg _).trans (hc i)
    · rw [not_nonempty_iff_eq_empty.mp hs,prod_empty]; norm_num
  · exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hc i)
  · exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => raw_row (h i) f)

set_option maxHeartbeats 1600000 in
lemma row_control (h : ∀ i, RandomRow (g i) m δ)
    (S T : Finset ι) (hd : Disjoint S T) (hs : S.card ≤ 24)
    (f : Fin m → α) (c : ℝ) (hc : ∀ i, |av (fun r => ∏ j, (g i (f j) r-1))| ≤ 16^m*c)
    (hc0 : 0 ≤ c) (hδ : 0 ≤ δ) (ht : T.card * δ ≤ 1) :
    |av (fun r => ∏ j, term S T g (f j) r)| ≤
      Real.exp 1 * ((16:ℝ)^24)^m * (((4:ℝ)^T.card)^(m-(supp f).card) * c^S.card) := by
  have he : (1+δ)^T.card ≤ Real.exp 1 := by
    have hx := pow_le_pow_left₀ (by positivity : 0 ≤ 1+δ)
      (by linarith [Real.add_one_le_exp δ] : 1+δ ≤ Real.exp δ) T.card
    rw [← Real.exp_nat_mul] at hx
    exact hx.trans (Real.exp_le_exp.mpr ht)
  refine (moment_row h S T hd f c hc).trans ?_
  rw [mul_pow,mul_pow (4^_),← pow_mul (4:ℝ),mul_comm _ T.card,pow_mul]
  have h16 : ((16:ℝ)^m)^S.card ≤ ((16:ℝ)^24)^m := by
    rw [← pow_mul,← pow_mul,mul_comm m]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right m hs)
  exact (mul_le_mul (mul_le_mul_of_nonneg_right h16 (by positivity))
    (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity) (by positivity)).trans_eq
      (by ring)
end

section
variable {α Ω ι : Type} [Fintype Ω] [Nonempty Ω] [Fintype ι] [DecidableEq ι]
variable [DecidableEq α] {g : ι → α → Ω → ℝ}
variable {m : ℕ} {δ X W M : ℝ} {a : α → ℝ} {S T : Finset ι}

lemma scaled {b c : ℝ} {d s : ℕ} (hd : d ≤ m) (hx : 0 < X) (cw : 0 ≤ W)
    (he : (b/X)^(m-d)*c^s ≤ M) :
    (W/X)^m * (Real.exp 1 * ((16:ℝ)^24)^m * (b^(m-d)*c^s)) ≤
      (Real.exp 1*(16^24*W)^m*M)*(1/X^d) := by
  have h' := mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ Real.exp 1*(16^24*W)^m*(1/X^d))
  refine le_trans (le_of_eq ?_) (h'.trans_eq (by ring))
  rw [div_pow,div_pow,show X^m = X^d * X^(m-d) by rw [← pow_add,Nat.add_sub_of_le hd]]
  ring

set_option maxHeartbeats 1600000 in
lemma weighted (h : ∀ i, RandomRow (g i) m δ)
    (hd : Disjoint S T) (hs : S.card ≤ 24) (ht : T.card * δ ≤ 1)
    (hx : 0 < X) (hw : 0 ≤ W) (ha : ∀ p, |a p| ≤ W/X)
    (hδ : 0 ≤ δ) (h1 : δ^S.card ≤ M)
    (h2 : (4^T.card/X)^(m/2) ≤ M) (h3 : 4^T.card/X ≤ 1) (f : Fin m → α) :
    |av (fun r => ∏ j, (a (f j)*term S T g (f j) r))| ≤
     (Real.exp 1*(16^24*W)^m*M)*(1/X^(supp f).card) := by
  have hu : |∏ j, a (f j)| ≤ (W/X)^m := by
    rw [Finset.abs_prod]
    refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => ha (f i))).trans_eq ?_
    simp [div_pow]
  simp_rw [prod_mul_distrib]
  rw [av_mul,abs_mul]
  by_cases hf : single f
  · have hb := row_control h S T hd hs f δ (fun i => centered_single (h i) f hf) hδ hδ ht
    refine (mul_le_mul hu hb (abs_nonneg _) (by positivity)).trans
      (scaled (supp_le f) hx hw ?_)
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) h3)).trans h1
  · have hb := row_control h S T hd hs f 1 (fun i => by simpa using centered_triv (h i) f)
      zero_le_one hδ ht
    refine (mul_le_mul hu hb (abs_nonneg _) (by positivity)).trans
      (scaled (supp_le f) hx hw ?_)
    rw [one_pow,mul_one]
    have hm : 2*(supp f).card ≤ m := many f hf
    exact (pow_le_pow_of_le_one (by positivity) h3 (show m/2 ≤ m-(supp f).card by omega)).trans h2

variable [Fintype α]
def part (a : α → ℝ) (S T : Finset ι) (g : ι → α → Ω → ℝ) (r : ι → Ω) :=
  ∑ p, a p*term S T g p r

def pref (m : ℕ) (W : ℝ) :=
  Real.exp 1 * (16^24*W)^m * (((m:ℝ)+1)*m^m)

set_option maxHeartbeats 1600000 in
lemma concentration (h : ∀ i, RandomRow (g i) m δ)
    (hd : Disjoint S T) (hs : S.card ≤ 24) (ht : T.card * δ ≤ 1)
    (hx : 0 < X) (hw : 0 ≤ W) (ha : ∀ p, |a p| ≤ W/X)
    (hδ : 0 ≤ δ) (h1 : δ^S.card ≤ M)
    (h2 : (4^T.card/X)^(m/2) ≤ M) (h3 : 4^T.card/X ≤ 1)
    (hN : (Fintype.card α:ℝ) ≤ X) (hm : Even m) {u : ℝ} (hu : 0 < u) :
    pr (fun r => u < |part a S T g r|) ≤ pref m W * M / u^m := by
  have hp : 0 ≤ M := (pow_nonneg hδ S.card).trans h1
  refine (pr_moment hm (part a S T g) hu).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  unfold part
  simp_rw [Fintype.sum_pow]
  rw [av_sum]
  refine (sum_le_sum (fun f _ => (le_abs_self _).trans
    (weighted h hd hs ht hx hw ha hδ h1 h2 h3 f))).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (support_cost m hx hN) (by positivity)).trans_eq
    (by unfold pref; ring)
end

section
variable {ι : Type} [DecidableEq ι]
def allowed (s : ℕ) (I : Finset ι) (p : Finset ι × Finset ι) :=
  p.1 ⊆ I ∧ p.2 ⊆ I ∧ Disjoint p.1 p.2 ∧ p.1.card ≤ s ∧
  (p.1.card = s ∨ p.2 = ∅)

set_option maxHeartbeats 1600000 in
lemma stop_expansion (s : ℕ) (I : Finset ι) :
    ∃ F : Finset (Finset ι × Finset ι), F.card ≤ (I.card+1)^s ∧
    (∀ p ∈ F, allowed s I p) ∧
    ∀ z : ι → ℝ, (∏ i ∈ I, z i) = ∑ p ∈ F, cut p.1 p.2 z := by
  induction I using Finset.induction_on generalizing s with
  | empty => exact ⟨{(∅,∅)},by simp,by simp [allowed],by simp [cut]⟩
  | @insert i I hi ih =>
    cases s with
    | zero =>
      exact ⟨{(∅,insert i I)},by simp,by simp [allowed],by simp [cut]⟩
    | succ s =>
      obtain ⟨F,hF,hf,ef⟩ := ih (s+1)
      obtain ⟨G,hG,hg,eg⟩ := ih s
      let U := fun p : Finset ι × Finset ι => (insert i p.1,p.2)
      have hu : Set.InjOn U G := by
        intro a ha b hb hab
        have e := congrArg Prod.fst hab
        change insert i a.1 = insert i b.1 at e
        have h1 : i ∉ a.1 := fun h => hi ((hg a ha).1 h)
        have h2 : i ∉ b.1 := fun h => hi ((hg b hb).1 h)
        exact Prod.ext (by simpa [h1,h2] using congrArg (fun S : Finset ι => S.erase i) e)
          (by have h := congrArg Prod.snd hab; exact h)
      have hd : Disjoint F (G.image U) := by
        rw [disjoint_left]
        intro p hp ht
        obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
        exact hi ((hf (U q) hp).1 (mem_insert_self ..))
      refine ⟨F ∪ G.image U,?_,?_,?_⟩
      · rw [card_union_of_disjoint hd,card_image_of_injOn hu,card_insert_of_notMem hi]
        refine (Nat.add_le_add hF hG).trans ?_
        rw [pow_succ,← Nat.mul_succ,pow_succ]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
      · intro p hp
        rcases mem_union.mp hp with e|e
        · obtain ⟨a,b,c,d,j⟩ := hf p e
          exact ⟨a.trans (subset_insert ..),b.trans (subset_insert ..),c,d,j⟩
        obtain ⟨q,hq,rfl⟩ := mem_image.mp e
        obtain ⟨a,b,c,d,j⟩ := hg q hq
        have he : i ∉ q.1 := fun h => hi (a h)
        refine ⟨insert_subset_insert i a,b.trans (subset_insert ..),
          disjoint_insert_left.mpr ⟨fun h => hi (b h),c⟩,?_,?_⟩
        · simpa [U,card_insert_of_notMem he] using d
        · simpa [U,card_insert_of_notMem he] using j
      · intro z
        rw [prod_insert hi,sum_union hd,sum_image hu]
        have h : (∑ p ∈ G, cut (U p).1 (U p).2 z) =
            (z i-1)*∑ p ∈ G, cut p.1 p.2 z := by
          rw [mul_sum]
          apply sum_congr rfl
          intro p hp
          have he : i ∉ p.1 := fun h => hi ((hg p hp).1 h)
          simp [cut,U,prod_insert he,mul_assoc]
        rw [h,← ef,← eg]
        ring

set_option maxHeartbeats 1600000 in
lemma pieces (I : Finset ι) :
    ∃ F : Finset (Finset ι × Finset ι), F.card ≤ (I.card+1)^24 ∧
    (∀ p ∈ F, allowed 24 I p ∧ 0 < p.1.card) ∧
    ∀ z : ι → ℝ, (∏ i ∈ I, z i) - 1 = ∑ p ∈ F, cut p.1 p.2 z := by
  obtain ⟨F,hF,hf,ef⟩ := stop_expansion 24 I
  have h0 : (∅,∅) ∈ F := by
    by_contra he
    have e := ef (fun _ => 1)
    rw [prod_const_one] at e
    have hn : ∀ p ∈ F, cut p.1 p.2 (fun _ => 1) = 0 := by
      intro p hp
      have h1 : p.1 ≠ ∅ := by
        intro h
        have hu := (hf p hp).2.2.2.2
        have h' : p.2 = ∅ := by simpa [h] using hu
        exact he ((show p = (∅,∅) from Prod.ext h h') ▸ hp)
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h1
      unfold cut
      rw [prod_eq_zero hi (sub_self _),zero_mul]
    exact one_ne_zero (e.trans (sum_eq_zero hn))
  refine ⟨F.erase (∅,∅), (card_le_card (erase_subset _ _)).trans hF,?_,?_⟩
  · intro p hp
    obtain ⟨he,hp'⟩ := mem_erase.mp hp
    refine ⟨hf p hp',card_pos.mpr (nonempty_iff_ne_empty.mpr (fun e => ?_))⟩
    exact he (Prod.ext e (by simpa [e] using (hf p hp').2.2.2.2))
  · intro z
    rw [ef,← add_sum_erase F _ h0]
    simp [cut]
end

abbrev Pair := Bool × Bool
structure Budget (k m : ℕ) (X W δ u v M q : ℝ) : Prop where
  large : 1 ≤ X
  pos : 0 ≤ W
  dp : 0 ≤ δ
  ds : δ ≤ 1
  low : 1/X ≤ δ
  many : k*δ ≤ 1
  a : 0 < u
  b : ((k:ℝ)+1)^24*u ≤ v
  mm : 2 ≤ m
  even : Even m
  pk : 4^k/X ≤ 1
  top : (4^k/X)^(m/2) ≤ M
  hi : δ^24 ≤ M
  hp : 4^k*(pref m W*M/u^m) ≤ q
  lp : 4^24*(pref 2 W*δ/u^2) ≤ q
  qp : 0 ≤ q

section
variable {α Ω : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq α] [Fintype α]
variable {k m : ℕ} {X W δ u v M q : ℝ}
variable {a : α → ℝ} {z : Pair → α → Ω → ℝ}
def dev (a : α → ℝ) (z : Pair → α → Ω → ℝ) (r : Fin k → Ω) (b : Fin k → Pair) :=
  ∑ p, a p*((∏ i, z (b i) p (r i))-1)

set_option maxHeartbeats 1600000 in
lemma part_bound (c : Budget k m X W δ u v M q)
    (h : ∀ b, RandomRow (z b) m δ) (hN : (Fintype.card α:ℝ) ≤ X)
    (ha : ∀ p, |a p| ≤ W/X) (S T : Finset (Fin k)) (hd : Disjoint S T)
    (hs : S.card ≤ 24) (ht : S.card = 24 ∨ T = ∅) (hs0 : 0 < S.card) :
    pr (fun r => ∃ b : Fin k → Pair, u < |part a S T (fun i => z (b i)) r|) ≤ q := by
  have hx := zero_lt_one.trans_le c.large
  have ht' : T.card ≤ k := by simpa using card_le_univ T
  have htδ := (mul_le_mul_of_nonneg_right (by exact_mod_cast ht' : (T.card:ℝ) ≤ k) c.dp).trans c.many
  rcases ht with e|e
  · have hh : (4:ℝ)^T.card/X ≤ 4^k/X :=
      div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht') hx.le
    refine (pr_union _ univ (fun (b : Fin k → Pair) r => u < |part a S T (fun i => z (b i)) r|)
      (fun x he => by simpa using he) (a := pref m W*M/u^m) (fun b _ => ?_)).trans ?_
    · exact concentration (fun i => h (b i)) hd hs htδ hx c.pos ha c.dp (by rw [e]; exact c.hi)
        ((pow_le_pow_left₀ (by positivity) hh _).trans c.top) (hh.trans c.pk) hN c.even c.a
    · simpa [Pair,Fintype.card_fun] using c.hp
  · subst T
    let ext := fun (b : S → Pair) (i : Fin k) => if h : i ∈ S then b ⟨i,h⟩ else (false,false)
    have h' (b : Pair) : RandomRow (z b) 2 δ :=
      ⟨c.dp,c.ds,(h b).binary,fun U hu => (h b).near U (hu.trans c.mm)⟩
    have hc : ∀ r, (∃ b : Fin k → Pair, u < |part a S ∅ (fun i => z (b i)) r|) →
        ∃ b ∈ (univ : Finset (S → Pair)), u < |part a S ∅ (fun i => z (ext b i)) r| := by
      rintro r ⟨b,hb⟩
      let f : S → Pair := fun j => b j.val
      refine ⟨f,mem_univ _,?_⟩
      have he : part a S ∅ (fun i => z (ext f i)) r = part a S ∅ (fun i => z (b i)) r := by
        unfold part term cut
        apply sum_congr rfl
        intro p _
        simp only [prod_empty,mul_one]
        congr 1
        exact prod_congr rfl (fun i hi => by simp [ext,hi,f])
      rwa [he]
    have h2 : (4:ℝ)^(∅ : Finset (Fin k)).card/X ≤ δ := by simpa using c.low
    refine (pr_union _ _ (fun b r => u < |part a S ∅ (fun i => z (ext b i)) r|)
      hc (a := pref 2 W*δ/u^2) (fun b _ => ?_)).trans ?_
    · exact concentration (fun i => h' (ext b i)) hd hs htδ hx c.pos ha c.dp
        (by simpa using pow_le_pow_of_le_one c.dp c.ds hs0)
        (by simpa using h2) (h2.trans c.ds) hN (by decide) c.a
    · have hu := c.a
      have hw := c.pos
      have hδ := c.dp
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (by unfold pref; positivity)) c.lp
      simp [Pair]
      exact pow_le_pow_right₀ (by norm_num) hs

set_option maxHeartbeats 1600000 in
lemma random_bound (c : Budget k m X W δ u v M q)
    (h : ∀ b, RandomRow (z b) m δ) (hN : (Fintype.card α:ℝ) ≤ X)
    (ha : ∀ p, |a p| ≤ W/X) :
    pr (fun r : Fin k → Ω => ∃ b, v < |dev a z r b|) ≤ ((k:ℝ)+1)^24*q := by
  obtain ⟨F,hF,hf,he⟩ := pieces (univ : Finset (Fin k))
  have hF' : (F.card:ℝ) ≤ ((k:ℝ)+1)^24 := by
    simp only [card_univ,Fintype.card_fin] at hF
    exact_mod_cast hF
  refine le_trans (pr_union _ F (fun p r => ∃ b : Fin k → Pair,
    u < |part a p.1 p.2 (fun i => z (b i)) r|) ?_ ?_) (mul_le_mul_of_nonneg_right hF' c.qp)
  · rintro r ⟨b,hb⟩
    by_contra! hv
    have e : dev a z r b = ∑ p ∈ F, part a p.1 p.2 (fun i => z (b i)) r := by
      unfold dev part term
      simp_rw [he,mul_sum]
      rw [sum_comm]
    rw [e] at hb
    exact hb.not_ge ((abs_sum_le_sum_abs _ _).trans
      ((sum_le_card_nsmul _ _ u (fun p hp => hv p hp b)).trans (by
        rw [nsmul_eq_mul];exact (mul_le_mul_of_nonneg_right hF' c.a.le).trans c.b)))
  · intro p hp
    obtain ⟨⟨_,_,hd,hs,ht⟩,hp'⟩ := hf p hp
    exact part_bound c h hN ha p.1 p.2 hd hs ht hp'
end

/- Pass from independent samples to unordered subsets, retaining their full
   factorial multiplicity. -/
def sample {k : ℕ} {P : Finset ℕ} (r : Fin k → P) := univ.image (fun i => (r i).val)

set_option maxHeartbeats 1600000 in
lemma factorial_lower {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) (h : 2*(k:ℝ)^2 ≤ N) :
    (N:ℝ)^k ≤ 2*(k.factorial:ℝ)*(N.choose k) := by
  have h1 : (N-k)^k ≤ N.descFactorial k := by
    rw [Nat.descFactorial_eq_prod_range]
    calc
      _ = ∏ _ ∈ range k, (N-k) := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i hi =>
        Nat.sub_le_sub_left (mem_range.mp hi).le _)
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  have e : (k:ℝ)/N ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hk)
  have hx : (0:ℝ) < N := by positivity
  have h2 : (1:ℝ)/2 ≤ (1+ -((k:ℝ)/N))^k := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ -((k:ℝ)/N)) k)
    field_simp
    nlinarith
  have he : (1:ℝ)/2*N^k ≤ (((N-k:ℕ):ℝ))^k := by
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
    rw [← mul_pow,Nat.cast_sub hk,add_mul,one_mul,neg_mul,div_mul_cancel₀ _ hx.ne',sub_eq_add_neg]
  have e1 : (((N-k:ℕ):ℝ))^k ≤ k.factorial*(N.choose k:ℝ) := by exact_mod_cast h1
  linarith

set_option maxHeartbeats 1600000 in
lemma sample_count (P : Finset ℕ) (k : ℕ) (B : Finset ℕ → Prop) :
    ((P.powersetCard k).filter B).card * k.factorial ≤
      (univ.filter (fun r : Fin k → P => B (sample r))).card := by
  let F := (P.powersetCard k).filter B
  let E := univ.filter (fun r : Fin k → P => B (sample r))
  let S := fun U : Finset ℕ => E.filter (fun r => sample r = U)
  have hc (U : Finset ℕ) (hu : U ∈ F) : k.factorial ≤ (S U).card := by
    obtain ⟨hs,hb⟩ := mem_filter.mp hu
    obtain ⟨hu',hcard⟩ := mem_powersetCard.mp hs
    let j : (Fin k ≃ U) → (Fin k → P) := fun e i => ⟨(e i).val, hu' (e i).property⟩
    have hj (e : Fin k ≃ U) : sample (j e) = U := by
      ext p
      constructor
      · intro hp
        obtain ⟨i,_,rfl⟩ := mem_image.mp hp
        exact (e i).property
      · intro hp
        obtain ⟨i,hi⟩ := e.surjective ⟨p,hp⟩
        exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
    let J : (Fin k ≃ U) → S U := fun e => ⟨j e,mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,by rw [hj];exact hb⟩,hj e⟩⟩
    have hJ : Function.Injective J := by
      intro e f he
      have h : j e = j f := congrArg Subtype.val he
      exact Equiv.ext (fun i => Subtype.ext (by have hu := congrArg Subtype.val (congrFun h i); exact hu))
    have h := Fintype.card_le_of_injective J hJ
    let e : Fin k ≃ U := Fintype.equivOfCardEq (by simp [hcard])
    rwa [Fintype.card_equiv e,Fintype.card_fin,Fintype.card_coe] at h
  have hD : (F : Set (Finset ℕ)).PairwiseDisjoint S := by
    intro U _ V _ h
    exact disjoint_left.mpr fun r hr ht => h
      ((mem_filter.mp hr).2.symm.trans (mem_filter.mp ht).2)
  calc
    _ = ∑ U ∈ F, k.factorial := by simp [F]
    _ ≤ ∑ U ∈ F, (S U).card := sum_le_sum hc
    _ = (F.biUnion S).card := (card_biUnion hD).symm
    _ ≤ _ := card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)

set_option maxHeartbeats 1600000 in
lemma transfer {P : Finset ℕ} {k : ℕ} (hP : 0 < P.card) (hk : k ≤ P.card)
    (h : 2*(k:ℝ)^2 ≤ P.card) (B : Finset ℕ → Prop) {ε : ℝ}
    (he : 2*pr (fun r : Fin k → P => B (sample r)) < ε) :
    (((P.powersetCard k).filter B).card:ℝ) < ε*(P.powersetCard k).card := by
  let p := pr (fun r : Fin k → P => B (sample r))
  let n := ((univ.filter (fun r : Fin k → P => B (sample r))).card:ℝ)
  have hp : p = n/(P.card:ℝ)^k := by
    simp only [p,pr_card,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,n,Nat.cast_pow]
  have hp' : 0 ≤ p := by rw [hp];unfold n; positivity
  have h1 : (0:ℝ) < P.card.choose k := by exact_mod_cast Nat.choose_pos hk
  have h2 : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos _
  have h3 : (((P.powersetCard k).filter B).card:ℝ)*k.factorial ≤ n := by
    unfold n
    exact_mod_cast sample_count P k B
  rw [card_powersetCard]
  apply lt_of_mul_lt_mul_right _ h2.le
  calc
    _ ≤ n := h3
    _ = p*(P.card:ℝ)^k := by rw [hp,div_mul_cancel₀ _ (by positivity)]
    _ ≤ p*(2*(k.factorial:ℝ)*(P.card.choose k)) :=
      mul_le_mul_of_nonneg_left (factorial_lower hP hk h) hp'
    _ = 2*p*(P.card.choose k)*k.factorial := by ring
    _ < _ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right he h1) h2

def pool (X : ℕ) := (Icc 2 (2*X)).filter fun r =>
  Nat.Prime r ∧ X < r^2 ∧ r^2 ≤ 4*X

def GoodPrime (X p : ℕ) := p.Prime ∧ X < p ∧ p ≤ 3*X
def mark (X : ℕ) (S : Finset ℕ) := ∀ p ∈ S, GoodPrime X p
def modl (S : Finset ℕ) := ∏ q ∈ S, q

lemma modl_pos {n : ℕ} {S : Finset ℕ} (h : mark n S) : 0 < modl S :=
  prod_pos fun _ hq => (h _ hq).1.pos

lemma jac_congr {a b d : ℕ} (h : a ≡ b [MOD d]) :
    jacobiSym a d = jacobiSym b d := by
  apply jacobiSym.mod_left'
  rw [← Int.natCast_emod,← Int.natCast_emod,show a % d = b % d from h]

def mask (d : ℕ) [NeZero d] : DirichletCharacter ℂ d where
  toFun z := (jacobiSym z.val d : ℂ)
  map_one' := by
    have h1 := jac_congr (d:=d) (a:=(1:ZMod d).val) (b:=1)
      ((ZMod.natCast_eq_natCast_iff _ _ d).mp (by simp))
    rw [h1,Nat.cast_one,jacobiSym.one_left,Int.cast_one]
  map_mul' x y := by
    rw [ZMod.val_mul, jac_congr (Nat.mod_modEq _ _),Nat.cast_mul,
      jacobiSym.mul_left, Int.cast_mul]
  map_nonunit' z h := by
    have hh : ¬ z.val.Coprime d := fun hc => h (by
      simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime z.val d).mpr hc)
    have h0 : jacobiSym z.val d = 0 := jacobiSym.eq_zero_iff_not_coprime.mpr (by
      rw [Int.gcd_natCast_natCast]; exact hh)
    rw [h0,Int.cast_zero]

lemma mask_val (d : ℕ) [NeZero d] (m : ℕ) :
    mask d (m:ZMod d) = (jacobiSym m d : ℂ) := by
  change (jacobiSym (m:ZMod d).val d : ℂ) = _
  rw [ZMod.val_natCast,jac_congr (Nat.mod_modEq _ _)]

set_option maxHeartbeats 1600000 in
lemma mask_ne {n : ℕ} {S : Finset ℕ} (hn : 2 ≤ n) (h : mark n S) (hne : S.Nonempty)
    [NeZero (modl S)] : mask (modl S) ≠ 1 := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨hp',hpL,_⟩ := h p hp
  have hp2 : p ≠ 2 := by omega
  let _ : Fact p.Prime := ⟨hp'⟩
  obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  let D := modl (S.erase p)
  have hs : mark n (S.erase p) := fun _ hq => h _ (mem_of_mem_erase hq)
  have hD : 0 < D := modl_pos hs
  have hcop : p.Coprime D := Nat.coprime_prod_right_iff.mpr fun q hq =>
    (Nat.coprime_primes hp' (hs _ hq).1).mpr (mem_erase.mp hq).1.symm
  obtain ⟨t,ht,ht'⟩ := Nat.chineseRemainder hcop a.val 1
  have he : modl S = p*D := (mul_prod_erase _ _ hp).symm
  have hsym : jacobiSym t (modl S) = -1 := by
    rw [he,jacobiSym.mul_right' _ hp'.ne_zero hD.ne',jac_congr ht,jac_congr ht',
        Nat.cast_one,jacobiSym.one_left,mul_one,← jacobiSym.legendreSym.to_jacobiSym]
    change quadraticChar (ZMod p) ((a.val:ℤ) : ZMod p) = _
    rw [Int.cast_natCast,ZMod.natCast_zmod_val,ha]
  have hu : IsUnit (t : ZMod (modl S)) := by
    apply (MulChar.apply_ne_zero_iff (χ := mask (modl S))).mp
    rw [mask_val,hsym]
    norm_num
  intro hh
  have hval := mask_val (modl S) t
  rw [hh,MulChar.one_apply hu,hsym] at hval
  norm_num at hval

def bit (p r : ℕ) := ¬ ∃ z : ℕ, z < p ∧ (z*z) % p = r % p
def sign (b : Bool) : ℝ := if b then -1 else 1
def charVal (p r : ℕ) : ℝ := jacobiSym r p
def test (b : Bool) (p r : ℕ) := 1 + sign b * charVal p r

set_option maxHeartbeats 1600000 in
lemma char_code {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hlt : r < p) :
    charVal p r = if bit p r then -1 else 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hn : (r:ZMod p) ≠ 0 := fun h =>
    hlt.not_ge (Nat.le_of_dvd hr.pos ((ZMod.natCast_eq_zero_iff r p).mp h))
  unfold charVal bit
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  split
  next h =>
    have he : legendreSym p r = -1 := by
      rw [legendreSym.eq_neg_one_iff']
      rintro ⟨x,hx⟩
      apply h
      refine ⟨x.val,ZMod.val_lt _,?_⟩
      apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
      rw [Nat.cast_mul,ZMod.natCast_zmod_val,hx]
    rw [he]
    norm_num
  next h =>
    obtain ⟨x,_,hx⟩ := not_not.mp h
    have he : legendreSym p r = 1 := by
      apply (legendreSym.eq_one_iff' p hn).mpr
      refine ⟨x,?_⟩
      rw [← Nat.cast_mul]
      exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr hx.symm
    rw [he,Int.cast_one]

lemma test_val {X r p : ℕ} (hx : 5 ≤ X) (h : GoodPrime X p) (hr : r ∈ pool X) (b : Bool) :
    test b p r = if (bit p r ↔ b = true) then 2 else 0 := by
  obtain ⟨hp,hp',_⟩ := h
  obtain ⟨_,h1,h2,h3⟩ := mem_filter.mp hr
  have hl : r < p := by
    by_contra! h
    nlinarith
  rw [test,char_code hp h1 hl]
  cases b <;> by_cases e : bit p r <;> norm_num [sign,e]

lemma jac_prod {X : ℕ} {S : Finset ℕ} (h : mark X S) (r : ℕ) :
    ∏ p ∈ S, charVal p r = (jacobiSym r (modl S):ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp [modl]
  | @insert q S hq ih =>
    have hs : mark X S := fun p hp => h _ (mem_insert_of_mem hp)
    have hp := (h q (mem_insert_self ..)).1
    rw [show modl (insert q S) = q*modl S by rw [modl,prod_insert hq];rfl,
      prod_insert hq,jacobiSym.mul_right' _ hp.ne_zero (modl_pos hs).ne',ih hs,Int.cast_mul]
    rfl

set_option maxHeartbeats 1600000 in
lemma abel {b a : ℕ} {D : ℝ} (hD : 0 ≤ D) (f w : ℕ → ℝ)
    (hf : ∀ s, a ≤ s → s ≤ b → |∑ j ∈ Ioc a s, f j| ≤ D)
    (hw : ∀ j ∈ Ioc a b, 0 ≤ w j ∧ w j ≤ 1)
    (hd : ∀ j, a < j → j < b → w (j+1) ≤ w j) :
    |∑ j ∈ Ioc a b, f j * w j| ≤ D := by
  by_cases hab : a < b
  · have aux (k : ℕ) (ha : a < k) (hk : k ≤ b) :
        |(∑ j ∈ Ioc a k, f j*w j) - (∑ j ∈ Ioc a k, f j)*w k| ≤ D*(1-w k) := by
      induction k, ha using Nat.le_induction with
      | base =>
        rw [sum_Ioc_succ_top le_rfl,sum_Ioc_succ_top le_rfl]
        simp only [Ioc_self,sum_empty,zero_add,sub_self,abs_zero]
        exact mul_nonneg hD (sub_nonneg.mpr (hw _ (mem_Ioc.mpr ⟨by omega,hk⟩)).2)
      | succ k h ih =>
        specialize ih (by omega)
        rw [sum_Ioc_succ_top (by omega),sum_Ioc_succ_top (by omega)]
        rw [show (∑ j ∈ Ioc a k, f j*w j) + f (k+1)*w (k+1) -
                ((∑ j ∈ Ioc a k, f j)+f (k+1))*w (k+1) =
            ((∑ j ∈ Ioc a k, f j*w j) - (∑ j ∈ Ioc a k, f j)*w k) +
             (∑ j ∈ Ioc a k, f j)*(w k-w (k+1)) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hd k h hk))]
        exact (add_le_add ih (mul_le_mul_of_nonneg_right (hf k (by omega) (by omega))
          (sub_nonneg.mpr (hd k h hk)))).trans_eq (by ring)
    let z := (∑ j ∈ Ioc a b, f j) * w b
    have hz : |z| ≤ D*w b := by
      have h := (hw _ (mem_Ioc.mpr ⟨hab,le_rfl⟩)).1
      unfold z
      rw [abs_mul,abs_of_nonneg h]
      exact mul_le_mul_of_nonneg_right (hf b hab.le le_rfl) h
    simpa [z] using ((abs_add_le ((∑ j ∈ Ioc a b, f j*w j)-z) z).trans
      ((add_le_add (aux b hab le_rfl) hz).trans_eq (by ring : D*(1-w b)+D*w b = D)))
  · simp [Ioc_eq_empty_of_le (not_lt.mp hab),hD]

def twist (d j : ℕ) : ℝ := if j.Prime then charVal d j * Real.log j else 0
def L (X : ℕ) := Real.log X

set_option maxHeartbeats 1600000 in
lemma twist_diff (b d : ℕ) [NeZero d] (hb : 2 ≤ b) :
    ‖(↑(∑ j ∈ range (b+1), twist d j) : ℂ) -
      ∑ j ∈ range (b+1), twistedCoefficient (mask d) j‖ ≤ 2*Real.sqrt b*Real.log b := by
  have ht := Chebyshev.psi_sub_theta_le (by exact_mod_cast (by omega : 1 ≤ b) : (1:ℝ) ≤ b)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,sum_filter] at ht
  have he : range (b+1) = insert 0 (Ioc 0 b) := by
    ext j; simp
  have hh : 0 ∉ Ioc 0 b := by simp
  rw [Complex.ofReal_sum,← sum_sub_distrib,he,sum_insert hh]
  have ez : (twist d 0:ℂ) - twistedCoefficient (mask d) 0 = 0 := by
    simp [twist,twistedCoefficient]
  rw [ez,zero_add]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun j hj => ?_)).trans ht)
  by_cases hp : Nat.Prime j
  · simp [twist,hp,charVal,twistedCoefficient,mask_val,vonMangoldt_apply_prime hp]
  · simp only [twist,hp,ite_false,Complex.ofReal_zero,zero_sub,norm_neg,not_false_eq_true,
      ite_true,twistedCoefficient,Pi.mul_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_left vonMangoldt_nonneg (DirichletCharacter.norm_le_one _ _)

def Approx (D : ℝ) := ∀ (d b : ℕ) [NeZero d], 2 ≤ b → mask d ≠ 1 →
    |∑ j ∈ range (b+1), twist d j| ≤
    2*Real.sqrt b*L b + Real.sqrt b * Real.log (2*(b:ℝ)) +
    D*Real.sqrt b*(Real.log (2*(d:ℝ)*b))^2

lemma approx (G : Goldbach.GRH) : ∃ D, 0 < D ∧ Approx D := by
  obtain ⟨D,hD,hG⟩ := Goldbach.uniform_smoothed_dirichlet_estimate G
  refine ⟨D,hD,?_⟩
  intro d b hd hb hn
  have hu := hG d (mask d) b hb
  simp only [Goldbach.principalFlag,hn,ite_false,zero_mul,sub_zero] at hu
  let Z := ∑' j, twistedCoefficient (mask d) j * cutoff (b:ℝ) (Real.sqrt b) j
  let A := ∑ j ∈ range (b+1), twistedCoefficient (mask d) j
  have e : ‖A‖ ≤ Real.sqrt b * Real.log (2*(b:ℝ)) + D*Real.sqrt b*(Real.log (2*(d:ℝ)*b))^2 := by
    have hv := norm_twisted_smoothing_error (mask d) b hb
    refine (norm_le_norm_sub_add A Z).trans (add_le_add ?_ hu)
    rwa [norm_sub_rev]
  rw [← Real.norm_eq_abs,← Complex.norm_real,add_assoc]
  exact (norm_le_norm_sub_add _ A).trans (add_le_add (twist_diff b d hb) e)

set_option maxHeartbeats 1600000 in
lemma modulus (X : ℕ) (hx : 5 ≤ X) (hl : 1 ≤ L X)
    {S : Finset ℕ} (h : mark X S) (hm : (S.card:ℝ) ≤ 2*L X)
    {b : ℕ} (hb : 2 ≤ b) (hb' : b ≤ X) :
    Real.log (2*(modl S:ℝ)*b) ≤ 8*L X^2 := by
  have hx0 : 0 < (X:ℝ) := by positivity
  have he : (modl S:ℝ) ≤ (3*(X:ℝ))^S.card := by
    exact_mod_cast (show modl S ≤ (3*X)^S.card by
      unfold modl
      rw [← prod_const]
      exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i hi => (h i hi).2.2))
  have hm0 := modl_pos h
  have ht := Real.log_le_log (by positivity : (0:ℝ) < 2*modl S*b)
    (show (2:ℝ)*modl S*b ≤ 2*(3*(X:ℝ))^S.card*X by gcongr)
  rw [Real.log_mul (by positivity : (2:ℝ)*(3*X)^S.card ≠ 0) hx0.ne',
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity),Real.log_pow,
    Real.log_mul (by norm_num) hx0.ne'] at ht
  unfold L at hl hm ⊢
  have h3 : Real.log 3 ≤ Real.log X := Real.log_le_log (by norm_num)
    (by exact_mod_cast (show 3 ≤ X by omega))
  have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num)
    (by exact_mod_cast (show 2 ≤ X by omega))
  have h4 := mul_le_mul hm (add_le_add_left h3 (Real.log X))
    (by have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3); linarith) (by linarith)
  nlinarith

def lo (X : ℕ) := Nat.sqrt X
def hi (X : ℕ) := Nat.sqrt (4*X)

lemma pool_eq {X : ℕ} (hx : 5 ≤ X) :
    pool X = (Ioc (lo X) (hi X)).filter Nat.Prime := by
  have h : hi X ≤ X := by
    have he := Nat.sqrt_le (4*X)
    unfold hi
    nlinarith
  ext r
  simp only [pool,mem_filter,mem_Icc,mem_Ioc,pow_two]
  have hl : lo X < r ↔ X < r*r := Nat.sqrt_lt
  have hh : r ≤ hi X ↔ r*r ≤ 4*X := Nat.le_sqrt
  constructor
  · exact fun e => ⟨⟨hl.mpr e.2.2.1,hh.mpr e.2.2.2⟩,e.2.1⟩
  · exact fun e => ⟨⟨e.2.two_le,e.1.2.trans (by omega)⟩,e.2,hl.mp e.1.1,hh.mp e.1.2⟩

lemma exp_half (x : ℝ) (hx : 0 < x) :
    Real.exp (Real.log x/2) = Real.sqrt x := by
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hx]; congr 1; ring

structure PoolFacts (X : ℕ) : Prop where
  hx : 5 ≤ X
  hl : 1 ≤ L X
  low : 2 ≤ lo X
  ll : 1 ≤ L (lo X)
  h : lo X ≤ hi X
  hu : hi X ≤ X
  pop : Real.exp (L X/2) ≤ 4*(pool X).card*L X
  rt : Real.sqrt (hi X) ≤ 2*Real.exp (L X/4)

set_option maxHeartbeats 1600000 in
lemma pool_facts : ∀ᶠ X : ℕ in atTop, PoolFacts X := by
  have hh : Tendsto lo atTop atTop := by
    rw [tendsto_atTop]
    intro b
    exact (eventually_ge_atTop (b*b)).mono (fun X h => Nat.le_sqrt.mpr h)
  filter_upwards [eventually_ge_atTop 5,Gap17.log_grows.eventually_ge_atTop 1,
    hh.eventually_ge_atTop 2,(Gap17.log_grows.comp hh).eventually_ge_atTop 1,
    hh.eventually Gap17.pop] with X hx hl ha hb hp
  have hx0 : 0 < (X:ℝ) := by positivity
  have he : hi X * hi X ≤ 4*X := Nat.sqrt_le _
  have hu : hi X ≤ X := by nlinarith
  have hle : 2*lo X ≤ hi X :=
    Nat.le_sqrt.mpr (by have h : lo X * lo X ≤ X := Nat.sqrt_le _; nlinarith)
  have h : lo X ≤ hi X := by omega
  refine ⟨hx,hl,ha,hb,h,hu,?_,?_⟩
  · have h1 : Real.exp (L X/2) ≤ 2*lo X := by
      rw [L,exp_half _ hx0]
      apply (Real.sqrt_le_iff).mpr
      have ht : X < (lo X+1)*(lo X+1) := Nat.lt_succ_sqrt _
      exact ⟨by positivity,by exact_mod_cast (show X ≤ (2*lo X)^2 by nlinarith)⟩
    have h2 : Gap17.n (lo X) ≤ (pool X).card := by
      unfold Gap17.n Gap17.P
      rw [pool_eq hx]
      exact_mod_cast card_le_card (filter_subset_filter _ (Ioc_subset_Ioc_right hle))
    have h3 : Real.log (lo X) ≤ L X := Real.log_le_log (by positivity)
      (by exact_mod_cast h.trans hu)
    have h4 : Real.exp (L X/2) ≤ 2*(2*Gap17.n (lo X)*Real.log (lo X)) :=
      h1.trans (mul_le_mul_of_nonneg_left hp (by norm_num))
    rw [← mul_assoc,← mul_assoc,show (2:ℝ)*2 = 4 by norm_num] at h4
    have hn : 0 ≤ Gap17.n (lo X) := by unfold Gap17.n; positivity
    change 1 ≤ Real.log (lo X) at hb
    exact h4.trans (mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) h3 (by linarith)
      (by positivity))
  · have eh : (hi X:ℝ) ≤ 2*Real.exp (L X/2) := by
      rw [L,exp_half _ hx0]
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow,Real.sq_sqrt hx0.le]
      norm_num
      exact_mod_cast (show (hi X)^2 ≤ 4*X by nlinarith)
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,eh.trans ?_⟩
    rw [mul_pow,← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*(L X/4) = L X/2 by push_cast;ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

lemma PoolFacts.pp {X : ℕ} (g : PoolFacts X) : 0 < (pool X).card := by
  by_contra! h
  have hz := g.pop
  rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero,zero_mul] at hz
  exact (Real.exp_pos _).not_ge hz

def err (D : ℝ) (X : ℕ) := (4+64*D)*Real.sqrt (hi X)*L X^4
set_option maxHeartbeats 1600000 in
lemma prefix_est {D : ℝ} {X : ℕ} {S : Finset ℕ} (hD : 0 < D) (hA : Approx D)
    (g : PoolFacts X) (hs : mark X S) (hn : S.Nonempty) (hm : (S.card:ℝ) ≤ 2*L X)
    (b : ℕ) (hb : lo X ≤ b) (hb' : b ≤ hi X) :
    |∑ j ∈ range (b+1), twist (modl S) j| ≤ err D X := by
  have hx := g.hx
  have hl := g.hl
  have hb2 := g.low.trans hb
  have hd := modl_pos hs
  let _ : NeZero (modl S) := ⟨hd.ne'⟩
  have e := hA _ b hb2 (mask_ne (by omega) hs hn)
  have hh := Real.sqrt_le_sqrt (by exact_mod_cast hb' : (b:ℝ) ≤ hi X)
  have e1 : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have e2 : (1:ℝ) ≤ modl S := by exact_mod_cast (show 1 ≤ modl S from hd)
  have he : L b ≤ L X := Real.log_le_log (by positivity) (by exact_mod_cast hb'.trans g.hu)
  have h1 : L X ≤ L X^4 := by simpa using pow_le_pow_right₀ hl (by decide : 1 ≤ 4)
  have e3 : Real.log (2*(b:ℝ)) ≤ 2*L X^4 := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    change Real.log 2 + L b ≤ _
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have e4 := modulus X hx hl hs hm hb2 (hb'.trans g.hu)
  have h2 : 0 ≤ Real.log (2*(modl S:ℝ)*b) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) e2) e1)
  have h3 : 0 ≤ Real.log (2*(b:ℝ)) := Real.log_nonneg (by linarith)
  have h4 : 0 ≤ L b := Real.log_nonneg e1
  refine e.trans ?_
  have h5 := mul_le_mul (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))
    (he.trans h1) h4 (by positivity)
  have h6 := mul_le_mul hh e3 h3 (by positivity)
  have h7 := mul_le_mul (mul_le_mul_of_nonneg_left hh hD.le) (pow_le_pow_left₀ h2 e4 2)
    (sq_nonneg _) (by positivity)
  exact (add_le_add (add_le_add h5 h6) h7).trans_eq (by unfold err; ring)

set_option maxHeartbeats 1600000 in
lemma prime_bias {D : ℝ} {X : ℕ} {S : Finset ℕ} (hD : 0 < D) (hA : Approx D)
    (g : PoolFacts X) (hs : mark X S) (hn : S.Nonempty) (hm : (S.card:ℝ) ≤ 2*L X) :
    |∑ j ∈ pool X, charVal (modl S) j| ≤ 2*err D X := by
  have hl := g.low
  have h (s : ℕ) (h1 : lo X ≤ s) (h2 : s ≤ hi X) :
      |∑ j ∈ Ioc (lo X) s, twist (modl S) j| ≤ 2*err D X := by
    have hz := sum_range_add_sum_Ico (twist (modl S)) (Nat.succ_le_succ h1)
    rw [show Ico (lo X+1) (s+1) = Ioc (lo X) s by ext; simp] at hz
    rw [show (∑ j ∈ Ioc (lo X) s, twist (modl S) j) =
      (∑ j ∈ range (s+1), twist (modl S) j) -
      (∑ j ∈ range (lo X+1), twist (modl S) j) by rw [← hz,add_sub_cancel_left],two_mul]
    exact (abs_sub _ _).trans (add_le_add (prefix_est hD hA g hs hn hm s h1 h2)
      (prefix_est hD hA g hs hn hm _ le_rfl g.h))
  have hg (j : ℕ) (hj : lo X < j) : 1 ≤ L j :=
    g.ll.trans (Real.log_le_log (by positivity) (by exact_mod_cast hj.le))
  have hv : |∑ j ∈ Ioc (lo X) (hi X), twist (modl S) j * (L j)⁻¹| ≤ 2*err D X := by
    refine abel (by unfold err; positivity) _ _ h ?_ ?_
    · intro j hj
      have h0 := hg j (mem_Ioc.mp hj).1
      exact ⟨inv_nonneg.mpr (by linarith),inv_le_one_of_one_le₀ h0⟩
    · intro j h1 _
      exact inv_anti₀ (zero_lt_one.trans_le (hg j h1))
        (Real.log_le_log (by exact_mod_cast (show 0 < j by omega))
          (by exact_mod_cast Nat.le_succ j))
  rw [pool_eq g.hx,sum_filter]
  refine le_trans (le_of_eq (congrArg (fun r : ℝ => |r|) (sum_congr rfl ?_))) hv
  intro j hj
  have hj0 : Real.log j ≠ 0 := (zero_lt_one.trans_le (hg j (mem_Ioc.mp hj).1)).ne'
  unfold twist L
  split <;> simp [hj0]

lemma logs {a C : ℝ} (ha : 0 < a) (d : ℕ) :
    ∀ᶠ x : ℝ in atTop, C*(Real.log x)^d ≤ x^a := by
  have he := ((Real.tendsto_exp_div_pow_atTop d).comp
    (Real.tendsto_log_atTop.const_mul_atTop ha)).eventually_ge_atTop (C/a^d)
  filter_upwards [he,eventually_gt_atTop 1] with x h hx
  have hl := Real.log_pos hx
  change C/a^d ≤ Real.exp (a*Real.log x)/(a*Real.log x)^d at h
  rw [mul_pow,mul_comm a (Real.log x),← Real.rpow_def_of_pos (by positivity)] at h
  field_simp at h
  exact h

set_option maxHeartbeats 1600000 in
lemma small_bias (G : Goldbach.GRH) :
    ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ, mark X S → S.Nonempty → (S.card:ℝ) ≤ 2*L X →
      |av (fun r : pool X => ∏ p ∈ S, charVal p r)| ≤ Real.exp (-L X/6) := by
  obtain ⟨D,hD,hA⟩ := approx G
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (logs (C := 16*(4+64*D)) (by norm_num : (0:ℝ)<1/12) 5)
  filter_upwards [pool_facts,ht] with X g he
  intro S hs hn hm
  have hl := g.hl
  have hx := g.hx
  have hpp := g.pp
  change 16*(4+64*D)*L X^5 ≤ (X:ℝ)^((1:ℝ)/12) at he
  rw [Real.rpow_def_of_pos (by positivity),show Real.log X*(1/12) = L X/12 by unfold L; ring] at he
  have h1 : (∑ r : pool X, ∏ p ∈ S, charVal p r) =
      ∑ j ∈ pool X, charVal (modl S) j := by
    simp_rw [jac_prod hs]
    exact sum_attach (pool X) (charVal (modl S))
  rw [av,h1,abs_div,abs_of_nonneg (by positivity : 0 ≤ (Fintype.card (pool X):ℝ)),
    Fintype.card_coe,div_le_iff₀ (by positivity)]
  refine (prime_bias hD hA g hs hn hm).trans ?_
  apply le_of_mul_le_mul_right _ (by linarith : 0 < 4*L X)
  have hl' : 0 < L X := by linarith
  calc
    _ = 16*(4+64*D)*L X^5 * (Real.sqrt (hi X)/2) := by unfold err; ring
    _ ≤ Real.exp (L X/12) * Real.exp (L X/4) :=
      mul_le_mul he (by linarith [g.rt]) (by positivity) (by positivity)
    _ = Real.exp (-L X/6)*Real.exp (L X/2) := by rw [← Real.exp_add,← Real.exp_add];congr 1;ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left g.pop (Real.exp_pos _).le).trans_eq (by ring)

def LowBias (X : ℕ) := ∀ S : Finset ℕ, mark X S → S.Nonempty → (S.card:ℝ) ≤ 2*L X →
    |av (fun r : pool X => ∏ p ∈ S, charVal p r)| ≤ Real.exp (-L X/6)

set_option maxHeartbeats 1600000 in
lemma walsh {X : ℕ} (g : PoolFacts X) (hh : LowBias X)
    {S : Finset ℕ} (hs : mark X S) (hc : (S.card:ℝ) ≤ 2*L X) (b : ℕ → Bool) :
    |av (fun r : pool X => ∏ p ∈ S, test (b p) p r) - 1| ≤
    (2:ℝ)^S.card * Real.exp (-L X/6) := by
  let _ : Nonempty (pool X) := (card_pos.mp g.pp).coe_sort
  let w := fun T : Finset ℕ => av (fun r : pool X => ∏ p ∈ T, sign (b p) * charVal p r)
  have he : av (fun r : pool X => ∏ p ∈ S, test (b p) p r) = ∑ T ∈ S.powerset, w T := by
    unfold test w
    simp_rw [prod_one_add]
    rw [av_sum]
  have hw : w ∅ = 1 := by simp [w,av_c]
  rw [he,← add_sum_erase _ _ (empty_mem_powerset S),hw,add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (Real.exp (-L X/6))
    (fun T ht => ?_)).trans ?_)
  · obtain ⟨hn,hT⟩ := mem_erase.mp ht
    have hsub := mem_powerset.mp hT
    have hm : mark X T := fun _ hp => hs _ (hsub hp)
    have z := hh T hm (nonempty_iff_ne_empty.mpr hn)
      ((show (T.card:ℝ) ≤ S.card by exact_mod_cast card_le_card hsub).trans hc)
    unfold w
    simp_rw [prod_mul_distrib]
    have e (p : ℕ) : |sign (b p)| = 1 := by unfold sign; split <;> simp
    rw [av_mul,abs_mul,Finset.abs_prod]
    simpa [e] using z
  · rw [nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (card_le_card (erase_subset ∅ S.powerset)).trans_eq (card_powerset _)

def gap (X h : ℕ) := (Gap17.P X).filter fun p => Nat.Prime (p+h)
def color (p h : ℕ) : Bool := decide (p/h % 2 = 0)
def side (X h : ℕ) (e : Bool) := (gap X h).filter (fun p => color p h = e)
def row (X h : ℕ) (e : Bool) (b : Pair) (p : side X h e) (r : pool X) :=
  test b.1 p r * test b.2 (p.val+h) r

lemma endpoints {X h p : ℕ} (hh : h ≤ X) (hp : p ∈ gap X h) :
    GoodPrime X p ∧ GoodPrime X (p+h) := by
  obtain ⟨e,h1⟩ := mem_filter.mp hp
  obtain ⟨e,h2⟩ := mem_filter.mp e
  obtain ⟨e,f⟩ := mem_Ioc.mp e
  exact ⟨⟨h2,e,by omega⟩,h1,by omega,by omega⟩

lemma alternating (p : ℕ) {h : ℕ} (hh : 0 < h) : color (p+h) h ≠ color p h := by
  unfold color
  rw [Nat.add_div_right _ hh]
  by_cases e : p/h % 2 = 0
  · simp [e]; omega
  · simp [e]; omega

set_option maxHeartbeats 1600000 in
lemma independent {X h m : ℕ} (g : PoolFacts X) (hh : LowBias X)
    (h0 : 0 < h) (hx : h ≤ X) (e : Bool) (b : Pair) (hm : 48*(m:ℝ) ≤ L X) :
    RandomRow (row X h e b) m (Real.exp (-L X/8)) := by
  have hl := g.hl
  refine ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith),?_,?_⟩
  · intro p r
    obtain ⟨h1,h2⟩ := endpoints hx (mem_filter.mp p.property).1
    rw [row,test_val g.hx h1 r.property,test_val g.hx h2 r.property]
    split_ifs <;> norm_num
  intro S hc
  let A := S.image (fun p => p.val)
  let B := S.image (fun p => p.val+h)
  let c := fun p => if p ∈ A then b.1 else b.2
  have hd : Disjoint A B := by
    rw [disjoint_left]
    intro p ha hb
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    obtain ⟨v,_,he⟩ := mem_image.mp hb
    have h1 := (mem_filter.mp u.property).2
    have h2 := (mem_filter.mp v.property).2
    exact alternating v.val h0 (by rw [he,h1,h2])
  have hT : mark X (A ∪ B) := by
    intro p hp
    rcases mem_union.mp hp with ha|hb
    · obtain ⟨u,_,rfl⟩ := mem_image.mp ha
      exact (endpoints hx (mem_filter.mp u.property).1).1
    · obtain ⟨u,_,rfl⟩ := mem_image.mp hb
      exact (endpoints hx (mem_filter.mp u.property).1).2
  have he (r : pool X) : ∏ p ∈ S, row X h e b p r = ∏ p ∈ A ∪ B, test (c p) p r := by
    have hj : Set.InjOn (fun p : side X h e => p.val+h) S :=
      fun _ _ _ _ he => Subtype.ext (Nat.add_right_cancel he)
    rw [prod_union hd,prod_image (fun _ _ _ _ he => Subtype.ext he),prod_image hj,
      ← prod_mul_distrib]
    exact prod_congr rfl (fun p hp => by
      have ha : p.val ∈ A := mem_image_of_mem _ hp
      have hb : p.val+h ∉ A := fun hz => disjoint_left.mp hd hz (mem_image_of_mem _ hp)
      simp [row,c,ha,hb])
  have hs : ((A ∪ B).card:ℝ) ≤ 2*m := by
    exact_mod_cast (show (A ∪ B).card ≤ 2*m by
      have ha : A.card ≤ S.card := card_image_le
      have hb : B.card ≤ S.card := card_image_le
      have := card_union_le A B
      omega)
  simp_rw [he]
  refine (walsh g hh hT (by linarith) c).trans ?_
  rw [← Real.exp_log (by norm_num : (0:ℝ) < 2),← Real.exp_nat_mul,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  nlinarith [Nat.cast_nonneg (α:=ℝ) (A ∪ B).card]

/- Write L = R^6. A moment of order about 8 R pays for all 4^k patterns.
   The low pieces need only a second moment because they see at most
   24 coordinates. -/
def R (X : ℕ) := L X ^ ((1:ℝ)/6)
def mom (X : ℕ) := 2*⌈4*R X⌉₊
def W (X : ℕ) := 9*L X^2
def δ (X : ℕ) := Real.exp (-L X/8)
def u (X : ℕ) := Real.exp (-3*R X^4)
def v (X : ℕ) := Real.exp (-2*R X^4)
def M (X : ℕ) := Real.exp (-3*L X)
def q (X : ℕ) := Real.exp (-L X/16)

structure Big (X : ℕ) : Prop extends PoolFacts X where
  r : 4096 ≤ R X
  r6 : R X^6 = L X
  r5 : R X^5 = L X^(5/6:ℝ)
  r4 : R X^4 = L X^(2/3:ℝ)

lemma big : ∀ᶠ X in atTop, Big X := by
  have h0 : Tendsto R atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/6)).comp Gap17.log_grows
  filter_upwards [pool_facts,h0.eventually_ge_atTop 4096] with X g hr
  have hl : 0 ≤ L X := zero_le_one.trans g.hl
  refine ⟨g,hr,?_,?_,?_⟩ <;> unfold R <;> rw [← Real.rpow_mul_natCast hl] <;>
    norm_num

variable {X k : ℕ}
set_option maxHeartbeats 1600000 in
lemma Big.rp (g : Big X) : 1 ≤ R X := by linarith [g.r]
lemma Big.xp (g : Big X) : 0 < (X:ℝ) := by have := g.hx; positivity
lemma Big.rpos (g : Big X) : 0 < R X := zero_lt_one.trans_le g.rp
lemma Big.wide (g : Big X) : 4096*R X^5 ≤ L X := by
  rw [← g.r6,pow_succ _ 5,mul_comm]
  exact mul_le_mul_of_nonneg_left g.r (pow_nonneg g.rpos.le _)
lemma Big.power (g : Big X) {a b : ℕ} (h : a ≤ b) : R X^a ≤ R X^b :=
  pow_le_pow_right₀ g.rp h
lemma Big.expX (g : Big X) : (X:ℝ) = Real.exp (L X) := (Real.exp_log g.xp).symm
lemma Big.heap (g : Big X) {y : ℝ} (hy : y ≤ R X^256) : y ≤ Real.exp (R X^4) := by
  have hr := g.r
  have h1 : 256*R X ≤ R X^4 := by
    have h2 := mul_le_mul_of_nonneg_right hr g.rpos.le
    linarith [g.power (by decide : 2 ≤ 4)]
  have e := pow_le_pow_left₀ g.rpos.le (by linarith [Real.add_one_le_exp (R X)] :
    R X ≤ Real.exp (R X)) 256
  rw [← Real.exp_nat_mul] at e
  exact hy.trans (e.trans (Real.exp_le_exp.mpr (by simpa using h1)))
lemma Big.mom_size (g : Big X) :
    2 ≤ mom X ∧ (mom X:ℝ) ≤ 10*R X ∧ 48*(mom X:ℝ) ≤ L X := by
  have hr := g.r
  have h1 := Nat.le_ceil (4*R X)
  have h2 := Nat.ceil_lt_add_one (by linarith : (0:ℝ) ≤ 4*R X)
  have hm : (mom X:ℝ) ≤ 10*R X := by unfold mom;push_cast;linarith
  have hs : (2:ℝ) ≤ mom X := by unfold mom;push_cast;linarith
  exact ⟨by exact_mod_cast hs,hm,by
    linarith [g.wide,show R X ≤ R X^5 by simpa using g.power (by decide : 1 ≤ 5)]⟩

lemma Big.k_size (g : Big X) (hc : (4:ℝ)^k ≤ X*Real.exp (-(L X^(5/6:ℝ)))) :
    (k:ℝ) ≤ L X := by
  have h1 : (4:ℝ)^k ≤ X := hc.trans
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.exp_le_one_iff.mpr (by
      rw [← g.r5];exact neg_nonpos.mpr (pow_nonneg g.rpos.le _))))
  have h := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h
  have h2 : 1 ≤ Real.log 4 := by
    have z := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
    rw [Real.log_inv] at z
    rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith
  exact (le_mul_of_one_le_right (by positivity) h2).trans h

lemma Big.poly (g : Big X) (hk : (k:ℝ) ≤ L X) :
    4*L X^2*((k:ℝ)+1)^24 ≤ Real.exp (R X^4) := by
  have hr := g.r
  have hl := g.hl
  have he : (k:ℝ)+1 ≤ R X^7 := by
    rw [pow_succ,g.r6]
    nlinarith
  apply g.heap
  calc
    _ ≤ R X*(R X^6)^2*(R X^7)^24 := by rw [g.r6];gcongr;linarith
    _ = R X^181 := by ring
    _ ≤ _ := g.power (by decide)

set_option maxHeartbeats 1600000 in
lemma Big.pref (g : Big X) {m : ℕ} (hm : (m:ℝ) ≤ 10*R X) :
    pref m (W X)/u X^m ≤ Real.exp (L X/32) := by
  have hr := g.r
  have hp := g.rpos
  have h4 : 1 ≤ R X^4 := one_le_pow₀ g.rp
  have hW : 16^24*W X ≤ Real.exp (R X^4) := by
    apply g.heap
    unfold W
    rw [← g.r6]
    calc
      _ ≤ R X^24*(R X*(R X^6)^2) := by gcongr <;> linarith
      _ = R X^37 := by ring
      _ ≤ _ := g.power (by decide)
  have h1 : (m:ℝ)+1 ≤ Real.exp (R X^4) := g.heap (le_trans
    (by nlinarith : (m:ℝ)+1 ≤ R X^2) (g.power (by decide)))
  have h2 : (m:ℝ) ≤ Real.exp (R X^4) := by linarith
  have h3 := Real.exp_le_exp.mpr h4
  have hz : 0 ≤ W X := by unfold W; positivity
  unfold LegWindow.pref u
  calc
    _ ≤ Real.exp (R X^4)*Real.exp (R X^4)^m *
        (Real.exp (R X^4)*Real.exp (R X^4)^m) / Real.exp (-3*R X^4)^m := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,
        ← Real.exp_sub,Real.exp_le_exp]
      have he := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ R X ^ 4)
      linarith [g.wide,g.power (by decide : 4 ≤ 5)]

variable {X k : ℕ}

lemma Big.compare (g : Big X) : R X^4 ≤ L X/32 := by
  linarith [g.wide,g.power (by decide : 4 ≤ 5),pow_nonneg g.rpos.le 4]

lemma Big.weight (g : Big X) (hk : (k:ℝ) ≤ L X) :
    ((k:ℝ)+1)^24 ≤ Real.exp (R X^4) := by
  have hl := g.hl
  exact (le_mul_of_one_le_left (by positivity)
    (by nlinarith : 1 ≤ 4*L X^2)).trans (g.poly hk)

set_option maxHeartbeats 1600000 in
lemma Big.capacity (g : Big X) (hk : (k:ℝ) ≤ L X) :
    2*(k:ℝ)^2 ≤ (pool X).card := by
  have hl := g.hl
  have hr := g.r
  have he : 8*L X^3 ≤ Real.exp (R X^4) := by
    apply g.heap
    rw [← g.r6]
    calc
      _ ≤ R X*(R X^6)^3 := by gcongr;linarith
      _ = R X^19 := by ring
      _ ≤ _ := g.power (by decide)
  apply le_of_mul_le_mul_right _ (by linarith : 0 < 4*L X)
  have h1 := he.trans ((Real.exp_le_exp.mpr (by linarith [g.compare] : R X^4 ≤ L X/2)).trans g.pop)
  have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hk 2)
    (by linarith : 0 ≤ L X)
  linarith

lemma Big.long (g : Big X) : L X^2 ≤ X := by
  have hl := g.hl
  have e := g.poly (k := 0) (by simp;linarith)
  norm_num at e
  calc
    _ ≤ Real.exp (R X^4) := by nlinarith
    _ ≤ Real.exp (L X) := Real.exp_le_exp.mpr (by linarith [g.compare])
    _ = _ := g.expX.symm

set_option maxHeartbeats 1600000 in
lemma budget (g : Big X) (hc : (4:ℝ)^k ≤ X*Real.exp (-(L X^(5/6:ℝ)))) :
    Budget k (mom X) X (W X) (δ X) (u X) (v X) (M X) (q X) := by
  have hl := g.hl
  have hr := g.r
  have hx := g.xp
  have hp := g.rpos
  have hk := g.k_size hc
  have he := g.compare
  have h0 := g.hx
  have h4 : 4^k/(X:ℝ) ≤ Real.exp (-(R X^5)) :=
    (div_le_iff₀ hx).mpr (by rw [mul_comm,g.r5]; exact hc)
  have h5 : Real.exp (-(R X^5)) ≤ 1 := Real.exp_le_one_iff.mpr (by simp; positivity)
  have h6 := g.mom_size
  have hu : 0 < u X := Real.exp_pos _
  have hq : 0 < M X := Real.exp_pos _
  have hd : 0 < δ X := Real.exp_pos _
  refine ⟨by exact_mod_cast (show 1 ≤ X by omega),by unfold W; positivity,
    hd.le,Real.exp_le_one_iff.mpr (by linarith),?_,?_,hu,?_,h6.1,even_two_mul _,
    h4.trans h5,?_,?_,?_,?_,(Real.exp_pos _).le⟩
  · rw [g.expX,δ,one_div,← Real.exp_neg,Real.exp_le_exp]
    linarith
  · have h1 : (k:ℝ) ≤ Real.exp (R X^4) :=
      (le_trans (by linarith : (k:ℝ) ≤ k+1)
        (le_self_pow₀ (by simp) (by decide : (24:ℕ) ≠ 0))).trans (g.weight hk)
    refine (mul_le_mul_of_nonneg_right h1 hd.le).trans ?_
    rw [δ,← Real.exp_add,Real.exp_le_one_iff]
    linarith
  · refine (mul_le_mul_of_nonneg_right (g.weight hk) hu.le).trans ?_
    rw [u,v,← Real.exp_add,Real.exp_le_exp]
    linarith
  · refine (pow_le_pow_left₀ (by positivity) h4 _).trans ?_
    rw [mom,Nat.mul_div_cancel_left _ (by decide : 0 < 2),← Real.exp_nat_mul,M,Real.exp_le_exp]
    have h1 := mul_le_mul_of_nonneg_right (Nat.le_ceil (4*R X)) (by positivity : 0 ≤ R X^5)
    linarith [g.r6]
  · rw [δ,M,← Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    linarith
  · have h7 := (div_le_one hx).mp (h4.trans h5)
    rw [show pref (mom X) (W X)*M X/u X^(mom X) =
      pref (mom X) (W X)/u X^(mom X)*M X by ring]
    have hw : 0 ≤ pref (mom X) (W X) := by unfold pref W; positivity
    refine (mul_le_mul (h7.trans_eq g.expX) (mul_le_mul_of_nonneg_right (g.pref h6.2.1) hq.le)
      (by positivity) (by positivity)).trans ?_
    rw [M,q,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith
  · have h7 : (4:ℝ)^24 ≤ Real.exp (L X/32) :=
      (g.heap ((pow_le_pow_left₀ (by norm_num) (by linarith : (4:ℝ) ≤ R X) 24).trans
        (g.power (by decide)))).trans (Real.exp_le_exp.mpr he)
    rw [show pref 2 (W X)*δ X/u X^2 = pref 2 (W X)/u X^2*δ X by ring]
    have hw : 0 ≤ pref 2 (W X) := by unfold pref W; positivity
    have hf := g.pref (m := 2) (by push_cast; linarith)
    refine (mul_le_mul h7 (mul_le_mul_of_nonneg_right hf hd.le) (by positivity)
      (by positivity)).trans_eq ?_
    rw [δ,q,← Real.exp_add,← Real.exp_add]
    congr 1;ring

variable {X k h : ℕ}

def wt (h p : ℕ) := L p * L (p+h)
def mass (X h : ℕ) (F : Finset ℕ) := (∑ p ∈ F, wt h p)/(X:ℝ)
def lab (S : Finset ℕ) (p : ℕ) := S.filter (bit p)
def cell (X h : ℕ) (S U V : Finset ℕ) :=
  (gap X h).filter fun p => lab S p = U ∧ lab S (p+h) = V
def code (r : Fin k → pool X) (U V : Finset ℕ) (i : Fin k) : Pair :=
  (decide ((r i).val ∈ U),decide ((r i).val ∈ V))
def score (X h : ℕ) (e : Bool) (p : side X h e) := wt h p/X
def bad (X k : ℕ) (S : Finset ℕ) := ∃ h ∈ Icc 1 ⌊L X^2⌋₊, ∃ U ∈ S.powerset,
  ∃ V ∈ S.powerset, Real.exp (-(L X^(2/3:ℝ))) <
      |4^k * mass X h (cell X h S U V) - mass X h (gap X h)|

lemma log_prime (g : Big X) {p : ℕ} (hp : GoodPrime X p) :
    0 ≤ L p ∧ L p ≤ 3*L X := by
  obtain ⟨hp,_,he⟩ := hp
  have hx := g.xp
  have h1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p from hp.pos)
  have h2 : (p:ℝ) ≤ 3*X := by exact_mod_cast he
  have e := Real.log_le_log (by linarith : (0:ℝ) < p) h2
  rw [Real.log_mul (by norm_num) hx.ne'] at e
  have hh := g.hl
  unfold L at *
  exact ⟨Real.log_nonneg h1,by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]⟩

lemma weight_bound (g : Big X) (hh : h ≤ X) (e : Bool) (p : side X h e) :
    |score X h e p| ≤ W X/X := by
  obtain ⟨a,b⟩ := endpoints hh (mem_filter.mp p.property).1
  obtain ⟨h1,h2⟩ := log_prime g a
  obtain ⟨h3,h4⟩ := log_prime g b
  unfold score wt W
  rw [abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right ((mul_le_mul h2 h4 h3 (h1.trans h2)).trans_eq (by ring))
    (by positivity)

lemma lab_eq (r : Fin k → pool X) {U : Finset ℕ} (hu : U ⊆ sample r) (p : ℕ) :
    lab (sample r) p = U ↔ ∀ i, (bit p (r i) ↔ (r i).val ∈ U) := by
  have h (i) : (r i).val ∈ sample r := mem_image_of_mem _ (mem_univ _)
  constructor
  · intro h1 i
    rw [← h1,lab,mem_filter,and_iff_right (h i)]
  · intro h1
    ext j
    by_cases hj : j ∈ sample r
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      simp [lab,h,h1]
    · simp [lab,hj,show j ∉ U from fun e => hj (hu e)]

def summand (X h k : ℕ) (S U V : Finset ℕ) (p : ℕ) :=
  wt h p / X * ((if lab S p = U ∧ lab S (p+h) = V then (4:ℝ)^k else 0) - 1)

set_option maxHeartbeats 1600000 in
lemma read_side (g : Big X) (hh : h ≤ X) (e : Bool) (r : Fin k → pool X)
    {U V : Finset ℕ} (hu : U ⊆ sample r) (hv : V ⊆ sample r) :
    dev (score X h e) (row X h e) r (code r U V) =
    ∑ p ∈ side X h e, summand X h k (sample r) U V p := by
  unfold dev
  rw [← sum_attach (side X h e)]
  apply sum_congr rfl
  intro p _
  obtain ⟨h1,h2⟩ := endpoints hh (mem_filter.mp p.property).1
  let E := fun i => (bit p (r i) ↔ (r i).val ∈ U) ∧
    (bit (p.val+h) (r i) ↔ (r i).val ∈ V)
  have he (i) : row X h e (code r U V i) p (r i) = if E i then 4 else 0 := by
    rw [row,test_val g.hx h1 (r i).property,test_val g.hx h2 (r i).property]
    simp only [E,code,decide_eq_true_eq]
    split_ifs <;> first | norm_num; done | tauto
  have h3 : (lab (sample r) p = U ∧ lab (sample r) (p.val+h) = V) ↔ ∀ i, E i := by
    rw [lab_eq r hu,lab_eq r hv]
    exact forall_and.symm
  unfold score summand
  simp_rw [he]
  by_cases ht : ∀ i, E i
  · simp [ht,h3.mpr ht]
  · have h4 := mt h3.mp ht
    push Not at ht
    obtain ⟨i,hi⟩ := ht
    rw [prod_eq_zero (mem_univ i) (ite_eq_right hi),ite_eq_right h4]

lemma read_total (g : Big X) (hh : h ≤ X) (r : Fin k → pool X)
    {U V : Finset ℕ} (hu : U ⊆ sample r) (hv : V ⊆ sample r) :
    4^k*mass X h (cell X h (sample r) U V) - mass X h (gap X h) =
      dev (score X h true) (row X h true) r (code r U V) +
      dev (score X h false) (row X h false) r (code r U V) := by
  rw [read_side g hh _ r hu hv,read_side g hh _ r hu hv]
  have he : side X h false = (gap X h).filter (fun p => ¬color p h = true) := by simp [side]
  rw [he,side,sum_filter_add_sum_filter_not]
  unfold mass cell summand
  rw [sum_filter,sum_div,sum_div,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  split <;> ring

variable {X k : ℕ}
def witness (X k : ℕ) (h : ℕ) (e : Bool) (r : Fin k → pool X) :=
  ∃ b, v X < |dev (score X h e) (row X h e) r b|

lemma witness_bound (g : Big X) (hh : LowBias X)
    (hc : (4:ℝ)^k ≤ X*Real.exp (-(L X^(5/6:ℝ))))
    {h : ℕ} (h0 : 0 < h) (hx : h ≤ X) (e : Bool) :
    pr (witness X k h e) ≤ ((k:ℝ)+1)^24*q X := by
  let _ : Nonempty (pool X) := (card_pos.mp g.pp).coe_sort
  have ha : side X h e ⊆ Ioc X (2*X) :=
    fun p hp => (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have hn : Fintype.card (side X h e) ≤ X := by
    rw [Fintype.card_coe]
    exact (card_le_card ha).trans (by rw [Nat.card_Ioc]; omega)
  exact random_bound (budget g hc)
    (fun b => independent g.toPoolFacts hh h0 hx e b g.mom_size.2.2)
    (by exact_mod_cast hn) (weight_bound g hx e)

lemma shifts (g : Big X) {h : ℕ} (hh : h ∈ Icc 1 ⌊L X^2⌋₊) : 0 < h ∧ h ≤ X :=
  ⟨(mem_Icc.mp hh).1,by
    exact_mod_cast (Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp hh).2 |>.trans g.long⟩

set_option maxHeartbeats 1600000 in
lemma bound_all (g : Big X) (hh : LowBias X)
    (hc : (4:ℝ)^k ≤ X*Real.exp (-(L X^(5/6:ℝ)))) :
    2*pr (fun r : Fin k → pool X => bad X k (sample r)) ≤ Real.exp (-L X/32) := by
  have he : 2*v X ≤ Real.exp (-(L X^(2/3:ℝ))) := by
    have h1 : 2 ≤ Real.exp (R X^4) := by
      linarith [one_le_pow₀ g.rp (n := 4),Real.add_one_le_exp (R X^4)]
    unfold v
    rw [← g.r4]
    exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add];congr 1;ring)
  let I := Icc 1 ⌊L X^2⌋₊
  let ev := fun h (r : Fin k → pool X) => ∃ e, witness X k h e r
  have cover : ∀ r : Fin k → pool X, bad X k (sample r) → ∃ h ∈ I, ev h r := by
    rintro r ⟨h,h1,U,hu,V,hv,hb⟩
    rw [read_total g (shifts g h1).2 r (mem_powerset.mp hu) (mem_powerset.mp hv)] at hb
    refine ⟨h,h1,?_⟩
    by_contra hn
    unfold ev witness at hn
    push Not at hn
    exact hb.not_ge ((abs_add_le _ _).trans
      ((add_le_add (hn true (code r U V)) (hn false (code r U V))).trans
        (by rw [← two_mul];exact he)))
  have step (h : ℕ) (h1 : h ∈ I) :
      pr (ev h) ≤ 2*(((k:ℝ)+1)^24*q X) := by
    have h2 := shifts g h1
    simpa using pr_union (ev h) univ (witness X k h)
      (fun r e => by obtain ⟨i,hi⟩ := e;exact ⟨i,mem_univ _,hi⟩) (fun e _ => witness_bound g hh hc h2.1 h2.2 e)
  have hi : (I.card:ℝ) ≤ L X^2 := by
    simp only [I,Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)
  have hq : 0 < q X := Real.exp_pos _
  refine (mul_le_mul_of_nonneg_left (pr_union _ I ev cover step) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  calc
    _ ≤ 2*(L X^2 * (2*(((k:ℝ)+1)^24*q X))) := by gcongr
    _ = (4*L X^2*((k:ℝ)+1)^24)*q X := by ring
    _ ≤ Real.exp (R X^4)*q X := mul_le_mul_of_nonneg_right (g.poly (g.k_size hc)) hq.le
    _ ≤ _ := by rw [q,← Real.exp_add,Real.exp_le_exp];linarith [g.compare]

lemma final_bound (G : Goldbach.GRH) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ℕ, 3 ≤ x ∧ ∀ X : ℕ, x ≤ X → ∀ k : ℕ, 1 ≤ k → k ≤ (pool X).card →
    (4:ℝ)^k ≤ X*Real.exp (-(L X^(5/6:ℝ))) →
    ((((pool X).powersetCard k).filter (bad X k)).card:ℝ) <
      ε*((pool X).powersetCard k).card := by
  have hz : ∀ᶠ X : ℕ in atTop, Real.exp (-L X/32) < ε := by
    filter_upwards [Gap17.log_grows.eventually_gt_atTop (-32*Real.log ε)] with X hx
    apply (Real.lt_log_iff_exp_lt hε).mp
    unfold L;linarith
  obtain ⟨x,hx⟩ := eventually_atTop.mp ((big.and (small_bias G)).and hz)
  refine ⟨max 3 x,le_max_left _ _,?_⟩
  intro X hX k _ hk hc
  obtain ⟨⟨g,hh⟩,hj⟩ := hx X ((le_max_right _ _).trans hX)
  exact transfer g.pp hk (g.capacity (g.k_size hc)) (bad X k) ((bound_all g hh hc).trans_lt hj)

end
end LegWindow

theorem Conjectures.TriangleLogSaving.By16 : (open scoped Classical in
let primes := fun X : ℕ => (Finset.Ioc X (2*X)).filter Nat.Prime
let gap := fun X h : ℕ => (primes X).filter fun p => Nat.Prime (p+h)
let mass := fun (X h : ℕ) (F : Finset ℕ) => (∑ p ∈ F, Real.log p * Real.log (p+h)) / X
let lab := fun (S : Finset ℕ) (p : ℕ) =>
  S.filter fun r => ¬ ∃ z : ℕ, z < p ∧ (z*z) % p = r % p
∃ c : ℝ, 0 < c ∧
∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
let L := Real.log X
let pool := (Finset.Icc 2 (2*X)).filter fun r => Nat.Prime r ∧ X < r^2 ∧ r^2 ≤ 4*X
∀ k : ℕ, 1 ≤ k → k ≤ pool.card → (4:ℝ)^k ≤ X*Real.exp (-(L^(5/6:ℝ))) →
  let F := pool.powersetCard k
  let fail : Finset ℕ → Prop := fun S =>
    ∃ h ∈ Finset.Icc 1 ⌊L^2⌋₊, ∃ U ∈ S.powerset, ∃ V ∈ S.powerset,
      let cell := (gap X h).filter fun p => lab S p = U ∧ lab S (p+h) = V
      Real.exp (-c*L^(2/3:ℝ)) < |(4:ℝ)^k * mass X h cell - mass X h (gap X h)|
  ((F.filter fail).card:ℝ) < ε*F.card) := by
  classical
  dsimp only
  refine ⟨1,one_pos,?_⟩
  intro ε hε
  obtain ⟨x,hx,h⟩ := LegWindow.final_bound LFunction_eq_zero_re hε
  refine ⟨x,hx,?_⟩
  intro X hX k hk hkp hc
  apply lt_of_eq_of_lt _ (h X hX k hk hkp hc)
  congr 2
  ext S
  have eq (T : Finset ℕ) (p : ℕ) : LegWindow.lab T p =
      T.filter (fun r => ¬ ∃ z : ℕ, z < p ∧ z*z % p = r % p) := by
    ext r
    simp only [LegWindow.lab,Finset.mem_filter,LegWindow.bit]
  simp only [Finset.mem_filter,LegWindow.bad,LegWindow.L,LegWindow.mass,LegWindow.wt,
    LegWindow.cell,LegWindow.gap,eq,
    Gap17.P,LegWindow.pool,neg_mul,one_mul,Nat.cast_add]
