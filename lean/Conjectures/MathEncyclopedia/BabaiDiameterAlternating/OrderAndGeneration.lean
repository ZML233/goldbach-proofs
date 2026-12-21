import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.OrderAndGenerationPartOne

/-
Adapted from the proof by Matija Bucić, BabaiDiameter/OrderAndGeneration.lean.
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

namespace Seventeen
open Finset

theorem full_factor {d m p : ℕ} (hm : m ≠ 0) (hd : d ∣ m)
    (hp : p.Prime) (hpm : p ∣ m) (hne : ¬ d ∣ m / p) :
    m.factorization p ≤ d.factorization p := by
  by_contra! hl
  have hd' : d ≠ 0 := ne_zero_of_dvd_ne_zero hm hd
  have ht : 0 < m/p := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hpm) hp.pos
  apply hne
  rw [← Nat.factorization_le_iff_dvd hd' ht.ne']
  intro q
  rw [Nat.factorization_div hpm,hp.factorization,Finsupp.tsub_apply,Finsupp.single_apply]
  split
  · rename_i he
    subst q
    omega
  · rw [Nat.sub_zero]
    exact (Nat.factorization_le_iff_dvd hd' hm).mpr hd q

theorem order_prod_dvd {V : Type*} [Fintype V] {m s : ℕ} (d : V → ℕ)
    (hm : m ≠ 0) (hd : ∀ x, d x ∣ m)
    (hs : ∀ p : ℕ, p.Prime → p ∣ m → s ≤ (univ.filter (fun x => ¬ d x ∣ m/p)).card) :
    m^s ∣ ∏ x, d x := by
  have hd' (x : V) : d x ≠ 0 := ne_zero_of_dvd_ne_zero hm (hd x)
  have hn : (∏ x, d x) ≠ 0 := prod_ne_zero_iff.mpr fun x _ => hd' x
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero s hm) hn]
  intro p
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
    Nat.factorization_prod_apply (fun x _ => hd' x)]
  by_cases hz : m.factorization p = 0
  · rw [hz,mul_zero]
    exact Nat.zero_le _
  · have hp : p.Prime := by
      by_contra he
      exact hz (Nat.factorization_eq_zero_of_not_prime m he)
    have hpm : p ∣ m := by
      by_contra he
      exact hz (Nat.factorization_eq_zero_of_not_dvd he)
    let U := univ.filter (fun x => ¬ d x ∣ m/p)
    calc
      _ ≤ U.card * m.factorization p := Nat.mul_le_mul_right _ (hs p hp hpm)
      _ = ∑ _x ∈ U, m.factorization p := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ x ∈ U, (d x).factorization p :=
        sum_le_sum fun x hx => full_factor hm (hd x) hp hpm (mem_filter.mp hx).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun _ _ _ => Nat.zero_le _)

end Seventeen

end

section

namespace Seventeen
open Finset Equiv
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem minimum_support (h : Perm V) (ho : 1 < orderOf h) :
    ∃ m ≤ orderOf h, h^m ≠ 1 ∧
      (orderOf h)^(h^m).support.card ∣ ∏ x, orderOf (h.cycleOf x) := by
  let B := (range (orderOf h + 1)).filter fun i => h^i ≠ 1
  have h₁ : h ≠ 1 := by
    intro he
    rw [he,orderOf_one] at ho
    exact lt_irrefl _ ho
  have hb : 1 ∈ B := mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [pow_one]⟩
  obtain ⟨m,hm,hmin⟩ := exists_min_image B (fun i => (h^i).support.card) ⟨1,hb⟩
  obtain ⟨hm₀,hm₁⟩ := mem_filter.mp hm
  refine ⟨m,Nat.le_of_lt_succ (mem_range.mp hm₀),hm₁,
    order_prod_dvd _ (by omega) (period_dvd h) ?_⟩
  intro p hp hpm
  have hq : 0 < orderOf h / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpm) hp.pos
  have hu : orderOf h / p < orderOf h := Nat.div_lt_self (by omega) hp.one_lt
  have hn : h^(orderOf h / p) ≠ 1 := by
    intro hh
    exact hu.not_ge (Nat.le_of_dvd hq (orderOf_dvd_iff_pow_eq_one.mpr hh))
  have hmem : orderOf h / p ∈ B := mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩
  have he : (h^(orderOf h / p)).support =
      univ.filter (fun x => ¬ orderOf (h.cycleOf x) ∣ orderOf h / p) := by
    ext x
    simp only [Perm.mem_support,ne_eq,power_fixes,mem_filter,mem_univ,true_and]
  rw [← he]
  exact hmin _ hmem

theorem small_support_power (h : Perm V) (r : ℕ) (hn : 2 ≤ Fintype.card V)
    (ho : (Fintype.card V)^r < orderOf h) :
    ∃ m ≤ orderOf h, h^m ≠ 1 ∧ r*(h^m).support.card < Fintype.card V := by
  have hn₀ : 0 < Fintype.card V := by omega
  have h₁ : 1 < orderOf h := lt_of_le_of_lt (one_le_pow₀ (by omega : 1 ≤ Fintype.card V) (n := r)) ho
  obtain ⟨m,hm,he,hdiv⟩ := minimum_support h h₁
  have hpos : 0 < ∏ x, orderOf (h.cycleOf x) :=
    prod_pos fun _ _ => orderOf_pos _
  have hu : (orderOf h)^(h^m).support.card ≤ (Fintype.card V)^Fintype.card V := by
    refine le_trans (Nat.le_of_dvd hpos hdiv) ?_
    calc
      _ ≤ ∏ _ : V, Fintype.card V :=
        prod_le_prod (s := univ) (fun x _ => period_le h x)
      _ = _ := by rw [prod_const,card_univ]
  refine ⟨m,hm,he,?_⟩
  have hs : (h^m).support.card ≠ 0 := by
    intro hz
    exact he (Perm.support_eq_empty_iff.mp (card_eq_zero.mp hz))
  have hl := Nat.pow_lt_pow_left ho hs
  by_contra! hh
  rw [← pow_mul] at hl
  exact hl.not_ge (hu.trans (Nat.pow_le_pow_right hn₀ hh))

end Seventeen

end

section

namespace Seventeen
open Finset Equiv
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem equal_periods (h : Perm V) (m K : ℕ)
    (hn : K^2 < Fintype.card V - (h^m).support.card) :
    ∃ d : ℕ, 0 < d ∧ d ≤ Fintype.card V ∧ d ∣ m ∧
      ∃ U : Finset V, K < U.card ∧
        ∀ x ∈ U, x ∉ (h^m).support ∧ orderOf (h.cycleOf x) = d := by
  let T := (h^m).supportᶜ
  let f (x : V) := orderOf (h.cycleOf x)
  let C (d : ℕ) := T.filter fun x => f x = d
  obtain ⟨d,hd⟩ : ∃ d, K < (C d).card := by
    by_contra! hsmall
    have hl (x : V) (hx : x ∈ T) : f x ∈ Icc 1 K :=
      mem_Icc.mpr ⟨orderOf_pos _,(period_class h m x (mem_compl.mp hx)).trans (hsmall (f x))⟩
    have hc : T.card ≤ K^2 := by
      calc
        _ = ∑ d ∈ Icc 1 K, (C d).card := by
          unfold C
          rw [sum_card_fiberwise_eq_card_filter T (Icc 1 K) f,filter_eq_self.mpr hl]
        _ ≤ ∑ _d ∈ Icc 1 K, K := sum_le_sum fun d _ => hsmall d
        _ = _ := by rw [sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,pow_two]
    exact hn.not_ge (by simpa only [T,card_compl] using hc)
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_le K |>.trans_lt hd)
  obtain ⟨hx',he⟩ := mem_filter.mp hx
  have hfix := (power_fixes h x m).mp (Perm.notMem_support.mp (mem_compl.mp hx'))
  change orderOf (h.cycleOf x) = d at he
  refine ⟨d,he ▸ orderOf_pos _,he ▸ period_le h x,he ▸ hfix,C d,hd,?_⟩
  intro y hy
  obtain ⟨hy',he'⟩ := mem_filter.mp hy
  exact ⟨mem_compl.mp hy',he'⟩

end Seventeen

end

section

namespace Seventeen
open Finset Equiv WordBall
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {U T : Finset V} {R c : ℕ} {h : Perm V}

theorem word_power (hh : h ∈ ball S R) (m : ℕ) : h^m ∈ ball S (R*m) := by
  induction m with
  | zero => rw [pow_zero]; exact one_mem S _
  | succ m ih =>
    rw [pow_succ,Nat.mul_succ]
    exact mul_mem ih hh

theorem reduce_power (h : Perm V) (x : V) (m a : ℕ)
    (hx : orderOf (h.cycleOf x) ∣ a) : (h^(m % a)) x = (h^m) x := by
  have hf := (power_fixes h x (a*(m/a))).mpr (hx.trans (dvd_mul_right _ _))
  calc
    _ = (h^(m % a) * h^(a*(m/a))) x := by rw [Perm.mul_apply,hf]
    _ = _ := by rw [← pow_add,Nat.mod_add_div]

lemma period_product_bound (h : Perm V) (B : Finset V)
    (hb : B.card ≤ 3) (hn : 0 < Fintype.card V) :
    (∏ z ∈ B, orderOf (h.cycleOf z)) ≤ (Fintype.card V)^3 := by
  calc
    _ ≤ ∏ _z ∈ B, Fintype.card V := Finset.prod_le_prod (fun z _ => period_le h z)
    _ = (Fintype.card V)^B.card := prod_const _
    _ ≤ _ := Nat.pow_le_pow_right hn hb

theorem short_power (h : Perm V) (m : ℕ) (x : V)
    (hu : U.Nonempty) (hc : ∀ z ∈ U, orderOf (h.cycleOf z) = c)
    (ht : (T \ U).card ≤ 3) :
    ∃ q ≤ (Fintype.card V)^5, (h^q) x = (h^m) x ∧
      ∀ z ∈ T, (h^q) z = (h^m) z := by
  let a := orderOf (h.cycleOf x) * c * ∏ z ∈ T \ U, orderOf (h.cycleOf z)
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  obtain ⟨u,hu'⟩ := hu
  have hc' : 0 < c := by rw [← hc u hu']; exact orderOf_pos _
  have hc'' : c ≤ Fintype.card V := by rw [← hc u hu']; exact period_le h u
  have hp : 0 < a := mul_pos (mul_pos (orderOf_pos _) hc')
    (prod_pos fun _ _ => orderOf_pos _)
  have ha : a ≤ (Fintype.card V)^5 := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul (period_le h x) hc'')
      (period_product_bound h _ ht hn)).trans_eq ?_
    ring
  refine ⟨m % a,(Nat.mod_lt _ hp).le.trans ha,reduce_power h x m a ?_,?_⟩
  · exact (dvd_mul_right _ c).trans (dvd_mul_right _ _)
  · intro z hz
    apply reduce_power
    by_cases hu'' : z ∈ U
    · rw [hc z hu'']
      exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
    · exact (dvd_prod_of_mem (fun y => orderOf (h.cycleOf y)) (mem_sdiff.mpr ⟨hz,hu''⟩)).trans
        (dvd_mul_left _ _)

theorem short_move (hh : h ∈ ball S R) (m : ℕ) (x : V)
    (hu : U.Nonempty) (hc : ∀ z ∈ U, orderOf (h.cycleOf z) = c)
    (hs : Disjoint T (h^m).support) (ht : (T \ U).card ≤ 3) :
    ∃ b ∈ ball S (R * (Fintype.card V)^5), b x = (h^m) x ∧ ∀ z ∈ T, b z = z := by
  obtain ⟨q,hq,hx,hf⟩ := short_power h m x hu hc ht
  exact ⟨h^q,ball_mono (Nat.mul_le_mul_left R hq) (word_power hh q),hx,
    fun z hz => (hf z hz).trans (Perm.notMem_support.mp (disjoint_left.mp hs hz))⟩

end Seventeen

end

section

namespace Seventeen
open WordBall Sixteen Real

theorem tuple_room {n : ℕ} {C : ℝ} (hL : 100000000 ≤ log n)
    (hc : 0 < C) (hu : C+1 ≤ log n) : 2*⌈C*log n⌉₊^2 ≤ n := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := Sixteen.two_le n hL; omega)
  have h₀ : 0 < log n := by linarith only [hL]
  have he : (⌈C*log n⌉₊:ℝ) ≤ log n^2 := by
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ C*log n),
      mul_le_mul_of_nonneg_right hu h₀.le,hL]
  have hh := (threshold n hL).2.1.trans
    ((rpow_le_rpow_of_exponent_le hn (by norm_num : (1:ℝ)/10000 ≤ 1)).trans_eq (rpow_one _))
  exact_mod_cast (show 2*(⌈C*log n⌉₊:ℝ)^2 ≤ n by
    linarith only [hh,pow_le_pow_left₀ (Nat.cast_nonneg _) he 2,pow_nonneg h₀.le 4])

end Seventeen

namespace WordBall
open Seventeen Sixteen Real Equiv

end WordBall

end

section

namespace Diameter
open Real WordBall Equiv Seventeen

noncomputable def size (n : ℕ) (A : ℝ) : ℝ := exp (A*log n*log (log n))
noncomputable def radius (n W : ℕ) (A : ℝ) : ℕ := ⌊(W:ℝ)*size n A⌋₊

variable {n M R W : ℕ} {A B : ℝ}

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}

def Covers (S : Finset (Perm V)) (W : ℕ) : Prop :=
  ∀ g ∈ alternatingGroup V, g ∈ ball S W

lemma Covers.mono (h : Covers S W) (hR : W ≤ R) : Covers S R :=
  fun g hg => ball_mono hR (h g hg)

lemma Covers.subset {T : Finset (Perm V)} (h : Covers S W) (hs : S ⊆ T) : Covers T W := by
  intro g hg
  obtain ⟨l,hl,hw,hg⟩ := mem_ball.mp (h g hg)
  exact mem_ball.mpr ⟨l,fun z hz => hs (hl z hz),hw,hg⟩

end Diameter

end

section

namespace Seventeen
open Real WordBall Sixteen LowDegree Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Equiv.Perm V)} {k W : ℕ}

theorem Routes.card_lower (h : Routes S k W) (hk : k ≤ Fintype.card V) :
    (Fintype.card V-k)^k ≤ (ball S W).card := by
  have hp : 0 < Fintype.card (Tuple V k) := by
    rw [label_card,Nat.descFactorial_pos]
    exact hk
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hp
  have hf : Function.Surjective (fun g : ↥(ball S W) => onTuple k g.val x) := by
    intro y
    obtain ⟨g,hg,he⟩ := h x y
    exact ⟨⟨g,hg⟩,he⟩
  have hcard := Fintype.card_le_of_surjective _ hf
  rw [Fintype.card_coe,label_card] at hcard
  exact (Nat.pow_le_pow_left (by omega : Fintype.card V-k ≤ Fintype.card V+1-k) k).trans
    ((Nat.pow_sub_le_descFactorial _ _).trans hcard)

theorem route_lower_log {n k : ℕ} {H : ℝ}
    (hn : 9 ≤ n) (hk : 2*k ≤ n)
    (ht : (2*H+2)*log n ≤ k) :
    H*log n*log n ≤ log (((n-k)^k:ℕ):ℝ) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hl := log_nonneg hn'
  have h₂ : (n:ℝ) ≤ ((n-k:ℕ):ℝ)^2 := by
    exact_mod_cast (show n ≤ (n-k)^2 by
      have hm : 2 ≤ n-k := by omega
      have hu : n ≤ 2*(n-k) := by omega
      nlinarith only [hm,hu])
  have hd := log_le_log (zero_lt_one.trans_le hn') h₂
  rw [log_pow] at hd
  rw [Nat.cast_pow,log_pow]
  push_cast at hd
  linarith only [mul_le_mul_of_nonneg_right ht hl,
    mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) k),sq_nonneg (log n)]

theorem Routes.exponent_lower {H : ℝ} (h : Routes S k W)
    (hn : 9 ≤ Fintype.card V) (hk : 2*k ≤ Fintype.card V)
    (ht : (2*H+2)*log (Fintype.card V) ≤ k) :
    H*log (Fintype.card V) ≤ exponent S W := by
  have h₀ : 0 < (Fintype.card V-k)^k := Nat.pow_pos (by omega)
  have h₁ : (1:ℝ) < Fintype.card V := by exact_mod_cast (show 1 < Fintype.card V by omega)
  apply (le_div_iff₀ (log_pos h₁)).mpr
  exact (route_lower_log hn hk ht).trans (log_le_log (Nat.cast_pos.mpr h₀)
    (Nat.cast_le.mpr (h.card_lower (by omega))))

end Seventeen

end

section

namespace Diameter
open Real WordBall Sixteen Seventeen Equiv
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {W : ℕ} {A H : ℝ}

def Criterion (S : Finset (Perm V)) (H A : ℝ) : Prop :=
  ∀ W : ℕ, 1 ≤ W → H*log (Fintype.card V) ≤ exponent S W →
    Covers S (radius (Fintype.card V) W A)

end Diameter

end

section

namespace Diameter
open Real WordBall Sixteen Equiv
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {A H B : ℝ}

def TwoScales (n₀ : ℕ) : Prop :=
  ∀ {X : Type u} [Fintype X] [DecidableEq X] (T : Finset (Perm X)),
    let n := Fintype.card X
    n₀ ≤ n → (∀ g ∈ T, g⁻¹ ∈ T) → Subgroup.closure (T : Set (Perm X)) = alternatingGroup X →
    T.card ≤ n^3 → ∀ R : ℝ, 10^20*log n*log (log n) ≤ R →
      let M := ⌊exp R⌋₊
      ¬ Covers T (M^40) → (∀ g ∈ ball T M, orderOf g ≤ n^2) →
      (R*log n)/2000 ≤ log (ball T (M^11)).card

noncomputable def totalCost (B H A : ℝ) : ℝ :=
  max (40*B) (max (11*B+A) (B+((23+2*(2*H+2))+(400+A))))

end Diameter

end

section

namespace Diameter
open Real

lemma log_three : 1 < log 3 :=
  (lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 3)).mpr exp_one_lt_three

lemma positive_logs {n : ℕ} (hn : 3 ≤ n) :
    1 < log n ∧ 0 < log (log n) := by
  have hl := log_three.trans_le
    (log_le_log (by norm_num : (0:ℝ) < 3) (by exact_mod_cast hn : (3:ℝ) ≤ n))
  exact ⟨hl,log_pos hl⟩

noncomputable def smallCost (N : ℕ) : ℝ :=
  (N.factorial:ℝ)/(log 3*log (log 3))

end Diameter

end

section

namespace WordBall
open Equiv Finset SimpleGraph
open scoped Pointwise
variable {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {W : ℕ}

def cayleyGraph (S : Finset (Perm V)) : SimpleGraph (alternatingGroup V) :=
  SimpleGraph.mulCayley {a : alternatingGroup V | a.val ∈ S}

theorem cayleyGraph_adj (x y : alternatingGroup V) :
    (cayleyGraph S).Adj x y ↔ x ≠ y ∧ x.val⁻¹ * y.val ∈ S ∪ S⁻¹ := by
  rw [cayleyGraph,mulCayley_adj,mem_union,mem_inv',mul_inv_rev,inv_inv]
  rfl

theorem letter_mem (hS : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    {a : Perm V} (ha : a ∈ S ∪ S⁻¹) : a ∈ alternatingGroup V := by
  rw [← hS]
  rcases mem_union.mp ha with h|h
  · exact Subgroup.subset_closure h
  · obtain ⟨b,hb,rfl⟩ := mem_inv.mp h
    exact Subgroup.inv_mem _ (Subgroup.subset_closure hb)

theorem word_edist (hS : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    (x y : alternatingGroup V) (l : List (Perm V))
    (hl : ∀ a ∈ l, a ∈ S ∪ S⁻¹) (hp : l.prod = x.val⁻¹ * y.val) :
    (cayleyGraph S).edist x y ≤ l.length := by
  induction l generalizing x with
  | nil =>
    have he : x = y := Subtype.ext (inv_mul_eq_one.mp hp.symm)
    simp [he]
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    let z : alternatingGroup V := x * ⟨a,letter_mem hS ha⟩
    have hu : (cayleyGraph S).edist x z ≤ 1 := by
      rw [edist_le_one_iff_adj_or_eq]
      exact or_iff_not_imp_right.mpr fun h => (cayleyGraph_adj _ _).mpr
        ⟨h,by change x.val⁻¹ * (x.val*a) ∈ _; rwa [inv_mul_cancel_left]⟩
    have hv : l.prod = z.val⁻¹ * y.val := by
      change l.prod = (x.val * a)⁻¹ * y.val
      rw [mul_inv_rev,mul_assoc,← hp,List.prod_cons,inv_mul_cancel_left]
    refine (SimpleGraph.edist_triangle (v := z)).trans ?_
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_comm (l.length : ℕ∞)]
    exact add_le_add hu (ih z (fun b hb => hl b (List.mem_cons_of_mem _ hb)) hv)

theorem cayleyGraph_edist_le_of_mem_ball
    (hS : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    (x y : alternatingGroup V) (h : x.val⁻¹ * y.val ∈ ball (S ∪ S⁻¹) W) :
    (cayleyGraph S).edist x y ≤ W := by
  obtain ⟨l,hl,hW,hp⟩ := mem_ball.mp h
  exact (word_edist hS x y l hl hp).trans (Nat.cast_le.mpr hW)

theorem cayleyGraph_ediam_le
    (hS : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    (hc : ∀ g ∈ alternatingGroup V, g ∈ ball (S ∪ S⁻¹) W) :
    (cayleyGraph S).ediam ≤ W :=
  ediam_le_of_edist_le fun x y =>
    cayleyGraph_edist_le_of_mem_ball hS x y (hc _ (x⁻¹ * y).property)

theorem cayleyGraph_connected_diam_le
    (hS : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    (hc : ∀ g ∈ alternatingGroup V, g ∈ ball (S ∪ S⁻¹) W) :
    (cayleyGraph S).Connected ∧ (cayleyGraph S).diam ≤ W := by
  have he := cayleyGraph_ediam_le hS hc
  refine ⟨connected_of_ediam_ne_top ((he.trans_lt (ENat.natCast_lt_top W)).ne),?_⟩
  simpa only [SimpleGraph.diam,ENat.toNat_natCast] using ENat.toNat_le_toNat he (by simp)

end WordBall

end

section

namespace WordBall
open Equiv SimpleGraph
open scoped Pointwise
variable {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {W : ℕ} {x y : alternatingGroup V}

theorem walk_mem (p : (cayleyGraph S).Walk x y) :
    x.val⁻¹ * y.val ∈ ball (S ∪ S⁻¹) p.length := by
  induction p with
  | nil =>
    rw [inv_mul_cancel]
    exact one_mem _ _
  | @cons x z y h p ih =>
    have hs : x.val⁻¹ * z.val ∈ ball (S ∪ S⁻¹) 1 := by
      have ha := ((cayleyGraph_adj _ _).mp h).2
      refine mem_ball.mpr ⟨[x.val⁻¹ * z.val],?_,le_rfl,by simp⟩
      intro a ha'
      rwa [List.mem_singleton.mp ha']
    have ht := mul_mem hs ih
    rw [mul_assoc,mul_inv_cancel_left] at ht
    rw [Walk.length_cons,add_comm]
    exact ht

theorem cayleyGraph_mem_ball_of_edist_le
    (h : (cayleyGraph S).edist x y ≤ W) : x.val⁻¹ * y.val ∈ ball (S ∪ S⁻¹) W := by
  obtain ⟨p,hp⟩ := exists_walk_of_edist_ne_top (h.trans_lt (ENat.natCast_lt_top _)).ne
  have hl : p.length ≤ W := Nat.cast_le.mp (hp.trans_le h)
  obtain ⟨l,ha,hw,he⟩ := mem_ball.mp (walk_mem p)
  exact mem_ball.mpr ⟨l,ha,hw.trans hl,he⟩

theorem cayleyGraph_coverage_iff
    (hS : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V) :
    (∀ g ∈ alternatingGroup V, g ∈ ball (S ∪ S⁻¹) W) ↔
      (cayleyGraph S).Connected ∧ (cayleyGraph S).diam ≤ W := by
  refine ⟨cayleyGraph_connected_diam_le hS,?_⟩
  rintro ⟨hc,hd⟩ g hg
  have he : (cayleyGraph S).ediam ≤ W := by
    rw [← natCast_diam_eq_ediam_iff.mpr (connected_iff_ediam_ne_top.mp hc)]
    exact Nat.cast_le.mpr hd
  have ht : (cayleyGraph S).edist 1 ⟨g,hg⟩ ≤ W := edist_le_ediam.trans he
  have hh : (1 : Perm V)⁻¹ * g ∈ ball (S ∪ S⁻¹) W := cayleyGraph_mem_ball_of_edist_le ht
  simpa only [inv_one,one_mul] using hh

end WordBall

end

section

namespace GroupGrowth
open Finset Equiv
noncomputable section
variable {G : Type*} [Group G]

def left : G →* Perm G where
  toFun := Equiv.mulLeft
  map_one' := by ext x; exact one_mul x
  map_mul' g h := by ext x; exact mul_assoc g h x

@[simp] lemma left_apply (g x : G) : left g x = g*x := rfl

theorem left_injective : Function.Injective (left : G →* Perm G) := by
  intro g h he
  simpa using congrArg (fun p : Perm G => p 1) he

def spells (S : Finset G) (W : ℕ) (g : G) : Prop :=
  ∃ l : List G, (∀ a ∈ l, a ∈ S) ∧ l.length ≤ W ∧ l.prod = g

variable [Fintype G]

def words (S : Finset G) (W : ℕ) : Finset G := by
  classical
  exact univ.filter (spells S W)

variable {S : Finset G} {g : G} {W : ℕ}

@[simp] theorem mem_words : g ∈ words S W ↔ spells S W g := by
  classical
  simp [words]

theorem words_mono {R : ℕ} (h : W ≤ R) : words S W ⊆ words S R := by
  intro x hx
  obtain ⟨l,hl,hw,he⟩ := mem_words.mp hx
  exact mem_words.mpr ⟨l,hl,hw.trans h,he⟩

variable [DecidableEq G]

def T (S : Finset G) : Finset (Perm G) := S.image left

theorem symmetric (hs : ∀ g ∈ S, g⁻¹ ∈ S) : ∀ p ∈ T S, p⁻¹ ∈ T S := by
  intro p hp
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hp
  exact mem_image.mpr ⟨g⁻¹,hs g hg,map_inv left g⟩

lemma lift_letters (l : List (Perm G)) (hl : ∀ p ∈ l, p ∈ T S) :
    ∃ u : List G, (∀ g ∈ u, g ∈ S) ∧ u.map left = l := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons p l ih =>
    obtain ⟨g,hg,rfl⟩ := mem_image.mp (hl p List.mem_cons_self)
    obtain ⟨u,hu,rfl⟩ := ih fun a ha => hl a (List.mem_cons_of_mem _ ha)
    refine ⟨g::u,?_,rfl⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hg
    · exact hu a ha

theorem image_words (S : Finset G) (W : ℕ) :
    (words S W).image left = WordBall.ball (T S) W := by
  ext p
  constructor
  · intro hp
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hp
    obtain ⟨l,hl,hk,rfl⟩ := mem_words.mp hg
    refine WordBall.mem_ball.mpr ⟨l.map left,?_,by simpa using hk,(map_list_prod left l).symm⟩
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact mem_image_of_mem _ (hl x hx)
  · intro hp
    obtain ⟨l,hl,hk,rfl⟩ := WordBall.mem_ball.mp hp
    obtain ⟨u,hu,rfl⟩ := lift_letters l hl
    exact mem_image.mpr ⟨u.prod,mem_words.mpr ⟨u,hu,by simpa using hk,rfl⟩,map_list_prod left u⟩

@[simp] theorem left_mem_ball : left g ∈ WordBall.ball (T S) W ↔ g ∈ words S W := by
  rw [← image_words]
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := mem_image.mp h
    rwa [← left_injective he]
  · exact mem_image_of_mem _

end
end GroupGrowth

end

section

namespace GroupGrowth
open Finset Equiv LowDegree
noncomputable section
variable {G : Type*} [Group G]

abbrev H (G : Type*) [Group G] := (left : G →* Perm G).range

lemma mem_H {p : Perm G} : p ∈ H G ↔ ∃ g, left g = p := MonoidHom.mem_range

lemma left_mem_H (g : G) : left g ∈ H G := mem_H.mpr ⟨g,rfl⟩

def regularEquiv (G : Type*) [Group G] : G ≃ ↥(H G) where
  toFun g := ⟨left g,left_mem_H g⟩
  invFun p := p.val 1
  left_inv g := by simp
  right_inv p := by
    obtain ⟨g,hg⟩ := mem_H.mp p.property
    apply Subtype.ext
    change left (p.val 1) = p.val
    rw [← hg,left_apply,mul_one]

variable [Fintype G] [DecidableEq G] {S : Finset G} {W : ℕ} {p : Perm G}

lemma closure_T (hg : Subgroup.closure (S : Set G) = ⊤) :
    Subgroup.closure (T S : Set (Perm G)) = H G := by
  rw [T,coe_image,← MonoidHom.map_closure,hg,H,MonoidHom.range_eq_map]

lemma ball_mem_H (hp : p ∈ WordBall.ball (T S) W) : p ∈ H G := by
  rw [← image_words] at hp
  obtain ⟨g,_,rfl⟩ := mem_image.mp hp
  exact left_mem_H g

lemma ball_iff_H (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hg : Subgroup.closure (S : Set G) = ⊤) :
    p ∈ WordBall.ball (T S) (Fintype.card G) ↔ p ∈ H G := by
  refine ⟨ball_mem_H,?_⟩
  intro hp
  have hc : p ∈ Subgroup.closure (T S : Set (Perm G)) := by rwa [closure_T hg]
  let e : Tuple G 1 := ⟨fun _ => 1,fun _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨a,ha,he⟩ := Sixteen.short_path (symmetric hs) e p hc
  have he' : a 1 = p 1 := DFunLike.congr_fun he 0
  have hap : a = p := by
    obtain ⟨x,hx⟩ := mem_H.mp (ball_mem_H ha)
    obtain ⟨y,hy⟩ := mem_H.mp hp
    rw [← hx,← hy,left_apply,left_apply,mul_one,mul_one] at he'
    rw [← hx,← hy,he']
  rw [hap,WordBall.label_card,Nat.descFactorial_one] at ha
  exact ha

theorem short (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hg : Subgroup.closure (S : Set G) = ⊤)
    (g : G) : g ∈ words S (Fintype.card G) :=
  left_mem_ball.mp ((ball_iff_H hs hg).mpr (left_mem_H g))

end
end GroupGrowth

end

section

namespace GroupGrowth
open Finset Equiv
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {S : Finset G}

def diameter (S : Finset G) : ℕ := by
  classical
  exact if h : ∃ r, ∀ x : G, x ∈ words S r then Nat.find h else 0

theorem diameter_le_iff (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hg : Subgroup.closure (S : Set G) = ⊤)
    {r : ℕ} : diameter S ≤ r ↔ ∀ x : G, x ∈ words S r := by
  classical
  have he : ∃ r, ∀ x : G, x ∈ words S r := ⟨Fintype.card G,short hs hg⟩
  rw [diameter,dite_eq_left he]
  exact ⟨fun hr x => words_mono hr (Nat.find_spec he x),Nat.find_min' he⟩

end
end GroupGrowth

end

end BabaiDiameter

namespace BabaiDiameter

section

namespace Twenty.Tail
open Finset Real
open scoped RealInnerProductSpace
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D d : ℕ} {h u : ℝ}

theorem inv_pow (D k : ℕ) : (D:ℝ)^(-(k:ℝ)) = 1/(D:ℝ)^k := by
  rw [rpow_neg (by positivity),rpow_natCast,one_div]

end Twenty.Tail

end

section

namespace GroupGrowth
open SimpleGraph
variable {G : Type*} [Group G] {S : Finset G} {x y : G} {r : ℕ}

theorem prod_edist (x : G) (l : List G) (hl : ∀ a ∈ l, a ∈ S) :
    (mulCayley (S : Set G)).edist x (x * l.prod) ≤ l.length := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    have h : (mulCayley (S : Set G)).edist x (x*a) ≤ 1 := by
      rw [edist_le_one_iff_adj_or_eq]
      exact or_iff_not_imp_right.mpr fun hne =>
        (mulCayley_adj' _ _ _).mpr ⟨hne,a,hl a List.mem_cons_self,Or.inl rfl⟩
    rw [List.prod_cons,← mul_assoc,List.length_cons,Nat.cast_succ,add_comm]
    exact (SimpleGraph.edist_triangle (v := x*a)).trans
      (add_le_add h (ih _ fun c hc => hl c (List.mem_cons_of_mem a hc)))

theorem walk_spells (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (p : (mulCayley (S : Set G)).Walk x y) : spells S p.length (x⁻¹ * y) := by
  induction p with
  | nil => exact ⟨[],by simp⟩
  | @cons x z y h p ih =>
    have hz : x⁻¹ * z ∈ S := by
      rcases ((mulCayley_adj _ _ _).mp h).2 with ha|ha
      · exact ha
      · simpa only [mul_inv_rev,inv_inv] using hs _ ha
    obtain ⟨l,hl,hk,he⟩ := ih
    refine ⟨x⁻¹*z :: l,?_,?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact hz
      · exact hl a ha
    · rw [List.length_cons,Walk.length_cons]
      exact Nat.succ_le_succ hk
    · rw [List.prod_cons,he,mul_assoc,mul_inv_cancel_left]

variable [Fintype G]

theorem cayley_edist_le_iff (hs : ∀ g ∈ S, g⁻¹ ∈ S) (x y : G) :
    (mulCayley (S : Set G)).edist x y ≤ r ↔ x⁻¹ * y ∈ words S r := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := exists_walk_of_edist_ne_top (h.trans_lt (ENat.natCast_lt_top _)).ne
    exact words_mono (Nat.cast_le.mp (hp.trans_le h)) (mem_words.mpr (walk_spells hs p))
  · intro h
    obtain ⟨l,hl,hk,he⟩ := mem_words.mp h
    have hu := prod_edist x l hl
    rw [he,mul_inv_cancel_left] at hu
    exact hu.trans (Nat.cast_le.mpr hk)

variable [DecidableEq G]

theorem cayley_connected (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hg : Subgroup.closure (S : Set G) = ⊤) : (mulCayley (S : Set G)).Connected := by
  have h : (mulCayley (S : Set G)).ediam ≤ Fintype.card G :=
    ediam_le_of_edist_le fun x y => (cayley_edist_le_iff hs x y).mpr (short hs hg _)
  exact connected_of_ediam_ne_top (h.trans_lt (ENat.natCast_lt_top _)).ne

theorem cayley_dist_le_iff (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hg : Subgroup.closure (S : Set G) = ⊤) (x y : G) :
    (mulCayley (S : Set G)).dist x y ≤ r ↔ x⁻¹*y ∈ words S r := by
  rw [← cayley_edist_le_iff hs,← (cayley_connected hs hg x y).coe_dist_eq_edist,
    Nat.cast_le]

theorem mem_words_iff_dist (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hg : Subgroup.closure (S : Set G) = ⊤) {g : G} :
    g ∈ words S r ↔ (mulCayley (S : Set G)).dist 1 g ≤ r := by
  rw [cayley_dist_le_iff hs hg,inv_one,one_mul]

theorem diameter_eq_cayley_diam (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hg : Subgroup.closure (S : Set G) = ⊤) :
    diameter S = (mulCayley (S : Set G)).diam := by
  apply le_antisymm
  · apply (diameter_le_iff hs hg).mpr
    intro g
    exact (mem_words_iff_dist hs hg).mpr
      (dist_le_diam (connected_iff_ediam_ne_top.mp (cayley_connected hs hg)))
  · obtain ⟨x,y,h⟩ := exists_dist_eq_diam (G := mulCayley (S : Set G))
    rw [← h,cayley_dist_le_iff hs hg]
    exact (diameter_le_iff hs hg).mp le_rfl _

end GroupGrowth

end

section

namespace Decompose
open Finset LowDegree PrefixMixing MatrixTransfer Conjugation HarmonicFill
variable {V : Type*} [Fintype V] [DecidableEq V] {r s : ℕ}

def subtuple (x : Tuple V r) (S : Finset (Fin r)) : Tuple V S.card :=
  (S.orderEmbOfFin rfl).toEmbedding.trans x

noncomputable def indices (S : Finset (Fin r)) : Equiv.Perm (Fin S.card) :=
  (order S).trans (S.orderIsoOfFin rfl).toEquiv.symm

end Decompose

end

section

namespace Hexagon.Batch
open Finset Five Four Four.Grow
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {I : Type} [Fintype I] [DecidableEq I]

abbrev Edges (V : Type) := Finset (V × V)

def join (A : I → Edges V) : Edges V := univ.biUnion A

omit [Fintype V] [DecidableEq I] in
lemma join_upper (A : I → Edges V) (e : V × V) :
    bit (join A) e ≤ ∑ i, bit (A i) e := by
  by_cases h : e ∈ join A
  · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    rw [show bit (join A) e = bit (A i) e by simp [bit,h,hi]]
    exact single_le_sum (f:=fun j => bit (A j) e)
      (fun j _ => by unfold bit; split <;> norm_num) (mem_univ i)
  · rw [show bit (join A) e = 0 by simp [bit,h]]
    exact sum_nonneg fun _ _ => by unfold bit; split <;> norm_num

def hit (A B : Edges V) : ℝ := ∑ e, bit A e * bit B e

omit [Fintype V] in
lemma pair_le (A : I → Edges V) (e : V × V) :
    ∑ i, bit (A i) e ≤ bit (join A) e +
      ∑ i, ∑ j, if i = j then 0 else bit (A i) e*bit (A j) e := by
  let B := univ.filter fun i => e ∈ A i
  have hB : ∑ i, bit (A i) e = (B.card:ℝ) := by simp [B,bit]
  have h₂ (i j : I) :
      (if i = j then 0 else bit (A i) e*bit (A j) e) =
        bit (A i) e * bit (A j) e - (if i = j then bit (A i) e else 0) := by
    by_cases h : i = j
    · subst j
      unfold bit
      split_ifs <;> norm_num
    · simp [h]
  simp only [h₂,sum_sub_distrib,sum_ite_eq,mem_univ,↓reduceIte,← mul_sum,← sum_mul,hB]
  by_cases h : e ∈ join A
  · rw [show bit (join A) e = 1 by simp [bit,h]]
    linarith only [sq_nonneg ((B.card:ℝ)-1)]
  · have hb : B = ∅ := eq_empty_of_forall_notMem (fun i hi => h
      (mem_biUnion.mpr ⟨i,mem_univ _,(mem_filter.mp hi).2⟩))
    simp [bit,h,hb]

theorem join_lower (A : I → Edges V) :
    ∑ i, ((A i).card:ℝ) ≤ (join A).card + (∑ i, ∑ j, if i = j then 0 else hit (A i) (A j)) := by
  have h := sum_le_sum (s:=univ) fun e => fun _ => pair_le A e
  rw [sum_comm,sum_add_distrib,bit_sum] at h
  simp only [bit_sum] at h
  refine h.trans_eq ?_
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases hh : i = j <;> simp [hh,hit]

omit [Fintype V] [DecidableEq I] in
lemma join_lipschitz (A B : I → Edges V) (e f : V × V) :
    |bit (join A) e - bit (join B) f| ≤ ∑ i, |bit (A i) e - bit (B i) f| := by
  have h (C D : I → Edges V) (a b : V × V) :
      bit (join C) a - bit (join D) b ≤ ∑ i, |bit (C i) a-bit (D i) b| := by
    by_cases hb : b ∈ join D
    · refine le_trans ?_ (sum_nonneg (fun _ _ => abs_nonneg _))
      rw [show bit (join D) b = 1 by simp [bit,hb]]
      unfold bit
      split <;> norm_num
    · have hn (i : I) : b ∉ D i := fun hi => hb (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)
      rw [show bit (join D) b = 0 by simp [bit,hb],sub_zero]
      refine (join_upper C a).trans (sum_le_sum fun i _ => ?_)
      rw [show bit (D i) b = 0 by simp [bit,hn],sub_zero]
      exact le_abs_self _
  apply abs_sub_le_iff.mpr
  exact ⟨h A B e f,by simpa only [abs_sub_comm] using h B A f e⟩

omit [DecidableEq I] in
lemma join_degrees (A : I → Edges V) {D : ℝ}
    (hr : ∀ i, rowBound (A i) D) (hc : ∀ i x, col (A i) x ≤ D) :
    rowBound (join A) (Fintype.card I*D) ∧ ∀ x, col (join A) x ≤ Fintype.card I*D := by
  constructor
  · intro z
    have h := sum_le_sum (s:=univ) fun x _ => join_upper A (z,x)
    rw [sum_comm (f:=fun x i => bit (A i) (z,x))] at h
    have hh (i : I) : ∑ x, bit (A i) (z,x) ≤ D := by simpa [bit] using hr i z
    simpa [bit] using h.trans (sum_le_sum (s:=univ) fun i _ => hh i)
  · intro x
    have h := sum_le_sum (s:=univ) fun z _ => join_upper A (z,x)
    rw [sum_comm (f:=fun z i => bit (A i) (z,x))] at h
    simpa [col] using h.trans (sum_le_sum (s:=univ) fun i _ => hc i x)

end
end Hexagon.Batch

end

section

namespace Hexagon.Block
open Finset Law Equiv LowDegree Five Four Four.Grow
noncomputable section

def avg {I : Type} [Fintype I] (f : I → ℝ) : ℝ := (Fintype.card I:ℝ)⁻¹*∑ i, f i

section
variable {I K : Type} [Fintype I] [Fintype K]

lemma avg_mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i) (by positivity)

lemma avg_const [Nonempty I] (c : ℝ) : avg (fun _ : I => c) = c := by
  have hi : (Fintype.card I:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [avg,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hi,one_mul]

lemma avg_add (f g : I → ℝ) : avg (fun i => f i+g i) = avg f+avg g := by
  rw [avg,avg,avg,sum_add_distrib,mul_add]

lemma avg_sub (f g : I → ℝ) : avg (fun i => f i-g i) = avg f-avg g := by
  rw [avg,avg,avg,sum_sub_distrib,mul_sub]

lemma avg_mul (c : ℝ) (f : I → ℝ) : avg (fun i => c*f i) = c*avg f := by
  rw [avg,avg,← mul_sum,mul_left_comm]

lemma avg_sum (f : I → K → ℝ) : avg (fun i => ∑ k, f i k) = ∑ k, avg (fun i => f i k) := by
  simp only [avg,← mul_sum]
  rw [sum_comm]

lemma avg_upper [Nonempty I] {c : ℝ} {f : I → ℝ} (h : (∑ i, f i) ≤ c*Fintype.card I) :
    avg f ≤ c := by
  rw [avg,inv_mul_eq_div,div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  exact h

end
variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  {A : (J → V) → Finset (V × V)} {d a t : ℝ} {p : Prob V}

def disturbance (A : (J → V) → Finset (V × V)) (p : Prob V) :=
  avg fun P => p.E fun g => ∑ z, rowChange (A P) (A (g ∘ P)) g z

structure Quality (A : (J → V) → Finset (V × V)) (a d : ℝ) (ξ ν : Prob V) : Prop where
  row : ∀ P, rowBound (A P) d
  col : ∀ P x, Grow.col (A P) x ≤ d
  mass : (1-10*a)*Fintype.card V*d - 4*d^2 ≤ avg fun P => ((A P).card:ℝ)
  low : disturbance A ξ ≤ 1000*a^9*Fintype.card V*d
  high : disturbance A ν ≤ 1000*a^9*Fintype.card V*d

def nb (U : Finset V) (G : Finset (V × V)) := expandSet U G ∅

def advance [Nonempty V] (S : Scheme V) (A : (J → V) → Finset (V × V)) : Scheme V where
  I := S.I × (J → V)
  K := S.K ⊕ J
  w i := S.w i.1 * (Fintype.card (J → V):ℝ)⁻¹
  nn i := mul_nonneg (S.nn _) (by positivity)
  total := by
    have hp : (Fintype.card (J → V):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_left_comm (Fintype.card (J → V):ℝ),
      mul_inv_cancel₀ hp,mul_one,S.total]
  P i := Sum.elim (S.P i.1) i.2
  R Y := nb (S.R (Y ∘ Sum.inl)) (A (Y ∘ Sum.inr))
  U i := nb (S.U i.1) (A i.2)
  W i g := nb (S.W i.1 g) (A (g ∘ i.2))
  decode i g := by
    change nb (S.W i.1 g) (A (g ∘ i.2)) = nb (S.R (g ∘ S.P i.1)) (A (g ∘ i.2))
    rw [S.decode]
  action g := by
    obtain ⟨e,he⟩ := S.action g
    refine ⟨e.prodCongr (Equiv.arrowCongr (Equiv.refl J) g),fun i => ?_⟩
    exact ⟨congrArg (· * (Fintype.card (J → V):ℝ)⁻¹) (he i.1).1,
      congrArg (fun U => nb U (A (g ∘ i.2))) (he i.1).2⟩

end
end Hexagon.Block

end

section

namespace Hexagon
open Diameter Real WordBall Sixteen Seventeen Equiv
noncomputable section

def gain (n : ℕ) := log (2 + log (log n))
def budget (n : ℕ) (C : ℝ) := exp (C * log n * gain n)
def reach (n R : ℕ) (C : ℝ) := ⌊(R:ℝ)*budget n C⌋₊

variable {n N b : ℕ} {A C : ℝ}

end
end Hexagon

end

section

namespace Twenty.Tail.Wide
open Twenty.Tail
open Finset
open scoped RealInnerProductSpace
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D h k : ℝ} {d : ℕ}

theorem conditional (g : I → Prop) [DecidablePred g] (w b : I → ℝ) (Y Z : I → E)
    (hd : 1 ≤ d) (hD : 100 ≤ D) (hh : 1 ≤ h*D) (hk : h ≤ k)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hY : ∀ i, ‖Y i‖ ≤ b i) (hZ : ∀ i, ‖Z i‖ ≤ b i)
    (htail : (∑ i, if g i then 0 else w i * (1+b i^2)) ≤ D^(-9:ℝ))
    (hm : ‖∑ i, w i • Y i‖ ≤ D^(-10:ℝ))
    (hv : (d:ℝ)*h/2 - 3*D^(-10:ℝ) ≤ ∑ i, w i * ‖Z i‖^2)
    (hu : ∀ x : E, (∑ i, w i * ⟪x,Y i⟫^2) ≤ (6*k+3*D^(-10:ℝ))*‖x‖^2) :
    ∃ v : I → ℝ, (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 ∧
        (∀ i, v i ≠ 0 → g i) ∧ ‖∑ i, v i • Y i‖ ≤ D^(-8:ℝ) ∧
        2/5*((d:ℝ)*h) ≤ ∑ i, v i * ‖Z i‖^2 ∧
        ∀ x : E, (∑ i, v i * ⟪x,Y i⟫^2) ≤ 7*k*‖x‖^2 := by
  let s := univ.filter g
  let m := ∑ i ∈ s, w i
  let v := fun i => if g i then m⁻¹*w i else 0
  obtain ⟨h₁,h₂⟩ := retained_mass g hw ht b htail
  obtain ⟨hm₀,hm',hv',_⟩ := loss hd hD hh (m := m) h₁
  have hh' := hh.trans (mul_le_mul_of_nonneg_right hk (by linarith only [hD]))
  have hu' := (loss hd hD hh' (m := m) h₁).2.2.2
  have he (a : I → ℝ) : ∑ i, v i * a i = m⁻¹ * (∑ i ∈ s, w i * a i) := by
    unfold v s
    simp only [ite_mul,zero_mul,mul_assoc,← sum_filter,mul_sum]
  refine ⟨v,?_,?_,?_,?_,?_,?_⟩
  · intro i
    unfold v
    split
    · exact mul_nonneg (inv_nonneg.mpr hm₀.le) (hw i)
    · exact le_rfl
  · change (∑ i, if g i then m⁻¹*w i else 0) = 1
    rw [← sum_filter,← mul_sum]
    exact inv_mul_cancel₀ hm₀.ne'
  · intro i hi
    exact Classical.byContradiction fun h => hi (ite_eq_right h)
  · have hy : ∑ i, v i • Y i = m⁻¹ • (∑ i ∈ s, w i • Y i) := by
      unfold v s
      simp only [ite_smul,zero_smul,mul_smul,← sum_filter,smul_sum]
    rw [hy,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hm₀]
    exact (retained_mean g b Y hw hY htail hm).trans hm'
  · rw [he (fun i => ‖Z i‖^2),le_inv_mul_iff₀ hm₀]
    have hpos : 0 < h := pos_of_mul_pos_left (zero_lt_one.trans_le hh) (by positivity)
    have hb : m * (2/5*((d:ℝ)*h)) ≤ 2/5*((d:ℝ)*h) := mul_le_of_le_one_left
      (by positivity) h₂
    refine hb.trans ?_
    exact le_of_add_le_add_right (hv'.trans (hv.trans (retained_second g b Z hw hZ htail)))
  · intro x
    rw [he (fun i => ⟪x,Y i⟫^2),inv_mul_le_iff₀ hm₀,← mul_assoc]
    refine le_trans ?_ ((hu x).trans (mul_le_mul_of_nonneg_right hu' (sq_nonneg _)))
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i _ _ => mul_nonneg (hw i) (sq_nonneg _))

end Twenty.Tail.Wide

namespace Twenty.Tail.Wide
open Twenty.Tail
open Finset
open scoped RealInnerProductSpace
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D u h k : ℝ} {d : ℕ}

theorem restricted_sum {F : Type*} [AddCommMonoid F] (g : I → Prop)
    [DecidablePred g] (f : I → F) (hf : ∀ i, ¬g i → f i = 0) :
    ∑ i : univ.filter g, f i.val = ∑ i, f i := by
  rw [sum_coe_sort,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split
  · rfl
  · rename_i h
    exact (hf i h).symm

theorem condition (w C : I → ℝ) (Y : I → E) (P : E →L[ℝ] E)
    (hd : 1 ≤ d) (hD : 100 ≤ D) (hh : 1 ≤ h*D) (hk : h ≤ k)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (hp : ∀ x, ‖P x‖ ≤ ‖x‖)
    (htail : (∑ i, if C i ≤ D^(-400:ℝ) ∧ ‖Y i‖ ≤ u then 0 else w i * (1+‖Y i‖^2)) ≤ D^(-9:ℝ))
    (hm : ‖∑ i, w i • Y i‖ ≤ D^(-10:ℝ))
    (hv : (d:ℝ)*h/2 - 3*D^(-10:ℝ) ≤ ∑ i, w i * ‖P (Y i)‖^2)
    (hu : ∀ x : E, (∑ i, w i * ⟪x,P (Y i)⟫^2) ≤ (6*k+3*D^(-10:ℝ))*‖x‖^2) :
    ∃ (s : Finset I) (v : s → ℝ), (∀ a, 0 ≤ v a) ∧ ∑ a, v a = 1 ∧
        (∀ a : s, ‖Y a.val‖ ≤ u) ∧ (∀ a : s, C a.val ≤ D^(-400:ℝ)) ∧
        ‖∑ a, v a • P (Y a.val)‖ ≤ D^(-8:ℝ) ∧
        2/5*((d:ℝ)*h) ≤ ∑ a, v a * ‖P (Y a.val)‖^2 ∧
        ∀ x : E, (∑ a, v a * ⟪x,P (Y a.val)⟫^2) ≤ 7*k*‖x‖^2 := by
  let g := fun i => C i ≤ D^(-400:ℝ) ∧ ‖Y i‖ ≤ u
  have hm' : ‖∑ i, w i • P (Y i)‖ ≤ D^(-10:ℝ) := by
    simpa only [map_sum,map_smul] using (hp _).trans hm
  obtain ⟨v,hn,h₁,h₂,h₃,h₄,h₅⟩ := conditional g w (fun i => ‖Y i‖)
    (fun i => P (Y i)) (fun i => P (Y i)) hd hD hh hk hw ht
    (fun i => hp (Y i)) (fun i => hp (Y i)) htail hm' hv hu
  have hz (i) (hi : ¬g i) : v i = 0 := not_ne_iff.mp fun hv => hi (h₂ i hv)
  refine ⟨univ.filter g,fun a => v a.val,fun a => hn a.val,
    (restricted_sum g v hz).trans h₁,?_,?_,?_,?_,?_⟩
  · intro a
    exact (mem_filter.mp a.property).2.2
  · intro a
    exact (mem_filter.mp a.property).2.1
  · rw [restricted_sum g (fun i => v i • P (Y i)) (fun i hi => by rw [hz i hi,zero_smul])]
    exact h₃
  · rw [restricted_sum g (fun i => v i * ‖P (Y i)‖^2) (fun i hi => by rw [hz i hi,zero_mul])]
    exact h₄
  · intro x
    rw [restricted_sum g (fun i => v i * ⟪x,P (Y i)⟫^2) (fun i hi => by rw [hz i hi,zero_mul])]
    exact h₅ x

end Twenty.Tail.Wide

end

section

namespace Hexagon
open Real Diameter WordBall Equiv Sixteen Seventeen
variable {V : Type} [Fintype V] [DecidableEq V]

structure Ready (S : Finset (Perm V)) : Prop where
  symm : ∀ g ∈ S, g⁻¹ ∈ S
  gen : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V
  few : S.card ≤ (Fintype.card V)^3
  nine : Nine S
  degree : 10^16 ≤ Fintype.card V
  large : 100000000 ≤ log (Fintype.card V)

def Small (S : Finset (Perm V)) (W : ℕ) : Prop :=
  ∃ g ∈ ball S W, g ≠ 1 ∧ 100*g.support.card ≤ 51*Fintype.card V

def Volume (H A : ℝ) (n₀ : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)),
    let n := Fintype.card X
    n₀ ≤ n → Ready S → ∀ R : ℕ, 1 ≤ R → H*log n ≤ exponent S R →
      Covers S (reach n R A)

def LargeOrder (C : ℝ) (b n₀ : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)),
    let n := Fintype.card X
    n₀ ≤ n → Ready S → ∀ R : ℕ, 1 ≤ R →
    ∀ g ∈ ball S R, n^2 < orderOf g →
      Small S (R*n^b) ∨ Routes S ⌈C*log n⌉₊ (R*n^b)

def BoundedOrder (H : ℝ) (b n₀ : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)),
    let n := Fintype.card X
    n₀ ≤ n → Ready S → ¬ Covers S ((n^b)^40) →
    (∀ g ∈ ball S (n^b), orderOf g ≤ n^2) →
      H * (log n)^2 ≤ log (ball S (n^b)).card

set_option maxRecDepth 8192 in
theorem small_covers {S : Finset (Perm V)} (h : Ready S) {R : ℕ}
    (hr : 1 ≤ R) (ha : Small S R) : Covers S (R*(Fintype.card V)^400) := by
  obtain ⟨a,ha,hne,hsize⟩ := ha
  exact proposition_three h.symm h.nine h.degree R hr a ha hne hsize

theorem routes_give_volume {n : ℕ} {S : Finset (Perm V)} {H : ℝ}
    (hn : n = Fintype.card V) (h : Ready S) (hp : 0 < H)
    (hc : 2*H+3 ≤ log n) {W : ℕ}
    (ht : Routes S ⌈(2*H+2)*log n⌉₊ W) :
    H*log n ≤ exponent S W := by
  subst n
  have hl := h.large
  have hn := h.degree
  have hroom := tuple_room hl (by linarith only [hp] : 0 < 2*H+2) (by linarith only [hc])
  let k := ⌈(2*H+2)*log (Fintype.card V)⌉₊
  have hkn : 2*k ≤ Fintype.card V :=
    (Nat.mul_le_mul_left 2 (show k ≤ k^2 by nlinarith)).trans hroom
  exact ht.exponent_lower (by omega) hkn (Nat.le_ceil _)

end Hexagon

end

section

namespace Hexagon.Last
open Equiv WordBall LowDegree RestrictedQuotient Finset Real
variable {V : Type} [Fintype V] [DecidableEq V]
  {S : Finset (Perm V)} {R : ℕ}

theorem cap (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hn : 2 ≤ Fintype.card V)
    (h : ¬ Small S (12*R)) :
    exponent S R ≤ (((49*Fintype.card V+99)/100:ℕ):ℝ) := by
  let m := (49*Fintype.card V+99)/100
  have hm : m ≤ Fintype.card V := by unfold m; omega
  have hns : NoSmall S R := by
    intro g hg hne
    by_contra! he
    apply h
    refine ⟨g,ball_mono (by omega : 2*R ≤ 12*R) hg,hne,?_⟩
    rwa [show g.support = univ.filter (fun x => g x ≠ x) by ext; simp]
  obtain ⟨P⟩ : Nonempty (Tuple V m) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin]; exact hm)
  have hi : Function.Injective (fun a : ↥(ball S R) => onTuple m a.val P) := by
    intro a b hab
    by_contra hne
    have hb := agreements_lt hs hns a b hne
    have hr : univ.image P ⊆ agreements a.val b.val := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact mem_agreements.mpr (congrArg (fun t : Tuple V m => t i) hab)
    have hu := card_le_card hr
    rw [card_image_of_injective _ P.injective,card_univ,Fintype.card_fin] at hu
    unfold m at hu
    omega
  have hu := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_coe,label_card] at hu
  have hb : ((ball S R).card:ℝ) ≤ (Fintype.card V:ℝ)^m := by
    exact_mod_cast hu.trans (Nat.descFactorial_le_pow _ _)
  have hp : 0 < ((ball S R).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨1,one_mem S R⟩)
  have hn' : (1:ℝ) < Fintype.card V := by exact_mod_cast (by omega : 1 < Fintype.card V)
  apply (div_le_iff₀ (log_pos hn')).mpr
  simpa only [log_pow] using log_le_log hp hb

end Hexagon.Last

end

section

namespace Hexagon.Last
open Real

variable {c L δ T U : ℝ}

theorem loglog_gain (hc : 0 < c) (hL : 1 ≤ L) (ht : 0 < log T)
    (hp : 0 < T) (hu : log T ≤ L) (hg : T * (1 + c * (log T / L)) ≤ U) :
    log (log T) + c / (2+c) / L ≤ log (log U) := by
  have hl : 0 < L := zero_lt_one.trans_le hL
  let r := c / (2+c)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := (div_le_one (by positivity : 0 < 2+c)).mpr (by linarith)
  let z := c * (log T / L)
  have hz : 0 < z := by unfold z; positivity
  have hzc : z ≤ c := mul_le_of_le_one_right hc.le ((div_le_one hl).mpr hu)
  have hx : 2*r*(log T/L) ≤ log (1+z) := by
    refine le_trans ?_ (le_log_one_add_of_nonneg hz.le)
    calc
      _ = 2*z/(c+2) := by unfold z r; rw [add_comm c]; ring
      _ ≤ 2*z/(z+2) := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (add_le_add_left hzc _)
  have h₁ : log T * (1 + 2*r/L) ≤ log U := by
    have h := log_le_log (show 0 < T * (1+z) by positivity) hg
    rw [log_mul hp.ne' (by positivity)] at h
    calc
      _ = log T + 2*r*(log T/L) := by ring
      _ ≤ _ := (add_le_add_right hx _).trans h
  have h₂ : r/L ≤ log (1 + 2*r/L) := by
    refine le_trans ?_ (le_log_one_add_of_nonneg (by positivity : 0 ≤ 2*r/L))
    have hm : 2*r/L ≤ 2 := (div_le_iff₀ hl).mpr (by linarith only [hr',hL])
    calc
      _ = 2*(2*r/L)/4 := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith only [hm])
  have h := log_le_log (by positivity) h₁
  rw [log_mul ht.ne' (by positivity)] at h
  exact (add_le_add_right h₂ _).trans h

theorem stop (hc : 0 < c) (hL : 1 ≤ L) (hd : 0 < δ) (hd' : δ ≤ 1)
    (T : ℕ → ℝ) (Done : ℕ → Prop)
    (h₀ : exp (δ*L) ≤ T 0) (hu : ∀ j, T j ≤ exp L)
    (step : ∀ j, exp (δ*L) ≤ T j → ¬ Done j →
      T j * (1 + c * (log (T j) / L)) ≤ T (j+1)) :
    ∃ j : ℕ, (j:ℝ) ≤ ((2+c)/c)*L*log (1/δ) ∧ Done j := by
  let B := ((2+c)/c)*L*log (1/δ)
  let r := c/(2+c)/L
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hr : 0 < r := by unfold r; positivity
  have hb : 0 ≤ B := by
    have h := log_nonneg ((one_le_div hd).mpr hd')
    unfold B
    positivity
  have hid : log (δ*L) + B*r = log L := by
    unfold B r
    rw [log_mul hd.ne' hl.ne',one_div,log_inv]
    field_simp
    ring
  by_contra! h
  have bound (j : ℕ) (hj : j ≤ ⌊B⌋₊+1) :
      exp (δ*L) ≤ T j ∧ log (δ*L) + (j:ℝ)*r ≤ log (log (T j)) := by
    induction j with
    | zero =>
      refine ⟨h₀,?_⟩
      rw [Nat.cast_zero,zero_mul,add_zero]
      exact log_le_log (by positivity) ((le_log_iff_exp_le ((exp_pos _).trans_le h₀)).mpr h₀)
    | succ j ih =>
      obtain ⟨ht,hx⟩ := ih (by omega)
      have hp := (exp_pos _).trans_le ht
      have ht' : 0 < log (T j) :=
        (show 0 < δ*L by positivity).trans_le ((le_log_iff_exp_le hp).mpr ht)
      have hj' : (j:ℝ) ≤ B :=
        (Nat.cast_le.mpr (by omega : j ≤ ⌊B⌋₊)).trans (Nat.floor_le hb)
      have hg := step j ht (h j hj')
      refine ⟨ht.trans ((le_mul_of_one_le_right hp.le (by
        exact le_add_of_nonneg_right (by positivity))).trans hg),?_⟩
      have hu' := (log_le_iff_le_exp hp).mpr (hu j)
      have hgain : log (log (T j)) + r ≤ log (log (T (j+1))) :=
        loglog_gain hc hL ht' hp hu' hg
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact (add_le_add_left hx _).trans hgain
  obtain ⟨ht,hx⟩ := bound (⌊B⌋₊+1) le_rfl
  have hp := (exp_pos _).trans_le ht
  have ht' := (show 0 < δ*L by positivity).trans_le ((le_log_iff_exp_le hp).mpr ht)
  have hupper := hx.trans (log_le_log ht' ((log_le_iff_le_exp hp).mpr (hu _)))
  have hlt := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one B) hr
  rw [Nat.cast_add,Nat.cast_one] at hupper
  exact (add_lt_add_right hlt (log (δ*L))).not_ge (hupper.trans_eq hid.symm)

end Hexagon.Last

end

section

namespace Hexagon.Last
open Equiv Finset LowDegree WordBall Eleven
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {k R : ℕ}

def stab (S : Finset (Perm V)) (R : ℕ) (P : Tuple V k) :=
  (ball S (16*R)).filter (fun g => onTuple k g P = P)

theorem product_bound (S : Finset (Perm V)) (R : ℕ) (P : Tuple V k) :
    (imagesOf S (3*R) P).card * (stab S R P).card ≤ (ball S (19*R)).card := by
  let Y := imagesOf S (3*R) P
  have hy (y : ↥Y) : ∃ g ∈ ball S (3*R), onTuple k g P = y.val :=
    mem_image.mp y.property
  choose g hg he using hy
  let f : ↥Y × ↥(stab S R P) → ↥(ball S (19*R)) :=
    fun p => ⟨g p.1 * p.2.val,ball_mono (by omega : 3*R+16*R ≤ 19*R)
      (WordBall.mul_mem (hg p.1) (mem_filter.mp p.2.property).1)⟩
  have hf (p : ↥Y × ↥(stab S R P)) : onTuple k (f p).val P = p.1.val := by
    change onTuple k (g p.1 * p.2.val) P = _
    rw [onTuple_mul,(mem_filter.mp p.2.property).2,he]
  have hi : Function.Injective f := by
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    have hxy : x = y := Subtype.ext ((hf (x,a)).symm.trans
      ((congrArg (fun t => onTuple k t.val P) h).trans (hf (y,b))))
    subst y
    have hh : g x * a.val = g x * b.val := congrArg Subtype.val h
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel hh))
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective f hi

theorem representatives (hs : ∀ g ∈ S, g⁻¹ ∈ S) (R : ℕ) (P : Tuple V k) :
    ∃ (Q : ↥(imagesOf S (3*R) P) → ↥((univ : Finset V).powersetCard k))
      (v : ↥(imagesOf S (3*R) P) → Perm V),
      (∀ a, v a ∈ ball S (6*R)) ∧
      (∀ a b, Q a = Q b → v a = v b → a = b) ∧
      ∀ a h, h ∈ ball S (4*R) → (∀ i, h (P i) = P i) → v a*h*(v a)⁻¹ ∈ stab S R P := by
  let Y := imagesOf S (3*R) P
  have hy (y : ↥Y) : ∃ g ∈ ball S (3*R), onTuple k g P = y.val :=
    mem_image.mp y.property
  choose g hg he using hy
  let Q : ↥Y → ↥((univ : Finset V).powersetCard k) := fun y =>
    ⟨univ.image y.val,mem_powersetCard.mpr ⟨subset_univ _,
      by rw [card_image_of_injective _ y.val.injective,card_univ,Fintype.card_fin]⟩⟩
  let base (A : Set.range Q) : ↥Y := Classical.choose A.property
  let B (y : ↥Y) := base ⟨Q y,Set.mem_range_self y⟩
  have hB (y : ↥Y) : Q (B y) = Q y :=
    Classical.choose_spec (show Q y ∈ Set.range Q from Set.mem_range_self y)
  let v (y : ↥Y) := (g (B y))⁻¹ * g y
  have hv (y : ↥Y) : v y ∈ ball S (6*R) :=
    ball_mono (by omega : 2*(3*R) ≤ 6*R) (quotient_mem hs (hg y) (hg (B y)))
  refine ⟨Q,v,hv,?_,?_⟩
  · intro a b hab h
    have hh : B a = B b := congrArg base (Subtype.ext hab)
    unfold v at h
    rw [hh] at h
    exact Subtype.ext ((he a).symm.trans ((congrArg (fun t => onTuple k t P)
      (mul_left_cancel h)).trans (he b)))
  · intro a h hh hfix
    refine mem_filter.mpr ⟨ball_mono (by omega : 6*R+4*R+6*R ≤ 16*R)
      (WordBall.mul_mem (WordBall.mul_mem (hv a) hh) (WordBall.inv_mem hs (hv a))),?_⟩
    refine Function.Embedding.ext fun i => ?_
    have hset : univ.image (B a).val = univ.image a.val := congrArg Subtype.val (hB a)
    have hmem : (B a).val i ∈ univ.image a.val := hset ▸ mem_image_of_mem _ (mem_univ i)
    obtain ⟨j,_,hj⟩ := mem_image.mp hmem
    rw [← he a,← he (B a)] at hj
    have hi : v a (P j) = P i := by
      change (g (B a)).symm (g a (P j)) = P i
      exact (g (B a)).symm_apply_eq.mpr hj
    change v a (h ((v a).symm (P i))) = P i
    rw [← hi,(v a).symm_apply_apply,hfix]

end
end Hexagon.Last

end

section

namespace Hexagon.Middle
open Real Finset

theorem loop {L : ℝ} {W D : ℕ} (T : ℕ → ℝ) (Good : ℕ → ℕ → Prop) (Done : ℕ → Prop)
    (hL : 100000000 ≤ L) (hW : 1 ≤ W) (hinit : Good W D)
    (bounds : ∀ R d, W ≤ R → Good R d →
      1 ≤ T R ∧ 1 ≤ d ∧ (d:ℝ) ≤ exp (L/log L))
    (finish : ∀ R, W ≤ R → exp (L/log L) ≤ T R → Done R)
    (next : ∀ R d, W ≤ R → Good R d → T R ≤ exp (L/log L) →
      (∃ U : ℕ, R ≤ U ∧ log U ≤ log R + 200*log L ∧ Done U) ∨
      ∃ U e : ℕ, R < U ∧ log U ≤ log R + 200*log L ∧ Good U e ∧
        log (T R) + log d + 1/10^22 ≤ log (T U) + log e) :
    ∃ R : ℕ, W ≤ R ∧ log R ≤ log W + 10^26*L ∧ Done R := by
  classical
  have ha : 0 < log L := log_pos (by linarith only [hL])
  let B := log W + 10^26*L
  let fee (R d : ℕ) := 10^25*log L*(log (T R)+log d)
  let P (R : ℕ) := W ≤ R ∧ ∃ d, Good R d ∧ log R ≤ log W + fee R d
  by_contra! he
  have base : P W := by
    obtain ⟨ht,hd,_⟩ := bounds W D le_rfl hinit
    have ht' := log_nonneg ht
    have hd' := log_nonneg (by exact_mod_cast hd : (1:ℝ) ≤ D)
    exact ⟨le_rfl,D,hinit,le_add_of_nonneg_right (by unfold fee; positivity)⟩
  let F := (range (⌊exp B⌋₊+1)).filter P
  have mem (R : ℕ) (h : P R) (hb : log R ≤ B) : R ∈ F := by
    have hp : 0 < (R:ℝ) := Nat.cast_pos.mpr (hW.trans h.1)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_floor ((log_le_iff_le_exp hp).mp hb))),h⟩
  obtain ⟨R,hR,hmax⟩ := F.exists_max_image id
    ⟨W,mem W base (by unfold B; linarith only [hL])⟩
  obtain ⟨hr,d,hd,hcost⟩ := (mem_filter.mp hR).2
  have hp : 0 < (R:ℝ) := Nat.cast_pos.mpr (hW.trans hr)
  have hb : log R ≤ B := by
    have hm : R ≤ ⌊exp B⌋₊ := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hR).1)
    exact (log_le_iff_le_exp hp).mpr
      ((Nat.cast_le.mpr hm).trans (Nat.floor_le (exp_pos _).le))
  have ht : T R ≤ exp (L/log L) :=
    le_of_not_ge (fun h => he R hr hb (finish R hr h))
  have hroom : log R + 200*log L ≤ B := by
    obtain ⟨ht₀,hd₀,hdu⟩ := bounds R d hr hd
    have hh := add_le_add ((log_le_iff_le_exp (zero_lt_one.trans_le ht₀)).mpr ht)
      ((log_le_iff_le_exp (Nat.cast_pos.mpr hd₀)).mpr hdu)
    have hx := mul_le_mul_of_nonneg_left hh ha.le
    rw [mul_add,mul_add,mul_div_cancel₀ _ ha.ne'] at hx
    unfold fee at hcost
    unfold B
    linarith only [hx,hcost,hL,log_le_sub_one_of_pos (by linarith only [hL] : 0 < L)]
  rcases next R d hr hd ht with ⟨U,hu,hlog,hs⟩ | ⟨U,e,hu,hlog,hg,hinc⟩
  · exact he U (hr.trans hu) (hlog.trans hroom) hs
  have hpaid : log U ≤ log W + fee U e := by
    have h := mul_le_mul_of_nonneg_left hinc ha.le
    unfold fee at hcost ⊢
    linarith only [h,hlog,hcost,ha]
  exact hu.not_ge (hmax U (mem U ⟨hr.trans hu.le,e,hg,hpaid⟩ (hlog.trans hroom)))

end Hexagon.Middle

end

section

namespace Hexagon.Last
open Finset Twelve
variable {V : Type} [Fintype V] {A : ℝ} {E : Setoid V} {P : V → V → ℝ}

noncomputable def rowCost (A : ℝ) (p : V → ℝ) : ℝ :=
  A*(1 - ∑ y, p y)^2 + (Fintype.card V:ℝ)*(∑ y, (p y)^2)

end Hexagon.Last

end

end BabaiDiameter
