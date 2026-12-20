import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.RosserWeights

/- A weighted density bound from the upper sieve and the column estimates. -/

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
variable {P T : Parts} {V : Bins} {k q : ℕ} {a b : Row}

def sideW (V : Bins) (k : ℕ) (a : Row) (T C : Parts) (w : ℕ → ℝ) :=
  ∑ A ∈ west V k a T, tint C (T ∪ A) * mon w (T ∪ A)

def sideE (V : Bins) (k : ℕ) (b : Row) (q : ℕ) (D : Parts) (w : ℕ → ℝ) :=
  ∑ B ∈ east V k b q, tint D (insert q B) * mon w (insert q B)

def factorCut (u k : ℕ) (a b : Row) :=
  virtualWeight u k (a+b) / chooseRow k (realRow u (a+b)) (realRow u a)

lemma west_sub (hv : heap V k ⊆ P) (ht : T ⊆ P) {A : Parts} (ha : A ∈ west V k a T) :
    T ∪ A ⊆ P := union_subset ht ((mem_shapes.mp (mem_filter.mp ha).1).1.trans hv)

lemma east_sub (hv : heap V k ⊆ P) (hq : q ∈ P) {B : Parts} (hb : B ∈ east V k b q) :
    insert q B ⊆ P := insert_subset hq ((mem_shapes.mp (mem_filter.mp hb).1).1.trans hv)

lemma paint_sides (hv : heap V k ⊆ P) (ht : T ⊆ P) (hq : q ∈ P) (w : ℕ → ℝ) (a b : Row) :
    (∑ C ∈ P.powerset, sideW V k a T C w * sideE V k b q (P \ C) w) =
      (P.powerset.card:ℝ) * if q ∉ T then mon w T * w q *
        (∑ A ∈ shapes (remove V (insert q T)) k a,
          ∑ B ∈ shapes (remove V (insert q T)) k b with Disjoint A B, mon w A * mon w B)
        else 0 := by
  rw [←dye_pair]
  unfold sideW sideE
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro A ha
  rw [sum_comm]
  apply sum_congr rfl
  intro B hb
  exact paint_product (west_sub hv ht ha) (east_sub hv hq hb) _ _

def point (u k : ℕ) (V : Bins) (w : ℕ → ℝ) (q : ℕ) (T : Parts) (t : Row) :=
  if q ∉ T then mon w T * w q * amount u k (remove V (insert q T)) w t else 0

lemma paint_point (h : Apart V) (hv : heap V k ⊆ P) (ht : T ⊆ P) (hq : q ∈ P)
    (w : ℕ → ℝ) (u : ℕ) (a b : Row) :
    point u k V w q T (a+b) = factorCut u k a b *
      ((∑ C ∈ P.powerset, sideW V k (realRow u a) T C w *
        sideE V k (realRow u b) q (P \ C) w) / (P.powerset.card:ℝ)) := by
  have hp : 0 < (P.powerset.card:ℝ) := by rw [card_powerset]; positivity
  rw [paint_sides hv ht hq,mul_div_cancel_left₀ _ hp.ne',point,
    amount_split (h.remove _),factorCut]
  split <;> ring

def line (u k : ℕ) (V : Bins) (M : Finset Parts) (H : MeasureFn) (Q : Parts)
    (w : ℕ → ℝ) (t : Row) :=
  ∑ T ∈ M, ∑ q ∈ Q, H T * point u k V w q T t

lemma line_sides {M : Finset Parts} {Q : Parts} (h : Apart V) (hv : heap V k ⊆ P)
    (hm : ∀ T ∈ M, T ⊆ P) (hq : Q ⊆ P) (H : MeasureFn)
    (w : ℕ → ℝ) (u : ℕ) (a b : Row) :
    line u k V M H Q w (a+b) = factorCut u k a b *
      ((∑ C ∈ P.powerset, (∑ T ∈ M, H T * sideW V k (realRow u a) T C w) *
        ∑ q ∈ Q, sideE V k (realRow u b) q (P \ C) w) / (P.powerset.card:ℝ)) := by
  unfold line
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm (s := P.powerset),sum_div,mul_sum]
  apply sum_congr rfl
  intro T ht
  rw [sum_comm (s := P.powerset),sum_div,mul_sum]
  apply sum_congr rfl
  intro q hq'
  rw [paint_point h hv (hm T ht) (hq hq') w u]
  simp_rw [mul_assoc (H T),←mul_sum]
  ring
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
variable {P : Parts} {X : ℕ} {Q : Parts}

lemma stencil_zero (m k e : ℕ) : stencil m k e (fun _ => 0) = 0 := by
  simpa using stencil_mul m k e (fun _ => 0) 0

namespace Mesh
variable (G : Mesh)

def cluster (X : ℕ) (P : Parts) (k : ℕ) :=
  (area X P).filter fun T => G.index (size X T) = k

def policy (X : ℕ) (H : MeasureFn) (T : Parts) := ask (size X T) * H T

def policyLine (G : Mesh) (X : ℕ) (P : Parts) (H : MeasureFn) (Q : Parts)
    (k : ℕ) (w : ℕ → ℝ) :=
  line G.u k (G.bins X) (G.cluster X P k) (policy X H) Q w

def plan (X : ℕ) (P : Parts) (H : MeasureFn) (Q : Parts) (w : ℕ → ℝ) :=
  ∑ k ∈ Icc G.u G.M, stencil (k+1) k 0 (G.policyLine X P H Q k w)

lemma plan_swap (h : G.Fine) (X : ℕ) (P : Parts) (H : MeasureFn) (Q : Parts) (w : ℕ → ℝ) :
    G.plan X P H Q w =
      ∑ q ∈ Q, ∑ T ∈ area X (P.erase q), policy X H T *
        (mon w T * w q *
          stencil (G.index (size X T)+1) (G.index (size X T)) 0
            (amount G.u (G.index (size X T)) (remove (G.bins X) (insert q T)) w)) := by
  have hm (q : ℕ) : ∀ T ∈ area X (P.erase q), G.index (size X T) ∈ Icc G.u G.M := by
    intro T ht
    obtain ⟨_,ha,hb⟩ := area_mem.mp ht
    exact mem_Icc.mpr ⟨G.index_ge h _,G.index_bound h ha hb⟩
  conv_rhs =>
    arg 2
    ext q
    rw [←sum_fiberwise_of_maps_to (g := fun T => G.index (size X T)) (hm q)]
  rw [plan,sum_comm (s := Q)]
  apply sum_congr rfl
  intro k _
  unfold policyLine line
  simp_rw [stencil_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  have he : (area X (P.erase q)).filter (fun T => G.index (size X T) = k) =
      (G.cluster X P k).filter fun T => q ∉ T := by
    ext T
    have hc : T ⊆ P.erase q ↔ T ⊆ P ∧ q ∉ T := by
      exact ⟨fun ha => ⟨ha.trans (erase_subset _ _),fun hq => (mem_erase.mp (ha hq)).1 rfl⟩,
        fun ⟨ha,hq⟩ p hp => mem_erase.mpr ⟨by rintro rfl; contradiction,ha hp⟩⟩
    simp only [mem_filter,cluster,area_mem,hc]
    tauto
  rw [he,sum_filter]
  apply sum_congr rfl
  intro T ht
  have ht' := (mem_filter.mp ht).2
  rw [ht']
  by_cases hq : q ∉ T
  · simp only [point,ite_eq_left hq,stencil_mul]
  simp only [point,ite_eq_right hq,mul_zero,stencil_zero]

lemma plan_on (h : G.Fine) (hx : 1 < X) (P : Parts) (H : MeasureFn) (Q U : Parts) :
    G.plan X P H Q (onSet U) = ∑ q ∈ Q, onSet U q * G.umbrella X q P H U := by
  rw [G.plan_swap h]
  apply sum_congr rfl
  intro q _
  rw [umbrella,mul_sum]
  apply sum_congr rfl
  intro T _
  have he (k : ℕ) : amount G.u k (remove (G.bins X) (insert q T)) (onSet U) =
      profile (range G.u) k (hist (remove (G.bins X) (insert q T)) k U) :=
    funext (amount_on ((G.apart hx).remove _) _ _ _)
  rw [onSet_hit,he]
  unfold shield policy averaged
  dsimp only
  ring

lemma plan_dens (h : G.Fine) (hx : 1 < X) (P : Parts) (H : MeasureFn) (Q : Parts) :
    G.plan X P H Q dens = ∑ q ∈ Q, dens q * G.bill X q P H := by
  rw [G.plan_swap h]
  apply sum_congr rfl
  intro q _
  rw [bill,mul_sum]
  apply sum_congr rfl
  intro T _
  have he (k : ℕ) : amount G.u k (remove (G.bins X) (insert q T)) dens =
      G.modelRow k X (insert q T) := funext (amount_dens G hx _ _)
  rw [he]
  unfold fee policy
  ring

end Mesh
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
lemma sum_surj {α β : Type} [Nonempty β] {A : Finset α} {B : Finset β}
    (f : α → ℝ) (g : β → ℝ) (e : β → α)
    (h : ∀ a ∈ A, ∃ b ∈ B, e b = a ∧ f a ≤ g b) (hg : ∀ b ∈ B, 0 ≤ g b) :
    ∑ a ∈ A, f a ≤ ∑ b ∈ B, g b := by
  choose! k hk using h
  apply sum_le_sum_of_injOn k
  · intro a ha b hb he
    exact (hk a ha).2.1.symm.trans ((congrArg e he).trans (hk b hb).2.1)
  · exact image_subset_iff.mpr fun a ha => (hk a ha).1
  · exact fun a ha => (hk a ha).2.2
  exact fun b hb _ => hg b hb

def Thin (X : ℕ) (D : ℝ) (T : Parts) :=
  ∀ m : ℕ, 0 < m → (∑ q ∈ T with m*q ≤ 8*X, (rho q:ℝ)) ≤
    D / Real.log X * (X:ℝ) / m

def ample (D : ℝ) := 2*(40*Real.log 4)*Real.exp D

lemma ample_pos (D : ℝ) : 0 < ample D :=
  mul_pos (mul_pos (by norm_num) (mul_pos (by norm_num) (Real.log_pos (by norm_num)))) (Real.exp_pos _)

lemma thin_bound {X : ℕ} {P Q T : Parts} {D : ℝ} (hx : 1 < X)
    (hp : ∀ p ∈ P, Nat.Prime p) (hd : (∑ p ∈ P, dens p) ≤ D)
    (hq : ∀ q ∈ Q, Nat.Prime q ∧ (X:ℝ) ^ (1/5:ℝ) ≤ (q:ℝ))
    (ht : ∀ t ∈ T, ∃ B ⊆ P, ∃ p ∈ Q, p*num B = t) :
    Thin X (ample D) T := by
  intro m hm
  have hx' : 1 < (X:ℝ) := by exact_mod_cast hx
  have hl := Real.log_pos hx'
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hb (B : Parts) (hB : B ∈ P.powerset) : ∀ p ∈ B, Nat.Prime p :=
    fun p h => hp p (mem_powerset.mp hB h)
  have he : (∑ q ∈ T with m*q ≤ 8*X, (rho q:ℝ)) ≤
      ∑ B ∈ P.powerset, ∑ p ∈ Q with (m*num B)*p ≤ 8*X, 2*(rho (num B):ℝ) := by
    rw [double_sum P.powerset Q (fun B p => (m*num B)*p ≤ 8*X)
      (fun B _ => 2*(rho (num B):ℝ))]
    apply sum_surj _ _ (fun r => r.2*num r.1)
    · intro t h
      obtain ⟨h,h'⟩ := mem_filter.mp h
      obtain ⟨B,hB,p,hp',rfl⟩ := ht t h
      have hi : (m*num B)*p ≤ 8*X := by rwa [mul_assoc,mul_comm (num B)]
      refine ⟨(B,p),mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr hB,hp'⟩,hi⟩,rfl,?_⟩
      have hc := rho_prime_mul_add (hq p hp').1 (num_pos (hb B (mem_powerset.mpr hB)))
      have hf := Nat.mul_le_mul_right (rho (num B)) (rho_prime_le_two (hq p hp').1)
      exact_mod_cast (show rho (p*num B) ≤ 2*rho (num B) by omega)
    exact fun _ _ => by positivity
  refine he.trans ?_
  have he' := (mon_total dens_nn P).trans (Real.exp_le_exp.mpr hd)
  let c := 2*(40*Real.log 4) / Real.log X * (X:ℝ) / m
  have hc : 0 ≤ c := by unfold c; positivity
  apply le_trans _ ((mul_le_mul_of_nonneg_left he' hc).trans_eq (show c * Real.exp D =
    ample D / Real.log X * (X:ℝ) / m by unfold ample c; ring))
  rw [mul_sum]
  apply sum_le_sum
  intro B hB
  have hnum := num_pos (hb B hB)
  rw [sum_const,nsmul_eq_mul,mon,←num_density (hb B hB)]
  refine (mul_le_mul_of_nonneg_right (marker_count hx (Nat.mul_pos hm hnum) hq)
    (by positivity : 0 ≤ 2*(rho (num B):ℝ))).trans_eq ?_
  rw [Nat.cast_mul,dens]
  unfold c
  ring
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
structure Broad (y X : ℕ) (D : ℝ) (S T : Parts) (c d : ℕ → ℝ) : Prop where
  long : ∀ m ∈ S, 0 < m ∧ (m:ℝ) ≤ (X:ℝ) ^ (999999/1000000 : ℝ) ∧ m.Coprime (sfMod y) ∧
    |c m| ≤ (m.divisors.card : ℝ)^2
  short : ∀ q ∈ T, (1 < q ∧ Squarefree q) ∧ (X:ℝ) ^ (1/5:ℝ) ≤ (q:ℝ) ∧
    (q:ℝ) ≤ (X:ℝ) ^ (1/4 : ℝ) ∧ q.Coprime (sfMod y) ∧ |d q| ≤ 1
  cop : ∀ m ∈ S, ∀ q ∈ T, m.Coprime q
  thin : Thin X D T

def toll (X : ℕ) (C : ℝ) (c : ℕ → ℝ) (m q : ℕ) : ℝ :=
  if m*q ≤ 8*X then C * |c m| * (rho m : ℝ) * (rho q:ℝ) else 0

lemma toll_nn {C : ℝ} (hc : 0 ≤ C) (X m q : ℕ) (c : ℕ → ℝ) :
    0 ≤ toll X C c m q := by unfold toll; split <;> positivity

lemma toll_sum {X : ℕ} {C D : ℝ} (hc : 0 ≤ C)
    {S T : Parts} (hs : ∀ m ∈ S, 0 < m)
    (ht : Thin X D T) (c : ℕ → ℝ) :
    ∑ m ∈ S, ∑ q ∈ T, toll X C c m q ≤
      (C * D / Real.log X * X) * normWeight S c := by
  unfold normWeight
  rw [mul_sum]
  apply sum_le_sum
  intro m hm
  unfold toll
  rw [←sum_filter,←mul_sum]
  refine (mul_le_mul_of_nonneg_left (ht m (hs m hm)) (by positivity :
    0 ≤ C * |c m| * (rho m:ℝ))).trans_eq ?_
  unfold dens
  ring

lemma toll_cost {y X : ℕ} {S T : Parts} {c d : ℕ → ℝ} {C D : ℝ} (_hc : 0 ≤ C)
    (he : ∀ k : ℕ, 0 < k → k ≤ 8 * X → k.Coprime (sfMod y) → |remTerm y X k| ≤ C * (rho k:ℝ))
    (ha : Broad y X D S T c d) {m q : ℕ} (hm : m ∈ S) (hq : q ∈ T) (h : m*q ≤ 8*X) :
    |c m * d q * remTerm y X (m*q)| ≤ toll X C c m q := by
  obtain ⟨hm0,_,hmc,_⟩ := ha.long m hm
  obtain ⟨hqp,_,_,hqc,hd⟩ := ha.short q hq
  have hq0 : 0 < q := Nat.lt_trans Nat.zero_lt_one hqp.1
  have hh := he (m*q) (Nat.mul_pos hm0 hq0) h (hmc.mul_left hqc)
  rw [rho_mul hm0 hq0 (ha.cop m hm q hq),Nat.cast_mul] at hh
  rw [abs_mul,abs_mul,toll,ite_eq_left h]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hd (abs_nonneg _)) hh (abs_nonneg _)
    (by positivity)).trans_eq ?_
  ring

theorem broad_bound (y : ℕ) {D : ℝ} (hD : 0 ≤ D) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop, ∀ S T c d,
    Broad y X D S T c d →
    |bilinear y X S T c d| ≤ E X + (C / Real.log X * X) * normWeight S c := by
  obtain ⟨C,hC,he⟩ := edge_error y
  refine ⟨C*D, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), box_bound y] with X hx hbox
  intro S T c d ha
  have hx0 : 0 < X := by omega
  have hx1 : (1 : ℝ) < X := by exact_mod_cast hx
  have hmX : ∀ m ∈ S, m ≤ X := fun m hm => le_X_of_pow hx0 (ha.long m hm).2.1 (by norm_num)
  have hqX : ∀ q ∈ T, q ≤ X := fun q hq => le_X_of_pow hx0 (ha.short q hq).2.2.1 (by norm_num)
  have hc := toll_sum hC (fun m (hm : m ∈ S) => (ha.long m hm).1) ha.thin c
  let charge (i j : ℕ) := ∑ m ∈ sect S i, ∑ q ∈ sect T j, toll X C c m q
  let e := (X:ℝ) ^ (1 - loss/32)
  have hblock (i j : ℕ) : |bilinear y X (sect S i) (sect T j) c d| ≤ e + charge i j := by
    have hc0 : 0 ≤ charge i j :=
      sum_nonneg fun m _ => sum_nonneg fun q _ => toll_nn hC _ _ _ _
    by_cases hmn : 2*(X:ℝ) ≤ scale i * scale j
    · apply le_add_of_le_of_nonneg _ hc0
      rcases (sect S i).eq_empty_or_nonempty with he | ⟨m,hm⟩
      · rw [he, bilinear, sum_empty, abs_zero]; unfold e; positivity
      rcases (sect T j).eq_empty_or_nonempty with he | ⟨q,hq⟩
      · rw [he, bilinear]; simp only [sum_empty, sum_const_zero,abs_zero]; unfold e; positivity
      obtain ⟨hmS,hm'⟩ := mem_filter.mp hm
      obtain ⟨hqT,hq'⟩ := mem_filter.mp hq
      have hmI := lo_bin (ha.long m hmS).1 hm'
      have hqI := in_bin (ha.short q hqT).1.1 hq'
      have hn : 1 ≤ scale j := one_le_pow₀ (by norm_num)
      have hM := hmI.1.trans (ha.long m hmS).2.1
      have hN := hqI.1.le.trans (ha.short q hqT).2.2.1
      obtain ⟨h₁,h₂⟩ := box_alt hx1 hN hn hmn
      apply hbox _ _ hn h₁ hmn hM hN
      · intro m hm
        obtain ⟨hs',hi⟩ := mem_filter.mp hm
        have hm1 := h₂.trans_le (lo_bin (ha.long m hs').1 hi).1
        exact ⟨in_bin (by exact_mod_cast hm1) hi, (ha.long m hs').2.2⟩
      · intro q hq
        obtain ⟨ht',hj⟩ := mem_filter.mp hq
        obtain ⟨hp,_,_,hcop,habs⟩ := ha.short q ht'
        exact ⟨in_bin hp.1 hj, hcop, hp.2, habs⟩
    · apply le_add_of_nonneg_of_le (by unfold e; positivity)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)
      obtain ⟨hs',hi⟩ := mem_filter.mp hm
      obtain ⟨ht',hj⟩ := mem_filter.mp hq
      apply toll_cost hC (he X) ha hs' ht'
      have hp := mul_le_mul (lo_bin (ha.long m hs').1 hi).2 (in_bin (ha.short q ht').1.1 hj).2
        (Nat.cast_nonneg _) (by unfold scale; positivity)
      exact_mod_cast (show (m:ℝ)*q ≤ 8*(X:ℝ) by linarith only [hp,hmn])
  rw [bi_split c d hmX hqX]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hu : (∑ i ∈ blocks X, |∑ j ∈ blocks X, bilinear y X (sect S i) (sect T j) c d|) ≤
      ∑ i ∈ blocks X, ∑ j ∈ blocks X, (e + charge i j) :=
    sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hblock i j)
  refine hu.trans ?_
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
  rw [← mul_assoc, ← sq]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (blocks_le hx) 2) (by unfold e; positivity)
  · unfold charge
    rw [sum_split _ hmX hqX]
    exact hc.trans_eq (by ring)

theorem broad_estimate (y : ℕ) {D : ℝ} (hD : 0 ≤ D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ S T c d, Broad y X D S T c d →
      |bilinear y X S T c d| ≤ ε * total X * (1 + normWeight S c) := by
  obtain ⟨C,hC,h⟩ := broad_bound y hD
  have hpos : 0 < ε * fixedIntegral := mul_pos hε fixedIntegral_pos
  filter_upwards [eventually_ge_atTop (2 : ℕ), h, error_small hε,
    ((Real.tendsto_log_atTop).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
      (C / (ε * fixedIntegral))] with X hx h hh hL
  intro S T c d ha
  have hl := Real.log_pos (by exact_mod_cast hx : 1 < (X:ℝ))
  change C / (ε * fixedIntegral) ≤ Real.log X at hL
  have hle : C / Real.log X ≤ ε * fixedIntegral := by
    rw [div_le_iff₀ hl, mul_comm]
    exact (div_le_iff₀ hpos).mp hL
  refine (h S T c d ha).trans ?_
  rw [mul_add, mul_one]
  refine add_le_add hh (mul_le_mul_of_nonneg_right ?_ ?_)
  · unfold total
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  exact sum_nonneg fun m _ => mul_nonneg (abs_nonneg _) (dens_nn m)

lemma broad_identity {X y : ℕ} {D : ℝ} {S T : Finset ℕ} {c d : ℕ → ℝ}
    (ha : Broad y X D S T c d) (hc : ∀ m ∈ S, ∀ q ∈ T, m.Coprime q) :
    (∑ m ∈ S, ∑ q ∈ T, c m * d q * rowSum y X (divides (m*q))) -
      (massNorm S c * massNorm T d) * total X =
        bilinear y X S T c d := by
  rw [massNorm, massNorm, sum_mul_sum]
  simp only [sum_mul, ← sum_sub_distrib, bilinear]
  refine sum_congr rfl fun m hm => sum_congr rfl fun q hq => ?_
  unfold remTerm dens
  rw [rho_mul (ha.long m hm).1 (Nat.lt_trans Nat.zero_lt_one (ha.short q hq).1.1) (hc m hm q hq),
      Nat.cast_mul, Nat.cast_mul, ← div_mul_div_comm]
  ring

theorem broad_mean (y : ℕ) {D : ℝ} (hD : 0 ≤ D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ S T c d, Broad y X D S T c d →
      (∀ m ∈ S, ∀ q ∈ T, m.Coprime q) →
      |(∑ m ∈ S, ∑ q ∈ T, c m * d q * rowSum y X (divides (m*q))) -
        (massNorm S c * massNorm T d) * total X| ≤ ε * total X * (1 + normWeight S c) := by
  filter_upwards [broad_estimate y hD hε] with X h
  intro S T c d ha hc
  rw [broad_identity ha hc]
  exact h S T c d ha

end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
variable {P A B : Parts} {z X : ℕ}

def AllPrime (P : Parts) := ∀ p ∈ P, Nat.Prime p

lemma AllPrime.sub (h : AllPrime P) (ha : A ⊆ P) : AllPrime A :=
  fun _ hp => h _ (ha hp)

lemma AllPrime.num_cop (ha : AllPrime A) (hb : AllPrime B) (hd : Disjoint A B) :
    (num A).Coprime (num B) := by
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  exact (Nat.coprime_primes (ha p hp) (hb q hq)).mpr
    (fun e => disjoint_left.mp hd hp (e.symm ▸ hq))

lemma AllPrime.sf (ha : AllPrime A) : Squarefree (num A) := by
  have h := Nat.squarefree_prod_primeFactors (num A)
  rw [num_factors ha] at h
  exact h

lemma AllPrime.event (ha : AllPrime A) (n : ℕ) :
    mon (onSet (n^2+1).primeFactors) A = divides (num A) n := by
  rw [onSet_hit]
  simp only [hit,divides,num_dvd ha (Nat.succ_pos _)]

lemma allPrime_stock (z X : ℕ) (τ : ℝ) : AllPrime (stock z X τ) :=
  fun _ h => (pool_mem.mp (stock_sub h)).1

lemma allPrime_pool (z X : ℕ) : AllPrime (pool z X) :=
  fun _ h => (pool_mem.mp h).1

structure Batch (α : Type) where
  entries : Finset α
  entry : α → Parts
  rate : α → ℝ

namespace Batch
variable {α β : Type} (F : Batch α) (G : Batch β) {C D : ℝ}

def cost (w : ℕ → ℝ) := ∑ i ∈ F.entries, F.rate i * mon w (F.entry i)
def goods := F.entries.image F.entry
def nums := F.goods.image num
def fiber (R : Parts) := F.entries.filter fun i => F.entry i = R
def amountAt (R : Parts) := ∑ i ∈ F.fiber R, F.rate i
def coeff (n : ℕ) := F.amountAt n.primeFactors
def scaled (C : ℝ) (n : ℕ) := F.coeff n / C

structure Regular (P : Parts) (C : ℝ) : Prop where
  sub : ∀ A ∈ F.goods, A ⊆ P
  bound : ∀ A ∈ F.goods, |F.amountAt A| ≤ C

lemma cost_eq (w : ℕ → ℝ) :
    F.cost w = ∑ A ∈ F.goods, F.amountAt A * mon w A := by
  have h : ∀ i ∈ F.entries, F.entry i ∈ F.goods := fun _ hi => mem_image_of_mem _ hi
  rw [cost,←sum_fiberwise_of_maps_to (g := F.entry) h]
  apply sum_congr rfl
  intro A _
  rw [amountAt,fiber,sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

lemma num_injective (hp : AllPrime P) (hf : F.Regular P C) :
    Set.InjOn num F.goods := by
  intro A ha B hb e
  rw [←num_factors (hp.sub (hf.sub A ha)),←num_factors (hp.sub (hf.sub B hb)),e]

lemma coeff_bound (hp : AllPrime P) (hf : F.Regular P C) (hc : 0 < C)
    {m : ℕ} (hm : m ∈ F.nums) : |F.scaled C m| ≤ 1 := by
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hm
  rw [scaled,coeff,num_factors (hp.sub (hf.sub A ha)),abs_div,abs_of_pos hc]
  exact (div_le_one hc).mpr (hf.bound A ha)

lemma norm_bound (hp : AllPrime P) (hf : F.Regular P C) (hc : 0 < C)
    (hd : (∑ p ∈ P, dens p) ≤ D) : normWeight F.nums (F.scaled C) ≤ Real.exp D := by
  apply le_trans _ ((mon_total dens_nn P).trans (Real.exp_le_exp.mpr hd))
  have ht : F.goods ⊆ P.powerset := fun A ha => mem_powerset.mpr (hf.sub A ha)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg ht (fun A _ _ => mon_nn dens_nn A))
  rw [normWeight,nums,sum_image (F.num_injective hp hf)]
  apply sum_le_sum
  intro A ha
  have hu := F.coeff_bound hp hf hc (m := num A) (mem_image_of_mem _ ha)
  rw [mon,←num_density (hp.sub (hf.sub A ha))]
  exact mul_le_of_le_one_left (dens_nn _) hu

lemma cost_dens (hp : AllPrime P) (hf : F.Regular P C) (hc : 0 < C) :
    F.cost dens = C * massNorm F.nums (F.scaled C) := by
  rw [cost_eq,massNorm,nums,sum_image (F.num_injective hp hf),mul_sum]
  apply sum_congr rfl
  intro A ha
  have hh := hp.sub (hf.sub A ha)
  rw [scaled,coeff,num_factors hh,num_density hh,←mul_assoc,mul_div_cancel₀ _ hc.ne']
  rfl

lemma cost_on (hp : AllPrime P) (hf : F.Regular P C) (hc : 0 < C) (n : ℕ) :
    F.cost (onSet (n^2+1).primeFactors) =
      C * ∑ m ∈ F.nums, F.scaled C m * divides m n := by
  rw [cost_eq,nums,sum_image (F.num_injective hp hf),mul_sum]
  apply sum_congr rfl
  intro A ha
  have hh := hp.sub (hf.sub A ha)
  rw [hh.event n,scaled,coeff,num_factors hh,←mul_assoc,mul_div_cancel₀ _ hc.ne']

end Batch
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
abbrev Law := (ℕ → ℝ) → ℝ

def residue (y X : ℕ) (f : Law) :=
  rowSum y X (fun n => f (onSet (n^2+1).primeFactors)) - f dens * total X

lemma residue_mul (y X : ℕ) (f : Law) (a : ℝ) :
    residue y X (fun w => a * f w) = a * residue y X f := by
  unfold residue rowSum
  simp only [mul_sub,mul_sum,mul_left_comm a (sfWeight _ _ _),mul_assoc]

lemma residue_sum {α : Type} (y X : ℕ) (A : Finset α) (f : α → Law) :
    residue y X (fun w => ∑ a ∈ A, f a w) = ∑ a ∈ A, residue y X (f a) := by
  unfold residue rowSum
  simp only [mul_sum,sum_sub_distrib,sum_mul]
  rw [sum_comm (s := Ioc X (2*X))]

lemma row_product (y X : ℕ) (S T : Parts) (c d : ℕ → ℝ)
    (hc : ∀ m ∈ S, ∀ q ∈ T, m.Coprime q) :
    rowSum y X (fun n => (∑ m ∈ S, c m * divides m n) * ∑ q ∈ T, d q * divides q n) =
      ∑ m ∈ S, ∑ q ∈ T, c m * d q * rowSum y X (divides (m*q)) := by
  unfold rowSum
  simp_rw [sum_mul]
  simp only [mul_sum]
  rw [sum_comm (s := Ioc X (2*X))]
  apply sum_congr rfl
  intro m hm
  rw [sum_comm (s := Ioc X (2*X))]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro n _
  have he : divides m n * divides q n = divides (m*q) n := by
    have hiff : m * q ∣ n^2+1 ↔ m ∣ n^2+1 ∧ q ∣ n^2+1 :=
      ⟨fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩,
        fun h => (hc m hm q hq).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    by_cases ha : m ∣ n^2+1 <;> by_cases hb : q ∣ n^2+1 <;> simp [divides,hiff,ha,hb]
  rw [←he]
  ring

namespace Batch
variable {α β : Type} {F : Batch α} {G : Batch β} {P : Parts} {C D : ℝ}
  {y z X : ℕ}

structure Cross (F : Batch α) (G : Batch β) (P : Parts) (X : ℕ) (C : ℝ) : Prop where
  left : F.Regular P C
  right : G.Regular P C
  far : ∀ A ∈ F.goods, size X A ≤ level
  near : ∀ B ∈ G.goods, size X B ≤ 1/4 ∧ ∃ p ∈ B, (X:ℝ) ^ (1/5:ℝ) ≤ (p:ℝ)
  separate : ∀ A ∈ F.goods, ∀ B ∈ G.goods, Disjoint A B

lemma Cross.broad (h : Cross F G P X C) (hc : 0 < C) (hx : 1 < X)
    (hz : sfMod y ≤ z) (hP : P ⊆ pool z X) (hd : (∑ p ∈ P, dens p) ≤ D) :
    Broad y X (ample D) F.nums G.nums (F.scaled C) (G.scaled C) := by
  have hp := (allPrime_pool _ _).sub hP
  constructor
  · intro m hm
    have ha := F.coeff_bound hp h.left hc hm
    obtain ⟨A,ha',rfl⟩ := mem_image.mp hm
    have hs : num A ∈ support z X := mem_image.mpr
      ⟨A,short_mem.mpr ⟨(h.left.sub A ha').trans hP,h.far A ha'⟩,rfl⟩
    obtain ⟨h0,h1,h2⟩ := support_ok hz hx hs
    have hcard : 0 < (num A).divisors.card :=
      card_pos.mpr ⟨_,Nat.mem_divisors.mpr ⟨dvd_refl _,h0.ne'⟩⟩
    exact ⟨h0,h1,h2,ha.trans (one_le_pow₀ (by exact_mod_cast (show 1 ≤ (num A).divisors.card by omega)))⟩
  · intro q hq
    have ha := G.coeff_bound hp h.right hc hq
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hq
    obtain ⟨hs,p,hh,hl⟩ := h.near B hb
    have he := h.right.sub B hb
    have hu := hp.sub he
    have hv : num B ∈ support z X := mem_image.mpr
      ⟨B,short_mem.mpr ⟨he.trans hP,hs.trans (by norm_num [level])⟩,rfl⟩
    have hle := Nat.le_of_dvd (num_pos hu) (dvd_prod_of_mem (fun p => p) hh)
    rw [←num_score X hu,score_le (num_pos hu) hx] at hs
    exact ⟨⟨(hu _ hh).one_lt.trans_le hle,hu.sf⟩,hl.trans (Nat.cast_le.mpr hle),
      (Nat.cast_le.mpr hs).trans (Nat.floor_le (by positivity)),(support_ok hz hx hv).2.2,ha⟩
  · intro m hm q hq
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hm
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hq
    exact (hp.sub (h.left.sub A ha)).num_cop (hp.sub (h.right.sub B hb)) (h.separate A ha B hb)
  · let Q : Parts := P.filter fun (p : ℕ) => (X:ℝ) ^ (1/5:ℝ) ≤ (p:ℝ)
    have hq : ∀ q : ℕ, q ∈ Q → Nat.Prime q ∧ (X:ℝ) ^ (1/5:ℝ) ≤ (q:ℝ) :=
      fun q hq => ⟨hp q (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩
    apply thin_bound hx hp hd hq
    intro t ht
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ht
    obtain ⟨_,p,ha,hl⟩ := h.near B hb
    have hh := h.right.sub B hb
    exact ⟨B.erase p,(erase_subset _ _).trans hh,p,mem_filter.mpr ⟨hh ha,hl⟩,
      mul_prod_erase _ (fun p => p) ha⟩

lemma product_identity (hp : AllPrime P) (h : Cross F G P X C) (hc : 0 < C) (y : ℕ) :
    residue y X (fun w => F.cost w * G.cost w) =
      C^2 * ((∑ m ∈ F.nums, ∑ q ∈ G.nums,
        F.scaled C m * G.scaled C q * rowSum y X (divides (m*q))) -
        massNorm F.nums (F.scaled C) * massNorm G.nums (G.scaled C) * total X) := by
  have hcop : ∀ m ∈ F.nums, ∀ q ∈ G.nums, m.Coprime q := by
    intro m hm q hq
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hm
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hq
    exact (hp.sub (h.left.sub A ha)).num_cop (hp.sub (h.right.sub B hb)) (h.separate A ha B hb)
  unfold residue
  simp_rw [F.cost_on hp h.left hc,G.cost_on hp h.right hc,
    F.cost_dens hp h.left hc,G.cost_dens hp h.right hc,
    mul_mul_mul_comm C _ C,←sq]
  rw [←row_product y X _ _ _ _ hcop]
  unfold rowSum
  simp only [mul_sub,mul_sum,mul_left_comm (C^2) (sfWeight _ _ _),mul_assoc]

end Batch
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
namespace Batch
variable {C ε : ℝ} {y z : ℕ}

theorem uniform (hz : sfMod y ≤ z) (D : ℝ) (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ P ⊆ pool z X, (∑ p ∈ P, dens p) ≤ D →
      ∀ (α β : Type) (F : Batch α) (G : Batch β), Cross F G P X C →
      |residue y X (fun w => F.cost w * G.cost w)| ≤ ε * total X := by
  let r := ε / (C^2 * (1 + Real.exp D))
  have hr : 0 < r := by unfold r; positivity
  filter_upwards [eventually_gt_atTop (1:ℕ),broad_mean y (ample_pos D).le hr] with X hx hi
  intro P hp hd α β F G h
  have hb := h.broad hc hx hz hp hd
  have h' := hi _ _ _ _ hb hb.cop
  have pp := (allPrime_pool _ _).sub hp
  have hT := total_pos (by omega : 0 < X)
  rw [product_identity pp h hc,abs_mul,abs_of_nonneg (sq_nonneg C)]
  refine (mul_le_mul_of_nonneg_left h' (sq_nonneg C)).trans ?_
  have hn := F.norm_bound pp h.left hc hd
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add_right hn 1) (mul_pos hr hT).le)
    (sq_nonneg C)) ?_
  exact le_of_eq (by unfold r; field_simp)

variable {α : Type} (F : Batch α) {P : Parts} {m : ℕ} {B : ℝ}

lemma regular_of_code (code : α → Parts) (hs : ∀ i ∈ F.entries, F.entry i ⊆ P)
    (hl : ∀ i ∈ F.entries, (F.entry i).card ≤ m)
    (ht : ∀ i ∈ F.entries, code i ⊆ F.entry i)
    (hin : ∀ i ∈ F.entries, ∀ j ∈ F.entries, F.entry i = F.entry j → code i = code j → i = j)
    (hb : 0 ≤ B) (hr : ∀ i ∈ F.entries, |F.rate i| ≤ B) :
    F.Regular P (2^m*B) := by
  constructor
  · intro A ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact hs _ hi
  intro A ha
  have ha' : A.card ≤ m := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact hl _ hi
  have hc : (F.fiber A).card ≤ A.powerset.card := by
    apply card_le_card_of_injOn code
    · intro i hi
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      exact mem_powerset.mpr (he ▸ ht _ hi)
    intro i hi j hj he
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact hin i hi j hj (hi'.trans hj'.symm) he
  rw [card_powerset] at hc
  unfold amountAt
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine (sum_le_card_nsmul _ _ B (fun i hi => hr i (mem_filter.mp hi).1)).trans ?_
  rw [nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hb
  exact_mod_cast hc.trans (Nat.pow_le_pow_right (by omega) ha')

end Batch
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
def pairs {α β : Type} (M : Finset α) (f : α → Finset β) :=
  M.biUnion fun i => (f i).image (Prod.mk i)

lemma mem_pairs {α β : Type} {M : Finset α} {f : α → Finset β} {v : α × β} :
    v ∈ pairs M f ↔ v.1 ∈ M ∧ v.2 ∈ f v.1 := by
  rcases v with ⟨i,j⟩
  simp [pairs]

lemma sum_pairs {α β : Type} (M : Finset α) (f : α → Finset β) (g : α × β → ℝ) :
    ∑ v ∈ pairs M f, g v = ∑ i ∈ M, ∑ j ∈ f i, g (i,j) := by
  unfold pairs
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro i _
    exact sum_image (Set.injOn_of_injective (fun x y h => congrArg Prod.snd h))
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro p hi hj
  obtain ⟨x,_,rfl⟩ := mem_image.mp hi
  obtain ⟨y,_,he⟩ := mem_image.mp hj
  exact hij (congrArg Prod.fst he.symm)

namespace Batch
variable {α : Type} (F : Batch α)

def coat (U : Parts) : Batch α where
  entries := F.entries.filter fun i => F.entry i ⊆ U
  entry := F.entry
  rate i := F.rate i * (2:ℝ)^(F.entry i).card

lemma coat_goods {U A : Parts} :
    A ∈ (F.coat U).goods ↔ A ∈ F.goods ∧ A ⊆ U := by
  simp only [goods,coat,mem_image,mem_filter]
  constructor
  · rintro ⟨i,⟨hi,h⟩,rfl⟩
    exact ⟨⟨i,hi,rfl⟩,h⟩
  rintro ⟨⟨i,hi,rfl⟩,h⟩
  exact ⟨i,⟨hi,h⟩,rfl⟩

lemma coat_cost (U : Parts) (w : ℕ → ℝ) :
    (F.coat U).cost w =
      ∑ i ∈ F.entries, F.rate i * (tint U (F.entry i) * mon w (F.entry i)) := by
  rw [cost,coat]
  dsimp
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : F.entry i ⊆ U <;> simp [tint,h,mul_assoc]

variable {P : Parts} {m X z : ℕ} {B τ D : ℝ}

def limit (m : ℕ) (B : ℝ) := 2^m*(B*2^m)

lemma limit_pos (m : ℕ) (hb : 0 < B) : 0 < limit m B := by unfold limit; positivity

structure Tagged (P : Parts) (X : ℕ) (B D : ℝ) (code : α → Parts) : Prop where
  sub : ∀ i ∈ F.entries, F.entry i ⊆ P
  small : ∀ i ∈ F.entries, size X (F.entry i) ≤ D
  inside : ∀ i ∈ F.entries, code i ⊆ F.entry i
  unique : ∀ i ∈ F.entries, ∀ j ∈ F.entries, F.entry i = F.entry j → code i = code j → i = j
  bounded : ∀ i ∈ F.entries, |F.rate i| ≤ B

lemma coat_reg (U : Parts) (hb : 0 ≤ B) (ht : 0 < τ) (hm : 1/τ ≤ m) (hd : D ≤ 1)
    {code : α → Parts} (h : F.Tagged (stock z X τ) X B D code) :
    (F.coat U).Regular (stock z X τ) (limit m B) := by
  have hl : ∀ i ∈ F.entries, (F.entry i).card ≤ m :=
    fun i hi => stock_card (h.sub i hi) ((h.small i hi).trans hd) ht hm
  apply regular_of_code (B := B*2^m) (F.coat U) code
    (fun i hi => h.sub i (mem_filter.mp hi).1)
    (fun i hi => hl i (mem_filter.mp hi).1)
    (fun i hi => h.inside i (mem_filter.mp hi).1)
    (fun i hi j hj => h.unique i (mem_filter.mp hi).1 j (mem_filter.mp hj).1) (by positivity)
  intro i hi
  have hi' : i ∈ F.entries := (mem_filter.mp hi).1
  change |F.rate i * (2:ℝ)^(F.entry i).card| ≤ _
  rw [abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^(F.entry i).card)]
  exact mul_le_mul (h.bounded i hi') (pow_le_pow_right₀ (by norm_num) (hl i hi')) (by positivity) hb

end Batch
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
def batchW (V : Bins) (k : ℕ) (a : Row) (M : Finset Parts) (H : MeasureFn) :
    Batch (Parts × Parts) where
  entries := pairs M (west V k a)
  entry i := i.1 ∪ i.2
  rate i := H i.1

def batchE (V : Bins) (k : ℕ) (b : Row) (Q : Parts) : Batch (ℕ × Parts) where
  entries := pairs Q (east V k b)
  entry i := insert i.1 i.2
  rate _ := 1

variable {P Q : Parts} {V : Bins} {M : Finset Parts} {X z k m : ℕ}
  {a b : Row} {C τ : ℝ} {H : MeasureFn}

lemma batchW_cost (V : Bins) (k : ℕ) (a : Row) (M : Finset Parts) (H : MeasureFn)
    (U : Parts) (w : ℕ → ℝ) :
    ((batchW V k a M H).coat U).cost w =
      ∑ T ∈ M, H T * sideW V k a T U w := by
  rw [Batch.coat_cost]
  simp only [batchW,sum_pairs,sideW,mul_sum]

lemma batchE_cost (V : Bins) (k : ℕ) (b : Row) (Q : Parts) (U : Parts) (w : ℕ → ℝ) :
    ((batchE V k b Q).coat U).cost w = ∑ q ∈ Q, sideE V k b q U w := by
  rw [Batch.coat_cost]
  simp only [batchE,sum_pairs,sideE,one_mul]

lemma batchW_tag (hv : heap V k ⊆ P) (hm : ∀ T ∈ M, T ⊆ P)
    (hs : ∀ T ∈ M, ∀ A ∈ shapes V k a, size X T + size X A ≤ level)
    (hh : ∀ T ∈ M, |H T| ≤ C) :
    (batchW V k a M H).Tagged P X C level Prod.fst := by
  constructor
  · intro i hi
    obtain ⟨ht,ha⟩ := mem_pairs.mp hi
    exact west_sub hv (hm _ ht) ha
  · intro i hi
    obtain ⟨ht,ha⟩ := mem_pairs.mp hi
    exact (size_both X i.1 i.2).trans (hs _ ht _ (mem_filter.mp ha).1)
  · exact fun _ _ => subset_union_left
  · rintro ⟨T,A⟩ h ⟨R,B⟩ h' he ht
    change T = R at ht
    subst R
    have ha : Disjoint A T := (mem_filter.mp (mem_pairs.mp h).2).2
    have hb : Disjoint B T := (mem_filter.mp (mem_pairs.mp h').2).2
    change T ∪ A = T ∪ B at he
    refine Prod.ext rfl ?_
    change A = B
    ext p
    have h₁ : p ∈ A → p ∉ T := fun hp => disjoint_left.mp ha hp
    have h₂ : p ∈ B → p ∉ T := fun hp => disjoint_left.mp hb hp
    have h₃ : p ∈ T ∪ A ↔ p ∈ T ∪ B := by rw [he]
    simp only [mem_union] at h₃
    tauto
  exact fun i hi => hh _ (mem_pairs.mp hi).1

lemma batchE_tag (hv : heap V k ⊆ P) (hq : Q ⊆ P)
    (hs : ∀ q ∈ Q, ∀ A ∈ shapes V k b, score X q + size X A ≤ 1/4) (hc : 1 ≤ C) :
    (batchE V k b Q).Tagged P X C (1/4) (fun i => {i.1}) := by
  constructor
  · intro i hi
    obtain ⟨ht,ha⟩ := mem_pairs.mp hi
    exact east_sub hv (hq ht) ha
  · rintro ⟨q,A⟩ hi
    obtain ⟨hq',ha⟩ := mem_pairs.mp hi
    change size X (insert q A) ≤ _
    rw [size,sum_insert (mem_filter.mp ha).2]
    exact hs q hq' A (mem_filter.mp ha).1
  · exact fun _ _ => singleton_subset_iff.mpr (mem_insert_self _ _)
  · rintro ⟨p,A⟩ h ⟨q,B⟩ h' he ht
    have hp : p = q := singleton_inj.mp ht
    subst q
    have ha : p ∉ A := (mem_filter.mp (mem_pairs.mp h).2).2
    have hb : p ∉ B := (mem_filter.mp (mem_pairs.mp h').2).2
    change insert p A = insert p B at he
    have hs := congrArg (fun K : Parts => K.erase p) he
    simp only [erase_insert ha,erase_insert hb] at hs
    rw [hs]
  exact fun _ _ => (abs_one.trans_le hc)

lemma sides_cross (U : Parts) (hc : 0 < C) (ht : 0 < τ) (hl : 1/τ ≤ m)
    (hw : (batchW V k a M H).Tagged (stock z X τ) X C level Prod.fst)
    (he : (batchE V k b Q).Tagged (stock z X τ) X C (1/4) (fun i => {i.1}))
    (hq : ∀ q ∈ Q, (X:ℝ) ^ (1/5:ℝ) ≤ (q:ℝ)) :
    Batch.Cross ((batchW V k a M H).coat U) ((batchE V k b Q).coat (stock z X τ \ U))
      (stock z X τ) X (Batch.limit m C) := by
  refine ⟨Batch.coat_reg _ _ hc.le ht hl (by norm_num [level]) hw,
    Batch.coat_reg _ _ hc.le ht hl (by norm_num) he,?_,?_,?_⟩
  · intro A ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (Batch.coat_goods _ |>.mp ha).1
    exact hw.small i hi
  · intro B hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (Batch.coat_goods _ |>.mp hb).1
    exact ⟨he.small i hi,i.1,mem_insert_self _ _,hq _ (mem_pairs.mp hi).1⟩
  intro A ha B hb
  exact disjoint_sdiff.mono ((Batch.coat_goods _).mp ha).2 ((Batch.coat_goods _).mp hb).2
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
variable {k : ℕ} {a b : Row}

lemma side_bounded (h : Bounded k (a+b)) : Bounded k a ∧ Bounded k b := by
  have hh : ∀ i, a i ≠ 0 ∨ b i ≠ 0 → 1 ≤ i ∧ i ≤ k := by
    intro i hi
    apply h
    rw [Pi.add_apply]
    omega
  exact ⟨fun i hi => hh i (Or.inl hi),fun i hi => hh i (Or.inr hi)⟩

lemma can_split (m r : ℕ) (t : Row) (h : Good (k+1) k 0 t) (hm : k+1 ≤ m+r) :
    ∃ a b : Row, t = a+b ∧ Bounded k a ∧ Bounded k b ∧ sizeRow a k ≤ m ∧ sizeRow b k ≤ r := by
  obtain ⟨a,b,rfl,ha,hb⟩ := h.fits m r hm
  obtain ⟨h1,h2⟩ := side_bounded h.bounded
  exact ⟨a,b,rfl,h1,h2,ha,hb⟩

namespace Mesh
variable (G : Mesh) {X z p : ℕ} {S P : Parts}

lemma size_shape (hx : 1 < X) (ha : Bounded k a)
    (hs : S ∈ shapes (G.bins X) k (realRow G.u a)) :
    size X S * G.M ≤ (sizeRow a k:ℝ) := by
  obtain ⟨hs,he⟩ := (shapes_iff (real_bounded ha _)).mp hs
  refine (G.size_grade hx hs).trans ?_
  rw [grade,he]
  exact Nat.cast_le.mpr (size_realRow _ _ _)

lemma left_good (h : G.Fine) (hx : 1 < X)
    (ha : Bounded k a) (hl : sizeRow a k ≤ k+1-G.narrow)
    (T : Parts) (ht : T ∈ G.cluster X P k) :
    ∀ A ∈ shapes (G.bins X) k (realRow G.u a), size X T + size X A ≤ level := by
  obtain ⟨ht,he⟩ := mem_filter.mp ht
  obtain ⟨_,_,hs⟩ := area_mem.mp ht
  have hh := G.budget h (size X T)
  rw [he] at hh
  rw [hh,Nat.add_sub_cancel] at hl
  intro A hA
  have hi := (G.size_shape hx ha hA).trans ((Nat.cast_le.mpr hl).trans (G.long_le hs))
  apply (mul_le_mul_iff_left₀ G.mpos).mp
  linarith

lemma right_good (hx : 1 < X) (A : Strip) (hA : A.b ≤ 20001/100000)
    (hb : Bounded k b) (hr : sizeRow b k ≤ G.narrow)
    (q : ℕ) (hq : q ∈ A.set X) :
    ∀ B ∈ shapes (G.bins X) k (realRow G.u b), score X q + size X B ≤ 1/4 := by
  have hq' := mem_filter.mp hq
  have he : score X q ≤ A.b :=
    (score_le hq'.2.pos hx _).mpr (mem_Ioc.mp hq'.1).2
  intro B hB
  have hi := (G.size_shape hx hb hB).trans ((Nat.cast_le.mpr hr).trans G.narrow_le)
  have hs : size X B ≤ 4998/100000 := (mul_le_mul_iff_left₀ G.mpos).mp (by linarith)
  linarith

lemma prime_stock (hx : 1 < X) (hz : (z:ℝ) ≤ (X:ℝ)^G.tau)
    (hp : Nat.Prime p) (hs : G.tau < score X p) (hp' : score X p ≤ 1) :
    p ∈ stock z X G.tau := by
  rw [stock_mem,pool_mem]
  refine ⟨⟨hp,?_,?_⟩,hs⟩
  · rw [←not_le,score_le hp.pos hx] at hs
    exact lt_of_le_of_lt (Nat.le_floor hz) (lt_of_not_ge hs)
  · rw [score_le hp.pos hx,Real.rpow_one,Nat.floor_natCast] at hp'
    exact hp'.trans (Nat.le_self_pow (by omega) _)

lemma bundled (z : ℕ) (A : Strip) (h : G.Fine) :
    ∀ᶠ X : ℕ in atTop, A.set X ⊆ stock z X G.tau ∧
      ∀ k ∈ Icc G.u G.M, heap (G.bins X) k ⊆ stock z X G.tau := by
  have ht := (tendsto_rpow_atTop G.tpos).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop (1:ℕ),ht.eventually_ge_atTop (z:ℝ)] with X hx hz
  constructor
  · intro p hp
    obtain ⟨he,hp⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Ioc.mp he
    have hm : A.a < score X p := by rwa [←not_le,score_le hp.pos hx,not_le]
    apply G.prime_stock hx hz hp
    · unfold Fine at h; linarith [A.ha]
    exact ((score_le hp.pos hx _).mpr hu).trans (A.hb.trans (by norm_num))
  intro k hk p hp
  obtain ⟨hp,hl,hu⟩ := (G.heap_mem hx).mp hp
  obtain ⟨hi,hk⟩ := mem_Icc.mp hk
  apply G.prime_stock hx hz hp hl
  refine hu.trans ((mul_le_mul_iff_left₀ G.mpos).mp ?_)
  rw [one_mul]
  exact (G.rim_upper hi).trans (Nat.cast_le.mpr hk)

end Mesh
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
variable {y : ℕ}

def Stable (y : ℕ) (f : ℕ → Law) :=
  Tendsto (fun X => residue y X (f X) / total X) atTop (nhds 0)

lemma stable_bound {f : ℕ → Law}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, |residue y X (f X)| ≤ ε * total X) :
    Stable y f := by
  rw [Stable,Metric.tendsto_nhds]
  intro ε he
  filter_upwards [eventually_gt_atTop (0:ℕ),h _ (half_pos he)] with X hx hh
  have ht := total_pos hx
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos ht]
  exact lt_of_le_of_lt ((div_le_iff₀ ht).mpr hh) (half_lt_self he)

lemma Stable.bound {f : ℕ → Law} (h : Stable y f) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, |residue y X (f X)| ≤ ε * total X := by
  rw [Stable,Metric.tendsto_nhds] at h
  filter_upwards [eventually_gt_atTop (0:ℕ),h _ he] with X hx hh
  have ht := total_pos hx
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos ht] at hh
  exact (div_lt_iff₀ ht).mp hh |>.le

lemma stable_mul {f : ℕ → Law} (h : Stable y f) (a : ℝ) :
    Stable y (fun X w => a * f X w) := by
  unfold Stable at *
  simp only [residue_mul,mul_div_assoc]
  simpa only [mul_zero] using h.const_mul a

lemma stable_sum {α : Type} (A : Finset α) (f : α → ℕ → Law)
    (h : ∀ a ∈ A, Stable y (f a)) :
    Stable y (fun X w => ∑ a ∈ A, f a X w) := by
  unfold Stable at *
  simp only [residue_sum,sum_div]
  simpa only [sum_const_zero] using
    (tendsto_finsetSum (f := fun a X => residue y X (f a X) / total X) (a := fun _ => 0) A h)

lemma residue_stencil (m k e y X : ℕ) (f : Row → Law) :
    residue y X (fun w => stencil m k e (fun t => f t w)) =
      stencil m k e (fun t => residue y X (f t)) := by
  induction k generalizing m e f with
  | zero => simp only [stencil,residue_mul]
  | succ k ih =>
    simp only [stencil,residue_sum,residue_mul]
    apply sum_congr rfl
    intro i _
    rw [ih]

lemma stable_stencil (k : ℕ) (f : Row → ℕ → Law)
    (h : ∀ t, Good (k+1) k 0 t → Stable y (f t)) :
    Stable y (fun X w => stencil (k+1) k 0 (fun t => f t X w)) := by
  classical
  let r (X : ℕ) (t : Row) := if Good (k+1) k 0 t then residue y X (f t X) / total X else 0
  have hr : ∀ t, Tendsto (fun X => r X t) atTop (nhds 0) := by
    intro t
    by_cases ht : Good (k+1) k 0 t
    · simp only [r,ite_eq_left ht]; exact h t ht
    simp only [r,ite_eq_right ht]; exact tendsto_const_nhds
  have hh := stencil_tendsto (k+1) k 0 r (fun _ => 0) hr
  rw [stencil_zero] at hh
  apply hh.congr'
  filter_upwards with X
  rw [residue_stencil (f := fun t => f t X),div_eq_inv_mul,←stencil_mul]
  apply stencil_congr (ready_top k) (by simp)
  intro t ht
  simp only [r,ite_eq_left ht,div_eq_inv_mul]

lemma stable_paint {P : ℕ → Parts} {f : ℕ → Parts → Law} (a : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
      ∀ U ∈ (P X).powerset, |residue y X (f X U)| ≤ ε * total X) :
    Stable y (fun X w => a * ((∑ U ∈ (P X).powerset, f X U w) / ((P X).powerset.card:ℝ))) := by
  apply stable_mul
  apply stable_bound
  intro ε he
  filter_upwards [h ε he] with X hx
  have hp : 0 < ((P X).powerset.card:ℝ) := by rw [card_powerset]; positivity
  simp only [div_eq_inv_mul,residue_mul,residue_sum,abs_mul,abs_of_pos (inv_pos.mpr hp)]
  rw [inv_mul_le_iff₀ hp]
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum hx).trans_eq (by rw [sum_const,nsmul_eq_mul]))
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
lemma Stable.congr {y : ℕ} {f g : ℕ → Law} (h : Stable y f)
    (he : ∀ᶠ X : ℕ in atTop, ∀ w, f X w = g X w) : Stable y g := by
  unfold Stable at *
  apply h.congr'
  filter_upwards [he] with X hx
  rw [funext hx]

namespace Mesh
variable (G : Mesh) {y z k : ℕ} {A : Strip} {H : ℕ → MeasureFn}
  {t a b : Row} {C : ℝ}

def branchW (z k : ℕ) (H : ℕ → MeasureFn) (a : Row) (X : ℕ) :=
  batchW (G.bins X) k (realRow G.u a) (G.cluster X (stock z X G.tau) k) (policy X (H X))

def branchE (A : Strip) (k : ℕ) (b : Row) (X : ℕ) :=
  batchE (G.bins X) k (realRow G.u b) (A.set X)

def sales (z : ℕ) (A : Strip) (k : ℕ) (H : ℕ → MeasureFn) (a b : Row)
    (X : ℕ) (U : Parts) (w : ℕ → ℝ) :=
  ((G.branchW z k H a X).coat U).cost w *
    ((G.branchE A k b X).coat (stock z X G.tau \ U)).cost w

lemma cluster_sub {X k : ℕ} {P : Parts} :
    ∀ T ∈ G.cluster X P k, T ⊆ P :=
  fun _ ht => (area_mem.mp (mem_filter.mp ht).1).1

lemma sales_bound (h : G.Fine) (hz : sfMod y ≤ z) (hA : A.b ≤ 20001/100000)
    (hk : k ∈ Icc G.u G.M)
    (ha : Bounded k a) (hb : Bounded k b)
    (hl : sizeRow a k ≤ k+1-G.narrow) (hr : sizeRow b k ≤ G.narrow)
    (hh : ∀ X T, |H X T| ≤ C) (hc : 1 ≤ C)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ U ∈ (stock z X G.tau).powerset,
    |residue y X (G.sales z A k H a b X U)| ≤ ε * total X := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/G.tau)
  have hc' : 0 < C := zero_lt_one.trans_le hc
  filter_upwards [eventually_gt_atTop (1:ℕ),G.bundled z A h,stock_total z G.tpos,
    Batch.uniform hz (Real.exp 4 / G.tau) (Batch.limit_pos m hc') he] with X hx hu hd ht
  intro U _
  have hv := hu.2 k hk
  have hw := batchW_tag hv (G.cluster_sub (P := stock z X G.tau) (X := X) (k := k))
    (G.left_good h hx ha hl) (H := policy X (H X)) (C := C) (by
      intro T hT
      obtain ⟨_,hL,hR⟩ := area_mem.mp (mem_filter.mp hT).1
      rw [policy,abs_mul,abs_of_nonneg (ask_nn hR)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (ask_le hL)).trans (hh X T))
  have he' := batchE_tag hv hu.1 (G.right_good hx A hA hb hr) hc
  exact ht _ stock_sub hd _ _ _ _ (sides_cross U hc' G.tpos hm.le hw he'
    (fun q hq => (A.bounds hx hq).2.1))

lemma stable_line (h : G.Fine) (hz : sfMod y ≤ z) (hA : A.b ≤ 20001/100000)
    (hk : k ∈ Icc G.u G.M) (hh : ∀ X T, |H X T| ≤ C) (hc : 1 ≤ C)
    (ht : Good (k+1) k 0 t) :
    Stable y (fun X w => G.policyLine X (stock z X G.tau) (H X) (A.set X) k w t) := by
  obtain ⟨a,b,rfl,ha,hb,hl,hr⟩ :=
    can_split (k+1-G.narrow) G.narrow t ht (by omega)
  have hs := stable_paint (P := fun X => stock z X G.tau) (factorCut G.u k a b)
    (G.sales_bound h hz hA hk ha hb hl hr hh hc)
  apply hs.congr
  filter_upwards [G.bundled z A h,eventually_gt_atTop (1:ℕ)] with X hu hx
  intro w
  rw [policyLine,line_sides (G.apart hx) (hu.2 k hk) G.cluster_sub hu.1]
  simp only [sales,branchW,branchE,batchW_cost,batchE_cost]

theorem plan_stable (h : G.Fine) (hz : sfMod y ≤ z) (hA : A.b ≤ 20001/100000)
    (hh : ∀ X T, |H X T| ≤ C) (hc : 1 ≤ C) :
    Stable y (fun X => G.plan X (stock z X G.tau) (H X) (A.set X)) := by
  apply stable_sum _ (fun k X w => stencil (k+1) k 0
    (G.policyLine X (stock z X G.tau) (H X) (A.set X) k w))
  intro k hk
  exact stable_stencil k (fun t X w =>
    G.policyLine X (stock z X G.tau) (H X) (A.set X) k w t)
    (fun _ ht => G.stable_line h hz hA hk hh hc ht)

end Mesh
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift

variable {z X : ℕ} {κ τ B N K L a ε η v C I : ℝ} {w g H : MeasureFn}

structure Test (X : ℕ) (N K κ ε : ℝ) (f H : MeasureFn) : Prop where
  full : ∀ U, N-κ ≤ size X U → size X U ≤ N → (∀ p ∈ U, score X p ≤ level) →
    evaluate X f U ≤ 0
  shortfall : ∀ T, N-K-2*κ ≤ size X T → size X T ≤ N-level →
    evaluate X f T ≤ reward X ε H T

def net (X : ℕ) (κ τ B : ℝ) (g w : MeasureFn) (T : Parts) :=
  g T - w T - penalty κ B * atom X τ T

lemma net_model (z X : ℕ) (κ τ B : ℝ) (g w : MeasureFn) :
    model z X (net X κ τ B g w) =
      model z X g - model z X w - penalty κ B * model z X (atom X τ) := by
  simp only [model,net,mul_sub,sum_sub_distrib,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

lemma net_bd (hk : 0 < κ) (hb : 0 < B)
    (hg : ∀ T ∈ short X level (pool z X), |g T| ≤ B)
    (hw : ∀ T ∈ short X level (pool z X), |w T| ≤ L) (τ : ℝ) :
    ∀ T ∈ short X level (pool z X), |net X κ τ B g w T| ≤ B+L+penalty κ B := by
  intro T ht
  apply (abs_sub _ _).trans
  refine add_le_add ((abs_sub _ _).trans (add_le_add (hg T ht) (hw T ht))) ?_
  rw [abs_mul, abs_of_nonneg (penalty_nn hk hb)]
  exact mul_le_of_le_one_right (penalty_nn hk hb) (atom_bd _ _ _)

lemma net_eval (X : ℕ) (κ B : ℝ) (ht : τ ≤ level) (g w : MeasureFn) (U : Parts) :
    evaluate X (net X κ τ B g w) U =
      evaluate X g U - evaluate X w U - penalty κ B * dust X τ U := by
  rw [← atom_eval X ht]
  simp only [evaluate,net,mul_sub,sum_sub_distrib,mul_sum]
  congr 1
  apply sum_congr rfl; intros; ring

lemma Test.nonpos (h : Test X N K κ ε g H)
    (hn : N ≤ 9/5) (hk : 0 < κ) (ht : τ ≤ level) (hb : 0 < B)
    (hg : ∀ T ∈ short X level (pool z X), |g T| ≤ B) (hh : ∀ T, 0 ≤ H T)
    (hw : Represents z X (cover X (stock z X τ) ε H) L a w) :
    ∀ U ⊆ pool z X, N-κ ≤ size X U → size X U ≤ N →
    (∀ p ∈ U, score X p ≤ K) → evaluate X (net X κ τ B g w) U ≤ 0 := by
  intro U hs hl hu hsm
  have hw' := (hw.eq U hs).symm ▸ cover_nn X (stock z X τ) U ε hh
  have hb' : 0 < bound B := mul_pos (Real.exp_pos _) hb
  have h0 : 0 ≤ penalty κ B * dust X τ U := mul_nonneg (penalty_nn hk hb) (dust_nn _ _ _)
  rw [net_eval X κ B ht]
  rcases le_total (dust X τ U) κ with hd|hd
  · by_cases hall : ∀ p ∈ U, score X p ≤ level
    · exact sub_nonpos.mpr ((sub_le_self _ hw').trans ((h.full U hl hu hall).trans h0))
    push Not at hall
    obtain ⟨p,hp,hp'⟩ := hall
    let R := U.erase p
    let T := R ∩ stock z X τ
    have hr : R ⊆ U := erase_subset _ _
    have hR := hr.trans hs
    have he : size X R + score X p = size X U := sum_erase_add _ _ hp
    have hv : size X R ≤ level := by unfold level at *; linarith only [he,hu,hp',hn]
    have hd' := dust_mono X τ hr
    have hsplit : size X R = size X T + dust X τ R := dust_eq hR τ
    have ht' : size X T ≤ size X R := size_le inter_subset_left
    have h₁ : N-K-2*κ ≤ size X T := by linarith only [hsm p hp,hd,hd',hsplit,he,hl]
    have h₂ : size X T ≤ N-level := by linarith only [ht',hu,he,hp']
    have pay : evaluate X g T ≤ evaluate X w R :=
      (h.shortfall T h₁ h₂).trans
        ((cover_ge X (stock z X τ) R ε hh (ht'.trans hv)).trans (hw.eq R hR).symm.le)
    have hel : bound B ≤ penalty κ B := by
      unfold penalty
      linarith only [hb',div_nonneg hb'.le hk.le]
    have hc : evaluate X g R ≤ evaluate X w R + penalty κ B * dust X τ U :=
      (omit_tiny hR hv g (fun T hT => hg T (short_mem.mpr
        ⟨(short_mem.mp hT).1.trans hR,(short_mem.mp hT).2⟩)) hb.le τ).trans
        (add_le_add pay (mul_le_mul hel hd' (dust_nn _ _ _) (penalty_nn hk hb)))
    rw [sub_nonpos, sub_le_iff_le_add']
    unfold evaluate
    rw [remove_large hp hp']
    exact hc
  have hu' : size X U ≤ 3 := by linarith only [hu,hn]
  have hs' : evaluate X g U ≤ bound B :=
    score_bound hb.le hu' (fun T hT =>
      hg T (short_mem.mpr ⟨(short_mem.mp hT).1.trans hs,(short_mem.mp hT).2⟩))
  have ht' : bound B ≤ penalty κ B * dust X τ U :=
    (div_le_iff₀ hk).mp (le_add_of_nonneg_left (by positivity : 0 ≤ 2 * bound B)) |>.trans
      (mul_le_mul_of_nonneg_left hd (penalty_nn hk hb))
  exact sub_nonpos.mpr ((sub_le_self _ hw').trans (hs'.trans ht'))

structure Majorant (ε C v : ℝ) (H : ℕ → MeasureFn) : Prop where
  precision : 0 < ε
  small : ε ≤ 1
  nn : ∀ X T, 0 ≤ H X T
  cap : ∀ X T, H X T ≤ C
  budget : ∀ z : ℕ, ∀ τ : ℝ, 0 < τ → τ ≤ ε → 18*τ ≤ (ε/2)^6 →
    ∀ᶠ X : ℕ in atTop, expense X (stock z X τ) (H X) ≤ v * Z X (stock z X τ) 1

variable {H' : ℕ → MeasureFn}

lemma Majorant.payment_bound (p : Majorant ε C v H')
    (z : ℕ) (ht : 0 < τ) (ht' : τ ≤ ε) (hs : 18*τ ≤ (ε/2)^6) :
    ∀ᶠ X : ℕ in atTop, payment X (stock z X τ) ε (H' X) ≤ v := by
  filter_upwards [p.budget z τ ht ht' hs,
    adequate_stock z ht (ht'.trans p.small) p.precision p.small hs] with X he ha
  apply le_of_mul_le_mul_right _ (Z_pos X (stock z X τ) zero_le_one)
  exact (payment_le (fun q hq => (pool_mem.mp (stock_sub hq)).1) ha (p.nn _)).trans he

theorem Majorant.density (p : Majorant ε C v H') (hp : v < I)
    (hn : 7/4 < N) (hn' : N < 9/5) (hk : 0 < κ) (hk' : κ ≤ N - 7/4) (hb : 0 < B)
    (h : ∀ z : ℕ, ∀ᶠ X : ℕ in atTop, ∃ f, Test X N K κ ε f (H' X) ∧
      (∀ T ∈ short X level (pool z X), |f T| ≤ B) ∧ I ≤ model z X f) :
    ∃ A : Strip, A.b < 1/4 ∧ ∃ e : ℝ, 0 < e ∧ ∀ᶠ X : ℕ in atTop, e * X ≤ ((A.candidates K X).card : ℝ) := by
  let d := (I - v) / 3
  have hd : 0 < d := div_pos (sub_pos.mpr hp) (by norm_num)
  let L := penalty κ B
  have hL : 0 < L := by unfold L penalty bound; positivity
  let t := min (min level ε) (min ((ε/2)^6/18) (d / (2*L)))
  have he := p.precision
  have ht : 0 < t := by unfold t level; positivity
  have ht' : t ≤ min (min level ε) (min ((ε/2)^6/18) (d / (2*L))) := le_rfl
  simp only [le_min_iff] at ht'
  obtain ⟨⟨ht₁,ht₂⟩,ht₃,ht₄⟩ := ht'
  have hs : 18*t ≤ (ε/2)^6 := by linarith only [ht₃]
  have hloss : L * (2*t) ≤ d := by linarith only [(le_div_iff₀ (by positivity : 0 < 2*L)).mp ht₄]
  obtain ⟨m,hm⟩ := exists_nat_ge (1/t)
  have hC := (p.nn 0 ∅).trans (p.cap _ _)
  let D := coeffLimit (coverLimit C (Real.exp 4 / t) m) t m
  have hD : 0 ≤ D := by unfold D coeffLimit coverLimit; positivity
  apply extract (B := B + D + L) (by positivity) hd hn hn' hk hk'
  intro z
  filter_upwards [h z,p.payment_bound z ht ht₂ hs,atom_mean z ht ht₁,
    cover_represents z ht (ht₂.trans p.small) he.le hC hm] with X hi hu ha hr
  obtain ⟨g,hg,hg',hin⟩ := hi
  obtain ⟨w,hw⟩ := hr _ (p.nn X) (p.cap X)
  refine ⟨net X κ t B g w, net_bd hk hb hg' hw.bounded t,?_,
    hg.nonpos hn'.le hk ht₁ hb hg' (p.nn _) hw⟩
  rw [net_model,hw.mass]
  have hα := (mul_le_mul_of_nonneg_left ha hL.le).trans hloss
  unfold L d at *
  linarith only [hin,hp,hu,hα]

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
structure Grant (A : Strip) (K δ : ℝ) (y X : ℕ) where
  S : Finset ℕ
  c : ℕ → ℝ
  valid : ∀ m ∈ S, 0 < m ∧ (m:ℝ) ≤ (X:ℝ) ^ (999999/1000000 : ℝ) ∧
    m.Coprime (sfMod y) ∧ |c m| ≤ 1
  norm : normWeight S c ≤ 1
  tax : ℕ → ℕ → ℝ
  nn : ∀ n q, 0 ≤ tax n q
  main : δ * A.mass X * total X ≤
    massNorm S c * A.mass X * total X - rowSum y X (fun n => ∑ q ∈ A.set X, tax n q)
  bounded : ∀ n ∈ Ioc X (2*X), ∀ q ∈ A.set X, q ∣ n^2+1 → partSum S c n q ≤ 1
  negative : ∀ n ∈ Ioc X (2*X), ∀ q ∈ A.set X, q ∣ n^2+1 →
    Squarefree (n^2+1) → SmallFactors X n K → partSum S c n q ≤ tax n q

variable (A : Strip)

theorem obs_limit {K δ : ℝ} {y X : ℕ} (hx : 5 ≤ X) (C : Grant A K δ y X) :
    A.obs y X C.S C.c - rowSum y X (fun n => ∑ q ∈ A.set X, C.tax n q) ≤ 225 * (((bad y X).card:ℝ) + ((A.candidates K X).card:ℝ)) := by
  let T := bad y X ∪ A.candidates K X
  have hs : T ⊆ Ioc X (2*X) := union_subset (filter_subset _ _) (filter_subset _ _)
  have hu (n : ℕ) (hn : n ∈ Ioc X (2*X)) :
      sfWeight y X n * (∑ q ∈ A.set X, (partSum C.S C.c n q - C.tax n q)) ≤ if n ∈ T then 225 else 0 := by
    by_cases h : n ∈ T
    · rw [ite_eq_left h]
      have hr (q : ℕ) (hq : q ∈ A.set X) : partSum C.S C.c n q - C.tax n q ≤ divides q n := by
        by_cases hd : q ∣ n^2+1
        · rw [divides,ite_eq_left hd]
          exact (sub_le_self _ (C.nn _ _)).trans (C.bounded n hn q hq hd)
        rw [partSum_zero _ _ hd,divides,ite_eq_right hd]
        exact sub_le_self _ (C.nn _ _)
      exact (mul_le_mul_of_nonneg_left ((sum_le_sum hr).trans (A.count_markers hx (mem_Ioc.mp hn).2))
        (sfWeight_nonneg y X n)).trans
        ((mul_le_mul_of_nonneg_right (weight_le y X n) (by norm_num : (0:ℝ)≤15)).trans_eq (by norm_num))
    rw [ite_eq_right h]
    by_cases hg : goodInt y (n:ℤ)
    · have hsq : Squarefree (n^2+1) := by
        by_contra h'
        exact h (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hn,hg,h'⟩)))
      apply mul_nonpos_of_nonneg_of_nonpos (sfWeight_nonneg y X n)
      refine sum_nonpos fun q hq => ?_
      by_cases hd : q ∣ n^2+1
      · apply sub_nonpos.mpr
        apply C.negative n hn q hq hd hsq
        by_contra h'
        exact h (mem_union.mpr (Or.inr (mem_filter.mpr
          ⟨hn,goodInt_even hg,hsq,h',q,hq,hd⟩)))
      exact sub_nonpos.mpr ((partSum_zero _ _ hd).le.trans (C.nn _ _))
    simp [sfWeight,hg]
  rw [A.obs_eq,rowSum,rowSum,←sum_sub_distrib]
  simp_rw [←mul_sub,←sum_sub_distrib]
  refine (sum_le_sum hu).trans ?_
  rw [← sum_filter, show {n ∈ Ioc X (2*X) | n ∈ T} = T by
    ext x; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hs h,
    sum_const, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_union_le (bad y X) (A.candidates K X)) (by norm_num)

lemma admissible {y X : ℕ} {K δ : ℝ} (hx : 1 < X)
    (hc : ∀ q ∈ A.set X, q.Coprime (sfMod y)) (C : Grant A K δ y X) :
    Admissible y X C.S (A.set X) C.c (fun _ => 1) := by
  constructor
  · intro m hm
    obtain ⟨h0,h1,h2,h3⟩ := C.valid m hm
    have hcard : 0 < m.divisors.card := card_pos.mpr ⟨m, Nat.mem_divisors.mpr ⟨dvd_refl _,h0.ne'⟩⟩
    exact ⟨h0,h1,h2,h3.trans (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ m.divisors.card)))⟩
  intro q hq
  obtain ⟨hp,hl,hu⟩ := A.bounds hx hq
  exact ⟨hp,hl,hu,hc _ hq,by norm_num⟩


theorem positive {K δ : ℝ} (hδ : 0 < δ)
    (h : ∀ y : ℕ, ∀ᶠ X : ℕ in atTop, Nonempty (Grant A K δ y X)) :
    ∀ᶠ X : ℕ in atTop, (δ * A.limit / 4000) * X ≤ ((A.candidates K X).card:ℝ) := by
  have hp := mul_pos hδ A.limit_pos
  obtain ⟨y,hy⟩ := bad_bound (by positivity : 0 < δ*A.limit / 4000)
  filter_upwards [eventually_ge_atTop (5:ℕ), hy, A.coprime y, h y, A.lower,
    A.observed_average y (by positivity : 0 < δ*A.limit/4)] with X hx hb hc hC hL hO
  obtain ⟨C⟩ := hC
  have ht := total_pos (by omega : 0 < X)
  have he := (abs_le.mp (hO _ _ (admissible A (by omega) hc C) C.norm)).1
  have hl := mul_le_mul_of_nonneg_left hL hδ.le
  have htotal : 1/2 * (X:ℝ) ≤ total X :=
    mul_le_mul_of_nonneg_right fixedIntegral_bounds.1 (Nat.cast_nonneg _)
  linarith only [he,hb,obs_limit A hx C,C.main,mul_le_mul_of_nonneg_right hl ht.le,
    mul_le_mul_of_nonneg_left htotal hp.le,mul_nonneg hp.le (Nat.cast_nonneg (α:=ℝ) X)]
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
namespace Mesh
variable (G : Mesh) {X z p q m n : ℕ} {P U W : Parts} {H : MeasureFn}

lemma umbrella_congr (h : G.Fine) (Q : Parts) (H : MeasureFn)
    (hv : ∀ k ∈ Icc G.u G.M, heap (G.bins X) k ⊆ Q)
    (hu : ∀ r ∈ Q, r ≠ q → (r ∈ U ↔ r ∈ W)) :
    G.umbrella X q Q H U = G.umbrella X q Q H W := by
  unfold umbrella
  apply sum_congr rfl
  intro T ht
  obtain ⟨ha,hl,hs⟩ := area_mem.mp ht
  have he : T ⊆ U ↔ T ⊆ W :=
    ⟨fun hh r hr => (hu r (mem_erase.mp (ha hr)).2 (mem_erase.mp (ha hr)).1).mp (hh hr),
     fun hh r hr => (hu r (mem_erase.mp (ha hr)).2 (mem_erase.mp (ha hr)).1).mpr (hh hr)⟩
  have he' : hit T U = hit T W := by simp only [hit,he]
  let k := G.index (size X T)
  have hk : k ∈ Icc G.u G.M := mem_Icc.mpr ⟨G.index_ge h _,G.index_bound h hl hs⟩
  let V := remove (G.bins X) (insert q T)
  have hi : hist V k U = hist V k W := by
    rw [hist_eq (hist_bounded _ _ _)]
    intro i hi
    rw [hist_at V W hi]
    have he : U ∩ V i = W ∩ V i := by
      ext r
      rw [mem_inter,mem_inter]
      by_cases hr : r ∈ V i
      · obtain ⟨hr',hn⟩ := mem_sdiff.mp hr
        have hne : r ≠ q := by rintro rfl; exact hn (mem_insert_self _ _)
        rw [hu r (hv k hk (sub_heap hi hr')) hne]
      tauto
    rw [he]
  unfold shield
  dsimp only
  rw [he',hi]

def tax (z X : ℕ) (H : MeasureFn) (n q : ℕ) :=
  onSet (n^2+1).primeFactors q * G.umbrella X q (stock z X G.tau) H (n^2+1).primeFactors

lemma tax_nn (h : G.Fine) (hh : ∀ T, 0 ≤ H T) (z X n q : ℕ) : 0 ≤ G.tax z X H n q :=
  mul_nonneg (by unfold onSet; split <;> norm_num) (G.umbrella_nn h hh _ _ _ _)

lemma tax_eq (h : G.Fine) (H : MeasureFn)
    (hv : ∀ k ∈ Icc G.u G.M, heap (G.bins X) k ⊆ stock z X G.tau)
    (hp : Nat.Prime q) (he : n^2+1 = q*m) :
    G.tax z X H n q = G.umbrella X q (stock z X G.tau) H (actual z X m) := by
  have hd : q ∣ n^2+1 := he.symm ▸ dvd_mul_right _ _
  have h0 : n^2+1 ≠ 0 := by omega
  have hm : m ≠ 0 := by rintro rfl; simp at he
  rw [tax,onSet,ite_eq_left (Nat.mem_primeFactors.mpr ⟨hp,hd,h0⟩),one_mul]
  apply G.umbrella_congr h _ _ hv
  intro r hr hn
  have hs := stock_sub hr
  have hpr := (pool_mem.mp hs).1
  rw [actual,mem_inter,Nat.mem_primeFactors,Nat.mem_primeFactors]
  have hx : r ∣ n^2+1 ↔ r ∣ m := by
    rw [he,hpr.dvd_mul]
    have hc := (Nat.coprime_primes hpr hp).mpr hn
    exact or_iff_right (hpr.coprime_iff_not_dvd.mp hc)
  rw [hx]
  tauto

lemma tax_model (h : G.Fine) (hf : G.Frugal) (z : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ (A : Strip) (H : MeasureFn) (v : ℝ), (∀ T, 0 ≤ H T) →
    expense X (stock z X G.tau) H ≤ v * Z X (stock z X G.tau) 1 →
      G.plan X (stock z X G.tau) H (A.set X) dens ≤ v * A.mass X := by
  filter_upwards [eventually_gt_atTop (1:ℕ),G.bill_paid h hf z] with X hx hp
  intro A H v hh he
  rw [G.plan_dens h hx,Strip.mass,mul_comm v,sum_mul]
  apply sum_le_sum
  intro q _
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_iff_left₀ (Z_pos X (stock z X G.tau) zero_le_one)).mp
      ((hp q H hh).trans he)) (dens_nn q)

end Mesh
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
variable {X z q : ℕ} {κ N K B : ℝ} {f H : MeasureFn}

structure Proposal (X : ℕ) (N K κ : ℝ) (f H : MeasureFn) : Prop where
  full : ∀ U, N-κ ≤ size X U → size X U ≤ N → (∀ p ∈ U, score X p ≤ level) →
    evaluate X f U ≤ 0
  shortfall : ∀ T, N-K-2*κ ≤ size X T → size X T ≤ N-level →
    evaluate X f T ≤ ask (size X T) * H T

def retain (X : ℕ) (κ B τ : ℝ) (f : MeasureFn) (T : Parts) :=
  f T - penalty κ B * atom X τ T

lemma retain_model (z X : ℕ) (κ B τ : ℝ) (f : MeasureFn) :
    model z X (retain X κ B τ f) =
      model z X f - penalty κ B * model z X (atom X τ) := by
  simp only [model,retain,mul_sub,sum_sub_distrib,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

lemma retain_bd (hk : 0 < κ) (hb : 0 < B)
    (hg : ∀ T ∈ short X level (pool z X), |f T| ≤ B) (τ : ℝ) :
    ∀ T ∈ short X level (pool z X), |retain X κ B τ f T| ≤ B+penalty κ B := by
  intro T ht
  apply (abs_sub _ _).trans
  refine add_le_add (hg T ht) ?_
  rw [abs_mul,abs_of_nonneg (penalty_nn hk hb)]
  exact mul_le_of_le_one_right (penalty_nn hk hb) (atom_bd _ _ _)

lemma retain_eval (X : ℕ) (κ B : ℝ) {τ : ℝ} (ht : τ ≤ level) (f : MeasureFn) (U : Parts) :
    evaluate X (retain X κ B τ f) U =
      evaluate X f U - penalty κ B * dust X τ U := by
  rw [←atom_eval X ht]
  simp only [evaluate,retain,mul_sub,sum_sub_distrib,mul_sum]
  congr 1
  apply sum_congr rfl; intros; ring

lemma Proposal.paid (h : Proposal X N K κ f H) (G : Mesh) (hG : G.Fine) (hx : 1 < X)
    (hn : N ≤ 9/5) (hk : 0 < κ) (hmin : 1/4 ≤ N-K-2*κ) (hb : 0 < B)
    (hg : ∀ T ∈ short X level (pool z X), |f T| ≤ B) (hh : ∀ T, 0 ≤ H T)
    (U : Parts) (hs : U ⊆ pool z X) (hq : q ∉ U) (hl : N-κ ≤ size X U) (hu : size X U ≤ N)
    (hsm : ∀ p ∈ U, score X p ≤ K) :
    evaluate X (retain X κ B G.tau f) U ≤ G.umbrella X q (stock z X G.tau) H U := by
  have ht : G.tau ≤ level := hG.trans (by norm_num [level])
  have hw' := G.umbrella_nn hG hh X q (stock z X G.tau) U
  have hb' : 0 < Profile.bound B := mul_pos (Real.exp_pos _) hb
  have h0 : 0 ≤ penalty κ B * dust X G.tau U := mul_nonneg (penalty_nn hk hb) (dust_nn _ _ _)
  rw [retain_eval X κ B ht]
  rcases le_total (dust X G.tau U) κ with hd|hd
  · by_cases hall : ∀ p ∈ U, score X p ≤ level
    · exact (sub_le_self _ h0).trans ((h.full U hl hu hall).trans hw')
    push Not at hall
    obtain ⟨p,hp,hp'⟩ := hall
    let R := U.erase p
    let T := R ∩ stock z X G.tau
    have hr : R ⊆ U := erase_subset _ _
    have hR := hr.trans hs
    have he : size X R + score X p = size X U := sum_erase_add _ _ hp
    have hv : size X R ≤ level := by unfold level at *; linarith only [he,hu,hp',hn]
    have hd' := dust_mono X G.tau hr
    have hsplit : size X R = size X T + dust X G.tau R := dust_eq hR G.tau
    have ht' : size X T ≤ size X R := Profile.size_le inter_subset_left
    have h₁ : N-K-2*κ ≤ size X T := by linarith only [hsm p hp,hd,hd',hsplit,he,hl]
    have h₂ : size X T ≤ N-level := by linarith only [ht',hu,he,hp']
    have pay : evaluate X f T ≤ G.umbrella X q (stock z X G.tau) H U :=
      (h.shortfall T h₁ h₂).trans (G.umbrella_owns hG hx hs hh hp' hq rfl
        (hmin.trans h₁) (ht'.trans hv))
    have hel : Profile.bound B ≤ penalty κ B := by
      unfold penalty
      linarith only [hb',div_nonneg hb'.le hk.le]
    have hc : evaluate X f R ≤ G.umbrella X q (stock z X G.tau) H U + penalty κ B * dust X G.tau U :=
      (omit_tiny hR hv f (fun T hT => hg T (short_mem.mpr
        ⟨(short_mem.mp hT).1.trans hR,(short_mem.mp hT).2⟩)) hb.le G.tau).trans
        (add_le_add pay (mul_le_mul hel hd' (dust_nn _ _ _) (penalty_nn hk hb)))
    rw [sub_le_iff_le_add]
    unfold evaluate
    rw [remove_large hp hp']
    exact hc
  have hu' : size X U ≤ 3 := by linarith only [hu,hn]
  have hs' : evaluate X f U ≤ Profile.bound B :=
    score_bound hb.le hu' (fun T hT =>
      hg T (short_mem.mpr ⟨(short_mem.mp hT).1.trans hs,(short_mem.mp hT).2⟩))
  have ht' : Profile.bound B ≤ penalty κ B * dust X G.tau U :=
    (div_le_iff₀ hk).mp (le_add_of_nonneg_left (by positivity : 0 ≤ 2 * Profile.bound B)) |>.trans
      (mul_le_mul_of_nonneg_left hd (penalty_nn hk hb))
  exact (sub_nonpos.mpr (hs'.trans ht')).trans hw'

end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
namespace Mesh
variable (G : Mesh) {z y X : ℕ} {C v δ B N κ K : ℝ} {A : Strip} {H : ℕ → MeasureFn}

lemma tax_bound (h : G.Fine) (hf : G.Frugal) (hz : sfMod y ≤ z)
    (hA : A.b ≤ 20001/100000) (hc : 1 ≤ C) (hd : 0 < δ)
    (hh : ∀ X T, 0 ≤ H X T) (hc' : ∀ X T, H X T ≤ C)
    (he : ∀ᶠ X : ℕ in atTop, expense X (stock z X G.tau) (H X) ≤ v * Z X (stock z X G.tau) 1) :
    ∀ᶠ X : ℕ in atTop, rowSum y X (fun n => ∑ q ∈ A.set X, G.tax z X (H X) n q) ≤
      (v+δ) * A.mass X * total X := by
  have hs := G.plan_stable h hz hA (H := H)
    (fun X T => (abs_of_nonneg (hh X T)).trans_le (hc' X T)) hc
  have hl := A.limit_pos
  filter_upwards [eventually_gt_atTop (1:ℕ),he,G.tax_model h hf z,A.lower,
    hs.bound (by positivity : 0 < δ * (A.limit / 2))] with X hx he hm ha hr
  have hp := (total_pos (by omega : 0 < X)).le
  have ht := mul_le_mul_of_nonneg_right (hm A _ v (hh X) he) hp
  have hs' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hd.le) hp
  rw [abs_le] at hr
  have hu := hr.2
  unfold residue at hu
  simp only [G.plan_on h hx] at hu
  unfold tax
  linarith only [hu,ht,hs']

lemma grant (h : G.Fine) (hx : 5 ≤ X) (hA : ∀ n ∈ Ioc X (2*X), ∀ q ∈ A.set X, ∀ m : ℕ,
    n^2+1 = q*m → Squarefree (n^2+1) →
      N-κ ≤ size X (actual (sfMod y) X m) ∧ size X (actual (sfMod y) X m) ≤ N)
    (hh : ∀ T, 0 ≤ H X T) (hb : 0 < B)
    (ht : (∑ T ∈ (pool (sfMod y) X).powerset, mon (wt X) T) ≤ Real.exp 4)
    (hv : ∀ k ∈ Icc G.u G.M, heap (G.bins X) k ⊆ stock (sfMod y) X G.tau)
    (hs : rowSum y X (fun n => ∑ q ∈ A.set X, G.tax (sfMod y) X (H X) n q) ≤
      (v+δ)*A.mass X*total X)
    {f : MeasureFn} (hg : ∀ T ∈ short X level (pool (sfMod y) X), |f T| ≤ B)
    (hm : v+2*δ ≤ model (sfMod y) X f)
    (hn : ∀ U ⊆ pool (sfMod y) X, N-κ ≤ size X U → size X U ≤ N →
      (∀ p ∈ U, score X p ≤ K) → ∀ q, q ∉ U →
      evaluate X f U ≤ G.umbrella X q (stock (sfMod y) X G.tau) (H X) U) :
    Nonempty (Grant A K (δ/Profile.bound B) y X) := by
  let z := sfMod y
  have hp : 0 < Profile.bound B := mul_pos (Real.exp_pos 4) hb
  have hx1 : 1 < X := by omega
  refine ⟨⟨support z X,coefficient X (normalize B f),?_,normalized_norm hb ht hg,
    (fun n q => G.tax z X (H X) n q/Profile.bound B),?_,?_,?_,?_⟩⟩
  · intro m hm'
    obtain ⟨h0,hu,hc⟩ := support_ok (le_refl (sfMod y)) hx1 hm'
    exact ⟨h0,hu,hc,coefficient_le (normalized hb hg) hm'⟩
  · exact fun n q => div_nonneg (G.tax_nn h hh _ _ _ _) hp.le
  · have ha : 0 ≤ A.mass X := sum_nonneg fun p _ => dens_nn _
    have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm ha)
      (total_pos (by omega : 0 < X)).le
    have he' : rowSum y X (fun n => ∑ q ∈ A.set X, G.tax z X (H X) n q/Profile.bound B) =
        rowSum y X (fun n => ∑ q ∈ A.set X, G.tax z X (H X) n q)/Profile.bound B := by
      simp only [rowSum,←sum_div,←mul_div_assoc]
    rw [normalized_mean,he',div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
      div_mul_eq_mul_div,←sub_div,div_le_div_iff_of_pos_right hp]
    unfold z
    linarith only [he,hs]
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
  exact hn _ (actual_sub _ _ _) hl hu (actual_small hx1 he hm') q hqm

end Mesh
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
variable {κ B N K ε C v I : ℝ} {H : ℕ → MeasureFn}

theorem density (p : Majorant ε C v H) (hp : v < I)
    (_hn : 7/4 < N) (hn' : N < 9/5) (hk : 0 < κ) (_hk' : κ ≤ N - 7/4)
    (ha : 2-N+κ/2 ≤ 20001/100000) (hmin : 1/4 ≤ N-K-2*κ) (hb : 0 < B)
    (h : ∀ z : ℕ, ∀ᶠ X : ℕ in atTop, ∃ f, Proposal X N K κ f (H X) ∧
      (∀ T ∈ short X level (pool z X), |f T| ≤ B) ∧ I ≤ model z X f) :
    ∃ A : Strip, A.b < 1/4 ∧ ∃ e : ℝ, 0 < e ∧ ∀ᶠ X : ℕ in atTop, e * X ≤ ((A.candidates K X).card : ℝ) := by
  let δ := (I-v)/3
  have hd : 0 < δ := div_pos (sub_pos.mpr hp) (by norm_num)
  let L := penalty κ B
  have hL : 0 < L := by unfold L penalty Profile.bound; positivity
  have he := p.precision
  let t := min (min (1/1000000:ℝ) ε) (min ((ε/2)^6/18) (δ/(2*L)))
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨G,hf,hg,_⟩ := Mesh.choose_mesh ht
  unfold t at hg
  simp only [le_min_iff] at hg
  obtain ⟨⟨hG,hG'⟩,hprec,hbudget⟩ := hg
  have hs : 18*G.tau ≤ (ε/2)^6 := by linarith only [hprec]
  have hloss : L * (2*G.tau) ≤ δ := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*L)).mp hbudget]
  let A : Strip := ⟨2-N+κ/4,2-N+κ/2,by linarith,by linarith,by linarith⟩
  have ha' : A.b ≤ 20001/100000 := ha
  have hp' : 0 < Profile.bound (B+L) := mul_pos (Real.exp_pos _) (by positivity)
  have hd' := div_pos hd hp'
  refine ⟨A,ha'.trans_lt (by norm_num),_,div_pos (mul_pos hd' A.limit_pos) (by norm_num),
    positive A hd' ?_⟩
  intro y
  let z := sfMod y
  have ht' := G.tax_bound hG hf (le_refl (sfMod y)) ha' (le_max_left 1 C) hd p.nn
    (fun X T => (p.cap X T).trans (le_max_right 1 C)) (p.budget z G.tau G.tpos hG' hs)
  filter_upwards [eventually_ge_atTop (5:ℕ), h z,actual_size A z (by positivity : 0 < κ/4),
    pool_total z,ht',G.bundled z A hG,atom_mean z G.tpos (hG.trans (by norm_num [level]))]
    with X hx hg ha'' ht hu hv ha₀
  obtain ⟨g,hprop,hb',hi⟩ := hg
  have ha₁ : ∀ n ∈ Ioc X (2*X), ∀ q ∈ A.set X, ∀ m : ℕ, n^2+1 = q*m → Squarefree (n^2+1) →
      N-κ ≤ size X (actual z X m) ∧ size X (actual z X m) ≤ N := by
    intro n hn'' q hq m he hsq
    obtain ⟨h1,h2⟩ := ha'' n hn'' q hq m he hsq
    dsimp only [A] at h1 h2
    constructor <;> linarith
  refine G.grant hG hx ha₁ (p.nn X) (add_pos hb hL) ht hv.2 hu
    (retain_bd hk hb hb' G.tau) ?_ ?_
  · rw [retain_model]
    have hle := (mul_le_mul_of_nonneg_left ha₀ hL.le).trans hloss
    unfold L δ at *
    linarith only [hle,hi]
  intro U hs' hl hu' hall q hq
  exact hprop.paid G hG (by omega) hn'.le hk hmin hb hb' (p.nn X) U hs' hq hl hu' hall
end Rosser

end Lift
end Profile

end Conjectures.QuadraticPrimes.MarkedCofactor

end
