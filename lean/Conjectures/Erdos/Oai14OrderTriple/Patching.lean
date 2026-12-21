import Conjectures.Erdos.Oai14OrderTriple.Gaussian
import Conjectures.Erdos.Oai14OrderTriple.Window
import Conjectures.Erdos.Oai14Beal.ConePart03

/-
SPDX-License-Identifier: Apache-2.0
The ordinary arithmetic comparison applied to an integrally repaired tensor, including its auxiliary primes.
-/
noncomputable section
namespace OrderTriple.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith Filter Topology Real NumberField
open scoped Classical BigOperators
variable {A B K X ν : Type} [Field A] [Field B] [Field K] [NumberField K] [Finite X]
  {i : K →+* A} {S : PriceSystem i} {p : PriceAt B} {a : Arena A B}
  {L : Layout Plane X} {J : Finset Plane}

def mass (W : Finset (FinPlace K)) := ∑ v ∈ W, v.place.weight

lemma log_total {W : Finset (FinPlace K)} {m : ℕ} (hs : ∀ v ∉ W, v.abv (m:K) = 1) :
    (∑ v ∈ W, v.place.weight * log (v.abv (m:K))) = -log m := by
  have h := (Weighted.total_log (m:K)).eq
  rw [Weighted.wsum,finsum_eq_sum_of_support_subset _ (s:=W) ?_] at h
  · simpa using h
  intro v hv
  by_contra hn
  exact hv (by simp [hs v hn])

lemma patch_pf [Fintype X] (core : Core S) (hj : J.Nonempty) (hL : L.supp ⊆ ↑J)
    {T U : X → A} (hT : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (U x))
    {d : ℝ} (hU : Low S.arena S.cold L U (value S.arena S.cold L T - d))
    (hd : Flat.width J * log 2 < d) {W : Finset (FinPlace K)} {t : ℝ} (ht : 0 < t)
    {g : ∀ v, S.Ω v t → ℝ} (hb : ∀ v ∈ W, Mean.Bdd (g v))
    (hg : ∀ v ∈ W, ∀ s, Low S.arena (S.lab s) L T (value S.arena S.cold L T - g v s))
    {m n : ℕ} (hm : (m:K) ≠ 0) (hs : ∀ v ∉ W, v.abv (m:K) = 1)
    (hc : ∀ v ∈ W, ∀ s, t*log (v.abv (n:K)) + g v s ≤ t*log (v.abv (m:K)) + d)
    (hZ : ∀ x, IsIntegral ℤ (T x)) {M : (K →+* ℂ) → ℝ}
    (ha : Arch i (i (m:K) • T + i (n:K) • U) (fun σ => M σ + log m)) :
    ∑ v ∈ W, v.place.weight * S.mean v t (g v) ≤
      t * (𝔼 σ, M σ) + mass W * (2 * (Flat.width J * log 2)) := by
  let Z := i (m:K) • T + i (n:K) • U
  let ξ := Flat.width J * log 2
  let f (v : FinPlace K) := fun s : S.Ω v t =>
    value S.arena S.cold L Z - value S.arena (S.lab s) L Z
  obtain ⟨h₀,h₁⟩ := cold_repair hj hL hT hU hd ((map_ne_zero i).mpr hm) (i (n:K))
  have hz (x) : IsIntegral ℤ (Z x) := by
    simp only [Z,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_natCast]
    exact ((isIntegral_natCast _).mul (hZ x)).add ((isIntegral_natCast _).mul (hi x))
  have hp := core.pf L h₀ hz ha W ht
  have hf (v) (hv : v ∈ W) :
      S.mean v t (g v) ≤ S.mean v t (f v) + t*log (v.abv (m:K)) + 2*ξ := by
    have hfb : Mean.Bdd (f v) := (Mean.Bdd.const _).sub (core.bdd_real L _ v t)
    rw [← Mean.const (S.mean v t) (2*ξ),← Mean.const (S.mean v t) (t*_),← Mean.add,← Mean.add]
    refine Mean.mono _ (hb v hv) ((hfb.add (.const _)).add (.const _)) fun s => ?_
    have hx := local_repair core hj hL hU hi ht s (hg v hv s) (hc v hv s) h₀
    change value _ _ _ Z ≤ _ at hx
    change value _ _ _ T ≤ value _ _ _ Z + ξ at h₁
    dsimp only [f]
    unfold ξ at *
    linarith only [hx,h₁]
  refine (Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hf v hv)
    v.place.weight_pos.le).trans ?_
  simp only [mul_add,Finset.sum_add_distrib,mul_left_comm _ t,← Finset.mul_sum,← Finset.sum_mul,
    log_total hs]
  rw [Finset.expect_add_distrib,Fintype.expect_const] at hp
  change (∑ v ∈ W, v.place.weight * S.mean v t (f v)) ≤ _ at hp
  unfold ξ mass
  linarith only [hp]

end OrderTriple.Newton
end

/-
SPDX-License-Identifier: Apache-2.0
Distributing the denominator over many fixed auxiliary primes.
-/
noncomputable section
namespace OrderTriple.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith Filter Topology Real NumberField
open scoped Classical BigOperators
variable {A B K X ν : Type} [Field A] [Field B] [Field K] [NumberField K] [Finite X]
  {i : K →+* A} {S : PriceSystem i} {p : PriceAt B} {a : Arena A B}
  {L : Layout Plane X} {J : Finset Plane}

open Weighted
variable {V W : Finset (FinPlace K)} {t δ : ℝ}
def shift (p : Nat.Primes) (s : ℝ) := ⌊s/log p.val⌋₊
def scatter (D : Finset Nat.Primes) (s : ℝ) := ∏ p ∈ D,p.val^shift p s

lemma lgpos (p : Nat.Primes) : 0 < log p.val := log_pos (by exact_mod_cast p.prop.one_lt)

lemma scatter_pos (D : Finset Nat.Primes) (s : ℝ) : 0 < scatter D s :=
  Finset.prod_pos fun p _ => pow_pos p.prop.pos _

lemma scatter_log (D : Finset Nat.Primes) (s : ℝ) :
    D.card * s - (∑ p ∈ D,log p.val) ≤ log (scatter D s) := by
  rw [scatter,Nat.cast_prod,log_prod (fun p _ => by exact_mod_cast (pow_pos p.prop.pos _).ne'),
    ← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Nat.cast_pow,Real.log_pow,shift]
  have h := (div_lt_iff₀ (lgpos p)).mp (Nat.lt_floor_add_one (s/log p.val))
  linarith only [h]

lemma away (v : FinPlace K) {p : Nat.Primes} (hp : p ≠ v.resPrime) :
    v.abv (p.val:K) = 1 := by
  have ne : v.resPrime.val ≠ p.val := fun h => hp (Subtype.ext h.symm)
  simpa using (v.abv_eq_one_iff p.val).mpr ((v.prime_mem_iff _ p.prop).not.mpr ne)

lemma scatter_out {D : Finset Nat.Primes} {v : FinPlace K} (h : v.resPrime ∉ D) (s : ℝ) :
    v.abv (scatter D s : K) = 1 := by
  rw [scatter,Nat.cast_prod,map_prod]
  exact Finset.prod_eq_one (fun p hp => by
    rw [Nat.cast_pow,map_pow,away v (fun e => h (e ▸ hp)),one_pow])

lemma scatter_low (D : Finset Nat.Primes) (v : FinPlace K) {s : ℝ} (hs : 0 ≤ s) :
    -s ≤ log (v.abv (scatter D s:K)) := by
  by_cases h : v.resPrime ∈ D
  · rw [scatter,Nat.cast_prod,map_prod,Finset.prod_eq_single_of_mem _ h,Nat.cast_pow,map_pow,
      v.abv_resPrime,Real.log_pow,log_inv,mul_neg,neg_le_neg_iff,shift]
    · exact (le_div_iff₀ (lgpos _)).mp (Nat.floor_le (div_nonneg hs (lgpos _).le))
    intro p _ hp
    rw [Nat.cast_pow,map_pow,away v hp,one_pow]
  rw [scatter_out h,log_one]
  exact neg_nonpos.mpr hs

structure Dispersed (V W : Finset (FinPlace K)) (t δ R : ℝ) (n m : ℕ) : Prop where
  pos : 0 < m
  large : n * R ≤ log m
  unit : ∀ v ∈ V, v.abv (m:K) = 1
  support : ∀ v ∉ W, v.abv (m:K) = 1
  low : ∀ v : FinPlace K, -(n*δ) ≤ t*log (v.abv (m:K))

theorem spread (V : Finset (FinPlace K)) (ht : 0 < t) (hd : 0 < δ) (R : ℝ) :
    ∃ W, V ⊆ W ∧ ∀ᶠ n : ℕ in atTop, ∃ m, Dispersed V W t δ R n m := by
  obtain ⟨k,hk⟩ := exists_nat_gt (R/(δ/t))
  obtain ⟨D,hD,hk'⟩ := (Set.infinite_univ.sdiff
    (V.image FinPlace.resPrime).finite_toSet).exists_subset_card_eq k
  let W := V ∪ overPrimes K D
  refine ⟨W,Finset.subset_union_left,?_⟩
  have hpos : 0 < D.card * (δ/t) - R := sub_pos.mpr (by
    rw [hk']; exact (div_lt_iff₀ (div_pos hd ht)).mp hk)
  filter_upwards [(tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((∑ p ∈ D,log p.val)/(D.card * (δ/t)-R))))] with n hn
  let s := n * (δ/t)
  refine ⟨scatter D s,scatter_pos ..,?_,?_,?_,?_⟩
  · refine le_trans ?_ (scatter_log D s)
    have h := (div_le_iff₀ hpos).mp hn
    dsimp only [s]; linarith only [h]
  · intro v hv
    exact scatter_out (fun h => (hD h).2 (Finset.mem_image_of_mem _ hv)) s
  · intro v hv
    exact scatter_out (fun h => hv (Finset.mem_union_right _
      (mem_overPrimes.mpr h))) s
  intro v
  have hh := mul_le_mul_of_nonneg_left (scatter_low D v (s:=s) (by unfold s; positivity)) ht.le
  exact le_trans (le_of_eq (by unfold s; field_simp)) hh

end OrderTriple.Newton
end

/-
SPDX-License-Identifier: Apache-2.0
Simultaneous corrections at infinity at an additive cost of log two for the entire tensor.
-/
noncomputable section
namespace OrderTriple.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith Filter Topology Real NumberField
open scoped Classical BigOperators
variable {A B K X ν : Type} [Field A] [Field B] [Field K] [NumberField K] [Finite X]
  {i : K →+* A} {S : PriceSystem i} {p : PriceAt B} {a : Arena A B}
  {L : Layout Plane X} {J : Finset Plane}

variable [Fintype X] {U : PlaceC K → X → A} {T : X → A} {m n b : ℕ}
  {M : PlaceC K → ℝ} {R C : ℝ}

omit [Finite X] in
lemma fixup_arch (hm : 0 < m) (hc : 0 < C)
    {z : PlaceC K → 𝓞 K} (hz : ∀ σ τ : PlaceC K,
      ‖(m:ℂ)*selector σ τ - (↑(n*b:ℕ):ℂ)*σ (z τ)‖ ≤ (↑(n*b:ℕ):ℝ)*C)
    (ha : ∀ σ : A →+* ℂ, ∀ τ, σ.comp i = τ ∨ star (σ.comp i) = τ →
       (∑ x, ‖σ ((T-U τ) x)‖) ≤ exp (M (σ.comp i)))
    (hu : ∀ σ : A →+* ℂ, ∀ τ, (∑ x, ‖σ (U τ x)‖) ≤ exp R)
    (hR : ∀ τ, Fintype.card (PlaceC K) * ((↑(n*b:ℕ):ℝ)*C*exp R) ≤ m*exp (M τ)) :
    Arch i (i (m:K) • T + i (n:K) • fixup i b z U) (fun σ => M σ + log 2 + log m) := by
  intro σ
  let ρ := σ.comp i
  refine (fixup_norm σ m n b z T U i).trans ?_
  rw [Real.exp_add,exp_log (by positivity),Real.exp_add,exp_log (by norm_num : (0:ℝ)<2)]
  have h₁ : (∑ τ, ((m:ℝ) * ‖selector ρ τ‖ * ∑ x, ‖σ ((T-U τ) x)‖)) ≤ m*exp (M ρ) := by
    calc
      _ ≤ ∑ τ, ((m:ℝ) * ‖selector ρ τ‖ * exp (M ρ)) := by
        refine Finset.sum_le_sum fun τ _ => ?_
        by_cases h : selector ρ τ = 0
        · simp [h]
        exact mul_le_mul_of_nonneg_left (ha σ τ (selector_nonzero h)) (by positivity)
      _ = _ := by rw [← Finset.sum_mul,← Finset.mul_sum,selector_norm,mul_one]
  have h₂ : (∑ τ, (‖(m:ℂ) * selector ρ τ - (↑(n*b:ℕ):ℂ) * ρ (z τ)‖ *
        ∑ x, ‖σ (U τ x)‖)) ≤ m*exp (M ρ) := by
    refine le_trans ?_ (hR ρ)
    rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
    exact Finset.sum_le_sum fun τ _ => mul_le_mul (hz ρ τ) (hu σ τ) (by positivity) (by positivity)
  exact (add_le_add h₁ h₂).trans_eq (by unfold ρ; ring)

lemma ratio_eventual (K : Type) [Field K] [NumberField K] (hn : 0 < n) (hb : 0 < b)
    (C R : ℝ) (M : PlaceC K → ℝ) :
    ∃ F, ∀ᶠ j : ℕ in atTop, ∀ m : ℕ, j*F ≤ log m → 0 < m → ∀ τ,
      Fintype.card (PlaceC K) * ((↑(n^j*b^j:ℕ):ℝ)*C*exp (j*R)) ≤ m*exp (j*M τ) := by
  let D := max 1 ((Fintype.card (PlaceC K):ℝ)*C)
  have hD : 1 ≤ D := le_max_left .. 
  let Q := log (n:ℝ)+log (b:ℝ)+R+log D
  let F := Finset.univ.sup' Finset.univ_nonempty fun τ => Q - M τ
  refine ⟨F,?_⟩
  filter_upwards [eventually_ge_atTop 1] with j hj m hm hm' τ
  calc
    _ = (n:ℝ)^j * b^j * ((Fintype.card (PlaceC K):ℝ)*C) * exp (j*R) := by push_cast; ring
    _ ≤ (n:ℝ)^j * b^j * D^j * exp (j*R) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((le_max_right ..).trans (le_self_pow₀ hD (by omega))) (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [← Real.log_le_log_iff (by have := zero_lt_one.trans_le hD; positivity) (by positivity),
        log_mul (by have := zero_lt_one.trans_le hD; positivity) (by positivity),Real.log_exp,
        log_mul (by positivity) (by have := zero_lt_one.trans_le hD; positivity),
        log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
        log_pow,log_pow,log_pow,Real.log_exp]
      have hx : Q - M τ ≤ F := Finset.le_sup' (fun τ => Q - M τ) (Finset.mem_univ τ)
      have := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg j)
      unfold Q at this
      linarith only [hm,this]

end OrderTriple.Newton
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform hypotheses for a sequence of tensors and their local corrections.
-/
noncomputable section
namespace OrderTriple.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith Filter Topology Real NumberField
open scoped Classical BigOperators
variable {A B K X ν : Type} [Field A] [Field B] [Field K] [NumberField K] [Finite X]
  {i : K →+* A} {S : PriceSystem i} {p : PriceAt B} {a : Arena A B}
  {L : Layout Plane X} {J : Finset Plane}

variable {V W : Finset (FinPlace K)} {t : ℝ}
def payment (V : Finset (FinPlace K)) (S : PriceSystem i) (t : ℝ) (g : ∀ v, S.Ω v t → ℝ) :=
  ∑ v ∈ V, v.place.weight * S.mean v t (g v)

def promote (V : Finset (FinPlace K)) (g : ∀ v, S.Ω v t → ℝ) (n : ℕ)
    (v : FinPlace K) : S.Ω v t → ℝ := if v ∈ V then (fun s => n*g v s) else (fun _ => 0)

variable {g : ∀ v, S.Ω v t → ℝ} {δ R : ℝ} {b : ℕ} {M : PlaceC K → ℝ}

lemma promote_bound (hb : ∀ v ∈ V, Mean.Bdd (g v)) (n : ℕ) (v : FinPlace K) :
    Mean.Bdd (promote V g n v) := by
  by_cases h : v ∈ V
  · simpa only [promote,ite_true,h,Pi.smul_def,smul_eq_mul] using (hb v h).smul (n:ℝ)
  simp only [promote,h,ite_false]
  exact .const _

lemma promote_total (hw : V ⊆ W) (g : ∀ v, S.Ω v t → ℝ) (n : ℕ) :
    payment W S t (promote V g n) = n*payment V S t g := by
  rw [payment,payment,← Finset.sum_subset hw (f:=fun v =>
    v.place.weight * S.mean v t (promote V g n v)) (by intro v _ h; simp [promote,h]),Finset.mul_sum]
  exact Finset.sum_congr rfl fun v hv => by
    simp only [promote,hv,ite_true,Mean.mul,mul_left_comm]

lemma upper_exists (V : Finset (FinPlace K)) (hb : ∀ v ∈ V, Mean.Bdd (g v)) :
    ∃ r, ∀ v ∈ V, ∀ s, g v s ≤ r := by
  have h (v) : ∃ r, 0 ≤ r ∧ ∀ s, promote V g 1 v s ≤ r := by
    obtain ⟨r,hr⟩ := promote_bound hb 1 v
    exact ⟨max 0 r,le_max_left ..,fun s => (le_abs_self _).trans ((hr s).trans (le_max_right ..))⟩
  choose r hr hr' using h
  refine ⟨∑ v ∈ V,r v,fun v hv s => ?_⟩
  exact le_trans (by simpa [promote,hv] using hr' v s) (Finset.single_le_sum (fun x _ => hr x) hv)

structure Lift (S : PriceSystem i) (V : Finset (FinPlace K)) (t : ℝ) (g : ∀ v, S.Ω v t → ℝ)
    (M : PlaceC K → ℝ) (J : Finset Plane) (δ R : ℝ) (b n : ℕ)
    {X : Type} [Fintype X] (L : Layout Plane X) (T : X → A) (U : PlaceC K → X → A) : Prop where
  on_sites : L.supp ⊆ ↑J
  nz : T ≠ 0
  integral : ∀ x, IsIntegral ℤ (T x)
  local_le : ∀ v ∈ V, ∀ s, Low S.arena (S.lab s) L T
    (value S.arena S.cold L T - n*g v s)
  drop : ∀ τ, Low S.arena S.cold L (U τ) (value S.arena S.cold L T - n * (2*δ))
  clear : ∀ τ x, IsIntegral ℤ (((b^n:ℕ):A) * U τ x)
  small : ∀ σ : A →+* ℂ, ∀ τ, σ.comp i = τ ∨ star (σ.comp i) = τ →
       (∑ x, ‖σ ((T-U τ) x)‖) ≤ exp (n*M (σ.comp i))
  bounded : ∀ σ : A →+* ℂ, ∀ τ, (∑ x, ‖σ (U τ x)‖) ≤ exp (n*R)

def Lifts (S : PriceSystem i) (V : Finset (FinPlace K)) (t : ℝ) (g : ∀ v, S.Ω v t → ℝ)
    (M : PlaceC K → ℝ) (J : Finset Plane) (δ R : ℝ) (b n : ℕ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (L : Layout Plane X) (T : X → A) (U : PlaceC K → X → A),
    Lift S V t g M J δ R b n L T U

end OrderTriple.Newton
end

/-
SPDX-License-Identifier: Apache-2.0
Comparison using bounded corrections and prescribed finite support.
-/
noncomputable section
namespace OrderTriple.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith Filter Topology Real NumberField
open scoped Classical BigOperators
variable {A B K X ν : Type} [Field A] [Field B] [Field K] [NumberField K] [Finite X]
  {i : K →+* A} {S : PriceSystem i} {p : PriceAt B} {a : Arena A B}
  {L : Layout Plane X} {J : Finset Plane}

variable {V W : Finset (FinPlace K)} {t δ R F : ℝ} {b n m N : ℕ}
    {g : ∀ v, S.Ω v t → ℝ} {M : PlaceC K → ℝ}

lemma promote_denom (ht : 0 < t) (hd : 0 < δ) {r : ℝ}
    (h₀ : ∀ v ∈ V, ∀ s, g v s ≤ r)
    (h₁ : ∀ v ∈ V, t * log (v.abv (N:K)) ≤ -r)
    (hm : Dispersed V W t δ F n m) (v : FinPlace K) (s : S.Ω v t) :
    t * log (v.abv ((N^n:ℕ):K)) + promote V g n v s ≤ t * log (v.abv (m:K)) + n*δ := by
  by_cases hv : v ∈ V
  · rw [Nat.cast_pow,map_pow,Real.log_pow,promote,ite_eq_left hv,hm.unit v hv,log_one]
    nlinarith only [mul_le_mul_of_nonneg_left (h₀ v hv s) (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left (h₁ v hv) (Nat.cast_nonneg n),mul_nonneg (Nat.cast_nonneg n) hd.le]
  rw [promote,ite_eq_right hv,add_zero]
  have hx := log_nonpos (v.abv.nonneg ((N^n:ℕ):K)) (v.abv_nat_le_one' _)
  exact (mul_nonpos_of_nonneg_of_nonpos ht.le hx).trans (by linarith only [hm.low v])

lemma patch_estimate (core : Core S) (hj : J.Nonempty) (ht : 0 < t)
    (hb : ∀ v ∈ V, Mean.Bdd (g v)) (hd : 0 < δ) {r : ℝ}
    (h₀ : ∀ v ∈ V, ∀ s, g v s ≤ r)
    (h₁ : ∀ v ∈ V, t * log (v.abv (N:K)) ≤ -r) (hw : V ⊆ W)
    (hm : Dispersed V W t δ F n m) (he : Flat.width J * log 2 < n*δ)
    (hc : Flat.width J * log (Fintype.card (PlaceC K)) ≤ n*δ)
    {C : ℝ} (hC : 0 < C) {z : PlaceC K → 𝓞 K} (hz : ∀ σ τ : PlaceC K,
      ‖(m:ℂ)*selector σ τ - (↑(N^n*b^n:ℕ):ℂ)*σ (z τ)‖ ≤ (↑(N^n*b^n:ℕ):ℝ)*C)
    (hR : ∀ τ, Fintype.card (PlaceC K)*((↑(N^n*b^n:ℕ):ℝ)*C*exp (n*R)) ≤ m*exp (n*M τ))
    (h : Lifts S V t g M J δ R b n) :
    n*payment V S t g ≤ n*(t * (𝔼 σ, M σ)) +
        (t * log 2 + mass W * (2*(Flat.width J * log 2))) := by
  obtain ⟨Y,_,L,T,U,h⟩ := h
  have hu := fixup_low hj h.on_sites (b^n) z h.drop
  have hu' : Low S.arena S.cold L (fixup i (b^n) z U)
      (value S.arena S.cold L T - n*δ) := hu.mono (by linarith only [hc])
  have hg (v) (_ : v ∈ W) (s : S.Ω v t) :
      Low S.arena (S.lab s) L T (value S.arena S.cold L T - promote V g n v s) := by
    by_cases hv : v ∈ V
    · rw [promote,ite_eq_left hv]; exact h.local_le v hv s
    rw [promote,ite_eq_right hv,sub_zero]
    exact fun _ => core.dom s L h.integral
  have ha := fixup_arch hm.pos hC hz (M:=fun σ => n*M σ) h.small h.bounded hR
  have hp := patch_pf core hj h.on_sites h.nz (fixup_int i z h.clear) hu' he ht
    (fun v _ => promote_bound hb n v) hg (by exact_mod_cast hm.pos.ne') hm.support
    (fun v _ => promote_denom ht hd h₀ h₁ hm v) h.integral ha
  rw [← promote_total hw]
  refine hp.trans_eq ?_
  rw [Finset.expect_add_distrib,Fintype.expect_const,← Finset.mul_expect]
  ring

end OrderTriple.Newton
end

/-
SPDX-License-Identifier: Apache-2.0
Height comparison from integral corrections with strictly lower geometric growth.
-/
noncomputable section
namespace OrderTriple.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith Filter Topology Real NumberField
open scoped Classical BigOperators
variable {A B K X ν : Type} [Field A] [Field B] [Field K] [NumberField K] [Finite X]
  {i : K →+* A} {S : PriceSystem i} {p : PriceAt B} {a : Arena A B}
  {L : Layout Plane X} {J : Finset Plane}

variable {V W : Finset (FinPlace K)} {t δ R F : ℝ} {b n m N : ℕ}
    {g : ∀ v, S.Ω v t → ℝ} {M : PlaceC K → ℝ}


lemma large_linear {d : ℝ} (hd : 0 < d) (c : ℝ) : ∀ᶠ j : ℕ in atTop, c < j*d :=
  (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (c/d))).mono
    fun _ h => (div_lt_iff₀ hd).mp h

theorem patch_limit (core : Core S) (hj : J.Nonempty) (ht : 0 < t)
    (hb : ∀ v ∈ V, Mean.Bdd (g v)) (hd : 0 < δ) (hpos : 0 < b)
    (h : ∀ᶠ j : ℕ in atTop, Lifts S V t g M J δ R b j) :
    payment V S t g ≤ t * (𝔼 σ, M σ) := by
  obtain ⟨r,hr⟩ := upper_exists V hb
  obtain ⟨N,hN,hN'⟩ := concentrated V ht r
  obtain ⟨C,hC,hz⟩ := round_selectors K
  obtain ⟨F,hF⟩ := ratio_eventual K hN hpos C R M
  obtain ⟨W,hw,hW⟩ := spread V ht hd F
  by_contra! h'
  let c := t * log 2 + mass W * (2*(Flat.width J * log 2))
  obtain ⟨n,hm,hf,hj₁,hj₂,hl,hh⟩ := (hW.and (hF.and ((large_linear hd (Flat.width J * log 2)).and
    ((large_linear hd (Flat.width J * log (Fintype.card (PlaceC K)))).and
      (h.and (large_linear (sub_pos.mpr h') c)))))).exists
  obtain ⟨m,hm⟩ := hm
  obtain ⟨z,hz⟩ := hz m (N^n*b^n) (by positivity)
  have hx := patch_estimate core hj ht hb hd hr hN' hw hm hj₁ hj₂.le hC hz
    (hf m hm.large hm.pos) hl
  unfold c at hh
  linarith only [hx,hh]

end OrderTriple.Newton
end

/-
SPDX-License-Identifier: Apache-2.0
Removing coefficients with small geometric price controls the complex norm of the remaining terms.
-/
noncomputable section
namespace OrderTriple.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith Filter Topology Real NumberField
open scoped Classical BigOperators
variable {A B K X ν : Type} [Field A] [Field B] [Field K] [NumberField K] [Fintype X]
  {i : K →+* A} {S : PriceSystem i} {p : PriceAt B} {a : Arena A B}
  {L : Layout Plane X} {J : Finset Plane}

variable {n b : ℕ} {P : X → MvPolynomial ν A} {Q : X → MvPolynomial (Option ν) A}
  {D : Finset (ν →₀ ℕ)} {B : Finset (Option ν →₀ ℕ)} {e : ν →₀ ℕ}
  {ε t q C R H G M : ℝ} {w u : ν → ℝ} {v : Option ν → ℝ}

def torus (t q : ℝ) (w u : ν → ℝ) (v : Option ν → ℝ) :=
  t⁻¹ • (v - pad w + q • (pad u - pad w))

def charge (t q C H G M ε : ℝ) :=
  M + (H-C+q*(G-C)+(6+2*q)*ε)/t

def cheap (n : ℕ) (C H ε : ℝ) (w : ν → ℝ) (v : Option ν → ℝ) (e : ν →₀ ℕ)
    (d : Option ν →₀ ℕ) := n*H + wt d v ≤ n*C + wt e w - n*(6*ε)

lemma passes_cut (ht : 0 < t) (hq : 0 ≤ q) {M : ℝ} {d : Option ν →₀ ℕ}
    (he : d.some = e) (h : ¬ cheap n C H ε w v e d)
    (hg : n*C + wt e w ≤ n*G + wt e u + 2*(n*ε)) :
    n*M - wt d (torus t q w u v) ≤ n*charge t q C H G M ε := by
  dsimp only [cheap] at h
  rw [torus,map_smul,smul_eq_mul,map_add,map_smul,smul_eq_mul,map_sub,map_sub,
    wt_pad,wt_pad,he,charge]
  apply (mul_le_mul_iff_right₀ ht).mp
  rw [mul_sub,← mul_assoc t t⁻¹,mul_inv_cancel₀ ht.ne',one_mul,mul_left_comm t (n:ℝ) (_+_),mul_add t,
    mul_div_cancel₀ _ ht.ne']
  linarith only [h,mul_le_mul_of_nonneg_left hg hq]

def discarded (B : Finset (Option ν →₀ ℕ)) (n : ℕ) (C H ε : ℝ) (w : ν → ℝ)
    (v : Option ν → ℝ) (e : ν →₀ ℕ) :=
  (B.filter fun d => d.some = e).filter (cheap n C H ε w v e)

def error (Q : X → MvPolynomial (Option ν) A) (B : Finset (Option ν →₀ ℕ))
    (n : ℕ) (C H ε : ℝ) (w : ν → ℝ) (v : Option ν → ℝ) (e : ν →₀ ℕ) :=
  ∑ d ∈ discarded B n C H ε w v e, coeff (tpow Q n) d

lemma discarded_sub : discarded B n C H ε w v e ⊆ B :=
  (Finset.filter_subset ..).trans (Finset.filter_subset ..)

lemma arch_remains {σ : A →+* ℂ} (ht : 0 < t) (hq : 0 ≤ q)
    (hP : ∀ x, freeze (Q x) = P x) (hB : Small J Q n B ε)
    (ha : Controlled σ Q (torus t q w u v) M)
    (hg : n*C + wt e w ≤ n*G + wt e u + 2*(n*ε)) :
    (∑ x, ‖σ ((coeff (tpow P n) e - error Q B n C H ε w v e) x)‖) ≤
        exp (n*(charge t q C H G M ε + ε)) := by
  rw [coeff_eq hP hB.support,error,discarded,← Finset.sum_filter_add_sum_filter_not
    (s:=B.filter (fun d => d.some = e)) (p:=cheap n C H ε w v e),add_sub_cancel_left]
  refine hB.exp_sum σ ((Finset.filter_subset ..).trans (Finset.filter_subset ..)) ?_
  intro d hd
  obtain ⟨hd,hc⟩ := Finset.mem_filter.mp hd
  have he := (Finset.mem_filter.mp hd).2
  exact ((ha.pow n).cauchy d).trans (Real.exp_le_exp.mpr (passes_cut ht hq he hc hg))

lemma error_size {σ : A →+* ℂ} (hB : Small J Q n B ε) (h : Controlled σ Q 0 R) :
    (∑ x, ‖σ (error Q B n C H ε w v e x)‖) ≤ exp (n*(R+ε)) := by
  refine hB.exp_sum σ discarded_sub fun d _ => ?_
  simpa using (h.pow n).cauchy d

omit [Fintype X] in
lemma error_int (hb : ∀ x, MvPolynomial.C (b:A) * Q x ∈ intPoly (Option ν) A)
    (x : Fin n → X) :
    IsIntegral ℤ (((b^n:ℕ):A) * error Q B n C H ε w v e x) := by
  rw [error,Finset.sum_apply,Finset.mul_sum]
  exact IsIntegral.sum _ fun d _ => clear_power hb n d x

end OrderTriple.Newton
end

/-
SPDX-License-Identifier: Apache-2.0
Simultaneous cold price drop for all omitted coefficients.
-/
noncomputable section
namespace OrderTriple.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith Filter Topology Real NumberField
open scoped Classical BigOperators
variable {A B K X ν : Type} [Field A] [Field B] [Field K] [NumberField K] [Fintype X]
  {i : K →+* A} {S : PriceSystem i} {p : PriceAt B} {a : Arena A B}
  {L : Layout Plane X} {J : Finset Plane}

variable {n b : ℕ} {P : X → MvPolynomial ν A} {Q : X → MvPolynomial (Option ν) A}
  {D : Finset (ν →₀ ℕ)} {B : Finset (Option ν →₀ ℕ)} {e : ν →₀ ℕ}
  {ε t q C R H G M : ℝ} {w u : ν → ℝ} {v : Option ν → ℝ}

omit [Fintype X] in
lemma Small.loss_sub (h : Small J P n D ε) (hj : J.Nonempty) {Y : Type} [Field Y] (p : PriceAt Y)
    {E : Finset (ν →₀ ℕ)} (hE : E ⊆ D) : Flat.width J * Real.log E.card ≤ n*ε := by
  have hl : Real.log E.card ≤ Real.log D.card := by
    by_cases h0 : E.card = 0
    · simp only [h0,Nat.cast_zero,log_zero]
      rcases Nat.eq_zero_or_pos D.card with h'|h'
      · simp [h']
      exact Real.log_nonneg (by exact_mod_cast h')
    exact log_le_log (by positivity) (by exact_mod_cast Finset.card_le_card hE)
  exact le_trans (mul_le_mul_of_nonneg_left hl (p.price.width_nonneg J hj)) h.loss

variable [Finite ν]

lemma error_low (hp : Good a p) (hj : J.Nonempty) (hL : L.supp ⊆ ↑J)
    (hn : Q ≠ 0) (hB : Small J Q n B ε) (he : 0 < ε) (h : n*C + wt e w ≤ R + n*ε) :
    Low a p (L.pow n) (error Q B n C (poly a p L Q v) ε w v e) (R - n*(2*ε)) := by
  have hd := discarded_sub (n:=n) (B:=B) (C:=C) (H:=poly a p L Q v) (ε:=ε) (w:=w) (v:=v) (e:=e)
  refine Low.mono (low_finset hj ((L.supp_pow n).trans hL)
    (M:=R-n*(4*ε)) (fun d hd' => ?_)) ?_
  · have h' := (Finset.mem_filter.mp hd').2
    unfold cheap at h'
    apply (coeff_bound hp hj hL hn v hB.support d).mono
    linarith only [h',h,hB.loss]
  · have hl := hB.loss_sub hj p hd
    linarith only [hl,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) he.le]

end OrderTriple.Newton
end

/-
SPDX-License-Identifier: Apache-2.0
A common coefficient measures ordinary losses and a second shifted geometric price.
-/
noncomputable section
namespace OrderTriple.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith Filter Topology Real NumberField
open scoped Classical BigOperators
variable {A B K X ν : Type} [Field A] [Field B] [Field K] [NumberField K] [Fintype X]
  {i : K →+* A} {S : PriceSystem i} {p : PriceAt B} {a : Arena A B}
  {L : Layout Plane X} {J : Finset Plane}

variable {n b : ℕ} {P : X → MvPolynomial ν A} {Q : X → MvPolynomial (Option ν) A}
  {D : Finset (ν →₀ ℕ)} {B : Finset (Option ν →₀ ℕ)} {e : ν →₀ ℕ}
  {ε t q C R H G M : ℝ} {w u : ν → ℝ} {v : Option ν → ℝ}

variable [Finite ν]
structure Chosen (S : PriceSystem i) (L : Layout Plane X) (P : X → MvPolynomial ν A)
    (w : ν → ℝ) (ε : ℝ) (n : ℕ) (e : ν →₀ ℕ) : Prop where
  nz : coeff (tpow P n) e ≠ 0
  low : n*poly S.arena S.cold L P w + wt e w ≤
    value S.arena S.cold (L.pow n) (coeff (tpow P n) e) + n*ε
  high (p : PriceAt S.B) : Good S.arena p → ∀ u : ν → ℝ,
    value S.arena p (L.pow n) (coeff (tpow P n) e) ≤ n*poly S.arena p L P u + wt e u + n*ε

lemma choose_one (core : Core S) (hj : J.Nonempty) (hL : L.supp ⊆ ↑J) (w : ν → ℝ)
    (hn : P ≠ 0) (hD : Small J P n D ε) : ∃ e, Chosen S L P w ε n e := by
  obtain ⟨e,he,h⟩ := select core.cold_good hj hL hn w hD.support
  refine ⟨e,he,by linarith only [h,hD.loss],fun p hp u => ?_⟩
  exact (coeff_bound hp hj hL hn u hD.support e he).trans (add_le_add_right hD.loss _)

def gain (S : PriceSystem i) (L : Layout Plane X) (P : X → MvPolynomial ν A) (w : ν → ℝ)
    (t : ℝ) (v : FinPlace K) (s : S.Ω v t) :=
  poly S.arena S.cold L P w - poly S.arena (S.lab s) L P w

lemma Chosen.local_le (h : Chosen S L P w ε n e) (core : Core S) {v : FinPlace K}
    (s : S.Ω v t) :
    Low S.arena (S.lab s) (L.pow n) (coeff (tpow P n) e)
      (value S.arena S.cold (L.pow n) (coeff (tpow P n) e) - n*(gain S L P w t v s - 2*ε)) := by
  intro _
  unfold gain
  linarith only [h.low,h.high _ (core.good s) w]

lemma Chosen.shift (h : Chosen S L P w ε n e) (core : Core S) (u : ν → ℝ) :
    n*poly S.arena S.cold L P w + wt e w ≤ n*poly S.arena S.cold L P u + wt e u + 2*(n*ε) := by
  linarith only [h.low,h.high _ core.cold_good u]

omit [Fintype X] [Finite ν] in
lemma integral_coeff (h : ∀ x, P x ∈ intPoly ν A) (n : ℕ) (e : ν →₀ ℕ) (x : Fin n → X) :
    IsIntegral ℤ (coeff (tpow P n) e x) :=
  by
    refine intPoly_coeff ?_ _
    exact (intPoly ν A).prod_mem fun _ _ => h _

end OrderTriple.Newton
end

/-
SPDX-License-Identifier: Apache-2.0
Choose the better of the two conjugate estimates before using lattice approximation.
-/
noncomputable section
namespace OrderTriple.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith Filter Topology Real NumberField
open scoped Classical BigOperators
variable {A B K X ν : Type} [Field A] [Field B] [Field K] [NumberField K] [Fintype X]
  {i : K →+* A} {S : PriceSystem i} {p : PriceAt B} {a : Arena A B}
  {L : Layout Plane X} {J : Finset Plane}

variable {M : PlaceC K → ℝ} {U : PlaceC K → X → A} {T : X → A} {n : ℕ}

def side (M : PlaceC K → ℝ) (τ : PlaceC K) := if M τ ≤ M (star τ) then τ else star τ

omit [NumberField K] in
lemma side_le {τ ρ : PlaceC K} (h : ρ = τ ∨ star ρ = τ) :
    (ρ = side M τ ∨ star ρ = side M τ) ∧ M (side M τ) ≤ M ρ := by
  rcases h with rfl|rfl <;> unfold side <;> split <;> simp_all
  linarith

omit [NumberField K] in
lemma arch_star (h : ∀ σ : A →+* ℂ, ∀ τ, σ.comp i = τ →
    (∑ x, ‖σ ((T-U τ) x)‖) ≤ exp (n*M τ))
    (σ : A →+* ℂ) (τ : PlaceC K) (he : σ.comp i = τ ∨ star (σ.comp i) = τ) :
    (∑ x, ‖σ ((T-U (side M τ)) x)‖) ≤ exp (n*M (σ.comp i)) := by
  obtain ⟨hh,h'⟩ := side_le (M:=M) he
  refine le_trans ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)))
  rcases hh with hh|hh
  · exact h σ _ hh
  have hσ := h (star σ) _ hh
  convert hσ using 1
  exact Finset.sum_congr rfl fun x _ => (norm_star (σ ((T-U (side M τ)) x))).symm

end OrderTriple.Newton
end

/-
SPDX-License-Identifier: Apache-2.0
Newton cuts at each complex embedding produce the simultaneous sequence required by the comparison theorem.
-/
noncomputable section
namespace OrderTriple.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith Filter Topology Real NumberField
open scoped Classical BigOperators
variable {A B K X ν : Type} [Field A] [Field B] [Field K] [NumberField K] [Fintype X]
  {i : K →+* A} {S : PriceSystem i} {p : PriceAt B} {a : Arena A B}
  {L : Layout Plane X} {J : Finset Plane}

variable [Finite ν] {P : X → MvPolynomial ν A} {Q : PlaceC K → X → MvPolynomial (Option ν) A}
    {w : ν → ℝ} {u : PlaceC K → ν → ℝ} {v : PlaceC K → Option ν → ℝ}
    {V : Finset (FinPlace K)} {M : PlaceC K → ℝ} {R t q ε : ℝ}
    {b n : ℕ} {D : Finset (ν →₀ ℕ)} {Ds : PlaceC K → Finset (Option ν →₀ ℕ)}
    {e : ν →₀ ℕ}

def result (S : PriceSystem i) (L : Layout Plane X) (P : X → MvPolynomial ν A)
    (Q : PlaceC K → X → MvPolynomial (Option ν) A) (w : ν → ℝ)
    (u : PlaceC K → ν → ℝ) (v : PlaceC K → Option ν → ℝ) (t q ε : ℝ)
    (M : PlaceC K → ℝ) (τ : PlaceC K) :=
  charge t q (poly S.arena S.cold L P w) (poly S.arena S.cold L (Q τ) (v τ))
    (poly S.arena S.cold L P (u τ)) (M τ) ε + ε

lemma cut_lift (core : Core S) (ht : 0 < t) (hq : 0 ≤ q) (he : 0 < ε)
    (hj : J.Nonempty) (hL : L.supp ⊆ ↑J) (hi : ∀ x, P x ∈ intPoly ν A)
    (hn : P ≠ 0) (hs : ∀ τ x, freeze (Q τ x) = P x)
    (ha : ∀ σ : A →+* ℂ, ∀ τ, σ.comp i = τ → Controlled σ (Q τ) (torus t q w (u τ) (v τ)) (M τ))
    (hb : ∀ τ x, MvPolynomial.C (b:A) * Q τ x ∈ intPoly (Option ν) A)
    (hR : ∀ τ, ∀ σ : A →+* ℂ, Controlled σ (Q τ) 0 R)
    (h : Chosen S L P w ε n e) (hd : ∀ τ, Small J (Q τ) n (Ds τ) ε) :
    Lifts S V t (fun l s => gain S L P w t l s - 2*ε)
      (result S L P Q w u v t q ε M) J ε (R+ε) b n := by
  let U (τ : PlaceC K) := error (Q τ) (Ds τ) n (poly S.arena S.cold L P w)
    (poly S.arena S.cold L (Q τ) (v τ)) ε w (v τ) e
  let r := side (result S L P Q w u v t q ε M)
  have hz (τ) : Q τ ≠ 0 := by
    intro h'
    apply hn
    ext x
    rw [← hs τ,h']
    simp
  refine ⟨_,inferInstance,L.pow n,coeff (tpow P n) e,U ∘ r,?_,h.nz,integral_coeff hi n e,
    fun l _ s => h.local_le core s,fun τ => ?_,fun τ x => error_int (hb (r τ)) x,
    arch_star (U:=U) ?_,fun σ τ => error_size (hd (r τ)) (hR (r τ) σ)⟩
  · exact (L.supp_pow n).trans hL
  · exact error_low core.cold_good hj hL (hz (r τ)) (hd (r τ)) he h.low
  · intro σ τ hτ
    exact arch_remains ht hq (hs τ) (hd τ) (ha σ τ hτ) (h.shift core (u τ))

end OrderTriple.Newton
end

/-
SPDX-License-Identifier: Apache-2.0
Geometric price comparison allowing an independent polynomial deformation at each embedding.
-/
noncomputable section
namespace OrderTriple.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith Filter Topology Real NumberField
open scoped Classical BigOperators
variable {A B K X ν : Type} [Field A] [Field B] [Field K] [NumberField K] [Fintype X]
  {i : K →+* A} {S : PriceSystem i} {p : PriceAt B} {a : Arena A B}
  {L : Layout Plane X} {J : Finset Plane}

variable [Finite ν] {P : X → MvPolynomial ν A} {Q : PlaceC K → X → MvPolynomial (Option ν) A}
    {w : ν → ℝ} {u : PlaceC K → ν → ℝ} {v : PlaceC K → Option ν → ℝ}
    {V : Finset (FinPlace K)} {M : PlaceC K → ℝ} {R t q ε : ℝ}
    {b n : ℕ} {D : Finset (ν →₀ ℕ)} {Ds : PlaceC K → Finset (Option ν →₀ ℕ)}
    {e : ν →₀ ℕ}


lemma payment_shift (V : Finset (FinPlace K)) (g : ∀ l, S.Ω l t → ℝ) (c : ℝ) :
    payment V S t (fun l s => g l s - c) = payment V S t g - mass V * c := by
  simp only [payment,Mean.sub,Mean.const,mul_sub,Finset.sum_sub_distrib,mass,Finset.sum_mul]

variable [CharZero A] [Algebra.IsAlgebraic ℚ A]
lemma pf_approx (core : Core S) (ht : 0 < t) (hq : 0 ≤ q)
    (hj : J.Nonempty) (hL : L.supp ⊆ ↑J) (hi : ∀ x, P x ∈ intPoly ν A)
    (hn : P ≠ 0) (hs : ∀ τ x, freeze (Q τ x) = P x)
    (ha : ∀ σ : A →+* ℂ, ∀ τ, σ.comp i = τ → Controlled σ (Q τ) (torus t q w (u τ) (v τ)) (M τ))
    (V : Finset (FinPlace K)) (he : 0 < ε) :
    payment V S t (gain S L P w t) - mass V * (2*ε) ≤
      t * (𝔼 τ, result S L P Q w u v t q ε M τ) := by
  rw [← payment_shift]
  obtain ⟨b,hb,hb'⟩ := clear_deformation Q
  obtain ⟨R,hR⟩ := family_control Q
  refine patch_limit (R:=R+ε) core hj ht (fun l _ => ?_) he hb ?_
  · exact ((Mean.Bdd.const _).sub (core.bdd_real L (S.arena.eval w ∘ P) l t)).sub (.const _)
  filter_upwards [small_often J P he,eventually_all.mpr (fun τ => small_often J (Q τ) he)] with n h h'
  obtain ⟨D,hD⟩ := h
  choose Ds hDs using h'
  obtain ⟨e,he'⟩ := choose_one core hj hL w hn hD
  exact cut_lift core ht hq he hj hL hi hn hs ha hb' hR he' hDs

theorem pf_deform (core : Core S) (ht : 0 < t) (hq : 0 ≤ q)
    (hj : J.Nonempty) (hL : L.supp ⊆ ↑J) (hi : ∀ x, P x ∈ intPoly ν A)
    (hn : P ≠ 0) (hs : ∀ τ x, freeze (Q τ x) = P x)
    (ha : ∀ σ : A →+* ℂ, ∀ τ, σ.comp i = τ → Controlled σ (Q τ) (torus t q w (u τ) (v τ)) (M τ))
    (V : Finset (FinPlace K)) :
    payment V S t (gain S L P w t) ≤
      𝔼 τ, (t*M τ + (poly S.arena S.cold L (Q τ) (v τ) - poly S.arena S.cold L P w) +
       q * (poly S.arena S.cold L P (u τ) - poly S.arena S.cold L P w)) := by
  have hc : Continuous (fun ε => t * (𝔼 τ, result S L P Q w u v t q ε M τ)) := by
    unfold Finset.expect result charge
    fun_prop
  have hl : Continuous (fun ε => payment V S t (gain S L P w t) - mass V * (2*ε)) := by fun_prop
  have h := le_of_tendsto_of_tendsto (hl.continuousWithinAt (x:=0) (s:=Set.Ioi 0))
      (hc.continuousWithinAt (x:=0) (s:=Set.Ioi 0))
      (eventually_mem_nhdsWithin.mono fun ε he => pf_approx core ht hq hj hL hi hn hs ha V he)
  simp only [mul_zero,sub_zero,Finset.mul_expect] at h
  refine h.trans_eq (Finset.expect_congr rfl fun τ _ => ?_)
  unfold result charge
  rw [add_zero,mul_zero,add_zero,mul_add,mul_div_cancel₀ _ ht.ne']
  ring

end OrderTriple.Newton
end

/-
SPDX-License-Identifier: Apache-2.0
Specialization on a common set of words and a comparison on the deformed tensor.
-/
noncomputable section
namespace OrderTriple.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith Filter Topology Real NumberField
open scoped Classical BigOperators
variable {A B K X ν : Type} [Field A] [Field B] [Field K] [NumberField K] [Fintype X]
  {i : K →+* A} {S : PriceSystem i} {p : PriceAt B} {a : Arena A B}
  {L : Layout Plane X} {J : Finset Plane}

variable {T : Trial A ν X} {w : ν → ℝ} {u : PlaceC K → ν → ℝ} {v : PlaceC K → Option ν → ℝ}
    {V : Finset (FinPlace K)} {M : PlaceC K → ℝ} {t q ε C : ℝ}
    {n : ℕ} {s : Finset (Fin n → X)}

abbrev Changes (T : Trial A ν X) := X → T.gears.idx → MvPolynomial (Option ν) A

abbrev changed (T : Trial A ν X) (Q : Changes T) : Fam (MvPolynomial (Option ν) A) X :=
  ⟨_, T.gears.lay, Q⟩

abbrev retape (T : Trial A ν X) (Q : Changes T) (R : Rows X) (r : ℝ)
    (s : Finset (Fin n → X)) :=
  ((Fam.view _ (T.listen R r)).tmul (changed T Q)).batch s

variable {Q : Changes T}
def Specializes (T : Trial A ν X) (Q : Changes T) :=
  ∀ x k, freeze (Q x k) = T.gears.coeff x k

lemma map_words {U V : Type} [CommSemiring U] [CommSemiring V]
    (c : U →+* V) (t : Fam V X) (f : X → t.idx → U)
    (hf : ∀ x j, c (f x j) = t.coeff x j) (W : View Plane X)
    (s : Finset (Fin n → X)) (k : Fin n → W.Space × t.idx) :
    c ((((Fam.view U W).tmul (⟨t.idx,t.lay,f⟩ : Fam U X)).batch s).total k) =
      (((Fam.view V W).tmul t).batch s).total k := by
  refine (Fam.total_batch_map (V:=W) (⟨t.idx,t.lay,f⟩ : Fam U X) c s k).symm.trans ?_
  exact congrArg (fun g => (((Fam.view V W).tmul
    (⟨t.idx,t.lay,g⟩ : Fam V X)).batch s).total k) (funext fun x => funext (hf x))

lemma Specializes.retape_eq (h : Specializes T Q) (R : Rows X) (r : ℝ)
    (s : Finset (Fin n → X)) (k : (T.batchTape R r s).idx) :
    freeze ((retape T Q R r s).total k) = (T.batchTape R r s).total k := by
  exact map_words freeze T.gears Q h (T.listen R r) s k

def Represents (T : Trial A ν X) (Q : Changes T) [Finite ν]
    (a : Arena A B) (p : PriceAt B) (v : Option ν → ℝ) (H : Body p.lab X) :=
  ((Body.view p.lab T.tap) + H).Sep ∧
    H.out.Sim p.lab.int ((changed T Q).mapCoeff (a.eval v))

lemma sim_batch {Y : Type} {p : PriceModel} {U W : Fam p.K Y} (h : U.Sim p.int W)
    {n : ℕ} (s : Finset (Fin n → Y)) : (U.batch s).Sim p.int (W.batch s) :=
  Fam.Sim.tpi (fun _ => h.comap _)

variable [Finite ν] [Nonempty X]
local instance : Costs := Cone.costs

lemma Represents.val_le (h : Specializes T Q) (hp : Good a p)
    {v : Option ν → ℝ} {H : Body p.lab X} (hr : Represents T Q a p v H)
    (R : Rows X) (r : ℝ) (hs : s.Nonempty) :
    poly a p (T.batchTape R r s).lay (retape T Q R r s).total v ≤
      n * (((Body.view p.lab T.tap + H).backed R r).ord) := by
  have hg : ((Body.view p.lab T.tap + H).backed R r).Gen
      ((Fam.view _ (T.listen R r)).tmul H.out) := by
    rw [Body.backed,add_right_comm,← Body.view_sup]
    exact (Body.view_gen ..).add H.out_gen
  have hz : (retape T Q R r s).total ≠ 0 := by
    intro hz
    apply T.batchTape_ne R r hs
    funext j
    rw [← h.retape_eq R r s j,hz]
    exact map_zero _
  have he := eval_ne (hp.inj v) hz
  have hl := Cone.Proof.val_le_of_sim (L:=p.lab)
    (sim_batch ((Fam.sim_refl (Fam.view _ (T.listen R r))).tmul hr.2) s)
  have hmap := funext (Fam.total_batch_map (V:=T.listen R r) (changed T Q) (a.eval v) s)
  rw [hmap] at hl
  refine le_trans ?_ (Costs.ord_batch_le (Body.view p.lab T.tap + H) R r hs)
  unfold poly
  rw [Costs.ord_eq (hg.batch s)]
  apply WithBot.coe_le_coe.mp
  exact (p.price.val_eq_real _ he).symm.le.trans (hl.trans (p.price.val_le_real ..))

end OrderTriple.Newton
end

/-
SPDX-License-Identifier: Apache-2.0
Portions adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676
OAI/NumberTheory/Beal/Gauss. Average over assignments before the complex supremum.
-/
noncomputable section
namespace OrderTriple.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith Filter Topology Real NumberField
open scoped Classical BigOperators
variable {A B K X ν : Type} [Field A] [Field B] [Field K] [NumberField K] [Fintype X]
  {i : K →+* A} {S : PriceSystem i} {p : PriceAt B} {a : Arena A B}
  {L : Layout Plane X} {J : Finset Plane}

variable {T : Trial A ν X} {w : ν → ℝ} {u : PlaceC K → ν → ℝ} {v : PlaceC K → Option ν → ℝ}
    {V : Finset (FinPlace K)} {M : PlaceC K → ℝ} {t q ε C : ℝ}
    {n : ℕ} {s : Finset (Fin n → X)}

open Trial
variable [Nonempty X] {Q : Changes T}

private theorem dim_card (T : Trial A ν X) [∀ j, Fintype (T.idx j)] [DecidableEq T.S] :
    (Fintype.card (s × (Fin n → ∀ j, T.idx j)) : ℝ) ≤ Real.exp (n * T.dim) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_pi, Fintype.card_fin,
    dim, Real.exp_nat_mul, Real.exp_add, mul_pow, Real.exp_sum]
  simp_rw [Nat.card_eq_fintype_card]
  have h (j) : 0 < (Fintype.card (T.idx j) : ℝ) := by positivity
  rw [Real.exp_log (by positivity)]
  simp_rw [Real.exp_log (h _)]
  have hs : Fintype.card s ≤ Fintype.card X ^ n := by
    simpa using Fintype.card_subtype_le (fun x => x ∈ s)
  exact_mod_cast Nat.mul_le_mul_right _ hs

abbrev retotal (T : Trial A ν X) (Q : Changes T) (R : Rows X) (r : ℝ)
    (s : Finset (Fin n → X)) : (T.batchTape R r s).idx → MvPolynomial (Option ν) A :=
  (retape T Q R r s).total

theorem batch_bound (R : Rows X) (r : ℝ) [Fintype (T.batchTape R r s).idx]
    (σ : A →+* ℂ) (z : Option ν → ℂ) {ε : ℝ} (hs : Typical s ε)
    (b : X → ℝ) (hb : ∀ x k,
      ‖MvPolynomial.eval₂Hom σ z (Q x k)‖ ≤ Real.exp (b x))
    (hb0 : ∀ x, 0 ≤ b x + C) :
    anorm σ z (retotal T Q R r s) ≤
      Real.exp (n * T.dim + n * (1+ε) * (𝔼 x, b x) + n*ε*C) := by
  classical
  let (j : T.S) := Fintype.ofFinite (T.idx j)
  let enc (p : s × (Fin n → ∀ j, T.idx j)) : (T.batchTape R r s).idx :=
    fun j => ((T.listen R r).encode (p.1.val j), p.2 j)
  let D := Finset.univ.image enc
  have outside (a) (_ : a ∈ Finset.univ) (ha : a ∉ D) :
      ‖MvPolynomial.eval₂Hom σ z ((retape T Q R r s).total a)‖ = 0 := by
    suffices (retape T Q R r s).total a = 0 by rw [this, map_zero, norm_zero]
    by_contra h
    obtain ⟨w,hw,he⟩ := Fam.total_batch_ne (V := T.listen R r) (changed T Q) a h
    exact ha (Finset.mem_image.mpr ⟨(⟨w,hw⟩,fun j => (a j).2),Finset.mem_univ _,
      funext fun j => Prod.ext (he j) rfl⟩)
  rw [anorm, retotal, ← Finset.sum_subset (Finset.subset_univ D) outside, add_assoc (↑n*T.dim), Real.exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right (show (D.card : ℝ) ≤ Real.exp (n*T.dim) from
    le_trans (by exact_mod_cast Finset.card_image_le) (dim_card (s := s) T))
    (Real.exp_pos _).le)
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun a ha => ?_
  obtain ⟨⟨⟨w,hw⟩,q⟩,_,rfl⟩ := Finset.mem_image.mp ha
  have e : (retape T Q R r s).total (enc (⟨w,hw⟩,q)) = ∏ j, Q (w j) (q j) :=
    Fam.total_batch_encode (changed T Q) (T.listen_sep R r) w hw q
  rw [e, map_prod, norm_prod]
  apply (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hb (w j) (q j))).trans
  rw [← Real.exp_sum, Real.exp_le_exp]
  have h := hs w hw (fun x => b x + C) hb0
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have he : (𝔼 x, (b x + C)) = (𝔼 x, b x) + C := by
    rw [Finset.expect_add_distrib,Fintype.expect_const]
  rw [Finset.expect_eq_sum_div_card,Finset.card_univ,← Nat.card_eq_fintype_card] at he
  rw [he] at h
  linarith only [h]

end OrderTriple.Newton
end

/-
SPDX-License-Identifier: Apache-2.0
Portions adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676
OAI/NumberTheory/Beal/Gauss. Comparison through concentration and passage to the limit.
-/
noncomputable section
namespace OrderTriple.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith Filter Topology Real NumberField
open scoped Classical BigOperators
variable {A B K X ν : Type} [Field A] [Field B] [Field K] [NumberField K] [Fintype X]
  {i : K →+* A} {S : PriceSystem i} {p : PriceAt B} {a : Arena A B}
  {L : Layout Plane X} {J : Finset Plane}

def Formula (S : PriceSystem i) (d : Params K ν)
    (M H : (K →+* ℂ) → ℝ) (f : Profile S ν) (c : ℝ) : Prop :=
  ∑ v ∈ d.V, v.place.weight * S.mean v d.t (fun s => c - f (S.lab s) d.w) ≤
    𝔼 σ, (d.t * M σ + (H σ - c) + d.q * (f S.cold (d.w₂ σ) - c))

variable {d : Params K ν} {M H G : (K →+* ℂ) → ℝ}
variable {f g : Profile S ν} {c b : ℝ}

theorem Formula.transfer (hs : Core S) {n : ℝ} (hn : 0 < n)
    (h : Formula S d (fun σ => n * M σ) G g b) (hg : Bounded S g) (hf : Bounded S f)
    (hfg : ∀ (p : PriceAt S.B), Good S.arena p → ∀ w,
      g p w - b ≤ n * (f p w - c)) (hG : ∀ σ, G σ - b ≤ n * (H σ - c)) : Formula S d M H f c := by
  unfold Formula at *
  apply le_of_mul_le_mul_left _ hn
  refine le_trans ?_ (h.trans ?_)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [mul_left_comm n, ← Mean.mul]
    apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
    apply Mean.mono _ (((Mean.Bdd.const _).sub (hf _ _ _)).smul n)
      ((Mean.Bdd.const _).sub (hg _ _ _))
    intro s
    change n * (c - _) ≤ b - _
    rw [← neg_sub, mul_neg, ← neg_sub (g _ _), neg_le_neg_iff]
    exact hfg _ (hs.good s) _
  · rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun σ _ => ?_
    rw [mul_add, mul_add, mul_left_comm n d.t, mul_left_comm n d.q]
    exact add_le_add (add_le_add le_rfl (hG σ))
      (mul_le_mul_of_nonneg_left (hfg _ hs.cold_good _) d.hq)

theorem formula_limit {I : Type} (l : Filter I) [l.NeBot]
    (R D : I → (K →+* ℂ) → ℝ) (F : I → Profile S ν) (C : I → ℝ)
    (hR : ∀ σ, Tendsto (fun j => R j σ) l (𝓝 (M σ)))
    (hD : ∀ σ, Tendsto (fun j => D j σ) l (𝓝 (H σ)))
    (hF : ∀ w, Tendsto (fun j => F j S.cold w) l (𝓝 (f S.cold w)))
    (hv : ∀ v, Tendsto (fun j => S.mean v d.t (fun s => F j (S.lab s) d.w)) l
      (𝓝 (S.mean v d.t (fun s => f (S.lab s) d.w))))
    (hC : Tendsto C l (𝓝 c))
    (h : ∀ᶠ j in l, Formula S d (R j) (D j) (F j) (C j)) : Formula S d M H f c := by
  simp only [Formula, Mean.sub, Mean.const, Finset.expect] at *
  refine le_of_tendsto_of_tendsto ?_ ?_ h
  · exact tendsto_finsetSum _ fun v _ => (hC.sub (hv v)).const_mul _
  · exact (tendsto_finsetSum _ fun σ _ =>
      (((hR σ).const_mul _).add ((hD σ).sub hC)).add (((hF _).sub hC).const_mul _)
      ).const_smul _

theorem formula_eps (R : ℝ → (K →+* ℂ) → ℝ)
    (hR : ∀ σ, Tendsto (fun ε => R ε σ) (𝓝[>] 0) (𝓝 (M σ)))
    (h : ∀ ε, 0 < ε → Formula S d (R ε) H f (c - ε)) : Formula S d M H f c := by
  refine formula_limit (𝓝[>] 0) R (fun _ => H) (fun _ => f) (fun ε => c - ε) hR (fun _ => tendsto_const_nhds)
    (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds) ?_ ?_
  · have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using h0.const_sub c
  · exact eventually_nhdsWithin_of_forall h

end OrderTriple.Newton
end

/-
SPDX-License-Identifier: Apache-2.0
Product formula restricted to one empirical distribution of assignments.
-/
noncomputable section
namespace OrderTriple.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith Filter Topology Real NumberField
open scoped Classical BigOperators
variable {A B K X ν : Type} [Field A] [Field B] [Field K] [NumberField K] [Fintype X]
  {i : K →+* A} {S : PriceSystem i} {p : PriceAt B} {a : Arena A B}
  {L : Layout Plane X} {J : Finset Plane}

variable {T : Trial A ν X} {w : ν → ℝ} {u : PlaceC K → ν → ℝ} {v : PlaceC K → Option ν → ℝ}
    {V : Finset (FinPlace K)} {M : PlaceC K → ℝ} {t q ε C : ℝ}
    {n : ℕ} {s : Finset (Fin n → X)}

variable {Q : PlaceC K → Changes T} {d : Params K ν}
    {H : PlaceC K → Body S.cold.lab X} [Nonempty X]

def TorArch (T : Trial A ν X) (Q : PlaceC K → Changes T) (i : K →+* A)
    (ρ : PlaceC K → Option ν → ℝ) (M : PlaceC K → ℝ) (C : ℝ) :=
  ∀ (σ : A →+* ℂ) (z : Option ν → ℂ), (∀ j, ‖z j‖ = exp (ρ (σ.comp i) j)) →
    ∃ b : X → ℝ, (∀ x k, ‖MvPolynomial.eval₂Hom σ z (Q (σ.comp i) x k)‖ ≤ exp (b x)) ∧
      (∀ x, 0 ≤ b x + C) ∧ (𝔼 x, b x) ≤ M (σ.comp i)

def radii (d : Params K ν) (v : PlaceC K → Option ν → ℝ) (τ : PlaceC K) :=
  torus d.t d.q d.w (d.w₂ τ) (v τ)

def wordFee (M : PlaceC K → ℝ) (ε C D : ℝ) (τ : PlaceC K) :=
  D + (1+ε) * M τ + ε*C

lemma TorArch.batch (R : Rows X) (r : ℝ) [Fintype (T.batchTape R r s).idx]
    (h : TorArch T Q i (radii d v) M C)
    (he : 0 < ε) (hs : Trial.Typical s ε) (σ : A →+* ℂ) (τ : PlaceC K) (hτ : σ.comp i = τ) :
    Controlled σ (retotal T (Q τ) R r s) (torus d.t d.q d.w (d.w₂ τ) (v τ))
      (n * wordFee M ε C T.dim τ) := by
  subst τ
  intro z hz
  obtain ⟨b,hb,hb',ha⟩ := h σ z hz
  refine (batch_bound R r σ z hs b hb hb').trans (Real.exp_le_exp.mpr ?_)
  unfold wordFee
  grw [ha]
  exact le_of_eq (by ring)

variable [Finite ν] [CharZero A] [Algebra.IsAlgebraic ℚ A]

lemma on_words (core : Core S) (R : Rows X) (r : ℝ) (he : 0 < ε)
    (hs : s.Nonempty) (ht : Trial.Typical s ε) (hq : ∀ τ, Specializes T (Q τ))
    (ha : TorArch T Q i (radii d v) M C) :
    Formula S d (fun τ => n * wordFee M ε C T.dim τ)
      (fun τ => poly S.arena S.cold (T.batchTape R r s).lay (retotal T (Q τ) R r s) (v τ))
      (S.polyProf (T.batchTape R r s).lay (T.batchTape R r s).total)
      (poly S.arena S.cold (T.batchTape R r s).lay (T.batchTape R r s).total d.w) := by
  let := Fintype.ofFinite (T.batchTape R r s).idx
  let J := insert 0 (T.batchTape R r s).lay.finite_supp.toFinset
  have hj : J.Nonempty := Finset.insert_nonempty ..
  have hL : (T.batchTape R r s).lay.supp ⊆ ↑J := by simp [J]
  exact pf_deform core d.ht d.hq hj hL (T.batchTape_int R r s) (T.batchTape_ne R r hs)
    (Q:=fun τ => retotal T (Q τ) R r s) (fun τ => (hq τ).retape_eq R r s)
    (ha.batch R r he ht) d.V

end OrderTriple.Newton
end

/-
SPDX-License-Identifier: Apache-2.0
The empirical comparison for a deformation, with a geometric simulation in the first state.
-/
noncomputable section
namespace OrderTriple.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith Filter Topology Real NumberField
open scoped Classical BigOperators
variable {A B K X ν : Type} [Field A] [Field B] [Field K] [NumberField K] [Fintype X]
  {i : K →+* A} {S : PriceSystem i} {p : PriceAt B} {a : Arena A B}
  {L : Layout Plane X} {J : Finset Plane}

variable {T : Trial A ν X} {w : ν → ℝ} {u : PlaceC K → ν → ℝ} {v : PlaceC K → Option ν → ℝ}
    {V : Finset (FinPlace K)} {M : PlaceC K → ℝ} {t q ε C : ℝ}
    {n : ℕ} {s : Finset (Fin n → X)}

variable {Q : PlaceC K → Changes T} {d : Params K ν}
    {H : PlaceC K → Body S.cold.lab X} [Nonempty X]

variable [Finite ν] [CharZero A] [Algebra.IsAlgebraic ℚ A]
local instance : Costs := Cone.costs

lemma empirical_stage (core : Core S) (R : Rows X) (he : 0 < ε)
    (hq : ∀ τ, Specializes T (Q τ))
    (hr : ∀ τ, Represents T (Q τ) S.arena S.cold (v τ) (H τ))
    (ha : TorArch T Q i (radii d v) M C) :
    ∀ᶠ r in atTop,
      Formula S d (wordFee M ε C T.dim)
        (fun τ => ((Body.view S.cold.lab T.tap + H τ).backed R r).ord - r * R.base)
        (T.stage S.arena R r) (T.stage S.arena R r S.cold d.w - ε) := by
  filter_upwards [Costs.concentration R (T.body_sep S.arena S.cold d.w) ε he] with r h
  obtain ⟨n,s,hn,hne,hcold,ht⟩ := h
  refine Formula.transfer core (Nat.cast_pos.mpr hn) (on_words core R r he hne ht hq ha)
    (core.bounded_poly _) (core.bounded_stage T R r) ?_ ?_
  · intro p _ w
    simp only [PriceSystem.polyProf,← T.batchTape_ord,Trial.stage]
    exact (sub_le_sub (Costs.ord_batch_le _ _ _ hne) hcold).trans_eq (by ring)
  · intro τ
    rw [← T.batchTape_ord R r S.arena S.cold d.w,Trial.stage]
    apply (sub_le_sub (Represents.val_le (hq τ) core.cold_good (hr τ) R r hne) hcold).trans
    exact le_of_eq (by ring)

theorem empirical (core : Core S) (hq : ∀ τ, Specializes T (Q τ))
    (hr : ∀ τ, Represents T (Q τ) S.arena S.cold (v τ) (H τ))
    (ha : TorArch T Q i (radii d v) M C) :
    Formula S d (fun τ => M τ + T.dim)
      (fun τ => (Body.view S.cold.lab T.tap + H τ).cost T.env)
      (T.price S.arena) (S.coldPrice T d.w) := by
  refine formula_eps (fun ε => wordFee M ε C T.dim) (fun τ => ?_) ?_
  · have h₀ : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa [wordFee,add_comm] using ((((h₀.const_add 1).mul_const (M τ)).const_add T.dim).add (h₀.mul_const C))
  intro ε he
  obtain ⟨R,hR⟩ := T.env.rows_exists
  refine formula_limit atTop _ _ (T.stage S.arena R)
    (fun r => T.stage S.arena R r S.cold d.w - ε)
    (fun _ => tendsto_const_nhds) ?_ (T.tendsto_stage _ hR.symm _)
    (fun l => core.tendsto_stage T hR.symm _ l _)
    ((T.tendsto_stage _ hR.symm _ _).sub_const ε)
    (empirical_stage core R he hq hr ha)
  intro τ
  rw [← hR]
  exact Costs.tendsto_cost R (hr τ).1

end OrderTriple.Newton
end
