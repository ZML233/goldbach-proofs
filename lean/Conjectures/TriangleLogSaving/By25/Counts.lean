import Mathlib
import Conjectures.TriangleLogSaving.By25.Primes

namespace PairScale
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
open Real
open scoped ComplexConjugate

/- Extend the polynomial sieve from By17 to all endpoint pairs, including
   those meeting a dyadic boundary. The discarded small primes are restored
   by a separate, uniform error term. -/
open Gap17 OAI.Problem337 PrimePairSieve SelbergOptimal
def wide (X y : ℕ) (A : Finset ℕ) := (Ioc 0 (2*X)).filter
  (fun q => ∀ a ∈ A, y < q-a ∧ (q-a).Prime)

set_option maxHeartbeats 1000000 in
lemma wide_sift {X y D : ℕ} {A : Finset ℕ}
    (hD : 0 < D) (hy : 2 ≤ y) (hk : 0 < A.card) (hk' : A.card ≤ 3)
    (hin : ∀ p : ℕ, p.Prime → ¬p ∣ D → Set.InjOn (fun a : ℕ => (a:ZMod p)) A) :
    ((wide X y A).card:ℝ) * (Real.log ((y:ℝ)+1))^A.card ≤
      2*((2*X+1:ℕ):ℝ) * (V 6 * V D)^3 + (y:ℝ)^72 * (Real.log ((y:ℝ)+1))^A.card := by
  let S := active y D
  let P := ∏ p ∈ S, p
  have hpf : P.primeFactors = S := Nat.primeFactors_prod (fun p h => (active_sub hD h).1)
  have hsq : Squarefree P := by
    have h := Nat.squarefree_prod_primeFactors P
    rw [hpf] at h
    exact h
  have hmem (p) (hp : Nat.Prime p) (hd : p ∣ P) : p ∈ S :=
    hpf ▸ Nat.mem_primeFactors.mpr ⟨hp,hd,hsq.ne_zero⟩
  have hν (p) (h : p ∈ S) : dens A p = (A.card:ℝ)/p :=
    dens_prime (active_sub hD h).1 A (hin p (active_sub hD h).1 (active_sub hD h).2.2.2)
  have hpos (p : ℕ) (hp : p.Prime) (hd : p ∣ P) : 0 < dens A p := by
    rw [hν p (hmem p hp hd)]
    exact div_pos (by exact_mod_cast hk) (by exact_mod_cast hp.pos)
  have hlt (p : ℕ) (hp : p.Prime) (hd : p ∣ P) : dens A p < 1 := by
    rw [hν p (hmem p hp hd)]
    exact (div_lt_one (by exact_mod_cast hp.pos : (0:ℝ) < p)).mpr
      (by exact_mod_cast hk'.trans_lt (active_sub hD (hmem p hp hd)).2.2.1)
  let U := 2*X+1
  let s := imageSieve (range U) (poly A) P hsq (dens A) (dens_mul A) hpos hlt
  have hS : s.prodPrimes.primeFactors = S := hpf
  have hh : ((wide X y A).card:ℝ) ≤ s.siftedSum := by
    unfold s
    rw [imageSieve_siftedSum]
    apply Nat.cast_le.mpr
    apply card_le_card
    intro q h
    obtain ⟨hq,hq'⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hq).2),?_⟩
    by_contra hm
    obtain ⟨p,hp,hpd,hm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hm
    have hpy := (active_sub hD (hmem p hp hpd)).2.1
    rw [poly,Int.natAbs_prod] at hm
    obtain ⟨a,ha,hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hm
    have hqa := hq' a ha
    rw [← Int.natCast_sub (show a ≤ q by omega),Int.natAbs_natCast] at hd
    exact (not_le_of_gt hqa.1) (((Nat.prime_dvd_prime_iff_eq hp hqa.2).mp hd).symm.le.trans
      hpy)
  have hz : 1 ≤ y^12 := Nat.one_le_pow _ y (by omega)
  have herr : s.siftedSum ≤ (U:ℝ)/normalizer s (y^12) + (y:ℝ)^72 := by
    have hb : s.totalMass = (U:ℝ) := by
      change ((range U).card:ℝ) = _
      rw [card_range]
    rw [← hb,show (y:ℝ)^72 = ((y^12:ℕ):ℝ)^6 by rw [Nat.cast_pow,← pow_mul]]
    apply sieve_error s hz
    · intro d hd
      rw [BoundingSieve.rem,hb]
      unfold s
      rw [imageSieve_multSum]
      exact poly_rem A (Nat.pos_of_mem_divisors hd).ne' U
    · intro d hd
      have hn := s.nu_pos_of_dvd_prodPrimes (Nat.dvd_of_mem_divisors hd)
      change 0 < dens A d at hn
      change (dens A d)⁻¹ ≤ _
      rw [dens_val] at hn ⊢
      have hc : 1 ≤ Nat.card (roots A d) := by
        by_contra! h
        simp [show Nat.card (roots A d) = 0 by omega] at hn
      rw [inv_div]
      exact div_le_self (by positivity) (by exact_mod_cast hc)
  have hret : (Real.log ((y:ℝ)+1))^A.card ≤ 2*normalizer s (y^12) * (V 6 * V D)^3 := by
    refine (active_mass hD hk').trans (mul_le_mul_of_nonneg_right ?_
      (pow_nonneg (mul_nonneg (Vpos _).le (Vpos _).le) _))
    have hm : ∀ p ∈ s.prodPrimes.primeFactors, s.nu p ≤ 3/(p:ℝ) := by
      intro p hp
      change dens A p ≤ _
      rw [hν p (hS ▸ hp)]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hk') (by positivity)
    refine le_trans ?_ (sieve_norm s hy (by rw [hS]; exact sdiff_subset) hm)
    rw [hS]
    exact le_of_eq (prod_congr rfl (fun p h => by change _ = (1-dens A p)⁻¹; rw [hν p h]))
  have hn := normalizer_pos s hz
  refine (mul_le_mul_of_nonneg_right (hh.trans herr)
    (pow_nonneg (Real.log_nonneg (by simp)) _)).trans ?_
  rw [add_mul]
  apply add_le_add_left
  refine (mul_le_mul_of_nonneg_left hret (by positivity : 0 ≤ (U:ℝ)/normalizer s (y^12))).trans_eq ?_
  dsimp only [U]
  field_simp

open Gap17
def ends (X h : ℕ) := (Ioc 0 (2*X)).filter fun q => q.Prime ∧ (q-h).Prime
set_option maxHeartbeats 1000000 in
lemma wide_window : ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, 0 < h →
    ((ends X h).card:ℝ) * (lg X)^2 ≤ (K+1)*X*(V h)^9 := by
  have ha := ((Real.tendsto_exp_div_pow_atTop 6).comp log_grows).eventually_ge_atTop 1
  filter_upwards [ha,log_grows.eventually_ge_atTop 1,
    log_grows.eventually_ge_atTop (144*Real.log 2),eventually_gt_atTop 1] with X h6 hL hc hX
  let L := Real.log X
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hXr : (1:ℝ) < X := by exact_mod_cast hX
  change 1 ≤ Real.exp (Real.log X)/L^6 at h6
  rw [Real.exp_log (by positivity),le_div_iff₀ (by positivity),one_mul] at h6
  let y := ⌊Real.exp (L/144)⌋₊
  have hy : 2 ≤ y := by
    apply Nat.le_floor
    push_cast
    exact (Real.log_le_iff_le_exp (by norm_num)).mp (by unfold L; linarith only [hc])
  have hy' : (y:ℝ)^144 ≤ X := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg y) (Nat.floor_le (Real.exp_pos _).le) _).trans ?_
    rw [← Real.exp_nat_mul,show (144:ℕ)*(L/144) = L by norm_num;ring]
    exact (Real.exp_log (by positivity : 0 < (X:ℝ))).le
  let u := Real.log ((y:ℝ)+1)
  have ht : L/144 ≤ u := by
    rw [← Real.exp_le_exp]
    unfold u
    rw [Real.exp_log (by positivity)]
    exact (Nat.lt_floor_add_one _).le
  have hu : 0 < u := (by positivity : 0 < L/144).trans_le ht
  have hr : L/u ≤ 144 := (div_le_iff₀ hu).mpr (by linarith)
  intro D hD
  let A : Finset ℕ := {0,D}
  have hA : A.card = 2 := by simp [A,hD.ne]
  have hk : 0 < A.card := by omega
  have hk' : A.card ≤ 3 := by omega
  have hin (p : ℕ) (_ : p.Prime) (hn : ¬ p ∣ D) :
      Set.InjOn (fun x : ℕ => (x:ZMod p)) (A : Set ℕ) := by
    have he : (D:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff D p).mp hn
    intro x hx y hy
    simp only [A,mem_coe,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp [he,Ne.symm he]
  have hrk := (pow_le_pow_left₀ (by positivity) hr A.card).trans
    (pow_le_pow_right₀ (by norm_num) hk')
  have he : (y:ℝ)^72 * L^A.card ≤ X := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hk') (by positivity : 0 ≤ (y:ℝ)^72)).trans ?_
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,← pow_mul,← pow_mul, sq (X:ℝ)]
    exact mul_le_mul hy' h6 (by positivity) (by positivity)
  have he' : 1 ≤ (V D)^3 := one_le_pow₀ (Vge D)
  have hux : ((2*X+1:ℕ):ℝ) ≤ 3*X := by push_cast; linarith
  have hm := mul_le_mul_of_nonneg_right (wide_sift (X:=X) hD hy hk hk' hin)
    (pow_nonneg (div_nonneg hL0.le hu.le) A.card)
  change ((wide X y A).card:ℝ)*u^A.card*(L/u)^A.card ≤
    (2*((2*X+1:ℕ):ℝ)*(V 6 * V D)^3+(y:ℝ)^72*u^A.card)*(L/u)^A.card at hm
  rw [add_mul,mul_assoc _ (u^_),mul_assoc _ (u^_),← mul_pow, mul_div_cancel₀ _ hu.ne'] at hm
  have hc' : ((wide X y A).card:ℝ)*L^A.card ≤ K*X*(V D)^3 := by
    refine hm.trans ?_
    have hprod := pow_nonneg (mul_nonneg (Vpos 6).le (Vpos D).le) 3
    calc
      _ ≤ 2*(3*X)*(V 6 * V D)^3*144^3+(X:ℝ)*(V D)^3 := by
        apply add_le_add _ (he.trans (le_mul_of_one_le_right (by positivity) he'))
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hux (by norm_num)) hprod) hrk (by positivity)
          (mul_nonneg (by positivity) hprod)
      _ = _ := by unfold K; ring
  have hincl : ends X D ⊆ wide X y A ∪ Ioc D (D+y) := by
    intro q hq
    obtain ⟨hm,hq,hp⟩ := mem_filter.mp hq
    have := hp.pos
    by_cases hh : y < q-D
    · refine mem_union_left _ (mem_filter.mpr ⟨hm,?_⟩)
      simp only [A,mem_insert,mem_singleton]
      rintro a (rfl | rfl)
      · simpa using (show y < q ∧ q.Prime from ⟨by omega,hq⟩)
      · exact ⟨hh,hp⟩
    · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega,by omega⟩)
  have hb := (card_le_card hincl).trans (card_union_le _ _)
  rw [Nat.card_Ioc,Nat.add_sub_cancel_left] at hb
  have hyL : (y:ℝ)*L^2 ≤ X := by
    rw [hA] at he
    exact (mul_le_mul_of_nonneg_right (le_self_pow₀ (by exact_mod_cast (show 1 ≤ y by omega))
      (by decide : 72 ≠ 0)) (sq_nonneg L)).trans he
  have hs := pow_le_pow_right₀ (Vge D) (by decide : 3 ≤ 9)
  rw [hA] at hc'
  change _ * L^2 ≤ _
  refine (mul_le_mul_of_nonneg_right (show ((ends X D).card:ℝ) ≤
    (wide X y A).card + (y:ℝ) by exact_mod_cast hb) (sq_nonneg L)).trans ?_
  rw [add_mul]
  exact (add_le_add hc' hyL).trans (by
    have hk := Kpos
    linarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ K*X by positivity),
      mul_le_mul_of_nonneg_left (he'.trans hs) (Nat.cast_nonneg (α:=ℝ) X)])

open Gap17
abbrev Point := ℕ × ℕ
def universeX (X : ℕ) := edges (pool X)
def distP (p : Point) := ((p.2-p.1:ℕ):ℝ)
def pack (X : ℕ) (S : Finset Point) := (S.card:ℝ)/scale X
def boundC := 4*(K+1)*M

lemma bound_pos : 0 < boundC := by
  have := Kpos
  have := Mpos
  unfold boundC
  positivity

lemma universe_def {X : ℕ} {p : Point} :
    p ∈ universeX X ↔ p.1 ∈ pool X ∧ p.2 ∈ pool X ∧ p.1 < p.2 := by
  simp [universeX,edges,and_assoc]

lemma prime_def {X : ℕ} {p : Point} (h : p ∈ universeX X) :
    p.1.Prime ∧ p.2.Prime ∧ p.1 < p.2 :=
  ⟨(Nat.mem_primesLE.mp (universe_def.mp h).1).2,
    (Nat.mem_primesLE.mp (universe_def.mp h).2.1).2,(universe_def.mp h).2.2⟩

lemma distP_eq {X : ℕ} {p : Point} (h : p ∈ universeX X) :
    distP p = (p.2:ℝ)-p.1 := Nat.cast_sub (prime_def h).2.2.le

lemma distP_pos {X : ℕ} {p : Point} (h : p ∈ universeX X) :
    0 < distP p := by rw [distP_eq h]; exact sub_pos.mpr (Nat.cast_lt.mpr (prime_def h).2.2)

set_option maxHeartbeats 1000000 in
lemma sieve_box : ∀ᶠ Y in atTop, ∀ (X : ℕ) (S : Finset Point), S ⊆ universeX X →
    ∀ H : ℝ, 0 ≤ H → (∀ p ∈ S, p.2 ≤ 2*Y ∧ distP p ≤ H) →
    (S.card:ℝ) * lg Y ^2 ≤ (K+1)*Y*H*M := by
  filter_upwards [wide_window] with Y hy X S hs H hh hp
  let I := Ioc 0 ⌊H⌋₊
  have hc : S.card ≤ (I.sigma (ends Y)).card := by
    refine card_le_card_of_injOn (fun p => ⟨p.2-p.1,p.2⟩) ?_ ?_
    · intro p hv
      obtain ⟨h₁,h₂,h₃⟩ := prime_def (hs hv)
      obtain ⟨h₄,h₅⟩ := hp p hv
      apply mem_sigma.mpr
      exact ⟨mem_Ioc.mpr ⟨Nat.sub_pos_of_lt h₃,Nat.le_floor h₅⟩,
        mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₂.pos,h₄⟩,h₂,
          by dsimp; rw [Nat.sub_sub_self h₃.le]; exact h₁⟩⟩
    · intro p hp q hq he
      have h₁ := (prime_def (hs hp)).2.2
      have h₂ := (prime_def (hs hq)).2.2
      have h₃ : p.2-p.1 = q.2-q.1 := congrArg Sigma.fst he
      have h₄ : p.2 = q.2 := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) he
      exact Prod.ext (by omega) h₄
  rw [card_sigma] at hc
  have hk := Kpos
  have hm := Mpos
  have hl := (W_mean ⌊H⌋₊).trans (mul_le_mul_of_nonneg_right (Nat.floor_le hh) hm.le)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (sq_nonneg (lg Y))).trans ?_
  rw [Nat.cast_sum,sum_mul]
  refine (sum_le_sum (fun i hi => hy i (mem_Ioc.mp hi).1)).trans ?_
  rw [← mul_sum,mul_assoc ((K+1)*Y)]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

set_option maxHeartbeats 1000000 in
lemma box (a : ℝ) (ha : 0 < a) :
    ∀ᶠ X in atTop, ∀ (S : Finset Point), S ⊆ universeX X →
    ∀ t : ℝ, 0 ≤ t → (∀ p ∈ S, (p.2:ℝ) ≤ a*X ∧ distP p ≤ t*lg X) →
    pack X S ≤ boundC*a*t := by
  have hm := (zoom_scale ha).div (log_ratio ha (zoom_lim ha)) one_ne_zero
  rw [div_one] at hm
  filter_upwards [eventually_gt_atTop 1,(zoom_top ha).eventually_gt_atTop 1,
    (zoom_top ha).eventually sieve_box,hm.eventually (ge_mem_nhds (by linarith : a < 4*a))]
    with X hx hy hb hr S hs t ht hp
  have hl := lg_pos hx
  have hk := Kpos
  have hv := Mpos
  have hL := lg_pos hy
  have hu := scale_pos hx
  have hn := hb X S hs (t*lg X) (by positivity) fun p h =>
    ⟨(Nat.le_floor (hp p h).1).trans (Nat.le_mul_of_pos_left _ (by decide)),(hp p h).2⟩
  rw [pack]
  refine (div_le_div_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr hn) hu.le).trans ?_
  refine le_trans (b := (K+1)*M*t * (scale (zoom a X)/scale X / (lg (zoom a X)/lg X))) ?_ ?_
  · simp only [scale]; apply le_of_eq; field_simp
  · unfold boundC
    exact (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (K+1)*M*t)).trans_eq (by ring)

def primes (X : ℕ) := (Ioc X (2*X)).filter Nat.Prime
def close (X : ℕ) (t : ℝ) := (edges (primes X)).filter fun p => distP p ≤ t*lg X
def Dyadic := ∀ t : ℝ, 0 < t → Tendsto (fun X => pack X (close X t)) atTop (𝓝 t)

lemma close_def {X : ℕ} {p : Point} {t : ℝ} :
    p ∈ close X t ↔ p.1.Prime ∧ p.2.Prime ∧ p.1 < p.2 ∧ X < p.1 ∧
      p.2 ≤ 2*X ∧ distP p ≤ t*lg X := by
  simp only [close,edges,primes,mem_filter,mem_product,mem_Ioc]
  grind

lemma pack_mono {X : ℕ} (hx : 1 < X) {S T : Finset Point} (hst : S ⊆ T) :
    pack X S ≤ pack X T :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hst)) (scale_pos hx).le

lemma zoom_log {a : ℝ} (ha : 0 < a) :
    Tendsto (fun X => lg (zoom a X)/lg X) atTop (𝓝 1) :=
  log_ratio ha (zoom_lim ha)

set_option maxHeartbeats 1000000 in
lemma moving_cut {F : ℕ → ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : ∀ x, 0 < x → Tendsto (fun n => F n x) atTop (𝓝 x))
    (hm : ∀ᶠ n in atTop, Monotone (F n)) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun n => F n (s n)) atTop (𝓝 t) := by
  rw [tendsto_order]
  constructor
  · intro y hy
    obtain ⟨x,hx,hx'⟩ := exists_between (max_lt ht hy)
    filter_upwards [hm,hs.eventually (le_mem_nhds hx'),
      (hf x (max_lt_iff.mp hx).1).eventually (lt_mem_nhds (max_lt_iff.mp hx).2)]
      with n hn hn' hn''
    exact hn''.trans_le (hn hn')
  · intro y hy
    obtain ⟨x,hx,hx'⟩ := exists_between hy
    filter_upwards [hm,hs.eventually (ge_mem_nhds hx),
      (hf x (ht.trans hx)).eventually (gt_mem_nhds hx')] with n hn hn' hn''
    exact (hn hn').trans_lt hn''

def resized (X : ℕ) (a t : ℝ) := close (zoom a X) (t/(lg (zoom a X)/lg X))

set_option maxHeartbeats 1000000 in
lemma resized_limit (h : Dyadic) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Tendsto (fun X => pack X (resized X a t)) atTop (𝓝 (t*a)) := by
  have hs := (tendsto_const_nhds (x:=t)).div (zoom_log ha) one_ne_zero
  rw [div_one] at hs
  have hh := moving_cut (F:=fun X y => pack (zoom a X) (close (zoom a X) y)) ht
    (fun x hx => (h x hx).comp (zoom_top ha)) (by
      filter_upwards [(zoom_top ha).eventually_gt_atTop 1] with X hx
      intro x y hxy
      refine pack_mono hx (fun p hp => close_def.mpr ?_)
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := close_def.mp hp
      exact ⟨h₁,h₂,h₃,h₄,h₅,h₆.trans (mul_le_mul_of_nonneg_right hxy (lg_pos hx).le)⟩) hs
  apply (hh.mul (zoom_scale ha)).congr'
  filter_upwards [(zoom_top ha).eventually_gt_atTop 1] with X hx
  dsimp only [resized,pack,Pi.div_apply]
  rw [← mul_div_assoc,div_mul_cancel₀ _ (scale_pos hx).ne']

def bunch (X : ℕ) (t : ℝ) := (universeX X).filter fun p => distP p ≤ t*lg X
def initial (X : ℕ) (t a : ℝ) := (bunch X t).filter fun p => p.1 ≤ zoom a X
def shell (X : ℕ) (a t : ℝ) := (bunch X t).filter fun p =>
  zoom a X < p.1 ∧ p.1 ≤ zoom (2*a) X

lemma shell_def {X : ℕ} {a t : ℝ} {p : Point} :
    p ∈ shell X a t ↔ p ∈ universeX X ∧ distP p ≤ t*lg X ∧
      zoom a X < p.1 ∧ p.1 ≤ zoom (2*a) X := by simp [shell,bunch,and_assoc]

lemma zoom_twice {a : ℝ} (ha : 0 < a) (X : ℕ) :
    2*zoom a X ≤ zoom (2*a) X ∧ zoom (2*a) X ≤ 2*zoom a X + 1 := by
  constructor
  · apply Nat.le_floor
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
  · apply Nat.lt_succ_iff.mp
    rw [zoom,Nat.floor_lt (by positivity)]
    push_cast
    unfold zoom
    linarith [Nat.lt_floor_add_one (a*X)]

set_option maxHeartbeats 1000000 in
lemma shell_gap {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ∀ᶠ X in atTop, resized X a t ⊆ shell X a t ∧
    ((shell X a t).card:ℝ) ≤ (resized X a t).card + (t*lg X+2)^2 := by
  filter_upwards [eventually_gt_atTop 1,(zoom_top ha).eventually_gt_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*a)] with X hx hn hX
  let N := zoom a X
  have he : t/(lg (zoom a X)/lg X) * lg (zoom a X) = t*lg X := by
    field_simp [(lg_pos hn).ne',(lg_pos hx).ne']
  obtain ⟨h₁,h₂⟩ := zoom_twice ha X
  have hl : 2*zoom a X ≤ X*X := by
    refine h₁.trans ?_
    exact_mod_cast (Nat.floor_le (show 0 ≤ 2*a*X by positivity)).trans
      (mul_le_mul_of_nonneg_right hX (Nat.cast_nonneg X))
  have hsub : resized X a t ⊆ shell X a t := by
    intro p hp
    obtain ⟨hp,hq,hpq,hp',hq',hd⟩ := close_def.mp hp
    rw [he] at hd
    exact shell_def.mpr ⟨universe_def.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,hp⟩,
      Nat.mem_primesLE.mpr ⟨by omega,hq⟩,hpq⟩,hd,hp',by omega⟩
  refine ⟨hsub,?_⟩
  let I := range (⌊t*lg X⌋₊+2)
  let S := shell X a t \ resized X a t
  have hcard : S.card ≤ (I ×ˢ I).card := by
    refine card_le_card_of_injOn (fun p => (p.2-p.1,p.2-2*N)) ?_ ?_
    · intro p hp
      obtain ⟨hs,hn⟩ := mem_sdiff.mp hp
      obtain ⟨hs,hd,hp',hq⟩ := shell_def.mp hs
      have hh : p.2-p.1 ≤ ⌊t*lg X⌋₊ := Nat.le_floor hd
      apply mem_product.mpr
      simp only [I,N,mem_range]
      omega
    · have hm : ∀ p ∈ S, p.1 < p.2 ∧ 2*N < p.2 := by
        intro p hp
        obtain ⟨hs,hn⟩ := mem_sdiff.mp hp
        obtain ⟨hs,hd,hp',_⟩ := shell_def.mp hs
        obtain ⟨hpr,hqr,hpq⟩ := prime_def hs
        exact ⟨hpq,lt_of_not_ge fun hq => hn (close_def.mpr
          ⟨hpr,hqr,hpq,hp',hq,by rw [he]; exact hd⟩)⟩
      intro p hp q hq e
      obtain ⟨_,_⟩ := hm p hp
      obtain ⟨_,_⟩ := hm q hq
      simp only [Prod.mk.injEq] at e
      exact Prod.ext (by omega) (by omega)
  rw [card_product,show I.card = ⌊t*lg X⌋₊+2 from card_range _,← sq] at hcard
  have hb : (S.card:ℝ) ≤ (t*lg X+2)^2 := by
    have := lg_pos hx
    refine (Nat.cast_le.mpr hcard).trans ?_
    push_cast
    gcongr
    exact Nat.floor_le (by positivity)
  have hc : (S.card:ℝ) + (resized X a t).card = (shell X a t).card := by
    exact_mod_cast card_sdiff_add_card_eq_card hsub
  linarith

set_option maxHeartbeats 1000000 in
lemma shell_error {t : ℝ} (ht : 0 < t) :
    Tendsto (fun X => (t*lg X+2)^2 / scale X) atTop (𝓝 0) := by
  have hz := ((tendsto_exp_div_pow_atTop 3).comp lg_top).inv_tendsto_atTop.const_mul ((t+2)^2)
  rw [mul_zero] at hz
  refine squeeze_zero' ?_ ?_ hz
  · filter_upwards [scale_top.eventually_gt_atTop 0] with X h
    exact div_nonneg (sq_nonneg _) h.le
  filter_upwards [eventually_gt_atTop 1,lg_top.eventually_ge_atTop 1] with X hx hh
  have hl := lg_pos hx
  change _ ≤ (t+2)^2 * (exp (log X)/lg X^3)⁻¹
  rw [exp_log (by positivity),inv_div]
  refine le_trans (b:=((t+2)*lg X)^2/scale X) ?_ ?_
  · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _)
      (scale_pos hx).le
  · unfold scale; apply le_of_eq; field_simp

lemma shell_match {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Tendsto (fun X => dist (pack X (shell X a t)) (pack X (resized X a t))) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (shell_error ht)
  filter_upwards [eventually_gt_atTop 1,shell_gap ha ht] with X hx hn
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (pack_mono hx hn.1)),pack,pack,← sub_div]
  exact div_le_div_of_nonneg_right (by linarith [hn.2]) (scale_pos hx).le

lemma shell_limit (h : Dyadic) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Tendsto (fun X => pack X (shell X a t)) atTop (𝓝 (t*a)) := by
  exact (resized_limit h ha ht).congr_dist (by
    simpa only [dist_comm] using shell_match ha ht)

lemma initial_split (X : ℕ) (t : ℝ) {a : ℝ} (ha : 0 < a) :
    pack X (initial X t (2*a)) - pack X (initial X t a) = pack X (shell X a t) := by
  have hi := (zoom_twice ha X).1
  have he : initial X t (2*a) = shell X a t ∪ initial X t a := by
    ext p
    simp only [initial,shell,mem_filter,mem_union]
    grind
  have hd : Disjoint (shell X a t) (initial X t a) :=
    disjoint_left.mpr fun p hp hp' =>
      ((mem_filter.mp hp).2.1).not_ge (mem_filter.mp hp').2
  unfold pack
  rw [he,card_union_of_disjoint hd,Nat.cast_add,add_div,add_sub_cancel_right]

set_option maxHeartbeats 1000000 in
lemma initial_small {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ∀ᶠ X in atTop, 0 ≤ pack X (initial X t a) ∧
      pack X (initial X t a) ≤ boundC*(2*a)*t := by
  filter_upwards [box (2*a) (by positivity),eventually_gt_atTop 1,
    scale_top.eventually_ge_atTop (t/a)] with X hb hx hs
  have hl := lg_pos hx
  have hm : t*lg X ≤ a*X := by
    rw [scale,div_le_div_iff₀ ha hl] at hs
    simpa only [mul_comm] using hs
  refine ⟨div_nonneg (Nat.cast_nonneg _) (scale_pos hx).le,hb _
    (fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).1) _ ht.le ?_⟩
  intro p hp
  obtain ⟨hp,ha'⟩ := mem_filter.mp hp
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  refine ⟨?_,hd⟩
  have hp' : (p.1:ℝ) ≤ a*X := (Nat.cast_le.mpr ha').trans (Nat.floor_le (by positivity))
  rw [distP_eq hp] at hd
  linarith

set_option maxHeartbeats 1000000 in
lemma initial_limit (h : Dyadic) {t a : ℝ} (ht : 0 < t) (ha : 0 < a) :
    Tendsto (fun X => pack X (initial X t a)) atTop (𝓝 (t*a)) := by
  have aux (k : ℕ) :
      Tendsto (fun X => pack X (initial X t a) - pack X (initial X t (a/2^k))) atTop
        (𝓝 (t*a - t*(a/2^k))) := by
    induction k with
    | zero => simpa using (tendsto_const_nhds (x:=(0:ℝ)) (f:=(atTop : Filter ℕ)))
    | succ k ih =>
      have hp : 0 < a/2^(k+1) := by positivity
      have he : a/2^k = 2*(a/2^(k+1)) := by rw [pow_succ]; ring
      have hh := ih.add (shell_limit h hp ht)
      rw [he,show t*a - t*(2*(a/2^(k+1))) + t*(a/2^(k+1)) = t*a-t*(a/2^(k+1)) by ring] at hh
      exact hh.congr fun X => by rw [← initial_split X t hp]; ring
  have hz := tendsto_const_nhds (x:=a) |>.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ)<2))
  apply via_approx
  intro ε he
  have h₁ := hz.const_mul t
  have h₂ := ((hz.const_mul 2).const_mul boundC).mul_const t
  simp only [mul_zero,zero_mul] at h₁ h₂
  obtain ⟨k,hk,hk'⟩ := ((h₁.eventually (ge_mem_nhds he)).and
    (h₂.eventually (ge_mem_nhds he))).exists
  refine ⟨_,_,aux k,?_,?_⟩
  · rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos (by positivity)]
    exact hk
  filter_upwards [initial_small (by positivity : 0<a/2^k) ht] with X hn
  rw [sub_sub_cancel,abs_of_nonneg hn.1]
  exact hn.2.trans hk'

def base (X : ℕ) (p : Point) := loc X p.1
def wt (X : ℕ) (p : Point) := exp (-base X p) * (scale X)⁻¹
def OrdGap := ∀ t : ℝ, 0 < t → Cumul (fun X => bunch X t) base wt t

set_option maxHeartbeats 1000000 in
lemma bunch_stock {X : ℕ} (hx : 0 < X) (t x y : ℝ) (hxy : x < y) :
    stock (bunch X t) (base X) (fun _ => (scale X)⁻¹) x y =
      pack X (initial X t (exp y)) - pack X (initial X t (exp x)) := by
  let S := slab (bunch X t) (base X) x y
  have hm (p) (hp : p ∈ bunch X t) (r) : base X p ≤ r ↔ p.1 ≤ zoom (exp r) X :=
    loc_le_zoom hx (prime_def (mem_filter.mp hp).1).1.pos r
  have he : initial X t (exp y) = S ∪ initial X t (exp x) := by
    ext p
    simp only [initial,S,slab,mem_filter,mem_union]
    by_cases hp : p ∈ bunch X t
    · rw [← hm p hp x,← hm p hp y]; grind
    · simp [hp]
  have hd : Disjoint S (initial X t (exp x)) := by
    refine disjoint_left.mpr fun p hp hp' => (mem_filter.mp hp).2.1.not_ge ?_
    exact (hm p (mem_filter.mp hp).1 x).mpr (mem_filter.mp hp').2
  rw [stock,sum_const,nsmul_eq_mul,← div_eq_mul_inv,pack,pack,he,card_union_of_disjoint hd,
    Nat.cast_add,add_div,add_sub_cancel_right]

lemma wt_pos {X : ℕ} (hx : 1 < X) (p : Point) : 0 < wt X p :=
  mul_pos (exp_pos _) (inv_pos.mpr (scale_pos hx))

set_option maxHeartbeats 1000000 in
lemma dyadic_ord : Dyadic ↔ OrdGap := by
  constructor
  · intro h t ht
    refine log_cumul (w:=fun X _ => (scale X)⁻¹) ht.le ?_ ?_
    · filter_upwards [scale_top.eventually_gt_atTop 0] with X hx i _
      exact inv_nonneg.mpr hx.le
    intro x y hxy
    rw [mul_sub]
    exact ((initial_limit h ht (exp_pos y)).sub (initial_limit h ht (exp_pos x))).congr'
      ((eventually_gt_atTop 0).mono fun X hx => (bunch_stock hx t x y hxy).symm)
  intro h t ht
  have hh := (h t ht).weak (by
    filter_upwards [eventually_gt_atTop 1] with X hx i _
    exact (wt_pos hx i).le) ht.le continuous_exp bpos
  rw [integral_exp,b,exp_log (by norm_num : (0:ℝ)<2),exp_zero,smul_eq_mul,
    show t*((2:ℝ)-1) = t by ring] at hh
  have hs : Tendsto (fun X => pack X (shell X 1 t)) atTop (𝓝 t) := by
    apply hh.congr'
    filter_upwards [eventually_gt_atTop 0] with X hx
    have hu := bunch_stock hx t 0 (log 2) bpos
    rw [exp_zero,exp_log (by norm_num : (0:ℝ)<2)] at hu
    rw [← initial_split _ _ one_pos,mul_one,← hu,loadF,stock]
    exact sum_congr rfl fun i _ => by
      rw [smul_eq_mul,wt,exp_neg]; field_simp
  apply (hs.congr_dist (shell_match one_pos ht)).congr'
  filter_upwards [eventually_gt_atTop 1] with X hx
  simp only [resized,zoom,one_mul,Nat.floor_natCast,div_self (lg_pos hx).ne',div_one]

def inside (d : ℕ → Point → ℝ) (X : ℕ) (t : ℝ) :=
  (universeX X).filter fun p => d X p ≤ t*lg X
def Flow (d w : ℕ → Point → ℝ) :=
  ∀ t : ℝ, 0 < t → Cumul (fun X => inside d X t) base w t

set_option maxHeartbeats 1000000 in
lemma shear {d w D W : ℕ → Point → ℝ} {f : ℝ → ℝ}
    (hf : ∀ x y, x < y → ∃ l r, r-l = y-x ∧ ∀ z ∈ Set.Ioc x y, l ≤ f z ∧ f z ≤ r)
    (hw : ∀ᶠ X in atTop, ∀ p, 0 ≤ w X p)
    (hd : ∀ X p, D X p = exp (f (base X p)) * d X p)
    (hW : ∀ X p, W X p = exp (f (base X p)) * w X p) (h : Flow d w) : Flow D W := by
  intro t ht
  refine mesh_flat (f:=fun X => stock (inside D X t) (base X) (W X)) ht.le
    (fun _ => slab_join _ _ _) ?_
  intro x y hxy
  obtain ⟨l,r,he,hf⟩ := hf x y hxy
  refine ⟨_,_,_,_,(h (t*exp (-r)) (by positivity) x y hxy).const_mul (exp l),
    (h (t*exp (-l)) (by positivity) x y hxy).const_mul (exp r),?_,?_,?_⟩
  · rw [show -(y-x)=l + -r by linarith,exp_add]
    exact le_of_eq (by ring)
  · rw [show exp (y-x) = exp r * exp (-l) by rw [← exp_add,← he,sub_eq_add_neg]]
    exact le_of_eq (by ring)
  filter_upwards [hw,lg_top.eventually_gt_atTop 0] with X hn hx
  have eq (z : ℝ) (p : Point) :
      d X p ≤ t * exp (-z) * lg X ↔ exp z * d X p ≤ t*lg X := by
    rw [exp_neg,show t*(exp z)⁻¹*lg X=(t*lg X)/(exp z) by ring,
      le_div_iff₀ (exp_pos _),mul_comm (d X p)]
  have hnn (p) : 0 ≤ W X p := (hW X p).symm ▸ mul_nonneg (exp_pos _).le (hn p)
  unfold stock
  rw [mul_sum,mul_sum]
  constructor
  · have hsub : slab (inside d X (t*exp (-r))) (base X) x y ⊆
        slab (inside D X t) (base X) x y := by
      intro p hp
      obtain ⟨hp,hv⟩ := mem_filter.mp hp
      obtain ⟨hp,hp'⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hp,?_⟩,hv⟩
      rw [hd,← eq]
      exact hp'.trans (by
        have := (hf _ hv).2
        gcongr)
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hnn p))
    intro p hp
    rw [hW]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hf _ (mem_filter.mp hp).2).1) (hn p)
  · have hsub : slab (inside D X t) (base X) x y ⊆
        slab (inside d X (t*exp (-l))) (base X) x y := by
      intro p hp
      obtain ⟨hp,hv⟩ := mem_filter.mp hp
      obtain ⟨hp,hp'⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hp,?_⟩,hv⟩
      rw [hd,← eq] at hp'
      exact hp'.trans (by
        have := (hf _ hv).1
        gcongr)
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => mul_nonneg (exp_pos r).le (hn p)))
    intro p hp
    rw [hW]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hf _ (mem_filter.mp hp).2).2) (hn p)

def deltaP (X : ℕ) (p : Point) := exp (-base X p) * distP p
def weight (X : ℕ) (p : Point) := exp (-base X p) * wt X p
def scaled (X : ℕ) (t : ℝ) := inside deltaP X t
def LocalGap := ∀ t : ℝ, 0 < t → Cumul (fun X => scaled X t) base weight t

lemma weight_pos {X : ℕ} (hx : 1 < X) (p : Point) : 0 < weight X p :=
  mul_pos (exp_pos _) (wt_pos hx p)

set_option maxHeartbeats 1000000 in
lemma dyadic_local : Dyadic ↔ LocalGap := by
  rw [dyadic_ord]
  change Flow (fun _ => distP) wt ↔ Flow deltaP weight
  constructor
  · apply shear (f:=fun z => -z)
    · exact fun x y _ => ⟨-y,-x,by ring,fun z hz => ⟨neg_le_neg hz.2,neg_le_neg hz.1.le⟩⟩
    · exact (eventually_gt_atTop 1).mono fun _ hx p => (wt_pos hx p).le
    · intros; rfl
    · intros; rfl
  · apply shear (f:=fun z => z)
    · exact fun x y _ => ⟨x,y,rfl,fun z hz => ⟨hz.1.le,hz.2⟩⟩
    · exact (eventually_gt_atTop 1).mono fun _ hx p => (weight_pos hx p).le
    · intro X p
      rw [deltaP,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]
    · intro X p
      rw [weight,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]

end
end PairScale
