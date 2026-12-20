import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Translate
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Dyadic

/-!
Elementary parameter bounds for the common translation theorem.

The weight at p is floor(p/V), with V an upper bound on the local
forbidden cardinality. Taking k sufficiently large in terms of the
fixed source count g makes this integer weight large enough for
Rankin's bound even after multiplying the individual rounding losses.

The main population interfaces are select_weighted and select_sources.
-/

namespace GN06.Translate.Bounds
open Finset GN06.Segments
open scoped Classical
noncomputable section

variable {P D : Finset ℕ} {k g A p b N : ℕ}

section
/-- At scale k the old template uses m=2^k copies. A is the
desired exponent in the bound 2^(-A*m) for one failure probability. -/
def width (k : ℕ) := 2^(k-3)
def threshold (k : ℕ) := 2^(k * width k)
def degree (g A : ℕ) := 8*(128*g+A+4)
def buffer (g A : ℕ) := 2^(5*degree g A) * g
def envelope (k g p : ℕ) := if p ≤ 2*scale k then g*copies k else g
def raw (k g p : ℕ) := p / envelope k g p
def weight (k g p : ℕ) : ℚ := raw k g p
def gain (k g A : ℕ) := 2^((128*g+A+4)*copies k)
def margin (k A : ℕ) := 2^((A+4)*copies k)
def length (k A : ℕ) := threshold k * threshold k * margin k A

/-- These are sufficient integer bounds with all dependence on the
maximum number of forbidden source families displayed. -/
structure Scale (P : Finset ℕ) (k g A : ℕ) : Prop where
  four : 4 ≤ k
  gpos : 0 < g
  small : g ≤ copies k
  room : 2 * degree g A ≤ k
  prime : ∀ p ∈ P, p.Prime
  lower : ∀ p ∈ P, buffer g A * copies k ≤ p
  upper : ∀ p ∈ P, p ≤ threshold k

theorem length_pos (k A : ℕ) : 0 < length k A := by
  unfold length threshold margin
  positivity

theorem copies_eq (hk : 3 ≤ k) : copies k = 8 * width k := by
  unfold copies width
  rw [show (8:ℕ) = 2^3 by decide, ← pow_add, Nat.add_sub_of_le hk]

theorem Scale.env_pos (h : Scale P k g A) (p : ℕ) : 0 < envelope k g p := by
  have hg := h.gpos
  unfold envelope copies
  split <;> positivity

theorem Scale.raw_large (h : Scale P k g A) (hp : p ∈ P) :
    2^(5*degree g A) ≤ raw k g p := by
  have hm : 0 < copies k := Nat.pow_pos (by decide)
  have he : envelope k g p ≤ g * copies k := by
    unfold envelope
    split
    · exact le_rfl
    · exact Nat.le_mul_of_pos_right _ hm
  rw [raw, Nat.le_div_iff_mul_le (h.env_pos p)]
  exact (Nat.mul_le_mul_left _ he).trans ((Nat.mul_assoc ..).symm.le.trans (h.lower p hp))

theorem Scale.four_env (h : Scale P k g A) (hp : p ∈ P) :
    4*envelope k g p ≤ p := by
  have hh : 4 ≤ 2^(5*degree g A) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold degree; omega : 2 ≤ 5*degree g A)
  exact (Nat.le_div_iff_mul_le (h.env_pos p)).mp (hh.trans (h.raw_large hp))

theorem Scale.sparse (h : Scale P k g A) (hp : p ∈ P) :
    2*envelope k g p < p := by
  have := h.four_env hp
  have := h.env_pos p
  omega

theorem Scale.support (h : Scale P k g A) (hp : p ∈ P) :
    2^k ≤ p ∧ p < 2^(cost k) := by
  have hg := h.gpos
  have h4 := h.four
  have hw : 0 < width k := by unfold width; positivity
  have hh : k * width k < cost k := by
    unfold cost
    rw [copies_eq (by omega : 3 ≤ k)]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  exact ⟨(Nat.le_mul_of_pos_left (copies k) (by unfold buffer; positivity : 0 < buffer g A)).trans
    (h.lower _ hp), (h.upper p hp).trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hh)⟩

/-- For high primes the floor of the quotient still dominates the square root. -/
theorem floor_square (hg : 0 < g) (hp : 2*g*g ≤ p) : p ≤ (p/g)^2 := by
  have hq : 2*g ≤ p/g := (Nat.le_div_iff_mul_le hg).mpr hp
  calc
    p ≤ (p/g+1)*g := (Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hg).le
    _ ≤ (p/g+p/g)*g := Nat.mul_le_mul_right _ (by omega)
    _ = (p/g)*(2*g) := by ring
    _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_left _ hq

theorem Scale.raw_pow (h : Scale P k g A) (hp : p ∈ P) :
    p^(degree g A) ≤ (raw k g p)^k := by
  have hk := h.four
  by_cases hlo : p ≤ 2*scale k
  · have he : p ≤ 2^(5*k) := by
      unfold scale at hlo
      rw [← pow_succ'] at hlo
      exact hlo.trans (Nat.pow_le_pow_right (by decide) (by omega))
    calc
      _ ≤ (2^(5*k))^(degree g A) := Nat.pow_le_pow_left he _
      _ = (2^(5*degree g A))^k := by rw [← pow_mul, ← pow_mul, Nat.mul_right_comm]
      _ ≤ _ := Nat.pow_le_pow_left (h.raw_large hp) _
  · have hg : g*g ≤ scale k := by
      apply le_trans (Nat.mul_le_mul h.small h.small)
      unfold copies scale
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2*g*g ≤ p := by
      rw [mul_assoc]
      exact (Nat.mul_le_mul_left 2 hg).trans (le_of_not_ge hlo)
    have hr : p ≤ (raw k g p)^2 := by
      rw [raw, envelope, ite_eq_right hlo]
      exact floor_square h.gpos h2
    calc
      _ ≤ ((raw k g p)^2)^(degree g A) := Nat.pow_le_pow_left hr _
      _ ≤ _ := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right ((Nat.pow_pos (by decide : 0 < 2)).trans_le
          (h.raw_large hp)) h.room

theorem Scale.cut (h : Scale P k g A) :
    Cut P (threshold k) (threshold k) (weight k g) (gain k g A) := by
  have ht : 1 ≤ threshold k := Nat.pow_pos (by decide : 0 < 2)
  refine ⟨ht,ht,h.upper,fun p _ => Nat.cast_nonneg _,
    Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0 < 2)),?_⟩
  intro D hD
  have hsub := mem_powerset.mp (mem_filter.mp hD).1
  have hq := (mem_filter.mp hD).2.1
  have hk := h.four
  unfold weight
  rw [← Nat.cast_prod, Nat.cast_le]
  apply (Nat.pow_le_pow_iff_left (by omega : k ≠ 0)).mp
  calc
    _ = (threshold k)^(degree g A) := by
      unfold gain threshold degree
      rw [← pow_mul, ← pow_mul, copies_eq (by omega : 3 ≤ k)]
      congr 1
      ring
    _ ≤ (modulus D)^(degree g A) := Nat.pow_le_pow_left hq.le _
    _ ≤ _ := by
      rw [modulus, ← prod_pow, ← prod_pow]
      exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun _ hp => h.raw_pow (hsub hp)
end

section
/-- Bounding the second-order correction by a first-order term
uses only the inequality floor(p/n)*n ≤ p. -/
theorem local_price {q n w : ℚ} (hq : 0 < q) (hn : 0 ≤ n)
    (h4 : 4*n ≤ q) (hw : w*n ≤ q) :
    (1 + w * (n^2 / (q * (q - 2*n)))) / ((q-n)/q) ≤ 1 + 4*n/q := by
  have hd : 0 < q-2*n := by linarith
  have hd' : 0 < q-n := by linarith
  have h1 : w * (n^2 / (q * (q - 2*n))) ≤ 2*n/q := by
    rw [← mul_div_assoc, ← div_div_eq_mul_div]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hw hn, mul_le_mul_of_nonneg_right h4 hn]
  apply (div_le_div_of_nonneg_right (add_le_add le_rfl h1) (div_pos hd' hq).le).trans
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h4 hn]

def doubled (k g p : ℕ) := range (2 * envelope k g p)

theorem Scale.price (h : Scale P k g A) (hp : p ∈ P) :
    Translate.price p (envelope k g p) (weight k g p) ≤
      1 + 2*Dyadic.rate (doubled k g) p := by
  have hh : (raw k g p:ℚ) * (envelope k g p:ℚ) ≤ p := by
    exact_mod_cast Nat.div_mul_le_self p (envelope k g p)
  have he := local_price (Nat.cast_pos.mpr (h.prime p hp).pos)
    (Nat.cast_nonneg _) (by exact_mod_cast h.four_env hp) hh
  apply he.trans_eq
  rw [Dyadic.rate, doubled, card_range, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem Scale.bill_budget (h : Scale P k g A) :
    bill P (envelope k g) (weight k g) ≤ Dyadic.budget (doubled k g) P := by
  apply prod_le_prod₀ _ fun _ hp => h.price hp
  intro p hp
  exact (price_mono le_rfl (h.sparse hp) (Nat.cast_nonneg _)).1

def limit (k g i : ℕ) := if i < 3 then 2*g*copies k else 2*g

theorem Scale.group_limit (h : Scale P k g A) (i : ℕ)
    (hp : p ∈ Dyadic.groups P k i) :
    (doubled k g p).card ≤ limit k g i := by
  rw [doubled, card_range, limit]
  have hk := h.four
  split
  · have hh : g ≤ g * copies k := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    rw [mul_assoc]
    unfold envelope
    split <;> omega
  · rename_i hi
    have hl := (mem_filter.mp hp).2.1
    have he : 2*scale k < p := by
      apply lt_of_lt_of_le _ hl
      unfold scale
      rw [← pow_succ']
      apply Nat.pow_lt_pow_right (by decide)
      have hu := Dyadic.lo_mono (k := k) (show 3 ≤ i by omega)
      unfold Dyadic.lo at hu ⊢
      omega
    rw [envelope, ite_eq_right (not_le.mpr he)]

theorem Scale.group_budget (h : Scale P k g A) (i : ℕ) :
    Dyadic.budget (doubled k g) (Dyadic.groups P k i) ≤ 2^(16 * limit k g i) := by
  have hk := h.four
  refine Dyadic.budget_bound (a := Dyadic.lo k i) (by unfold Dyadic.lo; positivity)
    ?_ (fun _ hp => h.group_limit i hp)
  intro p hp
  obtain ⟨h0,h1,h2⟩ := mem_filter.mp hp
  rw [Dyadic.lo_succ] at h2
  exact ⟨h.prime p h0,h1,h2⟩

theorem limit_sum (k g : ℕ) :
    (∑ i ∈ range k, 16 * limit k g i) ≤ 128*g*copies k := by
  have he (i : ℕ) : 16 * limit k g i = if i < 3 then 32*g*copies k else 32*g := by
    unfold limit
    split <;> ring
  have hl : ((range k).filter fun i => i < 3).card ≤ 3 := by
    rw [← card_range 3]
    exact card_le_card fun _ hi => mem_range.mpr (mem_filter.mp hi).2
  have hh : ((range k).filter fun i => ¬i < 3).card ≤ copies k :=
    (card_filter_le ..).trans (by rw [card_range]; exact Nat.lt_two_pow_self.le)
  simp_rw [he]
  rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
  exact (add_le_add (Nat.mul_le_mul_right _ hl) (Nat.mul_le_mul_right _ hh)).trans_eq (by ring)

theorem Scale.budget (h : Scale P k g A) :
    Dyadic.budget (doubled k g) P ≤ 2^(128*g*copies k) := by
  have he : (range k).biUnion (Dyadic.groups P k) = P :=
    Dyadic.split_groups fun _ hp => h.support hp
  calc
    _ = ∏ i ∈ range k, Dyadic.budget (doubled k g) (Dyadic.groups P k i) := by
      unfold Dyadic.budget
      exact (congrArg (fun s : Finset ℕ => ∏ p ∈ s, (1 + 2*Dyadic.rate (doubled k g) p))
        he.symm).trans (prod_biUnion (Dyadic.disjoint_groups P k))
    _ ≤ ∏ i ∈ range k, (2:ℚ)^(16 * limit k g i) := by
      exact prod_le_prod₀ (fun _ _ => le_trans (by decide : (0:ℚ) ≤ 1)
        (Dyadic.budget_ge _ _)) fun i _ => h.group_budget i
    _ ≤ _ := by
      rw [prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ (by decide) (limit_sum k g)

theorem Scale.bill (h : Scale P k g A) :
    Translate.bill P (envelope k g) (weight k g) ≤ 2^(128*g*copies k) :=
  h.bill_budget.trans h.budget
end

section
def failure (k A : ℕ) : ℚ := 1 / (2:ℚ)^(A * copies k)

theorem gain_eq (k g A : ℕ) : (gain k g A:ℚ) = (2:ℚ)^(128*g*copies k) * (margin k A:ℚ) := by
  unfold gain margin
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
  congr 1
  ring

theorem main_rounding (k A : ℕ) :
    ((↑(threshold k * threshold k):ℚ) / length k A) = 1 / (margin k A:ℚ) := by
  have ht : (0:ℚ) < threshold k := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  unfold length
  simp only [Nat.cast_mul]
  field_simp

theorem Scale.high_rounding (h : Scale P k g A) :
    Translate.bill P (envelope k g) (weight k g) / (gain k g A:ℚ) ≤ 1 / (margin k A:ℚ) := by
  have hm : (0:ℚ) < margin k A := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  rw [gain_eq, div_le_div_iff₀ (by positivity) hm, one_mul]
  exact mul_le_mul_of_nonneg_right h.bill hm.le

theorem margin_large (k A : ℕ) : 12 * (2:ℚ)^(A * copies k) ≤ (margin k A:ℚ) := by
  have hh : 0 < copies k := Nat.pow_pos (by decide)
  unfold margin
  rw [Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ ≤ 2^4 * (2:ℚ)^(A*copies k) := mul_le_mul_of_nonneg_right (by decide) (by positivity)
    _ ≤ _ := by
      rw [← pow_add, Nat.add_mul]
      exact pow_le_pow_right₀ (by decide) (by omega)

theorem error_bound {x y e : ℚ} (he : 0 < e) (hx : 0 ≤ x) (h1 : x ≤ 1)
    (hy : y ≤ x) (hh : 12 * x * e ≤ 1) :
    4 * ((1 + x) * (1 + y) - 1) ≤ 1 / e := by
  apply le_trans _ ((le_div_iff₀ he).mpr hh)
  nlinarith [mul_le_mul_of_nonneg_left (hy.trans h1) hx]

theorem Scale.risk (h : Scale P k g A) :
    Translate.risk P (envelope k g) (length k A)
      (threshold k) (threshold k) (weight k g) (gain k g A) ≤ failure k A := by
  have hm : (1:ℚ) ≤ margin k A := by
    exact_mod_cast (show 1 ≤ margin k A from Nat.pow_pos (by decide))
  have hm' : (0:ℚ) < margin k A := lt_of_lt_of_le zero_lt_one hm
  rw [Translate.risk, main_rounding, failure]
  apply error_bound (by positivity) (by positivity) ((div_le_iff₀ hm').mpr (by rwa [one_mul]))
    h.high_rounding
  rw [← mul_div_assoc, div_mul_eq_mul_div, mul_one, div_le_iff₀ hm', one_mul]
  exact margin_large k A

/-- Uniform lower bound on the proportion of translations retained
by a successful candidate. -/
theorem Scale.density {S : Trial} (h : Scale P k g A) (hs : S.Regular P)
    (hn : ∀ p ∈ P, S.nu p ≤ envelope k g p) :
    1 ≤ S.density P * (2:ℚ)^(128*g*copies k) := by
  have hh (p : ℕ) (hp : p ∈ P) : 0 < p ∧ 2 * (doubled k g p).card ≤ p :=
    ⟨(h.prime p hp).pos, by rw [doubled, card_range]; have := h.four_env hp; omega⟩
  have hnn (p : ℕ) (hp : p ∈ P) : 0 ≤ 1 - Dyadic.rate (doubled k g) p := by
    have hp' := hh p hp
    rw [sub_nonneg, Dyadic.rate, div_le_iff₀ (hs.pos_q hp), one_mul]
    exact Nat.cast_le.mpr (by omega)
  have hd : Dyadic.clean (doubled k g) P ≤ S.density P := by
    apply prod_le_prod₀ hnn
    intro p hp
    rw [Dyadic.rate, Trial.single, sub_div, div_self (hs.pos_q hp).ne']
    apply sub_le_sub le_rfl
    apply div_le_div_of_nonneg_right _ (hs.pos_q hp).le
    rw [Nat.cast_le, doubled, card_range]
    have := hn p hp
    omega
  exact (Dyadic.clean_bound hh).trans (mul_le_mul hd h.budget
    (le_trans (by decide : (0:ℚ) ≤ 1) (Dyadic.budget_ge _ _)) hs.density_pos.le)

theorem Scale.retains {L : Line} {θ : Choice P} (h : Scale P k g A)
    (hl : L.Fits P (length k A) (envelope k g))
    (hp : L.trial.expected P ≤ 2*((L.trial.passed θ).card:ℚ)) :
    (L.N:ℚ) ≤ 2*((L.trial.passed θ).card:ℚ) * 2^(128*g*copies k) := by
  have hs := hl.regular (length_pos ..) h.prime (fun _ hp => h.sparse hp)
  have hd := h.density hs (fun p hp => (hl.2 p hp).2.2)
  have hm := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℚ) L.trial.N)
  rw [mul_one, ← mul_assoc] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right hp (by positivity))
end

section
variable {ι κ : Type*} {I : Finset ι} {J : ι → Finset κ}
  {w : ι → κ → ℚ} {L : ι → κ → Line}

/-- The pool and weight of each candidate must be fixed before θ is chosen. -/
structure Family (P : Finset ℕ) (k g A : ℕ) (I : Finset ι) (J : ι → Finset κ)
    (w : ι → κ → ℚ) (L : ι → κ → Line) : Prop where
  nonneg : ∀ i ∈ I, ∀ j ∈ J i, 0 ≤ w i j
  norm : ∀ i ∈ I, (∑ j ∈ J i, w i j) = 1
  fits : ∀ i ∈ I, ∀ j ∈ J i, (L i j).Fits P (length k A) (envelope k g)

theorem Scale.ready (h : Scale P k g A) (hf : Family P k g A I J w L) :
    (lines I J w L).Ready P (failure k A) := by
  have hr := lines_ready hf.nonneg hf.norm h.cut (length_pos k A)
    h.prime (fun _ hp => h.sparse hp) hf.fits
  exact ⟨hr.nonneg,hr.norm,fun i hi j hj => (hr.fail i hi j hj).trans
    (mul_le_mul_of_nonneg_left h.risk (Nat.cast_nonneg _))⟩

/-- Every unspoiled grid retains half its candidate weight. Each retained
candidate has at least N / (2*2^(128*g*2^k)) admissible translations. -/
def Retained (k g : ℕ) (I : Finset ι) (J : ι → Finset κ)
    (w : ι → κ → ℚ) (L : ι → κ → Line) (θ : Choice P) (bad : Finset ι) : Prop :=
  ∀ i ∈ I, i ∉ bad → ∃ good ⊆ J i,
    1 ≤ 2 * (∑ j ∈ good, w i j) ∧
    ∀ j ∈ good, (L i j).N ≤ 2*((L i j).trial.passed θ).card * 2^(128*g*copies k)

theorem Scale.retained (h : Scale P k g A) (hf : Family P k g A I J w L) (θ : Choice P) :
    Retained k g I J w L θ ((lines I J w L).spoiled θ) := by
  intro i hi hu
  refine ⟨(lines I J w L).saved i θ, filter_subset .., (h.ready hf).saved_weight hi hu, ?_⟩
  intro j hj
  have hv := Batch.saved_pass hj
  have ht := h.retains (θ := θ) (hf.fits i hi j hv.1) hv.2
  exact_mod_cast ht

theorem Scale.common {E : Finset (Choice P)} (h : Scale P k g A)
    (hf : Family P k g A I J w L) (hs : E ⊆ space P) (hn : E.Nonempty) :
    ∃ θ ∈ E, ∃ bad ⊆ I,
      (E.card:ℚ) * bad.card ≤ (space P).card * (2 * failure k A) * I.card ∧
      Retained k g I J w L θ bad := by
  obtain ⟨θ,hθ,hb⟩ := (h.ready hf).common hs hn
  exact ⟨θ,hθ,_,filter_subset ..,hb,h.retained hf θ⟩

theorem failure_cost {C B : ℕ} (ha : C+B+1 ≤ A) (k : ℕ) :
    (2:ℚ)^(C*copies k) * (2 * failure k A) * 2^(B*copies k) ≤ 1 := by
  have hm : 0 < copies k := Nat.pow_pos (by decide)
  have hh : C*copies k + 1 + B*copies k ≤ A*copies k := by
    have he := Nat.mul_le_mul_right (copies k) ha
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at he
    omega
  have hp := pow_le_pow_right₀ (by decide : (1:ℚ) ≤ 2) hh
  rw [pow_add _ _ (B*copies k), pow_succ] at hp
  unfold failure
  rw [← mul_div_assoc, mul_one, ← mul_div_assoc, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity), one_mul]
  exact hp

/-- An arbitrary extra event may cost 2^(C*2^k) in inverse probability.
There is no assumption on how this event correlates with the individual trials. -/
theorem Scale.conditioned {E : Finset (Choice P)} {C B : ℕ} (h : Scale P k g A)
    (hf : Family P k g A I J w L) (hs : E ⊆ space P)
    (he : (space P).card ≤ E.card * 2^(C*copies k)) (ha : C+B+1 ≤ A) :
    ∃ θ ∈ E, ∃ bad ⊆ I, bad.card * 2^(B*copies k) ≤ I.card ∧
      Retained k g I J w L θ bad := by
  have hO : 0 < (space P).card := by rw [space_card]; exact modulus_pos h.prime
  have hn : 0 < E.card := by
    by_contra! h'
    rw [show E.card = 0 by omega, zero_mul] at he
    omega
  obtain ⟨θ,hθ,bad,hb,hq,hr⟩ := h.common hf hs (card_pos.mp hn)
  refine ⟨θ,hθ,bad,hb,?_,hr⟩
  have he' : ((space P).card:ℚ) ≤ E.card * (2:ℚ)^(C*copies k) := by exact_mod_cast he
  have hnn : 0 ≤ failure k A := by unfold failure; positivity
  have hc := hq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    he' (by positivity)) (Nat.cast_nonneg _))
  rw [mul_assoc (E.card:ℚ), mul_assoc (E.card:ℚ)] at hc
  have hb' := le_of_mul_le_mul_left hc (Nat.cast_pos.mpr hn)
  have ht : (bad.card:ℚ) * 2^(B*copies k) ≤ I.card := by
    apply (mul_le_mul_of_nonneg_right hb' (by positivity)).trans
    rw [mul_assoc, mul_comm (I.card:ℚ), ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (failure_cost ha k) (Nat.cast_nonneg _)).trans_eq (one_mul _)
  exact_mod_cast ht
end

section
/-- Fixed exclusions on the common residues may be imposed before any
of the weighted candidates is selected. -/
def allowed (P : Finset ℕ) (R : ℕ → Finset ℕ) : Finset (Choice P) :=
  P.pi (β := fun _ => ℕ) (fun p => range p \ R p)

theorem allowed_subset (P : Finset ℕ) (R : ℕ → Finset ℕ) :
    allowed P R ⊆ space P :=
  fun _ h => mem_pi.mpr (fun p hp => (mem_sdiff.mp (mem_pi.mp h p hp)).1)

theorem Scale.allowed_card (h : Scale P k g A) (R : ℕ → Finset ℕ)
    (hr : ∀ p ∈ P, (R p).card ≤ 2*envelope k g p) :
    (space P).card ≤ (allowed P R).card * 2^(128*g*copies k) := by
  have hh (p : ℕ) (hp : p ∈ P) : 0 < p ∧ 2 * (doubled k g p).card ≤ p :=
    ⟨(h.prime p hp).pos, by rw [doubled, card_range]; have := h.four_env hp; omega⟩
  have hE : ((space P).card:ℚ) * Dyadic.clean (doubled k g) P ≤ (allowed P R).card := by
    rw [space_card, modulus, Nat.cast_prod, Dyadic.clean, ← prod_mul_distrib,
      allowed, choices_card, Nat.cast_prod]
    apply prod_le_prod₀
    · intro p hp
      have hp' := hh p hp
      apply mul_nonneg (Nat.cast_nonneg _)
      rw [sub_nonneg, Dyadic.rate, div_le_iff₀ (Nat.cast_pos.mpr hp'.1), one_mul]
      exact Nat.cast_le.mpr (by omega)
    intro p hp
    rw [Dyadic.rate, mul_sub, mul_one, mul_div_cancel₀ _ (Nat.cast_pos.mpr (hh p hp).1).ne',
      doubled, card_range]
    have hu : p ≤ (range p \ R p).card + 2*envelope k g p := by
      have hsub : range p ⊆ (range p \ R p) ∪ R p := by
        intro a ha
        by_cases hn : a ∈ R p
        · exact mem_union_right _ hn
        exact mem_union_left _ (mem_sdiff.mpr ⟨ha,hn⟩)
      have he := (card_le_card hsub).trans (card_union_le ..)
      rw [card_range] at he
      exact he.trans (Nat.add_le_add_left (hr p hp) _)
    apply sub_le_iff_le_add.mpr
    exact_mod_cast hu
  have hb : (0:ℚ) ≤ Dyadic.budget (doubled k g) P :=
    le_trans (by decide : (0:ℚ) ≤ 1) (Dyadic.budget_ge _ _)
  have hq := mul_le_mul hE h.budget hb (Nat.cast_nonneg _)
  rw [mul_assoc] at hq
  have ht := (le_mul_of_one_le_right (Nat.cast_nonneg _) (Dyadic.clean_bound hh)).trans hq
  exact_mod_cast ht

variable {ι κ : Type*} {I Bad : Finset ι} {J : ι → Finset κ}
  {w : ι → κ → ℚ} {L : ι → κ → Line}

/-- The exact numerical form of the retained fraction used by grid packing. -/
theorem keep {B : ℕ} (hb : 100*b ≤ 2^(B*copies k)) (hs : Bad ⊆ I)
    (hc : Bad.card * 2^(B*copies k) ≤ I.card) :
    (100*b-1)*I.card ≤ 100*b*(I \ Bad).card := by
  have he : (I \ Bad).card + Bad.card = I.card := by
    rw [card_sdiff_of_subset hs, Nat.sub_add_cancel (card_le_card hs)]
  rw [Nat.sub_mul, Nat.one_mul, Nat.sub_le_iff_le_add]
  have hl := (Nat.mul_le_mul_left Bad.card hb).trans hc
  calc
    _ = 100*b*(I \ Bad).card + Bad.card*(100*b) := by
      rw [mul_comm Bad.card, ← mul_add, he]
    _ ≤ _ := Nat.add_le_add_left hl _

/-- For the chosen common vector, every retained grid still has a
subpool with at least half the weight and many usable translations. -/
theorem Scale.select {B : ℕ} (h : Scale P k g A)
    (hf : Family P k g A I J w L) (R : ℕ → Finset ℕ)
    (hr : ∀ p ∈ P, (R p).card ≤ 2*envelope k g p)
    (ha : 128*g+B+1 ≤ A) (hb : 100*b ≤ 2^(B*copies k)) :
    ∃ θ ∈ space P, (∀ p, ∀ hp : p ∈ P, θ p hp ∉ R p) ∧
      ∃ good ⊆ I, (100*b-1)*I.card ≤ 100*b*good.card ∧
        ∀ i ∈ good, ∃ pool ⊆ J i,
          1 ≤ 2 * (∑ j ∈ pool, w i j) ∧
          ∀ j ∈ pool, (L i j).N ≤ 2*((L i j).trial.passed θ).card * 2^(128*g*copies k) := by
  obtain ⟨θ,hθ,Bad,hs,hc,hall⟩ := h.conditioned hf (allowed_subset P R)
    (h.allowed_card R hr) ha
  refine ⟨θ,allowed_subset P R hθ, fun p hp => (mem_sdiff.mp (mem_pi.mp hθ p hp)).2,
    I \ Bad, sdiff_subset, keep hb hs hc, ?_⟩
  intro i hi
  exact hall i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
end

section
/-- The threshold exponents are natural numbers, including when k
is not a multiple of ten. -/
theorem cost_eq (hk : 3 ≤ k) : cost k = 8*(k*width k) := by
  rw [cost, copies_eq hk]
  ring

theorem span_min (hk : 8 ≤ k) : 20 ≤ k * width k := by
  have hh : 4 ≤ width k := Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 2 ≤ k-3)
  exact le_trans (by decide : 20 ≤ 8*4) (Nat.mul_le_mul hk hh)

theorem four_mul_le_pow (n : ℕ) (hn : 4 ≤ n) : 4*n ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

theorem cutoff_upper (b : ℕ) (hk : 8 ≤ k) : cut b (advance k) ≤ threshold k := by
  let t := k * width k
  let j := advance k
  have hcost : cost k = 8*t := cost_eq (by omega)
  have ht : 20 ≤ t := span_min hk
  have he : j = 8*t / 10 := by unfold j advance; rw [hcost]
  have hj : j ≤ 2^(t-j) :=
    le_trans (by omega : j ≤ 4*(t-j)) (four_mul_le_pow _ (by omega))
  calc
    _ ≤ cost j := Nat.div_le_self _ _
    _ = j * 2^j := rfl
    _ ≤ 2^(t-j) * 2^j := Nat.mul_le_mul_right _ hj
    _ = threshold k := by rw [← pow_add, Nat.sub_add_cancel (by omega : j ≤ t)]; rfl

theorem length_upper (hk : 40*(A+4) ≤ k) : length k A ≤ 2^(3*advance k) := by
  have hh := Nat.mul_le_mul_right (width k) hk
  have hm : 5*((A+4)*copies k) ≤ k*width k := by
    rw [copies_eq (by omega : 3 ≤ k)]
    exact le_trans (le_of_eq (by ring)) hh
  have ht := span_min (by omega : 8 ≤ k)
  unfold length threshold margin advance
  rw [← pow_add, ← pow_add, cost_eq (by omega : 3 ≤ k)]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- One explicit starting scale for a fixed assembly parameter b and
a fixed per-grid bound g. It does not depend on the old segment. -/
def start (b g A : ℕ) :=
  40*(A+4) + 2*degree g A + g + 100*b + buffer g A*b

theorem cutoff_lower (hb : 0 < b) (hk : start b g A ≤ k) :
    buffer g A * copies k ≤ cut b k := by
  have hh : buffer g A * b ≤ k := by unfold start at hk; omega
  rw [cut, Nat.le_div_iff_mul_le hb, Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ hh

theorem of_cutoffs (hb : 0 < b) (hg : 0 < g) (hk : start b g A ≤ k)
    (hp : ∀ p ∈ P, p.Prime ∧ cut b k < p ∧ p ≤ cut b (advance k)) :
    Scale P k g A := by
  have hl := cutoff_lower hb hk
  have h := hk
  unfold start at h
  have hm : k < copies k := Nat.lt_two_pow_self
  exact ⟨by omega,hg,by omega,by omega,fun p h => (hp p h).1,
    fun p h => hl.trans (hp p h).2.1.le,
    fun p h' => (hp p h').2.2.trans (cutoff_upper b (by omega))⟩

def tested (b k M : ℕ) :=
  (range (cut b (advance k)+1)).filter fun p => p.Prime ∧ ¬p ∣ M

theorem mem_tested {M : ℕ} : p ∈ tested b k M ↔ p.Prime ∧ p ≤ cut b (advance k) ∧ ¬p ∣ M := by
  simp only [tested, mem_filter, mem_range, Nat.lt_succ_iff]
  tauto

theorem of_modulus {M : ℕ} (hb : 0 < b) (hg : 0 < g) (hk : start b g A ≤ k)
    (hm : ∀ p ≤ cut b k, p.Prime → p ∣ M) :
    Scale (tested b k M) k g A := by
  apply of_cutoffs hb hg hk
  intro p h
  obtain ⟨hp,hu,hn⟩ := mem_tested.mp h
  exact ⟨hp,lt_of_not_ge (fun hh => hn (hm p hh hp)),hu⟩

theorem enough (hk : start b g A ≤ k) : 100*b ≤ 2^(1*copies k) := by
  unfold start at hk
  have h1 : k < copies k := Nat.lt_two_pow_self
  have h2 : copies k < 2^(copies k) := Nat.lt_two_pow_self
  rw [one_mul]
  omega
end

section
/-- The source offsets include the fixed part of the translation.
Fresh offsets must avoid every tested prime. Old offsets only need
protection up to twice the old scale. -/
structure Demand where
  N : ℕ
  reverse : Bool
  fresh : Finset ℤ
  old : Finset ℤ

variable {M : ℕ} {D0 : Demand}

def Demand.step (D : Demand) (M : ℕ) : ℤ := if D.reverse then -(M:ℤ) else (M:ℤ)

def Demand.targets (D : Demand) (k p : ℕ) :=
  D.fresh ∪ (if p ≤ 2*scale k then D.old else ∅)

def banned (X : Finset ℤ) (p : ℕ) := X.image (fun t => residue p (-t))

def Demand.line (D : Demand) (k M : ℕ) : Line :=
  ⟨D.N,D.step M,fun _ => 0,fun p => banned (D.targets k p) p⟩

def Demand.Short (D : Demand) (k g : ℕ) : Prop :=
  2^(3*advance k) ≤ D.N ∧ D.fresh.card ≤ g ∧ D.fresh.card + D.old.card ≤ g * copies k

theorem banned_card (X : Finset ℤ) (p : ℕ) : (banned X p).card ≤ X.card := card_image_le

theorem banned_subset (X : Finset ℤ) (hp : p.Prime) : banned X p ⊆ range p := by
  intro i hi
  obtain ⟨t,_,rfl⟩ := mem_image.mp hi
  exact residue_mem hp _

theorem banned_iff {X : Finset ℤ} {z : ℤ} (hp : p.Prime) :
    residue p z ∉ banned X p ↔ ∀ t ∈ X, ¬ (p:ℤ) ∣ z+t := by
  constructor
  · intro h t ht hd
    apply h
    refine mem_image.mpr ⟨t,ht,(residue_eq hp).mpr ?_⟩
    rwa [Int.modEq_iff_dvd, sub_neg_eq_add]
  · intro h he
    obtain ⟨t,ht,he⟩ := mem_image.mp he
    apply h t ht
    rwa [residue_eq hp, Int.modEq_iff_dvd, sub_neg_eq_add] at he

theorem Demand.Short.target_card (h : D0.Short k g) (p : ℕ) :
    (D0.targets k p).card ≤ envelope k g p := by
  unfold targets envelope
  split
  · exact (card_union_le ..).trans h.2.2
  · rw [union_empty]; exact h.2.1

theorem Demand.Short.fit (h : D0.Short k g) (M b : ℕ) (hk : 40*(A+4) ≤ k) :
    (D0.line k M).Fits (tested b k M) (length k A) (envelope k g) := by
  refine ⟨(length_upper hk).trans h.1, ?_⟩
  intro p hp
  obtain ⟨hpr,_,hm⟩ := mem_tested.mp hp
  refine ⟨?_, banned_subset _ hpr, (banned_card _ _).trans (h.target_card p)⟩
  change ¬ (p:ℤ) ∣ D0.step M
  unfold step
  split <;> simpa only [Int.dvd_neg, Int.natCast_dvd_natCast] using hm

def extend {P : Finset ℕ} (θ : Choice P) (prior : ℕ → ℕ) (p : ℕ) : ℕ :=
  if h : p ∈ P then θ p h else prior p

theorem extend_outside {θ : Choice (tested b k M)} (prior : ℕ → ℕ)
    (hp : p ∣ M) : extend θ prior p = prior p :=
  dite_eq_right (fun h => (mem_tested.mp h).2.2 hp)

theorem extend_mem {θ : Choice P} (prior : ℕ → ℕ) (hp : p ∈ P) :
    extend θ prior p = θ p hp := dite_eq_left hp

theorem extend_bound {θ : Choice P} (prior : ℕ → ℕ)
    (hθ : θ ∈ space P) (hp : p ∈ P) : extend θ prior p < p := by
  rw [extend_mem prior hp]
  exact mem_range.mp (mem_pi.mp hθ p hp)

theorem extend_reserves {θ : Choice P} {R : Finset ℤ} (prior : ℕ → ℕ)
    (hθ : θ ∈ space P) (hr : ∀ q, ∀ h : q ∈ P, θ q h ∉ banned R q)
    (hp : p ∈ P) (hpr : p.Prime) :
    ∀ t ∈ R, ¬ (p:ℤ) ∣ (extend θ prior p:ℤ) + t := by
  apply (banned_iff hpr).mp
  have hl := extend_bound prior hθ hp
  have he : residue p (extend θ prior p:ℤ) = extend θ prior p := by
    rw [residue, ← Int.natCast_mod, Nat.mod_eq_of_lt hl, Int.toNat_natCast]
  rw [he, extend_mem prior hp]
  exact hr p hp

def Demand.Clean (D : Demand) (b k M : ℕ) (value : ℕ → ℕ) (v : ℕ) : Prop :=
  ∀ p ≤ cut b (advance k), p.Prime → ¬p ∣ M →
    ∀ t ∈ D.targets k p, ¬ (p:ℤ) ∣ (value p:ℤ) + D.step M * v + t

theorem Demand.pass_iff {D : Demand} {v : ℕ} {θ : Choice (tested b k M)}
    (hθ : θ ∈ space (tested b k M)) (prior : ℕ → ℕ) :
    v ∈ (D.line k M).trial.passed θ ↔ v < D.N ∧ D.Clean b k M (extend θ prior) v := by
  rw [Line.trial, affine_pass hθ]
  apply and_congr_right
  intro _
  constructor
  · intro h p hq hp hm
    have ht := mem_tested.mpr ⟨hp,hq,hm⟩
    apply (banned_iff hp).mp
    rw [extend_mem prior ht]
    simpa only [line,add_zero] using h p ht
  · intro h p hp
    obtain ⟨hpr,hq,hm⟩ := mem_tested.mp hp
    have hh := (banned_iff hpr).mpr (h p hq hpr hm)
    rw [extend_mem prior hp] at hh
    simpa only [line,add_zero] using hh
end

section
variable {ι κ : Type*} {I : Finset ι} {J : ι → Finset κ}
  {w : ι → κ → ℚ} {L : ι → κ → Demand} {M : ℕ}

def beginAt (b g : ℕ) := start b g (128*g+2)

/-- The chosen value function agrees with the old values on all divisors
of M. Additional fixed offsets are reserved only at the new primes. -/
def Protected (b k M : ℕ) (prior value : ℕ → ℕ) (R : Finset ℤ) : Prop :=
  (∀ p, p ∣ M → value p = prior p) ∧
  ∀ p ≤ cut b (advance k), p.Prime → ¬p ∣ M →
    value p < p ∧ ∀ t ∈ R, ¬ (p:ℤ) ∣ (value p:ℤ)+t

def Demand.Many (D : Demand) (b k M g : ℕ) (value : ℕ → ℕ) : Prop :=
  ∃ W ⊆ range D.N, D.N ≤ 2*W.card * 2^(128*g*copies k) ∧
    ∀ v ∈ W, D.Clean b k M value v

theorem select_weighted (hb : 0 < b) (hg : 2 ≤ g) (hk : beginAt b g ≤ k)
    (hm : ∀ p ≤ cut b k, p.Prime → p ∣ M) (prior : ℕ → ℕ)
    (R : Finset ℤ) (hr : R.card ≤ 4)
    (hn : ∀ i ∈ I, ∀ j ∈ J i, 0 ≤ w i j)
    (hw : ∀ i ∈ I, (∑ j ∈ J i, w i j) = 1)
    (hL : ∀ i ∈ I, ∀ j ∈ J i, (L i j).Short k g) :
    ∃ value, Protected b k M prior value R ∧
      ∃ good ⊆ I, (100*b-1)*I.card ≤ 100*b*good.card ∧
        ∀ i ∈ good, ∃ pool ⊆ J i, 1 ≤ 2*(∑ j ∈ pool, w i j) ∧
          ∀ j ∈ pool, (L i j).Many b k M g value := by
  unfold beginAt at hk
  have hs := of_modulus hb (by omega : 0 < g) hk hm
  have hk' : 40*((128*g+2)+4) ≤ k := by unfold start at hk; omega
  have hf : Family (tested b k M) k g (128*g+2) I J w
      (fun i j => (L i j).line k M) :=
    ⟨hn,hw,fun i hi j hj => (hL i hi j hj).fit M b hk'⟩
  have hR (p : ℕ) (_ : p ∈ tested b k M) : (banned R p).card ≤ 2*envelope k g p := by
    have hh : g ≤ g * copies k := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    apply (banned_card R p).trans
    unfold envelope
    split <;> omega
  obtain ⟨θ,hθ,hres,G,hsub,hcount,hgood⟩ :=
    hs.select hf (banned R) hR (by omega : 128*g+1+1 ≤ 128*g+2) (enough hk)
  refine ⟨extend θ prior, ⟨fun _ hp => extend_outside prior hp, ?_⟩, G,hsub,hcount,?_⟩
  · intro p hq hpr hM
    have hp := mem_tested.mpr ⟨hpr,hq,hM⟩
    exact ⟨extend_bound prior hθ hp, extend_reserves prior hθ hres hp hpr⟩
  intro i hi
  obtain ⟨pool,hpool,hweight,hpass⟩ := hgood i hi
  refine ⟨pool,hpool,hweight,?_⟩
  intro j hj
  exact ⟨((L i j).line k M).trial.passed θ, filter_subset .., hpass j hj,
    fun v hv => ((Demand.pass_iff hθ prior).mp hv).2⟩

/-- Uniform candidate weights. All assumptions refer to the unsifted
lists of signed sources, fixed before any residue has been chosen. -/
theorem select_sources (hb : 0 < b) (hg : 2 ≤ g) (hk : beginAt b g ≤ k)
    (hm : ∀ p ≤ cut b k, p.Prime → p ∣ M) (prior : ℕ → ℕ)
    (R : Finset ℤ) (hr : R.card ≤ 4)
    (hj : ∀ i ∈ I, (J i).Nonempty)
    (hL : ∀ i ∈ I, ∀ j ∈ J i, (L i j).Short k g) :
    ∃ value, Protected b k M prior value R ∧
      ∃ good ⊆ I, (100*b-1)*I.card ≤ 100*b*good.card ∧
        ∀ i ∈ good, ∃ pool ⊆ J i, (J i).card ≤ 2*pool.card ∧
          ∀ j ∈ pool, (L i j).Many b k M g value := by
  have hc (i : ι) (hi : i ∈ I) : (0:ℚ) < (J i).card :=
    Nat.cast_pos.mpr (card_pos.mpr (hj i hi))
  let w (i : ι) (_ : κ) := ((J i).card:ℚ)⁻¹
  have hw (i : ι) (hi : i ∈ I) : (∑ j ∈ J i, w i j) = 1 := by
    unfold w
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ (hc i hi).ne']
  obtain ⟨value,hvalue,G,hs,hcount,hgood⟩ := select_weighted hb hg hk hm prior R hr
    (fun i _ j _ => by unfold w; positivity) hw hL
  refine ⟨value,hvalue,G,hs,hcount,?_⟩
  intro i hi
  obtain ⟨pool,hpool,hweight,hpass⟩ := hgood i hi
  refine ⟨pool,hpool,?_,hpass⟩
  unfold w at hweight
  rw [sum_const, nsmul_eq_mul, ← mul_assoc, ← div_eq_mul_inv,
    le_div_iff₀ (hc i (hs hi)), one_mul] at hweight
  exact_mod_cast hweight
end

section
variable {M : ℕ} {S : Segment} {D0 : Demand} {value : ℕ → ℕ}
  {fresh bases : Finset ℤ} {rev : Bool} {v : ℕ}

def orient (rev : Bool) (t : ℤ) := if rev then -t else t

def oldCopies (rev : Bool) (bases : Finset ℤ) (E : Finset ℕ) :=
  bases.biUnion (fun t => E.image (fun a : ℕ => orient rev (t + a)))

theorem oldCopies_card (rev : Bool) (bases : Finset ℤ) (E : Finset ℕ) :
    (oldCopies rev bases E).card ≤ bases.card * E.card :=
  card_biUnion_le_card_mul _ _ E.card (fun _ _ => card_image_le)

def Demand.ofCopies (S : Segment) (b k N : ℕ) (rev : Bool)
    (fresh bases : Finset ℤ) : Demand :=
  ⟨N,rev,fresh,oldCopies rev bases (S.protect (cut b k))⟩

/-- One hundred sources per copy at the old scale suffice.
The number of old placements is charged before any deduplication. -/
theorem copies_short (hs : S.Fits b k) (hn : 2^(3*advance k) ≤ N)
    (hg : fresh.card + 100*bases.card ≤ g) (rev : Bool) :
    (Demand.ofCopies S b k N rev fresh bases).Short k g := by
  have hp : (S.protect (cut b k)).card ≤ 100*copies k := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := hs
    exact h
  refine ⟨hn,by simp only [Demand.ofCopies]; omega,?_⟩
  calc
    _ ≤ fresh.card * copies k + bases.card * (100*copies k) :=
      Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
        ((oldCopies_card ..).trans (Nat.mul_le_mul_left _ hp))
    _ = (fresh.card + 100*bases.card)*copies k := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hg

theorem Demand.Clean.new_source (h : D0.Clean b k M value v)
    (hp : p ≤ cut b (advance k)) (hpr : p.Prime) (hm : ¬p ∣ M)
    {t : ℤ} (ht : t ∈ D0.fresh) :
    ¬ (p:ℤ) ∣ (value p:ℤ) + D0.step M * v + t :=
  h p hp hpr hm t (mem_union_left _ ht)

theorem copied_source
    (h : (Demand.ofCopies S b k N rev fresh bases).Clean b k M value v)
    (hp : p ≤ cut b (advance k)) (hy : p ≤ 2*scale k) (hpr : p.Prime) (hm : ¬p ∣ M)
    {t : ℤ} (ht : t ∈ bases) {a : ℕ} (ha : a ∈ S.protect (cut b k)) :
    ¬ (p:ℤ) ∣ (value p:ℤ) + orient rev (t + (M:ℤ)*v + a) := by
  have ht' : orient rev (t + a) ∈ oldCopies rev bases (S.protect (cut b k)) :=
    mem_biUnion.mpr ⟨t,ht,mem_image_of_mem _ ha⟩
  have he := h p hp hpr hm (orient rev (t + a))
    (mem_union_right _ (by rw [ite_eq_left hy]; exact ht'))
  rw [show (value p:ℤ) + orient rev (t + (M:ℤ)*v + a) =
      (value p:ℤ) + (Demand.ofCopies S b k N rev fresh bases).step M * v +
        orient rev (t + a) by
    unfold Demand.step Demand.ofCopies orient
    cases rev <;> simp <;> ring]
  exact he

/-- Quantified form of a sub-power relative cost. The positive integer t
may be arbitrarily large when the starting scale is increased. -/
theorem Demand.Many.retains (h : D0.Many b k M g value)
    {t : ℕ} (ht : 0 < t) (hk : 10*t*(128*g+1) ≤ k) :
    ∃ W ⊆ range D0.N, D0.N ≤ W.card * 2^(advance k / t) ∧
      ∀ v ∈ W, D0.Clean b k M value v := by
  obtain ⟨W,hW,hc,hv⟩ := h
  have hm : 0 < copies k := Nat.pow_pos (by decide)
  have he : 1 + 128*g*copies k ≤ advance k / t := by
    apply (Nat.le_div_iff_mul_le ht).mpr
    rw [advance, Nat.le_div_iff_mul_le (by decide : 0 < 10)]
    calc
      _ ≤ (copies k + 128*g*copies k) * t * 10 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = 10*t*(128*g+1) * copies k := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hk
  refine ⟨W,hW,hc.trans ?_,hv⟩
  rw [mul_comm 2 W.card, mul_assoc, ← pow_succ']
  rw [Nat.add_comm 1] at he
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)
end

end
end GN06.Translate.Bounds
