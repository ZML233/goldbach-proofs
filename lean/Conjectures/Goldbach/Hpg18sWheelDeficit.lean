import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

namespace Hpg18sWheelDeficitAux

private def W (p n i j : ℕ) : ℕ :=
  (if i % p = j % p then 2 else 0) +
  (if (i + n) % p = j % p then 1 else 0) +
  (if (j + n) % p = i % p then 1 else 0)

private def w (p n a : ℕ) : ℕ :=
  (if a % p = 0 then 2 else 0) +
  (if a % p = n % p then 1 else 0) +
  (if (a + n) % p = 0 then 1 else 0)

private lemma sum_comm_nat {α β : Type*} (s : Finset α) (t : Finset β) (f : α → β → ℕ) :
    (∑ a ∈ s, ∑ b ∈ t, f a b) = ∑ b ∈ t, ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih, Finset.sum_add_distrib]

private lemma prod_pos_nat {S : Finset ℕ} (hS : ∀ p ∈ S, 0 < p) : 0 < ∏ p ∈ S, p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    rw [Finset.prod_insert hp]
    exact Nat.mul_pos (hS p (Finset.mem_insert_self p S))
      (ih fun q hq => hS q (Finset.mem_insert_of_mem hq))

private lemma coprime_prod_right_nat {p : ℕ} {S : Finset ℕ}
    (h : ∀ q ∈ S, Nat.Coprime p q) : Nat.Coprime p (∏ q ∈ S, q) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert q S hq ih =>
    rw [Finset.prod_insert hq]
    exact (h q (Finset.mem_insert_self q S)).mul_right
      (ih fun r hr => h r (Finset.mem_insert_of_mem hr))

private lemma mod_add_eq_ite {x y p : ℕ} (hp : 0 < p) :
    (x + y) % p = if x % p + y % p < p then x % p + y % p else x % p + y % p - p := by
  rw [Nat.add_mod]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have hx := Nat.mod_lt x hp
    have hy := Nat.mod_lt y hp
    rw [Nat.mod_eq_sub_mod (by omega)]
    exact Nat.mod_eq_of_lt (by omega)

private lemma W_eq_w_of_mod_eq {p n i j a : ℕ} (hp : 0 < p) (h : i % p = (j + a) % p) :
    W p n i j = w p n a := by
  have hj := Nat.mod_lt j hp
  have ha := Nat.mod_lt a hp
  have hn := Nat.mod_lt n hp
  have h1 : i % p = j % p ↔ a % p = 0 := by
    rw [h, mod_add_eq_ite hp]
    split_ifs <;> omega
  have h2 : (i + n) % p = j % p ↔ (a + n) % p = 0 := by
    have hi : (i + n) % p = (j + (a + n)) % p := by
      calc (i + n) % p = (i % p + n % p) % p := Nat.add_mod i n p
      _ = ((j + a) % p + n % p) % p := by rw [h]
      _ = (j + a + n) % p := (Nat.add_mod (j + a) n p).symm
      _ = (j + (a + n)) % p := by rw [Nat.add_assoc]
    have han := Nat.mod_lt (a + n) hp
    rw [hi, mod_add_eq_ite hp]
    split_ifs <;> omega
  have h3 : (j + n) % p = i % p ↔ a % p = n % p := by
    rw [h, mod_add_eq_ite hp, mod_add_eq_ite hp]
    split_ifs <;> omega
  unfold W w
  simp only [h1, h2, h3]
  omega

private lemma w_mod_eq {p n a : ℕ} : w p n (a % p) = w p n a := by
  unfold w
  simp only [Nat.mod_mod, Nat.mod_add_mod]

private lemma w_mod_of_dvd {p d n a : ℕ} (hdvd : p ∣ d) : w p n (a % d) = w p n a := by
  rw [← w_mod_eq, Nat.mod_mod_of_dvd a hdvd, w_mod_eq]

private lemma sum_range_w (p n : ℕ) (hp : 0 < p) :
    ∑ a ∈ Finset.range p, w p n a = 4 := by
  unfold w
  simp only [Finset.sum_add_distrib]
  have h1 : (∑ a ∈ Finset.range p, if a % p = 0 then (2 : ℕ) else 0) = 2 := by
    have : ∀ a ∈ Finset.range p,
        (if a % p = 0 then (2 : ℕ) else 0) = if a = 0 then 2 else 0 := by
      intro a ha
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp ha)]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
    simp [hp]
  have h2 : (∑ a ∈ Finset.range p, if a % p = n % p then (1 : ℕ) else 0) = 1 := by
    have : ∀ a ∈ Finset.range p,
        (if a % p = n % p then (1 : ℕ) else 0) = if a = n % p then 1 else 0 := by
      intro a ha
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp ha)]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
    simp [Nat.mod_lt n hp]
  have h3 : (∑ a ∈ Finset.range p, if (a + n) % p = 0 then (1 : ℕ) else 0) = 1 := by
    let t := (p - n % p) % p
    have ht : t < p := Nat.mod_lt _ hp
    have hnp := Nat.mod_lt n hp
    have : ∀ a ∈ Finset.range p,
        (if (a + n) % p = 0 then (1 : ℕ) else 0) = if a = t then 1 else 0 := by
      intro a ha
      have ha' : a < p := Finset.mem_range.mp ha
      have hiff : (a + n) % p = 0 ↔ a = t := by
        rw [mod_add_eq_ite hp, Nat.mod_eq_of_lt ha']
        by_cases h0 : n % p = 0
        · have ht0 : t = 0 := by simp [t, h0]
          rw [ht0, h0]
          split_ifs <;> omega
        · have htp : t = p - n % p := Nat.mod_eq_of_lt (by omega)
          rw [htp]
          split_ifs <;> omega
      simp only [hiff]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
    simp [ht]
  rw [h1, h2, h3]

private lemma sum_product_nat {α β : Type*} (s : Finset α) (t : Finset β) (f : α × β → ℕ) :
    (∑ x ∈ s ×ˢ t, f x) = ∑ a ∈ s, ∑ b ∈ t, f (a, b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdisj : Disjoint (({a} : Finset α) ×ˢ t) (s ×ˢ t) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_product, Finset.mem_singleton] at hx1 hx2
      exact ha (hx1.1 ▸ hx2.1)
    have hunion : insert a s ×ˢ t = ({a} ×ˢ t) ∪ (s ×ˢ t) := by
      ext ⟨x, y⟩; simp [or_and_right]; tauto
    rw [hunion, Finset.sum_union hdisj, Finset.sum_insert ha, ih]
    congr 1
    have hbij : ({a} ×ˢ t : Finset (α × β)) = t.image (fun b => (a, b)) := by
      ext ⟨x, y⟩; simp [and_comm, eq_comm]
    rw [hbij, Finset.sum_image]
    intro b₁ _ b₂ _ h; exact congrArg Prod.snd h

private lemma sum_range_mul_coprime {p d : ℕ} (hcop : Nat.Coprime p d) (hp : 0 < p) (hd : 0 < d)
    (f g : ℕ → ℕ) (hf : ∀ a, f (a % p) = f a) (hg : ∀ a, g (a % d) = g a) :
    ∑ a ∈ Finset.range (p * d), f a * g a =
      (∑ b ∈ Finset.range p, f b) * (∑ c ∈ Finset.range d, g c) := by
  let φ : ℕ → ℕ × ℕ := fun a => (a % p, a % d)
  have hinj : Set.InjOn φ (Finset.range (p * d)) := by
    intro a₁ ha₁ a₂ ha₂ heq
    have h1 : a₁ ≡ a₂ [MOD p] := congrArg Prod.fst heq
    have h2 : a₁ ≡ a₂ [MOD d] := congrArg Prod.snd heq
    have h12 : a₁ ≡ a₂ [MOD p * d] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
    have hm : a₁ % (p * d) = a₂ % (p * d) := h12
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp ha₁),
      Nat.mod_eq_of_lt (Finset.mem_range.mp ha₂)] at hm
    exact hm
  have hsub : (Finset.range (p * d)).image φ ⊆ Finset.range p ×ˢ Finset.range d := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hp),
      Finset.mem_range.mpr (Nat.mod_lt a hd)⟩
  have hcard : (Finset.range p ×ˢ Finset.range d).card ≤ ((Finset.range (p * d)).image φ).card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_product,
      Finset.card_range, Finset.card_range, Finset.card_range]
  have himg : (Finset.range (p * d)).image φ = Finset.range p ×ˢ Finset.range d :=
    Finset.eq_of_subset_of_card_le hsub hcard
  symm
  rw [Finset.sum_mul_sum, ← sum_product_nat (Finset.range p) (Finset.range d) (fun x => f x.1 * g x.2),
    ← himg, Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun a _ => by simp [φ, hf, hg]

private lemma sum_range_prod_w (S : Finset ℕ) (n : ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    ∑ a ∈ Finset.range (∏ p ∈ S, p), ∏ p ∈ S, w p n a = 4 ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp : Nat.Prime p := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hd : 0 < ∏ q ∈ S, q := prod_pos_nat fun q hq => (hS' q hq).pos
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := by
      refine coprime_prod_right_nat fun q hq => ?_
      rw [hp.coprime_iff_not_dvd]
      intro hdvd
      have hqp : q = p := ((hS' q hq).dvd_iff_eq hp.ne_one).mp hdvd
      exact hpS (hqp ▸ hq)
    rw [Finset.prod_insert hpS, Finset.card_insert_of_notMem hpS, pow_succ']
    have hstep : ∑ a ∈ Finset.range (p * ∏ q ∈ S, q), ∏ q ∈ insert p S, w q n a =
        ∑ a ∈ Finset.range (p * ∏ q ∈ S, q), w p n a * ∏ q ∈ S, w q n a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.prod_insert hpS]
    rw [hstep, sum_range_mul_coprime hcop hp.pos hd (w p n) (fun a => ∏ q ∈ S, w q n a)
      (fun _ => w_mod_eq)
      (fun a => Finset.prod_congr rfl fun q hq => w_mod_of_dvd (Finset.dvd_prod_of_mem _ hq))]
    rw [sum_range_w p n hp.pos, ih hS']

private lemma sum_range_ite_lt (m t : ℕ) :
    (∑ j ∈ Finset.range m, if j < t then (1 : ℕ) else 0) = min m t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs <;> omega

private lemma count_mod_eq_mul (q d k : ℕ) (hk : k < d) :
    (∑ i ∈ Finset.range (d * q), if i % d = k then (1 : ℕ) else 0) = q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have htail : (∑ i ∈ Finset.range d, if (d * q + i) % d = k then (1 : ℕ) else 0) = 1 := by
      have : ∀ i ∈ Finset.range d,
          (if (d * q + i) % d = k then (1 : ℕ) else 0) = if i = k then 1 else 0 := by
        intro i hi
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
      simp [hk]
    rw [htail]

private lemma count_mod_eq (H d k : ℕ) (hd : 0 < d) (hk : k < d) :
    (∑ i ∈ Finset.range H, if i % d = k then (1 : ℕ) else 0) =
      H / d + if k < H % d then 1 else 0 := by
  have hdiv : H = d * (H / d) + H % d := (Nat.div_add_mod H d).symm
  conv_lhs => rw [hdiv]
  rw [Finset.sum_range_add, count_mod_eq_mul (H / d) d k hk]
  have hr : H % d < d := Nat.mod_lt H hd
  have htail : (∑ i ∈ Finset.range (H % d), if (d * (H / d) + i) % d = k then (1 : ℕ) else 0) =
      if k < H % d then 1 else 0 := by
    have : ∀ i ∈ Finset.range (H % d),
        (if (d * (H / d) + i) % d = k then (1 : ℕ) else 0) = if i = k then 1 else 0 := by
      intro i hi
      have hi' : i < d := lt_trans (Finset.mem_range.mp hi) hr
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi']
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
    simp only [Finset.mem_range]
  rw [htail]

private lemma sum_mod_lt_range_d (d r a : ℕ) (hr : r < d) (ha : a < d) :
    (∑ j ∈ Finset.range d, if (j + a) % d < r then (1 : ℕ) else 0) = r := by
  have hsplit : d = (d - a) + a := by omega
  have hrew : (∑ j ∈ Finset.range d, if (j + a) % d < r then (1 : ℕ) else 0) =
      ∑ j ∈ Finset.range ((d - a) + a), if (j + a) % d < r then (1 : ℕ) else 0 := by
    rw [← hsplit]
  rw [hrew, Finset.sum_range_add]
  have h1 : (∑ j ∈ Finset.range (d - a), if (j + a) % d < r then (1 : ℕ) else 0) =
      min (d - a) (r - a) := by
    have : ∀ j ∈ Finset.range (d - a),
        (if (j + a) % d < r then (1 : ℕ) else 0) = if j < r - a then 1 else 0 := by
      intro j hj
      have hj' : j < d - a := Finset.mem_range.mp hj
      rw [Nat.mod_eq_of_lt (by omega)]
      split_ifs <;> omega
    rw [Finset.sum_congr rfl this, sum_range_ite_lt]
  have h2 : (∑ k ∈ Finset.range a, if (d - a + k + a) % d < r then (1 : ℕ) else 0) =
      min a r := by
    have : ∀ k ∈ Finset.range a,
        (if (d - a + k + a) % d < r then (1 : ℕ) else 0) = if k < r then 1 else 0 := by
      intro k hk
      have hk' : k < a := Finset.mem_range.mp hk
      have heq : d - a + k + a = d + k := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [Finset.sum_congr rfl this, sum_range_ite_lt]
  rw [h1, h2]
  omega

private lemma sum_mod_lt_range_mul (q d r a : ℕ) (hr : r < d) (ha : a < d) :
    (∑ j ∈ Finset.range (d * q), if (j + a) % d < r then (1 : ℕ) else 0) = q * r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have htail : (∑ j ∈ Finset.range d, if (d * q + j + a) % d < r then (1 : ℕ) else 0) = r := by
      have : ∀ j ∈ Finset.range d,
          (if (d * q + j + a) % d < r then (1 : ℕ) else 0) = if (j + a) % d < r then 1 else 0 := by
        intro j _
        rw [Nat.add_assoc, Nat.mul_add_mod]
      rw [Finset.sum_congr rfl this, sum_mod_lt_range_d d r a hr ha]
    rw [htail]
    ring

private lemma sum_mod_lt_range_r (d r a : ℕ) (hr : r < d) (ha : a < d) :
    (∑ j ∈ Finset.range r, if (j + a) % d < r then (1 : ℕ) else 0) +
      min (min r (d - r)) (min a (d - a)) = r := by
  let m := min r (d - a)
  have hm_le : m ≤ r := min_le_left r (d - a)
  have hsplit : r = m + (r - m) := by omega
  have hrew : (∑ j ∈ Finset.range r, if (j + a) % d < r then (1 : ℕ) else 0) =
      ∑ j ∈ Finset.range (m + (r - m)), if (j + a) % d < r then (1 : ℕ) else 0 := by
    rw [← hsplit]
  rw [hrew, Finset.sum_range_add]
  have h1 : (∑ j ∈ Finset.range m, if (j + a) % d < r then (1 : ℕ) else 0) =
      min m (r - a) := by
    have : ∀ j ∈ Finset.range m,
        (if (j + a) % d < r then (1 : ℕ) else 0) = if j < r - a then 1 else 0 := by
      intro j hj
      have hj' : j < m := Finset.mem_range.mp hj
      have hjd : j + a < d := by omega
      rw [Nat.mod_eq_of_lt hjd]
      split_ifs <;> omega
    rw [Finset.sum_congr rfl this, sum_range_ite_lt]
  have h2 : (∑ k ∈ Finset.range (r - m), if (m + k + a) % d < r then (1 : ℕ) else 0) = r - m := by
    have : ∀ k ∈ Finset.range (r - m),
        (if (m + k + a) % d < r then (1 : ℕ) else 0) = 1 := by
      intro k hk
      have hk' : k < r - m := Finset.mem_range.mp hk
      have hmd : m = d - a := by omega
      have heq : m + k + a = d + k := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      simp [show k < r by omega]
    rw [Finset.sum_congr rfl this]
    simp
  rw [h1, h2]
  omega

private lemma pair_count_deficit (H d a : ℕ) (hd : 0 < d) (ha : a < d) :
    d * ((∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
        if i % d = (j + a) % d then (1 : ℕ) else 0) +
      min (min (H % d) (d - H % d)) (min a (d - a))) =
    H ^ 2 + (H % d) * (d - H % d) := by
  set q := H / d
  set r := H % d
  have hr : r < d := Nat.mod_lt H hd
  have hdiv : H = d * q + r := (Nat.div_add_mod H d).symm
  have hN : (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
      if i % d = (j + a) % d then (1 : ℕ) else 0) =
      H * q + q * r + ∑ j ∈ Finset.range r, if (j + a) % d < r then (1 : ℕ) else 0 := by
    rw [sum_comm_nat]
    have hinner : ∀ j ∈ Finset.range H,
        (∑ i ∈ Finset.range H, if i % d = (j + a) % d then (1 : ℕ) else 0) =
          q + if (j + a) % d < r then 1 else 0 := by
      intro j _
      exact count_mod_eq H d ((j + a) % d) hd (Nat.mod_lt _ hd)
    have hconst : (∑ _j ∈ Finset.range H, q) = H * q := by simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, hconst]
    have htail : (∑ j ∈ Finset.range H, if (j + a) % d < r then (1 : ℕ) else 0) =
        q * r + ∑ j ∈ Finset.range r, if (j + a) % d < r then (1 : ℕ) else 0 := by
      conv_lhs => rw [hdiv]
      rw [Finset.sum_range_add, sum_mod_lt_range_mul q d r a hr ha]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.add_assoc, Nat.mul_add_mod]
    rw [htail, Nat.add_assoc]
  rw [hN, Nat.add_assoc, sum_mod_lt_range_r d r a hr ha]
  have hcancel :
      d * (H * q + q * r + r) + r ^ 2 = H ^ 2 + r * (d - r) + r ^ 2 := by
    have hrd : r * (d - r) + r ^ 2 = r * d := by
      have : r * (d - r) + r * r = r * d := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hr)]
      simpa [sq] using this
    rw [Nat.add_assoc (H ^ 2), hrd, hdiv]
    ring
  exact Nat.add_right_cancel hcancel

private lemma double_sum_prod_W (S : Finset ℕ) (n H : ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    let d := ∏ p ∈ S, p
    (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, ∏ p ∈ S, W p n i j) =
      ∑ a ∈ Finset.range d, (∏ p ∈ S, w p n a) *
        (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, if i % d = (j + a) % d then 1 else 0) := by
  intro d
  have hd : 0 < d := prod_pos_nat fun p hp => (hS p hp).pos
  have hpoint : ∀ i j : ℕ,
      (∏ p ∈ S, W p n i j) =
        ∑ a ∈ Finset.range d, if i % d = (j + a) % d then ∏ p ∈ S, w p n a else 0 := by
    intro i j
    let a0 := (i + d - j % d) % d
    have ha0_lt : a0 < d := Nat.mod_lt _ hd
    have hj_lt : j % d < d := Nat.mod_lt j hd
    have hmod0 : i % d = (j + a0) % d := by
      have h1 : (j + a0) % d = (j % d + (i + d - j % d)) % d := by
        rw [Nat.add_mod j a0 d, Nat.mod_mod]
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
      rw [h1]
      have heq : j % d + (i + d - j % d) = i + d := by omega
      rw [heq, Nat.add_mod_right]
    have hiff : ∀ a ∈ Finset.range d, i % d = (j + a) % d ↔ a = a0 := by
      intro a ha
      have ha_lt : a < d := Finset.mem_range.mp ha
      constructor
      · intro h
        have hja : (j + a) % d = (j + a0) % d := h.symm.trans hmod0
        rw [mod_add_eq_ite hd, mod_add_eq_ite hd,
          Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt ha0_lt] at hja
        split_ifs at hja <;> omega
      · intro h
        exact h ▸ hmod0
    have hsum : (∑ a ∈ Finset.range d, if i % d = (j + a) % d then ∏ p ∈ S, w p n a else 0) =
        ∏ p ∈ S, w p n a0 := by
      have : ∀ a ∈ Finset.range d,
          (if i % d = (j + a) % d then ∏ p ∈ S, w p n a else 0) =
            if a = a0 then ∏ p ∈ S, w p n a else 0 := by
        intro a ha
        simp only [hiff a ha]
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
      simp [ha0_lt]
    rw [hsum]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_dvd : p ∣ d := Finset.dvd_prod_of_mem _ hp
    have hip : i % p = (j + a0) % p := by
      calc i % p = (i % d) % p := (Nat.mod_mod_of_dvd i hp_dvd).symm
      _ = ((j + a0) % d) % p := by rw [hmod0]
      _ = (j + a0) % p := Nat.mod_mod_of_dvd (j + a0) hp_dvd
    exact W_eq_w_of_mod_eq (hS p hp).pos hip
  calc (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, ∏ p ∈ S, W p n i j)
      = ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
          ∑ a ∈ Finset.range d, if i % d = (j + a) % d then ∏ p ∈ S, w p n a else 0 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpoint i j
    _ = ∑ a ∈ Finset.range d, ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
          if i % d = (j + a) % d then ∏ p ∈ S, w p n a else 0 := by
        have hstep1 : (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
            ∑ a ∈ Finset.range d, if i % d = (j + a) % d then ∏ p ∈ S, w p n a else 0) =
            ∑ i ∈ Finset.range H, ∑ a ∈ Finset.range d, ∑ j ∈ Finset.range H,
              if i % d = (j + a) % d then ∏ p ∈ S, w p n a else 0 :=
          Finset.sum_congr rfl fun _ _ => sum_comm_nat _ _ _
        rw [hstep1, sum_comm_nat]
    _ = ∑ a ∈ Finset.range d, (∏ p ∈ S, w p n a) *
          (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, if i % d = (j + a) % d then 1 else 0) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp

end Hpg18sWheelDeficitAux

theorem Conjectures.Goldbach.Hpg18sWheelDeficit : (by
  classical
  exact
    ∀ (P : Finset ℕ) (n : ℕ), (∀ p ∈ P, Nat.Prime p ∧ 5 ≤ p ∧ ¬ p ∣ n) →
    let Q := ∏ p ∈ P, p
    let K := fun i j : ℕ => ∏ p ∈ P, (p-4 +
      (if i % p = j % p then 2 else 0) +
      (if (i+n) % p = j % p then 1 else 0) +
      (if (j+n) % p = i % p then 1 else 0))
    ∀ H : ℕ,
    let w := fun p a : ℕ => (if a % p = 0 then 2 else 0 : ℕ) +
      (if a % p = n % p then 1 else 0) + (if (a+n) % p = 0 then 1 else 0)
    let F := P.powerset.erase ∅
    Q * (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, K i j) +
      (∑ S ∈ F,
        let d := ∏ p ∈ S, p
        let r := H % d
        Q * (∏ p ∈ P \ S, (p-4)) *
          (∑ a ∈ Finset.range d, (∏ p ∈ S, w p a) * min (min r (d-r)) (min a (d-a)))) =
      (H * ∏ p ∈ P, (p-2))^2 +
      ∑ S ∈ F,
        let d := ∏ p ∈ S, p
        let r := H % d
        4^S.card * (∏ p ∈ P \ S, (p-4)) * (Q/d) * r * (d-r)) := by
  classical
  intro P n hP Q K H w F
  have hK : ∀ i j, K i j =
      ∑ S ∈ P.powerset, (∏ p ∈ P \ S, (p - 4)) * (∏ p ∈ S, Hpg18sWheelDeficitAux.W p n i j) := by
    intro i j
    have hK_rew : K i j = ∏ p ∈ P, (Hpg18sWheelDeficitAux.W p n i j + (p - 4)) := by
      refine Finset.prod_congr rfl fun p _ => ?_
      dsimp only [Hpg18sWheelDeficitAux.W]
      omega
    rw [hK_rew, Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => mul_comm _ _
  have hdouble : Q * (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, K i j) =
      ∑ S ∈ P.powerset,
        Q * (∏ p ∈ P \ S, (p - 4)) *
          (∑ a ∈ Finset.range (∏ p ∈ S, p), (∏ p ∈ S, w p a) *
            (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
              if i % (∏ p ∈ S, p) = (j + a) % (∏ p ∈ S, p) then 1 else 0)) := by
    have hswap : (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, K i j) =
        ∑ S ∈ P.powerset, (∏ p ∈ P \ S, (p - 4)) *
          (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, ∏ p ∈ S, Hpg18sWheelDeficitAux.W p n i j) := by
      calc (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, K i j)
          = ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
              ∑ S ∈ P.powerset, (∏ p ∈ P \ S, (p - 4)) *
                (∏ p ∈ S, Hpg18sWheelDeficitAux.W p n i j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hK i j
        _ = ∑ S ∈ P.powerset, ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
              (∏ p ∈ P \ S, (p - 4)) * (∏ p ∈ S, Hpg18sWheelDeficitAux.W p n i j) := by
            have h1 : (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
                ∑ S ∈ P.powerset, (∏ p ∈ P \ S, (p - 4)) *
                  (∏ p ∈ S, Hpg18sWheelDeficitAux.W p n i j)) =
                ∑ i ∈ Finset.range H, ∑ S ∈ P.powerset, ∑ j ∈ Finset.range H,
                  (∏ p ∈ P \ S, (p - 4)) * (∏ p ∈ S, Hpg18sWheelDeficitAux.W p n i j) :=
              Finset.sum_congr rfl fun _ _ => Hpg18sWheelDeficitAux.sum_comm_nat _ _ _
            rw [h1, Hpg18sWheelDeficitAux.sum_comm_nat]
        _ = ∑ S ∈ P.powerset, (∏ p ∈ P \ S, (p - 4)) *
              (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
                ∏ p ∈ S, Hpg18sWheelDeficitAux.W p n i j) := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSprime : ∀ p ∈ S, Nat.Prime p := fun p hp => (hP p (Finset.mem_powerset.mp hS hp)).1
    rw [← mul_assoc, Hpg18sWheelDeficitAux.double_sum_prod_W S n H hSprime]
    rfl
  have hF_lhs :
      (∑ S ∈ F,
        let d := ∏ p ∈ S, p
        let r := H % d
        Q * (∏ p ∈ P \ S, (p - 4)) *
          (∑ a ∈ Finset.range d, (∏ p ∈ S, w p a) * min (min r (d - r)) (min a (d - a)))) =
      (∑ S ∈ P.powerset,
        let d := ∏ p ∈ S, p
        let r := H % d
        Q * (∏ p ∈ P \ S, (p - 4)) *
          (∑ a ∈ Finset.range d, (∏ p ∈ S, w p a) * min (min r (d - r)) (min a (d - a)))) := by
    refine Finset.sum_subset (Finset.erase_subset ∅ P.powerset) ?_
    intro S hS hnotF
    have hS0 : S = ∅ := by
      by_contra hne
      exact hnotF (Finset.mem_erase.mpr ⟨hne, hS⟩)
    subst hS0
    simp [Nat.mod_one]
  have hF_rhs :
      (∑ S ∈ F,
        let d := ∏ p ∈ S, p
        let r := H % d
        4 ^ S.card * (∏ p ∈ P \ S, (p - 4)) * (Q / d) * r * (d - r)) =
      (∑ S ∈ P.powerset,
        let d := ∏ p ∈ S, p
        let r := H % d
        4 ^ S.card * (∏ p ∈ P \ S, (p - 4)) * (Q / d) * r * (d - r)) := by
    refine Finset.sum_subset (Finset.erase_subset ∅ P.powerset) ?_
    intro S hS hnotF
    have hS0 : S = ∅ := by
      by_contra hne
      exact hnotF (Finset.mem_erase.mpr ⟨hne, hS⟩)
    subst hS0
    simp [Nat.mod_one]
  have hterm : ∀ S ∈ P.powerset,
      let d := ∏ p ∈ S, p
      let r := H % d
      Q * (∏ p ∈ P \ S, (p - 4)) *
        (∑ a ∈ Finset.range d, (∏ p ∈ S, w p a) *
          (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, if i % d = (j + a) % d then 1 else 0)) +
      Q * (∏ p ∈ P \ S, (p - 4)) *
        (∑ a ∈ Finset.range d, (∏ p ∈ S, w p a) * min (min r (d - r)) (min a (d - a))) =
      4 ^ S.card * (∏ p ∈ P \ S, (p - 4)) * (Q / d) * H ^ 2 +
      4 ^ S.card * (∏ p ∈ P \ S, (p - 4)) * (Q / d) * r * (d - r) := by
    intro S hS
    dsimp only
    set d := ∏ p ∈ S, p
    set r := H % d
    have hSub : S ⊆ P := Finset.mem_powerset.mp hS
    have hSprime : ∀ p ∈ S, Nat.Prime p := fun p hp => (hP p (hSub hp)).1
    have hd : 0 < d := Hpg18sWheelDeficitAux.prod_pos_nat fun p hp => (hSprime p hp).pos
    have hdvd : d ∣ Q := Finset.prod_dvd_prod_of_subset S P id hSub
    have hQd : Q = (Q / d) * d := (Nat.div_mul_cancel hdvd).symm
    have hcomb :
        Q * (∏ p ∈ P \ S, (p - 4)) *
          (∑ a ∈ Finset.range d, (∏ p ∈ S, w p a) *
            (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, if i % d = (j + a) % d then 1 else 0)) +
        Q * (∏ p ∈ P \ S, (p - 4)) *
          (∑ a ∈ Finset.range d, (∏ p ∈ S, w p a) * min (min r (d - r)) (min a (d - a))) =
        (∏ p ∈ P \ S, (p - 4)) * (Q / d) *
          (∑ a ∈ Finset.range d, (∏ p ∈ S, w p a) * (H ^ 2 + r * (d - r))) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      have hrearr : Q * (∏ p ∈ P \ S, (p - 4)) = (∏ p ∈ P \ S, (p - 4)) * (Q / d) * d := by
        conv_lhs => rw [hQd]
        ring
      rw [hrearr, mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [← mul_add]
      have ha_lt : a < d := Finset.mem_range.mp ha
      have hdef := Hpg18sWheelDeficitAux.pair_count_deficit H d a hd ha_lt
      calc d * ((∏ p ∈ S, w p a) *
              ((∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
                if i % d = (j + a) % d then 1 else 0) +
              min (min r (d - r)) (min a (d - a))))
          = (∏ p ∈ S, w p a) * (d *
              ((∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
                if i % d = (j + a) % d then 1 else 0) +
              min (min r (d - r)) (min a (d - a)))) := by ring
        _ = (∏ p ∈ S, w p a) * (H ^ 2 + r * (d - r)) := by rw [hdef]
    have hcrt : (∑ a ∈ Finset.range d, ∏ p ∈ S, w p a) = 4 ^ S.card :=
      Hpg18sWheelDeficitAux.sum_range_prod_w S n hSprime
    rw [hcomb, ← Finset.sum_mul, hcrt]
    ring
  have hH2 :
      (∑ S ∈ P.powerset, 4 ^ S.card * (∏ p ∈ P \ S, (p - 4)) * (Q / ∏ p ∈ S, p) * H ^ 2) =
      (H * ∏ p ∈ P, (p - 2)) ^ 2 := by
    rw [← Finset.sum_mul]
    have hprod_sum :
        (∑ S ∈ P.powerset, 4 ^ S.card * (∏ p ∈ P \ S, (p - 4)) * (Q / ∏ p ∈ S, p)) =
        (∏ p ∈ P, (p - 2)) ^ 2 := by
      have hrewrite :
          (∑ S ∈ P.powerset, 4 ^ S.card * (∏ p ∈ P \ S, (p - 4)) * (Q / ∏ p ∈ S, p)) =
          ∑ S ∈ P.powerset, (∏ p ∈ S, (4 : ℕ)) * (∏ p ∈ P \ S, (p - 4) * p) := by
        refine Finset.sum_congr rfl fun S hS => ?_
        have hSub : S ⊆ P := Finset.mem_powerset.mp hS
        have hd : 0 < ∏ p ∈ S, p :=
          Hpg18sWheelDeficitAux.prod_pos_nat fun p hp => (hP p (hSub hp)).1.pos
        have hQsplit : Q = (∏ p ∈ P \ S, p) * (∏ p ∈ S, p) := (Finset.prod_sdiff hSub).symm
        have hQdiv : Q / (∏ p ∈ S, p) = ∏ p ∈ P \ S, p := by
          rw [hQsplit, Nat.mul_div_cancel _ hd]
        rw [hQdiv, Finset.prod_const, mul_assoc, ← Finset.prod_mul_distrib]
      rw [hrewrite, ← Finset.prod_add]
      have hsq : (∏ p ∈ P, (4 + (p - 4) * p)) = ∏ p ∈ P, (p - 2) ^ 2 := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hp5 : 5 ≤ p := (hP p hp).2.1
        have hp_eq : p = (p - 4) + 4 := by omega
        have hp2_eq : p - 2 = (p - 4) + 2 := by omega
        rw [hp2_eq]
        conv_lhs =>
          arg 2
          arg 2
          rw [hp_eq]
        ring
      rw [hsq, Finset.prod_pow]
    rw [hprod_sum]
    ring
  rw [hdouble, hF_lhs, ← Finset.sum_add_distrib, Finset.sum_congr rfl hterm,
    Finset.sum_add_distrib, hH2, ← hF_rhs]
