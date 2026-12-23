import Conjectures.Goldbach.DswFive.Marks.Incidence
import Conjectures.TwinPrimes.OddtwinMinimalPrimeCell
-- SPDX-License-Identifier: Apache-2.0

/-! ## Uniform -/
section
/- Adapted from DswLeastPrimeSignedBand.FlexDuo.  Doubling the degree
in the divisor estimate allows both expanded short cofactors to be used. -/
open OddCarrier Polynomial Finset Filter
open scoped Classical

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

namespace DswLeastPrime

noncomputable section

open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound

theorem tag_divisor (Q : ℕ) (hq : 0 < Q) :
    ∀ᶠ N : ℕ in atTop, ∀ {x y U : ℕ}, x ≤ N → fourth N ≤ U →
      N ≤ 2 * Q * y → U = y / 5000 → 1 ≤ U →
      x + divisorLoss (40000 * Q) (2*N) ≤ 𝓺 ^ (4 * U) := by
  filter_upwards [duo_power (2 * 𝓺 ^ (40000 * Q + 1)), duo_power 1] with N hd hn
  intro x y U hx hU hlow hu hh
  have hq' : 0 < 40000 * Q := by positivity
  have hy_le : y ≤ 2 * 5000 * U := by
    rw [hu] at hh ⊢
    exact Pick.coarse (by decide : 0 < 5000) hh
  have hN_le : 2*N ≤ (40000 * Q) * U :=
    (Nat.mul_le_mul_left 2 (hlow.trans (Nat.mul_le_mul_left (2 * Q) hy_le))).trans_eq (by ring)
  have hdiv : (2*N) / (40000 * Q + 1) ≤ U := by
    have h1 : (2*N) / (40000 * Q + 1) ≤ (2*N) / (40000 * Q) :=
      Nat.div_le_div_left (Nat.le_succ _) hq'
    have h2 : (2*N) / (40000 * Q) ≤ U := (Nat.div_le_iff_le_mul_add_pred hq').mpr (by omega)
    exact h1.trans h2
  have hl : 2 ^ ((2*N) / (40000 * Q + 1)) ≤ 𝓺 ^ U :=
    (Nat.pow_le_pow_left (by have := order_ge; omega : 2 ≤ 𝓺) _).trans
      (Nat.pow_le_pow_right order_pos hdiv)
  have hp := Nat.pow_le_pow_right order_pos hU
  have ht : divisorLoss (40000 * Q) (2*N) ≤ 𝓺 ^ (2 * U) := by
    rw [two_mul U, pow_add]
    rw [pow_mul] at hd
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left (show 2*N+1 ≤ (N+1)^2 by nlinarith)
      _).trans (hd.trans hp)) hl
  rw [pow_one] at hn
  have hx' : x ≤ 𝓺 ^ (2 * U) := hx.trans ((Nat.le_succ N).trans ((hn.trans hp).trans
    (Nat.pow_le_pow_right order_pos (by omega))))
  refine le_trans ?_ (Nat.pow_le_pow_right order_pos (show 2 * U + 1 ≤ 4 * U by omega))
  rw [pow_succ]
  have hmul := Nat.mul_le_mul_left (𝓺 ^ (2 * U)) (show 2 ≤ 𝓺 by have := order_ge; omega)
  rw [mul_two] at hmul
  omega


variable [τ : TagChoice baseChar] in
def tag_parameters {N A Q b d k m v u w h₁ h₂ y r s K c n U Δ a j z : ℕ}
    {D : Fin z → ℕ}
    (hd : DirectionSize s c (4 * A + 3) (rankFactor A) D)
    (q : Panel D (v + u) (v + w) s r h₂ (labelLength h₂ (v + w) m j) ((fixedMod j) ^ 𝓹).natDegree
        (Cost.marginalPrice K * n) U y)
    (hnarrow : v + w + 32 * U ≤ v + u + r)
    (hf : DuoFlat (4 * A + 3) (rankFactor A) k j (rate 3 k))
    (p : FlexScale N A Q b k U y a K j)
    (g : Region N A (v + u) (v + w) m h₁ h₂ N)
    (l : Lengths N (v + u) (v + w) m h₂ a Δ s r c d n)
    (ht : smallDepth K b ≤ y) (hv : τ.len ≤ v ∧ v ≤ u+τ.len) (hn : 2 * v + u + τ.len ≤ 2*N)
    (hb : v + (u+τ.len) + divisorLoss (40000 * Q) (2*N) ≤ 𝓺 ^ (4 * U)) :
    TagParameters D v u w m h₁ h₂ y y where
  s := s
  r := r
  k := k
  U := U
  H := Cost.marginalPrice K * n
  a := a
  d := d
  K := K
  n := n
  c := c
  b := b
  t := smallDepth K b
  T := testDepth b
  l := 4 * b
  o := freeLength m j
  j := labelLength h₂ (v + w) m j
  M := fixedMod j
  ε := rate 3 k
  N := 2*N
  g := 40000 * Q
  shape := flex_duo_shape p g l ht
  panel := q
  narrow := hnarrow
  ctrl := p.ctrl l
  order := hv
  lower := le_rfl
  prime := q.big
  slots := q.lower
  room := p.enough l
  free := Nat.sub_le _ _
  leading := (p.label g.area l).1
  monic := fixedMod_monic j
  error := (tri_rate k).le
  cap := hn
  budget := hb
  supply := fun _ he hk hr => p.supplies g.area l he hk hr
  bound := hf hd q.length (p.room_for_sieve l) (p.jet l).1 (p.jet l).2 l.lower l.upper a

theorem tag_region {N A v u w m h₁ h₂ : ℕ}
    (hs : u + Nat.sqrt N ≤ w) (hd : v + u + w + m ≤ N)
    (hm : (𝓹 - 1) * (w - u) + 30 * (𝓹 * (N / A)) ≤ m)
    (hl : v + u + m ≤ h₁) (hl' : h₁ ≤ v + u + m + 1)
    (hr : v + w + m ≤ h₂) (hr' : h₂ ≤ v + w + m + 1) :
    Region N A (v + u) (v + w) m h₁ h₂ N := by
  refine ⟨le_rfl, by omega, by omega, hl, hl', hr, hr', by omega, ?_⟩
  rw [Nat.add_sub_add_left]
  exact hm

theorem tag_uniform (A B D : ℕ) (ha : 0 < A) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ [τ : TagChoice baseChar], ∀ v u w m h₁ h₂ : ℕ,
      τ.len ≤ v ∧ v ≤ u+τ.len → u + Nat.sqrt n ≤ w → v + u + w + m + τ.len = n →
      (𝓹 - 1) * (w - u) + 30 * (𝓹 * (n / A)) ≤ m →
      v + u + m ≤ h₁ → h₁ ≤ v + u + m + 1 →
      v + w + m ≤ h₂ → h₂ ≤ v + w + m + 1 →
      TaggedEstimate v u w m h₁ h₂ y y ((2 : ℝ) ^ B * κ ^ B) (1 / (n : ℝ) ^ D) := by
  let K : ℕ := 16 * A
  have hk : 0 < K := by unfold K; positivity
  let C : ℕ := Cost.marginalPrice K
  obtain ⟨Q_rate, hQ_rate⟩ := Filter.eventually_atTop.mp (tri_enough C B ha)
  let Q_min : ℕ := max 3 (max (K * (Cost.baseLength K + 1)) Q_rate)
  refine ⟨1 / ((Q_min + 1 : ℕ) : ℝ), by positivity, ?_⟩
  intro κ hκ0 hκk
  set Q : ℕ := ⌊1 / κ⌋₊
  have hQ_ge : Q_min ≤ Q := by
    have hlt : ((Q_min + 1 : ℕ) : ℝ) < 1 / κ := by
      rw [lt_div_iff₀ hκ0]
      have hk' := (lt_div_iff₀ (by positivity : (0 : ℝ) < ((Q_min + 1 : ℕ) : ℝ))).mp hκk
      linarith
    exact (Nat.le_succ Q_min).trans (Nat.le_floor hlt.le)
  have hQ3 : 3 ≤ Q := (le_max_left 3 _).trans hQ_ge
  have hq : 0 < Q := by omega
  have hQ_rate_le : Q_rate ≤ Q :=
    ((le_max_right _ Q_rate).trans (le_max_right 3 _)).trans hQ_ge
  have hQ_kbase : Cost.baseLength K + 1 ≤ Q / K := by
    rw [Nat.le_div_iff_mul_le hk, mul_comm]
    exact ((le_max_left _ Q_rate).trans (le_max_right 3 _)).trans hQ_ge
  have hk₀ : 1 ≤ Q / (16 * A) := by change 1 ≤ Q / K; omega
  have hk₁ : Cost.baseLength (16 * A) ≤ Q / (16 * A) := by change Cost.baseLength K ≤ Q / K; omega
  have hQ_inv_le : 1 / (Q : ℝ) ^ B ≤ (2 : ℝ) ^ B * κ ^ B := by
    have h1 : 1 / κ < (Q : ℝ) + 1 := Nat.lt_floor_add_one (1 / κ)
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (show 1 ≤ Q by omega)
    have h2 : 1 / κ ≤ 2 * (Q : ℝ) := by linarith
    have h3 : 1 / (Q : ℝ) ≤ 2 * κ := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < Q)]
      have h2' := (div_le_iff₀ hκ0).mp h2
      linarith
    calc
      1 / (Q : ℝ) ^ B = (1 / (Q : ℝ)) ^ B := (one_div_pow (Q : ℝ) B).symm
      _ ≤ (2 * κ) ^ B := pow_le_pow_left₀ (by positivity) h3 B
      _ = (2 : ℝ) ^ B * κ ^ B := mul_pow 2 κ B
  have hr : factorCap C Q * (rate 3 (Q / (16 * A)) + rate 3 (Q / (16 * A))) ≤
      (2 : ℝ) ^ B * κ ^ B := (hQ_rate Q hQ_rate_le).trans hQ_inv_le
  have hp : 0 < rankFactor A := by unfold rankFactor; positivity
  obtain ⟨j, hj⟩ := exists_duo_flat (4 * A + 3) (rankFactor A) (Q / K) hp (tri_rate (Q / K))
  have h_ev : ∀ᶠ n : ℕ in atTop,
      FlexScale n A Q (fourth n) (Q / (16 * A))
        (⌊κ * (n : ℝ)⌋₊ / 5000) ⌊κ * (n : ℝ)⌋₊ (n / A) (16 * A) j ∧
      (∀ {p_mult q_modes : ℝ} {v w s r h m T t y U : ℕ},
        0 ≤ p_mult → p_mult ≤ factorCap C Q → 0 ≤ q_modes →
        q_modes ≤ (𝓺 : ℝ) ^ Pick.width j → fourth n ≤ U →
        v + w + h ≤ 8 * n → s ≤ 8 * n → r ≤ 8 * n → m ≤ 8 * n →
        T ≤ 8 * n → t ≤ 8 * n → y ≤ 8 * n →
        p_mult * (duoOmitCost (v + w) s r h m T t / (𝓺 : ℝ) ^ fourth n) +
          q_modes * (p_mult * duoCellCost v w h m y s (fourth n)) +
          1 / (𝓺 : ℝ) ^ (5 * U) ≤ 1 / (n : ℝ) ^ D) ∧
      smallDepth K (fourth n) ≤ ⌊κ * (n : ℝ)⌋₊ ∧
      (∀ {x y U : ℕ}, x ≤ n → fourth n ≤ U → n ≤ 2 * Q * y → U = y / 5000 → 1 ≤ U →
        x + divisorLoss (40000 * Q) (2*n) ≤ 𝓺 ^ (4 * U)) := by
    filter_upwards [
      flex_scales ha hκ0 hQ3 hk₀ hk₁ j,
      duo_decay (factorCap C Q) ((𝓺 : ℝ) ^ Pick.width j) D,
      flex_duo_depth K hκ0,
      tag_divisor Q hq] with n h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h_ev
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨p, hl, ht, hd⟩ := hN n hn
  intro y τ v u w m h₁ h₂ hv hs he hm h₁l h₁r h₂l h₂r
  have g := tag_region hs (show v + u + w + m ≤ n by omega) hm h₁l h₁r h₂l h₂r
  obtain ⟨s, c, d, t, l⟩ := choose_lengths g p.coarse p.positive
  obtain ⟨z, D₀, hD, q⟩ := p.choose_slots g.area l
  have hb := hd (show v + (u+τ.len) ≤ n by omega) p.height p.cut_lower p.size (p.start.trans p.height)
  let params := tag_parameters hD q
    (by have := p.cutoff; have := p.sparse; have := l.offset; omega) hj p g l ht hv (by omega) hb
  have hM : params.multiplier ≤ factorCap C Q := p.cap l
  have hη : params.scale ≤ (2 : ℝ) ^ B * κ ^ B :=
    (mul_le_mul_of_nonneg_right hM (add_nonneg (tri_rate (Q / K)).le (tri_rate (Q / K)).le)).trans hr
  have hτ : params.leakage + 1 / (𝓺 : ℝ) ^ (5 * params.U) ≤ 1 / (n : ℝ) ^ D := by
    have hy := p.ymax
    have hx := g.free
    obtain ⟨h₀, hT, ht', h₃, h₄⟩ := p.maximums g.area l
    exact hl params.multiplier_nonneg hM (Nat.cast_nonneg _) (p.power_bound l) p.height
      (show v + w + h₂ ≤ 8 * n by omega) h₃ h₄ (show m ≤ 8 * n by omega) hT ht'
      (show y ≤ 8 * n by omega)
  intro F S X Y Z hS f
  exact params.estimate hη hτ hS f

end

end DswLeastPrime
end

/-! ## Local -/
section
/- Adapted from Conjectures.Goldbach.FfsumOdd.SliceTail in goldbach-proofs.
The two copies use a common selected divisor in addition to the common cofactor. -/
open OddCarrier
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace OddGoldbach.Critical
open Polynomial Finset
open Pick

variable [τ : TagChoice baseChar]

section
variable {p : Duo} {F X Y Z P : Poly} {v u w h₁ h₂ y : ℕ}

/-- 给出三个局部禁类，并记录其可能重合的充要估计中所需的方向。 -/
theorem Duo.TagValid.roots (h : p.TagValid F X Y Z v u w h₁ h₂ y y)
    (hp : P ∈ primeSet y) :
    ∃ a b c : AdjoinRoot P, a ∈ p.tagTests y X Y Z P ∧ b ∈ p.tagTests y X Y Z P ∧
      c ∈ p.tagTests y X Y Z P ∧ (a=b → P ∣ F) ∧ (a=c → P ∣ F) ∧
      (b=c → P ∣ F*(p.E-p.D)) := by
  obtain ⟨_,hi,hd⟩ := mem_primeSet.mp hp
  let _ : Fact (Irreducible P) := ⟨hi⟩
  let r := AdjoinRoot.mk P
  have hr (B : Poly) (hb : rough y B) : r B ≠ 0 :=
    fun hz => hb P hp (AdjoinRoot.mk_eq_zero.mp hz)
  let a := -r X / r (p.tag*p.J*p.M)
  let b := r Y / r p.A
  let c := r Z / r p.B
  have ha : r X + r (p.tag*p.J*p.M)*a = 0 := by
    unfold a
    rw [mul_div_cancel₀ _ (hr _ h.outer),add_neg_cancel]
  have hb : r Y - r p.A*b = 0 := by
    unfold b
    rw [mul_div_cancel₀ _ (hr _ h.other),sub_self]
  have hc : r Z - r p.B*c = 0 := by
    unfold c
    rw [mul_div_cancel₀ _ (hr _ h.base),sub_self]
  refine ⟨a,b,c,.inl ⟨hd,ha⟩,.inr (.inl hb),.inr (.inr hc),?_,?_,?_⟩
  · intro hab
    rw [← hab,A,map_mul] at hb
    simp only [map_mul] at ha
    rw [← h.first,← AdjoinRoot.mk_eq_zero]
    change r _ = 0
    simp only [map_add,map_mul]
    linear_combination (r p.E)*ha + (r p.tag*r p.J)*hb
  · intro hac
    rw [← hac,B,map_mul] at hc
    simp only [map_mul] at ha
    rw [← h.second,← AdjoinRoot.mk_eq_zero]
    change r _ = 0
    simp only [map_add,map_mul]
    linear_combination (r p.D)*ha + (r p.tag*r p.M)*hc
  · intro hbc
    rw [← hbc] at hc
    change P ∣ p.target F
    rw [← h.clean.scale]
    apply dvd_mul_of_dvd_right _ _
    rw [← h.combined,← AdjoinRoot.mk_eq_zero]
    change r _ = 0
    rw [map_add,map_mul,map_mul,map_neg]
    linear_combination -(r p.B)*hb + (r p.A)*hc

/-- 三侧局部禁类数的下界，完全覆盖情形也允许取等。 -/
theorem Duo.TagValid.root_lower (h : p.TagValid F X Y Z v u w h₁ h₂ y y)
    (hp : P ∈ primeSet y) :
    (if P ∣ F then 1 else if P ∣ p.E-p.D then 2 else 3) ≤
      (p.tagTests y X Y Z P).ncard := by
  have hm := (mem_primeSet.mp hp).1
  let : Module.Finite (𝓚) (AdjoinRoot P) := hm.finite_adjoinRoot
  let : Finite (AdjoinRoot P) := Module.finite_of_finite (𝓚)
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := h.roots hp
  by_cases hf : P ∣ F
  · rw [ite_eq_left hf]
    rw [← Set.ncard_singleton a]
    exact Set.ncard_le_ncard (Set.singleton_subset_iff.mpr ha)
  rw [ite_eq_right hf]
  have hne : a ≠ b := mt hab hf
  by_cases hd : P ∣ p.E-p.D
  · rw [ite_eq_left hd,← Set.ncard_pair hne]
    exact Set.ncard_le_ncard (Set.insert_subset ha (Set.singleton_subset_iff.mpr hb))
  have hne' : a ≠ c := mt hac hf
  have hn : b ≠ c := fun he =>
    hd ((((mem_primeSet.mp hp).2.1.prime).dvd_or_dvd (hbc he)).resolve_left hf)
  have hs : ({a,b,c} : Set (AdjoinRoot P)) ⊆ p.tagTests y X Y Z P :=
    Set.insert_subset ha (Set.insert_subset hb (Set.singleton_subset_iff.mpr hc))
  have hm : a ∉ ({b,c} : Set (AdjoinRoot P)) := by simp [hne,hne']
  rw [ite_eq_right hd]
  refine le_trans ?_ (Set.ncard_le_ncard hs)
  rw [Set.ncard_insert_of_notMem hm,Set.ncard_pair hn]
open OddGoldbach.Crt

variable {p : Duo} {F X Y Z : Poly} {v u w h₁ h₂ y n : ℕ}

/-- 对所有素因子应用局部禁类数下界，包括没有生存点的行。 -/
theorem Duo.TagValid.tri_product (h : p.TagValid F X Y Z v u w h₁ h₂ y y) :
    triMass y (p.tagTests y X Y Z) ≤ euler y ^ 3 * singular y F ^ 2 * duoExtra y p.E p.D := by
  unfold triMass euler singular duoExtra
  rw [← prod_pow,← prod_pow,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_le_prod₀ (fun P hp => ?_) (fun P hp => duo_local
    (prime_deg_pos (mem_primeSet.mp hp).1 (mem_primeSet.mp hp).2.1) (h.root_lower hp))
  have hm := (mem_primeSet.mp hp).1
  let : Module.Finite (𝓚) (AdjoinRoot P) := hm.finite_adjoinRoot
  let : Finite (AdjoinRoot P) := Module.finite_of_finite (𝓚)
  rw [sub_nonneg,freq,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast (Set.ncard_le_card _).trans_eq (rc hm)


end
namespace Slice
variable {v u w m h₁ h₂ y : ℕ} {F X Y Z : Poly} {q : Duo}

/-- 带相位的双重符号和不超过三侧筛的实际点数。 -/
theorem tag_near_card (q : Duo) (X Y Z : Poly) (m y : ℕ) (f : Frequency) :
    tagRow q X Y Z m y y f ≤ (triSift m y (q.tagTests y X Y Z)).card := by
  rw [tagRow_eq]
  unfold correlation
  refine (norm_sum_le _ _).trans ?_
  rw [triSift,← sum_boole]
  refine sum_le_sum fun x _ => ?_
  rw [norm_mul,phase_norm,mul_one,norm_mul]
  unfold Duo.tagTests tagPass
  rw [Pick.tri_survive le_rfl]
  split
  · rw [norm_one,one_mul]
    exact duoSign_bound _ _ _ _
  · simp

/-- 足够长的自由窗口内，非振荡上界也只比主项多一个绝对常量。 -/
theorem tag_near_row (h : q.TagValid F X Y Z v u w h₁ h₂ y y)
    (hy : 1 ≤ y) (hm : 3+8*y+𝓹*y ≤ m) (f : Frequency) :
    tagRow q X Y Z m y y f ≤ (𝓺:ℝ)^m*triMass y (q.tagTests y X Y Z)*triFactor 0 := by
  by_cases ht : TriLive y (q.tagTests y X Y Z)
  · have hr : Room m y (3+8*y) y 0 := ⟨hy,by omega,le_rfl,by omega⟩
    exact (tag_near_card _ _ _ _ _ _ _).trans (tri_card hr ht)
  rw [h.dead le_rfl ht]
  exact mul_nonneg (mul_nonneg (by positivity) (triMass_nonneg _ _)) (triFactor_pos _).le

/-- 接近对角线时也使用相同的接口，相对代价为固定常数。 -/
theorem tag_near_estimate (hy : 1 ≤ y) (hm : 3+8*y+𝓹*y ≤ m) :
    TaggedEstimate v u w m h₁ h₂ y y (triFactor 0) 0 := by
  intro F S X Y Z h f
  rw [mul_zero,add_zero,mul_sum,sum_mul]
  exact sum_le_sum fun q hq => tag_near_row (h q hq) hy hm (f q)

end Slice

end OddGoldbach.Critical
end
end

/-! ## Window -/
section
/- Adapted from Conjectures.Goldbach.DswLeastPrimeSignedBand.DoubleRow
and Conjectures.Goldbach.FfsumOdd.SliceTail in goldbach-proofs. -/
open OddCarrier Polynomial Finset Filter
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace DswLeastPrime.Mark
open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound
variable [τ : TagChoice baseChar]


def factor (T : Poly) (y h₁ h₂ : ℕ) (h : Poly) (q : Duo) (X : Poly) : ℝ :=
  Slice.sign y h₁ h q.E (T*q.J) X * Slice.sign y h₂ h q.D (T*q.M) X

def line (T : Poly) (a : 𝓚) (y h₁ h₂ e : ℕ) (h : Poly) (q : Duo) : ℝ :=
  |∑ X ∈ Slice.support y e, factor T y h₁ h₂ h q (C (-a) * X)|

def usable (a : 𝓚) (y v w u e h₁ h₂ : ℕ) (h : Poly) (q : Duo) : Prop :=
  ∃ X Y Z, monicAt e X ∧ q.TagValid h (C (-a) * X) Y Z v u w h₁ h₂ y y

structure Fits (t v w u e h₁ h₂ m : ℕ) : Prop where
  first : t+w+u+m=e
  left : v+u+m ≤ h₁
  right : v+w+m ≤ h₂

omit τ in
theorem common_interval {T J M X : Poly} (hn : T ≠ 0) (hp : IsCoprime J M)
    (hl : T*J ∣ X) (hr : T*M ∣ X) : T*J*M ∣ X := by
  obtain ⟨u,hu⟩ := hl
  obtain ⟨v,hv⟩ := hr
  have h : J*u=M*v := mul_left_cancel₀ hn (by rw [← mul_assoc,← mul_assoc,← hu,← hv])
  rw [hu,mul_assoc,mul_assoc]
  exact mul_dvd_mul_left _ (hp.mul_dvd (dvd_mul_right _ _) ⟨_,h⟩)

theorem tag_shift {q : Duo} {v u w : ℕ} {F : Poly}
    (h : q.TagClean F v u w) : IsCoprime (q.tag*q.J) q.E ∧
      IsCoprime (q.tag*q.M) q.D := by
  obtain ⟨hd,hj⟩ := IsCoprime.mul_left_iff.mp h.pair
  obtain ⟨hde,hdm⟩ := IsCoprime.mul_right_iff.mp hd
  have hje := (IsCoprime.mul_right_iff.mp hj).1
  have htd : IsCoprime q.tag q.D := by
    obtain ⟨a,b,hb⟩ := hde
    exact ⟨b*q.delta,a+b,by linear_combination hb + b*h.cleared⟩
  have hte : IsCoprime q.tag q.E := by
    obtain ⟨a,b,hb⟩ := hde
    exact ⟨-a*q.delta,a+b,by linear_combination hb - a*h.cleared⟩
  exact ⟨hte.mul_left hje,htd.mul_left hdm.symm⟩

theorem line_eq {a : 𝓚} (ha : a ≠ 0) {y v w' u' e h₁ h₂ m : ℕ}
    {h X₀ Y Z : Poly} {q : Duo}
    (g : Fits τ.len v w' u' e h₁ h₂ m)
    (hvld : q.TagValid h (C (-a) * X₀) Y Z v u' w' h₁ h₂ y y)
    (hx0 : monicAt e X₀) :
    line q.tag a y h₁ h₂ e h q = tagRow q (C (-a) * X₀) Y Z m y y 0 := by
  have hna : -a ≠ 0 := neg_ne_zero.mpr ha
  have hna_inv : -a⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero ha)
  let A_map : Poly → Poly := fun t => X₀ + (q.tag * q.J * q.M) * (C (-a⁻¹) * t)
  have hstep : monicAt (τ.len + w' + u') (q.tag * q.J * q.M) :=
    monicAt_mul (monicAt_mul (mem_monics.mp (mem_filter.mp hvld.clean.fixed).1)
      (mem_monics.mp hvld.clean.long)) (mem_monics.mp hvld.clean.short)
  have hinj : Function.Injective A_map := by
    intro t₁ t₂ he
    have h1 := mul_left_cancel₀ hstep.1.ne_zero (add_left_cancel he)
    exact mul_left_cancel₀ (C_ne_zero.mpr hna_inv) h1
  have hmaps : (vectors m).image A_map ⊆ monics e := by
    intro R hR
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hR
    have hh := (vector_mul hstep.1.ne_zero).mpr (scale_mem_vectors (-a⁻¹) ht)
    rw [hstep.2, g.first] at hh
    exact mem_monics.mpr (monicAt_add hx0 (mem_vectors.mp hh))
  have hCA : ∀ t, C (-a) * A_map t = C (-a) * X₀ + (q.tag * q.J * q.M) * t := by
    intro t
    dsimp only [A_map]
    have hinv : C (-a) * C (-a⁻¹) = (1 : Poly) := by
      rw [← C_mul, neg_mul_neg, mul_inv_cancel₀ ha, C_1]
    calc
      C (-a) * (X₀ + q.tag * q.J * q.M * (C (-a⁻¹) * t))
          = C (-a) * X₀ + (C (-a) * C (-a⁻¹)) * ((q.tag * q.J * q.M) * t) := by ring
      _ = C (-a) * X₀ + (q.tag * q.J * q.M) * t := by rw [hinv, one_mul]
  have hsurj : ∀ R ∈ monics e,
      factor q.tag y h₁ h₂ h q (C (-a) * R) ≠ 0 → R ∈ (vectors m).image A_map := by
    intro R hR hn
    have hRm : monicAt e R := mem_monics.mp hR
    obtain ⟨Y', hy', h₁', _⟩ := Slice.sign_witness (left_ne_zero_of_mul hn)
    obtain ⟨Z', _, h₂', _⟩ := Slice.sign_witness (right_ne_zero_of_mul hn)
    obtain ⟨hd, hj⟩ := IsCoprime.mul_left_iff.mp hvld.clean.pair
    have hjm := (IsCoprime.mul_right_iff.mp hj).2
    obtain ⟨hje,hmd⟩ := tag_shift hvld.clean
    obtain ⟨t, ht⟩ := common_interval hvld.clean.tag_ne hjm
      (Slice.shift_divides hje hvld.first h₁')
      (Slice.shift_divides hmd hvld.second h₂')
    have ht_diff : C (-a) * (R - X₀) = (q.tag * q.J * q.M) * t := by linear_combination ht
    have ht_mem : t ∈ vectors m := by
      have h₀ := g.first
      have hdeg_sub := diff_degree hRm hx0
      have hdeg_ca : (C (-a) * (R - X₀)).degree < (e : WithBot ℕ) := by
        by_cases hz : R - X₀ = 0
        · rw [hz, mul_zero, degree_zero]; exact WithBot.bot_lt_coe e
        · rw [degree_C_mul hna]; exact hdeg_sub
      rw [ht_diff, ← h₀, ← hstep.2] at hdeg_ca
      exact (vector_mul hstep.1.ne_zero).mp (mem_vectors.mpr hdeg_ca)
    refine mem_image.mpr ⟨t, ht_mem, ?_⟩
    apply mul_left_cancel₀ (C_ne_zero.mpr hna)
    rw [hCA t]
    linear_combination -ht_diff
  have hsum :
      (∑ R ∈ Slice.support y e, factor q.tag y h₁ h₂ h q (C (-a) * R)) =
      ∑ t ∈ vectors m,
        if OddGoldbach.rough y (C (-a) * X₀ + (q.tag * q.J * q.M) * t)
        then factor q.tag y h₁ h₂ h q (C (-a) * X₀ + (q.tag * q.J * q.M) * t) else 0 := by
    rw [Slice.support, sum_filter]
    symm
    have hbij :
        (∑ t ∈ vectors m,
          if OddGoldbach.rough y (C (-a) * X₀ + (q.tag * q.J * q.M) * t)
          then factor q.tag y h₁ h₂ h q (C (-a) * X₀ + (q.tag * q.J * q.M) * t) else 0) =
        ∑ R ∈ (vectors m).image A_map,
          if OddGoldbach.rough y R then factor q.tag y h₁ h₂ h q (C (-a) * R) else 0 := by
      rw [sum_image (fun t₁ _ t₂ _ he => hinj he)]
      refine sum_congr rfl fun t _ => ?_
      rw [← hCA t, rough_C_mul hna]
    rw [hbij]
    refine sum_subset hmaps fun R hR hn => ?_
    have hz : factor q.tag y h₁ h₂ h q (C (-a) * R) = 0 :=
      Classical.byContradiction fun he => hn (hsurj R hR he)
    rw [hz]
    simp
  rw [line, hsum, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sum, tagRow]
  refine congrArg norm (sum_congr rfl fun t ht => ?_)
  let fr := q.tagFrame (C (-a) * X₀) Y Z t
  have h₁' := Slice.sign_eq (mul_ne_zero hvld.clean.tag_ne (mem_monics.mp hvld.clean.long).1.ne_zero)
    (hvld.frame_left g.left ht) (hvld.shift_first t) y
  have h₂' := Slice.sign_eq (mul_ne_zero hvld.clean.tag_ne (mem_monics.mp hvld.clean.short).1.ne_zero)
    (hvld.frame_right g.right ht) (hvld.shift_second t) y
  have hz : phase 0 t = 1 := phase_one _ _ rfl
  change ((if OddGoldbach.rough y fr.a then factor q.tag y h₁ h₂ h q fr.a else 0 : ℝ) : ℂ) = _
  rw [factor, h₁', h₂', hz]
  by_cases ha' : OddGoldbach.rough y fr.a <;>
    by_cases hb' : OddGoldbach.rough y fr.c₁ <;>
    by_cases hc' : OddGoldbach.rough y fr.c₂ <;>
    simp only [fr, C_neg, neg_mul] at ha' hb' hc' ⊢ <;>
    simp [ha', hb', hc']


end DswLeastPrime.Mark
end
end

/-! ## Retain -/
section
/- Adapted from Conjectures.Goldbach.DswLeastPrimeSignedBand.DoubleRow
and Conjectures.Goldbach.FfsumOdd.SliceTail in goldbach-proofs. -/
open OddCarrier Polynomial Finset Filter
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace DswLeastPrime.Mark
open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound
variable [τ : TagChoice baseChar]


omit τ in
theorem charge_nonneg (y : ℕ) (h : Poly) :
    0 ≤ (OddGoldbach.avoid y h) ^ 2 * (y : ℝ) / euler 1 := by
  have := euler_pos 1
  positivity

theorem selected_mass {v u' w' h₁ h₂ y : ℕ} {h : Poly} {X Y Z : Duo → Poly} {S : Finset Duo}
    (hy : 1 ≤ y)
    (hS : ∀ q ∈ S, q.TagValid h (X q) (Y q) (Z q) v u' w' h₁ h₂ y y) :
    ∑ q ∈ S, triMass y (q.tagTests y (X q) (Y q) (Z q)) ≤
      ((OddGoldbach.avoid y h) ^ 2 * (y : ℝ) / euler 1) * ∑ q ∈ S, Slice.correction y q := by
  have he_pos := euler_pos y
  have he1_pos := euler_pos 1
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hinv_e : 1 / euler y ≤ (y : ℝ) / euler 1 := by
    rw [div_le_div_iff₀ he_pos he1_pos, one_mul]
    exact euler_floor hy
  have hpt : ∀ q ∈ S,
      triMass y (q.tagTests y (X q) (Y q) (Z q)) ≤
        ((OddGoldbach.avoid y h) ^ 2 * (y : ℝ) / euler 1) * Slice.correction y q := by
    intro q hq
    have hvq := hS q hq
    rw [Slice.correction, ite_eq_right hvq.clean.distinct.symm]
    have htri := hvq.tri_product
    have hav_eq : euler y ^ 3 * singular y h ^ 2 = (OddGoldbach.avoid y h) ^ 2 / euler y := by
      rw [avoid_eq y h]
      field_simp
    rw [hav_eq] at htri
    refine htri.trans (mul_le_mul_of_nonneg_right ?_ (duoExtra_nonneg _ _ _))
    calc
      (OddGoldbach.avoid y h) ^ 2 / euler y
          = (OddGoldbach.avoid y h) ^ 2 * (1 / euler y) := by ring
      _ ≤ (OddGoldbach.avoid y h) ^ 2 * ((y : ℝ) / euler 1) :=
            mul_le_mul_of_nonneg_left hinv_e (sq_nonneg _)
      _ = (OddGoldbach.avoid y h) ^ 2 * (y : ℝ) / euler 1 := by ring
  exact (sum_le_sum hpt).trans_eq (mul_sum _ _ _).symm

theorem retain {a : 𝓚} (ha : a ≠ 0) {v u' w' m e h₁ h₂ y : ℕ} {h : Poly}
    {η ξ : ℝ} (g : Fits τ.len v w' u' e h₁ h₂ m)
    (hy : 1 ≤ y)
    (est : TaggedEstimate v u' w' m h₁ h₂ y y η ξ) (hη : 0 ≤ η) :
    ∑ q ∈ (Slice.rows y v w' u' h).filter (usable a y v w' u' e h₁ h₂ h),
      line q.tag a y h₁ h₂ e h q ≤
      (𝓺 : ℝ) ^ m * (((OddGoldbach.avoid y h)^2 * (y:ℝ) / euler 1) *
        ∑ q ∈ (Slice.rows y v w' u' h).filter (usable a y v w' u' e h₁ h₂ h), Slice.correction y q) * η +
        (𝓺 : ℝ) ^ (m + 2 * v + u' + w') * ξ := by
  let T := (Slice.rows y v w' u' h).filter (usable a y v w' u' e h₁ h₂ h)
  have ht : ∀ q ∈ T, ∃ X Y Z, monicAt e X ∧ q.TagValid h (C (-a) * X) Y Z v u' w' h₁ h₂ y y :=
    fun q hq => (mem_filter.mp hq).2
  choose! X Y Z hXYZ using ht
  have hh : ∀ q ∈ T, q.TagValid h (C (-a) * X q) (Y q) (Z q) v u' w' h₁ h₂ y y :=
    fun q hq => (hXYZ q hq).2
  have hb := est (X := fun q => C (-a) * X q) (Y := Y) (Z := Z) hh (fun _ => 0)
  rw [sum_congr rfl fun q hq => (line_eq ha g (hh q hq) (hXYZ q hq).1).symm] at hb
  have hm := selected_mass hy hh
  exact hb.trans (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (by positivity)) hη) le_rfl)

end DswLeastPrime.Mark
end
end

/-! ## Hit -/
section
/- Adapted from Conjectures.Goldbach.DswLeastPrimeSignedBand.DoubleRow
and Conjectures.Goldbach.FfsumOdd.SliceTail in goldbach-proofs. -/
open OddCarrier Polynomial Finset Filter
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace DswLeastPrime.Mark
open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound

theorem hit_count {a : 𝓚} (ha : a ≠ 0) {h E P : Poly} (he : IsCoprime E h) (e y : ℕ)
    (hi : P ≠ 0) (hy : y ≤ P.natDegree) :
    ((monics e).filter fun X => P ∣ h - E * (C (-a) * X)).card ≤ 𝓺 ^ (e - y) := by
  have hna : -a ≠ 0 := neg_ne_zero.mpr ha
  let T := (monics e).filter fun X => P ∣ h - E * (C (-a) * X)
  by_cases hn : T.Nonempty
  · obtain ⟨A, hA⟩ := hn
    obtain ⟨hm, hd⟩ := mem_filter.mp hA
    have hcE : IsCoprime P E := by
      obtain ⟨u,v,hc⟩ := he
      obtain ⟨b,hb⟩ := hd
      exact ⟨v*b,u+v*(C (-a)*A),by linear_combination hc - v*hb⟩
    have hcu : IsCoprime P (C (-a)) := ⟨0, C (-a)⁻¹, by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hna, C_1]⟩
    have hc : IsCoprime P (E * C (-a)) := hcE.mul_right hcu
    have hs : T ⊆ (vectors (e - y)).image (fun t => A + P * t) := by
      intro X hx
      obtain ⟨hx, hp⟩ := mem_filter.mp hx
      have hq : P ∣ (E * C (-a)) * (X - A) := by
        rw [show (E * C (-a)) * (X - A) = (h - E * (C (-a) * A)) - (h - E * (C (-a) * X)) by ring]
        exact dvd_sub hd hp
      obtain ⟨t, ht⟩ := hc.dvd_of_dvd_mul_left hq
      refine mem_image.mpr ⟨t, ?_, by rw [← ht]; ring⟩
      have hl := diff_degree (N := e) (mem_monics.mp hx) (mem_monics.mp hm)
      rw [ht] at hl
      exact (vector_mul hi).mp (vector_raise (mem_vectors.mpr hl) (by omega))
    exact (card_le_card hs).trans (card_image_le.trans_eq (card_vectors _))
  · change T.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
    exact Nat.zero_le _


def hits (T : Poly) (a : 𝓚) (y e : ℕ) (h E H : Poly) : Finset Poly :=
  (monics e).filter fun X => ∃ P ∈ factors H, y < P.natDegree ∧ T*P ∣ h - E * (C (-a) * X)

def trouble (T : Poly) (a : 𝓚) (y e : ℕ) (h E D : Poly) : Finset Poly :=
  hits T a y e h E (Slice.mask h E D) ∪ hits T a y e h D (Slice.mask h E D)

theorem hits_count {a : 𝓚} (ha : a ≠ 0) {h E H : Poly} (he : IsCoprime E h) (hh : H ≠ 0)
    (e y : ℕ) {t : ℕ} {T : Poly} (ht : monicAt t T) : (hits T a y e h E H).card ≤ H.natDegree * 𝓺 ^ (e - (t+y)) := by
  let S := (factors H).filter fun P => y < P.natDegree
  have hsub : hits T a y e h E H ⊆ S.biUnion (fun P => (monics e).filter fun X => T*P ∣ h - E * (C (-a) * X)) := by
    intro X hx
    obtain ⟨hx, P, hp, hy, hd⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨P, mem_filter.mpr ⟨hp, hy⟩, mem_filter.mpr ⟨hx, hd⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (g := fun _ => 𝓺 ^ (e - (t+y))) fun P hp => ?_).trans ?_
  · obtain ⟨hP, hy⟩ := mem_filter.mp hp
    have hp := ((mem_factors hh).mp hP).2.1.ne_zero
    exact hit_count ha he e (t+y) (mul_ne_zero ht.1.ne_zero hp)
      (by rw [natDegree_mul ht.1.ne_zero hp,ht.2]; omega)
  · rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_le_card (filter_subset _ _)).trans (factors_card hh))

theorem hit {y e u' degY : ℕ} {a : 𝓚} {h E H X J T Y : Poly}
    (hj : J ∈ Slice.marks y u' h) (hx : X ∈ Slice.support y e)
    (hh : H ≠ 0) (hy : monicAt degY Y)
    (he : E*(C (-a)*X)+T*J*Y=h) (hr : OddGoldbach.rough y Y)
    (hc : ¬ IsCoprime (J*Y) H) :
    X ∈ hits T a y e h E H := by
  have he' : h - E * (C (-a) * X) = T * (J * Y) := by linear_combination -he
  have hm := (Slice.marks_monic hj).1.mul hy.1
  obtain ⟨P, hp, hd⟩ := shared_factor hm hc
  obtain ⟨hpm, hpi, hpd⟩ := (mem_factors hm.ne_zero).mp hp
  have hl : y < P.natDegree := lt_of_not_ge fun hle =>
    ((Slice.marks_rough hj).mul hr) P (mem_primeSet.mpr ⟨hpm, hpi, hle⟩) hpd
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1, P, (mem_factors hh).mpr ⟨hpm, hpi, hd⟩, hl,
    by rw [he']; exact mul_dvd_mul_left _ hpd⟩

theorem trouble_count {n v : ℕ} {a : 𝓚} (ha : a ≠ 0) {h E D : Poly}
    (hh0 : h ≠ 0) (hh_deg : h.natDegree ≤ n) (he : E ∈ Slice.outer v h) (hd : D ∈ Slice.outer v h)
    (hv : v ≤ n) (e y : ℕ) {t : ℕ} {T : Poly} (htm : monicAt t T) (hn : E ≠ D) :
    (trouble T a y e h E D).card ≤ 8 * n * 𝓺 ^ (e - (t+y)) := by
  have hh := Slice.mask_ne hh0 he hd hn
  have ht := Nat.mul_le_mul_right (𝓺 ^ (e - (t+y))) (mask_degree_general hh_deg he hd hv)
  refine (card_union_le _ _).trans ((Nat.add_le_add
    ((hits_count ha (mem_filter.mp he).2 hh e y htm).trans ht)
    ((hits_count ha (mem_filter.mp hd).2 hh e y htm).trans ht)).trans ?_)
  rw [← add_mul, show 4 * n + 4 * n = 8 * n by omega]


end DswLeastPrime.Mark
end
end

/-! ## Clear -/
section
/- Adapted from Conjectures.Goldbach.DswLeastPrimeSignedBand.DoubleRow
and Conjectures.Goldbach.FfsumOdd.SliceTail in goldbach-proofs. -/
open OddCarrier Polynomial Finset Filter
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace DswLeastPrime.Mark
open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound
variable [τ : TagChoice baseChar]


omit τ in
theorem separate {F X E D T U V : Poly}
    (hl : E*X+T*U=F) (hr : D*X+T*V=F)
    (hc : IsCoprime U (Slice.mask F E D)) : IsCoprime U V := by
  have he : F*(E-D)=T*(E*V-D*U) := by linear_combination D*hl-E*hr
  have hu := (IsCoprime.mul_right_iff.mp hc).2
  rw [he] at hu
  obtain ⟨a,b,hb⟩ := (IsCoprime.mul_right_iff.mp hu).2
  exact ⟨a-b*D,b*E,by linear_combination hb⟩

variable {y v w u e h₁ h₂ : ℕ} {F X Y Z : Poly} {q : Duo}

open UniqueFactorizationMonoid OddGoldbach.Critical.Slice
theorem make_valid (hq : q ∈ rows y v w u F) (hv : y < v) (hne : q.E ≠ q.D)
    (hl' : IsCoprime (q.J*Y) (mask F q.E q.D))
    (hr' : IsCoprime (q.M*Z) (mask F q.E q.D))
    (ht : q.tag ∈ primes τ.len) (htd : q.tag ∣ q.E-q.D)
    (hcan : τ.recover (q.tag*q.M) = q.tag) (hyt : y < τ.len)
    (htv : τ.len ≤ v) (hvu : v ≤ u+τ.len)
    (hy : monicAt h₁ Y) (hz : monicAt h₂ Z)
    (hl : q.E*X+q.tag*q.J*Y=F) (hr : q.D*X+q.tag*q.M*Z=F) :
    q.TagValid F X Y Z v u w h₁ h₂ y y := by
  obtain ⟨he,hd,hj,hm⟩ := mem_rows.mp hq
  obtain ⟨hu,_,hdz⟩ := outer_coprime he hd hne
  have ht' := separate (T := q.tag) (U := q.J*Y) (V := q.M*Z) (X := X)
      (by rw [← mul_assoc]; exact hl) (by rw [← mul_assoc]; exact hr) hl'
  have hjm : IsCoprime q.J q.M := (IsCoprime.mul_right_iff.mp
    (IsCoprime.mul_left_iff.mp ht').1).1
  have hmy : IsCoprime Y q.M := (IsCoprime.mul_right_iff.mp
    (IsCoprime.mul_left_iff.mp ht').2).1
  unfold mask at hl' hr'
  obtain ⟨hj',hy'⟩ := IsCoprime.mul_left_iff.mp hl'
  have hm' := (IsCoprime.mul_left_iff.mp hr').1
  obtain ⟨hj'',hjF⟩ := IsCoprime.mul_right_iff.mp hj'
  obtain ⟨hje,hjd⟩ := IsCoprime.mul_right_iff.mp hj''
  have hye := (IsCoprime.mul_right_iff.mp (IsCoprime.mul_right_iff.mp hy').1).1
  have hmd := (IsCoprime.mul_right_iff.mp (IsCoprime.mul_right_iff.mp hm').1).2
  have hs : Squarefree q.J := (squarefree_iff_nodup_normalizedFactors
    (marks_monic hj).1.ne_zero).mpr (Pattern.Degree.mem_modelSet.mp
      (mem_filter.mp hj).1).2.2.2
  have hdp := (mem_filter.mp hd).1
  have hep := (mem_filter.mp he).1
  exact ⟨⟨⟨hdp,hep,mem_monics.mpr (marks_monic hm),mem_monics.mpr (marks_monic hj),hne,
    (hu.symm.mul_right hmd.symm).mul_left (hje.mul_right hjm),hdz.mul_left hjF⟩,ht,htd,hcan,htv,hvu⟩,
    hl,hr,hy,hz,
    squarefree_mul_iff.mpr ⟨hjd.symm.isRelPrime,(mem_primes.mp hdp).2.1.squarefree,hs⟩,
    (Pick.prime_rough hdp hv).mul (marks_rough hj),
    (Pick.prime_rough hep hv).mul (marks_rough hm),
    ((Pick.prime_rough ht hyt).mul (marks_rough hj)).mul (marks_rough hm),(hye.mul_right hmy).symm⟩

end DswLeastPrime.Mark
end
end

/-! ## Weight -/
section
/- Adapted from Conjectures.Goldbach.DswLeastPrimeSignedBand.DoubleRow
and Conjectures.Goldbach.FfsumOdd.SliceTail in goldbach-proofs. -/
open OddCarrier Polynomial Finset Filter
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace DswLeastPrime.Mark
open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound

theorem marked_sum {n y e v u' degY Q : ℕ} {a : 𝓚} {h E X : Poly}
    {T : Poly} (ht : T ≠ 0) (hh_deg : h.natDegree ≤ n) (hE : E ∈ Slice.outer v h)
    (hx : X ∈ Slice.support y e) (hl : v + e ≤ n) (hQ : n / (y + 1) ≤ Q) :
    ∑ J ∈ Slice.marks y u' h, |Slice.sign y degY h E (T*J) (C (-a) * X)| ≤ (2 : ℝ) ^ Q := by
  let S := (Slice.marks y u' h).filter fun J => Slice.sign y degY h E (T*J) (C (-a) * X) ≠ 0
  have hd : (h - E * (C (-a) * X)).natDegree ≤ n := by
    have h1 : (E * (C (-a) * X)).natDegree ≤ n := by
      refine natDegree_mul_le.trans ?_
      have h2 : (C (-a) * X).natDegree ≤ e :=
        natDegree_C_mul_le (-a) X |>.trans (mem_monics.mp (mem_filter.mp hx).1).2.le
      have h3 : E.natDegree = v := (Slice.outer_monic hE).2
      omega
    exact (natDegree_sub_le _ _).trans (max_le hh_deg h1)
  have hc : S.card ≤ 2 ^ Q := by
    refine (rough_divisors (a := y) (residual_ne_A hE) ?_).trans
      (Nat.pow_le_pow_right (by decide) ((Nat.div_le_div_right hd).trans hQ))
    intro J hj
    obtain ⟨hj, hs⟩ := mem_filter.mp hj
    obtain ⟨Y, _, he, _⟩ := Slice.sign_witness hs
    exact ⟨(Slice.marks_monic hj).1, ⟨T*Y, by linear_combination -he⟩, Slice.marks_rough hj⟩
  calc
    _ = ∑ J ∈ S, |Slice.sign y degY h E (T*J) (C (-a) * X)| := by
      symm
      refine sum_subset (filter_subset _ _) fun J hj hn => ?_
      have hz : Slice.sign y degY h E (T*J) (C (-a) * X) = 0 :=
        Classical.byContradiction fun he => hn (mem_filter.mpr ⟨hj, he⟩)
      exact abs_eq_zero.mpr hz
    _ ≤ ∑ _J ∈ S, (1 : ℝ) := sum_le_sum fun J hj =>
      Slice.sign_bound y degY h E (C (-a) * X) (mul_ne_zero ht (Slice.marks_monic (mem_filter.mp hj).1).1.ne_zero)
    _ ≤ (2 : ℝ) ^ Q := by rw [sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hc

theorem marked_pair {n y e v w' u' h₁ h₂ Q : ℕ} {a : 𝓚} {h E D X : Poly}
    {T : Poly} (ht : T ≠ 0) (hh_deg : h.natDegree ≤ n) (hE : E ∈ Slice.outer v h) (hD : D ∈ Slice.outer v h)
    (hx : X ∈ Slice.support y e) (hl : v + e ≤ n) (hQ : n / (y + 1) ≤ Q) :
    ∑ J ∈ Slice.marks y w' h, ∑ M ∈ Slice.marks y u' h,
      |factor T y h₁ h₂ h ⟨D, J, E, M⟩ (C (-a) * X)| ≤ ((2 : ℝ) ^ Q) ^ 2 := by
  simp only [factor, abs_mul, ← mul_sum, ← sum_mul, sq]
  exact mul_le_mul (marked_sum ht hh_deg hE hx hl hQ) (marked_sum ht hh_deg hD hx hl hQ)
    (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)


theorem restrict_bound {n y e v w u h₁ h₂ Q : ℕ} {a : 𝓚} {h E D T : Poly}
    (ht : T ≠ 0) (hh_deg : h.natDegree ≤ n)
    (hE : E ∈ Slice.outer v h) (hD : D ∈ Slice.outer v h)
    (hl : v + e ≤ n) (hQ : n / (y + 1) ≤ Q)
    (S : Finset Poly) :
    (∑ J ∈ Slice.marks y w h, ∑ M ∈ Slice.marks y u h, ∑ X ∈ Slice.support y e ∩ S,
      |factor T y h₁ h₂ h ⟨D, J, E, M⟩ (C (-a) * X)|) ≤
        (S.card : ℝ) * ((2 : ℝ) ^ Q)^2 := by
  have hs := sum_le_sum (s := Slice.support y e ∩ S) (fun X hx =>
    marked_pair (a := a) (w' := w) (u' := u) (h₁ := h₁) (h₂ := h₂)
      ht hh_deg hE hD (mem_inter.mp hx).1 hl hQ)
  rw [sum_comm, sum_const, nsmul_eq_mul] at hs
  refine le_trans ?_ (hs.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card inter_subset_right)) (by positivity)))
  exact le_of_eq (sum_congr rfl fun _ _ => sum_comm)

end DswLeastPrime.Mark
end
end

/-! ## Reject -/
section
/- Adapted from Conjectures.Goldbach.DswLeastPrimeSignedBand.DoubleRow
and Conjectures.Goldbach.FfsumOdd.SliceTail in goldbach-proofs. -/
open OddCarrier Polynomial Finset Filter
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace DswLeastPrime.Mark
open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound
variable [τ : TagChoice baseChar]


def ready (L : Poly → Poly) (t : ℕ) (T : Poly) (q : Duo) : Prop :=
  q.E ≠ q.D ∧ T ∈ primes t ∧ T ∣ q.E-q.D ∧ L (T*q.M) = T

theorem bad_point {y v w u e h₁ h₂ : ℕ} {a : 𝓚} {h X : Poly} {q : Duo}
    (hh0 : h ≠ 0) (hq : q ∈ Slice.rows y v w u h)
    (hyt : y < τ.len) (htv : τ.len ≤ v) (hvu : v ≤ u+τ.len)
    (hx : X ∈ Slice.support y e) (hg : factor q.tag y h₁ h₂ h q (C (-a) * X) ≠ 0)
    (ha : ready τ.recover τ.len q.tag q)
    (hb : ¬ usable a y v w u e h₁ h₂ h q) :
    X ∈ trouble q.tag a y e h q.E q.D := by
  obtain ⟨hn,ht,htd,hcan⟩ := ha
  obtain ⟨he, hd, hj, hm⟩ := Slice.mem_rows.mp hq
  have hne := Slice.mask_ne hh0 he hd hn
  obtain ⟨Y,hy,hl,hY⟩ := Slice.sign_witness (left_ne_zero_of_mul hg)
  obtain ⟨Z,hz,hr,hZ⟩ := Slice.sign_witness (right_ne_zero_of_mul hg)
  by_cases hc : IsCoprime (q.J*Y) (Slice.mask h q.E q.D)
  · by_cases hc' : IsCoprime (q.M*Z) (Slice.mask h q.E q.D)
    · exact (hb ⟨X,Y,Z,mem_monics.mp (mem_filter.mp hx).1,
        make_valid hq (by omega) hn hc hc' ht htd hcan hyt htv hvu hy hz hl hr⟩).elim
    · exact mem_union_right _ (hit hm hx hne hz hr hZ hc')
  · exact mem_union_left _ (hit hj hx hne hy hl hY hc)

def rejected (a : 𝓚) (y v w u e h₁ h₂ : ℕ) (h : Poly) (q : Duo) : ℝ :=
  if ready τ.recover τ.len q.tag q ∧ ¬ usable a y v w u e h₁ h₂ h q then
    line q.tag a y h₁ h₂ e h q else 0

theorem rejected_point {y v w u e h₁ h₂ : ℕ} {a : 𝓚} {h : Poly} {q : Duo}
    (hh0 : h ≠ 0) (hq : q ∈ Slice.rows y v w u h)
    (hyt : y < τ.len) (htv : τ.len ≤ v) (hvu : v ≤ u+τ.len) :
    rejected a y v w u e h₁ h₂ h q ≤
      ∑ X ∈ Slice.support y e ∩ trouble q.tag a y e h q.E q.D,
        |factor q.tag y h₁ h₂ h q (C (-a) * X)| := by
  unfold rejected
  split
  · rename_i hb
    refine (abs_sum_le_sum_abs _ _).trans_eq ?_
    symm
    refine sum_subset inter_subset_left fun X hx hn => ?_
    exact abs_eq_zero.mpr (Classical.byContradiction fun hh =>
      hn (mem_inter.mpr ⟨hx, bad_point hh0 hq hyt htv hvu hx hh hb.1 hb.2⟩))
  · exact sum_nonneg fun _ _ => abs_nonneg _

theorem rejected_fixed {n y e v w u h₁ h₂ Q : ℕ} {a : 𝓚} (ha : a ≠ 0) {h E D : Poly}
    (hh0 : h ≠ 0) (hh_deg : h.natDegree ≤ n) (hyt : y < τ.len)
    (htv : τ.len ≤ v) (hvu : v ≤ u+τ.len)
    (hl : v + e ≤ n) (hQ : n / (y + 1) ≤ Q)
    (hE : E ∈ Slice.outer v h) (hD : D ∈ Slice.outer v h) :
    (∑ J ∈ Slice.marks y w h, ∑ M ∈ Slice.marks y u h,
      rejected a y v w u e h₁ h₂ h ⟨D,J,E,M⟩) ≤
      8 * (n : ℝ) * (𝓺:ℝ) ^ (e - (τ.len+y)) * ((2 : ℝ) ^ Q)^2 := by
  by_cases hr : E ≠ D ∧ τ.choose E D ∈ primes τ.len
  · have hm := mem_monics.mp (mem_filter.mp hr.2).1
    refine (sum_le_sum fun J hJ => sum_le_sum fun M hM =>
      rejected_point hh0 (Slice.mem_rows.mpr ⟨hE,hD,hJ,hM⟩ :
        (⟨D,J,E,M⟩ : Duo) ∈ Slice.rows y v w u h) hyt htv hvu).trans ?_
    refine (restrict_bound (a := a) (w := w) (u := u) (h₁ := h₁) (h₂ := h₂)
      hm.1.ne_zero hh_deg hE hD hl hQ (trouble (τ.choose E D) a y e h E D)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast trouble_count ha hh0 hh_deg hE hD (by omega) e y hm hr.1
  have hz (J M : Poly) : rejected a y v w u e h₁ h₂ h ⟨D,J,E,M⟩ = 0 := by
    unfold rejected
    exact ite_eq_right (fun hq => hr ⟨hq.1.1,hq.1.2.1⟩)
  simp only [hz,sum_const_zero]
  positivity

theorem reject {n y e v w u h₁ h₂ Q : ℕ} {a : 𝓚} (ha : a ≠ 0) {h : Poly}
    (hh0 : h ≠ 0) (hh_deg : h.natDegree ≤ n) (hyt : y < τ.len)
    (htv : τ.len ≤ v) (hvu : v ≤ u+τ.len)
    (hl : v+e ≤ n) (he : τ.len+y ≤ e) (hQ : n / (y + 1) ≤ Q) :
    (∑ q ∈ Slice.rows y v w u h, rejected a y v w u e h₁ h₂ h q) ≤
      (𝓺:ℝ) ^ (2*v+e-(τ.len+y)) * (8 * (n : ℝ) * ((2 : ℝ) ^ Q)^2) := by
  rw [Slice.sum_rows]
  refine (sum_le_sum fun E hE => sum_le_sum fun D hD =>
    rejected_fixed ha hh0 hh_deg hyt htv hvu hl hQ hE hD).trans ?_
  rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul]
  have ho : ((Slice.outer v h).card:ℝ) ≤ (𝓺:ℝ)^v := by exact_mod_cast Slice.outer_size v h
  refine (mul_le_mul ho (mul_le_mul_of_nonneg_right ho (by positivity))
    (by positivity) (by positivity)).trans_eq ?_
  rw [show 2*v+e-(τ.len+y) = v+v+(e-(τ.len+y)) by omega,pow_add,pow_add]
  ring

end DswLeastPrime.Mark
end
end

/-! ## Diagonal -/
section
/- Adapted from Conjectures.Goldbach.DswLeastPrimeSignedBand.DoubleRow
and Conjectures.Goldbach.FfsumOdd.SliceTail in goldbach-proofs. -/
open OddCarrier Polynomial Finset Filter
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace DswLeastPrime.Mark
open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound


theorem diag_point {y e h₁ h₂ : ℕ} {a : 𝓚} {h T : Poly} (q : Duo) :
    line T a y h₁ h₂ e h q ≤
    ∑ X ∈ Slice.support y e ∩ ((monics e).filter fun X => T ∣ h - q.E * (C (-a) * X)),
      |factor T y h₁ h₂ h q (C (-a) * X)| := by
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  symm
  refine sum_subset inter_subset_left fun X hx hn => abs_eq_zero.mpr ?_
  by_contra hg
  obtain ⟨Y,_,he,_⟩ := Slice.sign_witness (left_ne_zero_of_mul hg)
  exact hn (mem_inter.mpr ⟨hx,mem_filter.mpr ⟨(mem_filter.mp hx).1,
    ⟨q.J*Y,by linear_combination -he⟩⟩⟩)

theorem diag_fixed {n y e t v w u h₁ h₂ Q : ℕ} {a : 𝓚} (ha : a ≠ 0) {h E T : Poly}
    (hh_deg : h.natDegree ≤ n) (hl : v+e ≤ n) (hQ : n / (y + 1) ≤ Q)
    (hE : E ∈ Slice.outer v h) (ht : T ∈ Slice.outer t h) :
    (∑ J ∈ Slice.marks y w h, ∑ M ∈ Slice.marks y u h,
      line T a y h₁ h₂ e h ⟨E,J,E,M⟩) ≤
      (𝓺:ℝ) ^ (e-t) * ((2 : ℝ) ^ Q)^2 := by
  have hm := Slice.outer_monic ht
  refine (sum_le_sum fun J _ => sum_le_sum fun M _ => diag_point ⟨E,J,E,M⟩).trans ?_
  refine (restrict_bound (a := a) (w := w) (u := u) (h₁ := h₁) (h₂ := h₂)
    hm.1.ne_zero hh_deg hE hE hl hQ ((monics e).filter fun X => T ∣ h - E * (C (-a) * X))).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast hit_count ha (mem_filter.mp hE).2 e t hm.1.ne_zero hm.2.ge

theorem diag_total {n y e t v w u h₁ h₂ Q : ℕ} {a : 𝓚} (ha : a ≠ 0) {h : Poly}
    (hh_deg : h.natDegree ≤ n) (hl : v+e ≤ n)
    (ht : t+y ≤ v) (he : t ≤ e) (hQ : n / (y + 1) ≤ Q) :
    (∑ T ∈ Slice.outer t h, ∑ q ∈ Slice.rows y v w u h,
      if q.D = q.E then line T a y h₁ h₂ e h q else 0) ≤
      (𝓺:ℝ) ^ (2*v+e-(t+y)) * ((2 : ℝ) ^ Q)^2 := by
  have hf (T : Poly) (hT : T ∈ Slice.outer t h) :
      (∑ q ∈ Slice.rows y v w u h, if q.D = q.E then line T a y h₁ h₂ e h q else 0) ≤
        (𝓺:ℝ)^v * ((𝓺:ℝ) ^ (e-t) * ((2 : ℝ) ^ Q)^2) := by
    rw [Slice.sum_rows]
    have hs (E : Poly) (hE : E ∈ Slice.outer v h) :
        (∑ D ∈ Slice.outer v h, ∑ J ∈ Slice.marks y w h, ∑ M ∈ Slice.marks y u h,
          if D=E then line T a y h₁ h₂ e h ⟨D,J,E,M⟩ else 0) ≤
        (𝓺:ℝ) ^ (e-t) * ((2 : ℝ)^Q)^2 := by
      rw [sum_eq_single_of_mem E hE]
      · simp only [ite_true]
        exact diag_fixed ha hh_deg hl hQ hE hT
      intro D _ hn
      simp [hn]
    refine (sum_le_sum hs).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Slice.outer_size v h) (by positivity)
  refine (sum_le_sum hf).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have ho : ((Slice.outer t h).card:ℝ) ≤ (𝓺:ℝ)^t := by exact_mod_cast Slice.outer_size t h
  refine (mul_le_mul_of_nonneg_right ho (by positivity)).trans ?_
  rw [← mul_assoc,← mul_assoc,← pow_add,← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (by exact_mod_cast order_pos : 1 ≤ (𝓺:ℝ)) (by omega)) (by positivity)

end DswLeastPrime.Mark
end
end

/-! ## Index -/
section
/- Adapted from Conjectures.Goldbach.DswLeastPrimeSignedBand.DoubleRow
and Conjectures.Goldbach.FfsumOdd.SliceTail in goldbach-proofs. -/
open OddCarrier Polynomial Finset Filter
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace DswLeastPrime.Mark
open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound


/-- Enumerate large prime divisors independently of the degree t.
This allows disjoint summation of the local-density terms. -/
def pool (d : ℕ) (E D : Poly) : Finset Poly :=
  (factors (E-D)).filter fun P => d < P.natDegree

def atIndex (d i : ℕ) (E D : Poly) : Poly :=
  if hi : i < Fintype.card ↥(pool d E D) then
    ((Fintype.equivFin ↥(pool d E D)).symm ⟨i,hi⟩).val
  else 0

abbrev selector (L : Poly → Poly) (d i t : ℕ) : TagChoice baseChar :=
  ⟨t, atIndex d i, L⟩

theorem pool_size {d v K : ℕ} {E D h : Poly}
    (he : E ∈ Slice.outer v h) (hd : D ∈ Slice.outer v h)
    (hne : E ≠ D) (hk : v/(d+1) ≤ K) : (pool d E D).card ≤ 2^K := by
  have hn := sub_ne_zero.mpr hne
  have hs : (E-D).natDegree ≤ v := (natDegree_sub_le _ _).trans (max_le
    (Slice.outer_monic he).2.le (Slice.outer_monic hd).2.le)
  refine (rough_divisors (a := d) hn ?_).trans (Nat.pow_le_pow_right
    (by decide) ((Nat.div_le_div_right hs).trans hk))
  intro P hP
  obtain ⟨hp,hp'⟩ := mem_filter.mp hP
  obtain ⟨hm,hi,hpd⟩ := (mem_factors hn).mp hp
  exact ⟨hm,hpd,Pick.prime_rough (mem_primes.mpr ⟨hm,hi,rfl⟩) hp'⟩

theorem pool_image {d v K t : ℕ} {E D h P : Poly}
    (he : E ∈ Slice.outer v h) (hd : D ∈ Slice.outer v h)
    (hne : E ≠ D) (hk : v/(d+1) ≤ K) (ht : d < t)
    (hp : P ∈ primes t) (hdv : P ∣ E-D) :
    P ∈ (range (2^K)).image (fun i => atIndex d i E D) := by
  obtain ⟨hm,hi,hpd⟩ := mem_primes.mp hp
  have hP : P ∈ pool d E D := mem_filter.mpr
    ⟨(mem_factors (sub_ne_zero.mpr hne)).mpr ⟨hm,hi,hdv⟩,by rwa [hpd]⟩
  let i := Fintype.equivFin ↥(pool d E D) ⟨P,hP⟩
  have hs : Fintype.card ↥(pool d E D) ≤ 2^K := by
    rw [Fintype.card_coe]
    exact pool_size he hd hne hk
  refine mem_image.mpr ⟨i.val,mem_range.mpr (i.isLt.trans_le hs),?_⟩
  rw [atIndex,dite_eq_left i.isLt]
  exact congrArg Subtype.val ((Fintype.equivFin ↥(pool d E D)).symm_apply_apply ⟨P,hP⟩)

def active (L : Poly → Poly) (t : ℕ) (a : 𝓚) (y h₁ h₂ e : ℕ)
    (h : Poly) (q : Duo) (T : Poly) : ℝ :=
  if ready L t T q then line T a y h₁ h₂ e h q else 0

theorem active_nonneg (L : Poly → Poly) (t : ℕ) (a : 𝓚) (y h₁ h₂ e : ℕ)
    (h : Poly) (q : Duo) (T : Poly) :
    0 ≤ active L t a y h₁ h₂ e h q T := by
  unfold active
  split
  · exact abs_nonneg _
  · exact le_rfl

theorem group_indices {d v y t K w u : ℕ} {q : Duo} {h : Poly}
    (hq : q ∈ Slice.rows y v w u h) (hk : v/(d+1) ≤ K) (ht : d < t)
    (L : Poly → Poly) (a : 𝓚) (h₁ h₂ e : ℕ) :
    (∑ T ∈ Slice.outer t h, active L t a y h₁ h₂ e h q T) ≤
      ∑ i ∈ range (2^K), active L t a y h₁ h₂ e h q (atIndex d i q.E q.D) := by
  let f := active L t a y h₁ h₂ e h q
  let g := fun i => atIndex d i q.E q.D
  let S := (Slice.outer t h).filter fun T => ready L t T q
  have hs : S ⊆ (range (2^K)).image g := by
    intro T hT
    obtain ⟨he,hd,_,_⟩ := Slice.mem_rows.mp hq
    obtain ⟨_,hn,hp,hpd,_⟩ := mem_filter.mp hT
    exact pool_image he hd hn hk ht hp hpd
  have hs' : ∑ T ∈ S, f T = ∑ T ∈ Slice.outer t h, f T := by
    refine sum_subset (filter_subset _ _) fun T hT hn => ?_
    exact ite_eq_right (fun hp => hn (mem_filter.mpr ⟨hT,hp⟩))
  have hn (T : Poly) : 0 ≤ f T := active_nonneg _ _ _ _ _ _ _ _ _ _
  refine hs'.symm.le.trans ?_
  exact (sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => hn x)).trans
    (sum_image_le_of_nonneg fun x _ => hn x)

end DswLeastPrime.Mark
end
end
