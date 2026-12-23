import Conjectures.TriangleLogSaving.Fb13.FBBase

noncomputable section
namespace FB
open scoped Classical
open Finset Filter
open Real (log exp)

private def qWin (n : ℕ) := (range n).filter fun q => n < 2*q ∧ 4*q ≤ 3*n
private abbrev qRough (n x : ℕ) : Prop :=
  ∀ p ∈ Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
private def qR (n : ℕ) := (qWin n).filter fun q => Nat.Prime q ∧ qRough n (n-q)
private def qD (n : ℕ) := (qR n).filter fun q => ¬ Nat.Prime (n-q)
private def qBelow (n c : ℕ) := (qD n).filter fun q => (n-q).minFac < c
private def qNear (β ε : ℝ) (n : ℕ) : Prop :=
  (qR n).Nonempty ∧ ∃ p ∈ Icc 2 n, Nat.Prime p ∧
    4 * (qBelow n p).card < (qR n).card ∧
    (qR n).card ≤ 4 * ((qD n).filter fun q => (n-q).minFac ≤ p).card ∧
    |log n * (log p / log n - center) - β| ≤ ε

private theorem qWin_bounds {n q : ℕ} (hq : q ∈ qWin n) :
    q < n ∧ n < 2*q ∧ 4*q ≤ 3*n := by
  simpa only [qWin, mem_filter, mem_range] using hq

private theorem qRough_iff {n x : ℕ} (hx : 2 ≤ x) (hxn : x ≤ n) :
    qRough n x ↔ small n ≤ x.minFac := by
  unfold small
  constructor
  · intro hr
    have hp := Nat.minFac_prime (n := x) (by omega)
    have hm := (Nat.minFac_le (n := x) (by omega)).trans hxn
    by_contra h
    exact hr x.minFac (mem_Icc.mpr ⟨hp.two_le, hm⟩) hp
      ((Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mp (by omega)) (Nat.minFac_dvd x)
  · intro hr p _ hp hpn hpx
    have h₁ := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr hpn
    have h₂ := Nat.minFac_le_of_dvd hp.two_le hpx
    omega

private theorem qR_mem {n q : ℕ} (hn : 8 ≤ n) :
    q ∈ qR n ↔ q ∈ qWin n ∧ q.Prime ∧ small n ≤ (n-q).minFac := by
  rw [qR, mem_filter]
  refine and_congr_right fun hq => and_congr_right fun _ => ?_
  have hw := qWin_bounds hq
  exact qRough_iff (by omega) (by omega)

private theorem qCount {n c : ℕ} (hn : 8 ≤ n) (hc : small n ≤ c) :
    count n c = (((qR n).filter fun q => c ≤ (n-q).minFac).card : ℝ) := by
  unfold count
  congr 1
  refine card_bij' (fun x _ => n-x) (fun q _ => n-q) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hw,hp,hm⟩ := mem_filter.mp hx
    simp only [window, mem_Ioc, lo, hi] at hw
    rw [mem_filter, qR_mem hn, Nat.sub_sub_self (by omega : x ≤ n)]
    refine ⟨⟨?_,hp,hc.trans hm⟩,hm⟩
    simp only [qWin, mem_filter, mem_range]
    omega
  · intro q hq
    obtain ⟨hR,hm⟩ := mem_filter.mp hq
    obtain ⟨hw,hp,_⟩ := (qR_mem hn).mp hR
    have hb := qWin_bounds hw
    rw [mem_filter, Nat.sub_sub_self (by omega : q ≤ n)]
    refine ⟨?_,hp,hm⟩
    simp only [window, mem_Ioc, lo, hi]
    omega
  · intro x hx
    have hw := (mem_filter.mp hx).1
    simp only [window, mem_Ioc, lo, hi] at hw
    omega
  · intro q hq
    have hw := qWin_bounds (((qR_mem hn).mp (mem_filter.mp hq).1).1)
    omega

private theorem qCount_small {n : ℕ} (hn : 8 ≤ n) :
    count n (small n) = ((qR n).card : ℝ) := by
  rw [qCount hn le_rfl, filter_eq_self.mpr]
  exact fun _ hq => ((qR_mem hn).mp hq).2.2

private theorem qDeleted {n c : ℕ} (hc : 4 * c^2 ≤ n) :
    ((qR n).filter fun q => ¬ c ≤ (n-q).minFac) = qBelow n c := by
  ext q
  simp only [qBelow, qD, mem_filter, not_le]
  constructor
  · rintro ⟨hq,hm⟩
    refine ⟨⟨hq,?_⟩,hm⟩
    intro hp
    have hw := qWin_bounds (mem_filter.mp hq).1
    rw [hp.minFac_eq] at hm
    have hsq : c ≤ c^2 := by nlinarith [Nat.zero_le c]
    omega
  · exact fun h => ⟨h.1.1,h.2⟩

private theorem qGap {n c : ℕ} (hn : 8 ≤ n) (hc : small n ≤ c) (hc' : 4 * c^2 ≤ n) :
    3 * count n (small n) - 4 * count n c =
      4 * ((qBelow n c).card : ℝ) - (qR n).card := by
  have h := card_filter_add_card_filter_not (s := qR n) (fun q => c ≤ (n-q).minFac)
  rw [qDeleted hc'] at h
  rw [qCount_small hn, qCount hn hc]
  have h' := congrArg Nat.cast (α := ℕ) (β := ℝ) h
  rw [Nat.cast_add] at h'
  linarith only [h']

private theorem qBelow_mono (n : ℕ) {a b : ℕ} (h : a ≤ b) :
    (qBelow n a).card ≤ (qBelow n b).card :=
  card_le_card (monotone_filter_right _ (fun _ _ hq => hq.trans_le h))

private theorem qSelect {n a b : ℕ} (hn : 8 ≤ n)
    (hlo : 4 * (qBelow n a).card < (qR n).card)
    (hhi : (qR n).card ≤ 4 * (qBelow n b).card) :
    ∃ p ∈ Icc 2 n, Nat.Prime p ∧ a ≤ p ∧ p < b ∧
      4 * (qBelow n p).card < (qR n).card ∧
      (qR n).card ≤ 4 * ((qD n).filter fun q => (n-q).minFac ≤ p).card := by
  let good (k : ℕ) := (qR n).card ≤ 4 * (qBelow n k).card
  have he : ∃ k, good k := ⟨b,hhi⟩
  have hk : (qR n).card ≤ 4 * (qBelow n (Nat.find he)).card := Nat.find_spec he
  have hb : Nat.find he ≤ b := Nat.find_min' he hhi
  have ha : a < Nat.find he := by
    by_contra! h
    have hu := qBelow_mono n h
    omega
  let p := Nat.find he - 1
  have hpk : p + 1 = Nat.find he := by unfold p; omega
  have hpf : ¬ good p := Nat.find_min he (by omega)
  unfold good at hpf
  rw [← hpk] at hk
  have hlt : (qBelow n p).card < (qBelow n (p+1)).card := by omega
  obtain ⟨q,hq,hq'⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hd,hm⟩ := mem_filter.mp hq
  have hm' : ¬ (n-q).minFac < p := fun h => hq' (mem_filter.mpr ⟨hd,h⟩)
  have heq : (n-q).minFac = p := by omega
  have hw := qWin_bounds (mem_filter.mp (mem_filter.mp hd).1).1
  have hp : Nat.Prime p := heq ▸ Nat.minFac_prime (n := n-q) (by omega)
  have hp' := Nat.minFac_le (n := n-q) (by omega)
  refine ⟨p,mem_Icc.mpr ⟨hp.two_le,by omega⟩,hp,by omega,by omega,lt_of_not_ge hpf,?_⟩
  simpa only [qBelow, Nat.lt_succ_iff] using hk

private theorem qLog {n p : ℕ} {ε : ℝ} (hn : 8 ≤ n) (hp : p.Prime) (hε : 0 < ε)
    (hlo : level center (shift - ε/2) n ≤ p)
    (hhi : p < level center (shift + ε/2) n) :
    |log n * (log p / log n - center) - shift| ≤ ε := by
  have hpos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hl : center * log n + (shift - ε/2) < log p := by
    apply (Real.lt_log_iff_exp_lt hpos).mpr
    refine (Nat.lt_floor_add_one _).trans_le ?_
    exact_mod_cast hlo
  have hu : log p ≤ center * log n + (shift + ε/2) := by
    apply (Real.log_le_iff_le_exp hpos).mpr
    refine le_trans ?_ (Nat.floor_le (Real.exp_pos _).le)
    exact_mod_cast Nat.le_of_lt_succ hhi
  have hlpos : 0 < log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  rw [mul_sub, mul_div_cancel₀ _ hlpos.ne', abs_le]
  constructor <;> linarith only [hε,hl,hu]

private theorem qEven {X : ℕ} (hX : 8 ≤ X) : X ≤ 8 * (ev X).card := by
  have h : (range (X / 4)).card ≤ (ev X).card := by
    refine card_le_card_of_injOn (fun j => 2 * (X / 2 + 1 + j)) ?_ ?_
    · intro j hj
      have hj' := mem_range.mp hj
      change 2 * (X / 2 + 1 + j) ∈ ev X
      refine mem_filter.mpr ⟨mem_Ico.mpr ?_, ⟨X / 2 + 1 + j, by omega⟩⟩
      omega
    · intro i _ j _ hij
      change 2 * (X / 2 + 1 + i) = 2 * (X / 2 + 1 + j) at hij
      omega
  rw [card_range] at h
  omega

private theorem qTypical (hc : Cross) (hs : Admissible small)
    (hl : ∀ b : ℝ, Admissible (level center b))
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in typical, qNear shift ε n := by
  let a := shift - ε/2
  let b := shift + ε/2
  have ha : a < shift := sub_lt_self _ (half_pos hε)
  have hb : shift < b := lt_add_of_pos_right _ (half_pos hε)
  filter_upwards [(eventually_ge_atTop 2).filter_mono typical_le, hs.2.filter_mono typical_le,
      (hl a).2.filter_mono typical_le, (hl b).2.filter_mono typical_le,
      hc a ha.ne, hc b hb.ne'] with n hn₂ hS hA hB h₁ h₂
  have hn : 8 ≤ n := by
    have hmin : 2 ≤ small n :=
      le_trans (by decide : 2 ≤ small 2) (hs.1 (Set.mem_Ici.mpr (le_refl 2)) (Set.mem_Ici.mpr hn₂) hn₂)
    have hsq := Nat.pow_le_pow_left hmin 2
    omega
  rw [qGap hn hA.1 hA.2] at h₁
  rw [qGap hn hB.1 hB.2] at h₂
  have hlo : 4 * (qBelow n (level center a n)).card < (qR n).card := by
    have h := ((mul_pos_iff.mp h₁).resolve_left
      (fun hp => ha.not_ge (sub_pos.mp hp.1).le)).2
    exact_mod_cast sub_neg.mp h
  have hhi : (qR n).card ≤ 4 * (qBelow n (level center b n)).card := by
    have h := ((mul_pos_iff.mp h₂).resolve_right
      (fun hp => hb.not_ge (sub_neg.mp hp.1).le)).2
    exact_mod_cast (sub_pos.mp h).le
  obtain ⟨p,hw,hp,hlp,hup,hlt,hle⟩ := qSelect hn hlo hhi
  exact ⟨card_pos.mp (by omega),p,hw,hp,hlt,hle,qLog hn hp hε hlp hup⟩

theorem final_of_cross (hc : Cross) (hs : Admissible small)
    (hl : ∀ b : ℝ, Admissible (level center b)) :
  open scoped Classical in
  let win := fun n : ℕ => (Finset.range n).filter fun q => n < 2*q ∧ 4*q ≤ 3*n
  let rough := fun n x : ℕ =>
   ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
  let R := fun n => (win n).filter fun q => Nat.Prime q ∧ rough n (n-q)
  let D := fun n => (R n).filter fun q => ¬ Nat.Prime (n-q)
  let center := 1/(1+2*Real.exp (-((1+Real.log 2)/4)))
  let near := fun (β ε : ℝ) (n : ℕ) =>
   (R n).Nonempty ∧ ∃ p ∈ Finset.Icc 2 n, Nat.Prime p ∧
    4*((D n).filter fun q => (n-q).minFac < p).card < (R n).card ∧
    (R n).card ≤ 4*((D n).filter fun q => (n-q).minFac ≤ p).card ∧
    |Real.log n * (Real.log p / Real.log n - center) - β| ≤ ε
  ∃ β : ℝ, ∀ ε η : ℝ, 0 < ε → 0 < η →
  ∃ X₀ : ℕ, 1025 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
  let E := (Finset.Ico X (2*X)).filter Even
  ((E.filter fun n => ¬ near β ε n).card:ℝ) < η*E.card := by
  refine ⟨shift, ?_⟩
  intro ε η hε hη
  have hr := (typical_iff _).mp (qTypical hc hs hl ε hε)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hr (η / 8) (by positivity))
  refine ⟨max 1025 N, le_max_left _ _, ?_⟩
  intro X hX
  refine lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card ?_))
    ((hN X ((le_max_right _ _).trans hX)).trans_le ?_)
  · intro n hn
    obtain ⟨he,hn⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨he,fun h => hn h⟩
  change η / 8 * X ≤ η * (ev X).card
  have he : (X:ℝ) ≤ 8 * ((ev X).card : ℝ) := by exact_mod_cast qEven (X := X) (by omega)
  linarith only [mul_le_mul_of_nonneg_left he hη.le]

end FB
end
