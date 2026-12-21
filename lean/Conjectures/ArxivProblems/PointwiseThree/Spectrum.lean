import Conjectures.ArxivProblems.PointwiseThree.Common
import Conjectures.ArxivProblems.PointwiseThree.LawTools

noncomputable section
open Filter
open scoped Classical
namespace Triple

/-! Finite spectrum estimates for the three-term detector. Compare Qiu,
Hexagon 2612.03576v1, §3 and Appendix A. We use chord distance and tent laws. -/
namespace Spectral

def χ {p : ℕ} [Fact p.Prime] (ξ x : ZMod p) : ℂ :=
  ZMod.stdAddChar (ξ*x)

def hat {p : ℕ} [Fact p.Prime] (μ : ZMod p → ℝ) (ξ : ZMod p) : ℂ :=
  ∑ x, (μ x : ℂ) * χ ξ x

def Diss {p : ℕ} (s : Finset (ZMod p)) : Prop :=
  ∀ a ⊆ s, ∀ b ⊆ s, (∑ i ∈ a, i) = (∑ i ∈ b, i) → a = b

def Spans {p : ℕ} (s : Finset (ZMod p)) (x : ZMod p) : Prop :=
  ∃ a ⊆ s, ∃ b ⊆ s, x = (∑ i ∈ a, i) - ∑ i ∈ b, i

def event {p : ℕ} (A : Finset (ZMod p)) (ha : A.Nonempty)
    (d : ZMod p → ℝ) (v : ZMod p) : ℝ :=
  (Law.uniform A ha).expect (fun a => (Law.uniform A ha).expect (fun b => d (v+a-b)))

end Spectral

namespace Spectral
variable {p : ℕ} [Fact p.Prime]

theorem phase_add (ξ ζ x : ZMod p) : χ (ξ + ζ) x = χ ξ x * χ ζ x := by
  rw [χ, add_mul, AddChar.map_add_eq_mul]
  rfl

theorem phase_neg (ξ x : ZMod p) : χ (-ξ) x = star (χ ξ x) := by
  rw [χ, neg_mul, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  rfl

theorem phase_zero (x : ZMod p) : χ 0 x = 1 := by
  rw [χ, zero_mul, AddChar.map_zero_eq_one]

theorem phase_norm (ξ x : ZMod p) : ‖χ ξ x‖ = 1 := by
  rw [χ, ZMod.stdAddChar_apply, Circle.norm_coe]

theorem orthogonal (ξ ζ : ZMod p) :
    (∑ x, χ ξ x * star (χ ζ x)) = if ξ = ζ then (p : ℂ) else 0 := by
  simp only [← phase_neg, ← phase_add, ← sub_eq_add_neg]
  split
  next h => simp [h, phase_zero, ZMod.card]
  next h =>
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p (sub_ne_zero.mpr h))

end Spectral

namespace Spectral

open Finset

theorem sparse_insert {p : ℕ} {s : Finset (ZMod p)} {x : ZMod p}
    (hs : Diss s) (hx : ¬ Spans s x) : Diss (insert x s) := by
  intro a ha b hb h
  have ha' := subset_insert_iff.mp ha
  have hb' := subset_insert_iff.mp hb
  by_cases hxa : x ∈ a
  · by_cases hxb : x ∈ b
    · rw [← a.add_sum_erase (fun i => i) hxa, ← b.add_sum_erase (fun i => i) hxb] at h
      have he := hs _ ha' _ hb' (add_left_cancel h)
      rw [← insert_erase hxa, ← insert_erase hxb, he]
    · have he := (a.add_sum_erase (fun i => i) hxa).trans h
      exact (hx ⟨b,(subset_insert_iff_of_notMem hxb).mp hb,_,ha',eq_sub_iff_add_eq.mpr he⟩).elim
  · by_cases hxb : x ∈ b
    · have he := (b.add_sum_erase (fun i => i) hxb).trans h.symm
      exact (hx ⟨a,(subset_insert_iff_of_notMem hxa).mp ha,_,hb',eq_sub_iff_add_eq.mpr he⟩).elim
    · exact hs _ ((subset_insert_iff_of_notMem hxa).mp ha) _
        ((subset_insert_iff_of_notMem hxb).mp hb) h

theorem sparse_cover {p : ℕ} (s : Finset (ZMod p)) :
    ∃ t ⊆ s, Diss t ∧ ∀ x ∈ s, Spans t x := by
  let A := s.powerset.filter Diss
  have hem : Diss (∅ : Finset (ZMod p)) := by
    intro a ha b hb _
    rw [subset_empty.mp ha, subset_empty.mp hb]
  obtain ⟨t,ht,hmax⟩ := A.exists_max_image card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),hem⟩⟩
  obtain ⟨hts,hd⟩ := mem_filter.mp ht
  have hsub := mem_powerset.mp hts
  refine ⟨t,hsub,hd,fun x hx => ?_⟩
  by_contra hn
  have hv : x ∉ t := fun h => hn
    ⟨{x},singleton_subset_iff.mpr h,∅,empty_subset _,by simp⟩
  have h := hmax (insert x t)
    (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hx,hsub⟩),sparse_insert hd hn⟩)
  rw [card_insert_of_notMem hv] at h
  omega

private lemma ch_phase {p : ℕ} [Fact p.Prime] (s : Finset (ZMod p))
    (u : ZMod p) {w : ℝ} (hph : ∀ i ∈ s, ‖χ i u - 1‖ ≤ w) :
    ‖χ (∑ i ∈ s, i) u - 1‖ ≤ s.card * w := by
  induction s using Finset.induction_on with
  | empty => simp [phase_zero]
  | @insert a s ha ih =>
    rw [sum_insert ha, phase_add,card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one]
    have h := ih fun i hi => hph i (mem_insert_of_mem hi)
    rw [show ∀ y : ℂ, χ a u*y-1=χ a u*(y-1)+(χ a u-1) by intro y; ring]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_mul,phase_norm,one_mul,add_mul,one_mul]
    exact add_le_add h (hph a (mem_insert_self ..))

theorem spans_phase {p : ℕ} [Fact p.Prime] {s : Finset (ZMod p)} {x : ZMod p}
    (h : Spans s x) (u : ZMod p) {w : ℝ} (hw : 0 ≤ w)
    (hph : ∀ i ∈ s, ‖χ i u - 1‖ ≤ w) :
    ‖χ x u - 1‖ ≤ 2 * (s.card : ℝ) * w := by
  obtain ⟨a,ha,b,hb,rfl⟩ := h
  have h (t : Finset (ZMod p)) (ht : t ⊆ s) :
      ‖χ (∑ i ∈ t, i) u - 1‖ ≤ s.card * w :=
    (ch_phase t u (fun i hi => hph i (ht hi))).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card ht)) hw)
  have eq (i j : ZMod p) : ‖χ (i-j) u - 1‖ = ‖(χ i u - 1) - (χ j u - 1)‖ := by
    rw [← mul_one ‖χ (i-j) u - 1‖, ← phase_norm j u, ← norm_mul,sub_mul,one_mul,
      ← phase_add,sub_add_cancel,sub_sub_sub_cancel_right]
  rw [eq]
  apply (norm_sub_le_of_le (h a ha) (h b hb)).trans
  exact le_of_eq (by ring)

private lemma ch_riesz_aux {p : ℕ} [Fact p.Prime] (s : Finset (ZMod p))
    (z : ZMod p → ℂ) (x : ZMod p) :
    (∏ i ∈ s, (1 + z i * χ i x)) =
      ∑ t ∈ s.powerset, (∏ i ∈ t, z i) * χ (∑ i ∈ t, i) x := by
  rw [prod_one_add]
  refine sum_congr rfl fun t ht => ?_
  clear ht
  rw [prod_mul_distrib]
  congr 1
  induction t using Finset.induction_on with
  | empty => simp [phase_zero]
  | @insert a t ha ih => rw [prod_insert ha,sum_insert ha,phase_add,ih]

private lemma ch_pair {p : ℕ} [Fact p.Prime] {s : Finset (ZMod p)} (hs : Diss s)
    (c : Finset (ZMod p) → ℂ) {a : Finset (ZMod p)} (ha : a ∈ s.powerset) :
    (∑ b ∈ s.powerset, ∑ x : ZMod p, (c a * χ (∑ i ∈ a, i) x) *
        star (c b * χ (∑ i ∈ b, i) x)) = (p:ℂ) * (‖c a‖ : ℂ)^2 := by
  have calc0 (b : Finset (ZMod p)) :
      (∑ x : ZMod p, (c a * χ (∑ i ∈ a, i) x) * star (c b * χ (∑ i ∈ b, i) x)) =
        (c a * star (c b)) * (if ∑ i ∈ a, i = ∑ i ∈ b, i then (p:ℂ) else 0) := by
    rw [← orthogonal, Finset.mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [star_mul]
    ring
  rw [sum_eq_single_of_mem a ha,calc0,ite_eq_left rfl,Complex.star_def,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_pow,mul_comm]
  intro b hb hne
  rw [calc0,ite_eq_right (fun he => hne (hs a (mem_powerset.mp ha) b (mem_powerset.mp hb) he).symm),
    mul_zero]

private lemma ch_riesz {p : ℕ} [Fact p.Prime] {s : Finset (ZMod p)} (hs : Diss s)
    (z : ZMod p → ℂ) (b : ℝ) (hz : ∀ i ∈ s, ‖z i‖ = b) :
    (∑ x : ZMod p, ∏ i ∈ s, ‖1 + z i * χ i x‖^2) = p * (1+b^2)^s.card := by
  let c := fun t : Finset (ZMod p) => ∏ i ∈ t, z i
  have h (x : ZMod p) :
      ((∏ i ∈ s, ‖1 + z i * χ i x‖^2 : ℝ) : ℂ) =
      ∑ a ∈ s.powerset, ∑ d ∈ s.powerset,
        (c a * χ (∑ i ∈ a, i) x) * star (c d * χ (∑ i ∈ d, i) x) := by
    rw [prod_pow, ← norm_prod,Complex.sq_norm,← Complex.mul_conj,ch_riesz_aux]
    simp only [starRingEnd_apply,star_sum,Finset.sum_mul,Finset.mul_sum,c]
    rw [Finset.sum_comm]
  have hm : (∑ a ∈ s.powerset, ‖c a‖^2) = (1+b^2)^s.card := by
    rw [← Finset.prod_const (s := s),prod_one_add]
    refine sum_congr rfl fun a ha => ?_
    unfold c
    rw [norm_prod,← prod_pow]
    exact prod_congr rfl fun i hi => by rw [hz i (mem_powerset.mp ha hi)]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,← hm,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum]
  simp_rw [h]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [Finset.sum_comm,ch_pair hs c ha,Complex.ofReal_pow]

private lemma ch_gain (w : ℂ) {b : ℝ} (hu : b ≤ 1/4)
    (hw : ‖w‖ = b) :
    0 < ‖1+w‖^2 ∧ 2*w.re - 3*b^2 ≤ Real.log (‖1+w‖^2) := by
  have he : |w.re| ≤ b := (Complex.abs_re_le_norm w).trans_eq hw
  have h : 3/4 ≤ 1 + w.re := by linarith [(abs_le.mp he).1]
  have hpos : 0 < 1 + w.re := by linarith
  have hlo : 1 + w.re ≤ ‖1+w‖ := by simpa using Complex.re_le_norm (1+w)
  have hn := hpos.trans_le hlo
  have h2 : w.re^2 ≤ b^2 := by
    simpa using (pow_le_pow_left₀ (abs_nonneg w.re) he 2)
  have h3 : 2*w.re^2 ≤ 3*b^2 * (1+w.re) := by
    nlinarith only [h2, sq_nonneg b, mul_le_mul_of_nonneg_left h (sq_nonneg b)]
  have h4 : 2*w.re - 3*b^2 ≤ 2*(1 - (1+w.re)⁻¹) := by
    field_simp
    nlinarith only [h3]
  refine ⟨sq_pos_of_pos hn, ?_⟩
  rw [Real.log_pow, Nat.cast_ofNat]
  exact h4.trans (mul_le_mul_of_nonneg_left
    ((Real.one_sub_inv_le_log_of_pos hpos).trans (Real.log_le_log hpos hlo)) (by norm_num))

private lemma ch_weighted {p : ℕ} [Fact p.Prime] (P μ : ZMod p → ℝ)
    (hn : ∀ x, 0 ≤ μ x) (hs : ∑ x, μ x = 1) {R : ℝ}
    (ha : ∀ x, (p:ℝ)*μ x ≤ Real.exp R)
    {T : ℝ} (ht : 0 < T) (hp : ∀ x, 0 < P x)
    (hm : ∑ x, P x = (p:ℝ)*T) :
    ∑ x, μ x * Real.log (P x) ≤ R + Real.log T := by
  have hpp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have hav : (∑ x, μ x * P x) ≤ Real.exp R * T := by
    apply le_of_mul_le_mul_left _ hpp
    calc
      _ = ∑ x, (p:ℝ)*μ x * P x := by simp only [Finset.mul_sum,mul_assoc]
      _ ≤ ∑ x, Real.exp R * P x :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha i) (hp i).le
      _ = _ := by rw [← Finset.mul_sum,hm];ring
  let U := Real.exp R * T
  have hu : 0 < U := mul_pos (Real.exp_pos R) ht
  have hh : (∑ x, μ x * (Real.log (P x) - Real.log U)) ≤
      ∑ x, μ x * (P x / U - 1) := by
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hn x)
    rw [← Real.log_div (hp x).ne' hu.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hp _) hu)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hs, mul_one, one_mul, mul_div_assoc',
    ← sum_div] at hh
  have h1 : (∑ x, μ x * P x) / U ≤ 1 := (div_le_iff₀ hu).mpr (by rwa [one_mul])
  have he : Real.log U = R + Real.log T := by rw [Real.log_mul (Real.exp_pos R).ne' ht.ne',Real.log_exp]
  linarith only [h1,hh,he]

private lemma ch_rotate (F : ℂ) (b : ℝ) (hb : 0 ≤ b) (hF : 0 < ‖F‖) :
    let z := (b:ℂ) * star F / (‖F‖:ℂ)
    ‖z‖ = b ∧ (z*F).re = b * ‖F‖ := by
  constructor
  · rw [norm_div,norm_mul,norm_star,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg hb,abs_of_pos hF,mul_div_cancel_right₀ _ hF.ne']
  · have hp : (‖F‖:ℂ) ≠ 0 := by exact_mod_cast hF.ne'
    have he : (b:ℂ) * star F / (‖F‖:ℂ) * F = (b:ℂ) * ‖F‖ := by
      rw [div_mul_eq_mul_div,mul_assoc, mul_comm (star F), Complex.star_def,Complex.mul_conj,
        Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
      field_simp
    rw [he,← Complex.ofReal_mul,Complex.ofReal_re]

private lemma ch_mean {p : ℕ} [Fact p.Prime] (μ : ZMod p → ℝ) (i : ZMod p) (z : ℂ) :
    (z * hat μ i).re = ∑ x, μ x * (z * χ i x).re := by
  unfold hat
  rw [mul_sum,Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_left_comm,Complex.re_ofReal_mul]

private lemma ch_coord {p : ℕ} [Fact p.Prime] {b η : ℝ} {μ : ZMod p → ℝ}
    (h₀ : ∀ x, 0 ≤ μ x) (h₁ : ∑ x, μ x = 1) (hb : 0 ≤ b) (hu : b ≤ 1/4)
    {i : ZMod p} (hη : η ≤ ‖hat μ i‖)
    {z : ℂ} (hz : ‖z‖ = b) (he : (z * hat μ i).re = b * ‖hat μ i‖) :
    2*(b*η) - 3*b^2 ≤ ∑ x, μ x * Real.log (‖1 + z * χ i x‖^2) := by
  calc
    _ ≤ 2*(z * hat μ i).re - 3*b^2 := by
      rw [he]
      gcongr
    _ = ∑ x, μ x * (2*(z * χ i x).re - 3*b^2) := by
      rw [ch_mean]
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,h₁,one_mul,Finset.mul_sum]
      congr 1
      exact sum_congr rfl fun x _ => by ring
    _ ≤ _ := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (ch_gain (z * χ i x) hu (by rw [norm_mul,phase_norm,mul_one,hz])).2 (h₀ _)

theorem chang {p : ℕ} [Fact p.Prime] {R η : ℝ} {μ : ZMod p → ℝ}
    (h₀ : ∀ x, 0 ≤ μ x) (h₁ : ∑ x, μ x = 1)
    (hmax : ∀ x, (p : ℝ) * μ x ≤ Real.exp R) (hη : 0 < η) (he : η ≤ 1)
    {s : Finset (ZMod p)} (hs : Diss s) (hφ : ∀ i ∈ s, η ≤ ‖hat μ i‖) :
    (s.card : ℝ) * η^2 ≤ 4 * R := by
  let b := η/4
  have hb : 0 ≤ b := by unfold b; positivity
  have hu : b ≤ 1/4 := by unfold b; linarith
  let z (i : ZMod p) := (b:ℂ) * star (hat μ i) / (‖hat μ i‖:ℂ)
  have hz (i : ZMod p) (hi : i ∈ s) :
      ‖z i‖ = b ∧ (z i * hat μ i).re = b*‖hat μ i‖ :=
    ch_rotate _ _ hb (hη.trans_le (hφ i hi))
  let P (x : ZMod p) := ∏ i ∈ s, ‖1 + z i * χ i x‖^2
  have hpos (x i : ZMod p) (hi : i ∈ s) : 0 < ‖1 + z i * χ i x‖^2 :=
    (ch_gain _ hu (by rw [norm_mul,phase_norm,mul_one,(hz i hi).1])).1
  have hp (x : ZMod p) : 0 < P x := prod_pos (hpos x)
  have hh := ch_weighted P μ h₀ h₁ hmax (by positivity : 0 < (1+b^2)^s.card) hp
    (ch_riesz hs z b fun i hi => (hz i hi).1)
  have lo : (s.card:ℝ) * (2*(b*η) - 3*b^2) ≤ ∑ x, μ x * Real.log (P x) := by
    have hlog (x : ZMod p) :
        Real.log (P x) = ∑ i ∈ s, Real.log (‖1 + z i * χ i x‖^2) :=
      Real.log_prod (fun i hi => (hpos x i hi).ne')
    simp_rw [hlog, Finset.mul_sum]
    rw [Finset.sum_comm,← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i hi => ch_coord h₀ h₁ hb hu (hφ i hi) (hz i hi).1 (hz i hi).2
  rw [Real.log_pow] at hh
  have hh' := lo.trans hh
  have hl : Real.log (1+b^2) ≤ b^2 := by
    have z' := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+b^2)
    linarith
  have hm := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg s.card)
  unfold b at hh' hm
  linarith only [hh', hm]

end Spectral

namespace Spectral

/-! The tent law replaces the regular-radius choice in the finite Bohr estimates
of Qiu, Hexagon 2612.03576v1, §3. We count two real coordinates per character. -/

section
variable {p : ℕ} [Fact p.Prime]

theorem tent_phase_nonneg (Γ : Finset (ZMod p)) (x : ZMod p) :
    0 ≤ Box.phase Γ x :=
  (norm_nonneg _).trans (Finset.le_sup'
    (fun i => ‖ZMod.stdAddChar (i*x) - 1‖) (Finset.mem_insert_self 0 Γ))

private theorem tent_phase_le {Γ : Finset (ZMod p)} {x : ZMod p} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ Γ, ‖χ i x - 1‖ ≤ r) : Box.phase Γ x ≤ r := by
  apply Finset.sup'_le
  intro i hi
  rcases Finset.mem_insert.mp hi with h0 | hΓ
  · subst i
    simpa using hr
  · exact h i hΓ

private theorem tent_gap (i x y : ZMod p) :
    ‖χ i (x+y) - χ i x‖ = ‖χ i y - 1‖ := by
  have he : χ i (x+y) = χ i x * χ i y := by
    rw [χ, mul_add, AddChar.map_add_eq_mul]
    rfl
  rw [he, ← mul_sub_one, norm_mul, phase_norm, one_mul]

private theorem tent_phase_move (Γ : Finset (ZMod p)) (x u : ZMod p) :
    |Box.phase Γ (x+u) - Box.phase Γ x| ≤ Box.phase Γ u := by
  have h (i : ZMod p) (hi : i ∈ insert 0 Γ) (y : ZMod p) :
      ‖χ i y - 1‖ ≤ Box.phase Γ y :=
    Finset.le_sup' (fun j => ‖ZMod.stdAddChar (j*y) - 1‖) hi
  have hg (i : ZMod p) (hi : i ∈ insert 0 Γ) :
      |‖χ i (x+u)-1‖ - ‖χ i x-1‖| ≤ Box.phase Γ u := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_cancel_right, tent_gap]
    exact h i hi u
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add']
    apply Finset.sup'_le
    intro i hi
    exact (sub_le_iff_le_add'.mp (abs_le.mp (hg i hi)).2).trans
      (add_le_add_left (h i hi x) _)
  · rw [sub_le_iff_le_add']
    apply Finset.sup'_le
    intro i hi
    have he := hg i hi
    rw [abs_sub_comm] at he
    exact (sub_le_iff_le_add'.mp (abs_le.mp he).2).trans
      (add_le_add_left (h i hi (x+u)) _)

private def digits (w : ℝ) := ⌊8/w⌋₊ + 1

private def digit {w : ℝ} (hw : 0 < w) (a : ℝ) (h : |a| ≤ 1) : Fin (digits w) :=
  ⟨⌊4*(a+1)/w⌋₊, Nat.lt_succ_of_le (Nat.floor_mono
    (div_le_div_of_nonneg_right (by linarith [(abs_le.mp h).2]) hw.le))⟩

private theorem digit_close {w : ℝ} {hw : 0 < w} {a b : ℝ} {ha : |a| ≤ 1} {hb : |b| ≤ 1}
    (h : digit hw a ha = digit hw b hb) : |a-b| ≤ w/4 := by
  have he : ⌊4*(a+1)/w⌋₊ = ⌊4*(b+1)/w⌋₊ := congrArg Fin.val h
  have na : 0 ≤ 4*(a+1)/w :=
    div_nonneg (by linarith [(abs_le.mp ha).1]) hw.le
  have nb : 0 ≤ 4*(b+1)/w :=
    div_nonneg (by linarith [(abs_le.mp hb).1]) hw.le
  have la := Nat.floor_le na
  have lb := Nat.floor_le nb
  have ua := Nat.lt_floor_add_one (4*(a+1)/w)
  have ub := Nat.lt_floor_add_one (4*(b+1)/w)
  rw [he] at la ua
  have h1 : 4*(a+1)/w - 4*(b+1)/w ≤ 1 := by linarith
  have h2 : 4*(b+1)/w - 4*(a+1)/w ≤ 1 := by linarith
  rw [← sub_div, div_le_iff₀ hw] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private def tentCode (B : Box p) (x : ZMod p) :
    ↥B.Γ → Fin (digits B.w) × Fin (digits B.w) := fun i =>
  (digit B.pos (χ i x).re ((Complex.abs_re_le_norm _).trans (phase_norm _ _).le),
    digit B.pos (χ i x).im ((Complex.abs_im_le_norm _).trans (phase_norm _ _).le))

private theorem tentCode_close (B : Box p) {x y : ZMod p} (h : tentCode B x = tentCode B y) :
    Box.phase B.Γ (x-y) ≤ B.w/2 := by
  apply tent_phase_le (half_pos B.pos).le
  intro i hi
  have he := congrFun h ⟨i,hi⟩
  have nr (a : ZMod p) := (Complex.abs_re_le_norm (χ i a)).trans (phase_norm i a).le
  have ni (a : ZMod p) := (Complex.abs_im_le_norm (χ i a)).trans (phase_norm i a).le
  have hr := digit_close (hw := B.pos) (ha := nr x) (hb := nr y) (congrArg Prod.fst he)
  have hm := digit_close (hw := B.pos) (ha := ni x) (hb := ni y) (congrArg Prod.snd he)
  rw [← tent_gap i y (x-y), add_sub_cancel]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im]
  exact (add_le_add hr hm).trans_eq (by ring)

private def halfBox (B : Box p) : Finset (ZMod p) :=
  Finset.univ.filter fun x => Box.phase B.Γ x ≤ B.w/2

private theorem tent_count (B : Box p) :
    (p:ℝ) ≤ (digits B.w : ℝ)^(2*B.Γ.card) * (halfBox B).card := by
  let T := ↥B.Γ → Fin (digits B.w) × Fin (digits B.w)
  let repr : T → ZMod p := Function.invFun (tentCode B)
  have hm (x : ZMod p) : x - repr (tentCode B x) ∈ halfBox B :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,tentCode_close B
      (Function.invFun_eq (f := tentCode B) ⟨x,rfl⟩).symm⟩
  let inject : ZMod p → T × ↥(halfBox B) :=
    fun x => (tentCode B x, ⟨x - repr (tentCode B x),hm x⟩)
  have hin : Function.Injective inject := by
    intro x y h
    have hc : tentCode B x = tentCode B y := congrArg Prod.fst h
    have he : x - repr (tentCode B x) = y - repr (tentCode B y) :=
      congrArg (fun t => t.2.val) h
    rw [hc] at he
    exact sub_left_injective he
  have hc := Fintype.card_le_of_injective inject hin
  simp only [T, ZMod.card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, ← pow_two, ← pow_mul] at hc
  exact_mod_cast hc

private theorem tent_pos (B : Box p) : 0 < ∑ x, B.tent x := by
  refine Finset.sum_pos' (fun _ _ => le_max_left ..) ⟨0, Finset.mem_univ _,?_⟩
  simp [Box.tent, Box.phase]

private theorem halfBox_bound (B : Box p) : ((halfBox B).card : ℝ) ≤ 2 * ∑ x, B.tent x := by
  have hp (x : ZMod p) (hx : x ∈ halfBox B) : 1 ≤ 2 * B.tent x := by
    have h := (Finset.mem_filter.mp hx).2
    have hu : Box.phase B.Γ x / B.w ≤ 1/2 :=
      (div_le_iff₀ B.pos).mpr (by linarith)
    unfold Box.tent
    linarith [le_max_right (0 : ℝ) (1 - Box.phase B.Γ x / B.w)]
  rw [Finset.mul_sum]
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (halfBox B))
    (f := fun x => 2 * B.tent x)
    (fun _ _ _ => mul_nonneg (by norm_num) (le_max_left ..))
  simpa using (Finset.sum_le_sum hp).trans hsub

private theorem exp_budget {R : ℝ} (hR : 2 ≤ R) :
    1 + 2*R*(9+R) + R ≤ R^7 := by
  have he : (2:ℝ)^5 ≤ R^5 := by gcongr
  calc
    _ ≤ 12*R^2 := by nlinarith
    _ ≤ R^5 * R^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg R)
    _ = _ := by ring

private theorem tent_density (B : Box p) {R : ℝ} (hR : 2 ≤ R) (hb : B.cost R) :
    (p:ℝ) ≤ Real.exp (R^7) * B.w * (∑ x, B.tent x) := by
  have hw := B.pos
  have hinv : B.w⁻¹ ≤ Real.exp R := by
    simpa only [Real.exp_neg, inv_inv] using inv_anti₀ (Real.exp_pos (-R)) hb.2
  have jd : (digits B.w : ℝ) ≤ Real.exp (9+R) := by
    calc
      _ ≤ 8/B.w + 1 := by
        unfold digits
        push_cast
        exact add_le_add_left (Nat.floor_le (by positivity)) _
      _ ≤ 9*B.w⁻¹ := by
        rw [← div_eq_mul_inv]
        field_simp
        linarith [B.small]
      _ ≤ Real.exp 9 * Real.exp R := by
        have h : 9 ≤ Real.exp 9 := by linarith [Real.add_one_le_exp 9]
        gcongr
      _ = _ := (Real.exp_add ..).symm
  have jr : 2*(digits B.w:ℝ)^(2*B.Γ.card) ≤ Real.exp (R^7)*B.w := by
    rw [← div_le_iff₀ hw, div_eq_mul_inv]
    calc
      _ ≤ Real.exp 1 * Real.exp (9+R)^(2*B.Γ.card) * Real.exp R := by
        have h : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
        gcongr
      _ ≤ Real.exp (R^7) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        push_cast
        refine le_trans ?_ (exp_budget hR)
        have hh := hb.1
        gcongr
  calc
    _ ≤ (digits B.w : ℝ)^(2*B.Γ.card) * (halfBox B).card := tent_count B
    _ ≤ (digits B.w : ℝ)^(2*B.Γ.card) * (2 * ∑ x, B.tent x) :=
      mul_le_mul_of_nonneg_left (halfBox_bound B) (by positivity)
    _ = 2*(digits B.w : ℝ)^(2*B.Γ.card) * (∑ x, B.tent x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right jr (tent_pos B).le

private theorem tent_lip (B : Box p) (x u : ZMod p) :
    |B.tent (x+u) - B.tent x| ≤ Box.phase B.Γ u / B.w := by
  rw [Box.tent, Box.tent, max_comm 0, max_comm 0]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos B.pos, abs_sub_comm]
  exact div_le_div_of_nonneg_right (tent_phase_move _ _ _) B.pos.le

end

theorem tent_mass {p : ℕ} [Fact p.Prime] (B : Box p) {R : ℝ}
    (hR : 2 ≤ R) (hb : B.cost R) (x : ZMod p) :
    (p : ℝ) * B.ν.weight x ≤ Real.exp (R^7) := by
  have h : B.tent x ≤ 1 := max_le zero_le_one (sub_le_self _
    (div_nonneg (tent_phase_nonneg _ _) B.pos.le))
  rw [Box.ν, Law.weight_ofMass, ← mul_div_assoc, div_le_iff₀ (tent_pos B)]
  calc
    _ ≤ (p:ℝ) := mul_le_of_le_one_right (by positivity) h
    _ ≤ _ := (tent_density B hR hb).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (Real.exp_pos _).le B.small) (tent_pos B).le)

theorem tent_move {p : ℕ} [Fact p.Prime] (B : Box p) {R : ℝ}
    (hR : 2 ≤ R) (hb : B.cost R) (u : ZMod p) :
    ∑ x, |B.ν.weight (x+u) - B.ν.weight x| ≤ Real.exp (R^7) * Box.phase B.Γ u := by
  have hw := B.pos
  have hm := tent_pos B
  have hd := tent_phase_nonneg B.Γ u
  calc
    _ ≤ ∑ _x : ZMod p, Box.phase B.Γ u / B.w / (∑ y, B.tent y) := by
      apply Finset.sum_le_sum
      intro x _
      rw [Box.ν, Law.weight_ofMass, Law.weight_ofMass, ← sub_div, abs_div, abs_of_pos hm]
      exact div_le_div_of_nonneg_right (tent_lip _ _ _) hm.le
    _ = (p:ℝ) * (Box.phase B.Γ u / B.w / (∑ y, B.tent y)) := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    _ ≤ Real.exp (R^7) * B.w * (∑ y, B.tent y) *
        (Box.phase B.Γ u / B.w / (∑ y, B.tent y)) :=
      mul_le_mul_of_nonneg_right (tent_density B hR hb) (by positivity)
    _ = _ := by field_simp

end Spectral
theorem box_support {p : ℕ} [Fact p.Prime] (B : Box p) {x : ZMod p}
    (h : x ∈ B.ν.support) : B.near x := by
  rw [Box.ν, Law.mem_support_ofMass] at h
  by_contra hn
  have ht : B.w < Box.phase B.Γ x := not_le.mp hn
  have hz : 1 - Box.phase B.Γ x / B.w ≤ 0 := sub_nonpos.mpr
    ((le_div_iff₀ B.pos).mpr (by simpa using ht.le))
  exact h (by rw [Box.tent, max_eq_left hz, zero_div])

theorem box_close {p : ℕ} [Fact p.Prime] (B : Box p) {R : ℝ}
    (hR : 2 ≤ R) (hb : B.cost R) (x : ZMod p) :
    (B.ν.shift x).Close B.ν (Real.exp (R^10) * Box.phase B.Γ x) := by
  apply Law.Close_of_sum_abs_le
  calc
    _ = ∑ y, |B.ν.weight (y+x) - B.ν.weight y| := by
      refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun y => ?_
      rw [Law.shift, Law.weight_shift]
      simp only [Equiv.subRight_apply, sub_add_cancel, abs_sub_comm]
    _ ≤ _ := (Spectral.tent_move B hR hb x).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (pow_le_pow_right₀ (by linarith : 1 ≤ R) (by decide)))
      (Spectral.tent_phase_nonneg _ _))

namespace Spectral

/-! For the single-event estimate in Qiu, Hexagon 2612.03576v1, §3 and
Appendix A, we use an elementary exponential moment bound over tuples.
The same tuple works on all translates of the averaging set. -/
namespace Sampling
open Finset

variable {G : Type} [AddCommGroup G]

def mean (A : Finset G) (d : G → ℝ) (x : G) : ℝ :=
  (A.card : ℝ)⁻¹ * ∑ a ∈ A, d (x-a)

def err (A : Finset G) (d : G → ℝ) (x a : G) : ℝ :=
  d (x-a) - mean A d x

def diff {k : ℕ} (A : Finset G) (d : G → ℝ) (z : Fin k → G) (x : G) : ℝ :=
  ∑ i, err A d x (z i)

def tuples (A : Finset G) (k : ℕ) : Finset (Fin k → G) :=
  Fintype.piFinset fun _ : Fin k => A

def score [Fintype G] {k : ℕ} (A : Finset G) (d : G → ℝ) (t : ℝ) (z : Fin k → G) : ℝ :=
  ∑ x, (Real.exp (t * diff A d z x) + Real.exp (-t * diff A d z x))

def good [Fintype G] (A : Finset G) (d : G → ℝ) (t : ℝ) (k : ℕ) :
    Finset (Fin k → G) :=
  (tuples A k).filter fun z => score A d t z ≤ A.card * Real.exp (2 * k * t^2)

lemma mean_times (A : Finset G) (ha : A.Nonempty) (d : G → ℝ) (x : G) :
    (A.card : ℝ) * mean A d x = ∑ a ∈ A, d (x-a) := by
  have hm : (A.card : ℝ) ≠ 0 := by exact_mod_cast ha.card_pos.ne'
  rw [mean, ← mul_assoc, mul_inv_cancel₀ hm, one_mul]

lemma err_sum (A : Finset G) (ha : A.Nonempty) (d : G → ℝ) (x : G) :
    (∑ a ∈ A, err A d x a) = 0 := by
  simp only [err, sum_sub_distrib, sum_const, nsmul_eq_mul, mean_times A ha, sub_self]

lemma err_abs (A : Finset G) (ha : A.Nonempty) (d : G → ℝ)
    (h₀ : ∀ x, 0 ≤ d x) (h₁ : ∀ x, d x ≤ 1) (x a : G) : |err A d x a| ≤ 1 := by
  have hm : 0 < (A.card : ℝ) := by exact_mod_cast ha.card_pos
  have hl : 0 ≤ mean A d x :=
    mul_nonneg (by positivity) (sum_nonneg fun b _ => h₀ (x-b))
  have hu : mean A d x ≤ 1 := by
    apply le_of_mul_le_mul_left _ hm
    rw [mean_times A ha, mul_one]
    simpa using sum_le_card_nsmul A (fun b => d (x-b)) (1 : ℝ) (fun b _ => h₁ _)
  unfold err
  exact abs_le.mpr ⟨by linarith [h₀ (x-a)], by linarith [h₁ (x-a)]⟩

lemma exp_bound {r t : ℝ} (hr : |r| ≤ 1) (ht : |t| ≤ 1) :
    Real.exp (t*r) ≤ t*r + Real.exp (t^2) := by
  have h : |t*r| ≤ |t| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left hr (abs_nonneg t)
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, sq_abs] at hs
  have he := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (h.trans ht))
  linarith [Real.add_one_le_exp (t^2)]

lemma exp_err (A : Finset G) (ha : A.Nonempty) (d : G → ℝ)
    (h₀ : ∀ x, 0 ≤ d x) (h₁ : ∀ x, d x ≤ 1) {t : ℝ} (ht : |t| ≤ 1) (x : G) :
    (∑ a ∈ A, Real.exp (t * err A d x a)) ≤ A.card * Real.exp (t^2) := by
  calc
    _ ≤ ∑ a ∈ A, (t * err A d x a + Real.exp (t^2)) :=
      sum_le_sum fun a _ => exp_bound (err_abs A ha d h₀ h₁ x a) ht
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, err_sum A ha, mul_zero, zero_add, sum_const,
        nsmul_eq_mul]

lemma exp_tuple (A : Finset G) (ha : A.Nonempty) (d : G → ℝ)
    (h₀ : ∀ x, 0 ≤ d x) (h₁ : ∀ x, d x ≤ 1) {t : ℝ} (ht : |t| ≤ 1) (k : ℕ) (x : G) :
    (∑ z ∈ tuples A k, Real.exp (t * diff A d z x)) ≤
      (A.card : ℝ)^k * Real.exp (k * t^2) := by
  have hh := pow_le_pow_left₀
    (show 0 ≤ ∑ a ∈ A, Real.exp (t * err A d x a) by positivity)
    (exp_err A ha d h₀ h₁ ht x) k
  rw [sum_pow', mul_pow, ← Real.exp_nat_mul] at hh
  simpa only [tuples, diff, mul_sum, Real.exp_sum] using hh

variable [Fintype G]

lemma total_score (A : Finset G) (ha : A.Nonempty) (d : G → ℝ)
    (h₀ : ∀ x, 0 ≤ d x) (h₁ : ∀ x, d x ≤ 1) {t : ℝ} (ht : |t| ≤ 1) (k : ℕ) :
    (∑ z ∈ tuples A k, score A d t z) ≤
      2 * Fintype.card G * (A.card : ℝ)^k * Real.exp (k * t^2) := by
  unfold score
  rw [sum_comm]
  calc
    _ ≤ ∑ _x : G, ((A.card : ℝ)^k * Real.exp (k * t^2) +
                     (A.card : ℝ)^k * Real.exp (k * t^2)) := by
      apply sum_le_sum
      intro x _
      rw [sum_add_distrib]
      refine add_le_add (exp_tuple A ha d h₀ h₁ ht k x) ?_
      simpa only [neg_sq] using exp_tuple A ha d h₀ h₁
        (t := -t) (by rwa [abs_neg]) k x
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

lemma half_threshold {R M p t : ℝ} {k : ℕ} (hR : 2 ≤ R)
    (hM : 0 ≤ M) (hp : p ≤ M * Real.exp R) (hk : 2 * R ≤ k * t^2) :
    4 * p * Real.exp (k * t^2) ≤ M * Real.exp (2 * k * t^2) := by
  have h1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h2 : 4 ≤ Real.exp R := by
    have hh := mul_self_le_mul_self (show (0:ℝ) ≤ 2 by norm_num) h1
    rw [← Real.exp_add] at hh
    exact (by norm_num : (4:ℝ) = 2 * 2).le.trans
      (hh.trans (Real.exp_le_exp.mpr (by linarith)))
  have ht : 4 * p ≤ M * Real.exp (k * t^2) := by
    calc
      _ ≤ 4 * (M * Real.exp R) := by gcongr
      _ ≤ Real.exp R * (M * Real.exp R) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = M * Real.exp (R + R) := by rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hM
  apply (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le).trans
  rw [mul_assoc, ← Real.exp_add, show (k:ℝ) * t^2 + k * t^2 = 2 * k * t^2 by ring]

lemma many_small {ι : Type} (S : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (b : ℝ) (hb : 0 < b) (hs : 2 * ∑ i ∈ S, f i ≤ S.card * b) :
    (S.card : ℝ) ≤ 2 * ((S.filter fun i => f i ≤ b).card : ℝ) := by
  have h : (S.card : ℝ) * b ≤
      ((S.filter fun i => f i ≤ b).card : ℝ) * b + ∑ i ∈ S, f i := by
    rw [natCast_card_filter, sum_mul, ← sum_add_distrib]
    apply le_trans (show (S.card : ℝ) * b = ∑ _i ∈ S, b by
      rw [sum_const, nsmul_eq_mul]).le
    apply sum_le_sum
    intro i _
    split
    · rw [one_mul]
      exact le_add_of_nonneg_right (hf _)
    · rw [zero_mul, zero_add]
      exact le_of_not_ge ‹_›
  apply le_of_mul_le_mul_right _ hb
  linarith

lemma many_good (A : Finset G) (ha : A.Nonempty) (d : G → ℝ)
    (h₀ : ∀ x, 0 ≤ d x) (h₁ : ∀ x, d x ≤ 1) {R t : ℝ} (hR : 2 ≤ R)
    (ht : |t| ≤ 1) (hp : (Fintype.card G : ℝ) ≤ A.card * Real.exp R)
    {k : ℕ} (hk : 2 * R ≤ k * t^2) :
    (A.card : ℝ)^k ≤ 2 * ((good A d t k).card : ℝ) := by
  have hc : (((tuples A k).card : ℕ) : ℝ) = (A.card : ℝ)^k := by
    rw [tuples, Fintype.card_piFinset_const, Nat.cast_pow]
  have hM : (0:ℝ) < A.card := by exact_mod_cast ha.card_pos
  rw [← hc]
  apply many_small (tuples A k) (score A d t)
    (fun _ => sum_nonneg fun _ _ => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ (by positivity)
  rw [hc]
  have hs := total_score A ha d h₀ h₁ ht k
  have hb := mul_le_mul_of_nonneg_left (half_threshold hR hM.le hp hk)
    (pow_nonneg hM.le k)
  linarith

lemma window_upper (A : Finset G) (v : G) (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ a ∈ A, f (v+a)) ≤ ∑ x, f x := by
  let L : G → G := fun a => v+a
  have hi : Function.Injective L := fun _ _ h => add_left_cancel h
  rw [← Finset.sum_image (f := f) (g := L) hi.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hf x)

omit [AddCommGroup G] [Fintype G] in
lemma exp_sum_lower (A : Finset G) (f : G → ℝ) {w : ℝ}
    (h : (∑ a ∈ A, Real.exp (f a)) ≤ A.card * Real.exp w) :
    (∑ a ∈ A, f a) ≤ A.card * w := by
  have he : (∑ a ∈ A, (f a - w + 1)) ≤ A.card := by
    have hs : (∑ a ∈ A, Real.exp (f a - w)) ≤ A.card := by
      simp only [Real.exp_sub, ← Finset.sum_div]
      exact (div_le_iff₀ (Real.exp_pos _)).mpr h
    exact (sum_le_sum fun _ _ => Real.add_one_le_exp _).trans hs
  rw [sum_add_distrib, sum_sub_distrib, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, mul_one] at he
  linarith

lemma window_control {A : Finset G} {d : G → ℝ} {t : ℝ} {k : ℕ}
    {z : Fin k → G} (hz : z ∈ good A d t k) (ht : 0 < t) (v : G) :
    |∑ a ∈ A, diff A d z (v+a)| ≤ (A.card : ℝ) * k * (2*t) := by
  have hw := (mem_filter.mp hz).2
  have h : ∀ l : ℝ, l = t ∨ l = -t →
      l * (∑ a ∈ A, diff A d z (v+a)) ≤ A.card * (2 * k * t^2) := by
    intro l hl
    rw [mul_sum]
    apply exp_sum_lower
    refine (window_upper A v (fun x => Real.exp (l * diff A d z x))
      (fun _ => (Real.exp_pos _).le)).trans (le_trans ?_ hw)
    apply sum_le_sum
    intro x _
    rcases hl with rfl|rfl
    · exact le_add_of_nonneg_right (Real.exp_pos _).le
    · exact le_add_of_nonneg_left (Real.exp_pos _).le
  apply le_of_mul_le_mul_left _ ht
  rw [← abs_of_pos ht, ← abs_mul, abs_le]
  rw [abs_of_pos ht]
  constructor
  · linarith [h (-t) (Or.inr rfl)]
  · linarith [h t (Or.inl rfl)]

def valAt (A : Finset G) (d : G → ℝ) (v : G) : ℝ :=
  (A.card : ℝ)⁻¹ * ∑ a ∈ A, mean A d (v+a)

def shift {k : ℕ} (z : Fin k → G) (b : G) : Fin k → G :=
  z + fun _ => b

omit [Fintype G] in
lemma sample_diff (A : Finset G) (ha : A.Nonempty) (d : G → ℝ)
    {k : ℕ} (z : Fin k → G) (v : G) :
    (∑ a ∈ A, diff A d z (v+a)) =
    (∑ a ∈ A, ∑ i, d (v + a - z i)) - (A.card : ℝ) * k * valAt A d v := by
  have hm : (A.card : ℝ) ≠ 0 := by exact_mod_cast ha.card_pos.ne'
  simp only [diff, err, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum]
  rw [valAt]
  congr 1
  field_simp

omit [Fintype G] in
lemma shift_pair (A : Finset G) (ha : A.Nonempty) (d : G → ℝ)
    {k : ℕ} (z : Fin k → G) (v b c : G) :
    (A.card : ℝ) * k * (valAt A d (v - (b-c)) - valAt A d v) =
    (∑ a ∈ A, diff A d (shift z b) (v+a)) -
      ∑ a ∈ A, diff A d (shift z c) (v-(b-c)+a) := by
  rw [sample_diff A ha, sample_diff A ha]
  have he : (∑ a ∈ A, ∑ i, d (v + a - shift z b i)) =
      (∑ a ∈ A, ∑ i, d (v - (b-c) + a - shift z c i)) := by
    refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
    congr 1
    simp only [shift, Pi.add_apply]
    abel
  rw [he]
  ring

lemma shift_control {A : Finset G} (ha : A.Nonempty) {d : G → ℝ}
    {k : ℕ} (hk : 0 < k) {z : Fin k → G} {b c : G} {t : ℝ} (ht : 0 < t)
    (hb : shift z b ∈ good A d t k) (hc : shift z c ∈ good A d t k) (v : G) :
    |valAt A d (v - (b-c)) - valAt A d v| ≤ 4*t := by
  have hm : 0 < (A.card : ℝ) := by exact_mod_cast ha.card_pos
  have hp : 0 < (A.card : ℝ) * k := by positivity
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, shift_pair A ha d z v b c]
  refine (abs_sub _ _).trans ?_
  apply (add_le_add (window_control hb ht v) (window_control hc ht (v-(b-c)))).trans
  exact le_of_eq (by ring)

/-- Shifts carrying a fixed tuple into the good set. -/
def orbitSet {k : ℕ} (H : Finset (Fin k → G)) (z : Fin k → G) : Finset G :=
  univ.filter fun b => shift z b ∈ H

lemma orbit_sum {k : ℕ} (H : Finset (Fin k → G)) :
    (∑ z, (orbitSet H z).card) = Fintype.card G * H.card := by
  have key (b : G) : (∑ z : Fin k → G, if shift z b ∈ H then 1 else 0) = H.card := by
    calc
      _ = ∑ z : Fin k → G, if z ∈ H then 1 else 0 :=
          Equiv.sum_comp (Equiv.addRight (fun _ : Fin k => b))
            (fun z => if z ∈ H then 1 else (0:ℕ))
      _ = _ := (card_eq_sum_ite (subset_univ H)).symm
  have hv (z : Fin k → G) : (orbitSet H z).card =
      ∑ b, if shift z b ∈ H then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]
    rfl
  simp_rw [hv]
  rw [sum_comm]
  simp only [key, sum_const, card_univ, smul_eq_mul]

lemma orbit_max {k : ℕ} (H : Finset (Fin k → G)) :
    ∃ z, Fintype.card G * H.card ≤ (Fintype.card G)^k * (orbitSet H z).card := by
  obtain ⟨z, _, hm⟩ := exists_max_image univ (fun z => (orbitSet H z).card)
    univ_nonempty
  refine ⟨z, ?_⟩
  have hb := sum_le_card_nsmul univ (fun z' => (orbitSet H z').card)
    (orbitSet H z).card hm
  rwa [orbit_sum, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul] at hb

lemma sample_size {R : ℝ} (hR : 2 ≤ R) :
    ∃ k : ℕ, 0 < k ∧ 2*R ≤ k * (R⁻¹)^2 ∧ (k:ℝ)*R + 1 ≤ R^6 := by
  have hr : 0 < R := by linarith
  let k := ⌈2*R^3⌉₊
  have h₁ : 2*R^3 ≤ (k:ℝ) := Nat.le_ceil _
  have h₂ : (k:ℝ) < 2*R^3+1 := Nat.ceil_lt_add_one (by positivity)
  have hp : 0 < (k:ℝ) := lt_of_lt_of_le (by positivity) h₁
  refine ⟨k, by exact_mod_cast hp, ?_, ?_⟩
  · rw [inv_pow, ← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  · have hr₁ : 1 ≤ R := by linarith
    have hk : (k:ℝ) ≤ 3*R^3 := by linarith [one_le_pow₀ hr₁ (n := 3)]
    calc
      _ ≤ 3*R^3 * R + 1 := by gcongr
      _ ≤ R^4 * R^2 := by
        have hs : 4 ≤ R^2 := by nlinarith
        nlinarith [one_le_pow₀ hr₁ (n := 4),
          mul_le_mul_of_nonneg_left hs (show 0 ≤ R^4 by positivity)]
      _ = R^6 := by ring

lemma size_of_orbit {k : ℕ} {p M H T R : ℝ}
    (hM : 0 < M) (hp : 0 ≤ p) (hT : 0 ≤ T)
    (hd : p ≤ M * Real.exp R)
    (hh : M^k ≤ 2 * H) (ho : p * H ≤ p^k * T)
    (hk : (k:ℝ)*R + 1 ≤ R^6) : p ≤ T * Real.exp (R^6) := by
  have h₂ : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hcost : 2 * Real.exp (k*R) ≤ Real.exp (R^6) := by
    calc
      _ ≤ Real.exp 1 * Real.exp (k*R) := mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le
      _ ≤ _ := by rw [← Real.exp_add, add_comm]; exact Real.exp_le_exp.mpr hk
  apply le_of_mul_le_mul_left _ (pow_pos hM k)
  calc
    _ ≤ 2 * (p * H) := by linarith [mul_le_mul_of_nonneg_right hh hp]
    _ ≤ 2 * (p^k * T) := by gcongr
    _ ≤ 2 * ((M * Real.exp R)^k * T) := by gcongr
    _ = M^k * (T * (2 * Real.exp (k*R))) := by
      rw [mul_pow, Real.exp_nat_mul]
      ring
    _ ≤ _ := by gcongr

lemma shifts {R : ℝ} (hR : 2 ≤ R) (A : Finset G) (ha : A.Nonempty)
    (hd : (Fintype.card G : ℝ) ≤ A.card * Real.exp R)
    (d : G → ℝ) (hd₀ : ∀ x, 0 ≤ d x) (hd₁ : ∀ x, d x ≤ 1) :
    ∃ S : Finset G, S.Nonempty ∧
      (Fintype.card G : ℝ) ≤ S.card * Real.exp (R^6) ∧
      ∀ u ∈ S, ∀ v, |valAt A d (v-u) - valAt A d v| ≤ 4/R := by
  obtain ⟨k, hk, hkt, hkc⟩ := sample_size hR
  have hr : 0 < R := by linarith
  have ht : 0 < R⁻¹ := inv_pos.mpr hr
  have ht' : |R⁻¹| ≤ 1 := by
    rw [abs_of_pos ht]
    exact inv_le_one_of_one_le₀ (by linarith)
  let H := good A d R⁻¹ k
  have hh : (A.card : ℝ)^k ≤ 2 * (H.card : ℝ) := many_good A ha d hd₀ hd₁ hR ht' hd hkt
  obtain ⟨z, hz⟩ := orbit_max H
  let T := orbitSet H z
  have ho : (Fintype.card G : ℝ) * H.card ≤ (Fintype.card G : ℝ)^k * T.card :=
    by exact_mod_cast hz
  have hm : (0:ℝ) < A.card := by exact_mod_cast ha.card_pos
  have hT := size_of_orbit hm (by positivity) (by positivity) hd hh ho hkc
  have hTne : T.Nonempty := by
    by_contra ht0
    rw [not_nonempty_iff_eq_empty.mp ht0, card_empty, Nat.cast_zero, zero_mul] at hT
    exact (by positivity : (0:ℝ) < Fintype.card G).not_ge hT
  obtain ⟨c,hc⟩ := hTne
  have ih : Function.Injective (fun b : G => b-c) := fun _ _ h => sub_left_inj.mp h
  refine ⟨T.image (fun b => b-c), ⟨c-c, mem_image_of_mem _ hc⟩, ?_, ?_⟩
  · rwa [card_image_of_injective T ih]
  intro u hu v
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
  rw [div_eq_mul_inv]
  exact shift_control ha hk ht (mem_filter.mp hb).2 (mem_filter.mp hc).2 v

lemma uniform_sum {α : Type} (A : Finset α) (ha : A.Nonempty) (g : α → ℝ) :
    (Law.uniform A ha).expect g = (A.card : ℝ)⁻¹ * ∑ x ∈ A, g x := by
  change (∑ x : ↥A, (A.card : ℝ)⁻¹ * g x) = _
  rw [← mul_sum, sum_coe_sort]

lemma event_eq {p : ℕ} (A : Finset (ZMod p)) (ha : A.Nonempty)
    (d : ZMod p → ℝ) (v : ZMod p) : event A ha d v = valAt A d v := by
  simp only [event, uniform_sum, valAt, mean]

end Sampling

theorem empirical {p : ℕ} [Fact p.Prime] {R : ℝ} (hR : 2 ≤ R)
    (A : Finset (ZMod p)) (ha : A.Nonempty)
    (hd : (p : ℝ) ≤ (A.card : ℝ) * Real.exp R)
    (d : ZMod p → ℝ) (hd₀ : ∀ x, 0 ≤ d x) (hd₁ : ∀ x, d x ≤ 1) :
    ∃ S : Finset (ZMod p), S.Nonempty ∧ (p : ℝ) ≤ (S.card : ℝ) * Real.exp (R^6) ∧
      ∀ u ∈ S, ∀ v, |event A ha d (v-u) - event A ha d v| ≤ 4/R := by
  have hh : (Fintype.card (ZMod p) : ℝ) ≤ A.card * Real.exp R := by
    rwa [ZMod.card]
  obtain ⟨S,hS,hsize,hper⟩ := Sampling.shifts hR A ha hh d hd₀ hd₁
  refine ⟨S,hS,by rwa [ZMod.card] at hsize, ?_⟩
  intro u hu v
  rw [Sampling.event_eq, Sampling.event_eq]
  exact hper u hu v

end Spectral

namespace Spectral

/-! Common spectral directions, for the step corresponding to Lemma 3.3
of Qiu, Hexagon 2612.03576v1. A maximizer of the mean row size minus
a charge for global frequencies makes the counting argument finite. -/
namespace Joint
open Finset
variable {p : ℕ} [Fact p.Prime]

def Row (M w : ℝ) (Γ s d : Finset (ZMod p)) : Prop :=
  d ⊆ s ∧ Diss d ∧
    ∀ x, (∀ a ∈ Γ, ‖χ a x - 1‖ ≤ w) → ∀ a ∈ d, ‖χ a x - 1‖ ≤ 2 * M * w

def Miss (s t d : Finset (ZMod p)) : Prop :=
  ∃ a ∈ s, a ∈ t ∧ ¬ Spans d a

omit [Fact p.Prime] in
lemma spans_mem {d : Finset (ZMod p)} {a : ZMod p} (ha : a ∈ d) : Spans d a := by
  exact ⟨{a}, singleton_subset_iff.mpr ha, ∅, empty_subset _, by simp⟩

lemma row_empty (s : Finset (ZMod p)) (M w : ℝ) : Row M w ∅ s ∅ := by
  refine ⟨empty_subset _, ?_, by simp⟩
  intro a ha b hb _
  rw [subset_empty.mp ha, subset_empty.mp hb]

lemma grow {s t Γ d C : Finset (ZMod p)} {M w : ℝ}
    (hd : Row M w Γ s d) (hw : 0 ≤ w) (hc : (C.card : ℝ) ≤ M)
    (hC : ∀ a ∈ t, Spans C a) :
    ∃ d' : Finset (ZMod p), Row M w (Γ ∪ C) s d' ∧
      (d.card : ℝ) + (if Miss s t d then 1 else 0) ≤ (d'.card : ℝ) := by
  have old : Row M w (Γ ∪ C) s d := by
    refine ⟨hd.1, hd.2.1, ?_⟩
    intro x hx
    exact hd.2.2 x (fun a ha => hx _ (mem_union_left _ ha))
  by_cases h : Miss s t d
  · rw [ite_eq_left h]
    obtain ⟨a,ha,hat,hn⟩ := h
    have had : a ∉ d := fun h => hn (spans_mem h)
    refine ⟨insert a d, ⟨insert_subset_iff.mpr ⟨ha, hd.1⟩, sparse_insert hd.2.1 hn, ?_⟩, ?_⟩
    · intro x hx ξ hξ
      rcases mem_insert.mp hξ with rfl|hξ
      · apply (spans_phase (hC _ hat) x hw (fun i hi => hx i (mem_union_right _ hi))).trans
        gcongr
      · exact old.2.2 x hx ξ hξ
    · rw [card_insert_of_notMem had, Nat.cast_add, Nat.cast_one]
  · exact ⟨d, old, by rw [ite_eq_right h, add_zero]⟩

def potential (R M : ℝ) (P : Law (ZMod p)) (Γ : Finset (ZMod p))
    (D : ZMod p → Finset (ZMod p)) : ℝ :=
  R * M * P.expect (fun i => ((D i).card : ℝ)) - (Γ.card : ℝ)

lemma maximize (S : ZMod p → Finset (ZMod p)) (R M w : ℝ) (P : Law (ZMod p)) :
    ∃ (Γ : Finset (ZMod p)) (D : ZMod p → Finset (ZMod p)),
      (∀ i, Row M w Γ (S i) (D i)) ∧ 0 ≤ potential R M P Γ D ∧
      ∀ (T : Finset (ZMod p)) (E : ZMod p → Finset (ZMod p)),
        (∀ i, Row M w T (S i) (E i)) →
          potential R M P T E ≤ potential R M P Γ D := by
  let pool : Finset (Finset (ZMod p) × (ZMod p → Finset (ZMod p))) :=
    univ.filter fun q => ∀ i, Row M w q.1 (S i) (q.2 i)
  have h0 : (∅, fun _ => ∅) ∈ pool :=
    mem_filter.mpr ⟨mem_univ _, fun _ => row_empty _ _ _⟩
  obtain ⟨⟨Γ,D⟩, hd, hm⟩ := exists_max_image pool
    (fun q => potential R M P q.1 q.2) ⟨_,h0⟩
  refine ⟨Γ, D, (mem_filter.mp hd).2, ?_, ?_⟩
  · have h := hm _ h0
    simpa only [potential, card_empty, Nat.cast_zero, Law.expect_zero, mul_zero, sub_zero] using h
  · intro T E he
    exact hm (T,E) (mem_filter.mpr ⟨mem_univ _, he⟩)

lemma column {R M w : ℝ} (hr : 0 < R) (hm : 0 < M) (hw : 0 ≤ w)
    (P : Law (ZMod p)) (S : ZMod p → Finset (ZMod p))
    (hc : ∀ i s, s ⊆ S i → Diss s → (s.card : ℝ) ≤ M)
    {Γ : Finset (ZMod p)} {D : ZMod p → Finset (ZMod p)}
    (hd : ∀ i, Row M w Γ (S i) (D i))
    (hmax : ∀ (T : Finset (ZMod p)) (E : ZMod p → Finset (ZMod p)),
        (∀ i, Row M w T (S i) (E i)) →
          potential R M P T E ≤ potential R M P Γ D)
    (j : ZMod p) :
    P.expect (fun i => if Miss (S i) (S j) (D i) then 1 else 0) ≤ 1/R := by
  obtain ⟨C, hsub, hdis, hspan⟩ := sparse_cover (S j)
  have hsize := hc j C hsub hdis
  choose E hrow he using fun i => grow (hd i) hw hsize hspan
  have hpay : P.expect (fun i => ((D i).card : ℝ)) +
      P.expect (fun i => if Miss (S i) (S j) (D i) then 1 else 0) ≤
      P.expect (fun i => ((E i).card : ℝ)) := by
    rw [← Law.expect_add]
    exact P.expect_mono (fun i _ => he i)
  have hrev := hmax (Γ ∪ C) E hrow
  unfold potential at hrev
  have hcost : ((Γ ∪ C).card : ℝ) ≤ (Γ.card : ℝ) + (C.card : ℝ) := by
    exact_mod_cast card_union_le Γ C
  rw [le_div_iff₀ hr]
  apply le_of_mul_le_mul_left _ hm
  linarith [mul_le_mul_of_nonneg_left hpay (mul_pos hr hm).le]

lemma choose_box {R M w : ℝ} (hr : 0 < R) (hm : 0 < M) (hw : 0 ≤ w)
    (P : Law (ZMod p)) (S : ZMod p → Finset (ZMod p))
    (hc : ∀ i s, s ⊆ S i → Diss s → (s.card : ℝ) ≤ M) :
    ∃ (Γ : Finset (ZMod p)) (bad : ZMod p → ZMod p → Prop),
      (Γ.card : ℝ) ≤ R * M * M ∧
      P.expect (fun i => P.expect (fun j => if bad i j then 1 else 0)) ≤ 1/R ∧
      ∀ i j, ¬ bad i j → ∀ x, (∀ a ∈ Γ, ‖χ a x - 1‖ ≤ w) →
        ∀ ξ ∈ S i, ξ ∈ S j → ‖χ ξ x - 1‖ ≤ 2 * M * (2 * M * w) := by
  obtain ⟨Γ, D, hd, hp, hmax⟩ := maximize S R M w P
  refine ⟨Γ, fun i j => Miss (S i) (S j) (D i), ?_, ?_, ?_⟩
  · have hpay : P.expect (fun i => ((D i).card : ℝ)) ≤ M :=
      P.expect_le fun i _ => hc i _ (hd i).1 (hd i).2.1
    exact (sub_nonneg.mp hp).trans (mul_le_mul_of_nonneg_left hpay (mul_pos hr hm).le)
  · rw [Law.expect_swap P P (fun i j => if Miss (S i) (S j) (D i) then 1 else 0)]
    exact P.expect_le fun j _ => column hr hm hw P S hc hd hmax j
  intro i j hgood x hx ξ hi hj
  have hsp : Spans (D i) ξ := by
    by_contra hn
    exact hgood ⟨ξ, hi, hj, hn⟩
  have hsize := hc i _ (hd i).1 (hd i).2.1
  apply (spans_phase hsp x (show 0 ≤ 2 * M * w by positivity) ((hd i).2.2 x hx)).trans
  gcongr

lemma power_budget {R : ℝ} (hR : 2 ≤ R) :
    2 * R^88 * (2 * R^88 * Real.exp (-(R^200))) ≤ Real.exp (-(R^10)) := by
  have h1 : 1 ≤ R := by linarith
  have hr : 0 < R := by linarith
  have hlarge : R^178 + R^10 ≤ R^200 := by
    calc
      _ ≤ R^178 + R^178 := add_le_add_right (pow_le_pow_right₀ h1 (by decide)) _
      _ = 2 * R^178 := by ring
      _ ≤ R * R^178 := by gcongr
      _ = R^179 := by ring
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  have hcharge : 4 * R^176 ≤ Real.exp (R^178) := by
    calc
      _ ≤ R^2 * R^176 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = R^178 := by ring
      _ ≤ _ := by linarith [Real.add_one_le_exp (R^178)]
  calc
    _ = 4 * R^176 * Real.exp (-(R^200)) := by ring
    _ ≤ Real.exp (R^178) * Real.exp (-(R^200)) := by gcongr
    _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)

lemma near_phase (T : Box p) {x : ZMod p} (hx : T.near x) :
    ∀ a ∈ T.Γ, ‖χ a x - 1‖ ≤ T.w := by
  intro a ha
  have hm : a ∈ insert 0 T.Γ := mem_insert_of_mem ha
  exact (le_sup' (fun i => ‖χ i x - 1‖) hm).trans hx

lemma assemble {R M Q τ : ℝ} (hr : 0 < R) (hm : 0 < M) (hq : 0 ≤ Q)
    (hbudget : R * M * M ≤ Q) (hphase : 2 * M * (2 * M * Real.exp (-Q)) ≤ τ)
    (P : Law (ZMod p)) (S : ZMod p → Finset (ZMod p))
    (hc : ∀ i s, s ⊆ S i → Diss s → (s.card : ℝ) ≤ M) :
    ∃ (T : Box p) (bad : ZMod p → ZMod p → Prop), T.cost Q ∧
      P.expect (fun i => P.expect (fun j => if bad i j then 1 else 0)) ≤ 1/R ∧
      ∀ i j, ¬ bad i j → ∀ x, T.near x →
        ∀ ξ ∈ S i, ξ ∈ S j → ‖χ ξ x - 1‖ ≤ τ := by
  let w := Real.exp (-Q)
  have hw : 0 < w := Real.exp_pos _
  have hw' : w ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq)
  obtain ⟨Γ,bad,hsize,hprob,hph⟩ := choose_box hr hm hw.le P S hc
  let T : Box p := ⟨Γ,w,hw,hw'⟩
  refine ⟨T,bad,⟨hsize.trans hbudget,le_rfl⟩,hprob,?_⟩
  intro i j hg x hx ξ hi hj
  exact (hph i j hg x (near_phase T hx) ξ hi hj).trans hphase

lemma rank_budget {R : ℝ} (hR : 2 ≤ R) : R * R^88 * R^88 ≤ R^200 := by
  rw [show R * R^88 * R^88 = R^177 by ring]
  exact pow_le_pow_right₀ (by linarith) (by decide)

lemma assemble_powers {R : ℝ} (a b c : ℕ) (hr : 0 < R)
    (hbudget : R * R^a * R^a ≤ R^b)
    (hphase : 2 * R^a * (2 * R^a * Real.exp (-(R^b))) ≤ Real.exp (-(R^c)))
    (P : Law (ZMod p)) (S : ZMod p → Finset (ZMod p))
    (hc : ∀ i s, s ⊆ S i → Diss s → (s.card : ℝ) ≤ R^a) :
    ∃ (T : Box p) (bad : ZMod p → ZMod p → Prop), T.cost (R^b) ∧
      P.expect (fun i => P.expect (fun j => if bad i j then 1 else 0)) ≤ 1/R ∧
      ∀ i j, ¬ bad i j → ∀ x, T.near x →
        ∀ ξ ∈ S i, ξ ∈ S j → ‖χ ξ x - 1‖ ≤ Real.exp (-(R^c)) :=
  @assemble p _ R (R^a) (R^b) (Real.exp (-(R^c)))
    hr (pow_pos hr a) (pow_nonneg hr.le b) hbudget hphase P S hc

end Joint

theorem common_phase {p : ℕ} [Fact p.Prime] {R : ℝ} (hR : 2 ≤ R)
    (P : Law (ZMod p)) (S : ZMod p → Finset (ZMod p))
    (hc : ∀ i s, s ⊆ S i → Diss s → (s.card : ℝ) ≤ R^88) :
    ∃ (T : Box p) (bad : ZMod p → ZMod p → Prop), T.cost (R^200) ∧
      P.expect (fun i => P.expect (fun j => if bad i j then 1 else 0)) ≤ 1/R ∧
      ∀ i j, ¬ bad i j → ∀ x, T.near x →
        ∀ ξ ∈ S i, ξ ∈ S j → ‖χ ξ x - 1‖ ≤ Real.exp (-(R^10)) := by
  have hr : 0 < R := by linarith
  exact Joint.assemble_powers 88 200 10 hr
    (Joint.rank_budget hR) (Joint.power_budget hR) P S hc

end Spectral

namespace Spectral
variable {p : ℕ} [Fact p.Prime]

private theorem phase_swap (ξ x : ZMod p) : χ ξ x = χ x ξ := by
  simp only [χ, mul_comm ξ x]

private theorem phase_sum (ξ x y : ZMod p) : χ ξ (x+y) = χ ξ x * χ ξ y := by
  rw [phase_swap, phase_add, phase_swap x, phase_swap y]

private theorem phase_rev (ξ x : ZMod p) : χ ξ (-x) = star (χ ξ x) := by
  rw [phase_swap, phase_neg, phase_swap x]

private theorem phase_rev_norm (ξ x : ZMod p) : ‖χ ξ (-x) - 1‖ = ‖χ ξ x - 1‖ := by
  rw [phase_rev, ← star_one ℂ, ← star_sub, norm_star, star_one]

private theorem hat_sub (f g : ZMod p → ℝ) (ξ : ZMod p) :
    hat (fun x => f x - g x) ξ = hat f ξ - hat g ξ := by
  simp only [hat, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]

private theorem hat_pull (f : ZMod p → ℝ) (t ξ : ZMod p) :
    hat (fun x => f (x-t)) ξ = χ ξ t * hat f ξ := by
  rw [hat,hat,Finset.mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.addRight t) _ _ fun x => ?_
  change _ = (f (x+t-t) : ℂ) * χ ξ (x+t)
  rw [add_sub_cancel_right, phase_sum]
  ring

private theorem hat_act (P : Law (ZMod p)) (f : ZMod p → ℝ) (ξ : ZMod p) :
    hat (fun x => P.expect (fun a => f (x-a))) ξ = hat P.weight ξ * hat f ξ := by
  simp only [hat, Law.expect_eq_weight_sum, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_assoc]
  change _ = _ * (χ ξ a * hat f ξ)
  rw [← hat_pull, hat, Finset.mul_sum]
  simp only [mul_assoc]

private theorem hat_conv (P Q : Law (ZMod p)) (ξ : ZMod p) :
    hat (P.conv Q).weight ξ = hat P.weight ξ * hat Q.weight ξ := by
  rw [← hat_act]
  congr 1
  funext x
  rw [Law.weight_conv, Law.expect_eq_weight_sum]

private theorem hat_inner (f : ZMod p → ℝ) (x : ZMod p) :
    (∑ ξ, χ ξ x * star (hat f ξ)) = (p : ℂ) * (f x : ℂ) := by
  simp only [hat, star_sum, star_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ y, (∑ ξ, χ x ξ * star (χ y ξ)) * (f y : ℂ) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [phase_swap ξ x, phase_swap ξ y, mul_assoc]
      simp
    _ = _ := by simp only [orthogonal]; simp [ite_mul]

private theorem parseval (f : ZMod p → ℝ) :
    ∑ ξ, ‖hat f ξ‖^2 = (p : ℝ) * ∑ x, (f x)^2 := by
  apply Complex.ofReal_injective
  push_cast
  have hs (z : ℂ) : (‖z‖ : ℂ)^2 = z * star z := (Complex.mul_conj' z).symm
  simp only [hs]
  calc
    _ = ∑ x, (f x : ℂ) * (∑ ξ, χ ξ x * star (hat f ξ)) := by
      conv_lhs => arg 2; ext ξ; lhs; rw [hat]
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [hat_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring

private theorem energy_l1 (f : ZMod p → ℝ) :
    (∑ x, |f x|)^2 ≤ ∑ ξ, ‖hat f ξ‖^2 := by
  rw [parseval]
  simpa [ZMod.card, sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq
    Finset.univ (fun _ : ZMod p => (1 : ℝ)) (fun x => |f x|)

private theorem hat_mass_le (P : Law (ZMod p)) (ξ : ZMod p) : ‖hat P.weight ξ‖ ≤ 1 := by
  rw [hat]
  refine (norm_sum_le _ _).trans ?_
  simpa [norm_mul, phase_norm, abs_of_nonneg (P.weight_nonneg _)] using P.total_weight.le

private theorem energy_bounded {f : ZMod p → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    ∑ ξ, ‖hat f ξ‖^2 ≤ (p : ℝ)^2 := by
  rw [parseval, sq (p : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    _ ≤ ∑ _ : ZMod p, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hf x) 2
    _ = _ := by simp [ZMod.card]

private theorem energy_mass (P : Law (ZMod p)) {R : ℝ}
    (h : ∀ x, (p : ℝ) * P.weight x ≤ R) :
    ∑ ξ, ‖hat P.weight ξ‖^2 ≤ R := by
  rw [parseval, Finset.mul_sum]
  calc
    _ ≤ ∑ x, R * P.weight x := Finset.sum_le_sum fun x _ => by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h x) (P.weight_nonneg x)
    _ = R := by rw [← Finset.mul_sum, P.total_weight, mul_one]

private theorem shift_l1 {u : ZMod p} {f g : ZMod p → ℝ} {η : ℝ}
    (hg : ∀ x, |g x| ≤ 1) (hη : 0 ≤ η)
    (hc : ∀ ξ, ‖χ ξ u - 1‖ * ‖hat f ξ‖ ≤ η * ‖hat g ξ‖) :
    ∑ x, |f (x+u) - f x| ≤ (p : ℝ) * η := by
  have ht (ξ : ZMod p) :
      ‖hat (fun x => f (x+u) - f x) ξ‖ = ‖χ ξ u - 1‖ * ‖hat f ξ‖ := by
    rw [hat_sub (fun x => f (x+u)) f]
    have he : hat (fun x => f (x+u)) ξ = χ ξ (-u) * hat f ξ := by
      simpa only [sub_neg_eq_add] using hat_pull f (-u) ξ
    rw [he, ← sub_one_mul, norm_mul, phase_rev_norm]
  have he : (∑ x, |f (x+u) - f x|)^2 ≤ ((p : ℝ)*η)^2 := by
    calc
      _ ≤ _ := energy_l1 (fun x => f (x+u) - f x)
      _ ≤ ∑ ξ, η^2 * ‖hat g ξ‖^2 := Finset.sum_le_sum fun ξ _ => by
        rw [ht, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (hc ξ) _
      _ ≤ _ := by
        rw [← Finset.mul_sum, mul_comm (p : ℝ), mul_pow]
        exact mul_le_mul_of_nonneg_left (energy_bounded hg) (sq_nonneg η)
  exact le_of_sq_le_sq he (by positivity)

private theorem near_phase (K : Box p) (u : ZMod p) (hu : K.near u) :
    ∀ ξ ∈ K.Γ, ‖χ ξ u - 1‖ ≤ K.w := by
  intro ξ hξ
  exact le_trans (Finset.le_sup' (fun i => ‖ZMod.stdAddChar (i*u) - 1‖)
    (Finset.mem_insert_of_mem hξ)) hu

omit [Fact p.Prime] in
private theorem uniform_mass (A : Finset (ZMod p)) (ha : A.Nonempty) {R : ℝ}
    (hd : (p : ℝ) ≤ A.card * Real.exp R) (x : ZMod p) :
    (p : ℝ) * (Law.uniform A ha).weight x ≤ Real.exp R := by
  rw [Law.weight_uniform]
  split
  · rw [← div_eq_mul_inv, div_le_iff₀ (by exact_mod_cast ha.card_pos), mul_comm]
    exact hd
  · rw [mul_zero]; exact (Real.exp_pos _).le

private theorem mul_exp_density {R a b : ℝ} (h : Real.exp (-R) * a ≤ b) :
    a ≤ b * Real.exp R := by
  rwa [Real.exp_neg, mul_comm, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h

private theorem hat_forward (P : Law (ZMod p)) (f : ZMod p → ℝ) (ξ : ZMod p) :
    hat (fun x => P.expect (fun a => f (x+a))) ξ =
      star (hat P.weight ξ) * hat f ξ := by
  simp only [hat, Law.expect_eq_weight_sum, Complex.ofReal_sum, Complex.ofReal_mul,
    star_sum, star_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : hat (fun x => f (x+a)) ξ = star (χ ξ a) * hat f ξ := by
    simpa only [sub_neg_eq_add, phase_rev] using hat_pull f (-a) ξ
  change _ = star (χ ξ a) * star (P.weight a : ℂ) * hat f ξ
  rw [mul_comm (star _), mul_assoc, ← h, hat, Finset.mul_sum]
  simp [mul_assoc]

private theorem raw_cost {R : ℝ} (hR : 2 ≤ R) (P : Law (ZMod p))
    (hν : ∀ x, (p : ℝ) * P.weight x ≤ Real.exp R)
    {s : Finset (ZMod p)} (hs : Diss s) (hφ : ∀ i ∈ s, 1 / (4*R) ≤ ‖hat P.weight i‖) :
    (s.card : ℝ) ≤ R^9 := by
  have hr : 0 < R := by linarith
  have h := chang P.weight_nonneg P.total_weight hν (by positivity : 0 < 1 / (4*R))
    (by rw [div_le_iff₀ (by positivity)]; linarith) hs hφ
  rw [div_pow, one_pow, ← div_eq_mul_one_div, div_le_iff₀ (by positivity)] at h
  calc
    _ ≤ 4 * R * (4 * R) ^ 2 := h
    _ = 2^6 * R^3 := by ring
    _ ≤ R^6 * R^3 := by gcongr
    _ = R^9 := by ring

private theorem phase_triv (ξ x : ZMod p) : ‖χ ξ x - 1‖ ≤ 2 := by
  simpa [phase_norm, one_add_one_eq_two] using norm_sub_le (χ ξ x) (1 : ℂ)

private theorem spectrum_raw {R : ℝ} (hR : 2 ≤ R) (P : Law (ZMod p))
    (hν : ∀ x, (p : ℝ) * P.weight x ≤ Real.exp R) :
    ∃ K : Box p, K.cost (R^12) ∧ ∀ x, K.near x →
      ∀ ξ, ‖χ ξ x - 1‖ * ‖hat P.weight ξ‖ ≤ 1 / R := by
  have hr : 0 < R := by linarith
  have h1 : 1 ≤ R := by linarith
  let S := Finset.univ.filter (fun ξ => 1/(4*R) ≤ ‖hat P.weight ξ‖)
  obtain ⟨Γ,hΓ,hD,hspan⟩ := sparse_cover S
  have hc := raw_cost hR P hν hD (fun i hi => (Finset.mem_filter.mp (hΓ hi)).2)
  let K : Box p := ⟨Γ, (R^12)⁻¹, by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ h1)⟩
  refine ⟨K, ⟨hc.trans (pow_le_pow_right₀ h1 (by decide)), ?_⟩, ?_⟩
  · rw [Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) (by positivity : 0 < R^12)).mpr
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  intro x hx ξ
  by_cases he : ξ ∈ S
  · have hs := spans_phase (hspan _ he) x K.pos.le (near_phase K x hx)
    calc
      _ ≤ ‖χ ξ x - 1‖ := mul_le_of_le_one_right (norm_nonneg _) (hat_mass_le _ _)
      _ ≤ 2 * (Γ.card : ℝ) * (R^12)⁻¹ := hs
      _ ≤ 2 * R^9 * (R^12)⁻¹ := by gcongr
      _ ≤ 1/R := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hr, one_mul]
        calc
          _ ≤ R * R^9 * R := by gcongr
          _ = R^11 := by ring
          _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  · have hs : ‖hat P.weight ξ‖ ≤ 1/(4*R) :=
      le_of_lt (not_le.mp (fun h => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))
    calc
      _ ≤ 2 * (1/(4*R)) := mul_le_mul (phase_triv _ _) hs (norm_nonneg _) (by norm_num)
      _ ≤ 1/R := by field_simp; norm_num

end Spectral
open Spectral in
theorem spectrum {p : ℕ} [Fact p.Prime] {R : ℝ} (hR : 2 ≤ R)
    (A : Finset (ZMod p)) (ha : A.Nonempty)
    (hd : Real.exp (-R) * p ≤ (A.card : ℝ))
    (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ K : Box p, K.cost (R^12) ∧ ∀ x : ZMod p, K.near x →
      (Law.uniform Finset.univ Finset.univ_nonempty).expect
        (fun y : ZMod p => |(Law.uniform A ha).expect (fun a => g (y+x+a)) -
          (Law.uniform A ha).expect (fun a => g (y+a))|) ≤ 1/R := by
  obtain ⟨K,hK,hs⟩ := spectrum_raw hR _ (uniform_mass A ha (mul_exp_density hd))
  refine ⟨K,hK, fun x hx => ?_⟩
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  rw [Law.expect_uniform, Finset.card_univ, ZMod.card, inv_mul_le_iff₀ hp]
  have hpos : 0 < R := by linarith
  refine shift_l1 (f := fun y => (Law.uniform A ha).expect (fun a => g (y+a))) (u := x)
    hg (by positivity) (fun ξ => ?_)
  rw [hat_forward, norm_mul, norm_star, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hs x hx ξ) (norm_nonneg _)

namespace Spectral
variable {p : ℕ}

private def smooth (P : Law (ZMod p)) (f : ZMod p → ℝ) : ℕ → ZMod p → ℝ
  | 0 => f
  | k + 1 => fun x => P.expect (fun a => smooth P f k (x-a))

private def window (P : Law (ZMod p)) (f : ZMod p → ℝ) (v : ZMod p) : ℝ :=
  P.expect (fun a => f (v+a))

private theorem smooth_window (P Q : Law (ZMod p)) (f : ZMod p → ℝ)
    (k : ℕ) (v : ZMod p) :
    window Q (smooth P f (k+1)) v = P.expect (fun u => window Q (smooth P f k) (v-u)) := by
  rw [window, smooth]
  change Q.expect (fun a => P.expect (fun u => smooth P f k (v+a-u))) = _
  rw [Law.expect_swap Q P (fun a u => smooth P f k (v+a-u))]
  simp only [window, add_sub_right_comm]

private theorem smooth_compare (P Q : Law (ZMod p)) (f : ZMod p → ℝ)
    {δ : ℝ} (ht : ∀ u ∈ P.support, ∀ v, |window Q f (v-u) - window Q f v| ≤ δ)
    (k : ℕ) (v : ZMod p) :
    |window Q (smooth P f k) v - window Q f v| ≤ (k : ℝ) * δ := by
  induction k generalizing v with
  | zero => simp [smooth]
  | succ k ih =>
    rw [smooth_window, ← P.expect_const (window Q f v), ← P.expect_sub]
    refine P.abs_expect_le_of_bound (fun u hu => ?_)
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (abs_sub_le _ (window Q f (v-u)) _).trans
      (add_le_add (ih (v-u)) (ht u hu v))

private theorem half_decay {R : ℝ} (hR : 2 ≤ R) :
    2 * ((1:ℝ)/2)^⌈16*R⌉₊ ≤ Real.exp (-(4*R)) := by
  have h : (1:ℝ)/2 ≤ Real.exp (-(1/2)) := by
    rw [Real.exp_neg,one_div]
    refine (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mpr ?_
    rw [← Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)]
    linarith [Real.log_two_gt_d9]
  calc
    _ ≤ Real.exp 1 * Real.exp (-(1/2))^⌈16*R⌉₊ := by
      gcongr
      linarith [Real.add_one_le_exp 1]
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      linarith [Nat.le_ceil (16*R)]

private theorem small_phase_cost {R : ℝ} (hR : 2 ≤ R) :
    2 * R^76 * Real.exp (-(R^80)) ≤ Real.exp (-(4*R)) := by
  have h1 : 1 ≤ R := by linarith
  have hr : 0 ≤ R := by linarith
  have hpow : 6 * R^76 ≤ R^80 := by
    calc
      _ ≤ R^4 * R^76 := by gcongr; nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hR 4]
      _ = _ := by rw [← pow_add]
  calc
    _ ≤ Real.exp (2*R^76) * Real.exp (-(R^80)) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2*R^76)]) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith [show R ≤ R^76 from le_self_pow₀ h1 (by decide)]

private theorem sample_loss {R : ℝ} (hR : 2 ≤ R) :
    (⌈16*R⌉₊:ℝ) * (4/R^12) ≤ 1/(12*R) := by
  have hr : 0 < R := by linarith
  have hc : (⌈16*R⌉₊:ℝ) ≤ 17*R := by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 16*R)]
  calc
    _ ≤ (17*R) * (4/R^12) := by gcongr
    _ ≤ _ := by
      have h : (2:ℝ)^10 ≤ R^10 := by gcongr
      field_simp
      linarith

variable [Fact p.Prime]

private theorem hat_smooth (P : Law (ZMod p)) (f : ZMod p → ℝ) (k : ℕ) (ξ : ZMod p) :
    hat (smooth P f k) ξ = (hat P.weight ξ)^k * hat f ξ := by
  induction k with
  | zero => simp [smooth]
  | succ k ih => rw [smooth, hat_act, ih, pow_succ', mul_assoc]

private theorem uniform_sub (A : Finset (ZMod p)) (ha : A.Nonempty)
    (g : ZMod p → ℝ) (x : ZMod p) :
    |window (Law.uniform A ha) g x - window (Law.uniform A ha) g 0| ≤
      (A.card : ℝ)⁻¹ * ∑ y, |g (y + x) - g y| := by
  rw [window,window,← Law.expect_sub]
  refine (Law.abs_expect_le _ _).trans ?_
  rw [Law.expect_uniform]
  simp only [zero_add, add_comm x]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity))
    (by positivity)


private theorem half_rank (P : Law (ZMod p)) {L : ℝ}
    (hm : ∀ x, (p : ℝ)*P.weight x ≤ Real.exp L)
    {s : Finset (ZMod p)} (hs : Diss s)
    (he : ∀ ξ ∈ s, 1/2 ≤ ‖hat P.weight ξ‖) : (s.card : ℝ) ≤ 16*L := by
  linarith [chang P.weight_nonneg P.total_weight hm (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) hs he]

private theorem smooth_tiny {R : ℝ} (hR : 2 ≤ R) (P : Law (ZMod p))
    (hm : ∀ x, (p : ℝ) * P.weight x ≤ Real.exp (R^72)) :
    ∃ K : Box p, K.cost (R^80) ∧ ∀ x, K.near x →
      ∀ ξ, ‖χ ξ x - 1‖ * ‖hat P.weight ξ‖^⌈16*R⌉₊ ≤ Real.exp (-(4*R)) := by
  have h1 : 1 ≤ R := by linarith
  let S := Finset.univ.filter (fun ξ => 1/2 ≤ ‖hat P.weight ξ‖)
  obtain ⟨Γ,hΓ,hD,hspan⟩ := sparse_cover S
  have hc : (Γ.card : ℝ) ≤ R^76 := by
    calc
      _ ≤ 16 * R^72 := half_rank P hm hD (fun i hi => (Finset.mem_filter.mp (hΓ hi)).2)
      _ ≤ R^4 * R^72 := by
        gcongr
        exact le_trans (by norm_num : (16:ℝ) ≤ 2^4) (pow_le_pow_left₀ (by norm_num) hR _)
      _ = _ := by rw [← pow_add]
  let K : Box p := ⟨Γ, Real.exp (-(R^80)), Real.exp_pos _,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩
  refine ⟨K, ⟨hc.trans (pow_le_pow_right₀ h1 (by decide)), le_rfl⟩, ?_⟩
  intro x hx ξ
  by_cases he : ξ ∈ S
  · calc
      _ ≤ ‖χ ξ x - 1‖ := mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (hat_mass_le P ξ))
      _ ≤ 2 * (Γ.card : ℝ) * K.w := spans_phase (hspan _ he) x K.pos.le (near_phase K x hx)
      _ ≤ 2 * R^76 * K.w := by gcongr
      _ ≤ _ := small_phase_cost hR
  · have ht : ‖hat P.weight ξ‖ ≤ 1/2 :=
      le_of_lt (not_le.mp (fun h => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))
    exact (mul_le_mul (phase_triv _ _) (pow_le_pow_left₀ (norm_nonneg _) ht _)
      (by positivity) (by norm_num)).trans (half_decay hR)

private theorem smooth_window_loss {R : ℝ} (hR : 2 ≤ R)
    (A : Finset (ZMod p)) (ha : A.Nonempty) (hd : (p:ℝ) ≤ A.card * Real.exp R)
    {f : ZMod p → ℝ} (hf : ∀ x, |f x| ≤ 1) (P : Law (ZMod p))
    {x : ZMod p} (ht : ∀ ξ, ‖χ ξ x - 1‖ * ‖hat P.weight ξ‖^⌈16*R⌉₊ ≤ Real.exp (-(4*R))) :
    |window (Law.uniform A ha) (smooth P f ⌈16*R⌉₊) x -
      window (Law.uniform A ha) (smooth P f ⌈16*R⌉₊) 0| ≤ 1/(3*R) := by
  have hr : 0 < R := by linarith
  have hl := shift_l1 (u := x) (f := smooth P f ⌈16*R⌉₊) hf
    (Real.exp_pos (-(4*R))).le (fun ξ => by
      rw [hat_smooth, norm_mul, norm_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (ht ξ) (norm_nonneg _))
  refine (uniform_sub _ _ _ _).trans ?_
  rw [inv_mul_le_iff₀ (by exact_mod_cast ha.card_pos : (0:ℝ)<A.card)]
  refine hl.trans ((mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le).trans ?_)
  rw [mul_assoc, ← Real.exp_add, show R + -(4*R) = -(3*R) by ring, Real.exp_neg, one_div]
  exact mul_le_mul_of_nonneg_left
    ((inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))) (by positivity)

private theorem detect_event {R δ : ℝ} (hR : 2 ≤ R)
    (hδ : 1/R ≤ δ)
    (A : Finset (ZMod p)) (ha : A.Nonempty)
    (hd : (p:ℝ) ≤ A.card * Real.exp R)
    (d : ZMod p → ℝ) (hn : ∀ x, 0 ≤ d x) (hu : ∀ x, d x ≤ 1)
    (he : δ ≤ event A ha d 0) :
    ∃ B : Box p, B.cost (R^80) ∧ ∀ x, B.near x → δ/2 ≤ event A ha d x := by
  have hr : 0 < R := by linarith
  have hh : R ≤ R^12 := le_self_pow₀ (by linarith) (by decide)
  obtain ⟨S,hS,hsp,hshift⟩ := empirical (hR.trans hh) A ha
    (hd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh) (by positivity))) d hn hu
  rw [← pow_mul, show 12*6=72 by decide] at hsp
  let P := Law.uniform S hS
  let Q := Law.uniform A ha
  let f := fun x => Q.expect (fun a => d (x-a))
  have hf (x) : |f x| ≤ 1 := Q.abs_expect_le_of_bound fun a _ => by
    rw [abs_of_nonneg (hn _)]
    exact hu _
  obtain ⟨B,hB,hb⟩ := smooth_tiny hR P (uniform_mass S hS hsp)
  refine ⟨B,hB,fun x hx => ?_⟩
  have hnear (v) : |window Q (smooth P f ⌈16*R⌉₊) v - event A ha d v| ≤ 1/(12*R) :=
    (smooth_compare P Q f (fun u h v =>
      hshift u ((Law.mem_support_uniform S hS _).mp h) v) _ v).trans (sample_loss hR)
  have hw := smooth_window_loss hR A ha hd hf P (hb x hx)
  have hq : (1:ℝ)/(12*R) + 1/(3*R) + 1/(12*R) = 1/R/2 := by field_simp; ring
  change |window Q _ x - window Q _ 0| ≤ _ at hw
  linarith [(abs_le.mp (hnear x)).2, (abs_le.mp (hnear 0)).1, (abs_le.mp hw).1]

end Spectral

open Spectral in
theorem event_box {p : ℕ} [Fact p.Prime] {R δ : ℝ} (hR : 2 ≤ R)
    (hδ : 1/R ≤ δ) (hδ' : δ ≤ 1)
    (A D : Finset (ZMod p)) (ha : A.Nonempty)
    (hd : Real.exp (-R) * p ≤ (A.card : ℝ))
    (he : δ ≤ (Law.uniform A ha).expect (fun a =>
      (Law.uniform A ha).expect (fun b => if a-b ∈ D then 1 else 0))) :
    ∃ (h₀ : ZMod p) (B : Box p), B.cost (R^80) ∧
      δ/2 ≤ B.ν.expect (fun u => if h₀+u ∈ D then 1 else 0) := by
  let d : ZMod p → ℝ := fun w => if w ∈ D then 1 else 0
  have hd₀ (w) : 0 ≤ d w := by unfold d; split <;> norm_num
  have hd₁ (w) : d w ≤ 1 := by unfold d; split <;> norm_num
  have he₀ : min δ 1 ≤ event A ha d 0 := by
    simpa only [event, d, zero_add, min_eq_left hδ'] using he
  rw [min_eq_left hδ'] at he₀
  obtain ⟨B,hB,hg⟩ := detect_event hR hδ A ha (mul_exp_density hd) d hd₀ hd₁ he₀
  have hu := B.ν.le_expect (f := event A ha d) (fun x hx => hg x (box_support B hx))
  let Q := Law.uniform A ha
  let k := fun a b u => d (u + a - b)
  have ha₁ : δ/2 ≤ Q.expect (fun a => B.ν.expect (fun u => Q.expect (fun b => k a b u))) := by
    rw [← Law.expect_swap B.ν Q (fun u a => Q.expect (fun b => k a b u))]
    exact hu
  obtain ⟨a,_,ha₂⟩ := Q.exists_expect_le
    (f := fun a => B.ν.expect (fun u => Q.expect (fun b => k a b u)))
  have hb := ha₁.trans ha₂
  rw [Law.expect_swap B.ν Q (fun u b => k a b u)] at hb
  obtain ⟨b,_,h₁⟩ := Q.exists_expect_le (fun b => B.ν.expect (k a b))
  refine ⟨a-b,B,hB, (hb.trans h₁).trans ?_⟩
  refine B.ν.expect_mono (fun u _ => ?_)
  change d (u+a-b) ≤ d (a-b+u)
  rw [show u+a-b = a-b+u by abel]

namespace Spectral
variable {p : ℕ} [Fact p.Prime]

private theorem hat_bound (f : ZMod p → ℝ) (ξ : ZMod p) :
    ‖hat f ξ‖ ≤ ∑ x, |f x| := by
  rw [hat]
  exact (norm_sum_le _ _).trans (by simp [phase_norm])

private theorem hat_move (f : ZMod p → ℝ) (ξ u : ZMod p) :
    ‖χ ξ u - 1‖ * ‖hat f ξ‖ ≤ ∑ x, |f (x+u) - f x| := by
  have h := hat_bound (fun x => f (x+u) - f x) ξ
  have he : hat (fun x => f (x+u)) ξ = χ ξ (-u) * hat f ξ := by
    simpa only [sub_neg_eq_add] using hat_pull f (-u) ξ
  rw [hat_sub (fun x => f (x+u)) f, he, ← sub_one_mul, norm_mul, phase_rev_norm] at h
  exact h

private theorem half_of_phase (P : Law (ZMod p)) (ξ : ZMod p)
    (h : ∀ x ∈ P.support, ‖χ ξ x - 1‖ ≤ 1/2) : 1/2 ≤ ‖hat P.weight ξ‖ := by
  have he : hat P.weight ξ - 1 = ∑ x, (P.weight x : ℂ)*(χ ξ x-1) := by
    simp only [hat, mul_sub, mul_one, Finset.sum_sub_distrib, ← Complex.ofReal_sum,
      P.total_weight, Complex.ofReal_one]
  have hl : ‖hat P.weight ξ - 1‖ ≤ 1/2 := by
    rw [he]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ x, P.weight x * (1/2) := Finset.sum_le_sum fun x _ => by
        by_cases hx : P.weight x = 0
        · simp [hx]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P.weight_nonneg _)]
        exact mul_le_mul_of_nonneg_left (h x (P.mem_support_of_weight_ne_zero hx))
          (P.weight_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, P.total_weight, one_mul]
  have ht := norm_sub_norm_le (1:ℂ) (hat P.weight ξ)
  rw [norm_one, norm_sub_rev] at ht
  linarith

private theorem narrow_move {R : ℝ} (hR : 2 ≤ R) :
    Real.exp (R^7) * Real.exp (-(R^12)) ≤ (1/2) * Real.exp (-(R^10)) := by
  have h1 : 1 ≤ R := by linarith
  have h7 : R^7 ≤ R^10 := pow_le_pow_right₀ h1 (by decide)
  have hp : 3 * R^10 ≤ R^12 := by
    calc
      _ ≤ R^2 * R^10 := by gcongr; nlinarith
      _ = _ := by rw [← pow_add]
  rw [← Real.exp_add, one_div, inv_mul_eq_div, le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ Real.exp (R^7 + -(R^12)) * Real.exp 1 :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith [one_le_pow₀ (n := 10) h1]

private def big (R : ℝ) (P : Law (ZMod p)) : Finset (ZMod p) :=
  Finset.univ.filter fun ξ => Real.exp (-(R^10)) < ‖hat P.weight ξ‖

private theorem tent_rank {R : ℝ} (hR : 2 ≤ R)
    (B : Box p) (hB : B.cost R)
    (s : Finset (ZMod p)) (hs : s ⊆ big R B.ν) (he : Diss s) :
    (s.card : ℝ) ≤ R^88 := by
  have h1 : 1 ≤ R := by linarith
  have h12 := le_self_pow₀ h1 (by decide : 12 ≠ 0)
  let K : Box p := ⟨B.Γ,Real.exp (-(R^12)),Real.exp_pos _,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩
  have hc : K.cost (R^12) := ⟨hB.1.trans h12,le_rfl⟩
  have ht (ξ) (hξ : ξ ∈ s) : 1/2 ≤ ‖hat K.ν.weight ξ‖ := by
    apply half_of_phase
    intro x hx
    have hsmall : Box.phase B.Γ x ≤ Real.exp (-(R^12)) := box_support K hx
    have hb : Real.exp (-(R^10)) < ‖hat B.ν.weight ξ‖ := (Finset.mem_filter.mp (hs hξ)).2
    apply le_of_mul_le_mul_right _ (lt_trans (Real.exp_pos _) hb)
    calc
      _ ≤ _ := hat_move B.ν.weight ξ x
      _ ≤ _ := tent_move B hR hB x
      _ ≤ _ := mul_le_mul_of_nonneg_left hsmall (Real.exp_pos _).le
      _ ≤ _ := narrow_move hR
      _ ≤ _ := mul_le_mul_of_nonneg_left hb.le (by norm_num)
  calc
    _ ≤ 16 * (R^12)^7 := half_rank K.ν (tent_mass K (hR.trans h12) hc) he ht
    _ ≤ R^4 * (R^12)^7 := by
      gcongr
      exact le_trans (by norm_num : (16:ℝ) ≤ 2^4) (pow_le_pow_left₀ (by norm_num) hR _)
    _ = _ := by rw [← pow_mul, ← pow_add]

private theorem small_product {d a b u : ℝ} (hd₀ : 0 ≤ d) (hd : d ≤ 2)
    (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (hb : b ≤ 1)
    (hu : 0 ≤ u) (hs : u < a → u < b → d ≤ u) :
    (d * (a*b))^2 ≤ 4 * u^2 * (a^2 + b^2) := by
  have hl (h : d * (a*b) ≤ 2*u*a) :
      (d * (a*b))^2 ≤ 4 * u^2 * (a^2 + b^2) := by
    calc
      _ ≤ (2*u*a)^2 := pow_le_pow_left₀ (by positivity) h _
      _ = 4*u^2*a^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
  by_cases h : u < a
  · apply hl
    by_cases k : u < b
    · calc
        _ ≤ u * (a*1) := by gcongr; exact hs h k
        _ ≤ _ := by nlinarith
    · calc
        _ ≤ 2 * (a*u) := by gcongr; exact le_of_not_gt k
        _ = _ := by ring
  · have h' : a ≤ u := le_of_not_gt h
    calc
      _ ≤ (2*(u*b))^2 := by gcongr
      _ = 4*u^2*b^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)

private theorem common_budget {R : ℝ} (hR : 2 ≤ R) :
    4 * (Real.exp (-(R^10)))^2 * (Real.exp (R^7) + Real.exp (R^7)) ≤ (1/R)^2 := by
  have hr : 0 < R := by linarith
  have h1 : 1 ≤ R := by linarith
  have hsmall : 8 * R^2 ≤ R^10 := by
    calc
      _ ≤ R^3 * R^2 := by
        gcongr
        exact le_trans (by norm_num : (8:ℝ) ≤ 2^3) (pow_le_pow_left₀ (by norm_num) hR _)
      _ = R^5 := by rw [← pow_add]
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
  calc
    _ = 8*R^2 * Real.exp (R^7 + (-(R^10) + -(R^10))) := by
      rw [Real.exp_add, Real.exp_add]
      ring
    _ ≤ Real.exp (8*R^2) * Real.exp (R^7 + (-(R^10) + -(R^10))) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (8*R^2)]) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_one_iff]
      linarith [show R^7 ≤ R^10 from pow_le_pow_right₀ h1 (by decide)]

private theorem common_shift {R : ℝ} (hR : 2 ≤ R)
    (B C : Box p) (hB : B.cost R) (hC : C.cost R) (u : ZMod p)
    (hs : ∀ ξ ∈ big R B.ν, ξ ∈ big R C.ν → ‖χ ξ u - 1‖ ≤ Real.exp (-(R^10))) :
    ((B.ν.conv C.ν).shift u).Close (B.ν.conv C.ν) (1/R) := by
  have hr : 0 < R := by linarith
  let F := (B.ν.conv C.ν).weight
  let f := fun x => F (x-u) - F x
  have hhat (ξ : ZMod p) : ‖hat f ξ‖ =
      ‖χ ξ u - 1‖ * (‖hat B.ν.weight ξ‖ * ‖hat C.ν.weight ξ‖) := by
    rw [show f = (fun x => F (x-u) - F x) by rfl, hat_sub (fun x => F (x-u)) F,
      hat_pull, ← sub_one_mul, norm_mul]
    simp only [F, hat_conv, norm_mul]
  have hbound (ξ : ZMod p) : ‖hat f ξ‖^2 ≤
      4*(Real.exp (-(R^10)))^2*(‖hat B.ν.weight ξ‖^2 + ‖hat C.ν.weight ξ‖^2) := by
    rw [hhat]
    apply small_product (norm_nonneg _) (phase_triv _ _) (norm_nonneg _)
      (norm_nonneg _) (hat_mass_le _ _) (Real.exp_pos _).le
    intro hb hc
    exact hs ξ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩)
  apply Law.Close_of_sum_abs_le
  simp only [Law.shift, Law.weight_shift]
  change ∑ x, |f x| ≤ 1/R
  apply le_of_sq_le_sq _ (by positivity)
  refine (energy_l1 f).trans ((Finset.sum_le_sum fun ξ _ => hbound ξ).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add
      (energy_mass B.ν (tent_mass B hR hB)) (energy_mass C.ν (tent_mass C hR hC)))
      (by positivity)).trans (common_budget hR)

end Spectral

open Spectral in
theorem common_box {p : ℕ} [Fact p.Prime] {R : ℝ} (hR : 2 ≤ R)
    (P : Law (ZMod p)) (K : ZMod p → Box p) (hc : ∀ i, (K i).cost R) :
    ∃ (T : Box p) (bad : ZMod p → ZMod p → Prop), T.cost (R^200) ∧
      P.expect (fun i => P.expect (fun j => if bad i j then 1 else 0)) ≤ 1/R ∧
      ∀ i j, ¬ bad i j → ∀ x, T.near x →
        (((K i).ν.conv (K j).ν).shift x).Close ((K i).ν.conv (K j).ν) (1/R) := by
  obtain ⟨T,bad,hT,hbad,hgood⟩ := common_phase hR P
    (fun i => big R (K i).ν) (fun i => tent_rank hR _ (hc i))
  exact ⟨T,bad,hT,hbad,fun i j hij x hx =>
    common_shift hR _ _ (hc i) (hc j) x (hgood i j hij x hx)⟩

end Triple
