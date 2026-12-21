import Conjectures.TwinPrimes.F3bgcFlatSliceTypeOneAndPnt.Counts
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment

/-
SPDX-License-Identifier: Apache-2.0
Full-modulus moment and a multiplicity estimate via Cramer's rule.
See Du, Wang and Shen, §6.1. The code uses congruences modulo the
squarefree part directly, so no lift of a residue class is needed.
-/

open Polynomial Finset EEJ
open scoped Classical
noncomputable section
namespace FlatThree
open FlatThree.Frame

variable {n k D r H L h i j t : ℕ}

theorem rPow (h : i ≤ j) : (3:ℝ)^i ≤ 3^j := pow_le_pow_right₀ (by norm_num) h

theorem double_rPow (h : i+1 ≤ j) : (3:ℝ)^i + 3^i ≤ 3^j := by
  refine le_trans ?_ (rPow h)
  rw [pow_succ]
  linarith [show (0:ℝ) ≤ 3^i by positivity]

theorem cover {A B : Type} [DecidableEq A] {s : Finset A} {u : Finset B}
    (P : A → B → Prop) (hu : u.card ≤ 3^i)
    (hex : ∀ a ∈ s, ∃ b ∈ u, P a b)
    (hb : ∀ b ∈ u, ∀ v : Finset A, (∀ a ∈ v, a ∈ s ∧ P a b) → v.card ≤ 3^j)
    (ht : i+j ≤ t) : s.card ≤ 3^t := by
  let T (b : B) := s.filter (fun a => P a b)
  have hs : s ⊆ u.biUnion T := by
    intro a ha
    obtain ⟨b,hb,h⟩ := hex a ha
    exact mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨ha,h⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  refine (sum_le_card_nsmul u _ (3^j) (fun b h => hb b h _ (fun _ ha => mem_filter.mp ha))).trans ?_
  rw [smul_eq_mul]
  exact (Nat.mul_le_mul_right _ hu).trans ((pow_add _ _ _).symm.le.trans (nPow ht))

theorem jc_eq (A B : R) (hB : B ≠ 0) : FullMoment.jacobi3 A B = Jc A B := by
  unfold FullMoment.jacobi3
  rw [ite_eq_right hB]
  dsimp only
  split_ifs with h₁ h₂
  · exact (jac_deg0 hB h₁).symm
  · exact jac_prod hB
  · exact (jac_ncop hB h₂).symm

def amp (h : ℕ) (Q c : R) : ℝ :=
  |∑ b ∈ V h, (Jc (c+b) Q : ℝ)| / (3:ℝ)^h

theorem amp_nonneg (h : ℕ) (Q c : R) : 0 ≤ amp h Q c := by
  unfold amp
  positivity

def spikes (L h k : ℕ) := (sfM L ×ˢ V L).filter
    (fun z => 1 < (3:ℝ)^(20*k) * amp h z.1 z.2)

def MomentOK (n r k : ℕ) : Prop :=
  ∀ L h : ℕ, L ≤ n → h ≤ n → n ≤ r*h →
    (spikes L h k).card ≤ 3^(L + 4*k + 40*r*k)

theorem moment_bridge (r L h : ℕ) :
    ∑ z ∈ sfM L ×ˢ V L, amp h z.1 z.2 ^ (2*r) =
    FullMoment.mainSum r L h (fun _ => 1) := by
  rw [sum_product, FullMoment.mainSum]
  change (∑ Q ∈ sfM L, ∑ c ∈ V L, amp h Q c ^ (2*r)) =
    ∑ Q ∈ sfM L, ∑ c ∈ V L, ‖(∑ b ∈ V h, (1:ℂ) * ((FullMoment.jacobi3 (c + b) Q : ℝ) : ℂ)) /
      ((3 : ℝ)^h : ℂ)‖^(2*r)
  apply sum_congr rfl
  intro Q hQ
  have hn := (mMem.mp (sfMem.mp hQ).1).1.ne_zero
  apply sum_congr rfl
  intro c _
  simp only [one_mul, jc_eq _ _ hn, ← Complex.ofReal_sum, norm_div,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 3), amp]

theorem spikes_bound (r L h k : ℕ)
    (hm : FullMoment.mainSum r L h (fun _ => 1) ≤ (3:ℝ)^(L+4*k)) :
    (spikes L h k).card ≤ 3^(L+4*k+40*r*k) := by
  let T := spikes L h k
  have hb (z : R × R) (hz : z ∈ T) :
      (1:ℝ) ≤ (3:ℝ)^(40*r*k) * amp h z.1 z.2 ^ (2*r) := by
    have he := (mem_filter.mp hz).2
    rw [show 40*r*k = 20*k*(2*r) by ring, pow_mul, ← mul_pow]
    exact one_le_pow₀ he.le
  have ht : ∑ z ∈ T, amp h z.1 z.2^(2*r) ≤ (3:ℝ)^(L+4*k) := by
    rw [← moment_bridge] at hm
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun z _ _ => pow_nonneg (amp_nonneg _ _ _) _)).trans hm
  have he := sum_le_sum hb
  rw [sum_const, nsmul_eq_mul, mul_one, ← mul_sum] at he
  have ho := he.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [mul_comm, ← pow_add] at ho
  exact_mod_cast ho

theorem moment_param (r : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 1 ≤ k → C ≤ (3:ℝ)^k → ε*n ≤ 2*k → MomentOK n r k := by
  obtain ⟨C,hC,hM⟩ := FullMoment.moment_of_chain r
    (fun _ hs _ _ hb _ hp hsq hpos hdiv j _ =>
      FullMoment.Forms.Stack.fast_chain hs hb hp hsq hpos hdiv j)
    1 ε (by norm_num) he
  refine ⟨C,hC,fun n k hk hCk hen L h hl hh hrh => spikes_bound r L h k ?_⟩
  have h1 := hM n L h (fun _ => 1) (by simpa using hl) (by simpa using hh) (by simp)
  refine h1.trans ?_
  have h₂ : (3:ℝ)^((L:ℝ)+ε*n) ≤ (3:ℝ)^(L+2*k) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  have h₃ : (3:ℝ)^(2*(L:ℤ)-(r:ℤ)*h) ≤ (3:ℝ)^(L+2*k) := by
    rw [← zpow_natCast]
    apply zpow_le_zpow_right₀ (by norm_num)
    have hl' : (L:ℤ) ≤ (r:ℤ)*h := by exact_mod_cast hl.trans hrh
    omega
  refine (mul_le_mul hCk ((add_le_add h₂ h₃).trans
    (double_rPow (j := L+3*k) (by omega))) (by positivity) (by positivity)).trans ?_
  rw [← pow_add]
  exact rPow (by omega)


/-- A column has bounded entries and satisfies one fixed congruence. -/
def Column (n D : ℕ) (Q B : R) (c : Pt) : Prop :=
  c.1.natDegree ≤ D/2 ∧ c.2.natDegree ≤ n/3 ∧ Q ∣ c.2 - B*c.1

def pin (Q : R) (u v c : Pt) : Pt := (area u c / Q, area v c / Q)

theorem cross {Q B : R} {u c : Pt} (hu : Column n D Q B u) (hc : Column n D Q B c) :
    Q ∣ area u c := by
  have he : area u c = u.1*(c.2 - B*c.1) - (u.2-B*u.1)*c.1 := by unfold area; ring
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_right hc.2.2 _) (dvd_mul_of_dvd_left hu.2.2 _)

theorem tiny_cross {Q B : R} {u c : Pt} (hu : Column n D Q B u)
    (hc : Column n D Q B c) (hQ : Q ≠ 0) (hl : n/3+D/2 ≤ Q.natDegree+1200*k) :
    area u c / Q ∈ V (1200*k+1) := by
  have hh : (area u c).natDegree ≤ n/3+D/2 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_mul_le_of_le hu.1 hc.2.1).trans (Nat.add_comm _ _).le
    · exact natDegree_mul_le_of_le hu.2.1 hc.1
  by_cases h : area u c / Q = 0
  · exact vIff.mpr (.inl h)
  have hx := congrArg natDegree (EuclideanDomain.mul_div_cancel' hQ (cross hu hc))
  rw [natDegree_mul hQ h] at hx
  exact vOfLe (by omega)

theorem pin_inj {Q B : R} {u v c c' : Pt} (hu : Column n D Q B u)
    (hv : Column n D Q B v) (hc : Column n D Q B c) (hc' : Column n D Q B c')
    (hQ : Q ≠ 0) (h : area u v ≠ 0) (he : pin Q u v c = pin Q u v c') :
    c = c' := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have e₁ : area u c = area u c' := by
    exact (EuclideanDomain.mul_div_cancel' hQ (cross hu hc)).symm.trans
      ((congrArg (Q * ·) h₁).trans (EuclideanDomain.mul_div_cancel' hQ (cross hu hc')))
  have e₂ : area v c = area v c' := by
    exact (EuclideanDomain.mul_div_cancel' hQ (cross hv hc)).symm.trans
      ((congrArg (Q * ·) h₂).trans (EuclideanDomain.mul_div_cancel' hQ (cross hv hc')))
  apply Prod.ext
  · apply mul_left_cancel₀ h
    unfold area at *
    linear_combination v.1 * e₁ - u.1 * e₂
  · apply mul_left_cancel₀ h
    unfold area at *
    linear_combination v.2 * e₁ - u.2 * e₂

abbrev Entry := R × Pt

def leftCol (e : Entry) : Pt := ((pick e.1).u.1,e.2.1)
def rightCol (e : Entry) : Pt := ((pick e.1).u.2,e.2.2)
def fits (Q B : R) (f : FlatThree.Frame) (p : Pt) : Prop :=
  Q ∣ p.1 - B*f.u.1 ∧ Q ∣ p.2 - B*f.u.2

theorem cols {e : Entry} {Q B : R} (he : e ∈ M D ×ˢ box n)
    (h : fits Q B (pick e.1) e.2) :
    Column n D Q B (leftCol e) ∧ Column n D Q B (rightCol e) := by
  obtain ⟨hd,hp⟩ := mem_product.mp he
  have hv : height (pick e.1).u ≤ D/2 := by
    have := ht_short hd
    have := (pick e.1).ag
    omega
  have hl := box_ht hp
  exact ⟨⟨(htL (pick e.1).u).trans hv,(htL e.2).trans hl,h.1⟩,
    ⟨(htR (pick e.1).u).trans hv,(htR e.2).trans hl,h.2⟩⟩

theorem cramer (hs : Small n k) (hd : D ≤ 2*(n/3)) {Q B : R}
    (hQ : Q ≠ 0) (hl : n/3+D/2 ≤ Q.natDegree+1200*k)
    (s : Finset Entry) (he : ∀ e ∈ s, e ∈ M D ×ˢ box n ∧
      (pick e.1).γ ≤ 16*k ∧ (pick e.1).y e.2 ≠ 0 ∧ fits Q B (pick e.1) e.2) :
    s.card ≤ 3^(4900*k) := by
  rcases s.eq_empty_or_nonempty with hz|⟨e₀,h₀⟩
  · simp [hz]
  let u := leftCol e₀
  let v := rightCol e₀
  have huv : area u v ≠ 0 := by
    change (pick e₀.1).u.1*e₀.2.2-e₀.2.1*(pick e₀.1).u.2 ≠ 0
    rw [mul_comm e₀.2.1]
    exact (he e₀ h₀).2.2.1
  obtain ⟨hu,hv⟩ : Column n D Q B u ∧ Column n D Q B v :=
    cols (he _ h₀).1 (he _ h₀).2.2.2
  let code (e : Entry) := ((pick e.1).g,pin Q u v (leftCol e),pin Q u v (rightCol e))
  let T := V (16*k+1) ×ˢ sq (1200*k+1) ×ˢ sq (1200*k+1)
  have hc (e : Entry) (h : e ∈ s) : code e ∈ T := by
    obtain ⟨hd,hg,_,hfit⟩ := he e h
    obtain ⟨hL,hR⟩ := cols hd hfit
    have hh (c : Pt) (h : Column n D Q B c) : pin Q u v c ∈ sq (1200*k+1) :=
      mem_product.mpr ⟨tiny_cross hu h hQ hl,tiny_cross hv h hQ hl⟩
    exact mem_product.mpr ⟨vOfLe hg,mem_product.mpr ⟨hh _ hL,hh _ hR⟩⟩
  have ht : T.card ≤ 3^(4816*k+5) := by
    unfold T
    rw [card_product,card_product,vCard,sq_card,← pow_add,← pow_add]
    exact nPow (by omega)
  refine packStep (j := k) code hc ht ?_ (by have := hs.big; omega)
  intro t _ S hS
  rcases S.eq_empty_or_nonempty with hz|⟨a,ha⟩
  · simp [hz]
  obtain ⟨ham,_,_,haf⟩ := he a (hS _ ha).1
  obtain ⟨hal,har⟩ := cols ham haf
  have key (e : Entry) (h : e ∈ S) :
      (pick e.1).w = (pick a.1).w ∧ e.2 = a.2 := by
    obtain ⟨hem,_,_,hef⟩ := he e (hS _ h).1
    obtain ⟨hel,her⟩ := cols hem hef
    have hcode : code e = code a := (hS _ h).2.trans (hS _ ha).2.symm
    obtain ⟨hg,hlr⟩ := Prod.mk.inj hcode
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hlr
    obtain ⟨hl₁,hl₂⟩ := Prod.mk.inj (pin_inj hu hv hel hal hQ huv h₁)
    obtain ⟨hr₁,hr₂⟩ := Prod.mk.inj (pin_inj hu hv her har hQ huv h₂)
    exact ⟨congrArg₂ scale hg (Prod.ext hl₁ hr₁),Prod.ext hl₂ hr₂⟩
  have hma := (mem_product.mp ham).1
  have hdg := ht_short hma
  have hdeg : (G (pick a.1).w).natDegree ≤ 20*n := by
    refine (G_degree _).trans ?_
    change 3*(pick a.1).α + 1 ≤ 20*n
    have := hs.pos
    omega
  have hn := G_ne (pick a.1).wn
  refine packRange Prod.fst ?_ (hs.div _ hn hdeg) ?_
  · intro e h
    have hm := (mem_product.mp (he e (hS _ h).1).1).1
    rw [div_mem hn, ← (key e h).1]
    exact ⟨(mMem.mp hm).1,(short_of_mem hm).1⟩
  · exact fun e h b h' heq => Prod.ext heq ((key e h).2.trans (key b h').2.symm)

/-- Numerical hypotheses for the signed type I estimate. -/
structure Level (n D r k H : ℕ) : Prop where
  small : Small n k
  moments : MomentOK n r k
  rpos : 1 ≤ r
  gap : D + 100000*(r*k) ≤ 2*(n/3)
  room : D/2 + H + 500*k ≤ n/3
  len : 2000*k ≤ H
  long : n ≤ r*(H-1000*k)

theorem Level.slack (hl : Level n D r k H) : D + 100000*k ≤ 2*(n/3) := by
  have := Nat.le_mul_of_pos_left k hl.rpos
  have := hl.gap
  omega

def eligible (n D H k L h : ℕ) : Prop :=
  n/3 + D/2 ≤ L+1200*k ∧ L ≤ n/3+D/2 ∧ H-1000*k ≤ h ∧ h ≤ H

def spoiled (n D H k : ℕ) (f : FlatThree.Frame) (p : Pt) : Prop :=
  ∃ L h, eligible n D H k L h ∧ ∃ z ∈ spikes L h k,
    ∃ ab ∈ sq (1000*k+1), fits z.1 (ab.1*z.2+ab.2) f p

def struck (n D H k : ℕ) (d : R) (p : Pt) : Prop :=
  (pick d).γ ≤ 16*k ∧ (pick d).y p ≠ 0 ∧ spoiled n D H k (pick d) p

theorem spike_arith (gap : D + 100000*(r*k) ≤ 2*(n/3)) (hr : 1 ≤ r)
    (hb : L ≤ n/3+D/2) : L+4*k+40*r*k+7000*k ≤ size n - 12*k := by
  rw [mul_assoc 40]
  have := size_low n
  have := Nat.le_mul_of_pos_left k hr
  omega

theorem fixed_spike (hs : Small n k) (hd : D ≤ 2*(n/3)) {Q c : R} (hn : Q ≠ 0)
    (hL : n/3+D/2 ≤ Q.natDegree+1200*k)
    (v : Finset Entry) (hv : ∀ e ∈ v, e ∈ M D ×ˢ box n ∧ (pick e.1).γ ≤ 16*k ∧
      (pick e.1).y e.2 ≠ 0 ∧ ∃ ab ∈ sq (1000*k+1), fits Q (ab.1*c+ab.2) (pick e.1) e.2) :
    v.card ≤ 3^(7000*k) := by
  refine cover (s := v) (u := sq (1000*k+1)) (fun e ab => fits Q (ab.1*c+ab.2) (pick e.1) e.2)
    (sq_card (1000*k+1)).le ?_  (j := 4900*k) ?_
    (by have := hs.big; omega)
  · exact fun e h => (hv e h).2.2.2
  intro ab _ S hS
  refine cramer (B := ab.1*c+ab.2) hs hd hn hL S ?_
  intro e h
  obtain ⟨hm,hg,hy,_⟩ := hv e (hS e h).1
  exact ⟨hm,hg,hy,(hS e h).2⟩

theorem spike_fibre (hl : Level n D r k H) (hel : eligible n D H k L h)
    (s : Finset Entry)
    (he : ∀ e ∈ s, e ∈ M D ×ˢ box n ∧ (pick e.1).γ ≤ 16*k ∧ (pick e.1).y e.2 ≠ 0 ∧
      ∃ z ∈ spikes L h k, ∃ ab ∈ sq (1000*k+1),
        fits z.1 (ab.1*z.2+ab.2) (pick e.1) e.2) :
    s.card ≤ 3^(size n - 12*k) := by
  obtain ⟨hL,hL',hh,hh'⟩ := hel
  have hd := hl.gap
  have hn := hl.room
  have hm := hl.moments L h (by omega) (by omega) (hl.long.trans (Nat.mul_le_mul_left _ hh))
  refine cover (s := s) (u := spikes L h k) (fun e z => ∃ ab ∈ sq (1000*k+1),
    fits z.1 (ab.1*z.2+ab.2) (pick e.1) e.2) hm
    ?_  (j := 7000*k) ?_ ?_
  · exact fun e h => (he e h).2.2.2
  · intro z hz v hv
    have hQ := mMem.mp (sfMem.mp (mem_product.mp (mem_filter.mp hz).1).1).1
    refine fixed_spike (D := D) (c := z.2) hl.small (by omega) hQ.1.ne_zero
      (by rw [hQ.2]; exact hL) v ?_
    intro e h
    obtain ⟨hm,hg,hy,_⟩ := he e (hv _ h).1
    exact ⟨hm,hg,hy,(hv e h).2⟩
  · exact spike_arith hd hl.rpos hL'

theorem struck_total (hl : Level n D r k H) :
    ((M D ×ˢ box n).filter (fun e => struck n D H k e.1 e.2)).card ≤ 3^(size n-10*k) := by
  have hi : (range (n+1) ×ˢ range (n+1)).card ≤ 3^(2*k) := by
    rw [card_product,card_range,two_mul,pow_add]
    exact Nat.mul_le_mul hl.small.poly hl.small.poly
  have hd := hl.room
  refine cover (fun e a => eligible n D H k a.1 a.2 ∧
    ∃ z ∈ spikes a.1 a.2 k, ∃ ab ∈ sq (1000*k+1),
      fits z.1 (ab.1*z.2+ab.2) (pick e.1) e.2) hi ?_ (j := size n - 12*k) ?_
    (by have := size_low n; omega)
  · intro e h
    obtain ⟨L,h',h₁,h₂⟩ := (mem_filter.mp h).2.2.2
    refine ⟨(L,h'),?_,h₁,h₂⟩
    unfold eligible at h₁
    exact mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),mem_range.mpr (by dsimp; omega)⟩
  · intro a _ s hs
    rcases s.eq_empty_or_nonempty with he|⟨e,he⟩
    · simp [he]
    refine spike_fibre hl (hs e he).2.1 s ?_
    intro e h
    obtain ⟨h',_,hx⟩ := hs e h
    obtain ⟨hm,hg,hy,_⟩ := mem_filter.mp h'
    exact ⟨hm,hg,hy,hx⟩

theorem count_eq {A : Type} (P : A → Prop) [DecidablePred P] (s : Finset A) :
    (s.filter P).card = ∑ x ∈ s, if P x then 1 else 0 := by rw [sum_boole, Nat.cast_id]

theorem filter_product {A B : Type} {s : Finset A} {u : Finset B} (P : A → B → Prop)
    [∀ a b, Decidable (P a b)] :
    ((s ×ˢ u).filter fun e => P e.1 e.2).card = ∑ a ∈ s, (u.filter (P a)).card := by
  simp only [count_eq, sum_product]

theorem struck_count (hl : Level n D r k H) (b : R → R) :
    ∑ d ∈ M D, ((sol n d (b d)).filter (struck n D H k d)).card ≤ 3^(size n-10*k) := by
  have h := struck_total hl
  rw [filter_product (struck n D H k)] at h
  refine (sum_le_sum ?_).trans h
  exact fun _ _ => card_le_card (filter_subset_filter _ (filter_subset _ _))

end FlatThree
