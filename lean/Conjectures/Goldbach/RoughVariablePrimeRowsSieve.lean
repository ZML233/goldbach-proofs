import Mathlib

namespace RowSlice
noncomputable section
open Filter Finset Real
open scoped Classical Topology
def box (a : ℝ) (N d : ℕ) := (N:ℝ)^a ≤ d ∧ (d:ℝ) ≤ (N:ℝ)^(1-a)
def row (a : ℝ) (N d : ℕ) := box a N d ∧ (N:ℝ)^a ≤ (d.minFac:ℝ)
def Q (l h : ℕ) := (Icc l h).filter Nat.Prime
def Rect (N : ℕ) (a A E : ℝ) (f : ℕ → ℕ → ℝ) :=
  ∀ (F : Finset ℕ) (K l h : ℕ), box a N K → box a N l → box a N h → l ≤ h →
    K*h ≤ N → (∀ d ∈ F, row a N d ∧ d ≤ K) →
    (∑ d ∈ F, ∑ q ∈ (Ioc l h).filter Nat.Prime, f d q) ≤ A*F.card*((Ioc l h).filter Nat.Prime).card + E

set_option maxHeartbeats 1000000 in
lemma layer (F : Finset ℕ) (v c : ℕ → ℝ) {B E : ℝ}
    (hc : ∀ d ∈ F, 0 ≤ c d ∧ c d ≤ 1)
    (hv : ∀ G ⊆ F, (∑ d ∈ G, v d) ≤ B*G.card+E) :
    (∑ d ∈ F, c d * v d) ≤ B*(∑ d ∈ F, c d) + E := by
  rw [← sub_le_iff_le_add',mul_sum,← sum_sub_distrib]
  let G := F.filter fun d => B < v d
  have h : (∑ d ∈ G, (v d-B)) ≤ E := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    linarith [hv G (filter_subset _ _)]
  apply le_trans _ h
  unfold G
  rw [sum_filter]
  apply sum_le_sum
  intro d hd
  by_cases hb : B < v d
  · rw [ite_eq_left hb]
    nlinarith [(hc d hd).2]
  · rw [ite_eq_right hb]
    nlinarith [(hc d hd).1]

def ix (L : ℝ) (q : ℕ) := ⌊L^4 * Real.log q⌋₊
def Js (L : ℝ) := range (⌊L^5⌋₊+1)
def G (a : ℝ) (N : ℕ) (i : ℕ) :=
  (Icc 1 N).filter fun q => q.Prime ∧ box a N q ∧ ix (Real.log N) q = i
def hit (U V : Finset ℕ) : Prop := ∃ q ∈ U, q ∈ V
def near (a : ℝ) (N : ℕ) (U : Finset ℕ) :=
  (Js (Real.log N)).filter fun i => hit U (G a N i)
def cover (a : ℝ) (N : ℕ) (U : Finset ℕ) := (near a N U).biUnion (G a N)
def width (N d : ℕ) := ⌊(N:ℝ)/((d:ℝ)*(Real.log N)^4)⌋₊

lemma disj (a : ℝ) (N : ℕ) (U : Finset ℕ) :
    (↑(near a N U) : Set ℕ).PairwiseDisjoint (G a N) := by
  intro i _ j _ hij
  rw [Function.onFun,disjoint_left]
  intro q hq hq'
  exact hij ((mem_filter.mp hq).2.2.2.symm.trans (mem_filter.mp hq').2.2.2)

variable {a A E : ℝ} {N d q r i : ℕ}

lemma bweak (hN : 1 ≤ (N:ℝ)) (ha : 0 < a) (h : box a N q) :
    box (a/2) N q ∧ q ≤ N := by
  refine ⟨⟨(rpow_le_rpow_of_exponent_le hN (by linarith : a/2 ≤ a)).trans h.1,
    h.2.trans (rpow_le_rpow_of_exponent_le hN (by linarith))⟩,?_⟩
  have hq := h.2.trans (rpow_le_rpow_of_exponent_le hN (by linarith : 1-a ≤ 1))
  rw [Real.rpow_one] at hq
  exact_mod_cast hq

set_option maxHeartbeats 1000000 in
lemma subcover (hN : 1 ≤ (N:ℝ)) (ha : 0 < a) {U : Finset ℕ}
    (h : ∀ q ∈ U, q.Prime ∧ box a N q) : U ⊆ cover a N U := by
  intro q hq
  have ⟨hp,hb⟩ := h q hq
  have hle := (bweak hN ha hb).2
  let L := Real.log N
  have hl : 0 ≤ L := log_nonneg hN
  have hj : ix L q ∈ Js L := by
    rw [Js,mem_range,Nat.lt_succ_iff]
    unfold ix
    apply Nat.floor_mono
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hp.pos)
      (by exact_mod_cast hle)) (by positivity)
  have hg : q ∈ G a N (ix L q) := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,hle⟩,hp,hb,rfl⟩
  exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hj,q,hq,hg⟩,hg⟩


variable {f : ℕ → ℕ → ℝ} {F : Finset ℕ} {l h : ℕ → ℕ} {c : ℕ → ℝ}

set_option maxHeartbeats 1000000 in
lemma ratio {L : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r) (e : ix L q = ix L r) :
    L^4*((q:ℝ)-r) ≤ q := by
  have qp : 0 < (q:ℝ) := by exact_mod_cast hq
  have rp : 0 < (r:ℝ) := by exact_mod_cast hr
  have hlog := log_le_sub_one_of_pos (div_pos rp qp)
  rw [Real.log_div rp.ne' qp.ne'] at hlog
  have hl := Nat.floor_le (show 0 ≤ L^4*Real.log r from mul_nonneg (by positivity)
    (log_nonneg (by exact_mod_cast hr)))
  unfold ix at e
  have ht := Nat.lt_floor_add_one (L^4 * Real.log q)
  rw [e] at ht
  have he : L^4*(1-(r:ℝ)/q) ≤ 1 := by
    linarith only [ht,hl,mul_le_mul_of_nonneg_left hlog (show 0 ≤ L^4 by positivity)]
  field_simp at he
  linarith

lemma room {L u v w : ℝ} (hl : 2 ≤ L) (hu : 0 ≤ u)
    (hv : v+u/L^3 ≤ u) (h : L^4*(w-v) ≤ w) : w ≤ u := by
  have hp : 0 < L := by linarith
  have g : 0 < L^4-1 := by nlinarith [show 2^4 ≤ L^4 by gcongr]
  field_simp at hv
  apply le_of_mul_le_mul_left _ g
  linarith only [h,mul_le_mul_of_nonneg_right hv hp.le,
    mul_le_mul_of_nonneg_right (show 1 ≤ L by linarith) hu]

set_option maxHeartbeats 1000000 in
lemma same_bin (hl : 2 ≤ Real.log N) (hd : 0 < d) (hr : r ∈ G a N i)
    (hq : q ∈ G a N i) (he : ((d*r:ℕ):ℝ)+N/(Real.log N)^3 ≤ N) :
    d*q ≤ N ∧ q ≤ r+width N d ∧ r ≤ q+width N d := by
  have r1 := (mem_Icc.mp (mem_filter.mp hr).1).1
  have q1 := (mem_Icc.mp (mem_filter.mp hq).1).1
  have e := (mem_filter.mp hq).2.2.2.trans (mem_filter.mp hr).2.2.2.symm
  push_cast at he
  have hp : 0 < Real.log N := by linarith
  have hq' : (d:ℝ)*q ≤ N := room hl (by positivity) he
    (by linarith only [mul_le_mul_of_nonneg_left (ratio q1 r1 e) (Nat.cast_nonneg (α:=ℝ) d)])
  have aux (u v : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v)
      (ex : ix (Real.log N) u = ix (Real.log N) v) (h : (d:ℝ)*u ≤ N) :
      u ≤ v + width N d := by
    rcases le_total u v with h'|h'
    · omega
    rw [add_comm,← Nat.sub_le_iff_le_add,width,Nat.le_floor_iff (by positivity),
      Nat.cast_sub h',le_div_iff₀ (by positivity)]
    linarith only [h,mul_le_mul_of_nonneg_left (ratio hu hv ex) (Nat.cast_nonneg (α:=ℝ) d)]
  exact ⟨by exact_mod_cast hq',aux q r q1 r1 e hq',aux r q r1 q1 e.symm
    ((le_add_of_nonneg_right (by positivity)).trans he)⟩

set_option maxHeartbeats 1000000 in
lemma card_cover {l h : ℕ} (hl : 2 ≤ Real.log N) (hd : 0 < d)
    (he : ∀ r ∈ Q l h, ((d*r:ℕ):ℝ)+N/(Real.log N)^3 ≤ N) :
    (cover a N (Q l h)).card ≤ (Q l h).card + 2*width N d := by
  let w := width N d
  have sub : cover a N (Q l h) ⊆ Q l h ∪ Ico (l-w) l ∪ Ioc h (h+w) := by
    intro q hq
    obtain ⟨i,hi,hg⟩ := mem_biUnion.mp hq
    obtain ⟨r,hr,hr'⟩ := (mem_filter.mp hi).2
    obtain ⟨_,hq',hr''⟩ := same_bin hl hd hr' hg (he r hr)
    have ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hr).1
    have hpr := (mem_filter.mp hg).2.1
    simp only [mem_union,Q,mem_filter,mem_Icc,mem_Ico,mem_Ioc,w]
    grind
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  have hi := card_union_le (Q l h) (Ico (l-w) l)
  rw [Nat.card_Ico] at hi
  rw [Nat.card_Ioc]
  change _ ≤ _ + 2*w
  omega

set_option maxHeartbeats 1000000 in
lemma bin_interval (hN : 1 ≤ (N:ℝ)) (ha : 0 < a) (hh : 2 ≤ (N:ℝ)^(a/2))
    (hg : (G a N i).Nonempty) :
    ∃ l h : ℕ, box (a/2) N l ∧ box (a/2) N h ∧ l ≤ h ∧ h ∈ G a N i ∧
      G a N i = (Ioc l h).filter Nat.Prime := by
  let lo := (G a N i).min' hg
  let hi := (G a N i).max' hg
  have hlo : lo ∈ G a N i := min'_mem _ _
  have hhi : hi ∈ G a N i := max'_mem _ _
  have ex := mem_filter.mp hlo
  have ey := mem_filter.mp hhi
  have p := (mem_Icc.mp ex.1).1
  have bx := ex.2.2.1
  have by' := ey.2.2.1
  have he : ((N:ℝ)^(a/2)) ^ (2:ℕ) ≤ lo := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    rw [Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num)]
    exact bx.1
  have hb : box (a/2) N (lo-1) := by
    constructor
    · rw [Nat.cast_sub p,Nat.cast_one]
      nlinarith
    · exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (bweak hN ha bx).1.2
  have mono (q r : ℕ) (hq : 1 ≤ q) (hle : q ≤ r) : ix (log N) q ≤ ix (log N) r :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (log_le_log (by exact_mod_cast hq)
      (by exact_mod_cast hle)) (by positivity))
  refine ⟨lo-1,hi,hb,(bweak hN ha by').1,(Nat.sub_le lo 1).trans (le_max' _ _ hlo),hhi,?_⟩
  ext q
  rw [mem_filter,mem_Ioc]
  constructor
  · intro hq
    have h₁ : lo ≤ q := min'_le _ _ hq
    exact ⟨⟨by omega,le_max' _ _ hq⟩,(mem_filter.mp hq).2.1⟩
  · rintro ⟨⟨h₁,h₂⟩,hp⟩
    have hq : lo ≤ q := by omega
    have e₁ := mono lo q p hq
    have e₂ := mono q hi hp.pos h₂
    rw [ex.2.2.2] at e₁
    rw [ey.2.2.2] at e₂
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,h₂.trans (mem_Icc.mp ey.1).2⟩, hp,
      ⟨bx.1.trans (by exact_mod_cast hq),(Nat.cast_le.mpr h₂).trans by'.2⟩, le_antisymm e₂ e₁⟩


def Ready (a : ℝ) (N : ℕ) (F : Finset ℕ) (l h : ℕ → ℕ) (c : ℕ → ℝ) :=
  ∀ d ∈ F, row a N d ∧ 0 ≤ c d ∧ c d ≤ 1 ∧
    ∀ q ∈ Q (l d) (h d), box a N q ∧ ((d*q:ℕ):ℝ)+N/(Real.log N)^3 ≤ N

lemma force_row (hN : 1 ≤ (N:ℝ)) (ha : 0 < a) (hh : 2 ≤ (N:ℝ)^(a/2))
    (hd : row a N d) : row (a/2) N d ∧ d ∈ Icc 1 N := by
  have hs := bweak hN ha hd.1
  have ep : (2:ℝ) ≤ d := hh.trans hs.1.1
  exact ⟨⟨hs.1,(rpow_le_rpow_of_exponent_le hN (by linarith : a/2 ≤ a)).trans hd.2⟩,
    mem_Icc.mpr ⟨by exact_mod_cast (show (1:ℝ) ≤ d by linarith),hs.2⟩⟩

set_option maxHeartbeats 1000000 in
lemma bin_sum (hN : 1 ≤ (N:ℝ)) (ha : 0 < a) (hh : 2 ≤ (N:ℝ)^(a/2))
    (hl : 2 ≤ Real.log N) (he : 0 ≤ E) (hr : Rect N (a/2) A E f)
    (hc : Ready a N F l h c) (i : ℕ) :
    ∑ d ∈ F, (if i ∈ near a N (Q (l d) (h d))
        then c d * ∑ q ∈ G a N i, f d q else 0) ≤
      A * (∑ d ∈ F, (if i ∈ near a N (Q (l d) (h d)) then c d * (G a N i).card else 0)) + E := by
  rw [← sum_filter,← sum_filter,← sum_mul,← mul_assoc,mul_right_comm]
  apply layer
  · intro d hd
    have H := hc d (mem_filter.mp hd).1
    exact ⟨H.2.1,H.2.2.1⟩
  intro D hD
  rcases D.eq_empty_or_nonempty with hh'|hD'
  · subst D
    simpa using he
  let K := D.max' hD'
  have hK : K ∈ D := max'_mem _ _
  have hDk := mem_filter.mp (hD hK)
  obtain ⟨q,hq,hg⟩ := (mem_filter.mp hDk.2).2
  obtain ⟨x,y,hx,hy,hxy,hgy,eq⟩ := bin_interval hN ha hh ⟨q,hg⟩
  have hK' := hc K hDk.1
  have hp := force_row hN ha hh hK'.1
  have hky := (same_bin hl (mem_Icc.mp hp.2).1 hg hgy (hK'.2.2.2 q hq).2).1
  rw [eq,mul_right_comm]
  apply hr D K x y hp.1.1 hx hy hxy hky
  intro d hd
  exact ⟨(force_row hN ha hh (hc d (mem_filter.mp (hD hd)).1).1).1, le_max' _ _ hd⟩


lemma unfold_cover (a : ℝ) (N : ℕ) (U : Finset ℕ) (w : ℝ) (b : ℕ → ℝ) :
    w * (∑ q ∈ cover a N U, b q) =
    ∑ i ∈ Js (log N), if i ∈ near a N U then w * (∑ q ∈ G a N i, b q) else 0 := by
  rw [cover,sum_biUnion (disj a N U),mul_sum,← sum_filter]
  congr 1
  ext i
  rw [mem_filter]
  exact ⟨fun hi => ⟨(mem_filter.mp hi).1,hi⟩,fun hi => hi.2⟩

lemma combine (hN : 1 ≤ (N:ℝ)) (ha : 0 < a) (hh : 2 ≤ (N:ℝ)^(a/2))
    (hl : 2 ≤ Real.log N) (he : 0 ≤ E) (hr : Rect N (a/2) A E f)
    (hc : Ready a N F l h c) :
    ∑ d ∈ F, c d * (∑ q ∈ cover a N (Q (l d) (h d)), f d q) ≤
      A * (∑ d ∈ F, c d * (cover a N (Q (l d) (h d))).card) + (Js (log N)).card*E := by
  have eq (U : Finset ℕ) (w : ℝ) : w * (cover a N U).card =
      ∑ i ∈ Js (log N), if i ∈ near a N U then w * (G a N i).card else 0 := by
    simpa using unfold_cover a N U w (fun _ => 1)
  simp only [unfold_cover,eq]
  rw [sum_comm, sum_comm (s := F),mul_sum,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  exact sum_le_sum fun i _ => bin_sum hN ha hh hl he hr hc i

set_option maxHeartbeats 1000000 in
lemma width_sum (hN : 1 ≤ (N:ℝ)) (ha : 0 < a) (hh : 2 ≤ (N:ℝ)^(a/2))
    (hc : Ready a N F l h c) :
    ∑ d ∈ F, (width N d : ℝ) ≤ N/(Real.log N)^4 * (1+Real.log N) := by
  have hsub : F ⊆ Icc 1 N := fun d hd => (force_row hN ha hh (hc d hd).1).2
  have hi : ∑ d ∈ Icc 1 N, (d:ℝ)⁻¹ ≤ 1+Real.log N := by
    have := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    exact this
  calc
    _ ≤ ∑ d ∈ F, N/(Real.log N)^4 * (d:ℝ)⁻¹ := by
      apply sum_le_sum
      intro d _
      unfold width
      refine (Nat.floor_le (by positivity)).trans_eq ?_
      ring
    _ = N/(Real.log N)^4 * ∑ d ∈ F, (d:ℝ)⁻¹ := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)).trans hi) (by positivity)


set_option maxHeartbeats 1000000 in
lemma errors {L X ε A Z : ℝ} (hL : 2 ≤ L) (hx : 0 ≤ X) (hA : 0 ≤ A)
    (he : 4*A+2 ≤ ε*L) (hz : Z ≤ L^5+1) :
    A*(2*(X/L^4*(1+L))) + Z*(X/L^12) ≤ ε*X/L := by
  have hl : 0 < L := by linarith
  have h1 : A*(2*(X/L^4*(1+L))) ≤ 4*A*(X/L^2) := by
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ 2*L^2-(1+L) by nlinarith) (mul_nonneg hA hx)]
  have h2 : Z*(X/L^12) ≤ 2*(X/L^2) := by
    have hle : Z ≤ 2*L^10 := by
      have hl' : 1 ≤ L := by linarith
      linarith [one_le_pow₀ hl' (n := 5),
        pow_le_pow_right₀ hl' (show 5 ≤ (10:ℕ) by decide)]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hle hx]
  calc
    _ ≤ (4*A+2)*(X/L^2) := by linarith only [h1,h2]
    _ ≤ ε*L*(X/L^2) := mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by field_simp

set_option maxHeartbeats 1000000 in
lemma main (hN : 1 ≤ (N:ℝ)) (ha : 0 < a) (hh : 2 ≤ (N:ℝ)^(a/2))
    (hl : 2 ≤ Real.log N) (hA : 0 ≤ A) {ε : ℝ} (he : 4*A+2 ≤ ε*Real.log N)
    (hr : Rect N (a/2) A (N/(Real.log N)^12) f) (hf : ∀ d q, 0 ≤ f d q)
    (hc : Ready a N F l h c) :
    ∑ d ∈ F, c d * (∑ q ∈ Q (l d) (h d), f d q) ≤
      A * (∑ d ∈ F, c d * (Q (l d) (h d)).card) + ε*N/Real.log N := by
  let L := Real.log N
  have hp : 0 < L := by unfold L; linarith
  have ht := combine hN ha hh hl (by positivity) hr hc
  have card : ∑ d ∈ F, c d * (cover a N (Q (l d) (h d))).card ≤
      (∑ d ∈ F, c d * (Q (l d) (h d)).card) + 2*(N/L^4*(1+L)) := by
    refine le_trans ?_ (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (width_sum hN ha hh hc) (by norm_num)))
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    obtain ⟨hdr,hc0,hc1,hq⟩ := hc d hd
    have hw := card_cover (a := a) (l := l d) (h := h d) hl
      (mem_Icc.mp (force_row hN ha hh hdr).2).1 (fun q hq' => (hq q hq').2)
    have hw' := Nat.cast_le (α:=ℝ) |>.mpr hw
    push_cast at hw'
    linarith only [mul_le_mul_of_nonneg_left hw' hc0,mul_le_mul_of_nonneg_right hc1
      (Nat.cast_nonneg (α:=ℝ) (width N d))]
  have jk : ((Js L).card:ℝ) ≤ L^5+1 := by
    rw [Js,card_range,Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  have ee := errors hl (Nat.cast_nonneg N) hA he jk
  apply le_trans _ (ht.trans ?_)
  · apply sum_le_sum
    intro d hd
    apply mul_le_mul_of_nonneg_left _ (hc d hd).2.1
    apply sum_le_sum_of_subset_of_nonneg _ (fun q _ _ => hf _ _)
    exact subcover hN ha fun q hq => ⟨(mem_filter.mp hq).2,((hc d hd).2.2.2 q hq).1⟩
  · unfold L at *
    linarith only [mul_le_mul_of_nonneg_left card hA,ee]

end
end RowSlice

open Filter Finset in
set_option maxHeartbeats 900000 in

theorem Conjectures.Goldbach.RoughVariablePrimeRowsSieve : (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let S := fun N : ℕ => 2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))
    let D := fun N T : ℕ => (Finset.Icc 1 T).filter (fun d => Squarefree d ∧ d.Coprime N)
    let ψ := fun d : ℕ => ∏ p ∈ d.primeFactors, ((p:ℝ)-2)
    let Z := fun N T : ℕ => ∑ k ∈ D N T, (ψ k)⁻¹
    let H := fun (g : ℝ) (N m : ℕ) =>
      let R := ⌊(N:ℝ)^g⌋₊
      let c := fun d : ℕ => (ArithmeticFunction.moebius d:ℝ)*(d.totient:ℝ)/Z N R *
        ∑ k ∈ (D N R).filter (fun k => d ∣ k), (ψ k)⁻¹
      (∑ d ∈ (D N R).filter (fun d => d ∣ m), c d)^2
    let box := fun (a : ℝ) (N d : ℕ) => (N:ℝ)^a ≤ d ∧ (d:ℝ) ≤ (N:ℝ)^(1-a)
    let row := fun (a : ℝ) (N d : ℕ) => box a N d ∧ (N:ℝ)^a ≤ (d.minFac:ℝ)
    let Rect : Prop :=
      ∀ a g : ℝ, 0 < a → a < 1/4 → 0 < g → g < 1/4 →
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      ∀ (F : Finset ℕ) (K l h : ℕ), box a N K → box a N l → box a N h → l ≤ h →
        K*h ≤ N → (∀ d ∈ F, row a N d ∧ d ≤ K) →
        let Q := (Finset.Ioc l h).filter Nat.Prime
        Real.log N / S N * (∑ d ∈ F, ∑ q ∈ Q, H g N (N-d*q)) ≤
          (1/g+ε)*F.card*Q.card + (N:ℝ)/(Real.log N)^12
    Rect →
    ∀ a g : ℝ, 0 < a → a < 1/4 → 0 < g → g < 1/4 →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
    ∀ (F : Finset ℕ) (l h : ℕ → ℕ) (c : ℕ → ℝ),
      let Q := fun d => (Finset.Icc (l d) (h d)).filter Nat.Prime
      (∀ d ∈ F, row a N d ∧ 0 ≤ c d ∧ c d ≤ 1 ∧
        ∀ q ∈ Q d, box a N q ∧ ((d*q:ℕ):ℝ)+(N:ℝ)/(Real.log N)^3 ≤ (N:ℝ)) →
      Real.log N / S N * (∑ d ∈ F, c d * ∑ q ∈ Q d, H g N (N-d*q)) ≤
        (1/g+ε)*(∑ d ∈ F, c d * ((Q d).card:ℝ)) + ε * N / Real.log N) := by
  classical
  intro C S D ψ Z H box row Rect hr a g ha ha' hg hg' ε hε
  obtain ⟨M,hM⟩ := hr (a/2) g (by linarith) (by linarith) hg hg' ε hε
  have hn : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp hn
  have hh := (tendsto_rpow_atTop (show 0 < a/2 by positivity)).comp hn
  apply eventually_atTop.1
  filter_upwards [eventually_ge_atTop M, hn.eventually_ge_atTop 1,hl.eventually_ge_atTop 2,
    hh.eventually_ge_atTop 2,(hl.const_mul_atTop hε).eventually_ge_atTop (4*(1/g+ε)+2)]
    with N hMN hN hlN hhN heN
  intro hev F l h c Q hc
  have hs : 0 ≤ S N := by
    have hC : 0 ≤ C := by
      apply tprod_nonneg
      intro p
      split
      · rename_i hp
        have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp.2
        have h1 : 1 ≤ ((p:ℝ)-1)^2 := by nlinarith
        exact sub_nonneg.mpr (div_le_self zero_le_one h1)
      · exact zero_le_one
    apply mul_nonneg (mul_nonneg (by norm_num) hC)
    apply prod_nonneg
    intro p hp
    have hp' : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    exact div_nonneg (by linarith) (by linarith)
  let f := fun d q : ℕ => Real.log N / S N * H g N (N-d*q)
  have hf (d q : ℕ) : 0 ≤ f d q :=
    mul_nonneg (div_nonneg (Real.log_nonneg hN) hs) (sq_nonneg _)
  have rect : RowSlice.Rect N (a/2) (1/g+ε) (N/(Real.log N)^12) f := by
    intro G K x y hk hx hy hxy hk' hd
    simp only [f,← mul_sum]
    exact hM N hMN hev G K x y hk hx hy hxy hk' hd
  have hl' : 2 ≤ Real.log N := hlN
  have ht := RowSlice.main hN ha hhN hl' (show 0 ≤ 1/g+ε by positivity) (ε:=ε)
    heN rect hf (F:=F) (l:=l) (h:=h) (c:=c) hc
  change (_ : ℝ) ≤ _
  apply le_trans _ ht
  rw [mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro d _
  simp only [f,← mul_sum]
  rw [mul_left_comm]
  rfl
