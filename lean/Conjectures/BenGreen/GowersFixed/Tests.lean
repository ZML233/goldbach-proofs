import Conjectures.BenGreen.GowersFixed.SideStable
import Conjectures.BenGreen.GowersFixed.Structural

-- SPDX-License-Identifier: Apache-2.0

/-! Pointwise rank bounds from tests at uniform side inputs. -/
noncomputable section
namespace BGFixed.Side
open Finset Function Module
open scoped BigOperators Matrix Classical

variable {p n d : ℕ} [Fact p.Prime]
abbrev Grid (p n d : ℕ) := Tup d (Vec p n)
abbrev FieldMat (p n d : ℕ) := Grid p n d → Mat p n

lemma spread_bound {F : FieldMat p n d} (hf : Multi F)
    (w : ℕ → Mat p n → ℝ)
    (hw : ∀ k M N, w (k+1) (M-N) ≤ w k M + w k N) (u : Grid p n d) :
    w d (F u) ≤ 2^d * 𝔼 z, w 0 (F z) := by
  induction d with
  | zero =>
    rw [pow_zero,one_mul]
    apply le_expect univ_nonempty
    intro z _
    rw [Subsingleton.elim u z]
  | succ d ih =>
    obtain ⟨⟨x,v⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (d+1) => Vec p n)).surjective u
    change w (d+1) (F (Fin.cons x v)) ≤ _
    have hh (y : Vec p n) :
        w (d+1) (F (Fin.cons x v)) ≤ w d (F (Fin.cons (x+y) v)) + w d (F (Fin.cons y v)) := by
      simpa only [hf.head,add_sub_cancel_right] using
        hw d (F (Fin.cons (x+y) v)) (F (Fin.cons y v))
    have h1 := le_expect univ_nonempty fun y _ => hh y
    have he : (𝔼 y, w d (F (Fin.cons (x+y) v))) = 𝔼 y, w d (F (Fin.cons y v)) :=
      Fintype.expect_equiv (Equiv.addLeft x) _ _ fun _ => rfl
    rw [expect_add_distrib,he,← two_mul] at h1
    rw [avg_cons,pow_succ',mul_assoc,mul_expect]
    exact h1.trans (mul_le_mul_of_nonneg_left (avg_le fun y => ih (hf.slice y) v) (by norm_num))

lemma rank_point {F : FieldMat p n d} (hf : Multi F) (u : Grid p n d) :
    Rrank (F u) ≤ 2^d * height F :=
  spread_bound hf (fun _ M => M.rank) (fun _ M N => by exact_mod_cast rank_sub_le M N) u

def miss (F : FieldMat p n d) (r : ℝ) : ℝ := prob fun z => r < Rrank (F z)

lemma miss_nn (F : FieldMat p n d) (r : ℝ) : 0 ≤ miss F r := prob_nn _

lemma miss_mono (F : FieldMat p n d) {r s : ℝ} (h : r ≤ s) : miss F s ≤ miss F r :=
  prob_mono fun _ hu => lt_of_le_of_lt h hu

lemma miss_add (F G : FieldMat p n d) (r s : ℝ) :
    miss (F+G) (r+s) ≤ miss F r + miss G s := by
  refine le_trans (prob_mono ?_) (prob_or _ _)
  intro z hz
  by_contra! hh
  exact not_le.mpr hz ((show Rrank (F z + G z) ≤ Rrank (F z) + Rrank (G z) by
    unfold Rrank
    exact_mod_cast rank_add_le _ _).trans (add_le_add hh.1 hh.2))

lemma miss_sub (F G : FieldMat p n d) (r s : ℝ) :
    miss (F-G) (r+s) ≤ miss F r + miss G s := by
  refine le_trans (prob_mono ?_) (prob_or _ _)
  intro z hz
  by_contra! hh
  exact not_le.mpr hz ((show Rrank (F z - G z) ≤ Rrank (F z) + Rrank (G z) by
    unfold Rrank
    exact_mod_cast rank_sub_le _ _).trans (add_le_add hh.1 hh.2))

lemma miss_height {F : FieldMat p n d} (hf : Multi F) (r : ℝ) :
    bit (2^d * r < height F) ≤ 2^d * miss F r := by
  let w := fun (k : ℕ) (M : Mat p n) => bit (2^k * r < Rrank M)
  have hw (k : ℕ) (M N : Mat p n) : w (k+1) (M-N) ≤ w k M + w k N := by
    unfold w
    refine le_trans (bit_mono ?_) (bit_or _ _)
    intro h
    by_contra! h'
    have hm : Rrank (M-N) ≤ Rrank M + Rrank N := by
      unfold Rrank
      exact_mod_cast rank_sub_le M N
    rw [pow_succ] at h
    linarith only [h,h'.1,h'.2,hm]
  by_cases ht : 2^d * r < height F
  · obtain ⟨v,_,hv⟩ := exists_le_of_le_expect univ_nonempty (le_refl (height F))
    have hh := spread_bound hf w hw v
    rw [bit_true ht]
    simpa only [w,bit_true (ht.trans_le hv),pow_zero,one_mul,miss,prob] using hh
  · rw [bit_false ht]
    exact mul_nonneg (by positivity) (miss_nn _ _)

end BGFixed.Side

end

noncomputable section
namespace BGFixed.Side
open Finset Function Module
open scoped BigOperators Matrix Classical

variable {p n d : ℕ} [Fact p.Prime]

abbrev Rows (p n d : ℕ) := Vec p n → FieldMat p n d
variable {F : Rows p n d} {r : ℝ}

lemma uniform_side {K : ℝ} (hk : 0 < K) (hs : StableSide p d K)
    (hf : ∀ x, Multi (F x)) (h : ∀ x y, height (cbr F x y) ≤ r) :
    ∃ L : Rows p n d, (∀ x, Multi (L x)) ∧ (∀ x y, L (x+y) = L x + L y) ∧
      ∀ x, height (F x - L x) ≤ (1+2*K) * r := by
  obtain ⟨L,hl,ha,hd⟩ := hs F hf
  have hd' : (𝔼 x, height (F x - L x)) ≤ K * r := by
    refine le_trans (mean_side _ _ hd) ?_
    exact mul_le_mul_of_nonneg_left
      (expect_le univ_nonempty fun x _ => expect_le univ_nonempty fun y _ => h x y) hk.le
  refine ⟨L,hl,ha,?_⟩
  intro x
  have hpt (y : Vec p n) : height (F x - L x) ≤ r +
      (height (F (x+y) - L (x+y)) + height (F y - L y)) := by
    refine le_trans ?_ (add_le_add (h x y)
      (height_sub (F (x+y) - L (x+y)) (F y - L y)))
    rw [show F x - L x = cbr F x y + (F (x+y) - L (x+y) - (F y - L y)) by
      rw [ha,cbr]; abel]
    exact height_add _ _
  have hmean := le_expect univ_nonempty fun y _ => hpt y
  have he : (𝔼 y, height (F (x+y) - L (x+y))) = 𝔼 y, height (F y - L y) :=
    Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  rw [expect_add_distrib,Fintype.expect_const,expect_add_distrib,he] at hmean
  linarith only [hd',hmean]

def diff (F : Rows p n d) (u x : Vec p n) := F (u+x) - F x

lemma major_row (hf : ∀ x, Multi (F x))
    (h : 63/64 ≤ 𝔼 x, prob fun y => height (cbr F x y) ≤ r) (u : Vec p n) :
    ∃ A : FieldMat p n d, Multi A ∧
      31/32 ≤ prob (fun x => height (A - diff F u x) ≤ 2*r) := by
  let B := fun x => prob fun y => height (cbr F x y) ≤ r
  have he : (𝔼 x, B (u+x)) = 𝔼 x, B x :=
    Fintype.expect_equiv (Equiv.addLeft u) _ _ fun _ => rfl
  have hh : 31/32 ≤ 𝔼 x, (B (u+x) + B x - 1) := by
    rw [expect_sub_distrib,Fintype.expect_const,expect_add_distrib,he]
    change 63/64 ≤ 𝔼 x, B x at h
    linarith only [h]
  obtain ⟨a,_,ha⟩ := exists_le_of_le_expect univ_nonempty hh
  refine ⟨diff F u a,(hf _).sub (hf _),ha.trans ?_⟩
  rw [← prob_equiv (Equiv.addLeft a)]
  refine (prob_inter _ _).trans (prob_mono fun b hb => ?_)
  rw [Equiv.coe_addLeft,show diff F u a - diff F u (a+b) =
    cbr F (u+a) b - cbr F a b by unfold diff cbr; rw [add_assoc]; abel,two_mul]
  exact (height_sub _ _).trans (add_le_add hb.1 hb.2)

lemma major_defect {C : Rows p n d}
    (h : ∀ u, 31/32 ≤ prob (fun x => height (C u - diff F u x) ≤ 2*r)) (u v : Vec p n) :
    height (cbr C u v) ≤ 6*r := by
  have h' := h v
  rw [← prob_equiv (Equiv.addLeft u)] at h'
  obtain ⟨x,h1,h2,h3⟩ := prob_witness3 (P := fun x => height (C u - diff F u x) ≤ 2*r)
    (Q := fun x => height (C v - diff F v (u+x)) ≤ 2*r)
    (R := fun x => height (C (u+v) - diff F (u+v) x) ≤ 2*r)
    (by change 31/32 ≤ prob (fun x => height (C v - diff F v (u+x)) ≤ 2*r) at h'
        linarith only [h u,h',h (u+v)])
  rw [show cbr C u v = (C u - diff F u x) + (C v - diff F v (u+x)) -
      (C (u+v) - diff F (u+v) x) by
    unfold cbr diff; rw [show v+(u+x) = u+v+x by abel]; abel]
  exact (height_sub _ _).trans ((add_le_add
    ((height_add _ _).trans (add_le_add h1 h2)) h3).trans (le_of_eq (by ring)))

end BGFixed.Side

end

/-! An exceptional fraction of triangles gives a proportional fraction
of exceptions to linearity. -/
noncomputable section
namespace BGFixed.Side
open Finset Function Module
open scoped BigOperators Matrix Classical

variable {p n d : ℕ} [Fact p.Prime]

variable {F : Rows p n d} {r : ℝ}

def badHead (F : Rows p n d) (r : ℝ) :=
  𝔼 x, prob fun y => r < height (cbr F x y)

lemma major_side {K : ℝ} (hk : 0 < K) (hs : StableSide p d K)
    (hf : ∀ x, Multi (F x)) (r : ℝ) :
    ∃ L : Rows p n d, (∀ x, Multi (L x)) ∧ (∀ x y, L (x+y) = L x + L y) ∧
      prob (fun x => (9+12*K)*r < height (F x - L x)) ≤ 64 * badHead F r := by
  by_cases h : 1/64 ≤ badHead F r
  · exact ⟨0,fun _ => Multi.zero,fun _ _ => (add_zero _).symm,
      (prob_le _).trans (by linarith only [h])⟩
  have hgood : 63/64 ≤ 𝔼 x, prob fun y => height (cbr F x y) ≤ r := by
    simp only [← not_lt,prob_not,expect_sub_distrib,Fintype.expect_const]
    rw [not_lt]
    change 63/64 ≤ 1 - badHead F r
    linarith only [h]
  choose C hC hc using major_row hf hgood
  obtain ⟨L,hL,hl,hb⟩ := uniform_side hk hs hC (major_defect hc)
  refine ⟨L,hL,hl,?_⟩
  unfold prob badHead
  rw [mul_expect]
  refine avg_le fun x => ?_
  by_cases hbad : (9+12*K)*r < height (F x - L x)
  · rw [bit_true hbad]
    by_contra! hn
    have h1 : 0 < prob (fun y => height (C x - diff F x y) ≤ 2*r ∧
        ¬r < height (cbr F x y)) := by
      refine lt_of_lt_of_le ?_ (prob_inter _ _)
      rw [prob_not]
      linarith only [hn,hc x]
    obtain ⟨y,hy,hy'⟩ := prob_pos h1
    have hxy := (height_sub (cbr F x y) (C x - diff F x y)).trans
      (add_le_add (le_of_not_gt hy') hy)
    rw [show cbr F x y - (C x - diff F x y) = F x - C x by unfold cbr diff; abel] at hxy
    have h2 := (height_add _ _).trans (add_le_add hxy (hb x))
    rw [sub_add_sub_cancel] at h2
    linarith only [hbad,h2]
  · rw [bit_false hbad]
    exact mul_nonneg (by norm_num) (prob_nn _)

def failHead (F : Rows p n d) (r : ℝ) :=
  𝔼 x, 𝔼 y, miss (cbr F x y) r

lemma failHead_nn (F : Rows p n d) (r : ℝ) : 0 ≤ failHead F r :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => miss_nn _ _

lemma test_head {K : ℝ} (hk : 0 < K) (hs : StableSide p d K)
    (hf : ∀ x, Multi (F x)) (r : ℝ) :
    ∃ L : Rows p n d, (∀ x, Multi (L x)) ∧ (∀ x y, L (x+y) = L x + L y) ∧
      (𝔼 x, miss (F x - L x) (2^d*((9+12*K)*(2^d*r)))) ≤
        64 * (2^d * failHead F r) := by
  obtain ⟨L,hL,ha,hh⟩ := major_side hk hs hf (2^d*r)
  refine ⟨L,hL,ha,le_trans ?_ (le_trans hh (mul_le_mul_of_nonneg_left ?_ (by norm_num)))⟩
  · refine avg_le fun x => expect_le univ_nonempty fun u _ => bit_mono fun h => ?_
    by_contra! h'
    exact not_le.mpr h ((rank_point (show Multi (F x - L x) from
      (hf _).sub (hL _)) u).trans (mul_le_mul_of_nonneg_left h' (by positivity)))
  · unfold badHead failHead
    simp only [prob,mul_expect]
    exact avg_le fun x => avg_le fun y => miss_height
      (show Multi (cbr F x y) from ((hf x).add (hf y)).sub (hf _)) r

end BGFixed.Side

end

noncomputable section
namespace BGFixed.Side
open Finset Function Module
open scoped BigOperators Matrix Classical

variable {p n d : ℕ} [Fact p.Prime]

def tests : {d : ℕ} → FieldMat p n d → ℝ → ℝ
  | 0, _, _ => 0
  | _+1, F, r => failHead (face F) r + 𝔼 x, tests (face F x) r

lemma tests_nn (F : FieldMat p n d) (r : ℝ) : 0 ≤ tests F r := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [tests]
    exact add_nonneg (failHead_nn _ _) (expect_nonneg fun _ _ => ih _)

lemma miss_face (F G : FieldMat p n (d+1)) (r : ℝ) :
    miss (F-G) r = 𝔼 x, miss (face F x - face G x) r := by
  unfold miss prob
  rw [avg_cons]
  rfl

lemma head_change (F G : Rows p n d) (r s : ℝ) :
    failHead G (r+3*s) ≤ failHead F r + 3 * 𝔼 x, miss (F x - G x) s := by
  have hp (x y : Vec p n) : miss (cbr G x y) (r+3*s) ≤
      miss (cbr F x y) r + (miss (F x-G x) s + miss (F y-G y) s + miss (F (x+y)-G (x+y)) s) := by
    rw [show cbr G x y = cbr F x y -
        ((F x-G x)+(F y-G y)-(F (x+y)-G (x+y))) by unfold cbr; abel,
      show 3*s = s+s+s by ring]
    exact (miss_sub _ _ _ _).trans (add_le_add le_rfl
      ((miss_sub _ _ _ _).trans (add_le_add (miss_add _ _ _ _) le_rfl)))
  have hh := avg_le fun x => avg_le fun y => hp x y
  have he (x : Vec p n) : (𝔼 y, miss (F (x+y) - G (x+y)) s) = 𝔼 y, miss (F y - G y) s :=
    Fintype.expect_equiv (Equiv.addLeft x) _ _ fun _ => rfl
  simp only [expect_add_distrib,Fintype.expect_const,he] at hh
  unfold failHead
  linarith only [hh]

lemma join_rows (G : Rows p n d) (hg : ∀ x, Multi (G x))
    (ha : ∀ x y, G (x+y) = G x + G y) :
    ∃ L : FieldMat p n (d+1), Multi L ∧ face L = G := by
  let L := fun u : Grid p n (d+1) => G (u 0) (Fin.tail u)
  have h (x : Vec p n) (u : Grid p n d) : L (Fin.cons x u) = G x u := by simp [L]
  refine ⟨L,multi_cons ?_ ?_,funext fun x => funext fun u => h x u⟩
  · intro z x y
    rw [h,h,h,ha,Pi.add_apply]
  · intro x
    simp only [h]
    exact hg x

def Robust (p d : ℕ) [Fact p.Prime] (K M : ℝ) : Prop :=
  ∀ {n : ℕ} (F : FieldMat p n d) (r : ℝ), 0 ≤ r →
    ∃ L : FieldMat p n d, Multi L ∧ miss (F - L) (K*r) ≤ M * tests F r

lemma robust_step {K M C : ℝ} (h : Robust p d K M) (hm : 0 < M)
    (hc : 0 < C) (hs : StableSide p d C) :
    Robust p (d+1) (K + 2^d*((9+12*C)*(2^d*(1+3*K)))) (M+64*(2^d*(1+3*M))) := by
  intro n F r hr
  choose G hg hd using fun x => h (face F x) r hr
  have hmean := avg_le hd
  rw [← mul_expect] at hmean
  obtain ⟨A,ha,ha',hd'⟩ := test_head hc hs hg (r+3*(K*r))
  obtain ⟨L,hl,he⟩ := join_rows A ha ha'
  have he' : (K+2^d*((9+12*C)*(2^d*(1+3*K))))*r = K*r +
      2^d*((9+12*C)*(2^d*(r+3*(K*r)))) := by ring
  refine ⟨L,hl,?_⟩
  rw [miss_face,he,he']
  have hp (x) : face F x - A x = face F x - G x + (G x - A x) := by abel
  simp only [hp]
  refine (avg_le (fun x => miss_add _ _ _ _)).trans ?_
  rw [expect_add_distrib]
  have hq : 0 ≤ failHead (face F) r := failHead_nn _ _
  have ht : 0 ≤ 𝔼 x, tests (face F x) r := expect_nonneg fun _ _ => tests_nn _ _
  have h1 := hmean.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hq) hm.le)
  have h2 := head_change (face F) G r (K*r)
  have h3 : failHead G (r+3*(K*r)) ≤ (1+3*M)*tests F r := by
    rw [tests]
    linarith only [h2,h1,ht]
  rw [add_mul _ (64*_)]
  refine add_le_add h1 (hd'.trans ?_)
  rw [mul_assoc 64,mul_assoc ((2:ℝ)^d)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) (by norm_num)

theorem robust (p d : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ K M, 0 < K ∧ 0 < M ∧ Robust p d K M := by
  induction d with
  | zero =>
    refine ⟨1,1,one_pos,one_pos,?_⟩
    intro n F r hr
    refine ⟨F,fun _ i => i.elim0,?_⟩
    simp [miss,prob,Rrank,tests,not_lt.mpr hr]
  | succ d ih =>
    obtain ⟨K,M,hk,hm,h⟩ := ih
    obtain ⟨C,hc,hs⟩ := stable_side p d hp
    exact ⟨_,_,by positivity,by positivity,robust_step h hm hc hs⟩

end BGFixed.Side

end
