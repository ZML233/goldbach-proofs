import Conjectures.Goldbach.AlgwPosconeQuatThreeThirteenIsotropicOrthantConjecture.Kernel

-- SPDX-License-Identifier: Apache-2.0
-- Adapted for coefficients (1,3,13,39) from the Goldbach community proof
-- AlgwPosconeQuatOneFifteenIsotropicOrthantConjecture by lishuchen0625-cyber
-- (goldbach-proofs, ee91412df). The original attribution also applies below.

namespace Pos39Arc
open Finset
noncomputable section
variable {q M : ℕ} [NeZero q] [NeZero M]

def emb (M : ℕ) (i : ZMod q) : ZMod M := (i.val:ZMod M)*↑(M/q)

omit [NeZero M] in
lemma emb_add (hd : q ∣ M) (i j : ZMod q) :
    emb M (i+j) = emb M i + emb M j := by
  have h : (q:ℤ) ∣ ((i+j).val:ℤ)-i.val-j.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  obtain ⟨k,hk⟩ := h
  have he : (q:ZMod M) * ↑(M/q) = 0 := by
    rw [← Nat.cast_mul,Nat.mul_div_cancel' hd,ZMod.natCast_self]
  have hc := congrArg (fun a : ℤ => (a:ZMod M)) hk
  simp only [Int.cast_sub,Int.cast_natCast,Int.cast_mul] at hc
  unfold emb
  linear_combination (↑(M/q):ZMod M)*hc + (k:ZMod M)*he

lemma average_pair (hd : q ∣ M) (c : ZMod q → ℂ) (t : ZMod M)
    (F : ZMod M → ZMod M → ℂ) :
    (q:ℂ)*(∑ a, c a * ∑ v, F (emb M a + t - v) v) =
    ∑ u : ZMod M, ∑ i : ZMod q, ∑ j : ZMod q,
      c (i+j) * F (emb M i + t - u) (emb M j + u) := by
  let T := fun a : ZMod q => c a * ∑ v, F (emb M a + t - v) v
  have h (i j : ZMod q) :
      ∑ u : ZMod M, c (i+j) * F (emb M i + t - u) (emb M j + u) = T (i+j) := by
    unfold T
    rw [← mul_sum,← Equiv.sum_comp (Equiv.addLeft (emb M j))
      (fun v => F (emb M (i+j) + t - v) v)]
    apply congrArg (fun x => c (i+j) * x)
    apply sum_congr rfl
    intro u _
    change _ = F (emb M (i+j) + t - (emb M j + u)) (emb M j + u)
    rw [emb_add hd,show emb M i + emb M j + t - (emb M j + u) = emb M i + t - u by abel]
  have hj (i : ZMod q) : ∑ j, T (i+j) = ∑ a, T a :=
    Equiv.sum_comp (Equiv.addLeft i) T
  conv_rhs => rw [sum_comm]
  simp_rw [sum_comm (s:=(univ:Finset (ZMod M))) (t:=(univ:Finset (ZMod q))),h,hj]
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]

lemma slice_energy (F : ZMod M → ℂ) :
    (∑ u : ZMod M, ∑ j : ZMod q, ‖F (emb M j + u)‖^2) =
    q * ∑ v, ‖F v‖^2 := by
  have h (j : ZMod q) : (∑ u, ‖F (emb M j + u)‖^2) = ∑ v, ‖F v‖^2 :=
    Equiv.sum_comp (Equiv.addLeft (emb M j)) (fun v => ‖F v‖^2)
  rw [sum_comm]
  simp only [h,sum_const,card_univ,ZMod.card,nsmul_eq_mul]

lemma slice_energy_rev (F : ZMod M → ℂ) (t : ZMod M) :
    (∑ u : ZMod M, ∑ i : ZMod q, ‖F (emb M i + t - u)‖^2) =
    q * ∑ v, ‖F v‖^2 := by
  have h (i : ZMod q) : (∑ u, ‖F (emb M i + t - u)‖^2) = ∑ v, ‖F v‖^2 :=
    Equiv.sum_comp (Equiv.subLeft (emb M i + t)) (fun v => ‖F v‖^2)
  rw [sum_comm]
  simp only [h,sum_const,card_univ,ZMod.card,nsmul_eq_mul]

end
end Pos39Arc


namespace Pos39Arc
open Finset Pos39Gauss Pos39Block Pos39Quad Pos15Moment
open Pos15Quad hiding uniform envelope total
open Pos15Block (block exp_add rational inverse residual phase0 expand_term residual_term completion Four tensor tensor_sum mass tensor_norm bil bil_expansion)
open Pos15Gauss hiding amp amp_bound form four four_eval complete_bound
noncomputable section
variable {q M : ℕ} [NeZero q] [NeZero M]

def cb (l t : ℕ) (i j : ZMod M) :=
  ∑ n ∈ Icc 1 (t-1), E ((l:ZMod M)*(i*(n:ZMod M)^2+j*((t:ZMod M)-(n:ZMod M))^2))

def ck (w x y z : ℕ) (i j : ZMod M) :=
  cb 1 w i j * cb 3 x i j * cb 13 y i j * cb 39 z i j

lemma cb_eq (l t M : ℕ) [NeZero M] (a b : ℤ) :
    cb l t (a:ZMod M) (b:ZMod M) = block l t (a/(M:ℝ)) (b/(M:ℝ)) := by
  unfold cb block
  apply sum_congr rfl
  intro n _
  let d : ℤ := l*(a*(n:ℤ)^2+b*((t:ℤ)-n)^2)
  have hd : (l:ZMod M)*((a:ZMod M)*(n:ZMod M)^2+(b:ZMod M)*((t:ZMod M)-(n:ZMod M))^2) =
      (d:ZMod M) := by unfold d; push_cast; rfl
  rw [hd,← rational]
  congr 1
  unfold d
  push_cast
  ring

lemma ck_eq (w x y z M : ℕ) [NeZero M] (a b : ℤ) :
    ck w x y z (a:ZMod M) (b:ZMod M) = kernel w x y z (a/(M:ℝ)) (b/(M:ℝ)) := by
  simp only [ck,kernel,cb_eq]

def angle (v : ZMod M) : ℝ := v.val/(M:ℝ)

lemma angle_emb (hd : q ∣ M) (i : ZMod q) :
    (i.val:ℝ) * ↑(M/q) / M = i.val/(q:ℝ) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hh : (q:ℝ) * ↑(M/q) = M := by exact_mod_cast Nat.mul_div_cancel' hd
  field_simp
  linear_combination (i.val:ℝ)*hh

lemma ck_shift (hd : q ∣ M) (w x y z : ℕ) (i j : ZMod q) (t : ℤ) (u : ZMod M) :
    ck w x y z (emb M i+(t:ZMod M)-u) (emb M j+u) =
      shiftedKernel w x y z (t/(M:ℝ)) (angle u) i j := by
  let p := fun k : ZMod q => (k.val:ℤ)*↑(M/q:ℕ)
  have he (k : ZMod q) : (p k:ZMod M) = emb M k := by
    unfold p emb
    rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  have hr (k : ZMod q) : (p k:ℝ)/M = k.val/(q:ℝ) := by
    unfold p
    rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast,angle_emb hd]
  have h := ck_eq w x y z M (p i+t-u.val) (p j+u.val)
  rw [Int.cast_sub,Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val,he,Int.cast_add,
    Int.cast_natCast,ZMod.natCast_zmod_val,he] at h
  rw [h,shiftedKernel,angle,Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_add,
    Int.cast_natCast,sub_div,add_div,add_div,hr,hr]

def line (w x y z : ℕ) (a b : ZMod M → ℂ) (v : ZMod M) :=
  ∑ u, a (v-u) * ck w x y z (v-u) u * b u

lemma line_bil (hd : q ∣ M) (w x y z : ℕ) (a b : ZMod M → ℂ)
    (t : ℤ) (cut : ZMod q → ℂ) :
    (q:ℂ)*(∑ i, cut i * line w x y z a b (emb M i+(t:ZMod M))) =
    ∑ u : ZMod M, bil (fun i => a (emb M i+(t:ZMod M)-u)) (fun j => b (emb M j+u))
      cut (shiftedKernel w x y z (t/(M:ℝ)) (angle u)) := by
  unfold line
  rw [average_pair hd cut (t:ZMod M)
    (fun i j => a i * ck w x y z i j * b j)]
  apply sum_congr rfl
  intro u _
  unfold bil
  simp only [mul_sum,ck_shift hd]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

end
end Pos39Arc


namespace Pos39Arc
open Finset Pos39Gauss Pos39Block Pos39Quad Pos15Moment
open Pos15Quad hiding uniform envelope total
open Pos15Block (block exp_add rational inverse residual phase0 expand_term residual_term completion Four tensor tensor_sum mass tensor_norm bil bil_expansion)
open Pos15Gauss hiding amp amp_bound form four four_eval complete_bound
noncomputable section
variable {q M : ℕ} [NeZero q] [NeZero M]

def cost (q w x y z : ℕ) :=
  4*(q:ℝ)^7*(q.divisors.card:ℝ)^3*(q.gcd (Q w x y z):ℝ)

lemma bil_linear (w x y z : ℕ) (δ u : ℝ) (a b c : ZMod q → ℂ)
    (hc : ∀ v, ‖c v‖ ≤ 1) (hs : ∀ v, c v ≠ 0 → IsUnit v)
    {P H : ℝ} (hp : productMass q w x y z δ u ≤ P) (hh : 0 ≤ H)
    (hH : cost q w x y z ≤ H^8) :
    ‖bil a b c (shiftedKernel w x y z δ u)‖ * (q:ℝ)^2 ≤
      156*P*H*(energy a + energy b) := by
  have h0 : 0 ≤ productMass q w x y z δ u := by unfold productMass mass; positivity
  have hp0 := h0.trans hp
  have ha : 0 ≤ energy a := by unfold energy; positivity
  have hb : 0 ≤ energy b := by unfold energy; positivity
  have he : energy a ^ 4 * energy b ^ 4 ≤ (energy a + energy b)^8 := by
    rw [← mul_pow,show 8 = 2*4 from rfl,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (by positivity)
  refine (bilinear w x y z δ u a b c hc hs).trans ?_
  have hcost : 0 ≤ cost q w x y z := by unfold cost; positivity
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hp
    (by norm_num : (0:ℝ) ≤ 156)) 8)
    (mul_le_mul he hH hcost (by positivity))
    (mul_nonneg (by positivity) hcost) (by positivity)).trans_eq ?_
  ring

theorem line_bound (hd : q ∣ M) (w x y z : ℕ) (a b : ZMod M → ℂ)
    (t : ℤ) (c : ZMod q → ℂ) (hc : ∀ v, ‖c v‖ ≤ 1) (hs : ∀ v, c v ≠ 0 → IsUnit v)
    {P H : ℝ} (hp : ∀ u : ℝ, productMass q w x y z (t/(M:ℝ)) u ≤ P)
    (hh : 0 ≤ H) (hH : cost q w x y z ≤ H^8) :
    ‖∑ i, c i * line w x y z a b (emb M i+(t:ZMod M))‖ * (q:ℝ)^2 ≤
      156*P*H*(energy a + energy b) := by
  have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  apply le_of_mul_le_mul_left _ hq
  rw [← mul_assoc]
  conv_lhs => lhs; lhs; rw [← Complex.norm_natCast q]
  rw [← norm_mul,line_bil hd]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le ..) (sq_nonneg _)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum (fun u _ => bil_linear w x y z _ _ _ _ c hc hs (hp (angle u)) hh hH)).trans_eq ?_
  rw [← mul_sum,sum_add_distrib]
  unfold energy
  rw [slice_energy_rev,slice_energy]
  ring

end
end Pos39Arc


namespace Pos39Arc
open Finset
noncomputable section

def offsets (M X q : ℕ) :=
  (Icc (-(M:ℤ)) (M:ℤ)).filter fun t => |t| * X * q ≤ (M:ℤ)

def loc (M q : ℕ) (t : ℤ) (a : ℕ) : ZMod M :=
  ↑(a*(M/q)) + t

def valid (M X q : ℕ) (t : ℤ) (a : ℕ) :=
  q ∈ Icc 1 X ∧ t ∈ offsets M X q ∧ a ∈ range q ∧ IsUnit (a:ZMod q)

variable {M X : ℕ} [NeZero M]

lemma select_arc (hx : 0 < X) (hd : ∀ q ∈ Icc 1 X, q ∣ M) (v : ZMod M) :
    ∃ q t a, valid M X q t a ∧ loc M q t a = v := by
  obtain ⟨r,hr,hrx⟩ := Real.exists_rat_abs_sub_le_and_den_le (v.val/(M:ℝ)) hx
  let q := r.den
  have hq : 0 < q := r.pos
  let _ : NeZero q := ⟨hq.ne'⟩
  have hi : q ∈ Icc 1 X := mem_Icc.mpr ⟨hq,hrx⟩
  let L := M/q
  have he : q*L = M := Nat.mul_div_cancel' (hd q hi)
  let t := (v.val:ℤ)-r.num*L
  let a := (r.num:ZMod q).val
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have he' : (q:ℝ)*L = M := by exact_mod_cast he
  have ht : (t:ℝ)/M = v.val/(M:ℝ) - (r:ℝ) := by
    rw [Rat.cast_def]
    change _ = _ - (r.num:ℝ)/q
    unfold t
    push_cast
    field_simp
    linear_combination -r.num * he'
  rw [← ht,abs_div,abs_of_pos hm] at hr
  change |(t:ℝ)| / M ≤ 1 / (((X:ℝ)+1)*q) at hr
  have hr' := (div_le_div_iff₀ hm (by positivity)).mp hr
  have hle : |t| * X * q ≤ (M:ℤ) := by
    have h : |(t:ℝ)| * X * q ≤ M := by
      linarith [show 0 ≤ |(t:ℝ)| * q by positivity]
    exact_mod_cast h
  have ht' : t ∈ offsets M X q := by
    have h1 : (1:ℤ) ≤ X := by exact_mod_cast hx
    have h2 : (1:ℤ) ≤ q := by exact_mod_cast hq
    have h3 := le_mul_of_one_le_right (abs_nonneg t) h1
    have h4 := le_mul_of_one_le_right (show (0:ℤ) ≤ |t| * X by positivity) h2
    exact mem_filter.mpr ⟨mem_Icc.mpr (abs_le.mp (h3.trans (h4.trans hle))),hle⟩
  have ha : IsUnit (a:ZMod q) := by
    unfold a
    rw [ZMod.natCast_zmod_val]
    have h := (ZMod.isUnit_iff_coprime r.num.natAbs q).mpr r.reduced
    rw [← Int.cast_natCast] at h
    rcases le_total 0 r.num with h0|h0
    · rwa [Int.natAbs_of_nonneg h0] at h
    · rw [show (r.num.natAbs:ℤ) = -r.num by omega,Int.cast_neg] at h
      simpa using h
  refine ⟨q,t,a,⟨hi,ht',mem_range.mpr (ZMod.val_lt _),ha⟩,?_⟩
  have hda : (q:ℤ) ∣ (a:ℤ)-r.num := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [a]
  obtain ⟨k,hk⟩ := hda
  have h0 : (a:ℤ)*L+t = (v.val:ℤ)+M*k := by
    unfold t
    have hez : (q:ℤ)*L=M := by exact_mod_cast he
    linear_combination L*hk + k*hez
  have hh := congrArg (fun x : ℤ => (x:ZMod M)) h0
  simp at hh
  simpa only [loc,Nat.cast_mul] using hh

def cut (M : ℕ) (Q : ZMod M → ℕ) (T : ZMod M → ℤ) (A : ZMod M → ℕ)
    (q : ℕ) (t : ℤ) (a : ℕ) : ℂ :=
  let v := loc M q t a
  if Q v = q ∧ T v = t ∧ A v = a then 1 else 0

theorem dissection (hx : 0 < X) (hd : ∀ q ∈ Icc 1 X, q ∣ M) :
    ∃ c : ℕ → ℤ → ℕ → ℂ,
    (∀ q t a, ‖c q t a‖ ≤ 1) ∧
    (∀ q t a, c q t a ≠ 0 → valid M X q t a) ∧
    ∀ F : ZMod M → ℂ, (∑ v, F v) =
      ∑ q ∈ Icc 1 X, ∑ t ∈ offsets M X q, ∑ a ∈ range q, c q t a * F (loc M q t a) := by
  classical
  choose Q T A h using select_arc hx hd
  refine ⟨cut M Q T A, ?_, ?_, ?_⟩
  · intro q t a
    unfold cut
    dsimp only
    split <;> simp
  · intro q t a hn
    let v := loc M q t a
    have hv : Q v = q ∧ T v = t ∧ A v = a := by
      by_contra hh
      exact hn (ite_eq_right hh)
    rw [← hv.1,← hv.2.1,← hv.2.2]
    exact (h v).1
  intro F
  let term := fun (q : ℕ) (t : ℤ) (a : ℕ) (v : ZMod M) =>
    if Q v = q then (if T v = t then (if A v = a then F v else 0) else 0) else 0
  have row (q : ℕ) (t : ℤ) (a : ℕ) :
      cut M Q T A q t a * F (loc M q t a) = ∑ v, term q t a v := by
    let w := loc M q t a
    rw [sum_eq_single w]
    · change (if Q w = q ∧ T w = t ∧ A w = a then (1:ℂ) else 0) * F w = _
      unfold term
      split_ifs <;> simp_all only [one_mul,zero_mul] <;> tauto
    · intro v _ hv
      unfold term
      split_ifs with hq ht ha
      · exact (hv (by unfold w; rw [← hq,← ht,← ha]; exact (h v).2.symm)).elim
      all_goals rfl
    · simp
  simp_rw [row]
  simp_rw [sum_comm (s:=range _) (t:=(univ : Finset (ZMod M)))]
  simp_rw [sum_comm (s:=offsets M X _) (t:=(univ : Finset (ZMod M)))]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  obtain ⟨hq,ht,ha,_⟩ := (h v).1
  simp only [term,← ite_sum_zero,sum_ite_eq,hq,ht,ha,ite_true]

end
end Pos39Arc



namespace Pos39Arc
open Finset
noncomputable section

lemma telescope (H : ℝ) (hH : 1 ≤ H) (N : ℕ) :
    (∑ i ∈ range N, 1 / (H+i)^2) ≤ 2/H - 2/(H+N) := by
  have hp : 0 < H := by linarith
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ,← add_assoc]
    have h (x : ℝ) (hx : 1 ≤ x) : 1/x^2 ≤ 2/x - 2/(x+1) := by
      have hx' : 0 < x := by linarith
      field_simp
      nlinarith
    linarith [h (H+n) (by linarith [Nat.cast_nonneg (α:=ℝ) n])]

lemma int_tail (H : ℝ) (hH : 1 ≤ H) (S : Finset ℤ) :
    ∑ t ∈ S, 1 / (H+|(t:ℝ)|)^2 ≤ 4/H := by
  let f := fun t : ℤ => 1 / (H+|(t:ℝ)|)^2
  let N := S.sup Int.natAbs + 1
  let A := (range N).image (fun i : ℕ => (i:ℤ))
  let B := (range N).image (fun i : ℕ => -(i:ℤ))
  have hs : S ⊆ A ∪ B := by
    intro t ht
    have h : t.natAbs ∈ range N := mem_range.mpr (Nat.lt_succ_of_le (le_sup ht))
    rcases le_total 0 t with hp|hp
    · exact mem_union_left _ (mem_image.mpr ⟨_,h,by omega⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_,h,by omega⟩)
  have hn (t : ℤ) : 0 ≤ f t := by unfold f; positivity
  have hp : 0 < H := by linarith
  have ht : ∑ i ∈ range N, 1 / (H+i)^2 ≤ 2/H :=
    (telescope H hH N).trans (sub_le_self _ (by positivity))
  have ha : ∑ t ∈ A, f t ≤ 2/H := by
    unfold A
    rw [sum_image (by intro x _ y _ h; simpa using h)]
    simpa [f] using ht
  have hb : ∑ t ∈ B, f t ≤ 2/H := by
    unfold B
    rw [sum_image (by intro x _ y _ h; simpa using h)]
    simpa [f] using ht
  change ∑ t ∈ S, f t ≤ _
  refine (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hn i)).trans ?_
  rw [show (4:ℝ)/H = 2/H+2/H by ring]
  refine le_trans ?_ (add_le_add ha hb)
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => hn i)

def scale (X M : ℝ) (t : ℤ) := 1 + |(t:ℝ)/M| * X^2

theorem offset_bound (X M Y : ℝ) (hx : 1 ≤ X) (hm : X^2 ≤ M) (hy : 1 ≤ Y)
    (S : Finset ℤ) (hs : ∀ t ∈ S, Y ≤ scale X M t) :
    ∑ t ∈ S, 1/(scale X M t)^2 ≤ 16*M/(X^2*Y) := by
  have hx' : 0 < X := by linarith
  have hm' : 0 < M := lt_of_lt_of_le (by positivity) hm
  have hy' : 0 < Y := by linarith
  let K := M/X^2
  have hk : 1 ≤ K := (one_le_div (by positivity : 0 < X^2)).mpr hm
  have hk' : 0 < K := by linarith
  have he (t : ℤ) : K * scale X M t = K + |(t:ℝ)| := by
    unfold K scale
    rw [abs_div,abs_of_pos hm']
    field_simp
  calc
    _ ≤ ∑ t ∈ S, (2*K)^2*(1/(K*Y+|(t:ℝ)|)^2) := by
      apply sum_le_sum
      intro t ht
      have ht' := hs t ht
      have hp : 0 < scale X M t := hy'.trans_le ht'
      have h : K*Y+|(t:ℝ)| ≤ 2*K*scale X M t := by
        linarith [he t,mul_le_mul_of_nonneg_left ht' hk'.le]
      rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
        one_mul,← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h 2
    _ ≤ (2*K)^2 * (4/(K*Y)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (int_tail _ (one_le_mul_of_one_le_of_one_le hk hy) S) (by positivity)
    _ = _ := by unfold K; field_simp; ring

end
end Pos39Arc


namespace Pos39Arc
open Finset Pos39Block Pos39Quad
open Pos15Quad hiding uniform envelope total
open Pos15Block (block exp_add rational inverse residual phase0 expand_term residual_term completion Four tensor tensor_sum mass tensor_norm bil bil_expansion)
noncomputable section

def good (X : ℝ) (n : ℕ) := 2 ≤ n ∧ (n:ℝ) ≤ 2*X

def box (X : ℝ) (w x y z : ℕ) :=
  good X w ∧ good X x ∧ good X y ∧ good X z

def amp (X K : ℝ) (q : ℕ) := K*X*(1+Real.log q)

def uniformMass (K : ℝ) : Prop :=
  ∀ (X : ℝ) (q : ℕ) [NeZero q] (δ u : ℝ) (l t : ℕ),
    1 ≤ X → (q:ℝ) ≤ X → |δ| * X*q ≤ 1 → 1 ≤ l → l ≤ 39 → good X t →
    mass (q:=q) (residual l t δ u) * Real.sqrt (1+|δ| * X^2) ≤ amp X K q

theorem uniform_mass : ∃ K, 0 < K ∧ uniformMass K := by
  obtain ⟨K,hK,h⟩ := total
  refine ⟨K,hK,?_⟩
  intro X q _ δ u l t hx hq hd hl hl' ht
  obtain ⟨ht,htt⟩ := ht
  have ht' : ((t-1:ℕ):ℝ) ≤ 2*X := (Nat.cast_le.mpr (Nat.sub_le t 1)).trans htt
  have hla : |(l:ℝ)*δ| * X*q ≤ 39 := by
    rw [abs_mul,Nat.abs_cast, mul_assoc,mul_assoc]
    rw [mul_assoc] at hd
    exact (mul_le_of_le_one_right (by positivity) hd).trans (by exact_mod_cast hl')
  have hh := h X (t-1) q (l*δ) (2*l*u*t) hx (by omega) ht' hla hq
  refine le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
    (by unfold mass; positivity)) hh
  rw [abs_mul,Nat.abs_cast]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hl)) (sq_nonneg _))

variable {q : ℕ} [NeZero q] {K X δ : ℝ} {w x y z : ℕ}

lemma amp_pos (hk : 0 < K) (hx : 1 ≤ X) (q : ℕ) [NeZero q] : 0 < amp X K q := by
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hl := Real.log_nonneg hq
  have hx' : 0 < X := by linarith
  unfold amp
  positivity

lemma product_mass (hk : 0 < K) (h : uniformMass K) (hx : 1 ≤ X)
    (hq : (q:ℝ) ≤ X) (hd : |δ| * X*q ≤ 1) (ht : box X w x y z) (u : ℝ) :
    productMass q w x y z δ u ≤ (amp X K q)^4 / (1+|δ| * X^2)^2 := by
  obtain ⟨hw,hx',hy,hz⟩ := ht
  have ha := amp_pos hk hx q
  have h1 := h X q δ u 1 w hx hq hd (by decide) (by decide) hw
  have h2 := h X q δ u 3 x hx hq hd (by decide) (by decide) hx'
  have h3 := h X q δ u 13 y hx hq hd (by decide) (by decide) hy
  have h4 := h X q δ u 39 z hx hq hd (by decide) (by decide) hz
  have hb := mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (by unfold mass; positivity) ha.le)
    h3 (by unfold mass; positivity) (by positivity)) h4 (by unfold mass; positivity) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  let V := 1+|δ| * X^2
  have hs : V^2 = (Real.sqrt V)^4 := by
    rw [show 4=2*2 from rfl,pow_mul,Real.sq_sqrt (by unfold V; positivity)]
  unfold productMass
  rw [hs]
  unfold V
  convert hb using 1 <;> ring

end
end Pos39Arc



namespace Pos39Arc
open Finset Pos15Moment Pos39Block
open Pos15Block (block exp_add rational inverse residual phase0 expand_term residual_term completion Four tensor tensor_sum mass tensor_norm bil bil_expansion)
noncomputable section
variable {q M : ℕ} [NeZero q] [NeZero M] {K X H Y : ℝ} {w x y z : ℕ}

def arc (w x y z : ℕ) (a b : ZMod M → ℂ) (c : ℤ → ZMod q → ℂ) (S : Finset ℤ) :=
  ∑ t ∈ S, ∑ i, c t i * line w x y z a b (emb M i+(t:ZMod M))

theorem arc_bound (hd : q ∣ M) (hk : 0 < K) (h : uniformMass K) (hx : 1 ≤ X)
    (hq : (q:ℝ) ≤ X) (hm : X^2 ≤ M) (ht : box X w x y z)
    (a b : ZMod M → ℂ) (c : ℤ → ZMod q → ℂ) (S : Finset ℤ)
    (hc : ∀ t ∈ S, ∀ v, ‖c t v‖ ≤ 1)
    (hs : ∀ t ∈ S, ∀ v, c t v ≠ 0 → IsUnit v)
    (hδ : ∀ t ∈ S, |(t:ℝ)/M| * X*q ≤ 1)
    (hy : 1 ≤ Y) (hY : ∀ t ∈ S, Y ≤ scale X M t)
    (hh : 0 ≤ H) (hH : cost q w x y z ≤ H^8) :
    ‖arc w x y z a b c S‖ * (q:ℝ)^2 ≤
      156*(amp X K q)^4*H*(energy a + energy b) * (16*M/(X^2*Y)) := by
  let D := 156*(amp X K q)^4*H*(energy a + energy b)
  have hD : 0 ≤ D := by unfold D energy; positivity
  refine (mul_le_mul_of_nonneg_right (norm_sum_le ..) (sq_nonneg _)).trans ?_
  rw [sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (offset_bound X M Y hx hm hy S hY) hD)
  rw [mul_sum]
  apply sum_le_sum
  intro t ht'
  refine (line_bound hd w x y z a b t (c t) (hc t ht') (hs t ht')
    (product_mass hk h hx hq (hδ t ht') ht) hh hH).trans_eq ?_
  unfold scale
  ring

lemma scale_one (X M : ℝ) (t : ℤ) : 1 ≤ scale X M t := by
  unfold scale
  exact le_add_of_nonneg_right (by positivity)

theorem small_tail (hd : q ∣ M) (hk : 0 < K) (h : uniformMass K) (hx : 1 ≤ X)
    (hq : (q:ℝ) ≤ X) (hm : X^2 ≤ M) (ht : box X w x y z)
    (a b : ZMod M → ℂ) (c : ℤ → ZMod q → ℂ) (S : Finset ℤ)
    (hc : ∀ t ∈ S, ∀ v, ‖c t v‖ ≤ 1)
    (hs : ∀ t ∈ S, ∀ v, c t v ≠ 0 → IsUnit v)
    (hδ : ∀ t ∈ S, |(t:ℝ)/M| * X*q ≤ 1)
    (hy : 1 ≤ Y) (hY : ∀ t ∈ S, Y ≤ scale X M t) :
    ‖arc w x y z a b c S‖ * (q:ℝ) ≤
      156*(amp X K q)^4*(2*q.divisors.card)*(energy a + energy b) * (16*M/(X^2*Y)) := by
  have hp : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  let d := (q.divisors.card:ℝ)
  have hd' : 1 ≤ d := by
    have h1 : 1 ∈ q.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,NeZero.ne q⟩
    unfold d
    exact_mod_cast (show 1 ≤ q.divisors.card from card_pos.mpr ⟨_,h1⟩)
  have hcost : cost q w x y z ≤ ((2*d)*q)^8 := by
    unfold cost
    have hg : (q.gcd (Q w x y z):ℝ) ≤ q := by exact_mod_cast Nat.gcd_le_left _ (NeZero.pos q)
    calc
      _ ≤ 4*(q:ℝ)^7*d^3*q := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = (4*d^3)*(q:ℝ)^8 := by ring
      _ ≤ (2*d)^8*(q:ℝ)^8 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [mul_pow]
        exact mul_le_mul (by norm_num) (pow_le_pow_right₀ hd' (by decide)) (by positivity) (by positivity)
      _ = _ := (mul_pow ..).symm
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc,← sq]
  exact (arc_bound hd hk h hx hq hm ht a b c S hc hs hδ hy hY
    (by unfold d; positivity) hcost).trans_eq (by unfold d; ring)

end
end Pos39Arc



namespace Pos39Arc
open Finset Pos39Block
open Pos15Block (block exp_add rational inverse residual phase0 expand_term residual_term completion Four tensor tensor_sum mass tensor_norm bil bil_expansion)
noncomputable section

theorem gcd_sum (X A : ℕ) (ha : 0 < A) :
    (∑ q ∈ Icc 1 X, (q.gcd A:ℝ)/q) ≤ (A.divisors.card:ℝ)*(1+Real.log X) := by
  let f := fun q : ℕ => (q.gcd A, q / q.gcd A)
  let g := fun p : ℕ × ℕ => (p.2:ℝ)⁻¹
  have he (q : ℕ) : (f q).1 * (f q).2 = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hi : Set.InjOn f (Icc 1 X) := by
    intro p _ q _ h
    exact (he p).symm.trans ((congrArg (fun i : ℕ × ℕ => i.1*i.2) h).trans (he q))
  have hs : (Icc 1 X).image f ⊆ A.divisors ×ˢ Icc 1 X := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨hq,hX⟩ := mem_Icc.mp hq
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,ha.ne'⟩,
      mem_Icc.mpr ⟨Nat.div_pos (Nat.gcd_le_left A hq) (Nat.gcd_pos_of_pos_right q ha),
        (Nat.div_le_self _ _).trans hX⟩⟩
  have hv (q : ℕ) (hq : q ∈ Icc 1 X) : (q.gcd A:ℝ)/q = g (f q) := by
    have hq' : (0:ℝ) < q := by exact_mod_cast (mem_Icc.mp hq).1
    have hd : 0 < ((f q).2:ℝ) := by
      exact_mod_cast (mem_Icc.mp (mem_product.mp (hs (mem_image_of_mem f hq))).2).1
    have hh : (q.gcd A:ℝ)*((f q).2:ℝ) = q := by
      exact_mod_cast (show q.gcd A * (f q).2 = q from he q)
    unfold g
    field_simp
    exact hh
  rw [sum_congr rfl hv,← sum_image hi]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by unfold g; positivity)).trans ?_
  rw [sum_product]
  dsimp only [g]
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    using harmonic_le_one_add_log X

def allowance (q A : ℕ) (Z : ℝ) :=
  2*(q.divisors.card:ℝ)*q*(q.gcd A:ℝ)/Z

theorem cost_large {q : ℕ} [NeZero q] (w x y z : ℕ) {Z : ℝ}
    (hz : 0 < Z) (hq : Z^8 ≤ q) :
    cost q w x y z ≤ (allowance q (Q w x y z) Z)^8 := by
  let d := (q.divisors.card:ℝ)
  let g := (q.gcd (Q w x y z):ℝ)
  have hd : 1 ≤ d := by
    have h1 : q ∈ q.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,NeZero.ne q⟩
    unfold d
    exact_mod_cast (show 1 ≤ q.divisors.card from card_pos.mpr ⟨_,h1⟩)
  have hg : 1 ≤ g := by
    unfold g
    exact_mod_cast Nat.gcd_pos_of_pos_left (Q w x y z) (NeZero.pos q)
  have hd0 : 0 < d := by linarith
  have hg0 : 0 < g := by linarith
  change 4*(q:ℝ)^7*d^3*g ≤ (2*d*q*g/Z)^8
  rw [div_pow,le_div_iff₀ (by positivity)]
  calc
    _ ≤ 4*(q:ℝ)^7*d^3*g*q := mul_le_mul_of_nonneg_left hq (by positivity)
    _ = 4*d^3*(q:ℝ)^8*g := by ring
    _ ≤ 2^8*d^8*(q:ℝ)^8*g^8 := by
      have h₁ : 4*d^3 ≤ 2^8*d^8 :=
        mul_le_mul (by norm_num) (pow_le_pow_right₀ hd (by decide)) (by positivity) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by positivity))
        (le_self_pow₀ hg (by decide)) hg0.le (by positivity)
    _ = _ := by ring

theorem sum_saving {A X : ℕ} {Z D : ℝ} (ha : 0 < A) (hz : 0 < Z)
    (hd : 0 ≤ D) (S : Finset ℕ) (hs : S ⊆ Icc 1 X)
    (ht : ∀ q ∈ S, (q.divisors.card:ℝ) ≤ D) :
    ∑ q ∈ S, allowance q A Z / (q:ℝ)^2 ≤
      2*D/Z * ((A.divisors.card:ℝ)*(1+Real.log X)) := by
  have hh : ∑ q ∈ S, (q.gcd A:ℝ)/q ≤ (A.divisors.card:ℝ)*(1+Real.log X) := by
    refine le_trans ?_ (gcd_sum X A ha)
    exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*D/Z))
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  have hp : (0:ℝ) < q := by exact_mod_cast (mem_Icc.mp (hs hq)).1
  calc
    _ = 2*(q.divisors.card:ℝ)/Z * ((q.gcd A:ℝ)/q) := by unfold allowance; field_simp
    _ ≤ _ := by gcongr; exact ht q hq

end
end Pos39Arc




namespace Pos39Arc
open Finset Pos39Block Pos15Moment
open Pos15Block (block exp_add rational inverse residual phase0 expand_term residual_term completion Four tensor tensor_sum mass tensor_norm bil bil_expansion)
noncomputable section
variable {M X q : ℕ} [NeZero M] {K D Z : ℝ} {w x y z : ℕ}

def sectionSum (w x y z : ℕ) (a b : ZMod M → ℂ) (q : ℕ)
    (c : ℤ → ℕ → ℂ) (S : Finset ℤ) :=
  ∑ t ∈ S, ∑ i ∈ range q, c t i * line w x y z a b (loc M q t i)

lemma as_arc [NeZero q] (w x y z : ℕ) (a b : ZMod M → ℂ)
    (c : ℤ → ℕ → ℂ) (S : Finset ℤ) :
    sectionSum w x y z a b q c S =
    arc w x y z a b (fun t i => c t (i:ZMod q).val) S := by
  unfold sectionSum arc
  apply sum_congr rfl
  intro t _
  refine sum_bij' (fun i _ => (i:ZMod q)) (fun i _ => i.val) ?_ ?_ ?_ ?_ ?_
  · intro i _
    exact mem_univ _
  · intro i _
    exact mem_range.mpr i.val_lt
  · intro i hi
    exact ZMod.val_natCast_of_lt (mem_range.mp hi)
  · intro i _
    exact ZMod.natCast_zmod_val i
  · intro i hi
    simp only [loc,emb,Nat.cast_mul,ZMod.val_natCast_of_lt (mem_range.mp hi)]

lemma in_arc {t : ℤ} (ht : t ∈ offsets M X q) :
    |(t:ℝ)/M| * X * q ≤ 1 := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have hh : |(t:ℝ)| * X * q ≤ M := by exact_mod_cast (mem_filter.mp ht).2
  rw [abs_div,abs_of_pos hm,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hm,one_mul]
  exact hh

def budget (X : ℕ) (K : ℝ) (a b : ZMod M → ℂ) :=
  156*(amp X K X)^4*(energy a + energy b) * (16*M/(X:ℝ)^2)

lemma budget_nonneg (X : ℕ) (K : ℝ) (a b : ZMod M → ℂ) :
    0 ≤ budget X K a b := by unfold budget energy; positivity

lemma amp_le (hk : 0 < K) (hqx : q ∈ Icc 1 X) :
    (amp X K q)^4 ≤ (amp X K X)^4 := by
  obtain ⟨hq,hx⟩ := mem_Icc.mp hqx
  let _ : NeZero q := ⟨by omega⟩
  have hxp : (1:ℝ) ≤ X := by exact_mod_cast hq.trans hx
  apply pow_le_pow_left₀ (amp_pos hk hxp q).le
  unfold amp
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.log_le_log
    (by positivity) (by exact_mod_cast hx))) (by positivity)

theorem large_one (hqx : q ∈ Icc 1 X) (hd : q ∣ M)
    (hk : 0 < K) (h : uniformMass K) (hm : (X:ℝ)^2 ≤ M) (ht : box X w x y z)
    (a b : ZMod M → ℂ) (c : ℤ → ℕ → ℂ) (S : Finset ℤ) (hS : S ⊆ offsets M X q)
    (hc : ∀ t i, ‖c t i‖ ≤ 1) (hs : ∀ t i, c t i ≠ 0 → IsUnit (i:ZMod q))
    (hz : 0 < Z) (hl : Z^8 ≤ q) :
    ‖sectionSum w x y z a b q c S‖ ≤
      budget X K a b * (allowance q (Q w x y z) Z / (q:ℝ)^2) := by
  obtain ⟨hq,hx⟩ := mem_Icc.mp hqx
  let _ : NeZero q := ⟨by omega⟩
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hq.trans hx
  rw [as_arc,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have he (t : ℤ) (_ : t ∈ S) (i : ZMod q) (hi : c t i.val ≠ 0) : IsUnit i := by
    simpa only [ZMod.natCast_zmod_val] using hs t _ hi
  refine (arc_bound hd hk h hx' (by exact_mod_cast hx) hm ht a b _ S
    (fun t _ i => hc t i.val) he (fun _ h' => in_arc (hS h')) le_rfl
    (fun t _ => scale_one _ _ t) (by unfold allowance; positivity)
    (cost_large w x y z hz hl)).trans ?_
  unfold budget
  rw [mul_one]
  have h1 := amp_le hk hqx
  have h2 : 0 ≤ allowance q (Q w x y z) Z := by unfold allowance; positivity
  have h3 : 0 ≤ energy a + energy b := by unfold energy; positivity
  calc
    _ ≤ 156*(amp X K X)^4*allowance q (Q w x y z) Z*(energy a + energy b) *
        (16*M/(X:ℝ)^2) := by gcongr
    _ = _ := by ring

theorem large_total (hd : ∀ q ∈ Icc 1 X, q ∣ M) (hk : 0 < K) (h : uniformMass K)
    (hm : (X:ℝ)^2 ≤ M) (ht : box X w x y z) (ha : 0 < Q w x y z)
    (a b : ZMod M → ℂ) (c : ℕ → ℤ → ℕ → ℂ)
    (hc : ∀ q t i, ‖c q t i‖ ≤ 1)
    (hs : ∀ q t i, c q t i ≠ 0 → valid M X q t i)
    (hz : 0 < Z) (hd0 : 0 ≤ D) (hD : ∀ q ∈ Icc 1 X, (q.divisors.card:ℝ) ≤ D) :
    ‖∑ q ∈ (Icc 1 X).filter (fun q : ℕ => Z^8 ≤ (q:ℝ)),
       sectionSum w x y z a b q (c q) (offsets M X q)‖ ≤
      budget X K a b * (2*D/Z * (((Q w x y z).divisors.card:ℝ)*(1+Real.log X))) := by
  let S := (Icc 1 X).filter (fun q : ℕ => Z^8 ≤ (q:ℝ))
  have hS : S ⊆ Icc 1 X := filter_subset _ _
  refine (norm_sum_le ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (sum_saving ha hz hd0 S hS (fun q hq => hD q (hS hq)))
      (budget_nonneg X K a b)))
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  exact large_one (hS hq) (hd q (hS hq)) hk h hm ht a b (c q) _ (Subset.refl _)
    (hc q) (fun t i hi => (hs q t i hi).2.2.2) hz (mem_filter.mp hq).2

end
end Pos39Arc


namespace Pos39Arc
open Finset Pos39Block Pos15Moment
open Pos15Block (block exp_add rational inverse residual phase0 expand_term residual_term completion Four tensor tensor_sum mass tensor_norm bil bil_expansion)
noncomputable section
variable {M X q : ℕ} [NeZero M] {K D Y : ℝ} {w x y z : ℕ}

def outside (M X q : ℕ) (Y : ℝ) :=
  (offsets M X q).filter fun t => Y ≤ scale X M t

def inside (M X q : ℕ) (Y : ℝ) :=
  (offsets M X q).filter fun t => ¬ Y ≤ scale X M t

def low (X : ℕ) (Y : ℝ) := (Icc 1 X).filter (fun q : ℕ => ¬ Y ≤ (q:ℝ))

theorem tail_one (hqx : q ∈ Icc 1 X) (hd : q ∣ M)
    (hk : 0 < K) (h : uniformMass K) (hm : (X:ℝ)^2 ≤ M) (ht : box X w x y z)
    (a b : ZMod M → ℂ) (c : ℤ → ℕ → ℂ)
    (hc : ∀ t i, ‖c t i‖ ≤ 1) (hs : ∀ t i, c t i ≠ 0 → IsUnit (i:ZMod q))
    (hy : 1 ≤ Y) (hD : (q.divisors.card:ℝ) ≤ D) :
    ‖sectionSum w x y z a b q c (outside M X q Y)‖ ≤
      budget X K a b * (2*D/Y) * (q:ℝ)⁻¹ := by
  obtain ⟨hq,hx⟩ := mem_Icc.mp hqx
  let _ : NeZero q := ⟨by omega⟩
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hq.trans hx
  have hy' : 0 < Y := by linarith
  rw [as_arc,← div_eq_mul_inv,le_div_iff₀ hp]
  have he (t : ℤ) (_ : t ∈ outside M X q Y) (i : ZMod q) (hi : c t i.val ≠ 0) : IsUnit i := by
    simpa only [ZMod.natCast_zmod_val] using hs t _ hi
  refine (small_tail hd hk h hx' (by exact_mod_cast hx) hm ht a b _ _
    (fun t _ i => hc t i.val) he (fun _ h' => in_arc (mem_filter.mp h').1) hy
    (fun _ h' => (mem_filter.mp h').2)).trans ?_
  have h1 := amp_le hk hqx
  have h2 : 0 ≤ D := le_trans (by positivity) hD
  have h3 : 0 ≤ energy a + energy b := by unfold energy; positivity
  calc
    _ ≤ 156*(amp X K X)^4*(2*D)*(energy a + energy b) *
        (16*M/((X:ℝ)^2*Y)) := by gcongr
    _ = _ := by unfold budget; ring

theorem tail_total (hd : ∀ q ∈ Icc 1 X, q ∣ M) (hk : 0 < K) (h : uniformMass K)
    (hm : (X:ℝ)^2 ≤ M) (ht : box X w x y z)
    (a b : ZMod M → ℂ) (c : ℕ → ℤ → ℕ → ℂ)
    (hc : ∀ q t i, ‖c q t i‖ ≤ 1)
    (hs : ∀ q t i, c q t i ≠ 0 → valid M X q t i)
    (hy : 1 ≤ Y) (hd0 : 0 ≤ D) (hD : ∀ q ∈ Icc 1 X, (q.divisors.card:ℝ) ≤ D) :
    ‖∑ q ∈ low X Y, sectionSum w x y z a b q (c q) (outside M X q Y)‖ ≤
      budget X K a b * (2*D/Y) * (1+Real.log X) := by
  have hS : low X Y ⊆ Icc 1 X := filter_subset _ _
  have hh : ∑ q ∈ low X Y, (q:ℝ)⁻¹ ≤ 1+Real.log X := by
    refine (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)).trans ?_
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
      using harmonic_le_one_add_log X
  have hy' : 0 < Y := by linarith
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hh
    (mul_nonneg (budget_nonneg X K a b) (by positivity))))
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  exact tail_one (hS hq) (hd q (hS hq)) hk h hm ht a b (c q)
    (hc q) (fun t i hi => (hs q t i hi).2.2.2) hy (hD q (hS hq))

theorem split_regions (X : ℕ) (Y : ℝ) (w x y z : ℕ) (a b : ZMod M → ℂ)
    (c : ℕ → ℤ → ℕ → ℂ) :
    (∑ q ∈ Icc 1 X, sectionSum w x y z a b q (c q) (offsets M X q)) =
    (∑ q ∈ (Icc 1 X).filter (fun q : ℕ => Y ≤ (q:ℝ)),
        sectionSum w x y z a b q (c q) (offsets M X q)) +
    (∑ q ∈ low X Y, sectionSum w x y z a b q (c q) (outside M X q Y)) +
    (∑ q ∈ low X Y, sectionSum w x y z a b q (c q) (inside M X q Y)) := by
  rw [add_assoc,← sum_add_distrib]
  have he (q : ℕ) :
      sectionSum w x y z a b q (c q) (outside M X q Y) +
      sectionSum w x y z a b q (c q) (inside M X q Y) =
      sectionSum w x y z a b q (c q) (offsets M X q) := by
    unfold sectionSum outside inside
    exact sum_filter_add_sum_filter_not _ _ _
  simp_rw [he]
  unfold low
  exact (sum_filter_add_sum_filter_not _ _ _).symm

end
end Pos39Arc



namespace Pos39Arc
open Finset Pos39Block Pos15Moment Pos39Quad
open Pos15Quad hiding uniform envelope total
open Pos15Block (block exp_add rational inverse residual phase0 expand_term residual_term completion Four tensor tensor_sum mass tensor_norm bil bil_expansion)
noncomputable section
variable {D M q : ℕ} [NeZero D] [NeZero M] [NeZero q]

def band (M D J : ℕ) [NeZero D] : Finset (ZMod M) :=
  ((Icc (-(J:ℤ)) (J:ℤ)) ×ˢ (univ : Finset (ZMod D))).image
    (fun p => emb M p.2 + (p.1:ZMod M))

omit [NeZero M] in
lemma emb_int (hd : D ∣ M) (k : ℤ) : emb M (k:ZMod D) = (k:ZMod M)*↑(M/D) := by
  have h : (D:ℤ) ∣ ((k:ZMod D).val:ℤ)-k := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  obtain ⟨r,hr⟩ := h
  have he : (D:ZMod M) * ↑(M/D) = 0 := by
    rw [← Nat.cast_mul,Nat.mul_div_cancel' hd,ZMod.natCast_self]
  have hc := congrArg (fun a : ℤ => (a:ZMod M)) hr
  simp only [Int.cast_sub,Int.cast_natCast,Int.cast_mul] at hc
  unfold emb
  linear_combination (↑(M/D):ZMod M)*hc + (r:ZMod M)*he

lemma outside_band (hd : D ∣ M) (J : ℕ) (v : ZMod M) (hv : v ∉ band M D J) (k : ℤ) :
    (J:ℝ)*D/M ≤ |angle v * D - k| := by
  let L := M/D
  let t := (v.val:ℤ)-k*L
  have ht : (J:ℤ) < |t| := by
    by_contra! h
    apply hv
    refine mem_image.mpr ⟨(t,(k:ZMod D)),mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp h),mem_univ _⟩,?_⟩
    change emb M (k:ZMod D) + (t:ZMod M) = v
    rw [emb_int hd]
    unfold t
    rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val]
    unfold L
    ring
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have he : (L:ℝ)*D = M := by exact_mod_cast Nat.div_mul_cancel hd
  have h : angle v * D - k = (t:ℝ)*D/M := by
    unfold angle t
    push_cast
    field_simp
    linear_combination (k:ℝ)*he
  rw [h,abs_div,abs_mul,Nat.abs_cast,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast ht.le) (by positivity)) hm.le

omit [NeZero M] in
lemma band_cover (J : ℕ) (F : ZMod M → ℝ) (hf : ∀ v, 0 ≤ F v) :
    ∑ v ∈ band M D J, F v ≤ ∑ t ∈ Icc (-(J:ℤ)) (J:ℤ), ∑ b : ZMod D, F (emb M b+(t:ZMod M)) := by
  unfold band
  rw [← sum_product']
  exact sum_image_le_of_nonneg (fun _ _ => hf _)

omit [NeZero M] in
lemma emb_mul (w : ℕ) (hd : (2*w*q) ∣ M)
    [NeZero (2*w*q)] (i : ZMod q) :
    ∃ b : ZMod (2*w*q), emb M i = emb M b := by
  let D := 2*w*q
  have hq := NeZero.pos q
  have he : D*(M/D) = M := Nat.mul_div_cancel' hd
  have hh : M/q = 2*w*(M/D) := by
    have h : M = 2*w*(M/D)*q := he.symm.trans (by unfold D; ring)
    conv_lhs => lhs; rw [h]
    rw [Nat.mul_div_cancel _ hq]
  refine ⟨↑((i.val:ℤ)*↑(2*w:ℕ)),?_⟩
  rw [emb_int hd]
  unfold emb
  rw [hh,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,mul_assoc]

omit [NeZero M] in
lemma band_pair (hd : D ∣ M) (a b : ZMod M → ℂ) (r : ZMod D) (t s : ℤ) :
    ∑ j : ZMod D, ‖a (emb M r+(t:ZMod M)-(emb M j+(s:ZMod M)))‖ * ‖b (emb M j+(s:ZMod M))‖ ≤
      Real.sqrt (∑ j : ZMod D, ‖a (emb M j+((t-s:ℤ):ZMod M))‖^2) *
      Real.sqrt (∑ j : ZMod D, ‖b (emb M j+(s:ZMod M))‖^2) := by
  have he (j : ZMod D) :
      emb M r+(t:ZMod M)-(emb M j+(s:ZMod M)) = emb M (r-j)+((t-s:ℤ):ZMod M) := by
    have hh := emb_add hd (r-j) j
    rw [sub_add_cancel] at hh
    rw [hh,Int.cast_sub]
    abel
  simp_rw [he]
  have hr := Equiv.sum_comp (Equiv.subLeft r)
    (fun j : ZMod D => ‖a (emb M j+((t-s:ℤ):ZMod M))‖^2)
  rw [← hr]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

end
end Pos39Arc


namespace Pos39Arc
open Finset Pos39Block Pos15Moment Pos39Quad
open Pos15Quad hiding uniform envelope total
open Pos15Block (block exp_add rational inverse residual phase0 expand_term residual_term completion Four tensor tensor_sum mass tensor_norm bil bil_expansion)
noncomputable section
variable {M q : ℕ} [NeZero M] [NeZero q] {X K δ : ℝ} {w x y z : ℕ}

lemma line_point (hd : q ∣ M) (w x y z : ℕ) (i : ZMod q) (hi : IsUnit i)
    (t : ℤ) (v : ZMod M) :
    ‖ck w x y z (emb M i+(t:ZMod M)-v) v‖ * (q:ℝ)^2 ≤
      156 * productMass q w x y z (t/(M:ℝ)) (angle v) := by
  have h := pointwise w x y z (t/(M:ℝ)) (angle v) i 0 (by rwa [add_zero])
  rw [← ck_shift hd] at h
  have he : emb M (0:ZMod q) = 0 := by simp [emb]
  rwa [he,zero_add] at h

lemma line_uniform (hd : q ∣ M) (hk : 0 < K) (h : uniformMass K)
    (hx : 1 ≤ X) (hq : (q:ℝ) ≤ X) (ht : box X w x y z)
    (i : ZMod q) (hi : IsUnit i) (t : ℤ) (hδ : |(t:ℝ)/M| * X*q ≤ 1)
    (v : ZMod M) :
    ‖ck w x y z (emb M i+(t:ZMod M)-v) v‖ * (q:ℝ)^2 ≤ 156 * (amp X K q)^4 := by
  refine (line_point hd w x y z i hi t v).trans (mul_le_mul_of_nonneg_left
    ((product_mass hk h hx hq hδ ht _).trans ?_) (by norm_num))
  exact div_le_self (by positivity) (one_le_pow₀ (scale_one X M t))

lemma mass_single (h : uniformMass K) (hx : 1 ≤ X)
    (hq : (q:ℝ) ≤ X) (hd : |δ| * X*q ≤ 1) (u : ℝ)
    (l n : ℕ) (hl : 1 ≤ l) (hl' : l ≤ 39) (hn : good X n) :
    mass (q:=q) (residual l n δ u) ≤ amp X K q := by
  refine le_trans ?_ (h X q δ u l n hx hq hd hl hl' hn)
  exact le_mul_of_one_le_right (by unfold mass; positivity)
    (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity)))

def farMass (B : ℝ) : Prop :=
  ∀ (N q : ℕ) [NeZero q] (a t D : ℝ),
      1 ≤ N → 0 < D → (∀ k : ℤ, D*q ≤ |t*q-k|) → 4*|a| * N ≤ D →
      (∑ h : ZMod q, ‖S N a (h.val/(q:ℝ)-t)‖) ≤ q*(B/D)

theorem far_mass : ∃ B, 0 < B ∧ farMass B := total_far

lemma line_away {B : ℝ} (hb : 0 < B) (hf : farMass B) (hd : q ∣ M)
    (hk : 0 < K) (h : uniformMass K) (hx : 1 ≤ X) (hq : (q:ℝ) ≤ X) (ht : box X w x y z)
    (i : ZMod q) (hi : IsUnit i) (t : ℤ) (hδ : |(t:ℝ)/M| * X*q ≤ 1)
    (J : ℕ) (hj : 0 < J) (htj : 2*|t| ≤ (J:ℤ))
    [NeZero (2*w*q)] (hm : 2*w*q ∣ M)
    (v : ZMod M) (hv : v ∉ band M (2*w*q) J) :
    ‖ck w x y z (emb M i+(t:ZMod M)-v) v‖ * (q:ℝ)^2 ≤
      156*((q:ℝ)*(B/(2*w*J/M)))*(amp X K q)^3 := by
  obtain ⟨hw,hx',hy,hz⟩ := ht
  have hw' : 0 < w := by have := hw.1; omega
  have hp := NeZero.pos M
  have hsep (k : ℤ) :
      (2*(w:ℝ)*J/M)*q ≤ |(2*(↑(1:ℕ):ℝ)*angle v*w)*q-k| := by
    have h1 := outside_band hm J v hv k
    push_cast at h1 ⊢
    convert h1 using 1
    · ring
    · congr 1; ring
  have ht' : 4*|(↑(1:ℕ):ℝ)*((t:ℝ)/M)| * ((w-1:ℕ):ℝ) ≤ 2*w*J/M := by
    have he : 2*|(t:ℝ)| ≤ J := by exact_mod_cast htj
    have hw'' : ((w-1:ℕ):ℝ) ≤ w := by exact_mod_cast Nat.sub_le w 1
    rw [Nat.cast_one,one_mul,abs_div,Nat.abs_cast]
    field_simp
    linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) w),
      mul_le_mul_of_nonneg_left hw'' (abs_nonneg (t:ℝ))]
  have ha := amp_pos hk hx q
  have h1 : mass (q:=q) (residual 1 w (t/(M:ℝ)) (angle v)) ≤ q*(B/(2*w*J/M)) :=
    hf _ _ _ _ _ (by have := hw.1; omega) (by positivity) hsep ht'
  have h2 := mass_single h hx hq hδ (angle v) 3 x (by decide) (by decide) hx'
  have h3 := mass_single h hx hq hδ (angle v) 13 y (by decide) (by decide) hy
  have h4 := mass_single h hx hq hδ (angle v) 39 z (by decide) (by decide) hz
  refine (line_point hd w x y z i hi t v).trans ?_
  unfold productMass
  have he := mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (by unfold mass; positivity) (by positivity))
    h3 (by unfold mass; positivity) (by positivity)) h4 (by unfold mass; positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 156)).trans_eq (by ring)

end
end Pos39Arc


namespace Pos39Arc
open Finset Pos15Moment Pos39Block
open Pos15Block (block exp_add rational inverse residual phase0 expand_term residual_term completion Four tensor tensor_sum mass tensor_norm bil bil_expansion)
noncomputable section
variable {M q D : ℕ} [NeZero M] [NeZero q] [NeZero D]

def cap (D J : ℕ) [NeZero D] (a : ZMod M → ℂ) (A : ℝ) : Prop :=
  ∀ s : ℤ, |s| ≤ 2*J →
    Real.sqrt (∑ i : ZMod D, ‖a (emb M i+(s:ZMod M))‖^2) ≤ A

lemma pair_everywhere (a b : ZMod M → ℂ) (r : ZMod M) (S : Finset (ZMod M)) :
    ∑ v ∈ S, ‖a (r-v)‖ * ‖b v‖ ≤ energy a + energy b := by
  have hr := Equiv.sum_comp (Equiv.subLeft r) (fun v => ‖a v‖^2)
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => by positivity)).trans ?_
  unfold energy
  rw [← hr,← sum_add_distrib]
  apply sum_le_sum
  intro v _
  change _ ≤ ‖a (r-v)‖^2 + ‖b v‖^2
  nlinarith [sq_nonneg (‖a (r-v)‖ - ‖b v‖)]

lemma pair_near (a b : ZMod M → ℂ) {A B : ℝ} (hd : D ∣ M)
    {J : ℕ} (ha : cap D J a A) (hb : cap D J b B)
    (r : ZMod D) (t : ℤ) (ht : |t| ≤ J) :
    ∑ v ∈ band M D J, ‖a (emb M r+(t:ZMod M)-v)‖ * ‖b v‖ ≤
      (2*(J:ℝ)+1)*(A*B) := by
  refine (band_cover J _ (fun v => by positivity)).trans ?_
  calc
    _ ≤ ∑ _s ∈ Icc (-(J:ℤ)) (J:ℤ), A*B := by
      apply sum_le_sum
      intro s hs
      obtain ⟨hl,hu⟩ := mem_Icc.mp hs
      have ht' := abs_le.mp ht
      have ha' := ha (t-s) (by rw [abs_le]; omega)
      exact (band_pair hd a b r t s).trans
        (mul_le_mul ha' (hb s (by rw [abs_le]; omega)) (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans ha'))
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,Int.card_Icc,
        show ((J:ℤ)+1- -(J:ℤ)).toNat = 2*J+1 by omega]
      push_cast
      rfl

lemma split_sum (F : ZMod M → ℂ) (G : ZMod M → ℝ) (S : Finset (ZMod M))
    (P Q L A B : ℝ) (hL : 0 ≤ L) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (h1 : ∀ v ∈ S, ‖F v‖ * L ≤ P*G v)
    (h2 : ∀ v ∉ S, ‖F v‖ * L ≤ Q*G v)
    (ha : ∑ v ∈ S, G v ≤ A) (hb : ∑ v ∈ Sᶜ, G v ≤ B) :
    ‖∑ v, F v‖ * L ≤ P*A+Q*B := by
  refine (mul_le_mul_of_nonneg_right (norm_sum_le ..) hL).trans ?_
  rw [sum_mul,← sum_add_sum_compl S]
  apply add_le_add
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left ha hp)
    rw [mul_sum]
    exact sum_le_sum h1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hq)
    rw [mul_sum]
    exact sum_le_sum fun v hv => h2 v (mem_compl.mp hv)

def lowCost (q J w M : ℕ) (X K C A B E : ℝ) :=
  156 * (amp X K q)^4 * ((2*(J:ℝ)+1)*(A*B)) +
  156*((q:ℝ)*(C/(2*w*J/M)))*(amp X K q)^3*E

theorem low_line {C K X A B : ℝ} {w x y z : ℕ}
    (hc : 0 < C) (hf : farMass C) (hd : q ∣ M)
    (hk : 0 < K) (h : uniformMass K) (hx : 1 ≤ X) (hq : (q:ℝ) ≤ X) (ht : box X w x y z)
    (i : ZMod q) (hi : IsUnit i) (t : ℤ) (hδ : |(t:ℝ)/M| * X*q ≤ 1)
    (J : ℕ) (hj : 0 < J) (htj : 2*|t| ≤ (J:ℤ))
    [NeZero (2*w*q)] (hm : 2*w*q ∣ M)
    (a b : ZMod M → ℂ) (ha : cap (2*w*q) J a A) (hb : cap (2*w*q) J b B) :
    ‖line w x y z a b (emb M i+(t:ZMod M))‖ * (q:ℝ)^2 ≤
      lowCost q J w M X K C A B (energy a+energy b) := by
  obtain ⟨r,hr⟩ := emb_mul w hm i
  have hv := pair_near a b hm ha hb r t (by omega)
  rw [← hr] at hv
  have hp := amp_pos hk hx q
  unfold line lowCost
  refine split_sum _ _ (band M (2*w*q) J) _ _ _ _ _ (by positivity) (by positivity)
    (by positivity) ?_ ?_ hv (pair_everywhere a b _ _)
  · intro v _
    rw [norm_mul,norm_mul]
    have h1 := line_uniform hd hk h hx hq ht i hi t hδ v
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right h1 (by positivity))
  · intro v hnot
    rw [norm_mul,norm_mul]
    have h1 := line_away hc hf hd hk h hx hq ht i hi t hδ J hj htj hm v hnot
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right h1 (by positivity))

end
end Pos39Arc


namespace Pos39Arc
open Finset Pos39Block Pos15Moment
open Pos15Block (block exp_add rational inverse residual phase0 expand_term residual_term completion Four tensor tensor_sum mass tensor_norm bil bil_expansion)
noncomputable section
variable {M X q w x y z J T : ℕ} [NeZero M] {K C Y A B : ℝ}

def coreCost (X J w M : ℕ) (K C A B E : ℝ) :=
  156 * (amp X K X)^4 * ((2*(J:ℝ)+1)*(A*B)) +
  156*(C/(2*w*J/M))*(amp X K X)^3*E

lemma core_nonneg (X J w M : ℕ) (hk : 0 < K) (hc : 0 < C)
    (ha : 0 ≤ A) (hb : 0 ≤ B) {E : ℝ} (he : 0 ≤ E) (hx : 1 ≤ X) :
    0 ≤ coreCost X J w M K C A B E := by
  let _ : NeZero X := ⟨by omega⟩
  have h := amp_pos hk (show (1:ℝ) ≤ X by exact_mod_cast hx) X
  unfold coreCost
  positivity

lemma comparison (hqx : q ∈ Icc 1 X) (hk : 0 < K) (hc : 0 < C)
    (ha : 0 ≤ A) (hb : 0 ≤ B) {E : ℝ} (he : 0 ≤ E) (J w M : ℕ) :
    lowCost q J w M X K C A B E ≤ q * coreCost X J w M K C A B E := by
  obtain ⟨hq,hx⟩ := mem_Icc.mp hqx
  let _ : NeZero q := ⟨by omega⟩
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hq.trans hx
  have hap := amp_pos hk hx' q
  have ham : amp X K q ≤ amp X K X := by
    unfold amp
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.log_le_log
      (by positivity) (by exact_mod_cast hx))) (by positivity)
  unfold lowCost coreCost
  rw [mul_add (q:ℝ),show 156*((q:ℝ)*(C/(2*w*J/M)))*(amp X K q)^3*E =
      q*(156*(C/(2*w*J/M))*(amp X K q)^3*E) by ring]
  apply add_le_add
  · refine (le_mul_of_one_le_left (by positivity) hq').trans ?_
    gcongr
  · gcongr

lemma inside_size (hx : 1 ≤ X) (T : ℕ) (hy : Y*M ≤ T*(X:ℝ)^2)
    (q : ℕ) (t : ℤ) (ht : t ∈ inside M X q Y) :
    |t| ≤ (T:ℤ) := by
  have h := lt_of_not_ge (mem_filter.mp ht).2
  have hm : (0:ℝ) < M := by exact_mod_cast NeZero.pos M
  have hx' : (0:ℝ) < X := by exact_mod_cast hx
  unfold scale at h
  rw [abs_div,Nat.abs_cast,div_mul_eq_mul_div] at h
  have h1 := (div_lt_iff₀ hm).mp (show |(t:ℝ)| * X^2 / M < Y by linarith)
  have h2 := le_of_mul_le_mul_right (h1.le.trans hy) (sq_pos_of_pos hx')
  exact_mod_cast h2

theorem core_one (hqx : q ∈ Icc 1 X) (hd : q ∣ M) (hk : 0 < K)
    (h : uniformMass K) (hc : 0 < C) (hf : farMass C) (ht : box X w x y z)
    (a b : ZMod M → ℂ) (c : ℤ → ℕ → ℂ)
    (hcut : ∀ t i, ‖c t i‖ ≤ 1) (hs : ∀ t i, c t i ≠ 0 → IsUnit (i:ZMod q))
    (hy : Y*M ≤ T*(X:ℝ)^2) (hj : 0 < J) (hT : 2*T ≤ J)
    [NeZero (2*w*q)] (hm : 2*w*q ∣ M)
    (ha : cap (2*w*q) J a A) (hb : cap (2*w*q) J b B)
    (ha' : 0 ≤ A) (hb' : 0 ≤ B) :
    ‖sectionSum w x y z a b q c (inside M X q Y)‖ ≤
      (2*(T:ℝ)+1)*coreCost X J w M K C A B (energy a + energy b) := by
  obtain ⟨hq,hx⟩ := mem_Icc.mp hqx
  let _ : NeZero q := ⟨by omega⟩
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hq.trans hx
  let L := coreCost X J w M K C A B (energy a + energy b)
  have he : 0 ≤ energy a + energy b := by unfold energy; positivity
  have hL : 0 ≤ L := core_nonneg _ _ _ _ hk hc ha' hb' he (hq.trans hx)
  have hsub : inside M X q Y ⊆ Icc (-(T:ℤ)) (T:ℤ) :=
    fun t ht => mem_Icc.mpr (abs_le.mp (inside_size (hq.trans hx) T hy q t ht))
  rw [as_arc]
  unfold arc
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _t ∈ inside M X q Y, L := by
      apply sum_le_sum
      intro t ht'
      have hδ := in_arc (mem_filter.mp ht').1
      have hts := inside_size (hq.trans hx) T hy q t ht'
      refine (norm_sum_le ..).trans ?_
      calc
        _ ≤ ∑ _i : ZMod q, L/q := by
          apply sum_le_sum
          intro i _
          by_cases hz' : c t i.val = 0
          · simp only [hz',zero_mul,norm_zero]
            positivity
          have hi : IsUnit i := by simpa using hs t _ hz'
          rw [norm_mul]
          refine (mul_le_of_le_one_left (norm_nonneg _) (hcut _ _)).trans ?_
          have hl := low_line hc hf hd hk h hx' (by exact_mod_cast hx) ht i hi t hδ
            J hj (by omega) hm a b ha hb
          have hle := hl.trans (comparison hqx hk hc ha' hb' he J w M)
          rw [le_div_iff₀ hp]
          apply le_of_mul_le_mul_right _ hp
          rw [mul_assoc,← sq,mul_comm L]
          exact hle
        _ = L := by rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne']
    _ ≤ ∑ _t ∈ Icc (-(T:ℤ)) (T:ℤ), L :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hL)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,Int.card_Icc,show ((T:ℤ)+1- -(T:ℤ)).toNat = 2*T+1 by omega]
      push_cast
      rfl

def caps (w X J : ℕ) (Y : ℝ) (a : ZMod M → ℂ) (A : ℝ) :=
  ∀ q ∈ low X Y, ∀ [NeZero (2*w*q)], cap (2*w*q) J a A

lemma low_card (X : ℕ) {Y : ℝ} (hy : 0 ≤ Y) : ((low X Y).card : ℝ) ≤ Y := by
  have hs : low X Y ⊆ Icc 1 ⌊Y⌋₊ := by
    intro q hq
    obtain ⟨h1,h2⟩ := mem_filter.mp hq
    exact mem_Icc.mpr ⟨(mem_Icc.mp h1).1,Nat.le_floor (lt_of_not_ge h2).le⟩
  have hh : (low X Y).card ≤ ⌊Y⌋₊ := by simpa [Nat.card_Icc] using card_le_card hs
  exact (Nat.cast_le.mpr hh).trans (Nat.floor_le hy)

theorem core_total (hx : 1 ≤ X) (hd : ∀ q ∈ Icc 1 X, q ∣ M)
    (hk : 0 < K) (h : uniformMass K) (hc : 0 < C) (hf : farMass C)
    (ht : box X w x y z) (a b : ZMod M → ℂ) (c : ℕ → ℤ → ℕ → ℂ)
    (hcut : ∀ q t i, ‖c q t i‖ ≤ 1)
    (hs : ∀ q t i, c q t i ≠ 0 → valid M X q t i)
    (hy0 : 0 ≤ Y) (hy : Y*M ≤ T*(X:ℝ)^2) (hj : 0 < J) (hT : 2*T ≤ J)
    (hm : ∀ q ∈ low X Y, 2*w*q ∣ M)
    (ha : caps w X J Y a A) (hb : caps w X J Y b B)
    (ha' : 0 ≤ A) (hb' : 0 ≤ B) :
    ‖∑ q ∈ low X Y, sectionSum w x y z a b q (c q) (inside M X q Y)‖ ≤
      Y*((2*(T:ℝ)+1)*coreCost X J w M K C A B (energy a + energy b)) := by
  let L := (2*(T:ℝ)+1)*coreCost X J w M K C A B (energy a + energy b)
  have he : 0 ≤ energy a + energy b := by unfold energy; positivity
  have hL : 0 ≤ L := mul_nonneg (by positivity) (core_nonneg _ _ _ _ hk hc ha' hb' he hx)
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _q ∈ low X Y, L := by
      apply sum_le_sum
      intro q hq
      have hqx := (mem_filter.mp hq).1
      have hq' := (mem_Icc.mp hqx).1
      have hw := ht.1.1
      let _ : NeZero (2*w*q) := ⟨by positivity⟩
      exact core_one hqx (hd q hqx) hk h hc hf ht a b (c q) (hcut q)
        (fun t i hi => (hs q t i hi).2.2.2) hy hj hT (hm q hq)
        (ha q hq) (hb q hq) ha' hb'
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (low_card X hy0) hL

end
end Pos39Arc



namespace Pos39Arc
open Finset Pos39Block Pos15Moment
open Pos15Block (block exp_add rational inverse residual phase0 expand_term residual_term completion Four tensor tensor_sum mass tensor_norm bil bil_expansion)
noncomputable section
variable {M X w x y z J T : ℕ} [NeZero M] {K C Z D A B : ℝ}

def corr (w x y z : ℕ) (a b : ZMod M → ℂ) :=
  ∑ i : ZMod M, ∑ j : ZMod M, a i * ck w x y z i j * b j

lemma corr_line (w x y z : ℕ) (a b : ZMod M → ℂ) :
    corr w x y z a b = ∑ v, line w x y z a b v := by
  unfold corr line
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  exact (Equiv.sum_comp (Equiv.subRight j) (fun i => a i * ck w x y z i j * b j)).symm

def errorBound (X J T w x y z : ℕ) (K C Z D A B : ℝ) (a b : ZMod M → ℂ) :=
  budget X K a b * (2*D/Z * (((Q w x y z).divisors.card:ℝ)*(1+Real.log X))) +
  budget X K a b * (2*D/Z^8) * (1+Real.log X) +
  Z^8*((2*(T:ℝ)+1)*coreCost X J w M K C A B (energy a + energy b))

theorem combined (hx : 1 ≤ X) (hd : ∀ q ∈ Icc 1 X, q ∣ M) (hm : (X:ℝ)^2 ≤ M)
    (hk : 0 < K) (h : uniformMass K) (hc : 0 < C) (hf : farMass C)
    (ht : box X w x y z) (a b : ZMod M → ℂ)
    (hz : 1 ≤ Z) (hy : Z^8*M ≤ T*(X:ℝ)^2) (hj : 0 < J) (hT : 2*T ≤ J)
    (hD : 0 ≤ D) (hτ : ∀ q ∈ Icc 1 X, (q.divisors.card:ℝ) ≤ D)
    (hdiv : ∀ q ∈ low X (Z^8), 2*w*q ∣ M)
    (ha : caps w X J (Z^8) a A) (hb : caps w X J (Z^8) b B)
    (ha' : 0 ≤ A) (hb' : 0 ≤ B) :
    ‖corr w x y z a b‖ ≤ errorBound X J T w x y z K C Z D A B a b := by
  obtain ⟨c,hcut,hs,he⟩ := dissection hx hd
  have hz' : 0 < Z := by linarith
  have hy' : 1 ≤ Z^8 := one_le_pow₀ hz
  have hQ : 0 < Q w x y z := by
    have hw := ht.1.1
    unfold Q
    positivity
  rw [corr_line,he]
  change ‖∑ q ∈ Icc 1 X, sectionSum w x y z a b q (c q) (offsets M X q)‖ ≤ _
  rw [split_regions X (Z^8)]
  exact (norm_add_le ..).trans (add_le_add
    ((norm_add_le ..).trans (add_le_add (large_total hd hk h hm ht hQ a b c hcut hs hz' hD hτ)
      (tail_total hd hk h hm ht a b c hcut hs hy' hD hτ)))
    (core_total hx hd hk h hc hf ht a b c hcut hs (by positivity) hy hj hT hdiv ha hb ha' hb'))

end
end Pos39Arc
