import Conjectures.Goldbach.AlgwPosconeQuatOneFifteenIsotropicOrthantConjecture.GridNorms
import Conjectures.Goldbach.AlgwPosconeQuatThreeThirteenIsotropicOrthantConjecture.Arcs

-- SPDX-License-Identifier: Apache-2.0
-- Adapted for coefficients (1,3,13,39) from the Goldbach community proof
-- AlgwPosconeQuatOneFifteenIsotropicOrthantConjecture by lishuchen0625-cyber
-- (goldbach-proofs, ee91412df). The original attribution also applies below.

namespace Pos39Arc
open Finset Pos39Gauss Pos39Block Pos15Model Pos15Moment
open Pos15Block (block exp_add rational inverse residual phase0 expand_term residual_term completion Four tensor tensor_sum mass tensor_norm bil bil_expansion)
open Pos15Gauss hiding amp amp_bound form four four_eval complete_bound
noncomputable section
variable {D M n : ℕ} [NeZero D] [NeZero M]

def spec (n : ℕ) (f : ℕ → ℂ) (v : ZMod M) := transform f n (E (-v))

lemma spec_eq (n : ℕ) (f : ℕ → ℂ) (v : ZMod M) :
    spec n f v = ∑ m ∈ Icc 1 n, f m * E (v * (-(m:ZMod M))) := by
  unfold spec transform
  apply sum_congr rfl
  intro m _
  have he : E (v * (-(m:ZMod M))) = E (-v)^m := by
    rw [show v * (-(m:ZMod M)) = m • (-v) by rw [nsmul_eq_mul]; ring]
    exact AddChar.map_nsmul_eq_pow _ _ _
  rw [he]

theorem parseval (hn : n < M) (f : ℕ → ℂ) :
    energy (spec (M:=M) n f) = (M:ℝ) * ∑ m ∈ Icc 1 n, ‖f m‖^2 := by
  let I := Icc 1 n
  let g : I → ZMod M := fun m => -(m.val:ZMod M)
  have hg : Function.Injective g := by
    intro a b h
    have he := congrArg ZMod.val (neg_injective h)
    rw [ZMod.val_natCast_of_lt ((mem_Icc.mp a.property).2.trans_lt hn),
        ZMod.val_natCast_of_lt ((mem_Icc.mp b.property).2.trans_lt hn)] at he
    exact Subtype.ext he
  have h := Pos15Add.isometry g hg (fun m => f m.val)
  unfold Pos15Moment.energy
  simp_rw [spec_eq]
  have he (u : ℕ → ℂ) : ∑ i : I, u i.val = ∑ i ∈ I, u i := by
    exact sum_subtype I (fun _ => Iff.rfl) u |>.symm
  have hr (u : ℕ → ℝ) : ∑ i : I, u i.val = ∑ i ∈ I, u i := by
    exact sum_subtype I (fun _ => Iff.rfl) u |>.symm
  have hv (v : ZMod M) :
      (∑ i : I, f i.val * Pos15Add.wave (v * g i)) =
      ∑ i ∈ I, f i * E (v * (-(i:ZMod M))) :=
    he (fun i => f i * E (v * (-(i:ZMod M))))
  simp_rw [hv,hr (fun i => ‖f i‖^2)] at h
  exact h

lemma unit_emb (hd : D ∣ M) (i : ZMod D) :
    E (emb M i) = root D i.val := by
  have hh := rational M ((i.val:ℤ)*↑(M/D:ℕ))
  rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, angle_emb hd,
      Int.cast_mul,Int.cast_natCast,Int.cast_natCast] at hh
  rw [emb,← hh,Pos15Quad.exp1,root]
  push_cast
  congr 1
  ring

lemma root_grid (hd : D ∣ M) (f : ℕ → ℂ) (s : ℤ) :
    ∑ j : ZMod D, ‖spec n f (emb M j+(s:ZMod M))‖^2 =
    ∑ b ∈ range D, ‖transform f n (E (-(s:ZMod M))*root D b)‖^2 := by
  rw [← Equiv.sum_comp (Equiv.neg (ZMod D))
    (fun j => ‖spec n f (emb M j+(s:ZMod M))‖^2)]
  refine sum_bij' (fun i _ => i.val) (fun i _ => (i:ZMod D)) ?_ ?_ ?_ ?_ ?_
  · intro i _
    exact mem_range.mpr i.val_lt
  · intro _
    exact fun _ => mem_univ _
  · intro i _
    exact ZMod.natCast_zmod_val i
  · intro i hi
    exact ZMod.val_natCast_of_lt (mem_range.mp hi)
  intro i _
  have ha := emb_add hd (-i) i
  rw [neg_add_cancel,show emb M (0:ZMod D) = 0 by simp [emb]] at ha
  have he : -(emb M (-i)+(s:ZMod M)) = -(s:ZMod M)+emb M i := by
    rw [eq_neg_of_add_eq_zero_left ha.symm]
    abel
  change ‖spec n f (emb M (-i)+(s:ZMod M))‖^2 = _
  rw [spec,he,show E (-(s:ZMod M)+emb M i) = E (-(s:ZMod M))*E (emb M i) from
    ZMod.stdAddChar.map_add_eq_mul _ _,unit_emb hd]

lemma offset_norm (s : ℤ) (M : ℕ) [NeZero M] :
    ‖E (-(s:ZMod M)) - 1‖ ≤ 2*Real.pi*|(s:ℝ)/M| := by
  rw [← Int.cast_neg,← rational,Pos15Quad.exp1]
  let x : ℝ := 2*Real.pi*((-s:ℤ):ℝ)/M
  rw [show 2*Real.pi*Complex.I*↑(((-s:ℤ):ℝ)/M) = Complex.I*(x:ℂ) by
    unfold x; push_cast; ring]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  rw [Real.norm_eq_abs]
  unfold x
  rw [mul_div_assoc,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2*Real.pi),Int.cast_neg,
    neg_div,abs_neg]

end
end Pos39Arc


namespace Pos39Arc
open Finset Pos15Model Pos15Prime Pos39Gauss SpBWA.FrontierTwist
open Pos15Gauss hiding amp amp_bound form four four_eval complete_bound
noncomputable section
variable {M d R n J : ℕ} [NeZero M] [NeZero d] {U F V L : ℝ}

def modelMajor (R n : ℕ) (F V L : ℝ) :=
  2*F*(L*F*(R:ℝ)^2)^2 + 2*(n:ℝ)^2*(V^2/R)

def diffMajor (R n : ℕ) (U F V L : ℝ) :=
  2*(2*F*((Real.log U / Real.log 2 * Real.log n)^2 +
    (L*((4+98*primTwistedConst)*Real.sqrt n*Real.log U ^ 2))^2)) +
    2*modelMajor R n F V L

def fullMajor (R n : ℕ) (U F V L : ℝ) :=
  2*diffMajor R n U F V L +
  2*(2*modelMajor R n F V L + 2*(2*(n:ℝ)^2*V^2))

omit [NeZero d] in
lemma model_major (hd : (d:ℝ) ≤ F) (hv : (d.divisors.card:ℝ) ≤ V)
    {z : ℂ} (hl : loss n z ≤ L) (R : ℕ) :
    bound d R n z ≤ modelMajor R n F V L := by
  have hf : 0 ≤ F := (Nat.cast_nonneg d).trans hd
  have hl0 : 0 ≤ loss n z := by unfold loss; positivity
  have hL := hl0.trans hl
  unfold bound modelMajor
  gcongr

lemma diff_major (hd : (d:ℝ) ≤ F) (hv : (d.divisors.card:ℝ) ≤ V)
    (hu : (d:ℝ) ≤ U) (hn : 1 ≤ n)
    {z : ℂ} (hl : loss n z ≤ L) (R : ℕ) :
    gridCost U d R n z ≤ diffMajor R n U F V L := by
  have hf : 0 ≤ F := (Nat.cast_nonneg d).trans hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  have h1 := Real.log_nonneg hd1
  have h2 := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have h3 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hp := primTwistedConst_pos
  have hl0 : 0 ≤ loss n z := by unfold loss; positivity
  have hbad : 0 ≤ bad d n := by unfold bad; positivity
  have hle : bad d n ≤ Real.log U / Real.log 2 * Real.log n := by
    unfold bad
    gcongr
  have herr : 0 ≤ err U n z := by unfold err; positivity
  have he : err U n z ≤ L*((4+98*primTwistedConst)*Real.sqrt n*Real.log U ^ 2) :=
    mul_le_mul_of_nonneg_right hl (by positivity)
  unfold gridCost diffMajor
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (model_major hd hv hl R) (by norm_num))
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num))
      (add_le_add (pow_le_pow_left₀ hbad hle _) (pow_le_pow_left₀ herr he _))
      (by positivity) (by positivity)) (by norm_num)

lemma loss_offset (hl : 1 + n*(2*Real.pi*(2*J/M)) ≤ L)
    {s : ℤ} (hs : |s| ≤ 2*J) : loss n (E (-(s:ZMod M))) ≤ L := by
  have h : |(s:ℝ)/M| ≤ 2*J/M := by
    rw [abs_div,Nat.abs_cast]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hs) (by positivity)
  unfold loss
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((offset_norm s M).trans (mul_le_mul_of_nonneg_left h (by positivity))) (by positivity))) hl

theorem cap_three (hdiv : d ∣ M) (hd : (d:ℝ) ≤ F) (hv : (d.divisors.card:ℝ) ≤ V)
    (hU : 16 ≤ U) (hu : (d:ℝ) ≤ U) (hn : 1 ≤ n) (hN : (n:ℝ) ≤ U)
    (hr : 1 ≤ R) (hl : 1 + n*(2*Real.pi*(2*J/M)) ≤ L) :
    cap d J (spec (M:=M) n (diff R)) (Real.sqrt (diffMajor R n U F V L)) ∧
    cap d J (spec (M:=M) n primeWeight) (Real.sqrt (fullMajor R n U F V L)) ∧
    cap d J (spec (M:=M) n (weight R)) (Real.sqrt (fullMajor R n U F V L)) := by
  have hf : 0 ≤ F := (Nat.cast_nonneg d).trans hd
  have hm : 0 ≤ modelMajor R n F V L := by unfold modelMajor; positivity
  have ht : 0 ≤ diffMajor R n U F V L := by unfold diffMajor; positivity
  have hb (s : ℤ) (hs : |s| ≤ 2*J) :
      2*bound d R n (E (-(s:ZMod M))) + 2*(2*(n:ℝ)^2*(d.divisors.card:ℝ)^2) ≤
      2*modelMajor R n F V L + 2*(2*(n:ℝ)^2*V^2) := by
    have hh := model_major hd hv (loss_offset hl hs) R
    gcongr
  refine ⟨?_,?_,?_⟩
  · intro s hs
    rw [root_grid hdiv]
    exact Real.sqrt_le_sqrt ((fixed hU hu hn hN hr _ (unitE _)).trans
      (diff_major hd hv hu hn (loss_offset hl hs) R))
  · intro s hs
    rw [root_grid hdiv]
    apply Real.sqrt_le_sqrt
    exact (prime_grid hU hu hn hN hr _ (unitE _)).trans (add_le_add
      (mul_le_mul_of_nonneg_left (diff_major hd hv hu hn (loss_offset hl hs) R) (by norm_num))
      (mul_le_mul_of_nonneg_left (hb s hs) (by norm_num)))
  · intro s hs
    rw [root_grid hdiv]
    apply Real.sqrt_le_sqrt
    refine (weight_grid hn hr _ (unitE _)).trans ((hb s hs).trans ?_)
    unfold fullMajor
    linarith [show 0 ≤ 2*modelMajor R n F V L + 2*(2*(n:ℝ)^2*V^2) by positivity]

theorem all_caps {w X : ℕ} {Y : ℝ}
    (hdiv : ∀ q ∈ low X Y, 2*w*q ∣ M) (hF : 2*(w:ℝ)*Y ≤ F)
    (hv : ∀ q ∈ low X Y, ((2*w*q).divisors.card:ℝ) ≤ V)
    (hU : 16 ≤ U) (hu : F ≤ U) (hn : 1 ≤ n) (hN : (n:ℝ) ≤ U)
    (hr : 1 ≤ R) (hl : 1 + n*(2*Real.pi*(2*J/M)) ≤ L) :
    caps w X J Y (spec (M:=M) n (diff R)) (Real.sqrt (diffMajor R n U F V L)) ∧
    caps w X J Y (spec (M:=M) n primeWeight) (Real.sqrt (fullMajor R n U F V L)) ∧
    caps w X J Y (spec (M:=M) n (weight R)) (Real.sqrt (fullMajor R n U F V L)) := by
  have hd (q : ℕ) (hq : q ∈ low X Y) : ((2*w*q:ℕ):ℝ) ≤ F := by
    push_cast
    exact (mul_le_mul_of_nonneg_left (lt_of_not_ge (mem_filter.mp hq).2).le (by positivity)).trans hF
  refine ⟨?_,?_,?_⟩
  · intro q hq _
    exact (cap_three (hdiv q hq) (hd q hq) (hv q hq) hU ((hd q hq).trans hu)
      hn hN hr hl).1
  · intro q hq _
    exact (cap_three (hdiv q hq) (hd q hq) (hv q hq) hU ((hd q hq).trans hu)
      hn hN hr hl).2.1
  · intro q hq _
    exact (cap_three (hdiv q hq) (hd q hq) (hv q hq) hU ((hd q hq).trans hu)
      hn hN hr hl).2.2

end
end Pos39Arc



namespace Pos39Arc
open Finset Pos39Block Pos15Moment
open Pos15Block (block exp_add rational inverse residual phase0 expand_term residual_term completion Four tensor tensor_sum mass tensor_norm bil bil_expansion)
open Pos15Model hiding energy
noncomputable section

variable {M X n R w x y z J T : ℕ} [NeZero M] {K C Z D F V U L : ℝ}

lemma spec_diff (n R : ℕ) :
    spec (M:=M) n (diff R) = spec n primeWeight - spec n (weight R) := by
  funext v
  simp only [Pi.sub_apply,spec,transform,diff,sub_mul,sum_sub_distrib]

lemma corr_sub (a b : ZMod M → ℂ) (w x y z : ℕ) :
    corr w x y z a a - corr w x y z b b =
      corr w x y z (a-b) a + corr w x y z b (a-b) := by
  simp only [corr,← sum_sub_distrib,← sum_add_distrib,Pi.sub_apply]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

def globalSize (M n R : ℕ) :=
  (M:ℝ)*(n * Real.log n ^ 2 + (Real.exp 1 * (1+Real.log R) * n + (R:ℝ)^4))

lemma energy_pair (hn : 1 ≤ n) (hr : 1 ≤ R) (hm : n < M) :
    energy (spec (M:=M) n primeWeight) + energy (spec (M:=M) n (weight R)) ≤ globalSize M n R := by
  rw [parseval hm,parseval hm,← mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add (prime_energy n) (Pos15Model.energy hr hn))
    (by positivity)

lemma energy_diff (n R : ℕ) :
    energy (spec (M:=M) n (diff R)) ≤
    2*(energy (spec (M:=M) n primeWeight) + energy (spec (M:=M) n (weight R))) := by
  rw [spec_diff]
  unfold energy
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  rw [Pi.sub_apply,mul_add]
  simpa using sq_split (spec n primeWeight i) 0 (spec n (weight R) i)

def price (M X J T w x y z : ℕ) (K C Z D A B E : ℝ) :=
  let P := 156*(amp X K X)^4*E * (16*M/(X:ℝ)^2)
  P * (2*D/Z * (((Q w x y z).divisors.card:ℝ)*(1+Real.log X))) +
  P * (2*D/Z^8) * (1+Real.log X) +
  Z^8*((2*(T:ℝ)+1)*coreCost X J w M K C A B E)

lemma price_le (hx : 1 ≤ X) (hk : 0 < K) (hc : 0 < C) (hz : 1 ≤ Z) (hd : 0 ≤ D)
    (a b : ZMod M → ℂ) (J T w x y z : ℕ) (A B E : ℝ)
    (h : energy a + energy b ≤ E) :
    errorBound X J T w x y z K C Z D A B a b ≤ price M X J T w x y z K C Z D A B E := by
  let _ : NeZero X := ⟨by omega⟩
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hl := Real.log_nonneg hx'
  have hp := amp_pos hk hx' X
  have hz' : 0 < Z := by linarith
  simp only [errorBound,price,budget,coreCost]
  gcongr

def compareCost (M X n R J T w x y z : ℕ) (K C Z D U F V L : ℝ) :=
  2*price M X J T w x y z K C Z D
    (Real.sqrt (diffMajor R n U F V L)) (Real.sqrt (fullMajor R n U F V L))
    (3*globalSize M n R)

theorem compare_spectra (hx : 1 ≤ X) (hd : ∀ q ∈ Icc 1 X, q ∣ M) (hm : (X:ℝ)^2 ≤ M)
    (hk : 0 < K) (h : uniformMass K) (hc : 0 < C) (hf : farMass C)
    (ht : box X w x y z) (hz : 1 ≤ Z) (hy : Z^8*M ≤ T*(X:ℝ)^2) (hj : 0 < J) (hT : 2*T ≤ J)
    (hD : 0 ≤ D) (hτ : ∀ q ∈ Icc 1 X, (q.divisors.card:ℝ) ≤ D)
    (hdiv : ∀ q ∈ low X (Z^8), 2*w*q ∣ M) (hF : 2*(w:ℝ)*Z^8 ≤ F)
    (hv : ∀ q ∈ low X (Z^8), ((2*w*q).divisors.card:ℝ) ≤ V)
    (hU : 16 ≤ U) (hu : F ≤ U) (hn : 1 ≤ n) (hN : (n:ℝ) ≤ U) (hnm : n < M)
    (hr : 1 ≤ R) (hl : 1 + n*(2*Real.pi*(2*J/M)) ≤ L) :
    ‖corr w x y z (spec (M:=M) n primeWeight) (spec n primeWeight) -
       corr w x y z (spec (M:=M) n (weight R)) (spec n (weight R))‖ ≤
      compareCost M X n R J T w x y z K C Z D U F V L := by
  let p := spec (M:=M) n primeWeight
  let b := spec (M:=M) n (weight R)
  let d := spec (M:=M) n (diff R)
  let A := Real.sqrt (diffMajor R n U F V L)
  let B := Real.sqrt (fullMajor R n U F V L)
  let E := 3*globalSize M n R
  have e1 : energy p + energy b ≤ globalSize M n R := energy_pair hn hr hnm
  have e2 : energy d ≤ 2*(energy p+energy b) := energy_diff n R
  have ep : 0 ≤ energy p := by unfold energy; positivity
  have eb : 0 ≤ energy b := by unfold energy; positivity
  have edp : energy d + energy p ≤ E := by unfold E; linarith
  have ebd : energy b + energy d ≤ E := by unfold E; linarith
  obtain ⟨ca,cp,cb⟩ := all_caps hdiv hF hv hU hu hn hN hr hl
  have h1 := combined hx hd hm hk h hc hf ht d p hz hy hj hT hD hτ hdiv ca cp
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h2 := combined hx hd hm hk h hc hf ht b d hz hy hj hT hD hτ hdiv cb ca
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [corr_sub,← spec_diff,compareCost,two_mul]
  refine (norm_add_le ..).trans (add_le_add
    (h1.trans (price_le hx hk hc hz hD d p J T w x y z A B E edp))
    (h2.trans ((price_le hx hk hc hz hD b d J T w x y z B A E ebd).trans_eq ?_)))
  change price M X J T w x y z K C Z D B A E = price M X J T w x y z K C Z D A B E
  simp only [price,coreCost,mul_comm B A]

end
end Pos39Arc


namespace Pos39Count
open Finset Pos39Block Pos39Gauss Pos39Arc Pos15Model
open Pos15Block (block exp_add rational inverse residual phase0 expand_term residual_term completion Four tensor tensor_sum mass tensor_norm bil bil_expansion)
open Pos15Gauss hiding amp amp_bound form four four_eval complete_bound
noncomputable section

abbrev V := ℕ × ℕ × ℕ × ℕ
def cells (w x y z : ℕ) : Finset V :=
  Icc 1 (w-1) ×ˢ Icc 1 (x-1) ×ˢ Icc 1 (y-1) ×ˢ Icc 1 (z-1)
def value (v : V) := Q v.1 v.2.1 v.2.2.1 v.2.2.2
def rest (w x y z : ℕ) (v : V) : V :=
  (w-v.1,x-v.2.1,y-v.2.2.1,z-v.2.2.2)

def count (w x y z : ℕ) (f g : ℕ → ℂ) :=
  ∑ v ∈ cells w x y z, f (value v) * g (value (rest w x y z v))

variable {M n w x y z : ℕ} [NeZero M]

lemma rest_mem {v : V} (hv : v ∈ cells w x y z) : rest w x y z v ∈ cells w x y z := by
  simp only [cells,rest,mem_product,mem_Icc] at *
  omega

lemma in_range {v : V} (hv : v ∈ cells w x y z) :
    3 ≤ value v ∧ value v ≤ Q w x y z := by
  simp only [cells,mem_product,mem_Icc] at hv
  obtain ⟨⟨ha,h1⟩,⟨hb,h2⟩,⟨hc,h3⟩,⟨hd,h4⟩⟩ := hv
  unfold value Q
  constructor
  · have hl := Nat.pow_le_pow_left hc 2
    norm_num at hl
    omega
  · gcongr <;> omega

lemma invert (hn : n < M) (f : ℕ → ℂ) (m : ℕ) (hm : m ∈ Icc 1 n) :
    ∑ i : ZMod M, spec n f i * E (i*(m:ZMod M)) = f m * (M:ℂ) := by
  simp only [spec_eq,sum_mul,mul_assoc,E,← AddChar.map_add_eq_mul]
  rw [sum_comm]
  have he (i : ZMod M) (k : ℕ) :
      i*(-(k:ZMod M))+i*(m:ZMod M)=i*((m:ZMod M)-(k:ZMod M)) := by ring
  simp_rw [he,← mul_sum,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar M)]
  rw [sum_eq_single_of_mem m hm]
  · simp [ZMod.card]
  · intro k hk hne
    have he : (m:ZMod M) ≠ k := by
      intro e
      have hv := congrArg ZMod.val e
      rw [ZMod.val_natCast_of_lt ((mem_Icc.mp hm).2.trans_lt hn),
        ZMod.val_natCast_of_lt ((mem_Icc.mp hk).2.trans_lt hn)] at hv
      exact hne hv.symm
    simp [sub_ne_zero.mpr he]

def single (l t : ℕ) (i j : ZMod M) (m : ℕ) :=
  E ((l:ZMod M)*(i*(m:ZMod M)^2+j*((t:ZMod M)-(m:ZMod M))^2))

lemma split_coordinate (i j : ZMod M) (v : V) (hv : v ∈ cells w x y z) :
    single 1 w i j v.1 * single 3 x i j v.2.1 *
    single 13 y i j v.2.2.1 * single 39 z i j v.2.2.2 =
    E (i*(value v:ZMod M))*E (j*(value (rest w x y z v):ZMod M)) := by
  simp only [cells,mem_product,mem_Icc] at hv
  simp only [single,E,← AddChar.map_add_eq_mul]
  congr 1
  unfold value Q rest
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,
    Nat.cast_sub (show v.1 ≤ w by omega),Nat.cast_sub (show v.2.1 ≤ x by omega),
    Nat.cast_sub (show v.2.2.1 ≤ y by omega),Nat.cast_sub (show v.2.2.2 ≤ z by omega)]
  ring

lemma ck_expand (w x y z : ℕ) (i j : ZMod M) :
    ck w x y z i j = ∑ v ∈ cells w x y z,
      E (i*(value v:ZMod M))*E (j*(value (rest w x y z v):ZMod M)) := by
  refine Eq.trans ?_ (sum_congr rfl (fun v hv => split_coordinate i j v hv))
  simp only [ck,cb,cells,single,sum_product,← mul_sum,← sum_mul]

theorem exact_corr (hn : n < M) (ht : Q w x y z ≤ n) (f g : ℕ → ℂ) :
    corr w x y z (spec (M:=M) n f) (spec n g) =
      count w x y z f g * (M:ℂ)^2 := by
  simp only [Pos39Arc.corr,ck_expand,count,mul_sum,sum_mul]
  simp_rw [sum_comm (s:=(univ:Finset (ZMod M))) (t:=cells w x y z)]
  apply sum_congr rfl
  intro v hv
  have h1 := in_range hv
  have h2 := in_range (rest_mem hv)
  have e1 := invert hn f (value v) (mem_Icc.mpr ⟨by omega,h1.2.trans ht⟩)
  have e2 := invert hn g (value (rest w x y z v)) (mem_Icc.mpr ⟨by omega,h2.2.trans ht⟩)
  have hh := congrArg₂ (fun r s : ℂ => r*s) e1 e2
  rw [sum_mul_sum] at hh
  refine Eq.trans ?_ (hh.trans (by ring))
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

lemma prime_mem (m : ℕ) (hm : primeWeight m ≠ 0) : m.Prime := by
  by_contra h
  exact hm (by simp [primeWeight,SpBWA.w,h])

theorem extract (h : count w x y z primeWeight primeWeight ≠ 0) :
    ∃ v ∈ cells w x y z, 3 ≤ value v ∧ (value v).Prime ∧
      3 ≤ value (rest w x y z v) ∧ (value (rest w x y z v)).Prime := by
  obtain ⟨v,hv,hp⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨v,hv,(in_range hv).1,prime_mem _ (left_ne_zero_of_mul hp),
    (in_range (rest_mem hv)).1,prime_mem _ (right_ne_zero_of_mul hp)⟩

theorem criterion (hn : n < M) (ht : Q w x y z ≤ n) (R : ℕ) (E : ℝ)
    (he : ‖Pos39Arc.corr w x y z (spec (M:=M) n primeWeight) (spec n primeWeight) -
       Pos39Arc.corr w x y z (spec (M:=M) n (weight R)) (spec n (weight R))‖ ≤ E)
    (hl : E < ‖count w x y z (weight R) (weight R)‖ * (M:ℝ)^2) :
    count w x y z primeWeight primeWeight ≠ 0 := by
  intro hz
  rw [exact_corr hn ht,exact_corr hn ht,hz,zero_mul,zero_sub,norm_neg,norm_mul,norm_pow,
    Complex.norm_natCast] at he
  exact (not_lt.mpr he) hl

end
end Pos39Count




/- SPDX-License-Identifier: Apache-2.0
   Uses GoldbachDensity.squarefree_ramanujan_sum and the support
   reindexing method in GrhGoldbachExceptionDensity.lean. -/
namespace Pos39Ram
open Finset Pos15Model Pos15Center GoldbachDensity ArithmeticFunction
noncomputable section

def primes (R : ℕ) := (range (R+1)).filter Nat.Prime
def modulus (S : Finset ℕ) := ∏ p ∈ S, p
def sets (R : ℕ) := (primes R).powerset.filter (fun S => modulus S ≤ R)
def localWeight (p n : ℕ) : ℝ := if p ∣ n then -1 else 1/((p:ℝ)-1)
def term (S : Finset ℕ) (n : ℕ) : ℝ := ∏ p ∈ S, localWeight p n
def primTerm (q n : ℕ) : ℂ := ∑ a ∈ primitive q, coeff q * (root q a)⁻¹^n

lemma primes_of_set {R : ℕ} {S : Finset ℕ} (hs : S ∈ sets R) :
    ∀ p ∈ S, Nat.Prime p :=
  fun _ hp => (mem_filter.mp (mem_powerset.mp (mem_filter.mp hs).1 hp)).2

lemma support {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) :
    (modulus S).primeFactors = S := Nat.primeFactors_prod hs

lemma sqfree {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (modulus S) := by
  have hh := Nat.squarefree_prod_primeFactors (modulus S)
  rw [support hs] at hh
  exact hh

lemma modulus_pos {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) :
    0 < modulus S := prod_pos fun p hp => (hs p hp).pos

lemma tot {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) :
    ((modulus S).totient:ℂ) = ∏ p ∈ S, ((p:ℂ)-1) := by
  rw [Nat.totient_eq_div_primeFactors_mul,support hs]
  change (↑(modulus S / modulus S * ∏ p ∈ S, (p-1)) : ℂ) = _
  rw [Nat.div_self (modulus_pos hs),one_mul,Nat.cast_prod]
  apply prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (hs p hp).one_le,Nat.cast_one]

lemma mu {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) :
    ((moebius (modulus S):ℤ):ℂ) = ∏ _p ∈ S, (-1:ℂ) := by
  rw [← coprime_ramanujan_eq_moebius (modulus_pos hs) (Nat.coprime_one_left _)]
  refine (squarefree_ramanujan_sum S hs 1).trans ?_
  apply prod_congr rfl
  intro p hp
  simp [(hs p hp).ne_one]

lemma term_formula {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) (n : ℕ) :
    primTerm (modulus S) n = (term S n:ℂ) := by
  have hh (q a : ℕ) : (root q a)⁻¹^n = rationalPhase n q a := by
    rw [root,← Complex.exp_neg,← Complex.exp_nat_mul,rationalPhase]
    congr 1
    ring
  have he : primitive (modulus S) =
      (range (modulus S)).filter (fun a => a.Coprime (modulus S)) := by
    ext a
    simp [primitive,Nat.coprime_comm]
  have ht : (∑ a ∈ primitive (modulus S), rationalPhase n (modulus S) a) =
      ∏ p ∈ S, ((if p ∣ n then (p:ℂ) else 0)-1) := by
    rw [he]
    exact squarefree_ramanujan_sum S hs n
  simp only [primTerm,hh,← mul_sum,ht,coeff,mu hs,tot hs,term,Complex.ofReal_prod]
  rw [← prod_div_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have hp' : (p:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (hs p hp).ne_one)
  by_cases hd : p ∣ n
  · simp only [hd,ite_true,localWeight,Complex.ofReal_neg,Complex.ofReal_one]
    field_simp
  · simp [hd,localWeight,neg_div]

theorem weight_eq (R n : ℕ) :
    weight R n = ↑(∑ S ∈ sets R, term S n) := by
  let T := (Icc 1 R).filter Squarefree
  change (∑ q ∈ Icc 1 R, primTerm q n) = _
  rw [Complex.ofReal_sum]
  calc
    _ = ∑ q ∈ T, primTerm q n := by
      symm
      apply sum_subset (filter_subset ..)
      intro q hq hnq
      have hh : ¬ Squarefree q := fun h => hnq (mem_filter.mpr ⟨hq,h⟩)
      simp [primTerm,coeff,moebius_eq_zero_of_not_squarefree hh]
    _ = _ := by
      refine sum_bij' (fun q _ => q.primeFactors) (fun S _ => modulus S) ?_ ?_ ?_ ?_ ?_
      · intro q hq
        obtain ⟨hi,hf⟩ := mem_filter.mp hq
        have hu := (mem_Icc.mp hi).2
        refine mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩
        · intro p hp
          exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
            ((Nat.le_of_mem_primeFactors hp).trans hu)), Nat.prime_of_mem_primeFactors hp⟩
        · simpa only [modulus,Nat.prod_primeFactors_of_squarefree hf] using hu
      · intro S hs
        have hp := primes_of_set hs
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨modulus_pos hp,(mem_filter.mp hs).2⟩,sqfree hp⟩
      · intro q hq
        exact Nat.prod_primeFactors_of_squarefree (mem_filter.mp hq).2
      · intro S hs
        exact support (primes_of_set hs)
      · intro q hq
        have he : modulus q.primeFactors = q :=
          Nat.prod_primeFactors_of_squarefree (mem_filter.mp hq).2
        have hh := term_formula (S:=q.primeFactors) (fun _ hp => Nat.prime_of_mem_primeFactors hp) n
        rwa [he] at hh

lemma local_abs {p : ℕ} (hp : p.Prime) (n : ℕ) : |localWeight p n| ≤ 1 := by
  unfold localWeight
  split
  · norm_num
  · have hh : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    rw [abs_of_nonneg (by exact div_nonneg (by norm_num) (by linarith))]
    exact div_le_self (by norm_num) (by linarith)

lemma term_abs {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) (n : ℕ) :
    |term S n| ≤ 1 := by
  rw [term,Finset.abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun p hp => local_abs (hs p hp) _)

lemma card_sets (R : ℕ) : (sets R).card ≤ R := by
  have hi : Set.InjOn modulus (sets R) := by
    intro S hs T ht he
    exact (support (primes_of_set hs)).symm.trans
      ((congrArg Nat.primeFactors he).trans (support (primes_of_set ht)))
  have hsub : (sets R).image modulus ⊆ Icc 1 R := by
    intro d hd
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
    exact mem_Icc.mpr ⟨modulus_pos (primes_of_set hs),(mem_filter.mp hs).2⟩
  simpa [card_image_of_injOn hi,Nat.card_Icc] using card_le_card hsub

end
end Pos39Ram
