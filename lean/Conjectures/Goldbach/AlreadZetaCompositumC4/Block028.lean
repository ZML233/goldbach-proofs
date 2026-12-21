import Conjectures.Goldbach.AlreadZetaCompositumC4.Block027
import Mathlib.Analysis.SpecificLimits.Normed
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block026
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block024

section FileGBQuota
/-!
# 终端预算的显式上界

把增长的树深和扇区参数保留到最后。X 可随史长慢增，
只要求 X 的八次幂小于史长。对回冷规模 p 和容量 W 同时列出上下要求。
-/
noncomputable section
namespace Goldbach.Arithmetic.Board
open Real Finset
open scoped BigOperators

variable {r m : ℕ} {U b P A x : ℝ}

theorem reserve_bound (hr : 0 < r) (hx : 1 ≤ x) (hu : 0 ≤ U)
    (hU : 1+U ≤ x) (hA : A ≤ x) (he : exp 1 ≤ x) (hl : log r ≤ x)
    (hs : x^8 ≤ r) (hB : b+r*P+A ≤ (r:ℝ)^m) :
    reserve r m U b P A * x ≤ (m+1:ℝ)*r := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have h₄ : x^4 ≤ √(r:ℝ) :=
    le_sqrt_of_sq_le (by rw [← pow_mul]; exact hs)
  have h₃ : x^3 ≤ √(r:ℝ) := (pow_le_pow_right₀ hx (by decide : 3 ≤ 4)).trans h₄
  have hcut : cutoff r m U ≤ x*√(r:ℝ)*(m*x) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hU (sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast hr))) (by positivity)
  have front : cutoff r m U * A * x ≤ m*r := by
    calc
      _ ≤ x*√(r:ℝ)*(m*x)*x*x :=
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hA (cutoff_nonneg hr hu)).trans
          (mul_le_mul_of_nonneg_right hcut hx₀.le)) hx₀.le
      _ = (m:ℝ) * (x^4 * √(r:ℝ)) := by ring
      _ ≤ (m:ℝ) * (√(r:ℝ)*√(r:ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₄ (sqrt_nonneg _))
          (Nat.cast_nonneg _)
      _ = _ := by rw [mul_self_sqrt (Nat.cast_nonneg _)]
  have ht : exp 1*spread r U/(r:ℝ)^m * max 0 (b+r*P+A) ≤ exp 1*spread r U := by
    exact (mul_le_mul_of_nonneg_left (max_le (by positivity) hB)
      (div_nonneg (mul_nonneg (exp_pos _).le (spread_pos hr hu).le) (by positivity))).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  have back : exp 1*spread r U/(r:ℝ)^m * max 0 (b+r*P+A) * x ≤ r := by
    calc
      _ ≤ exp 1*spread r U*x := mul_le_mul_of_nonneg_right ht hx₀.le
      _ ≤ x*(x*√(r:ℝ))*x :=
        mul_le_mul_of_nonneg_right (mul_le_mul he
          (mul_le_mul_of_nonneg_right hU (sqrt_nonneg _)) (spread_pos hr hu).le hx₀.le) hx₀.le
      _ = x^3*√(r:ℝ) := by ring
      _ ≤ √(r:ℝ)*√(r:ℝ) := mul_le_mul_of_nonneg_right h₃ (sqrt_nonneg _)
      _ = _ := mul_self_sqrt (Nat.cast_nonneg _)
  rw [reserve,add_mul,add_mul,one_mul]
  exact add_le_add front back

end Goldbach.Arithmetic.Board
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Family
open NumberField Finset Board Mixer
open Real (exp log)
open scoped Classical BigOperators

variable {B E K : Type} [Fintype B] [Fintype E] [Field K] [NumberField K]
  {n k r m p : ℕ} {C ℓ η L e W z h x e₀ e₁ : ℝ} (M : Mixer B)

def cap (C ℓ e : ℝ) (n : ℕ) :=
  e*((2:ℝ)^n*(11*C+3*ℓ) + M.excess + log 7)

theorem payment_le (he : 0 ≤ e) (hc : 0 ≤ C) (hl : 0 ≤ ℓ)
    (hk : (r:ℝ) ≤ 2^k) :
    payment M C ℓ n k r e ≤ cap M C ℓ e n := by
  have h₁ : gateLoss C ℓ n ≤ (2:ℝ)^n*(11*C+3*ℓ) := by
    have hx := le_mul_of_one_le_left hc (one_le_pow₀ (n := n) (by norm_num : (1:ℝ) ≤ 2))
    unfold gateLoss
    linarith only [hx,hc,hl]
  have he' : 0 ≤ M.excess := by unfold excess; positivity
  have h₂ : (r:ℝ)*(M.excess/2^k) ≤ M.excess :=
    (mul_le_mul_of_nonneg_right hk (div_nonneg he' (by positivity))).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) le_rfl) he

theorem cooling_le_one (E : Type) [Fintype E]
    (hη : η ≤ 1/2) (hL : 0 < L)
    (hcap : (2:ℝ)^(3*n)*((r:ℝ)*Fintype.card E)*
        (Warm.fixedCost+W+r*z+C+1) ≤ (2:ℝ)^p * L) :
    Warm.cooling (Fin r) E η n p L W z C ≤ 1 := by
  have ha : 1/4 ≤ (1-η)/2 := by linarith only [hη]
  have hb : (1/4:ℝ)^n ≤ ((1-η)/2)^n := pow_le_pow_left₀ (by norm_num) ha n
  have hd : 0 < Warm.edge η n L := mul_pos ((by positivity : 0 < (1/4:ℝ)^n).trans_le hb) hL
  rw [Warm.cooling,Warm.maxCost,Warm.unitCost,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
    div_le_iff₀ (by positivity),one_mul,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hd]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hL.le)
    (by positivity : 0 ≤ (2:ℝ)^p))
  rw [one_div,inv_pow,← div_eq_inv_mul,← mul_div_assoc,le_div_iff₀ (by positivity)]
  refine (le_of_eq ?_).trans hcap
  rw [pow_mul,show (2:ℝ)^3 = 2*4 by norm_num,mul_pow]
  ring

variable (u : E → Band Gal(K/ℚ)) (q : B → E → ℕ) {ρ : ℝ} {l j : ℕ}
  (Y : Schedule.Layout M ρ l j (M.notch u q))

theorem quota {A D : ℝ} (hr : 0 < r) (hx : 1 ≤ x) (he : exp 1 ≤ x) (hU : 1+Y.U ≤ x)
    (hu : 0 ≤ Y.U) (hl : log r ≤ x) (hs : x^8 ≤ r) (hA : A ≤ x)
    (hB : e*W+r*(∑ i, src u q i)+A ≤ (r:ℝ)^m)
    (hD : D ≤ 2) (h₀ : e₀ ≤ 1) (h₁ : e₁*x ≤ 1) :
    (e₀ + (reserve r m Y.U (e*W) (∑ i, src u q i) A + D)) / r + e₁ ≤
      (m+5:ℝ)/x := by
  have hx₀ := zero_lt_one.trans_le hx
  have hr₀ : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hR := reserve_bound hr hx hu hU hA he hl hs hB
  have ht : x ≤ (r:ℝ) :=
    (le_self_pow₀ hx (by decide : (8:ℕ) ≠ 0)).trans hs
  rw [le_div_iff₀ hx₀,add_mul,div_mul_eq_mul_div]
  refine (add_le_add ?_ h₁).trans_eq (by ring : (m+4:ℝ)+1 = m+5)
  rw [div_le_iff₀ hr₀]
  linarith only [hR,ht,mul_le_mul_of_nonneg_right hD hx₀.le,mul_le_mul_of_nonneg_right h₀ hx₀.le]

set_option maxHeartbeats 720000 in
theorem allowance_bound (hr : 0 < r) (hx : 1 ≤ x) (he : exp 1 ≤ x)
    (hρ : 0 < ρ) (hU : 1+Y.U ≤ x) (hl : log r ≤ x) (hs : x^8 ≤ r)
    (hE : 0 ≤ e) (hc : 0 ≤ C) (hℓ : 0 ≤ ℓ) (hk : (r:ℝ) ≤ 2^k)
    (hA : cap M C ℓ e n ≤ x)
    (hB : e*W+r*(∑ i, src u q i)+x ≤ (r:ℝ)^m)
    (hη : η ≤ 1/2) (hL : 0 < L)
    (hcap : (2:ℝ)^(3*n)*((r:ℝ)*Fintype.card E)*
        (Warm.fixedCost+W+r*z+C+1) ≤ (2:ℝ)^p * L)
    (hH : 4*n*η*h*(e*W) ≤ 1) (h₀ : e₀ ≤ 1) (h₁ : e₁*x ≤ 1) :
    allowance M u q Y C ℓ η L W z h e n k r m p e₀ e₁ ≤
      Board.scale B * ((m+5:ℝ)/x) := by
  have ht := (payment_le M (n := n) hE hc hℓ hk).trans hA
  have hu := (Y.bot M.root).trans (M.peak u q Y hρ _)
  refine mul_le_mul_of_nonneg_left (quota M u q Y hr hx he hU hu hl hs ht
    ((add_le_add le_rfl ht).trans hB) ?_ h₀ h₁) M.scale_positive.le
  exact (add_le_add hH (cooling_le_one E hη hL hcap)).trans_eq (by norm_num)

end Goldbach.Arithmetic.Terminal
end

/-!
# 同步选位规模

以下 r 为史长。所有充分大的 r 均可取 p=2r⁸。
对极小端点 2^(−r⁸) 不须另行改变容量或增大前缀。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Family
open NumberField Finset Board Mixer Filter Topology
open Real (exp log)
open scoped Classical BigOperators

def places (r : ℕ) := 2*r^8

def room (r : ℕ) := (2:ℝ)^(r^8)

def bottom (r : ℕ) := (room r)⁻¹

variable {r n : ℕ} {W P D z C e η h : ℝ}

theorem room_pos (r : ℕ) : 0 < room r := pow_pos (by norm_num) _

theorem room_le (r : ℕ) : 1 ≤ room r := one_le_pow₀ (by norm_num)

theorem low (r : ℕ) : 0 < bottom r := inv_pos.mpr (room_pos r)

theorem area (r : ℕ) : (2:ℝ)^places r * bottom r = room r := by
  rw [places,mul_comm 2 (r^8),pow_mul]
  change (room r)^2 * (room r)⁻¹ = _
  rw [sq,mul_assoc,mul_inv_cancel₀ (room_pos r).ne',mul_one]

theorem log_half : 1/2 ≤ log 2 := by
  have hh := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < (2:ℝ)⁻¹)
  rw [Real.log_inv] at hh
  linarith only [hh]

theorem eventual_power (k : ℕ) : ∀ᶠ r : ℕ in atTop, (r:ℝ)^k ≤ 2^r := by
  have hh := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)
  filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one)] with r hr
  exact (div_le_one (by positivity)).mp (le_of_lt hr)

theorem enough : ∀ᶠ r : ℕ in atTop, (r:ℝ)^120 ≤ room r := by
  filter_upwards [eventual_power 120,eventually_ge_atTop 1] with r hr h
  exact hr.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (le_self_pow₀ h (by decide : 8 ≠ (0:ℕ))))

theorem square (r : ℕ) : (2:ℝ)^places r = (room r)^2 := by
  rw [places,mul_comm 2 (r^8),pow_mul,room]

theorem absorb {y : ℝ} (hr : 4 ≤ (r:ℝ)) (hroom : (r:ℝ)^120 ≤ room r)
    (hy : y ≤ (r:ℝ)^120) : y ≤ (2:ℝ)^places r * log 2 := by
  have ht := room_pos r
  have hs : 2 ≤ room r :=
    ((by norm_num : (2:ℝ) ≤ 4).trans hr).trans
      ((le_self_pow₀ (by linarith : (1:ℝ) ≤ r) (by decide : (120:ℕ) ≠ 0)).trans hroom)
  rw [square,sq,mul_assoc]
  have h₁ : 1 ≤ room r * log 2 :=
    (by norm_num : (1:ℝ) ≤ 2*(1/2)).trans
      (mul_le_mul hs log_half (by norm_num) ht.le)
  exact (hy.trans hroom).trans (le_mul_of_one_le_right ht.le h₁)

theorem grow {r : ℝ} {m k : ℕ} (h : 1 ≤ r) (hk : m < k) (u : ℝ) (hu : u ≤ r) :
    u*r^m ≤ r^k :=
  (mul_le_mul_of_nonneg_right hu (by positivity)).trans
    ((pow_succ' r m).symm.le.trans (pow_le_pow_right₀ h hk))

theorem price (hr : 8 ≤ (r:ℝ)) (hP : P ≤ (r:ℝ)^10)
    (hd : (2:ℝ)^n ≤ r) (hW : (r:ℝ)^12 ≤ W) :
    P + (2:ℝ)^n*(2*places r*log 2) ≤ W := by
  have h : (1:ℝ) ≤ r := by linarith only [hr]
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hu : (2:ℝ)*places r*log 2 ≤ (r:ℝ)^9 := by
    refine (mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith only [hl])
      (by positivity : 0 ≤ (2:ℝ)*places r)).trans ?_
    rw [places,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,mul_one,← mul_assoc]
    exact grow h (by decide) _ (by linarith only [hr])
  have hm : (2:ℝ)^n*(2*places r*log 2) ≤ (r:ℝ)^10 := by
    exact (mul_le_mul hd hu (mul_nonneg (by positivity)
      (Real.log_nonneg (by norm_num))) (Nat.cast_nonneg _)).trans_eq (pow_succ' _ _).symm
  exact (add_le_add hP hm).trans ((two_mul _).symm.le.trans
    ((grow h (by decide : 10 < 12) _ (by linarith only [hr])).trans hW))

theorem discr (hr : 8 ≤ (r:ℝ)) (hroom : (r:ℝ)^120 ≤ room r)
    (hD : D ≤ r) (hP : P ≤ (r:ℝ)^10) (hz : z ≤ r) :
    D + P + r*z ≤ (2:ℝ)^places r * log 2 := by
  have h : (1:ℝ) ≤ r := by linarith only [hr]
  have hp := hD.trans (le_self_pow₀ h (by decide : (10:ℕ) ≠ 0))
  have hm : (r:ℝ)*z ≤ (r:ℝ)^10 :=
    (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)).trans
      ((sq _).symm.le.trans (pow_le_pow_right₀ h (by decide)))
  refine absorb (by linarith only [hr]) hroom ?_
  exact (add_le_add (add_le_add hp hP) hm).trans
    ((by ring : (r:ℝ)^10+r^10+r^10 = 3*(r:ℝ)^10).le.trans
      (grow h (by decide : 10 < 120) _ (by linarith only [hr])))

end Goldbach.Arithmetic.Terminal.Scale
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Family
open NumberField Finset Board Mixer Filter Topology
open Real (exp log)
open scoped Classical BigOperators

variable {r n : ℕ} {W P D z C e η h : ℝ}

theorem main_term (hr : 8 ≤ (r:ℝ)) (hn : (n:ℝ) ≤ r)
    (hη : η ≤ ((r:ℝ)^200)⁻¹) (he : e ≤ r) (hh : h ≤ (r:ℝ)^50)
    (hW : W ≤ (r:ℝ)^101) (h₀ : 0 ≤ h) (he₀ : 0 ≤ e) (hw₀ : 0 ≤ W) :
    4*n*η*h*(e*W) ≤ 1 := by
  have hr' : 1 ≤ (r:ℝ) := by linarith only [hr]
  have ht : (4:ℝ)*n*h*(e*W) ≤ (r:ℝ)^200 := by
    calc
      _ ≤ 4*(r:ℝ)*(r:ℝ)^50*((r:ℝ)*r^101) := by gcongr
      _ = 4*(r:ℝ)^153 := by ring
      _ ≤ _ := grow hr' (by decide) _ (by linarith only [hr])
  rw [show 4*n*η*h*(e*W) = η*(4*n*h*(e*W)) by ring]
  exact (mul_le_mul hη ht (by positivity) (by positivity)).trans_eq
    (inv_mul_cancel₀ (by positivity))

theorem cool (E : Type) [Fintype E] (hr : 8 ≤ (r:ℝ))
    (hroom : (r:ℝ)^120 ≤ room r)
    (hd : (2:ℝ)^n ≤ r) (he : (Fintype.card E : ℝ) ≤ r)
    (hc : C ≤ r) (ha : Warm.fixedCost+1 ≤ r) (hz : z ≤ r) (hW : W ≤ (r:ℝ)^101) :
    (2:ℝ)^(3*n)*((r:ℝ)*Fintype.card E)*(Warm.fixedCost+W+r*z+C+1) ≤
      (2:ℝ)^places r * bottom r := by
  have hr' : 1 ≤ (r:ℝ) := by linarith only [hr]
  have hx := le_self_pow₀ hr' (by decide : (101:ℕ) ≠ 0)
  have hx' : (r:ℝ)*z ≤ (r:ℝ)^101 :=
    (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)).trans
      ((sq _).symm.le.trans (pow_le_pow_right₀ hr' (by decide)))
  have hu : Warm.fixedCost + W + r*z + C + 1 ≤ (r:ℝ)^102 := by
    refine le_trans ?_ (grow hr' (by decide : 101 < 102) 4 (by linarith only [hr]))
    linarith only [ha,hc,hx,hx',hW]
  have hb : (2:ℝ)^(3*n) ≤ (r:ℝ)^3 := by
    rw [mul_comm 3 n,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hd _
  rw [area]
  calc
    _ ≤ (2:ℝ)^(3*n)*((r:ℝ)*Fintype.card E)*(r:ℝ)^102 :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ (r:ℝ)^3*((r:ℝ)*r)*(r:ℝ)^102 := by gcongr
    _ = (r:ℝ)^107 := by ring
    _ ≤ _ := (pow_le_pow_right₀ hr' (by decide : 107 ≤ 120)).trans hroom

theorem full_bound {x : ℝ} (hr : 8 ≤ (r:ℝ)) (he : e ≤ r) (hw : W ≤ (r:ℝ)^101)
    (hw₀ : 0 ≤ W) (hP : P ≤ (r:ℝ)^3) (hx : x ≤ r) :
    e*W+r*P+x ≤ (r:ℝ)^120 := by
  have hr' : 1 ≤ (r:ℝ) := by linarith only [hr]
  have ht : e*W ≤ (r:ℝ)^102 :=
    (mul_le_mul he hw hw₀ (Nat.cast_nonneg _)).trans_eq (pow_succ' _ _).symm
  have hu : (r:ℝ)*P ≤ (r:ℝ)^102 :=
    (mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg _)).trans
      ((pow_succ' _ _).symm.le.trans (pow_le_pow_right₀ hr' (by decide)))
  have hv := hx.trans (le_self_pow₀ hr' (by decide : (102:ℕ) ≠ 0))
  refine le_trans ?_ (grow hr' (by decide : 102 < 120) 3 (by linarith only [hr]))
  linarith only [ht,hu,hv]

end Goldbach.Arithmetic.Terminal.Scale
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Family
open NumberField Finset Board Mixer Filter Topology
open Real (exp log)
open scoped Classical BigOperators

variable {r k n : ℕ} {a x U : ℝ}

theorem cutoff_le (hr : 120 ≤ (r:ℝ)) (hu : 0 ≤ U) (hU : 1+U ≤ r) :
    cutoff r 120 U ≤ (r:ℝ)^6 := by
  have hr' : 1 ≤ (r:ℝ) := by linarith only [hr]
  have hr₀ : 0 < (r:ℝ) := zero_lt_one.trans_le hr'
  have hs : Real.sqrt r ≤ (r:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨hr₀.le,le_self_pow₀ hr' (by decide)⟩
  have hl := (Real.log_le_sub_one_of_pos hr₀).trans (sub_le_self _ zero_le_one)
  have hl₀ := Real.log_nonneg hr'
  rw [cutoff,Goldbach.Arithmetic.Board.spread]
  have hm : ((120:ℕ):ℝ) ≤ r := by simpa only [Nat.cast_ofNat] using hr
  refine (mul_le_mul (mul_le_mul hU hs (Real.sqrt_nonneg _) hr₀.le)
    (mul_le_mul hm hl hl₀ hr₀.le) (by positivity) (by positivity)).trans ?_
  exact (by ring : (r:ℝ)*r*(r*r) = (r:ℝ)^4).le.trans
    (pow_le_pow_right₀ hr' (by decide))

theorem both_small (hr : 0 < r) (hx : 1 ≤ x) (hs : x^8 ≤ r)
    (hm : (k:ℝ) ≤ x*r^2) :
    Moving.toll (r^6) k (2*(r:ℝ)^3) ≤ 4/x^7 := by
  have hx₀ := zero_lt_one.trans_le hx
  rw [Moving.toll,Nat.cast_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ x*r^2*(2*(2*(r:ℝ)^3))*x^7 := by gcongr
    _ = 4*x^8*(r:ℝ)^5 := by ring
    _ ≤ 4*r*(r:ℝ)^5 := by gcongr
    _ = _ := by ring

theorem clock : ∀ᶠ n : ℕ in atTop,
    120 ≤ ((2^n:ℕ):ℝ) ∧ 1 ≤ (n:ℝ)^10 ∧ exp 1 ≤ (n:ℝ)^10 ∧
    log (2^n:ℕ) ≤ (n:ℝ)^10 ∧ ((n:ℝ)^10)^8 ≤ ((2^n:ℕ):ℝ) ∧
    (((2^n:ℕ):ℝ)^120 ≤ room (2^n)) := by
  have ht : Tendsto (fun n : ℕ => 2^n) atTop (atTop : Filter ℕ) :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually (eventually_ge_atTop 120),eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (exp 1)),
    eventual_power 80,ht.eventually enough] with n hr hn he hpow hroom
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hh := le_self_pow₀ hn' (by decide : (10:ℕ) ≠ 0)
  refine ⟨by exact_mod_cast hr,hn'.trans hh,he.trans hh,?_,?_,hroom⟩
  · rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    have h₂ : log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) h₂).trans hh
  · rw [← pow_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact hpow

end Goldbach.Arithmetic.Terminal.Scale
end
end FileGBQuota

section FileGBGlass
/-!
# 同一套冷热价格与有限页见证

Adapted from WindowPricePart01 and WindowPricePart02 using the locally
verified GBSystem. The tap reductions and the ordinary finite grid proof
retain the cold and thermal models instead of discarding the witness.
-/

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

noncomputable section
namespace Goldbach.Arithmetic.Glass
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone Filter ProbeCalculus Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

section
variable {X : Type} {A : Env X}
section Grow

variable {J' T : Sector} (a : Tap K A) (s : J'.Bisect a.cut.J T) (hi : J' ≤ a.cut.I)

def grow : Tap K (A.prod (Env.atom T (ModO K a.m))) :=
  ⟨⟨a.cut.I, J', hi⟩, fun z => (modO_surjective (modO a.m (a.x z.1) + z.2)).choose,
    by
      intro x y e
      dsimp only
      rw [a.typed e.1, e.2 (s.right_le.trans hi)],
    a.m⟩

variable [Profiles] [Finite X] [Nonempty X]

theorem grow_cost [NeZero a.m]
    {v : FinPlace K} {κ} {b : TestPrice K} (hb : b.At v κ) (t : Test K A) (h : ℝ) :
    b.cost (t.pull Env.local_fst + Test.tap (grow a s hi) h) =
      b.cost (t + Test.tap a h) +
        T.mass * max h 0 * Real.log (Nat.card (ModO K a.m)) := by
  refine hb.eq (.cost _) (.add (.cost _) (.const _)) fun L => ?_
  rw [← Asymptotic.const_inj (u := L.U), map_add, L.const_testPrice, L.const_testPrice]
  simp only [Test.read_add, Test.read_tap, Test.read_pull]
  rcases le_total h 0 with hh|hh
  · rw [Tap.read_bot _ _ hh, Tap.read_bot _ _ hh, sup_bot_eq, sup_bot_eq]
    simpa [hh] using Read.cost_left (fun _ => Env.atom T (ModO K a.m)) (t.read L)
  rw [max_eq_left hh]
  simp only [Tap.read, grow]
  rw [Read.tapMod_ne_zero, Read.tapMod_ne_zero]
  simp only [(modO_surjective _).choose_spec]
  exact grow_mask _ (a.typed.post (modO a.m)) s hi hh

end Grow

section Pull
variable {Y : Type} {E : Env Y} (t : Test K A)

omit [NumberField K] in
private lemma all_pull {f} (hf : E.Local A f) (p : Win K E → Prop) :
    (t.pull hf).All p ↔ t.All (fun w => p (w.pull hf)) := by
  induction t using Test.induct2 <;> simp_all

omit [NumberField K] in
private lemma discount_pull {f} (hf : E.Local A f) (d : ℝ) :
    (t.pull hf).discount d = (t.discount d).pull hf := by
  induction t using Test.induct2 <;> simp_all <;> rfl

variable [Finite X] [Finite Y] [Nonempty Y]

private lemma rms_left (w : Win K A) :
    (w.pull (Env.local_fst (B := E))).rms = w.rms := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  have hu : @Finset.univ (X × Y) (Fintype.ofFinite _) =
      (Finset.univ : Finset X) ×ˢ (Finset.univ : Finset Y) := by ext; simp
  simp only [Win.rms, hu, Finset.expect_product]
  simp
  rfl

private lemma fee_left :
    (t.pull (Env.local_fst (B := E))).fee = t.fee := by
  induction t using Test.induct2 <;> simp_all [rms_left]

end Pull

section Steps

variable [Profiles] [Finite X] [Nonempty X] (F : Frame K)

private lemma ok_grow (t : Test K A) (a : Tap K A) (h : ℝ) [NeZero a.m]
    {J' T : Sector} (s : J'.Bisect a.cut.J T) (hi : J' ≤ a.cut.I)
    (ih : F.OK (t.pull Env.local_fst + Test.tap (grow a s hi) h)) :
    F.OK (t + Test.tap a h) := by
  refine F.ok_limit _ _ (fun _ => ih)
    (T.mass * max h 0 * Real.log (Nat.card (ModO K a.m))) ?_ ?_ ?_ ?_ ?_
  · simp [Test.Taps, all_pull]
  · simp [Test.Pure, all_pull]
  · simp [Test.Covered, all_pull]
  · simp [fee_left]
  · intro b _ _ hb d g hg
    apply tendsto_const_nhds.congr'
    refine .of_forall fun _ => ?_
    simp only [map_add, Test.tap, Test.discount_run, Cmd.discount,
      mul_zero, sub_zero, Test.scale_run, discount_pull, ← Test.pull_scale]
    rw [grow_cost a s hi hb]
    have e : g * max h 0 = max (g*h) 0 := by
      rw [mul_max_of_nonneg _ _ hg.le, mul_zero]
    rw [← e]
    ring

lemma tap_limit {v : FinPlace K} {κ} {b : TestPrice K} (hb : b.At v κ)
    (t : Test K A) (a : Tap K A) (h : ℝ) (ha : a.m = 0) :
    Tendsto (fun n => b.cost (t + Test.tap {a with m := n+1} h)) atTop
      (𝓝 (b.cost (t + Test.tap a h))) := by
  refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hxy, hy⟩ := exists_between hx
    filter_upwards [(tendsto_add_atTop_nat 1).eventually
      (Read.tapMod_ub a.typed h _ (sub_pos.mpr hy))] with n hn
    refine hxy.trans_le (sub_le_sub_iff_left (b.cost (t + Test.tap a h)) |>.mp ?_)
    refine sub_le_iff_le_add'.mpr (hb.le (.cost _) (.add (.cost _) (.const _))
      (fun L => L.testPrice_le_of_ub ?_))
    simp only [Test.read_add, Test.read_tap, Tap.read, ha]
    exact (hn L.series).sup_left _
  · refine .of_forall fun n =>
      lt_of_le_of_lt (hb.le (.cost _) (.cost _) (fun L => L.testPrice_le ?_)) hx
    simp only [Test.read_add, Test.read_tap, Tap.read, ha]
    exact sup_le_sup_left (Read.tapMod_dvd a.typed (dvd_zero _)) _

private lemma ok_exact (t : Test K A) (a : Tap K A) (h : ℝ) (ha : a.m = 0)
    (ih : ∀ n : ℕ, F.OK (t + Test.tap {a with m := n+1} h)) :
    F.OK (t + Test.tap a h) := by
  refine F.ok_limit _ _ ih 0 (by simp) (by simp) (by simp) (by simp) ?_
  intro b _ _ hb d g _
  simp only [map_add, Test.tap, Test.discount_run, Cmd.discount,
    mul_zero, sub_zero, Test.scale_run, add_zero]
  exact tap_limit hb _ a _ ha

end Steps

def gaps (I J : Sector) : ℕ :=
  (if J.lo = I.lo then 0 else 1) + if J.hi = I.hi then 0 else 1

lemma grow_sector {I J : Sector} (h : J ≤ I) (hne : J ≠ I) :
    ∃ J' T : Sector, J'.Bisect J T ∧ J' ≤ I ∧ gaps I J' < gaps I J := by
  obtain ⟨hl, hu⟩ := Sector.le_iff.mp h
  rcases hl.eq_or_lt with he | hlt
  · have hlt : J.hi < I.hi := hu.lt_of_ne (fun e => hne (Sector.ext he.symm e))
    obtain ⟨T, ht⟩ := Sector.split_of_left he hlt
    exact ⟨I, T, .inl ht, le_rfl, by simp [gaps, he, hlt.ne]⟩
  · let J' : Sector := ⟨I.lo, J.hi, hlt.trans J.lt⟩
    obtain ⟨T, ht⟩ := Sector.split_of_right (I := J') hlt rfl
    exact ⟨J', T, .inr ht, Sector.le_iff.mpr ⟨le_rfl, hu⟩,
      by simp [J', gaps, hlt.ne']⟩

def weight : Cmd K A → ℕ
  | .win _ _ => 0
  | .tap a => gaps a.cut.I a.cut.J + (if a.m = 0 then 1 else 0)

def fuel : Test K A →+ ℕ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun ch => weight ch.1)

omit [NumberField K] in
lemma fuel_run (c : Cmd K A) (h : ℝ) : fuel (Test.run c h) = weight c := by
  simp [fuel, Test.run]

omit [NumberField K] in
lemma fuel_pull (t : Test K A)
    {Y : Type} {E : Env Y} {f} (hf : E.Local A f) :
    fuel (t.pull hf) = fuel t := by
  induction t using Test.induct2 <;> simp_all [fuel_run, weight] <;> rfl

theorem complete [Profiles] (F : Frame K)
    (h : ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X}
      (t : Test K A), t.Literal → F.OK t) :
    ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A), F.OK t := by
  intro X _ _ A t
  induction he : (fuel t) using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    by_cases hl : t.Literal
    · exact h t hl
    unfold Test.Literal at hl
    push Not at hl
    obtain ⟨a, d, hm, hbad⟩ := hl
    obtain ⟨t', ht'⟩ := Multiset.exists_cons_of_mem hm
    rw [← Multiset.singleton_add, add_comm] at ht'
    change t = t' + Test.tap a d at ht'
    subst t
    by_cases ha : a.m = 0
    · refine ok_exact F t' a d ha (fun m => ih _ ?_ _ rfl)
      simp [← he, fuel_run, weight, ha]
    · have : NeZero a.m := ⟨ha⟩
      obtain ⟨J', T, s, hi, hg⟩ := grow_sector a.cut.le (fun e => hbad ⟨ha, e⟩)
      refine ok_grow F t' a d s hi (ih _ ?_ _ rfl)
      simpa [← he, fuel_run, weight, fuel_pull, grow] using hg

end

def keep (F : Frame K)
    (h : ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A), F.OK t) :
    PriceSystem K where
  C := F.C
  W := F.W
  v₀ := F.v₀
  C_transfer' := F.ice.reindex (fun i => ⟨F.lab i, fun ht => (h _).same i ht⟩) (fun _ => rfl)
  W_transfer := F.warm
  C_scale := fun hg t => (h t).hom hg
  dom := fun v _ hk _ ht => (h _).dom v hk ht
  pf := fun hk _ _ ht => (h _).pf hk ht

variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {e : K →+* F} {S : Gauss.PriceSystem e} (Z : Gauss.Zoom S)
open WindowPrice.Pool

section
variable (v₀ : FinPlace K)
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {D : Type} [Fintype D] (P : Mux K A Unit D 1)
variable {κ : ℝ}
variable (h : Z.WindowProtocol)
include h

lemma stretch (g : Factor) (δ : D → ℝ) :
    (P.stretch g).cost (Z.coldLab v₀) δ =
      g.val * P.cost (frozen Z v₀ g) δ := by
  rw [frozen, (h P).cold_scale, mul_inv_cancel_left₀ g.property.ne']
  rfl

lemma stretch_v (g : Factor) (v : FinPlace K) (hk : 0 < κ) (z : Z.Z v κ) :
    (P.stretch g).cost (Z.thermalLab hk z) 0 =
      g.val * P.cost (scaledWarm Z v hk g z) 0 := by
  rw [scaledWarm, (h P).thermal_scale, mul_inv_cancel_left₀ g.property.ne']
  rfl

private lemma homogeneous {a : ℝ} (ha : 0 < a) :
    (P.scale a 1 one_pos).cost (Z.coldLab v₀) 0 = a * P.cost (Z.coldLab v₀) 0 := by
  simpa using (h P).hom v₀ 0 ha

variable {t : Test K A} (m : P.Match t)
include m

private lemma same (ht : t.Taps) (g : Factor) :
    (frozen Z v₀ g).testPrice.cost t = (Z.coldLab v₀).testPrice.cost t := by
  apply mul_left_cancel₀ g.property.ne'
  rw [← m.cost₀, ← m.cost₀, ← stretch _ _ _ h, Mux.stretch,
    P.solo_scale_empty (m.win _ ht)]
  exact homogeneous Z v₀ P h g.property

private lemma hom {a : ℝ} (ha : 0 < a) (g : Factor) :
    (frozen Z v₀ g).testPrice.cost (t.scale a) = a * (frozen Z v₀ g).testPrice.cost t := by
  apply mul_left_cancel₀ g.property.ne'
  rw [← m.scaled, ← m.cost₀, mul_left_comm _ a,
    ← stretch _ _ _ h, ← stretch _ _ _ h]
  rw [Mux.stretch, Mux.stretch, P.solo_scale_comm]
  exact homogeneous Z v₀ _ h ha

private lemma dom (ht : t.Pure) (v : FinPlace K) (hk : 0 < κ)
    (g : Factor) (z : Z.Z v κ) :
    (scaledWarm Z v hk g z).testPrice.cost t ≤ (frozen Z v₀ g).testPrice.cost t := by
  rw [← m.cost₀, ← m.cost₀, ← mul_le_mul_iff_right₀ g.property,
    ← stretch _ _ _ h, ← stretch_v _ _ h]
  exact (h (P.stretch g)).dom v₀ (fun i => (m.win _ ht i).1) hk z _

section

variable [DecidableEq D] (g : Factor) (n : ℕ)

private lemma cold_grid :
    (P.grid g n).cost (Z.coldLab v₀) 0 =
      ∑ s : Mux.WindowProtocol D n, (P.factor g s).val *
        (frozen Z v₀ (P.factor g s)).testPrice.cost t := by
  refine (P.cost_grid g _ 0 n).trans (Finset.sum_congr rfl fun s _ => ?_)
  rw [stretch _ _ _ h, m.cost₀]

private lemma warm_grid (v : FinPlace K) (hk : 0 < κ) :
    Z.mean v κ (fun z => (P.grid g n).cost (Z.thermalLab hk z) 0) =
      ∑ s : Mux.WindowProtocol D n, (P.factor g s).val *
        (thermal Z v hk (P.factor g s)).cost t := by
  have eq (z : Z.Z v κ) :
      (P.grid g n).cost (Z.thermalLab hk z) 0 =
        ∑ s : Mux.WindowProtocol D n, (P.factor g s).val *
          (scaledWarm Z v hk (P.factor g s) z).testPrice.cost t := by
    refine (P.cost_grid g _ 0 n).trans (Finset.sum_congr rfl fun s _ => ?_)
    rw [stretch_v _ _ h, m.cost₀]
  simp only [eq, Mean.sum, Mean.mul]
  rfl

variable [pr : Profiles]
include pr

private lemma discount_grid (hk : 0 < κ) :
    (P.grid g n).cost (Z.coldLab v₀) ((P.grid g n).discount κ) ≤
      ∑ s : Mux.WindowProtocol D n, (P.factor g s).val *
        (frozen Z v₀ (P.factor g s)).testPrice.cost (t.discount κ) := by
  refine (P.cost_grid g _ (P.discount κ) n).trans_le (Finset.sum_le_sum fun s _ => ?_)
  rw [stretch _ _ _ h]
  exact mul_le_mul_of_nonneg_left (m.discount_le _ hk.le) (P.factor g s).property.le

private lemma gap_grid (V : Finset (FinPlace K)) (hc : t.Covered V) (hk : 0 < κ) :
    ∑ s : Mux.WindowProtocol D n, (P.factor g s).val * gap Z v₀ t V hk (P.factor g s) ≤
      (∑ s : Mux.WindowProtocol D n, (P.factor g s).val) * (κ * P.gridFee n) := by
  have ineq := ((h (P.grid g n)).pf v₀ (V := V) (fun i => m.win _ hc i.1) hk).trans
    (add_le_add (sub_le_sub (discount_grid Z v₀ P h m g n hk) le_rfl) le_rfl)
  simp only [cold_grid _ _ _ h m, warm_grid _ _ h m, P.fee_grid g n] at ineq
  rw [← sub_le_iff_le_add', mul_left_comm κ] at ineq
  refine le_trans (le_of_eq ?_) ineq
  simp only [gap, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  congr 2
  all_goals rw [Finset.sum_comm]; simp only [mul_left_comm]

end

private lemma final_gap [Profiles]
    (V : Finset (FinPlace K)) (hc : t.Covered V) (hk : 0 < κ) :
    factorMean (gap Z v₀ t V hk) ≤ κ * t.fee := by
  classical
  refine ge_of_tendsto' ((Mux.Match.limit_gridFee P m).const_mul κ) fun n => ?_
  exact factorMean_le (gap_bdd Z v₀ t V hk) (P.ratioProd (n := n)) fun g =>
    gap_grid Z v₀ P h m g n V hc hk

omit m in
private theorem literal [Profiles] (ht : t.Literal) : (frame Z v₀).OK t := by
  obtain ⟨D, _, P, m⟩ := Mux.exists_match t ht
  exact ok Z v₀ t (same Z v₀ P h m) (hom Z v₀ P h m)
    (fun hp v _ hk => dom Z v₀ P h m hp v hk)
    (fun s hc _ hk => final_gap Z v₀ P h m s hc hk)
end

theorem supply (K : Type) [Field K] [NumberField K] :
    ∃ S : Gauss.PriceSystem (algebraMap K (AlgebraicClosure K)), S.Valid ∧ Nonempty (Gauss.Zoom S) := by
  let _ : Cone.Costs := Cone.costs
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  obtain ⟨S,hs⟩ := Gauss.existence (algebraMap K (AlgebraicClosure K))
  exact ⟨S,hs,Gauss.exists_zoom S⟩

theorem sheet (hs : S.Valid) : Z.WindowProtocol := by
  let _ : Cone.Costs := Cone.costs
  let _ : Bose := bose
  let _ : UnivBose := univBose
  let _ : Profiles := profiles
  let _ : Degree.PenaltyTheory := Degree.penaltyTheory
  intro X _ _ A J D _ _ N P
  exact Z.sheet hs (fun Q => sensorFormula Q) P

variable (v₀ : FinPlace K) (hz : Z.WindowProtocol)

def system [Profiles] : PriceSystem K :=
  keep (frame Z v₀) (complete _ fun _ => literal Z v₀ hz)

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable (t u : Test K A) (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ)

def difference (P : PriceSystem K) (κ : ℝ) :=
  ∑ v ∈ V, v.place.weight * (P.C.cost t - (P.W v κ).cost t) -
    (P.C.cost u - P.C.cost t)

def point (g : Factor) :=
  ∑ v ∈ V, v.place.weight * ((frozen Z v₀ g).testPrice.cost t - (thermal Z v hk g).cost t) -
    ((frozen Z v₀ g).testPrice.cost u - (frozen Z v₀ g).testPrice.cost t)

variable [pr : Profiles]
include pr

theorem bounded : Mean.Bdd (point Z v₀ t u V hk) :=
  (Mean.Bdd.sum V _ (fun v _ =>
    ((TestPrice.cost_bdd (fun g => (frozen Z v₀ g).testPrice_at) t).sub
      (TestPrice.cost_bdd (thermal_at Z v hk) t)).smul v.place.weight)).sub
    ((TestPrice.cost_bdd (fun g => (frozen Z v₀ g).testPrice_at) u).sub
      (TestPrice.cost_bdd (fun g => (frozen Z v₀ g).testPrice_at) t))

theorem mean_eq :
    difference t u V (system Z v₀ hz) κ = factorMean (point Z v₀ t u V hk) := by
  have warm (v : FinPlace K) :
      ((frame Z v₀).W v κ).cost t = factorMean (fun g => (thermal Z v hk g).cost t) := by
    simp [frame,hk,TestPrice.mean]
  show ∑ v ∈ V, v.place.weight * ((frame Z v₀).C.cost t - ((frame Z v₀).W v κ).cost t) -
      ((frame Z v₀).C.cost u - (frame Z v₀).C.cost t) = _
  unfold point
  simp only [warm,Mean.sub,Mean.sum,Mean.mul]
  rfl

theorem witness {J : Type} [Fintype J] [Nonempty J] (w : J → Factor)
    {c : ℝ} (hc : c < difference t u V (system Z v₀ hz) κ) :
    ∃ g : Factor, (∑ j, (g * w j).val) * c <
      ∑ j, (g * w j).val * point Z v₀ t u V hk (g * w j) := by
  rw [mean_eq Z v₀ hz t u V hk] at hc
  by_contra! h
  exact hc.not_ge (factorMean_le (bounded Z v₀ t u V hk) w h)

end Goldbach.Arithmetic.Glass
end


/-!
# 联合价公共观测的还原

保留两组真实测试，二者有相同的额外观测。
只扩大额外观测的扇区。两个测试的全部坐标按同一保测映射拉回。
-/
noncomputable section

namespace Goldbach.Arithmetic.Literal
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone ProbeCalculus Filter Topology Glass
open scoped Classical BigOperators

variable {X Y Z : Type}

def Law [Finite X] [Finite Y] (f : X → Y) : Prop :=
  letI := Fintype.ofFinite X
  letI := Fintype.ofFinite Y
  ∀ g : Y → ℝ, 𝔼 x, g (f x) = 𝔼 y, g y

theorem law_id (X : Type) [Finite X] : Law (id : X → X) := fun _ => rfl

theorem law_comp [Finite X] [Finite Y] [Finite Z] {g : Y → Z} {f : X → Y}
    (hg : Law g) (hf : Law f) : Law (g ∘ f) :=
  fun ψ => (hf (ψ ∘ g)).trans (hg ψ)

theorem law_first (X Y : Type) [Finite X] [Finite Y] [Nonempty Y] :
    Law (Prod.fst : X × Y → X) := by
  letI := Fintype.ofFinite X
  letI := Fintype.ofFinite Y
  have hu : @Finset.univ (X × Y) (Fintype.ofFinite _) =
      (Finset.univ : Finset X) ×ˢ (Finset.univ : Finset Y) := by ext; simp
  intro g
  simp only [hu,Finset.expect_product]
  simp

variable {K : Type} [Field K] [NumberField K] {A : Env X} {B : Env Y} {C : Env Z}

omit [NumberField K] in
theorem pull_seq (u : Test K A) {f : Y → X} {g : Z → Y} (hf : B.Local A f) (hg : C.Local B g) :
    (u.pull hf).pull hg = u.pull (hf.comp hg) := by
  induction u using Test.induct2 <;> simp_all <;> rfl

omit [NumberField K] in
theorem pull_self (u : Test K A) : u.pull Env.local_id = u := by
  induction u using Test.induct2 <;> simp_all <;> rfl

omit [NumberField K] in
theorem tap_pull (p : Test K A) (hp : p.Taps)
    {f : Y → X} (hf : B.Local A f) : (p.pull hf).Taps := by
  induction p using Test.induct2 <;> simp_all [Test.Taps]

variable [Finite X] [Nonempty X]
variable (P : PriceSystem K) (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ)
variable (s t p : Test K A)

def bill (κ : ℝ) :=
  difference (p+s) (p+t) V P κ

section
variable [Profiles] (a : Tap K A) (h : ℝ)

theorem exact_limit {v : FinPlace K} {κ : ℝ} {b : TestPrice K} (hb : b.At v κ)
    (ha : a.m = 0) :
    Tendsto (fun n => b.cost (p + Test.tap {a with m := n+1} h + s)) atTop
      (𝓝 (b.cost (p + Test.tap a h + s))) := by
  simp only [add_right_comm p _ s]
  exact tap_limit hb _ a h ha

include hk in
theorem limit (ha : a.m = 0) :
    Tendsto (fun n => bill P V s t (p + Test.tap {a with m := n+1} h) κ) atTop
      (𝓝 (bill P V s t (p + Test.tap a h) κ)) := by
  have cold := exact_limit s p a h P.C_transfer ha
  refine Tendsto.sub (tendsto_finsetSum _ fun v _ => ?_)
    ((exact_limit t p a h P.C_transfer ha).sub cold)
  exact (cold.sub (exact_limit s p a h (P.W_transfer v hk) ha)).const_mul _

variable [NeZero a.m] {J T : Sector} (hs : J.Bisect a.cut.J T) (hi : J ≤ a.cut.I)

theorem mask {v : FinPlace K} {κ : ℝ} {b : TestPrice K} (hb : b.At v κ) :
    b.cost (p.pull Env.local_fst + Test.tap (grow a hs hi) h + s.pull Env.local_fst) =
      b.cost (p + Test.tap a h + s) +
        T.mass * max h 0 * Real.log (Nat.card (ModO K a.m)) := by
  rw [add_right_comm,← map_add,grow_cost a hs hi hb,add_right_comm p]

include hk in
theorem cancel :
    bill P V (s.pull Env.local_fst) (t.pull Env.local_fst)
        (p.pull Env.local_fst + Test.tap (grow a hs hi) h) κ =
      bill P V s t (p + Test.tap a h) κ := by
  simp only [bill,difference,mask s p a h hs hi P.C_transfer,
    mask t p a h hs hi P.C_transfer,fun v => mask s p a h hs hi (P.W_transfer v hk),add_sub_add_right_eq_sub]

end

variable (A)

/-- 保持所有实函数的均值，所以同一环境上的任意二次型也被保留。 -/
structure Copy where
  Y : Type
  [finite : Finite Y]
  [ne : Nonempty Y]
  env : Env Y
  proj : Y → X
  pure : env.Local A proj
  law : Law proj

variable {A}
instance (B : Copy A) : Finite B.Y := B.finite
instance (B : Copy A) : Nonempty B.Y := B.ne

def Copy.first {T : Sector} {Y : Type} [Finite Y] [Nonempty Y]
    (B : Copy (A.prod (Env.atom T Y))) : Copy A where
  Y := B.Y
  env := B.env
  proj := Prod.fst ∘ B.proj
  pure := Env.local_fst.comp B.pure
  law := law_comp (law_first _ _) B.law

def Copy.self (A : Env X) : Copy A where
  Y := X
  env := A
  proj := id
  pure := Env.local_id
  law := law_id X

set_option maxHeartbeats 520000 in
include hk in
theorem reduce [Profiles] {c : ℝ} (hp : p.Taps) (hc : c < bill P V s t p κ) :
    ∃ (B : Copy A) (u : Test K B.env), u.Taps ∧ u.Literal ∧
      c < bill P V (s.pull B.pure) (t.pull B.pure) u κ := by
  induction he : fuel p using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    by_cases hl : p.Literal
    · refine ⟨Copy.self A,p,hp,hl,?_⟩
      change c < bill P V (s.pull Env.local_id) (t.pull Env.local_id) p κ
      rwa [pull_self,pull_self]
    unfold Test.Literal at hl
    push Not at hl
    obtain ⟨a,d,hm,hbad⟩ := hl
    obtain ⟨(p' : Test K A),he'⟩ := Multiset.exists_cons_of_mem hm
    rw [← Multiset.singleton_add,add_comm] at he'
    change p = p' + Test.tap a d at he'
    subst p
    have ht : p'.Taps := (Test.all_add ..).mp hp |>.1
    by_cases ha : a.m = 0
    · obtain ⟨m,hm⟩ := ((limit P V hk s t p' a d ha).eventually (lt_mem_nhds hc)).exists
      refine ih _ ?_ s t (p' + Test.tap {a with m := m+1} d) ?_ hm rfl
      · simp [← he,fuel_run,weight,ha]
      · exact (Test.all_add ..).mpr ⟨ht,by simp⟩
    · have : NeZero a.m := ⟨ha⟩
      obtain ⟨J,T,hb,hi,hg⟩ := grow_sector a.cut.le (fun e => hbad ⟨ha,e⟩)
      let L := Env.atom T (ModO K a.m)
      let q : Test K (A.prod L) := p'.pull (Env.local_fst (B := L)) + Test.tap (grow a hb hi) d
      have hq : q.Taps := (Test.all_add ..).mpr ⟨tap_pull _ ht _,by simp⟩
      have hf : fuel q < n := by
        simpa [q,← he,fuel_run,weight,fuel_pull,grow] using hg
      obtain ⟨B,u,h1,h2,h3⟩ := ih _ hf (s.pull Env.local_fst) (t.pull Env.local_fst)
        q hq (by unfold q; rw [cancel P V hk s t p' a d hb hi]; exact hc) rfl
      refine ⟨B.first,u,h1,h2,?_⟩
      rw [pull_seq,pull_seq] at h3
      exact h3

end Goldbach.Arithmetic.Literal
end


/-!
# 整页同比级联

每一页同时携带全套信号、相同的观测和所有窗口。
保持原列索引，在有符号的斜率扰动下比较上下两组实际价格。
-/

noncomputable section
namespace Goldbach.Arithmetic.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Pool Cone Sensor ProbeCalculus Finset
open scoped Classical BigOperators

variable {K X D : Type} [Field K] {A : Env X}
variable (P : Mux K A Unit D 1) (q g : Factor) (n : ℕ)

def share (j : Fin n) : Factor := ⟨q.val^j.val, pow_pos q.property _⟩

def chain : Mux K A (Fin n) D n where
  off j := n + 1 - (j.val : ℝ)
  off_pos j := by
    have hj : (j.val:ℝ) < n := by exact_mod_cast j.isLt
    linarith
  tap j := (P.stretch (g * share q n j)).tap ()
  win := P.win
  base := (P.stretch g).base
  start _ := n + (1:ℝ)
  start_gt _ := lt_add_one _
  page _ j := j
  page_off _ _ := rfl
  top i j := (P.stretch (g * share q n j)).top i 0

section
variable (same : ∀ i, ratio (P.base i) = q.val)
include same

theorem at_page (i : D) (j : Fin n) :
    (chain P q g n).band i j = (P.stretch (g * share q n j)).base i := by
  apply Band.ext <;> simp [Mux.band,bandAt,chain,Mux.stretch,share,same,mul_assoc]

theorem left (i : D) (j : ℕ) :
    (bandAt ((chain P q g n).base i) j).lo = (g.val * q.val^j)⁻¹ * (P.base i).lo := by
  simp [bandAt,chain,Mux.stretch,same,mul_assoc]

theorem right (i : D) (j : ℕ) :
    (bandAt ((chain P q g n).base i) j).hi = (g.val * q.val^j)⁻¹ * (P.base i).hi := by
  simp [bandAt,chain,Mux.stretch,same,mul_assoc]

theorem join (i : D) (j : ℕ) :
    (bandAt ((chain P q g n).base i) j).hi =
      (bandAt ((chain P q g n).base i) (j+1)).lo := by
  let B := (chain P q g n).base i
  change (bandAt B j).hi = (bandAt B (j+1)).lo
  rw [bandAt_hi,bandAt_lo,pow_succ,div_mul_eq_div_div_swap,ratio,
    div_div_eq_mul_div, mul_div_cancel_left₀ _ B.pos.ne']

theorem order (i k : D) (j : ℕ) :
    (bandAt ((chain P q g n).base i) j).lo < (bandAt ((chain P q g n).base k) j).lo ↔
    (P.base i).lo < (P.base k).lo := by
  rw [left P q g n same,left P q g n same]
  exact mul_lt_mul_iff_right₀ (inv_pos.mpr (mul_pos g.property (pow_pos q.property _)))

theorem separate (hd : Function.Injective (fun i => (P.base i).lo)) (j : ℕ) :
    Function.Injective (fun i => (bandAt ((chain P q g n).base i) j).lo) := by
  intro i k he
  dsimp only at he
  rw [left P q g n same,left P q g n same] at he
  exact hd (mul_left_cancel₀ (inv_pos.mpr (mul_pos g.property (pow_pos q.property _))).ne' he)

variable [NumberField K] [Fintype D] [Finite X] [Nonempty X]

set_option maxHeartbeats 1250000 in
theorem cost {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (δ : D → ℝ) :
    (chain P q g n).cost L δ =
      ∑ j, (P.stretch (g * share q n j)).cost L δ := by
  refine sum_congr rfl fun s _ => ?_
  rw [Mux.solo_cost]
  congr 2
  rw [Mux.solo_read,Mux.read]
  refine congrArg (_ ⊔ ·) (Finset.sup_congr rfl fun i _ => le_antisymm
    (Finset.sup_le fun j _ => ?_) ?_)
  · split
    · next he =>
        change j = s at he
        subst j
        rw [Mux.slot,at_page P q g n same]
        exact le_rfl
    · exact bot_le
  · refine Finset.le_sup_of_le (mem_univ s) ?_
    rw [ite_eq_left (by rfl),Mux.slot,at_page P q g n same]
    exact le_rfl

section
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {e : K →+* F} {S : Gauss.PriceSystem e} (Z : Gauss.Zoom S)
variable (v₀ : FinPlace K) (hz : Z.WindowProtocol)
variable {κ : ℝ} (hk : 0 < κ) (V : Finset (FinPlace K))

def net {J : Type} [Fintype J] {m : ℕ} (B : Mux K A J D m) (δ : D → ℝ) :=
  ∑ v ∈ V, v.place.weight *
    (B.cost (Z.coldLab v₀) 0 -
      Z.mean v κ (fun z => B.cost (Z.thermalLab hk z) 0)) -
    (B.cost (Z.coldLab v₀) δ - B.cost (Z.coldLab v₀) 0)

structure Fits (P : Mux K A Unit D 1) (t u : Test K A) (δ : D → ℝ) : Prop where
  plain {v : FinPlace K} {κ} (L : ScaledModel v κ) : P.cost L 0 = L.testPrice.cost t
  raised {v : FinPlace K} {κ} (L : ScaledModel v κ) : P.cost L δ ≤ L.testPrice.cost u

variable {t u : Test K A} {δ : D → ℝ} (hf : Fits P t u δ)
include hz hf

theorem cold :
    (chain P q g n).cost (Z.coldLab v₀) 0 =
      ∑ j, (g * share q n j).val * (frozen Z v₀ (g * share q n j)).testPrice.cost t := by
  rw [cost P q g n same]
  refine sum_congr rfl fun j _ => ?_
  rw [Glass.stretch Z v₀ P hz,hf.plain]

theorem upper :
    (chain P q g n).cost (Z.coldLab v₀) δ ≤
      ∑ j, (g * share q n j).val * (frozen Z v₀ (g * share q n j)).testPrice.cost u := by
  rw [cost P q g n same]
  refine sum_le_sum fun j _ => ?_
  rw [Glass.stretch Z v₀ P hz]
  exact mul_le_mul_of_nonneg_left (hf.raised _) (g * share q n j).property.le

theorem warm (v : FinPlace K) :
    Z.mean v κ (fun z => (chain P q g n).cost (Z.thermalLab hk z) 0) =
      ∑ j, (g * share q n j).val * (thermal Z v hk (g * share q n j)).cost t := by
  have he (z : Z.Z v κ) :
      (chain P q g n).cost (Z.thermalLab hk z) 0 =
        ∑ j, (g * share q n j).val *
          (scaledWarm Z v hk (g * share q n j) z).testPrice.cost t := by
    rw [cost P q g n same]
    refine sum_congr rfl fun j _ => ?_
    rw [Glass.stretch_v Z P hz,hf.plain]
  simp only [he,Mean.sum,Mean.mul]
  rfl

theorem lift :
    (∑ j, (g * share q n j).val * Glass.point Z v₀ t u V hk (g * share q n j)) ≤
      net Z v₀ hk V (chain P q g n) δ := by
  unfold net
  rw [cold P q g n same Z v₀ hz hf]
  simp_rw [warm P q g n same Z hz hk hf]
  refine le_trans (le_of_eq ?_) (sub_le_sub le_rfl (sub_le_sub
    (upper P q g n same Z v₀ hz hf) le_rfl))
  simp only [Glass.point,mul_sub,Finset.mul_sum,Finset.sum_sub_distrib]
  congr 2
  all_goals rw [Finset.sum_comm]; simp only [mul_left_comm]

theorem reach [Profiles] [NeZero n] {c : ℝ}
    (hc : c < Glass.difference t u V (Glass.system Z v₀ hz) κ) :
    ∃ a : Factor, (∑ j, (a * share q n j).val) * c <
      net Z v₀ hk V (chain P q a n) δ := by
  obtain ⟨a,ha⟩ := Glass.witness Z v₀ hz t u V hk (share q n) hc
  exact ⟨a,ha.trans_le (lift P q a n same Z v₀ hz hk V hf)⟩

end


end
section
variable [NumberField K] [Finite X] [Nonempty X]
variable (p : Test K A)

def Bare (a : TapList X) : Prop :=
  ∀ {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ), p.read L = a.read L.series A

theorem bare (ht : p.Taps) (hl : p.Literal) : ∃ a, Bare p a := by
  obtain ⟨E,_,B,hm⟩ := Mux.exists_match p hl
  refine ⟨(B.tap ()).scale 1,?_⟩
  intro v κ L
  have he := hm.read L 1 0
  have hd : p.discount 0 = p := by
    clear ht hl hm he
    induction p using Test.induct <;> simp_all
  have hw : B.windows 1 0 = 0 :=
    Finset.sum_eq_zero fun i _ => False.elim (hm.win _ ht i)
  simpa only [hd,Test.scale_one,hw,Test.read_zero,sup_bot_eq] using he

def bump (B : Band) (δ : ℝ) := max (δ/B.lo) (δ/B.hi)

theorem bound {r : ℝ} {B : Band} (hr : r ∈ B) (d : ℝ) : d/r ≤ bump B d := by
  rcases le_total 0 d with h|h
  · exact le_max_of_le_left (div_le_div_of_nonneg_left h B.pos hr.1)
  · refine le_max_of_le_right ?_
    have hb := div_le_div_of_nonneg_left (neg_nonneg.mpr h) (B.mem_pos hr) hr.2.le
    simpa only [neg_div,neg_le_neg_iff] using hb

variable [Fintype D] (w : D → Win K A) (I : D → Band) (t u δ : D → ℝ)

def test := p + ∑ i, Test.win (w i) (I i) (t i)

theorem fits [Profiles] {a : TapList X} (ha : Bare p a)
    (hu : ∀ i, t i + bump (I i) (δ i) ≤ u i) :
    Fits (Mux.solo a w I t) (test p w I t) (test p w I u) δ := by
  constructor
  · intro v κ L
    rw [Mux.solo_cost,ScaledModel.testPrice]
    simp only [Mux.solo_read,Mux.solo,Pi.zero_apply,zero_add,test,Test.read_add,ha L,
      Test.read_sum,Test.read_win]
  · intro v κ L
    let B := Mux.solo a w I t
    rw [Mux.solo_cost]
    suffices le : (B.read L δ ()).cost ≤
        Asymptotic.const L.U (L.testPrice.cost (test p w I u)) by
      rw [← Asymptotic.const_le (u := L.U),Asymptotic.const_st_of_nonneg (Read.cost_nonneg _) le]
      exact le
    rw [L.const_testPrice]
    apply Read.cost_mono
    simp only [B,Mux.solo_read,Mux.solo,test,Test.read_add,ha L,Test.read_sum,Test.read_win]
    refine sup_le_sup le_rfl (Finset.sup_mono_fun fun i _ =>
      Win.read_mono_top L _ fun r hr => ?_)
    rw [add_div,← add_assoc]
    exact add_le_add (le_trans (add_le_add le_rfl (bound hr _)) (hu i)) le_rfl

end

end Goldbach.Arithmetic.Cascade
end
end FileGBGlass

section FileGBEqual
/-!
# 同比切分的真实频窗

相位按母带的编号分配。左右边界在对数坐标向外移动一至两格。
各条母带保留自己的信号和高度，所有子带用同一个比例。
-/
noncomputable section
namespace Goldbach.Arithmetic.EqualEdge
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Sensor ProbeCalculus Cone WindowPrice Real Finset
open scoped Classical BigOperators

variable {D : Type} {h : ℝ}

def edge (h θ : ℝ) (m : ℤ) : ℝ := h * (m + θ)

structure Grid (h : ℝ) (I : D → Band) where
  pos : 0 < h
  phase : D → ℝ
  inside : ∀ i, phase i ∈ Set.Ioo (0:ℝ) 1
  injective : Function.Injective phase
  first : D → ℤ
  size : D → ℕ
  left : ∀ i, log (I i).lo - edge h (phase i) (first i) ∈ Set.Icc h (2*h)
  right : ∀ i, edge h (phase i) (first i + size i) - log (I i).hi ∈ Set.Icc h (2*h)

theorem round (hh : 0 < h) (x θ : ℝ) :
    ∃ m : ℤ, edge h θ m ≤ x ∧ x < edge h θ (m+1) := by
  let m := ⌊x / h - θ⌋
  have hm : (m:ℝ) ≤ x / h - θ ∧ x / h - θ < ↑m + 1 := Int.floor_eq_iff.mp rfl
  refine ⟨m,(le_div_iff₀' hh).mp (le_sub_iff_add_le.mp hm.1),?_⟩
  rw [edge,Int.cast_add,Int.cast_one,← div_lt_iff₀' hh]
  exact sub_lt_iff_lt_add.mp hm.2

theorem phases (D : Type) [Fintype D] :
    ∃ θ : D → ℝ, (∀ i, θ i ∈ Set.Ioo (0:ℝ) 1) ∧ Function.Injective θ := by
  let d : ℝ := Fintype.card D + 1
  have hd : 0 < d := by unfold d; positivity
  let e := Fintype.equivFin D
  refine ⟨fun i => ((e i).val + 1 : ℝ) / d,fun i => ⟨by positivity,?_⟩,?_⟩
  · rw [div_lt_one hd]
    unfold d
    exact add_lt_add_left (by exact_mod_cast (e i).isLt) _
  · intro i j he
    have hc := (div_left_inj₀ hd.ne').mp he
    exact e.injective (Fin.ext (by exact_mod_cast add_right_cancel hc))

theorem available [Fintype D] (I : D → Band) (hh : 0 < h) : Nonempty (Grid h I) := by
  obtain ⟨θ,hi,hθ⟩ := phases D
  choose l hl hu using fun i => round hh (log (I i).lo-h) (θ i)
  choose u hv hw using fun i => round hh (log (I i).hi+h) (θ i)
  have lt (i : D) : l i < u i + 1 := by
    have hlt := log_lt_log (I i).pos (I i).lt
    have hm : edge h (θ i) (l i) < edge h (θ i) (u i + 1) := by
      linarith [hl i,hw i]
    unfold edge at hm
    have hc := (mul_lt_mul_iff_right₀ hh).mp hm
    exact_mod_cast lt_of_add_lt_add_right hc
  refine ⟨⟨hh,θ,hi,hθ,l,fun i => (u i + 1 - l i).toNat,?_,?_⟩⟩
  · intro i
    have e : edge h (θ i) (l i + 1) = edge h (θ i) (l i) + h := by
      simp only [edge,Int.cast_add,Int.cast_one]
      ring
    constructor <;> linarith [hl i,hu i]
  · intro i
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (lt i).le),show l i + (u i + 1 - l i) = u i + 1 by ring]
    have e : edge h (θ i) (u i + 1) = edge h (θ i) (u i) + h := by
      simp only [edge,Int.cast_add,Int.cast_one]
      ring
    constructor <;> linarith [hv i,hw i]

namespace Grid
variable {I : D → Band} (G : Grid h I)

def knot (i : D) (k : ℕ) := exp (edge h (G.phase i) (G.first i + k))

theorem rising (i : D) : StrictMono (G.knot i) := by
  intro j k hjk
  apply exp_lt_exp.mpr
  unfold edge
  exact mul_lt_mul_of_pos_left (add_lt_add_left
    (by exact_mod_cast add_lt_add_right (show (j:ℤ) < k by exact_mod_cast hjk) (G.first i)) _) G.pos

theorem first_lt (i : D) : G.knot i 0 < (I i).lo := by
  rw [knot,Nat.cast_zero,add_zero,← Real.lt_log_iff_exp_lt (I i).pos]
  linarith [(G.left i).1,G.pos]

theorem last_gt (i : D) : (I i).hi < G.knot i (G.size i) := by
  rw [knot,← Real.log_lt_iff_lt_exp (I i).hi_pos]
  linarith [(G.right i).1,G.pos]

theorem live (i : D) : 0 < G.size i :=
  (G.rising i).lt_iff_lt.mp (((G.first_lt i).trans (I i).lt).trans (G.last_gt i))

def mother (i : D) : Band :=
  ⟨G.knot i 0,G.knot i (G.size i),exp_pos _,G.rising i (G.live i)⟩

def child (i : D) (k : Fin (G.size i)) : Band :=
  ⟨G.knot i k.val,G.knot i (k.val+1),exp_pos _,G.rising i (Nat.lt_succ_self _)⟩

abbrev Column := Σ i, Fin (G.size i)

def strip (c : G.Column) : Band := G.child c.1 c.2

theorem ends (i : D) :
    log (I i).lo - log (G.mother i).lo ∈ Set.Icc h (2*h) ∧
    log (G.mother i).hi - log (I i).hi ∈ Set.Icc h (2*h) := by
  simpa only [mother,knot,log_exp,Nat.cast_zero,add_zero] using And.intro (G.left i) (G.right i)

theorem cover (i : D) : I i ≤ G.mother i :=
  Band.le_iff.mpr ⟨(G.first_lt i).le,(G.last_gt i).le⟩

theorem separated {i j : D} (hg : log (I i).hi + 4*h < log (I j).lo) :
    (G.mother i).hi < (G.mother j).lo := by
  apply (log_lt_log_iff (G.mother i).hi_pos (G.mother j).pos).mp
  linarith [(G.ends i).2.2,(G.ends j).1.2]

theorem child_le (i : D) (k : Fin (G.size i)) : G.child i k ≤ G.mother i :=
  Band.le_iff.mpr ⟨(G.rising i).monotone (Nat.zero_le _),(G.rising i).monotone k.isLt⟩

theorem find (i : D) {r : ℝ} (hr : r ∈ G.mother i) :
    ∃ k, r ∈ G.child i k := by
  have H : ∃ n : ℕ, r < G.knot i n := ⟨_,hr.2⟩
  have hs := Nat.find_spec H
  have hb : Nat.find H ≤ G.size i := Nat.find_min' H hr.2
  have hp : 0 < Nat.find H := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he] at hs
    exact (not_lt_of_ge hr.1) hs
  let k : Fin (G.size i) := ⟨Nat.find H - 1,by omega⟩
  have hlt : k.val < Nat.find H := by change Nat.find H - 1 < Nat.find H; omega
  refine ⟨k,le_of_not_gt (Nat.find_min H hlt),?_⟩
  change r < G.knot i (k.val+1)
  rwa [show k.val + 1 = Nat.find H from Nat.sub_add_cancel hp]

theorem next (i : D) (k : ℕ) : G.knot i (k+1) = G.knot i k * exp h := by
  unfold knot
  rw [← exp_add]
  congr 1
  simp only [edge,Nat.cast_add,Nat.cast_one,Int.cast_add,Int.cast_one,Int.cast_natCast]
  ring

theorem distinct (i : D) {k m : Fin (G.size i)} (he : k ≠ m) :
    Disjoint (G.child i k : Set ℝ) (G.child i m : Set ℝ) := by
  rw [Set.disjoint_left]
  intro x hx hy
  rcases lt_or_gt_of_ne he with hl|hl
  · exact (not_lt_of_ge (((G.rising i).monotone (show k.val+1 ≤ m.val from hl)).trans hy.1)) hx.2
  · exact (not_lt_of_ge (((G.rising i).monotone (show m.val+1 ≤ k.val from hl)).trans hx.1)) hy.2

theorem ratio_eq (c : G.Column) : ratio (G.strip c) = exp (-h) := by
  change G.knot c.1 c.2.val / G.knot c.1 (c.2.val+1) = _
  rw [G.next,exp_neg,div_mul_eq_div_div,div_self (show G.knot c.1 c.2.val ≠ 0 from (exp_pos _).ne'),
    one_div]

theorem uniq (i j : D) (k m : ℕ) (he : G.knot i k = G.knot j m) : i = j ∧ k = m := by
  unfold knot edge at he
  have hq := mul_left_cancel₀ G.pos.ne' (exp_injective he)
  have hz (d : D) (n : ℤ) : ⌊(n:ℝ) + G.phase d⌋ = n := by
    rw [Int.floor_intCast_add,Int.floor_eq_zero_iff.mpr ⟨(G.inside d).1.le,(G.inside d).2⟩,add_zero]
  have h1 := congrArg Int.floor hq
  rw [hz,hz] at h1
  rw [h1] at hq
  have hij := G.injective (add_left_cancel hq)
  subst j
  exact ⟨rfl,by exact_mod_cast add_left_cancel h1⟩

theorem unique_left : Function.Injective (fun c : G.Column => (G.strip c).lo) := by
  rintro ⟨i,k⟩ ⟨j,m⟩ he
  obtain ⟨rfl,hm⟩ := G.uniq i j k.val m.val he
  rw [Fin.ext hm]

theorem length (i : D) : (G.mother i).len = G.size i * h := by
  simp only [Band.len_eq,mother,knot,log_exp,Nat.cast_zero,add_zero,edge,Int.cast_add,
    Int.cast_natCast]
  ring

theorem count (i : D) :
    (I i).len + 2*h ≤ G.size i * h ∧ G.size i * h ≤ (I i).len + 4*h := by
  rw [← G.length,Band.len_eq,Band.len_eq]
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := G.ends i
  constructor <;> linarith

theorem widths (i : D) : ∑ k, (G.child i k).width = (G.mother i).width := by
  let f := fun n => 1 / G.knot i n
  change ∑ k : Fin (G.size i), (f k.val - f (k.val+1)) = f 0 - f (G.size i)
  rw [Fin.sum_univ_eq_sum_range (fun n => f n - f (n+1)),sum_range_sub']

variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X]
variable {A : Env X} {v : FinPlace K} {κ : ℝ}

theorem same_read (L : ScaledModel v κ) [L.WindowLaws] (i : D) (w : Win K A) (t s : ℝ) :
    w.read L (G.mother i) t s =
    univ.sup (fun k => w.read L (G.child i k) t s) := by
  apply le_antisymm
  · refine Read.le_iff.mpr fun W x hx => ?_
    obtain ⟨ha,hx⟩ := World.sees_finset_sup.mp hx
    refine Win.sees_read.mpr ⟨ha,?_⟩
    refine ScaledModel.RealizesProfile.of_cover (s := univ)
      (f := fun k => (G.child i k).lid 0 t s)
      (fun k hk => (Win.sees_read.mp (hx k hk)).2)
      (fun k _ => ((G.child i k).window_lid ..).toRadial)
      ((G.mother i).window_lid ..).toRadial ?_
    intro r hr
    by_cases he : r ∈ G.mother i
    · obtain ⟨k,hk⟩ := G.find i he
      exact ⟨k,mem_univ _,by rw [Band.lid_of_mem _ _ _ _ he,Band.lid_of_mem _ _ _ _ hk]⟩
    · let k : Fin (G.size i) := ⟨0,G.live i⟩
      refine ⟨k,mem_univ _,?_⟩
      rw [Band.lid_of_notMem _ _ _ _ he]
      exact ((G.child i k).window_lid ..).le hr
  · exact Finset.sup_le fun k _ => w.read_mono_band L (G.child_le i k) (fun _ _ => le_rfl)

variable [Fintype D]

theorem whole_read (L : ScaledModel v κ) [L.WindowLaws] (w : D → Win K A) (t : D → ℝ) :
    (∑ i, Test.win (w i) (G.mother i) (t i)).read L =
      (∑ c : G.Column, Test.win (w c.1) (G.strip c) (t c.1)).read L := by
  rw [Fintype.sum_sigma,Test.read_sum,Test.read_sum]
  refine Finset.sup_congr rfl fun i _ => ?_
  simp only [Test.read_sum,Test.read_win]
  exact G.same_read L i _ _ _

theorem whole_cost {b : TestPrice K} (hb : b.At v κ) (p : Test K A)
    (w : D → Win K A) (t : D → ℝ) :
    b.cost (p + ∑ i, Test.win (w i) (G.mother i) (t i)) =
      b.cost (p + ∑ c : G.Column, Test.win (w c.1) (G.strip c) (t c.1)) := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  refine hb.cost_congr fun L => ?_
  rw [Test.read_add,Test.read_add,G.whole_read]

end Grid
end Goldbach.Arithmetic.EqualEdge
end
end FileGBEqual

section FileGBOffer
/-!
# 一套实际测试的有限级联见证

保留整个公共观测和原相位次序。对给定严格下界和任意固定尾常数，
充分长的级联能在扣完尾费后见证那个下界。
-/

noncomputable section
namespace Goldbach.Arithmetic.Offer
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone ProbeCalculus Filter Topology Finset Sensor
open Cascade EqualEdge
open scoped Classical BigOperators

theorem tail (q : Factor) (hq : q.val < 1) (A c d : ℝ) (h : c < d) :
    ∀ᶠ n : ℕ in atTop, ∀ g : Factor,
      (∑ j, (g * share q (n+1) j).val) * c + g.val * q.val^n * A ≤
        (∑ j, (g * share q (n+1) j).val) * d := by
  have hs : Tendsto (fun n : ℕ => q.val^n * A) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one q.property.le hq).mul_const A
  filter_upwards [hs.eventually (gt_mem_nhds (sub_pos.mpr h))] with n hn
  intro g
  have hl : g.val ≤ ∑ j, (g * share q (n+1) j).val := by
    refine le_trans ?_ (single_le_sum
      (f := fun j => (g * share q (n+1) j).val)
      (fun j _ => (g * share q (n+1) j).property.le) (mem_univ 0))
    simp [share]
  rw [add_comm,← le_sub_iff_add_le,← mul_sub,mul_assoc g.val]
  exact (mul_le_mul_of_nonneg_left hn.le g.property.le).trans
    (mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr h.le))

theorem peak {J I : Band} (hle : J ≤ I) (d : ℝ) : bump J d ≤ bump I d := by
  obtain ⟨ha,hb⟩ := Band.le_iff.mp hle
  have h (r : ℝ) (hr : I.lo ≤ r) (hu : r ≤ I.hi) : d/r ≤ bump I d := by
    rcases le_total 0 d with h|h
    · exact le_max_of_le_left (div_le_div_of_nonneg_left h I.pos hr)
    · refine le_max_of_le_right ?_
      have hc := div_le_div_of_nonneg_left (neg_nonneg.mpr h) (I.pos.trans_le hr) hu
      simpa only [neg_div,neg_le_neg_iff] using hc
  exact max_le (h _ ha (J.lt.le.trans hb)) (h _ (ha.trans J.lt.le) hb)

variable {K X D : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] [Fintype D]
variable {A : Env X} {I : D → Band} {h : ℝ} (G : Grid h I)
variable (p : Test K A) (w : D → Win K A) (t u δ : D → ℝ)

def windows := ∑ i, Test.win (w i) (G.mother i) (t i)

def thin (B : Literal.Copy A) (a : TapList B.Y) : Mux K B.env Unit G.Column 1 :=
  Mux.solo a (fun c => (w c.1).pull B.pure) G.strip (fun c => t c.1)

def rate : Factor := ⟨Real.exp (-h),Real.exp_pos _⟩

omit [Fintype D] in
include G in
theorem below : (rate (h := h)).val < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos G.pos)

theorem same (B : Literal.Copy A) (a : TapList B.Y) :
    ∀ c, ratio ((thin G w t B a).base c) = (rate (h := h)).val := G.ratio_eq

theorem order (B : Literal.Copy A) (a : TapList B.Y) (g : Factor) (n j : ℕ) :
    Function.Injective (fun c =>
      (bandAt ((chain (thin G w t B a) (rate (h := h)) g n).base c) j).lo) :=
  Cascade.separate _ _ _ _ (same G w t B a) G.unique_left j

def fine (B : Literal.Copy A) (r : Test K B.env) :=
  test r (fun c : G.Column => (w c.1).pull B.pure) G.strip (fun c => t c.1)

theorem value (B : Literal.Copy A) (r : Test K B.env)
    {v : FinPlace K} {κ} {b : TestPrice K} (hb : b.At v κ) :
    b.cost (r + (windows G w t).pull B.pure) = b.cost (fine G w t B r) := by
  have he : (windows G w t).pull B.pure =
      ∑ i, Test.win ((w i).pull B.pure) (G.mother i) (t i) := by
    rw [windows,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Test.win,Test.pull_run,Cmd.pull]
  rw [he]
  exact G.whole_cost hb r (fun i => (w i).pull B.pure) t

variable (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ)

include hk in
theorem realization [Profiles] (P : PriceSystem K)
    (hp : p.Taps) (hu : ∀ i, t i + bump (G.mother i) (δ i) ≤ u i)
    {c : ℝ} (hc : c < Literal.bill P V (windows G w t) (windows G w u) p κ) :
    ∃ (B : Literal.Copy A) (r : Test K B.env) (a : TapList B.Y),
      Fits (thin G w t B a) (fine G w t B r) (fine G w u B r) (fun j => δ j.1) ∧
      c < Glass.difference (fine G w t B r) (fine G w u B r) V P κ := by
  obtain ⟨B,r,hr,hl,hc⟩ := Literal.reduce P V hk _ _ p hp hc
  obtain ⟨a,ha⟩ := bare r hr hl
  refine ⟨B,r,a,?_,?_⟩
  · refine fits r (fun j : G.Column => (w j.1).pull B.pure) G.strip
      (fun j => t j.1) (fun j => u j.1) (fun j => δ j.1) ha fun j => ?_
    exact (add_le_add le_rfl (peak (G.child_le j.1 j.2) _)).trans (hu j.1)
  · simpa only [Literal.bill,Glass.difference,value G w t B r P.C_transfer,
      value G w u B r P.C_transfer,fun v => value G w t B r (P.W_transfer v hk)] using hc

variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {e : K →+* F} {S : Gauss.PriceSystem e} (Z : Gauss.Zoom S)
variable (v₀ : FinPlace K) (hz : Z.WindowProtocol)

set_option maxHeartbeats 480000 in
theorem attain [Profiles] (hp : p.Taps)
    (hu : ∀ i, t i + bump (G.mother i) (δ i) ≤ u i)
    {c : ℝ} (hc : c < Literal.bill (Glass.system Z v₀ hz) V
      (windows G w t) (windows G w u) p κ) :
    ∃ (B : Literal.Copy A) (a : TapList B.Y), ∀ T : ℝ, ∀ᶠ n : ℕ in atTop,
      ∃ g : Factor, (∑ j, (g * share (rate (h := h)) (n+1) j).val) * c +
        g.val * (rate (h := h)).val^n * T <
        net Z v₀ hk V (chain (thin G w t B a) (rate (h := h)) g (n+1)) (fun j => δ j.1) := by
  obtain ⟨d,hd,hd'⟩ := exists_between hc
  obtain ⟨B,r,a,hf,he⟩ := realization G p w t u δ V hk _ hp hu hd'
  refine ⟨B,a,fun T => ?_⟩
  filter_upwards [tail _ (below G) T _ _ hd] with n hn
  obtain ⟨g,hg⟩ := Cascade.reach (thin G w t B a) _ (n+1) (same G w t B a)
    Z v₀ hz hk V hf he
  exact ⟨g,(hn g).trans_lt hg⟩

end Goldbach.Arithmetic.Offer
end

/-!
# 真实角度树逐叶保留信号与均匀分布

标记不脱离其他读数定价。树中各层添加整数差分盒后，
每个叶信号在联合环境中仍有原来的均匀边缘分布。
-/
noncomputable section
namespace Goldbach.Arithmetic.Fan
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone ProbeCalculus Filter NumberField Finset
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {b : ℕ}
variable {X Y : Type} [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
variable {A : Env X} {B : Env Y} {E : Type} [Fintype E]

theorem second (X Y : Type) [Finite X] [Finite Y] [Nonempty X] :
    Literal.Law (Prod.snd : X × Y → Y) := by
  letI := Fintype.ofFinite X
  letI := Fintype.ofFinite Y
  have hu : @Finset.univ (X × Y) (Fintype.ofFinite _) =
      (Finset.univ : Finset X) ×ˢ (Finset.univ : Finset Y) := by ext; simp
  intro g
  simp only [hu,Finset.expect_product]
  simp

structure Source (A : Env X) (R : Leaf K b) (ω : ℝ) where
  arc : Sector
  mass : arc.mass = ω
  letter : X → R.α
  typed : A.Typed arc letter
  law : Literal.Law letter

namespace Source
variable {R : Leaf K b} {ω : ℝ} (z : Source A R ω)
variable {f : Y → X} (hf : B.Local A f) (hl : Literal.Law f)

def pull : Source B R ω where
  arc := z.arc
  mass := z.mass
  letter := z.letter ∘ f
  typed := z.typed.comp hf
  law := Literal.law_comp z.law hl

variable (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))

def mark (e : E) (i : Fin b) : Win K A :=
  Win.marker z.arc (fun x => (s e).tag • R.sig (z.letter x) i)
    (z.typed.post (fun y => (s e).tag • R.sig y i))

def sheet (a : E → ℕ) (Z : E → Band) (H : ℝ) : Test K A :=
  ∑ e ∈ univ.filter (fun e => 0 < a e), ∑ i, Test.win (z.mark s e i) (Z e) H

theorem pull_sheet (a : E → ℕ) (Z : E → Band) (H : ℝ) :
    (z.sheet s a Z H).pull hf = (z.pull hf hl).sheet s a Z H := by
  simp only [sheet,map_sum,Test.win,Test.pull_run,Cmd.pull]
  rfl

theorem average (i : Fin b) (F : (E → 𝓞 K) → ℝ) :
    (letI := Fintype.ofFinite X
     𝔼 x, F (fun e => (z.mark s e i).x x)) =
    𝔼 y, F (fun e => (s e).tag • R.sig y i) := by
  have hz := z.law (fun y => F (fun e => (s e).tag • R.sig y i))
  have ht : Fintype.ofFinite R.α = R.fin := Subsingleton.elim _ _
  rw [ht] at hz
  exact hz

end Source

variable {n : ℕ} {J : Sector} {η : ℝ}

theorem attach {M : Type} (u v : Path n → M) :
    ∃ z : Path (n+1) → M, z ∘ addBit false = u ∧ z ∘ addBit true = v := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
  let f : Bool × Path n → M := fun x => if x.1 then v x.2 else u x.2
  refine ⟨f ∘ e.symm,?_,?_⟩
  · funext i
    change f (e.symm (e (false,i))) = _
    rw [e.symm_apply_apply]
    rfl
  · funext i
    change f (e.symm (e (true,i))) = _
    rw [e.symm_apply_apply]
    rfl

variable (R : Leaf K b) (S : ℕ → Stage K b) {V : Type} [Finite V]
variable (M : Module.Basis V ℤ (𝓞 K)) (r : ℕ → Fin b → ℝ) (H ℓ : ℝ)
variable (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))
variable (Z : E → Band)

set_option maxHeartbeats 840000 in
theorem trace (T : Tree η n J) (a : Path n → E → ℕ) :
    let P := assemble R S M r H ℓ s Z T a
    P.base.Taps ∧ ∃ z : Path n → Source P.env R (η^2/100),
      P.mark = ∑ i, (z i).sheet s (a i) Z H := by
  induction T with
  | @leaf J hj =>
    rw [assemble]
    let z : Source (Env.atom J R.α) R (η^2/100) :=
      ⟨J,hj,id,Env.typed_atom,Literal.law_id _⟩
    refine ⟨Test.all_zero _,fun _ => z,?_⟩
    rw [Finset.sum_eq_single_of_mem (default : Path 0) (mem_univ _)
      (fun i _ hi => (hi (Subsingleton.elim ..)).elim)]
    rfl
  | @join n g he u v ih ik =>
    let P := assemble R S M r H ℓ s Z u (a ∘ addBit false)
    let Q := assemble R S M r H ℓ s Z v (a ∘ addBit true)
    let D := Pack.combine P Q (S n) M (r n) H ℓ
    let f : D.X → P.X := fun x => x.1.1
    let k : D.X → Q.X := fun x => x.1.2
    have hf : D.env.Local P.env f := Pack.left P Q (r n) ℓ
    have hk : D.env.Local Q.env k := Pack.right P Q (r n) ℓ
    have lf : Literal.Law f := Literal.law_comp (Literal.law_first P.X Q.X)
      (Literal.law_first (P.X × Q.X) (Shadow.Room V (r n) ℓ))
    have lk : Literal.Law k := Literal.law_comp (second P.X Q.X)
      (Literal.law_first (P.X × Q.X) (Shadow.Room V (r n) ℓ))
    obtain ⟨hb,z,hz⟩ := ih (a ∘ addBit false)
    obtain ⟨hc,z',hz'⟩ := ik (a ∘ addBit true)
    obtain ⟨q,hq,hq'⟩ := attach (fun i => (z i).pull hf lf) (fun i => (z' i).pull hk lk)
    rw [assemble]
    refine ⟨?_,q,?_⟩
    · change (P.base.pull hf + Q.base.pull hk +
        Shadow.tests M (r n) H ℓ (Pack.value_typed P Q (S n))).Taps
      exact (Test.all_add ..).mpr ⟨(Test.all_add ..).mpr
        ⟨Literal.tap_pull _ hb hf,Literal.tap_pull _ hc hk⟩,by simp [Shadow.tests]⟩
    · change P.mark.pull hf + Q.mark.pull hk = _
      change P.mark = _ at hz
      change Q.mark = _ at hz'
      rw [hz,hz',map_sum,map_sum,split_paths (fun i => (q i).sheet s (a i) Z H)]
      have h₁ (i) : q (addBit false i) = (z i).pull hf lf := congrFun hq i
      have h₂ (i) : q (addBit true i) = (z' i).pull hk lk := congrFun hq' i
      simp only [h₁,h₂,Function.comp_apply,Source.pull_sheet _ hf lf,Source.pull_sheet _ hk lk]

end Goldbach.Arithmetic.Fan
end

noncomputable section
namespace Goldbach.Arithmetic.Concert
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone ProbeCalculus Filter Finset Sensor
open EqualEdge Cascade
open scoped Classical BigOperators

variable {E D : Type} {I : E → Band} {h : ℝ} (G : Grid h I) (e : D → E)

abbrev Column := Σ i, Fin (G.size (e i))

def index (c : Column G e) : G.Column := ⟨e c.1,c.2⟩

variable {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
variable {A : Env X} (w : D → Win K A) (t u δ : D → ℝ)

def solo (B : Literal.Copy A) (a : TapList B.Y) : Mux K B.env Unit (Column G e) 1 :=
  Mux.solo a (fun c => (w c.1).pull B.pure) (fun c => G.strip (index G e c))
    (fun c => t c.1)

theorem same (B : Literal.Copy A) (a : TapList B.Y) :
    ∀ c, ratio ((solo G e w t B a).base c) = (Offer.rate (h := h)).val :=
  fun c => G.ratio_eq _

theorem fixed (B : Literal.Copy A) (a : TapList B.Y)
    (g : Factor) (n j : ℕ) (c k : Column G e) :
    (bandAt ((chain (solo G e w t B a) (Offer.rate (h := h)) g n).base c) j).lo <
      (bandAt ((chain (solo G e w t B a) (Offer.rate (h := h)) g n).base k) j).lo ↔
      (G.strip (index G e c)).lo < (G.strip (index G e k)).lo :=
  Cascade.order _ _ _ _ (same G e w t B a) _ _ _

theorem distinct (B : Literal.Copy A) (a : TapList B.Y)
    (g : Factor) (n j : ℕ) (c k : Column G e) (hne : index G e c ≠ index G e k) :
    (bandAt ((chain (solo G e w t B a) (Offer.rate (h := h)) g n).base c) j).lo ≠
    (bandAt ((chain (solo G e w t B a) (Offer.rate (h := h)) g n).base k) j).lo := by
  intro hf
  rw [Cascade.left _ _ _ _ (same G e w t B a),Cascade.left _ _ _ _ (same G e w t B a)] at hf
  have hq : 0 < (g.val * (Offer.rate (h := h)).val^j)⁻¹ :=
    inv_pos.mpr (mul_pos g.property (pow_pos (Offer.rate (h := h)).property _))
  exact hne (G.unique_left (mul_left_cancel₀ hq.ne' hf))

variable [Fintype D]

def whole := ∑ i, Test.win (w i) (G.mother (e i)) (t i)

def parts (B : Literal.Copy A) (p : Test K B.env) :=
  test p (fun c : Column G e => (w c.1).pull B.pure) (fun c => G.strip (index G e c))
    (fun c => t c.1)

theorem cost (B : Literal.Copy A) (p : Test K B.env)
    {v : FinPlace K} {κ} {b : TestPrice K} (hb : b.At v κ) :
    b.cost (p + (whole G e w t).pull B.pure) = b.cost (parts G e w t B p) := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  refine hb.cost_congr fun L => ?_
  rw [whole,map_sum,parts,test,Fintype.sum_sigma,Test.read_add,Test.read_add]
  refine congrArg (_ ⊔ ·) ?_
  rw [Test.read_sum,Test.read_sum]
  refine Finset.sup_congr rfl fun i _ => ?_
  simp only [Test.win,Test.pull_run,Cmd.pull,Test.read_run,Cmd.read,Test.read_sum]
  exact G.same_read L (e i) _ _ _

variable (p : Test K A) (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ)
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {ι : K →+* F} {S : Gauss.PriceSystem ι} (Z : Gauss.Zoom S)
variable (v₀ : FinPlace K) (hz : Z.WindowProtocol)

set_option maxHeartbeats 650000 in
theorem attain [Profiles] (hp : p.Taps)
    (hu : ∀ i, t i + bump (G.mother (e i)) (δ i) ≤ u i)
    {c : ℝ} (hc : c < Literal.bill (Glass.system Z v₀ hz) V
      (whole G e w t) (whole G e w u) p κ) :
    ∃ (B : Literal.Copy A) (a : TapList B.Y), ∀ T : ℝ, ∀ᶠ n : ℕ in atTop,
      ∃ g : Factor, (∑ j, (g * share (Offer.rate (h := h)) (n+1) j).val) * c +
        g.val * (Offer.rate (h := h)).val^n * T <
        net Z v₀ hk V (chain (solo G e w t B a) (Offer.rate (h := h)) g (n+1))
          (fun j => δ j.1) := by
  let P := Glass.system Z v₀ hz
  obtain ⟨d,hd,hd'⟩ := exists_between hc
  obtain ⟨B,r,hr,hl,hh⟩ := Literal.reduce P V hk _ _ p hp hd'
  obtain ⟨a,ha⟩ := bare r hr hl
  have hf : Fits (solo G e w t B a) (parts G e w t B r) (parts G e w u B r)
      (fun j => δ j.1) := by
    refine fits r (fun c : Column G e => (w c.1).pull B.pure)
      (fun c => G.strip (index G e c)) (fun c => t c.1) (fun c => u c.1)
      (fun c => δ c.1) ha fun j => ?_
    exact (add_le_add le_rfl (Offer.peak (G.child_le _ j.2) _)).trans (hu j.1)
  have he : d < Glass.difference (parts G e w t B r) (parts G e w u B r) V P κ := by
    simpa only [Literal.bill,Glass.difference,cost G e w t B r P.C_transfer,
      cost G e w u B r P.C_transfer,fun v => cost G e w t B r (P.W_transfer v hk)] using hh
  refine ⟨B,a,fun T => ?_⟩
  filter_upwards [Offer.tail _ (Offer.below G) T _ _ hd] with n hn
  obtain ⟨g,hg⟩ := Cascade.reach _ _ (n+1) (same G e w t B a) Z v₀ hz hk V hf he
  exact ⟨g,(hn g).trans_lt hg⟩

end Goldbach.Arithmetic.Concert
end

noncomputable section
namespace Goldbach.Arithmetic.Fan
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone ProbeCalculus Filter NumberField Finset
open EqualEdge
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {b n : ℕ} {J : Sector}
variable {η κ h : ℝ} {E : Type} [Fintype E]
variable (a : Path n → E → ℕ)

abbrev active (i : Path n) := ↥(univ.filter (fun e => 0 < a i e))

abbrev Slot (b : ℕ) := Σ i, active a i × Fin b

def port (c : Slot a b) : E := c.2.1.val

def group (c : Slot a b) : Path n × Fin b := (c.1,c.2.2)

theorem at_slot (l k : Slot a b) (hl : group a l = group a k) (hp : port a l = port a k) :
    l = k := by
  rcases l with ⟨i,e,j⟩
  rcases k with ⟨i',e',j'⟩
  change (i,j) = (i',j') at hl
  cases hl
  change e.val = e'.val at hp
  rw [Subtype.ext hp]

variable {I : E → Band} (G : Grid h I)

theorem one_edge (c k : Concert.Column G (port (b := b) a)) (hne : c ≠ k)
    (hl : group a c.1 = group a k.1) :
    Concert.index G (port a) c ≠ Concert.index G (port a) k := by
  rintro he
  have hh := at_slot a c.1 k.1 hl (congrArg Sigma.fst he)
  rcases c with ⟨c,i⟩
  rcases k with ⟨k,j⟩
  change c = k at hh
  subst k
  have hij : i = j := eq_of_heq (Sigma.mk.inj he).2
  exact hne (by rw [hij])

variable {X : Type} [Finite X] [Nonempty X] {A : Env X} {ω : ℝ}
variable (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))
variable {R : Leaf K b} (z : Path n → Source A R ω)

def marker (c : Slot a b) : Win K A := (z c.1).mark s (port a c) c.2.2

theorem collect (H : ℝ) :
    (∑ i, (z i).sheet s (a i) G.mother H) =
    Concert.whole G (port a) (marker a s z) (fun _ => H) := by
  rw [Concert.whole,Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type,Source.sheet]
  exact (Finset.sum_attach (univ.filter (fun e => 0 < a i e))
    (fun e => ∑ j, Test.win ((z i).mark s e j) (G.mother e) H)).symm

variable (p : Test K A) (V : Finset (FinPlace K)) (hk : 0 < κ)
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {ι : K →+* F} {S : Gauss.PriceSystem ι} (Z : Gauss.Zoom S)
variable (v₀ : FinPlace K) (hz : Z.WindowProtocol)

def due (P : PriceSystem K) (κ : ℝ) (t : Test K A) :=
  ∑ v ∈ V, v.place.weight * (P.C.cost t - (P.W v κ).cost t)

def nodes (H : ℝ) (B : Literal.Copy A) (tap : TapList B.Y) :=
  Concert.solo G (port a) (marker a s z) (fun _ => H) B tap

set_option maxHeartbeats 650000 in
theorem realize [Profiles] (H : ℝ) (hp : p.Taps)
    {c : ℝ} (hc : c < due V (Glass.system Z v₀ hz) κ
      (p + ∑ i, (z i).sheet s (a i) G.mother H)) :
    ∃ (B : Literal.Copy A) (tap : TapList B.Y), ∀ T : ℝ, ∀ᶠ m : ℕ in atTop,
      ∃ g : Factor, (∑ j, (g * Cascade.share (Offer.rate (h := h)) (m+1) j).val) * c +
        g.val * (Offer.rate (h := h)).val^m * T <
        Cascade.net Z v₀ hk V
          (Cascade.chain (nodes a G s z H B tap) (Offer.rate (h := h)) g (m+1)) 0 := by
  rw [collect a G s z] at hc
  refine Concert.attain G (port a) (marker a s z) (fun _ => H) (fun _ => H)
    (fun _ => 0) p V hk Z v₀ hz hp (by simp [Cascade.bump]) ?_
  simpa only [due,Literal.bill,Glass.difference,sub_self,sub_zero] using hc

variable (R : Leaf K b) (d : ℕ → Stage K b) {L : Type} [Finite L]
variable (M : Module.Basis L ℤ (𝓞 K)) (r : ℕ → Fin b → ℝ) (H ℓ : ℝ)

set_option maxHeartbeats 840000 in
theorem witness [Profiles] (tr : Tree η n J) {c : ℝ} :
    let P := assemble R d M r H ℓ s G.mother tr a
    c < due V (Glass.system Z v₀ hz) κ P.all →
      ∃ (z : Path n → Source P.env R (η^2/100)) (B : Literal.Copy P.env) (tap : TapList B.Y),
        P.mark = (∑ i, (z i).sheet s (a i) G.mother H) ∧
        ∀ T : ℝ, ∀ᶠ m : ℕ in atTop, ∃ g : Factor,
          (∑ j, (g * Cascade.share (Offer.rate (h := h)) (m+1) j).val) * c +
            g.val * (Offer.rate (h := h)).val^m * T <
          Cascade.net Z v₀ hk V
            (Cascade.chain (nodes a G s z H B tap) (Offer.rate (h := h)) g (m+1)) 0 := by
  intro P hc
  obtain ⟨hp,z,hz'⟩ := trace R d M r H ℓ s G.mother tr a
  change P.mark = _ at hz'
  rw [Pack.all,hz'] at hc
  obtain ⟨B,tap,hb⟩ := realize a G s z P.base V hk Z v₀ hz H hp hc
  exact ⟨z,B,tap,hz',hb⟩

end Goldbach.Arithmetic.Fan
end
end FileGBOffer

section FileGBPad
/-!
# 实际叶片和等比母窗

保留最初装配的环境和全体 taps。扩窗只在联合计价时发生。
对数长度的增量按每个有效母窗计一次，误差与子窗数无关。
-/
noncomputable section
namespace Goldbach.Arithmetic.EqualEdge.Grid
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Sensor ProbeCalculus Cone WindowPrice Real Finset
open scoped Classical BigOperators

variable {D : Type} {h : ℝ} {I : D → Band} (G : Grid h I) (i : D)

def before : Band := ⟨(G.mother i).lo,(I i).lo,(G.mother i).pos,G.first_lt i⟩

def after : Band := ⟨(I i).hi,(G.mother i).hi,(I i).hi_pos,G.last_gt i⟩

theorem extra_len : (G.before i).len + (G.after i).len ≤ 4*h := by
  rw [Band.len,Band.len,log_div (G.before i).hi_pos.ne' (G.before i).pos.ne',
    log_div (G.after i).hi_pos.ne' (G.after i).pos.ne']
  change log (I i).lo - log (G.mother i).lo +
    (log (G.mother i).hi - log (I i).hi) ≤ _
  linarith only [(G.ends i).1.2,(G.ends i).2.2]

theorem extra_exact : (G.mother i).len =
    (I i).len + ((G.before i).len + (G.after i).len) := by
  rw [Band.len,Band.len,Band.len,Band.len,
    log_div (G.mother i).hi_pos.ne' (G.mother i).pos.ne',
    log_div (I i).hi_pos.ne' (I i).pos.ne',
    log_div (G.before i).hi_pos.ne' (G.before i).pos.ne',
    log_div (G.after i).hi_pos.ne' (G.after i).pos.ne']
  simp only [before,after]
  ring

def part : Bool ⊕ Unit → Band :=
  Sum.elim (fun x => if x then G.before i else G.after i) (fun _ => I i)

theorem part_cover {r : ℝ} (hr : r ∈ G.mother i) : ∃ j, r ∈ G.part i j := by
  by_cases h : r < (I i).lo
  · exact ⟨.inl true,hr.1,h⟩
  by_cases h' : r < (I i).hi
  · exact ⟨.inr (),le_of_not_gt h,h'⟩
  exact ⟨.inl false,le_of_not_gt h',hr.2⟩

variable {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
  {A : Env X} {v : FinPlace K} {κ : ℝ}
  (L : ScaledModel v κ) [L.WindowLaws] (w : Win K A) {H : ℝ}

theorem enlarge (H : ℝ) :
    w.read L (G.mother i) H 0 ≤ w.read L (I i) H 0 ⊔
      (w.read L (G.before i) H 0 ⊔ w.read L (G.after i) H 0) := by
  refine Read.le_iff.mpr fun W x hx => ?_
  obtain ⟨ha,hb⟩ := World.sees_sup.mp hx
  obtain ⟨hl,hr⟩ := World.sees_sup.mp hb
  refine Win.sees_read.mpr ⟨ha.assigns,?_⟩
  refine ScaledModel.RealizesProfile.of_cover (s := univ)
    (f := fun j => (G.part i j).lid 0 H 0) ?_
    (fun j _ => ((G.part i j).window_lid ..).toRadial)
    ((G.mother i).window_lid ..).toRadial ?_
  · intro j _
    cases j with
    | inl b =>
      cases b
      · exact (Win.sees_read.mp hr).2
      · exact (Win.sees_read.mp hl).2
    | inr _ => exact (Win.sees_read.mp ha).2
  intro r hp
  by_cases h : r ∈ G.mother i
  · obtain ⟨j,hj⟩ := G.part_cover i h
    exact ⟨j,mem_univ _,by rw [Band.lid_of_mem _ _ _ _ h,Band.lid_of_mem _ _ _ _ hj]⟩
  · refine ⟨.inr (),mem_univ _,?_⟩
    rw [Band.lid_of_notMem _ _ _ _ h]
    exact ((G.part i (.inr ())).window_lid ..).le hp

theorem widen (hh : 0 ≤ H) :
    (w.read L (G.mother i) H 0).UB (w.read L (I i) H 0)
      (Asymptotic.const L.U (w.cut.J.mass * (4*h)*H)) := by
  have hl := w.read_ub_bot L (D := G.before i) hh (le_refl 0)
  have hr := w.read_ub_bot L (D := G.after i) hh (le_refl 0)
  have hu := (hl.sup hr).sup_left (w.read L (I i) H 0)
  rw [sup_bot_eq,sup_bot_eq,← map_add] at hu
  refine (hu.mono (G.enlarge i L w H) le_rfl).weaken (Asymptotic.const_le.mpr ?_)
  have hb := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (G.extra_len i) w.cut.J.mass_pos.le) hh
  linarith only [hb]

end Goldbach.Arithmetic.EqualEdge.Grid
end

noncomputable section
namespace Goldbach.Arithmetic.Fan
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone ProbeCalculus Filter NumberField Finset
open EqualEdge
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {b n : ℕ} {J : Sector}
  {η κ h H ω : ℝ} {E : Type} [Fintype E]
  {X : Type} [Finite X] [Nonempty X] {A : Env X}
  (a : Path n → E → ℕ) {I : E → Band} (G : Grid h I)
  (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))
  {R : Leaf K b} (z : Path n → Source A R ω)

theorem slot_sum (W : E → Band) (H : ℝ) :
    (∑ i, (z i).sheet s (a i) W H) =
    ∑ c : Slot a b, Test.win (marker a s z c) (W (port a c)) H := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type,Source.sheet]
  exact (Finset.sum_attach (univ.filter (fun e => 0 < a i e))
    (fun e => ∑ j, Test.win ((z i).mark s e j) (W e) H)).symm

def padding (b : ℕ) (ω h H : ℝ) :=
  (Fintype.card (Slot a b) : ℝ) * (ω*(4*h)*H)

theorem slot_amount :
    Fintype.card (Slot a b) = (∑ i, (univ.filter (fun e => 0 < a i e)).card) * b := by
  simp only [Slot,active,Fintype.card_sigma,Fintype.card_prod,Fintype.card_coe,
    Fintype.card_fin,Finset.sum_mul]

variable (p : Test K A) {v : FinPlace K} {δ : ℝ} {Ξ : TestPrice K}

theorem grid_mono (hΞ : Ξ.At v δ) (H : ℝ) :
    Ξ.cost (p + ∑ i, (z i).sheet s (a i) I H) ≤
      Ξ.cost (p + ∑ i, (z i).sheet s (a i) G.mother H) := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  refine TestPrice.At.cost_le hΞ fun L => ?_
  rw [slot_sum,slot_sum,Test.read_add,Test.read_add,Test.read_sum,Test.read_sum]
  refine sup_le_sup le_rfl (Finset.sup_le fun c hc => Finset.le_sup_of_le hc ?_)
  rw [Test.read_win,Test.read_win]
  exact (marker a s z c).read_mono_band L (G.cover _) (fun _ _ => le_rfl)

theorem grid_charge (hΞ : Ξ.At v δ) (hH : 0 ≤ H) :
    Ξ.cost (p + ∑ i, (z i).sheet s (a i) G.mother H) ≤
      Ξ.cost (p + ∑ i, (z i).sheet s (a i) I H) + padding a b ω h H := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  refine TestPrice.At.cost_le_of_ub hΞ fun L => ?_
  have he : padding a b ω h H = ∑ _c : Slot a b, ω*(4*h)*H := by
    rw [padding,sum_const,card_univ,nsmul_eq_mul]
  rw [slot_sum,slot_sum,Test.read_add,Test.read_add,Test.read_sum,Test.read_sum,he,map_sum]
  refine Read.UB.sup_left (Read.ub_finset_sup fun c _ => ?_) _
  have hd : (marker a s z c).d = 1 := rfl
  rw [Test.read_win,Test.read_win,Win.slope_one hd]
  have hm : (marker a s z c).cut.J.mass = ω := (z c.1).mass
  have hb := G.widen (port a c) L (marker a s z c) hH
  rw [hm] at hb
  exact hb

def paddingFee (b : ℕ) (ω h H : ℝ) (V : Finset (FinPlace K)) :=
  (∑ v ∈ V, v.place.weight) * padding a b ω h H

variable (V : Finset (FinPlace K)) (hk : 0 < κ)
include hk in
theorem grid_due (P : PriceSystem K) (hH : 0 ≤ H) :
    due V P κ (p + ∑ i, (z i).sheet s (a i) I H) ≤
      due V P κ (p + ∑ i, (z i).sheet s (a i) G.mother H) + paddingFee a b ω h H V := by
  rw [due,due,paddingFee,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ v.place.weight_pos.le
  exact (sub_le_sub (grid_mono a G s z p P.C_transfer H)
    (sub_le_iff_le_add.mpr (grid_charge a G s z p (P.W_transfer v hk) hH))).trans_eq
      (by ring)

variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {ι : K →+* F} {S : Gauss.PriceSystem ι} (Z : Gauss.Zoom S)
variable (v₀ : FinPlace K) (hz : Z.WindowProtocol)

set_option maxHeartbeats 910000 in
theorem grid_witness [Profiles] (R : Leaf K b) (d : ℕ → Stage K b)
    {Y : Type} [Finite Y] (M : Module.Basis Y ℤ (𝓞 K))
    (r : ℕ → Fin b → ℝ) (H ℓ : ℝ) (hH : 0 ≤ H)
    (tr : Tree η n J) {c : ℝ} :
    let P := assemble R d M r H ℓ s I tr a
    c + paddingFee a b (η^2/100) h H V < due V (Glass.system Z v₀ hz) κ P.all →
      ∃ (z : Path n → Source P.env R (η^2/100)) (B : Literal.Copy P.env) (tap : TapList B.Y),
        P.mark = (∑ i, (z i).sheet s (a i) I H) ∧
        ∀ T : ℝ, ∀ᶠ m : ℕ in atTop, ∃ g : Factor,
          (∑ j, (g * Cascade.share (Offer.rate (h := h)) (m+1) j).val) * c +
            g.val * (Offer.rate (h := h)).val^m * T <
          Cascade.net Z v₀ hk V
            (Cascade.chain (nodes a G s z H B tap) (Offer.rate (h := h)) g (m+1)) 0 := by
  intro P hc
  obtain ⟨hp,z,hz'⟩ := trace R d M r H ℓ s I tr a
  change P.mark = _ at hz'
  rw [Pack.all,hz'] at hc
  have hb := hc.trans_le (grid_due a G s z P.base V hk (Glass.system Z v₀ hz) hH)
  obtain ⟨B,tap,ht⟩ := realize a G s z P.base V hk Z v₀ hz H hp (lt_of_add_lt_add_right hb)
  exact ⟨z,B,tap,hz',ht⟩

end Goldbach.Arithmetic.Fan
end

noncomputable section
namespace Goldbach.Arithmetic.Fan
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone ProbeCalculus Filter NumberField Finset
open EqualEdge Topology
open scoped Classical BigOperators

variable {K E : Type} [Field K] [NumberField K] [Fintype E]
  {b n : ℕ} {J : Sector} {η κ : ℝ}
  (a : Path n → E → ℕ) (I : E → Band)
  (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))
  (V : Finset (FinPlace K)) (hk : 0 < κ)
  {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
  {ι : K →+* F} {S : Gauss.PriceSystem ι} (Z : Gauss.Zoom S)
  (v₀ : FinPlace K) (hz : Z.WindowProtocol)

theorem tiny (b : ℕ) (ω H : ℝ) {c d : ℝ} (hc : c < d) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), c + paddingFee a b ω h H V < d := by
  have he : Continuous (fun h => c + paddingFee a b ω h H V) := by
    unfold paddingFee padding
    fun_prop
  exact (he.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually
    (gt_mem_nhds (by simpa [paddingFee,padding] using hc))

theorem separated_small :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i j, (I i).hi < (I j).lo →
      Real.log (I i).hi + 4*h < Real.log (I j).lo := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : (I i).hi < (I j).lo
  · have hf : Continuous (fun d : ℝ => Real.log (I i).hi + 4*d) := by fun_prop
    have he : ∀ᶠ d in 𝓝[>] (0:ℝ), Real.log (I i).hi + 4*d < Real.log (I j).lo :=
      (hf.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually
        (gt_mem_nhds (by simpa using Real.log_lt_log (I i).hi_pos h))
    exact he.mono fun _ hd _ => hd
  exact .of_forall fun _ hh => (h hh).elim

set_option maxHeartbeats 1200000 in
theorem finest [Profiles] (R : Leaf K b) (d : ℕ → Stage K b)
    {Y : Type} [Finite Y] (M : Module.Basis Y ℤ (𝓞 K))
    (r : ℕ → Fin b → ℝ) (H ℓ : ℝ) (hH : 0 ≤ H)
    (tr : Tree η n J) {c : ℝ} :
    let P := assemble R d M r H ℓ s I tr a
    c < due V (Glass.system Z v₀ hz) κ P.all →
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ G : Grid h I,
      (∀ i j, (I i).hi < (I j).lo → (G.mother i).hi < (G.mother j).lo) ∧
      ∃ (z : Path n → Source P.env R (η^2/100)) (B : Literal.Copy P.env) (tap : TapList B.Y),
        P.mark = (∑ i, (z i).sheet s (a i) I H) ∧
        ∀ T : ℝ, ∀ᶠ m : ℕ in atTop, ∃ g : Factor,
          (∑ j, (g * Cascade.share (Offer.rate (h := h)) (m+1) j).val) * c +
            g.val * (Offer.rate (h := h)).val^m * T <
          Cascade.net Z v₀ hk V
            (Cascade.chain (nodes a G s z H B tap) (Offer.rate (h := h)) g (m+1)) 0 := by
  intro P hc
  filter_upwards [tiny a V b (η^2/100) H hc,separated_small I,self_mem_nhdsWithin] with h ht he hh
  obtain ⟨G⟩ := EqualEdge.available I (show 0 < h from hh)
  exact ⟨G,fun i j hij => G.separated (he i j hij),
    grid_witness a G s V hk Z v₀ hz R d M r H ℓ hH tr ht⟩

end Goldbach.Arithmetic.Fan
end
end FileGBPad

section FileGBReprice
/-!
# 换成实际等比母带的精确宽差

可以在给定批宽时直接取固定的格长。所有物理测试以新窗口为准。
同一个门、整差分和树输出同时服务两组窗口。冷价比较在整张测试上只作一次。
-/
noncomputable section
namespace Goldbach.Arithmetic
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone ProbeCalculus Filter NumberField Finset
open EqualEdge
open scoped Classical BigOperators

variable {K E : Type} [Field K] [NumberField K] [Fintype E]
  {b n : ℕ} {J : Sector} {η : ℝ}

def Pack.stamp (P : Pack K b J) (t : Test K P.env) : Pack K b J :=
  { P with mark := t }

namespace Fan

variable (R : Leaf K b) (S : ℕ → Stage K b) {V : Type} [Finite V]
  (M : Module.Basis V ℤ (𝓞 K)) (r : ℕ → Fin b → ℝ) (H ℓ : ℝ)
  (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))

set_option maxHeartbeats 1200000 in
theorem flexible (T : Tree η n J) (a : Path n → E → ℕ) :
    ∃ (P : Pack K b J) (z : Path n → Source P.env R (η^2/100)),
      P.base.Taps ∧ ∀ Z : E → Band,
        assemble R S M r H ℓ s Z T a =
          P.stamp (∑ i, (z i).sheet s (a i) Z H) := by
  induction T with
  | @leaf J hj =>
    let P := Pack.raw J R s (a default) (fun _ => default) H
    let z : Source P.env R (η^2/100) :=
      ⟨J,hj,id,Env.typed_atom,Literal.law_id _⟩
    refine ⟨P,fun _ => z,Test.all_zero _,fun Z => ?_⟩
    rw [assemble,Finset.sum_eq_single_of_mem (default : Path 0) (mem_univ _)
      (fun i _ hi => (hi (Subsingleton.elim ..)).elim)]
    rfl
  | @join n g he u v ih ik =>
    obtain ⟨P,z,hb,hz⟩ := ih (a ∘ addBit false)
    obtain ⟨Q,z',hc,hz'⟩ := ik (a ∘ addBit true)
    let D := Pack.combine P Q (S n) M (r n) H ℓ
    let f : D.X → P.X := fun x => x.1.1
    let k : D.X → Q.X := fun x => x.1.2
    have hf : D.env.Local P.env f := Pack.left P Q (r n) ℓ
    have hk : D.env.Local Q.env k := Pack.right P Q (r n) ℓ
    have lf : Literal.Law f := Literal.law_comp (Literal.law_first P.X Q.X)
      (Literal.law_first (P.X × Q.X) (Shadow.Room V (r n) ℓ))
    have lk : Literal.Law k := Literal.law_comp (second P.X Q.X)
      (Literal.law_first (P.X × Q.X) (Shadow.Room V (r n) ℓ))
    obtain ⟨q,hq,hq'⟩ := attach (fun i => (z i).pull hf lf) (fun i => (z' i).pull hk lk)
    refine ⟨D,q,?_,fun Z => ?_⟩
    · change (P.base.pull hf + Q.base.pull hk +
        Shadow.tests M (r n) H ℓ (Pack.value_typed P Q (S n))).Taps
      exact (Test.all_add ..).mpr ⟨(Test.all_add ..).mpr
        ⟨Literal.tap_pull _ hb hf,Literal.tap_pull _ hc hk⟩,by simp [Shadow.tests]⟩
    rw [assemble,hz Z,hz' Z]
    have e :
        (∑ i, (z i).sheet s ((a ∘ addBit false) i) Z H).pull hf +
        (∑ i, (z' i).sheet s ((a ∘ addBit true) i) Z H).pull hk =
        ∑ i, (q i).sheet s (a i) Z H := by
      rw [map_sum,map_sum,split_paths (fun i => (q i).sheet s (a i) Z H)]
      have h₁ (i) : q (addBit false i) = (z i).pull hf lf := congrFun hq i
      have h₂ (i) : q (addBit true i) = (z' i).pull hk lk := congrFun hq' i
      simp only [h₁,h₂,Function.comp_apply,Source.pull_sheet _ hf lf,Source.pull_sheet _ hk lk]
    exact congrArg D.stamp e

end Fan
end Goldbach.Arithmetic
end

noncomputable section
namespace Goldbach.Arithmetic
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone ProbeCalculus Filter NumberField Finset
open EqualEdge
open scoped Classical BigOperators

variable {K E X : Type} [Field K] [NumberField K] [Fintype E]
  [Finite X] [Nonempty X] {A : Env X} {v : FinPlace K} {κ : ℝ}
  {h H ω : ℝ} {I : E → Band} (G : Grid h I)
  (L : ScaledModel v κ) [L.WindowLaws]

theorem EqualEdge.Grid.exact_fee (i : E) (w : Win K A) (hh : 0 ≤ H) :
    (w.read L (G.mother i) H 0).UB (w.read L (I i) H 0)
      (Asymptotic.const L.U (w.cut.J.mass*H*((G.mother i).len-(I i).len))) := by
  have hl := w.read_ub_bot L (D := G.before i) hh (le_refl 0)
  have hr := w.read_ub_bot L (D := G.after i) hh (le_refl 0)
  have hu := (hl.sup hr).sup_left (w.read L (I i) H 0)
  rw [sup_bot_eq,sup_bot_eq,← map_add] at hu
  refine (hu.mono (G.enlarge i L w H) le_rfl).weaken (Asymptotic.const_le.mpr ?_)
  rw [G.extra_exact i]
  exact le_of_eq (by ring)

namespace Fan
variable {b n : ℕ} {R : Leaf K b} (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))

theorem Source.sheet_fee (z : Source A R ω) (a : E → ℕ) (hh : 0 ≤ H) :
    ((z.sheet s a G.mother H).read L).UB ((z.sheet s a I H).read L)
      (Asymptotic.const L.U (ω*b*(H*(Plain.weight a G.mother - Plain.weight a I)))) := by
  have eq : ω*b*(H*(Plain.weight a G.mother - Plain.weight a I)) =
      ∑ i ∈ univ.filter (fun i => 0 < a i), ∑ _j : Fin b, ω*H*((G.mother i).len-(I i).len) := by
    rw [Plain.weight,Plain.weight,← sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
    exact sum_congr rfl fun i _ => by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
  rw [eq]
  simp only [Source.sheet,Test.read_sum,Test.read_win,map_sum]
  refine Read.ub_finset_sup fun i _ => Read.ub_finset_sup fun j _ => ?_
  rw [Win.slope_one (w := z.mark s i j) rfl]
  have hm : (z.mark s i j).cut.J.mass = ω := z.mass
  have he := G.exact_fee L i (z.mark s i j) hh
  rw [hm] at he
  exact he

def stack (a : Path n → E → ℕ) (z : Path n → Source A R ω) (W : E → Band) (H : ℝ) :=
  ∑ i, (z i).sheet s (a i) W H

theorem stack_fee (a : Path n → E → ℕ) (z : Path n → Source A R ω) (hh : 0 ≤ H) :
    ((stack s a z G.mother H).read L).UB ((stack s a z I H).read L)
      (Asymptotic.const L.U (ω*b*(H*(Plain.bands a G.mother - Plain.bands a I)))) := by
  rw [Plain.bands,Plain.bands,← sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
  simp only [stack,Test.read_sum,map_sum]
  exact Read.ub_finset_sup fun i _ => Source.sheet_fee G L s (z i) _ hh

theorem stack_mono (a : Path n → E → ℕ) (z : Path n → Source A R ω) :
    (stack s a z I H).read L ≤ (stack s a z G.mother H).read L := by
  rw [stack,stack,slot_sum,slot_sum,Test.read_sum,Test.read_sum]
  refine Finset.sup_le fun c hc => Finset.le_sup_of_le hc ?_
  rw [Test.read_win,Test.read_win]
  exact (marker a s z c).read_mono_band L (G.cover _) (fun _ _ => le_rfl)

end Fan
end Goldbach.Arithmetic
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone ProbeCalculus Filter NumberField Finset Board
open scoped Classical BigOperators

variable {K B J : Type} [Field K] [NumberField K] [Fintype B] [Fintype J]
  [DecidableEq J] {I : Sector} {b : ℕ} (M : Mixer B) (c : J → ℕ)
  (F : (J → Row B) → Pack K b I)
  (f g : ∀ i, Test K (F i).env)
  (P : ℕ) [NeZero P] (H : ℝ) (t : (J → Row B) → ℝ)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

def repaint (i) := (F i).stamp (f i)

theorem repaint_read (h : ∀ i, ((g i).read L).UB ((f i).read L)
    (Asymptotic.const L.U (I.mass*b*(t i)))) (y : (J → Row B) → ℝ) :
    ((finish M c (repaint F g) P H y).read L).UB
      ((finish M c (repaint F f) P H y).read L)
      (Asymptotic.const L.U (∑ i, I.mass*b*t i)) := by
  rw [read_finish,read_finish,tops,tops]
  refine Read.UB.sup_right ?_ _
  rw [prepaid,prepaid,read_group,read_group,map_sum]
  refine Read.ub_finset_sup fun i _ => ?_
  refine Read.UB.comap (.of_forall fun _ => project F i) ?_
  rw [Test.read_add,Test.read_add,Pack.all,Pack.all,Test.read_add,Test.read_add]
  exact ((h i).sup_left ((F i).base.read L)).sup_right _

theorem repaint_price {Ξ : TestPrice K} (hΞ : Ξ.At v κ)
    (h : ∀ (L : ScaledModel v κ) [L.WindowLaws] (i),
      ((g i).read L).UB ((f i).read L) (Asymptotic.const L.U (I.mass*b*t i)))
    (y : (J → Row B) → ℝ) :
    Ξ.cost (finish M c (repaint F g) P H y) ≤ Ξ.cost (finish M c (repaint F f) P H y) +
      volume I b (J → Row B) * (𝔼 i, t i) := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  have he : volume I b (J → Row B) * (𝔼 i, t i) = ∑ i, I.mass*b*t i := by
    rw [volume,mul_assoc,← Finset.card_univ,Finset.card_mul_expect,Finset.mul_sum]
  rw [he]
  exact TestPrice.At.cost_le_of_ub hΞ fun L => repaint_read M c F f g P H t L (h L) y

def normalized (y : (J → Row B) → ℝ) (Ξ : TestPrice K) (x : (J → Row B) → ℝ) :=
  premium F Ξ (finish M c F P H y) x

theorem repaint_up (hb : 0 < b) {Ξ : TestPrice K} (hΞ : Ξ.At v κ)
    (x x' : (J → Row B) → ℝ)
    (h : ∀ (L : ScaledModel v κ) [L.WindowLaws] (i),
      ((g i).read L).UB ((f i).read L) (Asymptotic.const L.U (I.mass*b*(x' i-x i))))
    (y : (J → Row B) → ℝ) :
    normalized M c (repaint F g) P H y Ξ x' ≤ normalized M c (repaint F f) P H y Ξ x := by
  let _ : Nonempty B := ⟨M.root⟩
  have hd : 0 < volume I b (J → Row B) :=
    mul_pos (mul_pos I.mass_pos (Nat.cast_pos.mpr hb)) (Nat.cast_pos.mpr Fintype.card_pos)
  have hu := repaint_price M c F f g P H (fun i => x' i-x i) hΞ h y
  rw [expect_sub_distrib] at hu
  have he := div_le_div_of_nonneg_right hu hd.le
  rw [add_div,mul_div_cancel_left₀ _ hd.ne'] at he
  unfold normalized premium
  rw [sub_div,sub_div]
  change _ - ((∑ i, Ξ.cost (F i).base) / _) - _ ≤
    _ - ((∑ i, Ξ.cost (F i).base) / _) - _
  linarith only [he]

theorem repaint_down {Ξ : TestPrice K} (hΞ : Ξ.At v κ)
    (x x' : (J → Row B) → ℝ)
    (h : ∀ (L : ScaledModel v κ) [L.WindowLaws] (i), (f i).read L ≤ (g i).read L)
    (y : (J → Row B) → ℝ) :
    normalized M c (repaint F f) P H y Ξ x ≤
      normalized M c (repaint F g) P H y Ξ x' + (𝔼 i, (x' i-x i)) := by
  have hu := repaint_price M c F g f P H (fun _ => 0) hΞ (fun L _ i => by
    rw [mul_zero,map_zero]
    exact Read.ub_zero (h L i)) y
  rw [Finset.expect_const_zero,mul_zero,add_zero] at hu
  have hd : 0 ≤ volume I b (J → Row B) :=
    mul_nonneg (mul_nonneg I.mass_pos.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  unfold normalized premium
  rw [expect_sub_distrib]
  have hh := div_le_div_of_nonneg_right
    (sub_le_sub hu (le_refl (∑ i, Ξ.cost (F i).base))) hd
  refine (sub_le_sub hh (le_refl (𝔼 i, x i))).trans_eq ?_
  change (_ - ∑ i, Ξ.cost (F i).base) / _ - _ =
    (_ - ∑ i, Ξ.cost (F i).base) / _ - _ + _
  ring

end Goldbach.Arithmetic.Terminal.Batch
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone ProbeCalculus Filter NumberField Finset Board Module Fan EqualEdge
open Real (log exp)
open scoped Classical BigOperators

variable {K B J E D : Type} [Field K] [NumberField K] [Fintype B] [Fintype J]
  [DecidableEq J] [Fintype E] {I : Sector} {b n : ℕ} {η h : ℝ}
  (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))
  (R : D → Leaf K b) (S : D → ℕ → Stage K b)
  (β : Basis (K →+* ℂ) ℤ (𝓞 K))
  (C ℓ H : ℝ) (T : D → Tree η n I) (a : D → Path n → E → ℕ)
  (P : ℕ) [NeZero P] (t : ℝ)

def prepared (Z : E → Band) (i : D) :=
  assemble (R i) (S i) β (Goldbach.Arithmetic.radius (R i) C ℓ) H ℓ s Z (T i) (a i)

def reference (Z : E → Band) (i : D) :=
  H * Plain.bands (a i) Z + t * Plain.slope K P

theorem share :
    ∃ (F : D → Pack K b I) (z : ∀ i, Path n → Source (F i).env (R i) (η^2/100)),
      (∀ i, (F i).base.Taps) ∧ ∀ Z : E → Band, ∀ i,
        prepared s R S β C ℓ H T a Z i = (F i).stamp (stack s (a i) (z i) Z H) := by
  choose F z hF hz using fun i =>
    Fan.flexible (R i) (S i) β (Goldbach.Arithmetic.radius (R i) C ℓ) H ℓ s (T i) (a i)
  exact ⟨F,z,hF,fun Z i => hz i Z⟩

variable (M : Mixer B) (c : J → ℕ)
  (A : (J → Row B) → Leaf K b) (Y : (J → Row B) → ℕ → Stage K b)
  (U : (J → Row B) → Tree η n I) (w : (J → Row B) → Path n → E → ℕ)
  (y : (J → Row B) → ℝ) (Ξ : TestPrice K)
  {Z : E → Band} (G : Grid h Z)

def color (W : E → Band) :=
  normalized M c (prepared s A Y β C ℓ H U w W) P t y Ξ (reference (K := K) H w P t W)

def extra (i : J → Row B) := H * (Plain.bands (w i) G.mother - Plain.bands (w i) Z)

set_option maxHeartbeats 1200000 in
theorem compare_color {v : FinPlace K} {κ : ℝ} (hΞ : Ξ.At v κ) (hb : 0 < b) (hH : 0 ≤ H) :
    let p := color s β C ℓ H P t M c A Y U w y Ξ
    p G.mother ≤ p Z ∧ p Z ≤ p G.mother + (𝔼 i, extra H w G i) := by
  obtain ⟨F,z,_,hz⟩ := share s A Y β C ℓ H U w
  let f (W : E → Band) := fun i => stack s (w i) (z i) W H
  have he (W : E → Band) : prepared s A Y β C ℓ H U w W = repaint F (f W) := funext (hz W)
  let x := reference (K := K) H w P t
  have hx (i) : extra H w G i = x G.mother i - x Z i := by
    unfold x reference extra
    ring
  dsimp only [color]
  rw [he G.mother,he Z]
  constructor
  · refine repaint_up M c F (f Z) (f G.mother) P t hb hΞ (x Z) (x G.mother) ?_ y
    intro L hL i
    rw [← hx i,(U i).mass]
    exact stack_fee G L s (w i) (z i) hH
  · simp only [hx]
    refine repaint_down M c F (f Z) (f G.mother) P t hΞ (x Z) (x G.mother) ?_ y
    intro L hL i
    exact stack_mono G L s (w i) (z i)

def activeCount (a : Path n → E → ℕ) := ∑ j, (univ.filter (fun e => 0 < a j e)).card

theorem weight_extra (a : E → ℕ) :
    Plain.weight a G.mother - Plain.weight a Z ≤
      (univ.filter (fun e => 0 < a e)).card * (4*h) := by
  rw [Plain.weight,Plain.weight,← sum_sub_distrib,← nsmul_eq_mul,← sum_const]
  exact Finset.sum_le_sum fun i _ => by rw [G.extra_exact i,add_sub_cancel_left]; exact G.extra_len i

theorem extra_le (hH : 0 ≤ H) (i : J → Row B) :
    extra H w G i ≤ H * (activeCount (w i) * (4*h)) := by
  refine mul_le_mul_of_nonneg_left ?_ hH
  rw [Plain.bands,Plain.bands,← sum_sub_distrib,activeCount,Nat.cast_sum,Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => weight_extra G (w i j)

include M in
theorem extra_bound (hH : 0 ≤ H) {D : ℝ} (hd : ∀ i, (activeCount (w i):ℝ) ≤ D) :
    (𝔼 i, extra H w G i) ≤ H * (D * (4*h)) := by
  let _ : Nonempty B := ⟨M.root⟩
  exact expect_le univ_nonempty fun i _ => (extra_le H w G hH i).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hd i)
      (mul_nonneg (by norm_num) G.pos.le)) hH)

end Goldbach.Arithmetic.Terminal.Batch
end
end FileGBReprice
