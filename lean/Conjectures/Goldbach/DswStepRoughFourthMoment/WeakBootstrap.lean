import Conjectures.Goldbach.DswStepRoughFourthMoment.MainAssembly
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakScale

section
-- WeakBootstrap
open Finset Polynomial Filter
open scoped Classical Topology
noncomputable section
namespace DSWWeak
lemma three_point (q v t z : ℝ) (hq : 1<q) (a H r j : ℕ)
    (htj : t≤j) (ht4 : t≤4*(H:ℝ)) (htr : t≤2*((a:ℝ)+H)-r)
    (h : z ≤ q^v * (1/q^j + 1/q^(4*H) + q^r/q^(2*(a+H)))) :
    z ≤ 3*q^(v-t) := by
  have hp : 0<q := by linarith
  have e1 (k : ℕ) : 1/q^k=q^(-(k:ℝ)) := by rw [Real.rpow_neg hp.le,Real.rpow_natCast,one_div]
  have e2 : q^r / q^(2*(a+H)) = q^((r:ℝ)-2*((a:ℝ)+H)) := by
    rw [Real.rpow_sub hp,Real.rpow_natCast,show 2*((a:ℝ)+H) = ((2*(a+H):ℕ):ℝ) by push_cast;ring,Real.rpow_natCast]
  have a1 : 1/q^j≤q^(-t) := e1 j ▸ Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)
  have a2 : 1/q^(4*H)≤q^(-t) := by rw [e1];apply Real.rpow_le_rpow_of_exponent_le hq.le;push_cast;linarith
  have a3 : q^r/q^(2*(a+H))≤q^(-t) := e2 ▸ Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)
  calc _ ≤ _ := h
       _ ≤ q^v*(q^(-t)+q^(-t)+q^(-t)) := by gcongr
       _ = 3*(q^v*q^(-t)) := by ring
       _ = _ := by rw [←Real.rpow_add hp];congr 2

lemma linear_cost (q δ : ℝ) (hq : 1<q) (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop, 3 * ((4*n+1:ℕ):ℝ) ≤ q^(δ*(n:ℝ)) := by
  let b := δ*Real.log q
  have hb : 0<b := mul_pos hδ (Real.log_pos hq)
  have h := ((isLittleO_pow_exp_pos_mul_atTop 1 hb).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).bound (show (0:ℝ)<1/15 by norm_num)
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n h hn
  have h' : (n:ℝ)≤1/15*Real.exp (b*(n:ℝ)) := by simpa [Function.comp_apply] using h
  have hz : (1:ℝ)≤n := by exact_mod_cast hn
  have hqpos : 0<q := by linarith
  rw [Real.rpow_def_of_pos hqpos]
  have eb : Real.log q*(δ*(n:ℝ))=b*n := by dsimp[b]; ring
  rw [eb]
  push_cast
  linarith

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]


theorem terminal_interval_of_weak (ψ : K→ℂ) (f : Polynomial K→ℂ) (b : K→ℂ)
    (a H n j : ℕ) (ds : Multiset ℕ) (v t : ℝ) (I : Finset ℕ)
    (hI : I ⊆ range (4*n+1)) (htj : t≤j) (ht4 : t≤4*(H:ℝ))
    (htr : ∀ r ∈ I, t≤2*((a:ℝ)+H)-r)
    (hweak : ∀ r∈I, DSWMain.K4 ψ f b a H ds r j ≤ (Fintype.card K:ℝ)^v*
      (1/(Fintype.card K:ℝ)^j+1/(Fintype.card K:ℝ)^(4*H)+(Fintype.card K:ℝ)^r/(Fintype.card K:ℝ)^(2*(a+H)))) :
    (∑ r ∈ I, DSWMain.K4 ψ f b a H ds r j) ≤ (3*((4*n+1:ℕ):ℝ))*(Fintype.card K:ℝ)^(v-t) := by
  let q : ℝ := Fintype.card K
  have hq : 1<q := by dsimp[q];exact_mod_cast (Fintype.one_lt_card (α:=K))
  calc _ ≤ ∑ _r ∈ I, 3*q^(v-t) := sum_le_sum (fun r hr => three_point q v t _ hq a H r j htj ht4 (htr r hr) (hweak r hr))
       _ = I.card*(3*q^(v-t)) := by simp
       _ ≤ (4*n+1:ℕ)*(3*q^(v-t)) := by
          gcongr
          exact (card_le_card hI).trans_eq (card_range _)
       _ = _ := by ring

lemma tau_le_j_large_r (a H r j : ℕ) (hr : 2*(a+H)≤r) :
    min (4*(H:ℝ)) (min (2*((a:ℝ)+H)-r) (max 0 ((r:ℝ)+H-a+j))) ≤ j := by
  have z : 2*((a:ℝ)+H)≤r := by exact_mod_cast hr
  exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))

lemma tau_le_j_zero_r (a H j : ℕ) (hh : H≤a) :
    min (4*(H:ℝ)) (min (2*((a:ℝ)+H)) (max 0 ((H:ℝ)-a+j))) ≤ j := by
  have h : (H:ℝ)≤a := by exact_mod_cast hh
  exact (min_le_right _ _).trans ((min_le_right _ _).trans (max_le (by positivity) (by linarith)))

end DSWWeak
end
end
