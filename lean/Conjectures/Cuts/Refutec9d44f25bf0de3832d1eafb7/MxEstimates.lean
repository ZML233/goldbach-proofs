import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxFreq
noncomputable section
open Finset Filter
open scoped Classical
namespace Mx
def fewHitsGoal : Prop := ∀ {Y H J : ℕ} (s : Hsmall Y H J) {t : ℝ} (hm : ¬ major Y t), 
 ((Icc 1 (4*H)).filter (hit Y J t)).card * Y^224 ≤ 10*H

def geomGoal : Prop := ∀ {Y H J : ℕ} (s : Hsmall Y H J) {t : ℝ} {k : ℕ} (hk : ¬ hit Y J t k), 
 ‖∑ j ∈ range (4*J+1), ph (k*(j*t))‖ ≤ 10 * (J:ℝ) / (Y:ℝ)^224

def majorCardGoal : Prop := ∀ {Y : ℕ} (hy : 10^10 ≤ Y), 
 ((range (Y^4801)).filter fun r => major Y (freq (Y^4801) r)).card ≤ Y^910

def periodicGoal : Prop := ∀ (A M p d : ℕ) (c : ℤ) (hp : p.Prime) (hd : 0 < d) (hpd : d < p), 
 ‖series (Ioc A M) (atom p) (c/(d:ℝ))‖ ≤ 2*(d:ℝ)

def abelGoal : Prop := ∀ (A p d : ℕ) (c : ℤ) (t : ℝ) (hd : 0 < d) (hh : ∀ M ∈ Icc A (4*A), ‖series (Ioc A M) (atom p) (c/(d:ℝ))‖ ≤ 2*(d:ℝ)), 
 ‖series (Ioc A (4*A)) (atom p) t‖ ≤ 2*(d:ℝ) + 100 * (A:ℝ) * |d*t - c|

def parseBoxGoal : Prop := ∀ (ha : parseGoal) {Y A B P Q : ℕ} (s : Scale Y A B P Q), 
 let N := Y^4801
 (N:ℝ) * sdev (box A B P Q) row (weight Y) = (∑ r ∈ range N, ‖vq B Q (freq N r)‖^2 * leftE Y A P (freq N r)) ∧
 (N:ℝ) * sdev (box A B P Q) col (weight Y) = (∑ r ∈ range N, ‖u Y A P (freq N r)‖^2 * rightE B Q (freq N r))

def parseUniqGoal : Prop := ∀ (ha : parseGoal) {Y A B P Q : ℕ} (s : Scale Y A B P Q)  (hx : ∀ a ∈ Ioc A (4*A), |x Y a| ≤ 10), 
 let N := Y^4801
 (∑ r ∈ range N, ‖vq B Q (freq N r)‖^2) ≤ (N:ℝ)*Y^4801 ∧
 (∑ r ∈ range N, ‖u Y A P (freq N r)‖^2) ≤ (N:ℝ)*Y^4801

end Mx
