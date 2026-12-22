import Mathlib
import Conjectures.Goldbach.RoughPrimitiveReflectedCharacterExpansion
import Conjectures.Goldbach.RoughLowConductorPeriodicTransfer
import Conjectures.Goldbach.RoughHyperbolicHighConductorTotal
import Conjectures.Goldbach.RoughFiniteProductFourierSeparation

namespace MX
open Finset
open scoped Classical
noncomputable section
def a (N u : ℕ) := Nat.gcd N u
def v (N u : ℕ) := u / a N u
def us (N U A : ℕ) := (Icc 1 U).filter fun u => a N u ≤ A
def L (N : ℕ) := 1 + Real.log N
def τ (n : ℕ) := (n.divisors.card : ℝ)
def FunOK (N : ℕ) (f : ℕ → ℂ) :=
  ∀ j ∈ Icc 1 N, ‖f j‖ + (∑ n ∈ Ico 1 N, ‖f (n+1) - f n‖) ≤ 1
def Coef (N : ℕ) (α β γ : ℕ → ℂ) :=
  ∀ j ∈ Icc 1 N, ‖α j‖ ≤ 1 ∧ ‖β j‖ ≤ 1 ∧ ‖γ j‖ ≤ 1
def R (N u q : ℕ) (f : ℕ → ℂ) :=
  (∑ n ∈ Ico 1 N, if u ∣ n ∧ q ∣ N-n then f n else 0) -
  (∑ n ∈ Ico 1 N, if u ∣ n ∧ n.Coprime q then f n else 0) / (q.totient : ℂ)
def S (N m q d : ℕ) (f χ : ℕ → ℂ) :=
  ∑ t ∈ Ico 1 N, if m*q*t < N ∧ t.Coprime d then χ t * f (N-m*q*t) else 0
def T (N m q d : ℕ) (f χ : ℕ → ℂ) :=
  if q.Coprime d then χ q * S N m q d f χ else 0
def cond (N B J K P g d e : ℕ) :=
  g*d ≤ J ∧ g*e ≤ K ∧ B*g*d*e ≤ P ∧ (B*g*d*e).Coprime N
def row (N B J K P : ℕ) (α β γ : ℕ → ℂ) (p : ℕ → ℕ → ℕ → Prop) (f : ℕ → ℂ) :=
  ∑ g ∈ Icc 1 N, ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N,
    if cond N B J K P g d e ∧ p g d e then α g * β d * γ e * f (B*g*d*e) else 0
def big (Y g d e : ℕ) := Y ≤ g*d ∨ Y ≤ g*e
def small (Y g d e : ℕ) := g*d < Y ∧ g*e < Y
abbrev Family (k : ℕ → ℕ) := (r : ℕ) → Fin (k r) → ℕ → ℂ
def Ch {k : ℕ → ℕ} (χ : Family k) :=
    k 1 = 0 ∧
      (∀ r : ℕ, 1 ≤ r →
        k r ≤ r ∧
        (∀ i j : Fin (k r), i ≠ j → ∃ n : ℕ, χ r i n ≠ χ r j n) ∧
        ∀ i : Fin (k r),
          χ r i 1 = 1 ∧
          (∀ m n : ℕ, χ r i (m*n) = χ r i m * χ r i n) ∧
          (∀ n : ℕ, χ r i (n+r) = χ r i n) ∧
          (∀ n : ℕ, Nat.Coprime n r → ‖χ r i n‖ = 1) ∧
          (∀ n : ℕ, ¬ Nat.Coprime n r → χ r i n = 0) ∧
          (∀ d : ℕ, 1 ≤ d → d ∣ r → d < r →
            ∃ a : ℕ, Nat.Coprime a r ∧ a % d = 1 % d ∧ χ r i a ≠ 1) ∧
          (∑ j ∈ Finset.Icc 1 r, χ r i j) = 0)
def Expansion {k : ℕ → ℕ} (χ : Family k) :=
    ∀ N u q : ℕ, 2 ≤ N → 1 ≤ u → 1 ≤ q → Nat.Coprime q N →
    ∀ F : ℕ → ℂ,
    let I := Finset.Ico 1 N
    let a := Nat.gcd N u
    let v := u / a
    let S := fun (d : ℕ) (f : ℕ → ℂ) =>
      ∑ t ∈ I, if a*q*t < N ∧ t.Coprime d then f t * F (N-a*q*t) else 0
    let P := S v (fun _ => 1) / (v.totient : ℂ)
    let C := (∑ j ∈ I, if u*j < N ∧ j.Coprime q then F (u*j) else 0) /
      (q.totient : ℂ)
    let T := ∑ r ∈ v.divisors, ∑ i : Fin (k r),
      if q.Coprime (v/r) then
        star (χ r i (N/a)) * χ r i q * S (v/r) (χ r i)
      else 0
    ((∑ n ∈ I, if u ∣ n ∧ q ∣ N-n then F n else 0) -
      (∑ n ∈ I, if u ∣ n ∧ n.Coprime q then F n else 0) / (q.totient : ℂ)) =
      (if u.Coprime q then P - C else 0) + T / (v.totient : ℂ)
def hi {k : ℕ → ℕ} (χ : Family k) (N A u : ℕ) (f : ℕ → ℂ) (q : ℕ) :=
  (∑ r ∈ (v N u).divisors.filter (fun r => A < r), ∑ i : Fin (k r),
    star (χ r i (N / a N u)) * T N (a N u) q (v N u / r) f (χ r i)) / ((v N u).totient : ℂ)
def W (N B H A U Y : ℕ) :=
  (A:ℝ)*Real.sqrt ((N:ℝ)*H/B) + (N:ℝ)/B * (1/(A:ℝ) + 1/Real.sqrt Y) +
    (U:ℝ)*Real.sqrt ((N:ℝ)/B)
end
end MX

namespace MX
open Finset
open scoped Classical
noncomputable section

def fill {k : ℕ → ℕ} (χ : Family k) (r : ℕ) (i : Fin r) (t : ℕ) :=
  if h : i.val < k r then χ r ⟨i.val,h⟩ t else 0

lemma fill_props {k : ℕ → ℕ} (χ : Family k) (hc : Ch χ) (r : ℕ) (hp : 1 ≤ r) (i : Fin r) :
    (∀ t, ‖fill χ r i t‖ ≤ 1) ∧ (∀ m n, fill χ r i (m*n) = fill χ r i m * fill χ r i n) ∧
    (∀ n, fill χ r i (n+r) = fill χ r i n) ∧ (∑ j ∈ Icc 1 r, fill χ r i j) = 0 := by
  by_cases h : i.val < k r
  · simp only [fill,dif_pos h]
    obtain ⟨_,hm,hp',hu,hz,_,hs⟩ := (hc.2 r hp).2.2 ⟨i.val,h⟩
    refine ⟨fun t => ?_,hm,hp',hs⟩
    by_cases ht : t.Coprime r
    · exact (hu t ht).le
    · rw [hz t ht,norm_zero];norm_num
  · simp [fill,h]

def principal (N u q : ℕ) (f : ℕ → ℂ) :=
    S N (a N u) q (v N u) f (fun _ => 1) / ((v N u).totient : ℂ) -
    (∑ j ∈ Ico 1 N, if u*j < N ∧ j.Coprime q then f (u*j) else 0) / (q.totient : ℂ)

def charge {k : ℕ → ℕ} (χ : Family k) (N A u : ℕ) (f : ℕ → ℂ) (q : ℕ) :=
    ‖principal N u q f‖ +
    (∑ r ∈ (v N u).divisors.filter (fun r => 2 ≤ r ∧ r ≤ A), ∑ i : Fin r,
       ‖S N (a N u) q (v N u/r) f (fill χ r i)‖) / ((v N u).totient : ℝ)

lemma charge_nn {k : ℕ → ℕ} (χ : Family k) (N A u : ℕ) (f : ℕ → ℂ) (q : ℕ) :
    0 ≤ charge χ N A u f q := by unfold charge; positivity

lemma low_one {k : ℕ → ℕ} (χ : Family k) (hc : Ch χ) (he : Expansion χ) (N A u q : ℕ)
    (hN : 2 ≤ N) (hu : 1 ≤ u) (hq : 1 ≤ q) (hqn : q.Coprime N) (f : ℕ → ℂ) :
    ‖R N u q f - hi χ N A u f q‖ ≤ if u.Coprime q then charge χ N A u f q else 0 := by
  let z := v N u
  let t := fun (r : ℕ) (i : Fin (k r)) => star (χ r i (N/a N u)) * T N (a N u) q (z/r) f (χ r i)
  let g := fun r => ∑ i, t r i
  have eq : R N u q f = (if u.Coprime q then principal N u q f else 0) +
      (∑ r ∈ z.divisors, g r) / (z.totient : ℂ) := by
    refine (he N u q hN hu hq hqn f).trans ?_
    dsimp only
    congr 2
    refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => ?_
    dsimp only [t,T,z,v,a,S]
    split <;> simp [mul_assoc]
  have ee : R N u q f - hi χ N A u f q = (if u.Coprime q then principal N u q f else 0) +
      (∑ r ∈ z.divisors.filter (fun r => r ≤ A), g r) / (z.totient : ℂ) := by
    rw [eq,← sum_filter_add_sum_filter_not z.divisors (fun r => r ≤ A) g]
    simp only [not_le,add_div]
    change _ + (_ + _) - (∑ r ∈ z.divisors.filter (fun r => A < r), g r) / (z.totient : ℂ) = _
    abel
  rw [ee]
  have hn (r : ℕ) (hr : r ∈ z.divisors) (i : Fin (k r)) (j : ℕ) : ‖χ r i j‖ ≤ 1 := by
    obtain ⟨_,_,_,hh,hz,_⟩ := (hc.2 r (Nat.pos_of_mem_divisors hr)).2.2 i
    by_cases h : j.Coprime r
    · exact (hh j h).le
    · simp [hz j h]
  by_cases h : u.Coprime q
  · rw [if_pos h,if_pos h]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_div,Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (norm_sum_le _ _).trans
    rw [sum_filter, sum_filter]
    refine sum_le_sum fun r hr => ?_
    have rp := Nat.pos_of_mem_divisors hr
    by_cases r1 : r = 1
    · have kn : k r = 0 := r1.symm ▸ hc.1
      haveI : IsEmpty (Fin (k r)) := by rw [kn];infer_instance
      have hr0 : g r = 0 := by simp [g]
      rw [hr0];simp [r1]
    by_cases hrA : r ≤ A
    · rw [if_pos hrA,if_pos (show 2 ≤ r ∧ r ≤ A from ⟨by omega,hrA⟩)]
      refine (norm_sum_le _ _).trans ?_
      let e : Fin (k r) ↪ Fin r := Fin.castLEEmb (hc.2 r rp).1
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.map e))
        (fun _ _ _ => norm_nonneg _))
      rw [sum_map]
      refine sum_le_sum fun i _ => ?_
      have ef : fill χ r (e i) = χ r i := by
        funext n
        simp [fill,e,i.isLt]
      rw [ef]
      dsimp only [t,T]
      split
      · rw [norm_mul,norm_star,norm_mul]
        exact (mul_le_of_le_one_left (by positivity) (hn r hr i _)).trans
          (mul_le_of_le_one_left (norm_nonneg _) (hn r hr i _))
      · simp
    · simp [hrA]
  · rw [if_neg h,if_neg h]
    have mm : (∑ r ∈ z.divisors.filter (fun r => r ≤ A), g r) = 0 := by
      refine sum_eq_zero fun r hr => sum_eq_zero fun i _ => ?_
      have hd := Nat.dvd_of_mem_divisors (mem_filter.mp hr).1
      unfold t T
      split
      next h1 =>
        have h2 : ¬q.Coprime r := by
          intro h2
          have hz : q.Coprime z := by rw [← Nat.mul_div_cancel' hd];exact h2.mul_right h1
          have ha := hqn.coprime_dvd_right (Nat.gcd_dvd_left N u)
          exact h (by simpa only [a,z,v,Nat.mul_div_cancel' (Nat.gcd_dvd_right N u)] using (ha.mul_right hz).symm)
        rw [((hc.2 r (Nat.pos_of_mem_divisors (mem_filter.mp hr).1)).2.2 i).2.2.2.2.1 q h2]
        simp
      next => simp
    rw [mm];simp
end
end MX

namespace MX
open Finset
open scoped Classical
noncomputable section

lemma mult (N B q : ℕ) (hb : 1 ≤ B) (hq : 1 ≤ q) :
    (∑ g ∈ Icc 1 N, ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N,
       if B*g*d*e = q then (1:ℝ) else 0) ≤ τ q^2 := by
  have cnt : (∑ g ∈ Icc 1 N, if g ∣ q then (1:ℝ) else 0) ≤ τ q := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr (card_le_card fun g hg =>
      Nat.mem_divisors.mpr ⟨(mem_filter.mp hg).2,by omega⟩)
  rw [sq]
  have nn : 0 ≤ τ q := by unfold τ;positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right cnt nn)
  rw [sum_mul]
  refine sum_le_sum fun g hg => ?_
  by_cases h : g ∣ q
  swap
  · rw [if_neg h,zero_mul]
    apply le_of_eq
    refine sum_eq_zero fun d _ => sum_eq_zero fun e _ => if_neg fun eq => h ?_
    rw [← eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left g B) d) e
  rw [if_pos h,one_mul]
  refine le_trans (sum_le_sum fun d hd => ?_) cnt
  by_cases h' : d ∣ q
  swap
  · rw [if_neg h']
    apply le_of_eq
    refine sum_eq_zero fun e _ => if_neg fun eq => h' ?_
    rw [← eq]
    exact dvd_mul_of_dvd_left (dvd_mul_left d (B*g)) e
  rw [if_pos h',← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hm : 0 < B*g*d := Nat.mul_pos (Nat.mul_pos hb (mem_Icc.mp hg).1) (mem_Icc.mp hd).1
  have hcard : ((Icc 1 N).filter fun e => B*g*d*e = q).card ≤ 1 :=
    Finset.card_le_one.mpr fun i hi j hj => Nat.eq_of_mul_eq_mul_left hm
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  exact_mod_cast hcard

lemma row_est (N B J K P Q : ℕ) (α β γ : ℕ → ℂ) (p : ℕ → ℕ → ℕ → Prop)
    (D : ℕ → ℂ) (w : ℕ → ℝ) (hb : 1 ≤ B) (hp : P ≤ Q)
    (hc : Coef N α β γ) (hw : ∀ q, 0 ≤ w q)
    (hd : ∀ q, 1 ≤ q → q.Coprime N → ‖D q‖ ≤ w q) :
    ‖row N B J K P α β γ p D‖ ≤ ∑ q ∈ Icc 1 Q, τ q^2 * w q := by
  let L := Icc 1 N
  let T := fun q g d e : ℕ => (if B*g*d*e = q then (1:ℝ) else 0) * w q
  have eg (q : ℕ) (hq : q ∈ Icc 1 Q) :
      (∑ g ∈ L, ∑ d ∈ L, ∑ e ∈ L, T q g d e) ≤ τ q^2 * w q := by
    unfold T
    simp only [← sum_mul]
    exact mul_le_mul_of_nonneg_right (mult N B q hb (mem_Icc.mp hq).1) (hw q)
  refine le_trans ?_ (sum_le_sum eg)
  conv_rhs => rw [sum_comm]
  refine (norm_sum_le _ _).trans (sum_le_sum fun g hg => ?_)
  conv_rhs => rw [sum_comm]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d hd' => ?_)
  conv_rhs => rw [sum_comm]
  refine (norm_sum_le _ _).trans (sum_le_sum fun e he => ?_)
  split
  next h =>
    have hh := h.1
    have hq : 1 ≤ B*g*d*e := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hb (mem_Icc.mp hg).1)
      (mem_Icc.mp hd').1) (mem_Icc.mp he).1
    unfold T
    rw [sum_eq_single_of_mem (B*g*d*e) (mem_Icc.mpr ⟨hq,hh.2.2.1.trans hp⟩)
       (fun q _ neq => by simp [Ne.symm neq]),if_pos rfl,one_mul]
    rw [norm_mul,norm_mul,norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hd _ hq hh.2.2.2)
    exact mul_le_one₀ (mul_le_one₀ (hc _ hg).1 (norm_nonneg _) (hc _ hd').2.1)
      (norm_nonneg _) (hc _ he).2.2
  next =>
    rw [norm_zero]
    exact sum_nonneg fun q _ => mul_nonneg (by split <;> norm_num) (hw q)
end
end MX

namespace MX
open Finset
open scoped Classical
noncomputable section
def Low : Prop := (by
  classical
  exact
    let τ := fun m : ℕ => (m.divisors.card : ℝ)
    ∀ N Q U A : ℕ, 2 ≤ N → Q ∈ Finset.Icc 1 N →
      U ∈ Finset.Icc 1 N → A ∈ Finset.Icc 1 N →
    ∀ (χ : (r : ℕ) → Fin r → ℕ → ℂ) (F : ℕ → ℕ → ℂ),
      (∀ r ∈ Finset.Icc 2 A, ∀ i : Fin r,
        (∀ n : ℕ, ‖χ r i n‖ ≤ 1) ∧
        (∀ m n : ℕ, χ r i (m*n) = χ r i m * χ r i n) ∧
        (∀ n : ℕ, χ r i (n+r) = χ r i n) ∧
        (∑ j ∈ Finset.Icc 1 r, χ r i j) = 0) →
      (∀ u ∈ Finset.Icc 1 U, ∀ j ∈ Finset.Icc 1 N,
        ‖F u j‖ + (∑ n ∈ Finset.Ico 1 N, ‖F u (n+1) - F u n‖) ≤ τ u ^ 2) →
    let I := Finset.Ico 1 N
    let a := fun u : ℕ => Nat.gcd N u
    let v := fun u : ℕ => u / a u
    let T := fun (u q d : ℕ) (f : ℕ → ℂ) =>
      ∑ t ∈ I, if a u * q * t < N ∧ t.Coprime d then
        f t * F u (N - a u * q * t) else 0
    let P := fun u q : ℕ =>
      T u q (v u) (fun _ => 1) / ((v u).totient : ℂ)
    let C := fun u q : ℕ =>
      (∑ k ∈ I, if u*k < N ∧ k.Coprime q then F u (u*k) else 0) /
        (q.totient : ℂ)
    let D := fun u q : ℕ =>
      (∑ r ∈ (v u).divisors.filter (fun r : ℕ => 2 ≤ r ∧ r ≤ A),
        ∑ i : Fin r, ‖T u q (v u / r) (χ r i)‖) / ((v u).totient : ℝ)
    (∑ u ∈ (Finset.Icc 1 U).filter (fun u : ℕ => a u ≤ A),
      ∑ q ∈ (Finset.Icc 1 Q).filter (fun q : ℕ => u.Coprime q),
        τ q ^ 2 * (‖P u q - C u q‖ + D u q)) ≤
      4 * ((Q : ℝ) * (A : ℝ)^3 + U) * (1 + Real.log N)^25)
lemma low_bound (low : Low) {k : ℕ → ℕ} (χ : Family k) (hc : Ch χ) (he : Expansion χ)
    (N Q U A B Y : ℕ) (hN : 2≤N) (hQ : Q∈Icc 1 N) (hU : U∈Icc 1 N)
    (hA : A∈Icc 1 N) (hB : 1≤ B) (α β γ : ℕ → ℂ) (F : ℕ → ℕ → ℂ)
    (J K P : ℕ → ℕ) (hcoef : Coef N α β γ) (hp : ∀ u∈Icc 1 U, P u ≤ Q)
    (hf : ∀u∈Icc 1 U, FunOK N (F u)) :
    (∑ u ∈ us N U A, ‖row N B (J u) (K u) (P u) α β γ (big Y)
      (fun q => R N u q (F u) - hi χ N A u (F u) q)‖) ≤ 4*((Q:ℝ)*A^3+U)*L N ^25 := by
  have ht (u :ℕ) (hu:u∈Icc 1 U) : 1 ≤ τ u := by
    unfold τ
    exact_mod_cast (Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,Nat.ne_of_gt (mem_Icc.mp hu).1⟩⟩ : 1≤u.divisors.card)
  refine le_trans ?_ (low N Q U A hN hQ hU hA (fill χ) F
    (fun r hr i => fill_props χ hc r (by have := (mem_Icc.mp hr).1;omega) i)
    (fun u hu j hj => (hf u hu j hj).trans (one_le_pow₀ (ht u hu))))
  refine sum_le_sum fun u hu => ?_
  have hui := (mem_filter.mp hu).1
  let w := fun q : ℕ => if u.Coprime q then charge χ N A u (F u) q else 0
  refine (row_est N B (J u) (K u) (P u) Q α β γ (big Y)
    (fun q => R N u q (F u) - hi χ N A u (F u) q) w hB (hp u hui) hcoef
    (fun q => by unfold w; split;exact charge_nn ..; exact le_rfl)
    (fun q hq hqn => low_one χ hc he N A u q hN (mem_Icc.mp hui).1 hq hqn (F u))).trans ?_
  change _ ≤ ∑ q ∈ (Icc 1 Q).filter (fun q => u.Coprime q), τ q ^2 * charge χ N A u (F u) q
  rw [sum_filter]
  apply sum_le_sum
  intro q _
  simp only [w, mul_ite, mul_zero,le_refl]
end
end MX

namespace MX
noncomputable section
open Finset
open scoped Classical

def kernel (N m B d : ℕ) (χ f : ℕ → ℂ) (j : ℕ) :=
  if B.Coprime d ∧ m*B*j<N then χ B * f (N-m*B*j) / 2 else 0

theorem kernel_ok (N m B d : ℕ) (χ f : ℕ → ℂ) (hN : 2 ≤ N) (hm : 1 ≤ m) (hB : 1 ≤ B)
    (hχ : ‖χ B‖ ≤ 1) (hf : FunOK N f) : FunOK (N^2) (kernel N m B d χ f) := by
  intro j hj
  by_cases h : B.Coprime d
  swap
  · simp [kernel,h]
  let g := fun i : ℕ => if i = 0 then (0:ℂ) else f i
  let dlt := fun i => ‖g (i+1) - g i‖
  let D := fun n => ∑ i ∈ range n, dlt i
  let loc := fun i => N-m*B*i
  have hpos (i) : 0 ≤ D i := sum_nonneg fun k _ => norm_nonneg _
  have D1 : D N ≤ 1 := by
    unfold D
    rw [← sum_range_add_sum_Ico dlt (show 1 ≤ N by omega),sum_range_one]
    have e : dlt 0 = ‖f 1‖ := by simp [dlt,g]
    rw [e]
    refine le_trans (add_le_add le_rfl (sum_le_sum fun i hi => ?_)) (hf 1 (mem_Icc.mpr ⟨le_rfl,by omega⟩))
    have hi' := (mem_Ico.mp hi).1
    simp [dlt,g,show i ≠ 0 by omega]
  have hl (p q : ℕ) (hp : p ≤ q) : ‖g q - g p‖ ≤ D q - D p := by
    unfold D
    rw [← sum_Ico_sub g hp,← sum_range_add_sum_Ico dlt hp]
    exact (norm_sum_le _ _).trans (by simp [dlt])
  have hval (i) : kernel N m B d χ f i = χ B * g (loc i) / 2 := by
    by_cases hi : m*B*i<N
    · simp [kernel,h,hi,g,loc,Nat.sub_ne_zero_of_lt hi]
    · simp [kernel,h,hi,g,loc,Nat.sub_eq_zero_of_le (not_lt.mp hi)]
  have ht : (∑ i ∈ Ico 1 (N^2), ‖kernel N m B d χ f (i+1) - kernel N m B d χ f i‖) ≤ 1/2 := by
    calc
      _ ≤ ∑ i ∈ Ico 1 (N^2), (D (loc i) - D (loc (i+1))) / 2 := by
        refine sum_le_sum fun i _ => ?_
        rw [hval,hval,← sub_div,← mul_sub,norm_div,Complex.norm_ofNat,norm_mul,norm_sub_rev]
        exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _) hχ).trans
          (hl _ _ (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.le_succ i)) _))) (by norm_num)
      _ ≤ _ := by
        rw [← sum_div]
        have e := sum_Ico_sub (fun i => D (loc i)) (show 1 ≤ N^2 by exact one_le_pow₀ (by omega))
        have k := (norm_nonneg _).trans (hl (loc 1) N (Nat.sub_le _ _))
        simp only [sum_sub_distrib] at e ⊢
        linarith [hpos (loc (N^2))]
  have hj' : ‖kernel N m B d χ f j‖ ≤ 1/2 := by
    rw [hval,norm_div,Complex.norm_ofNat,norm_mul]
    refine div_le_div_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _) hχ).trans ?_) (by norm_num)
    by_cases e : loc j = 0
    · simp [g,e]
    rw [show g (loc j) = f (loc j) by simp [g,e]]
    exact (le_add_of_nonneg_right (sum_nonneg fun i _ => norm_nonneg _)).trans
      (hf _ (mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr e,Nat.sub_le _ _⟩))
  linarith
end
end MX

noncomputable section
namespace MXBi
open Finset
open scoped Classical
def period (N : ℕ) := ⌈6 * (N : ℝ) ^ 6 * Real.log N⌉₊ + 1
def idx (N v : ℕ) := ⌊(N : ℝ) ^ 6 * Real.log v⌋₊
def phase (N r v : ℕ) :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (idx N v : ℂ) / (period N : ℂ))
def env (N r : ℕ) : ℝ := 4 / (1 + (min r (period N - r) : ℝ))
def Sep : Prop :=
    ∀ (N k : ℕ), 2 ≤ N → 1 ≤ k → k ≤ 4 →
      ∀ F : ℕ → ℂ,
        (∀ n ∈ Finset.Icc 1 (N ^ k),
          ‖F n‖ + (∑ m ∈ Finset.Ico 1 (N ^ k), ‖F (m + 1) - F m‖) ≤ 1) →
        ∃ a : ℕ → ℂ,
          (∀ r ∈ Finset.range (period N),
            ‖a r‖ ≤ 4 / (1 + (min r (period N - r) : ℝ))) ∧
          ∀ v : Fin k → ℕ, (∀ i, 1 ≤ v i ∧ v i ≤ N) →
            F (∏ i, v i) =
              ∑ r ∈ Finset.range (period N), a r * ∏ i, phase N r (v i)
lemma phase_norm (N l m : ℕ) : ‖phase N l m‖ = 1 := by
  rw [phase,Complex.norm_exp]
  simp [Complex.div_re,Complex.mul_re,Complex.mul_im]

end MXBi
end
namespace MXBi
open Finset Real
lemma freq (N : ℕ) (hN : 2 ≤ N) :
    let p := ⌈6 * (N : ℝ) ^ 6 * Real.log N⌉₊ + 1
    (∑ r ∈ Finset.range p, 4 / (1 + (min r (p-r):ℝ))) ≤ 1000 * (1 + Real.log N) := by
  intro p
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hl : 0 ≤ log (N:ℝ) := log_nonneg (by linarith)
  have hp : 0 < (p:ℝ) := by unfold p; positivity
  have hu : (p:ℝ) ≤ (N:ℝ)^10 := by
    have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ 6 * (N:ℝ)^6 * log N)
    have he : 8 ≤ (N:ℝ)^3 := by exact_mod_cast (show 8 ≤ N^3 from Nat.pow_le_pow_left hN 3)
    have h7 : 1 ≤ (N:ℝ)^7 := one_le_pow₀ (by linarith)
    unfold p
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (log_le_self (by positivity : 0 ≤ (N:ℝ))) (by positivity : 0 ≤ 6*(N:ℝ)^6),
      mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (N:ℝ)^7)]
  let w (i : ℕ) := ((i:ℝ)+1)⁻¹
  have hw : ∑ i ∈ range p, w i ≤ 1 + 10 * log N := by
    have he := harmonic_le_one_add_log p
    simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Nat.cast_add,Nat.cast_one] at he
    have hlog := log_le_log hp hu
    rw [log_pow] at hlog
    norm_num at hlog
    exact he.trans (by linarith)
  have he (i : ℕ) (hi : i ∈ range p) :
      4 / (1 + (min i (p-i) : ℝ)) ≤ 4 * (w i + w (p-1-i)) := by
    have hip := mem_range.mp hi
    have hpos : 0 ≤ w i := by unfold w; positivity
    have hpos' : 0 ≤ w (p-1-i) := by unfold w; positivity
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rcases le_total (i:ℝ) ((p:ℝ)-i) with l|l
    · rw [min_eq_left l,add_comm 1]
      exact le_add_of_nonneg_right hpos'
    · rw [min_eq_right l]
      apply le_add_of_nonneg_of_le hpos
      unfold w
      rw [← one_div, ← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      have hcast : ((p-1-i:ℕ):ℝ) ≤ (p:ℝ)-i := by
        rw [← Nat.cast_sub hip.le]
        exact_mod_cast (show p-1-i ≤ p-i by omega)
      linarith
  apply le_trans (sum_le_sum he)
  rw [← mul_sum,sum_add_distrib,sum_range_reflect]
  linarith
end MXBi

namespace MX
open Finset
noncomputable section
open scoped Classical
def shell (T n : ℕ) : ℂ := if n ≤ T then 1/2 else 0
lemma shell_ok (T K : ℕ) : FunOK K (shell T) := by
  intro j hj
  have h : ‖shell T j‖ ≤ 1/2 := by unfold shell;split <;> norm_num
  have ha : (∑ n ∈ Ico 1 K, ‖shell T (n+1) - shell T n‖) ≤ 1/2 := by
    refine le_trans (sum_le_sum (g := fun n => if n = T then (1/2:ℝ) else 0) ?_) ?_
    swap
    · rw [sum_ite_eq']
      split <;> norm_num
    intro b _
    split
    next h => subst b; norm_num [shell]
    next hb =>
      rcases lt_or_gt_of_ne hb with h'|h'
      · simp [shell,show b+1 ≤ T by omega,h'.le]
      · simp [shell,show ¬b+1 ≤ T by omega,not_le.mpr h']
  linarith

def periodI (N : ℕ) := range (MXBi.period N)
def coefB (N i : ℕ) := 2 * MXBi.env N i
def FreqOK (N : ℕ) (a : ℕ → ℂ) := ∀ i ∈ periodI N, ‖a i‖ ≤ coefB N i
lemma cut_three (hs : MXBi.Sep) {N : ℕ} (hN : 2 ≤ N) (T : ℕ) :
    ∃ a, FreqOK N a ∧ ∀ g ∈ Icc 1 N, ∀ d ∈ Icc 1 N, ∀ e ∈ Icc 1 N,
    (if g*d*e ≤ T then (1:ℂ) else 0) = ∑ r ∈ periodI N,
      a r * MXBi.phase N r g * MXBi.phase N r d * MXBi.phase N r e := by
  obtain ⟨a,ha,he⟩ := hs N 3 hN (by decide) (by decide) (shell T) (shell_ok T _)
  refine ⟨fun r => 2*a r,fun r hr => ?_,?_⟩
  · rw [norm_mul,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (ha r hr) (by norm_num)
  intro g hg d hd e he'
  have hh := he ![g,d,e] (by
    intro i
    fin_cases i
    · exact mem_Icc.mp hg
    · exact mem_Icc.mp hd
    · exact mem_Icc.mp he')
  simp [Fin.prod_univ_succ,← mul_assoc] at hh
  calc
    _ = 2 * shell T (g*d*e) := by unfold shell; split <;> norm_num
    _ = _ := by
      rw [hh,mul_sum]
      exact sum_congr rfl fun r _ => by ring
lemma cut_two (hs : MXBi.Sep) {N : ℕ} (hN : 2 ≤ N) (T : ℕ) :
    ∃ a, FreqOK N a ∧ ∀ g ∈ Icc 1 N, ∀ d ∈ Icc 1 N,
    (if g*d ≤ T then (1:ℂ) else 0) = ∑ r ∈ periodI N,
      a r * MXBi.phase N r g * MXBi.phase N r d := by
  obtain ⟨a,ha,he⟩ := cut_three hs hN T
  refine ⟨fun r => a r * MXBi.phase N r 1,fun r hr => ?_,?_⟩
  · rw [norm_mul,MXBi.phase_norm,mul_one]; exact ha r hr
  intro g hg d hd
  have hh := he g hg d hd 1 (mem_Icc.mpr ⟨le_rfl,by omega⟩)
  rw [mul_one] at hh
  exact hh.trans (sum_congr rfl fun r _ => by ring)
end
end MX

namespace MX
open Finset
open scoped Classical
noncomputable section
abbrev Trio := ℕ × ℕ × ℕ
def grid (N : ℕ) := Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N)
def cube (N : ℕ) := periodI N ×ˢ (periodI N ×ˢ periodI N)
def major (N : ℕ) (l : Trio) := coefB N l.1 * coefB N l.2.1 * coefB N l.2.2
lemma cb_nn (N i : ℕ) (hi : i ∈ periodI N) : 0 ≤ coefB N i := by
  unfold coefB MXBi.env
  have h : (0:ℝ) ≤ (MXBi.period N:ℝ)-i := sub_nonneg.mpr (Nat.cast_le.mpr (mem_range.mp hi).le)
  positivity
lemma major_nn (N : ℕ) (l : Trio) (hl : l ∈ cube N) : 0 ≤ major N l := by
  obtain ⟨hi,hjk⟩ := mem_product.mp hl
  obtain ⟨hj,hk⟩ := mem_product.mp hjk
  exact mul_nonneg (mul_nonneg (cb_nn _ _ hi) (cb_nn _ _ hj)) (cb_nn _ _ hk)
set_option maxHeartbeats 1000000 in
lemma major_sum (N : ℕ) (hN : 2 ≤ N) :
    (∑ l ∈ cube N, major N l) ≤ (2000*L N)^3 := by
  have h : (∑ i ∈ periodI N, coefB N i) ≤ 2000 * L N := by
    unfold coefB
    rw [← mul_sum]
    change 2 * (∑ r ∈ range (MXBi.period N), MXBi.env N r) ≤ _
    have h' : (∑ r ∈ range (MXBi.period N), MXBi.env N r) ≤ 1000 * L N := MXBi.freq N hN
    linarith
  refine le_trans ?_ (pow_le_pow_left₀ (sum_nonneg fun i hi => cb_nn _ _ hi) h 3)
  simp only [cube,major,sum_product,← mul_sum,← sum_mul]
  exact le_of_eq (by ring)

def twistA (N : ℕ) (l : Trio) (α : ℕ → ℂ) (g : ℕ) :=
  α g * MXBi.phase N l.1 g * MXBi.phase N l.2.1 g * MXBi.phase N l.2.2 g
def twistB (N i j : ℕ) (β : ℕ → ℂ) (d : ℕ) := β d * MXBi.phase N i d * MXBi.phase N j d
def pureRow (N B Y H : ℕ) (α β γ f : ℕ → ℂ) :=
  ∑ g ∈ Icc 1 N, ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N,
    if Y ≤ g*d ∧ g*d ≤ H ∧ (B*g*d*e).Coprime N then α g * β d * γ e * f (B*g*d*e) else 0
def twistRow (N B Y H : ℕ) (α β γ f : ℕ → ℂ) (l : Trio) :=
  pureRow N B Y H (twistA N l α) (twistB N l.1 l.2.2 β) (twistB N l.2.1 l.2.2 γ) f

lemma twist_coef {N : ℕ} {α β γ : ℕ → ℂ} (hc : Coef N α β γ) (l : Trio) :
    Coef N (twistA N l α) (twistB N l.1 l.2.2 β) (twistB N l.2.1 l.2.2 γ) := by
  intro i hi
  simpa only [twistA,twistB,norm_mul,MXBi.phase_norm,mul_one] using hc i hi

set_option maxHeartbeats 2000000 in
lemma expand_row (hs : MXBi.Sep) {N : ℕ} (hN : 2 ≤ N) (B Y H J K P : ℕ)
    (hB : 1 ≤ B) (hJ : J ≤ H) (α β γ f : ℕ → ℂ) :
    ‖row N B J K P α β γ (fun g d _ => Y ≤ g*d) f‖ ≤
      ∑ l ∈ cube N, major N l * ‖twistRow N B Y H α β γ f l‖ := by
  obtain ⟨a,ha,ea⟩ := cut_two hs hN J
  obtain ⟨b,hb,eb⟩ := cut_two hs hN K
  obtain ⟨c,hc,ec⟩ := cut_three hs hN (P/B)
  let w (l : Trio) := a l.1 * b l.2.1 * c l.2.2
  have eq : row N B J K P α β γ (fun g d _ => Y ≤ g*d) f =
      ∑ l ∈ cube N, w l * twistRow N B Y H α β γ f l := by
    unfold row twistRow pureRow
    simp only [mul_sum]
    conv_rhs =>
      rw [sum_comm]
    refine sum_congr rfl fun g hg => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun d hd => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun e he => ?_
    have hdiv : g*d*e ≤ P/B ↔ B*g*d*e ≤ P := by
      rw [Nat.le_div_iff_mul_le hB]
      congr 1
      ring
    by_cases h : Y ≤ g*d ∧ g*d ≤ H ∧ (B*g*d*e).Coprime N
    · simp only [if_pos h]
      calc
        _ = (if g*d ≤ J then (1:ℂ) else 0) * (if g*e ≤ K then (1:ℂ) else 0) *
            (if g*d*e ≤ P/B then (1:ℂ) else 0) * (α g * β d * γ e * f (B*g*d*e)) := by
          by_cases h1 : g*d ≤ J
          · by_cases h2 : g*e ≤ K
            · by_cases h3 : B*g*d*e ≤ P
              · rw [if_pos ⟨⟨h1,h2,h3,h.2.2⟩,h.1⟩,if_pos h1,if_pos h2,if_pos (hdiv.mpr h3)]
                ring
              · rw [if_neg (fun hh => h3 hh.1.2.2.1),if_neg (mt hdiv.mp h3)]
                ring
            · rw [if_neg (fun hh => h2 hh.1.2.1),if_neg h2]
              ring
          · rw [if_neg (fun hh => h1 hh.1.1),if_neg h1]
            ring
        _ = _ := by
          rw [ea g hg d hd, eb g hg e he, ec g hg d hd e he]
          simp only [cube,sum_product]
          rw [sum_mul,sum_mul,sum_mul]
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum,sum_mul]
          conv_rhs => rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          rw [mul_sum,sum_mul,sum_mul]
          refine sum_congr rfl fun k _ => ?_
          unfold twistA twistB w
          ring
    · have hh : ¬ (cond N B J K P g d e ∧ Y ≤ g*d) :=
        fun hh => h ⟨hh.2,hh.1.1.trans hJ,hh.1.2.2.2⟩
      simp [h,hh]
  rw [eq]
  refine (norm_sum_le _ _).trans (sum_le_sum fun l hl => ?_)
  obtain ⟨hi,hjk⟩ := mem_product.mp hl
  obtain ⟨hj,hk⟩ := mem_product.mp hjk
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold w major
  rw [norm_mul,norm_mul]
  exact mul_le_mul (mul_le_mul (ha _ hi) (hb _ hj) (norm_nonneg _) (cb_nn _ _ hi)) (hc _ hk)
    (norm_nonneg _) (mul_nonneg (cb_nn _ _ hi) (cb_nn _ _ hj))
end
end MX

namespace MX
open Finset
noncomputable section
def conv (f g : ℕ → ℂ) (n : ℕ) := ∑ d ∈ n.divisors,f d*g (n/d)
lemma conv_bound {N : ℕ} {f g : ℕ → ℂ} (hf : ∀ i ∈ Icc 1 N, ‖f i‖ ≤ 1) (hg : ∀ i ∈ Icc 1 N, ‖g i‖ ≤ 1) (n : ℕ) (hn : n ∈ Icc 1 N) : ‖conv f g n‖ ≤ τ n := by
  obtain ⟨pn,ln⟩ := mem_Icc.mp hn
  refine (norm_sum_le _ _).trans ?_
  apply le_trans (b := ∑ _d ∈ n.divisors, (1:ℝ))
  · apply sum_le_sum
    intro d hd
    have h := (Nat.mem_divisors.mp hd).1
    have pd := Nat.pos_of_dvd_of_pos h pn
    have ld := Nat.le_of_dvd pn h
    rw [norm_mul]
    exact mul_le_one₀ (hf d (mem_Icc.mpr ⟨pd,ld.trans ln⟩)) (norm_nonneg _) (hg _ (mem_Icc.mpr ⟨Nat.div_pos ld pd,(Nat.div_le_self _ _).trans ln⟩))
  · simp [τ]
lemma conv_sum (N : ℕ) (f g h : ℕ → ℂ) (hh : ∀ i, N < i → h i = 0) : (∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, f d * g e * h (d*e)) = ∑ n ∈ Icc 1 N, conv f g n * h n := by
  simp only [conv, sum_mul]
  rw [← sum_product', sum_sigma']
  symm
  apply sum_bij_ne_zero (fun x _ _ => (x.2,x.1/x.2))
  · rintro ⟨n,d⟩ hx _
    obtain ⟨hn,hd⟩ := mem_sigma.mp hx
    obtain ⟨pn,ln⟩ := mem_Icc.mp hn
    have hdn := (Nat.mem_divisors.mp hd).1
    have pd := Nat.pos_of_dvd_of_pos hdn pn
    have ld := Nat.le_of_dvd pn hdn
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨pd,ld.trans ln⟩,mem_Icc.mpr ⟨Nat.div_pos ld pd,(Nat.div_le_self _ _).trans ln⟩⟩
  · rintro ⟨n,d⟩ hn _ ⟨m,e⟩ hm _ he
    have en := Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_sigma.mp hn).2).1
    have em := Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_sigma.mp hm).2).1
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,he⟩ := he
    have eq : n = m := en.symm.trans ((congrArg (d * ·) he).trans em)
    subst m
    rfl
  · rintro ⟨d,e⟩ hx hz
    obtain ⟨hd,he⟩ := mem_product.mp hx
    have pd := (mem_Icc.mp hd).1
    have pp : 0 < d*e := Nat.mul_pos pd (mem_Icc.mp he).1
    have le : d*e ≤ N := by
      by_contra! hgt
      exact hz (by simp [hh _ hgt])
    refine ⟨⟨d*e,d⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨pp,le⟩,Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,pp.ne'⟩⟩,?_,?_⟩
    · simpa [Nat.mul_div_cancel_left _ pd] using hz
    · simp [Nat.mul_div_cancel_left _ pd]
  · rintro ⟨n,d⟩ hx _
    have en : d*(n/d)=n := Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_sigma.mp hx).2).1
    simp [en]
end
end MX

namespace MX
open Finset
noncomputable section
open scoped Classical
def mask (N B : ℕ) (α : ℕ → ℂ) (g : ℕ) :=
  if (B*g).Coprime N then α g else 0
def kt (N m B d : ℕ) (χ f : ℕ → ℂ) (j : ℕ) :=
  if j.Coprime d then χ j * kernel N m B d χ f j else 0
lemma kt_zero {N m B : ℕ} (hm : 1 ≤ m) (hB : 1 ≤ B) (d : ℕ) (χ f : ℕ → ℂ) {j : ℕ}
    (hj : N / (m*B) < j) : kt N m B d χ f j = 0 := by
  have hn : ¬m*B*j < N := not_lt.mpr
    (le_of_lt ((Nat.div_lt_iff_lt_mul (show 0 < m*B by positivity)).mp hj |>.trans_eq (mul_comm _ _)))
  simp [kt,kernel,hn]

lemma tt_expand (N m B d : ℕ) (hm : 1 ≤ m) (hB : 1 ≤ B) (χ f : ℕ → ℂ)
    (hχ : ∀ j k, χ (j*k) = χ j * χ k) (j : ℕ) (hj : 1 ≤ j) :
    T N m (B*j) d f χ = 2 * ∑ t ∈ Icc 1 N, kt N m B d χ f (j*t) := by
  have hq : 1 ≤ m*(B*j) := Nat.mul_pos hm (Nat.mul_pos hB hj)
  have ht : (S N m (B*j) d f χ) = ∑ t ∈ Icc 1 N, if m*(B*j)*t<N ∧ t.Coprime d
      then χ t * f (N-m*(B*j)*t) else 0 := by
    refine sum_subset (Ico_subset_Icc_self) ?_
    intro t h ht
    have he := (mem_Icc.mp h).1
    have hle : N ≤ t := le_of_not_gt fun hh => ht (mem_Ico.mpr ⟨he,hh⟩)
    have hgt : ¬m*(B*j)*t < N := not_lt.mpr (hle.trans (Nat.le_mul_of_pos_left _ hq))
    simp [hgt]
  rw [mul_sum]
  unfold T
  rw [ht]
  by_cases hc : (B*j).Coprime d
  · rw [if_pos hc,mul_sum]
    obtain ⟨hb,hj'⟩ := Nat.coprime_mul_iff_left.mp hc
    refine sum_congr rfl fun t _ => ?_
    by_cases h : m*(B*j)*t<N ∧ t.Coprime d
    · rw [if_pos h,kt,if_pos (Nat.coprime_mul_iff_left.mpr ⟨hj',h.2⟩),kernel,
        show m*B*(j*t)=m*(B*j)*t by ring,if_pos ⟨hb,h.1⟩,hχ,hχ]
      ring
    · rw [if_neg h]
      by_cases htd : t.Coprime d
      · have he : ¬m*B*(j*t)<N := by rw [show m*B*(j*t)=m*(B*j)*t by ring];exact fun hh => h ⟨hh,htd⟩
        simp [kt,kernel,he]
      · simp [kt,Nat.coprime_mul_iff_left,htd]
  · rw [if_neg hc]
    symm
    refine sum_eq_zero fun t _ => ?_
    by_cases hb : B.Coprime d
    · have hh : ¬j.Coprime d := fun he => hc (Nat.coprime_mul_iff_left.mpr ⟨hb,he⟩)
      simp [kt,Nat.coprime_mul_iff_left,hh]
    · simp [kt,kernel,hb]

def shortA (N B : ℕ) (α β : ℕ → ℂ) := MX.conv (mask N B α) (mask N 1 β)
def shortB (N : ℕ) (γ : ℕ → ℂ) := MX.conv (mask N 1 γ) (fun _ => 1)

set_option maxHeartbeats 1500000 in
lemma row_eq (N m B d H Y : ℕ) (hm : 1 ≤ m) (hB : 1 ≤ B) (hY : 1 ≤ Y)
    (χ f α β γ : ℕ → ℂ) (hχ : ∀ j k, χ (j*k) = χ j * χ k) :
    pureRow N B Y H α β γ (fun q => T N m q d f χ) =
    2 * ∑ a ∈ Icc Y (min H (N/(m*B))), ∑ b ∈ Icc 1 N,
      if (a*b).Coprime d then shortA N B α β a * shortB N γ b * χ (a*b) * kernel N m B d χ f (a*b)
      else 0 := by
  let X := N/(m*B)
  have hx : X ≤ N := Nat.div_le_self _ _
  let U := kt N m B d χ f
  let F (a : ℕ) := ∑ b ∈ Icc 1 N, shortB N γ b * U (a*b)
  let J := Icc Y (min H X)
  let G (a : ℕ) := if a ∈ J then F a else 0
  have eg : ∀ a, N < a → G a = 0 := by
    intro a ha
    exact if_neg fun he => (not_le.mpr ha) (((mem_Icc.mp he).2.trans (min_le_right _ _)).trans hx)
  have ef (a : ℕ) (ha : 1 ≤ a) : F a =
      ∑ e ∈ Icc 1 N, mask N 1 γ e * ∑ t ∈ Icc 1 N, U (a*(e*t)) := by
    have h := conv_sum N (mask N 1 γ) (fun _ => 1) (fun i => U (a*i)) (by
      intro i hi
      exact kt_zero hm hB d χ f (lt_of_lt_of_le (lt_of_le_of_lt hx hi) (Nat.le_mul_of_pos_left i ha)))
    simp only [mul_one] at h
    unfold F shortB
    rw [← h]
    simp only [mul_sum]
  have eq : (∑ a ∈ Icc 1 N, shortA N B α β a * G a) =
      ∑ a ∈ J, ∑ b ∈ Icc 1 N, if (a*b).Coprime d then
        shortA N B α β a * shortB N γ b * χ (a*b) * kernel N m B d χ f (a*b) else 0 := by
    have hsub : J ⊆ Icc 1 N := Icc_subset_Icc hY ((min_le_right _ _).trans hx)
    rw [← sum_subset hsub (f := fun a => shortA N B α β a * G a) (fun a _ ha => by simp [G,ha])]
    refine sum_congr rfl fun a ha => ?_
    rw [show G a = F a from if_pos ha]
    unfold F U
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    unfold kt
    split <;> ring
  rw [← eq,shortA,← conv_sum N _ _ _ eg]
  unfold pureRow
  rw [mul_sum]
  refine sum_congr rfl fun g hg => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hg1 := (mem_Icc.mp hg).1
  have hk1 := (mem_Icc.mp hk).1
  have ha : 1 ≤ g*k := Nat.mul_pos hg1 hk1
  have gt : G (g*k) = if Y ≤ g*k ∧ g*k ≤ H then F (g*k) else 0 := by
    by_cases h : g*k ≤ X
    · simp [G,J,mem_Icc,le_min_iff,h]
    · have hf : F (g*k) = 0 := by
        refine sum_eq_zero fun b hb => ?_
        rw [show U (g*k*b) = 0 from kt_zero hm hB d χ f
          ((lt_of_not_ge h).trans_le (Nat.le_mul_of_pos_right _ (mem_Icc.mp hb).1)),mul_zero]
      simp [G,hf]
  rw [gt,ef _ ha,mul_ite,mul_zero,mul_ite,mul_zero]
  by_cases hh : Y ≤ g*k ∧ g*k ≤ H
  · rw [if_pos hh,mul_sum,mul_sum]
    refine sum_congr rfl fun e he => ?_
    have hp := (mem_Icc.mp he).1
    dsimp only
    rw [show B*g*k*e = B*(g*k*e) by ring,tt_expand N m B d hm hB χ f hχ _ (Nat.mul_pos ha hp)]
    simp only [hh.1,hh.2,true_and,mask,one_mul,Nat.coprime_mul_iff_left,U,← mul_assoc]
    by_cases hb : B.Coprime N ∧ g.Coprime N ∧ k.Coprime N ∧ e.Coprime N
    · have hbg := And.intro hb.1 hb.2.1
      rw [if_pos ⟨⟨hbg,hb.2.2.1⟩,hb.2.2.2⟩, if_pos hbg, if_pos hb.2.2.1, if_pos hb.2.2.2]
      ring
    · simp only [not_and_or] at hb
      rcases hb with h|h|h|h <;> simp [h]
  · rw [if_neg hh]
    exact sum_eq_zero fun e _ => if_neg (fun h => hh ⟨h.1,h.2.1⟩)
end
end MX

namespace MX
open Finset
open scoped Classical
lemma rescale (X Y Z H A V : ℕ) (hx : 1 ≤ X) (hz : Z ≤ H) :
    (X:ℝ) * (1/(A:ℝ) + 1/Real.sqrt Y + Real.sqrt ((Z : ℝ)/X) + (V : ℝ)/Real.sqrt X) ≤
    (X:ℝ) * (1/(A:ℝ) + 1/Real.sqrt Y) + Real.sqrt ((X:ℝ)*H) + (V:ℝ)*Real.sqrt X := by
  have hp : (0:ℝ) < X := by exact_mod_cast hx
  have hi : 0 < Real.sqrt X := Real.sqrt_pos.mpr hp
  have h1 : (X:ℝ) * Real.sqrt ((Z:ℝ)/X) = Real.sqrt ((X:ℝ)*Z) := by
    rw [Real.sqrt_div (Nat.cast_nonneg _),Real.sqrt_mul hp.le,← mul_div_assoc,
      div_eq_iff hi.ne', mul_right_comm,Real.mul_self_sqrt hp.le]
  have h2 : (X:ℝ) * ((V:ℝ) / Real.sqrt X) = V * Real.sqrt X := by
    rw [← mul_div_assoc,div_eq_iff hi.ne',mul_assoc,Real.mul_self_sqrt hp.le,mul_comm]
  rw [mul_add,mul_add (X:ℝ),h1,h2]
  exact add_le_add_left (add_le_add_right
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hz) hp.le)) _) _

lemma mask_norm {N : ℕ} (B : ℕ) {f : ℕ → ℂ} (hf : ∀ j ∈ Icc 1 N, ‖f j‖ ≤ 1) :
    ∀ j ∈ Icc 1 N, ‖mask N B f j‖ ≤ 1 := by
  intro j hj
  unfold mask
  split
  · exact hf j hj
  · simp

set_option maxHeartbeats 2000000 in
theorem pure_bound :
  ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ → ℕ) (χ : Family k), Ch χ →
    ∀ N V A B H Y m : ℕ, 2 ≤ N → V ∈ Icc 1 N → A ∈ Icc 1 N → 1 ≤ B → 1 ≤ Y → 1 ≤ m →
    ∀ (α β γ : ℕ → ℂ) (F : ℕ → ℕ → ℂ), Coef N α β γ →
      (∀ z ∈ Icc 1 V, FunOK N (F z)) →
    let X := N / (m * B)
    (∑ z ∈ Icc 1 V, (∑ r ∈ z.divisors.filter (fun r => A < r), ∑ i : Fin (k r),
      ‖pureRow N B Y H α β γ (fun q => T N m q (z/r) (F z) (χ r i))‖) / (z.totient:ℝ))
      ≤ C * L N ^ 9 * ((X:ℝ) * (1/(A:ℝ) + 1/Real.sqrt Y) +
        Real.sqrt ((X:ℝ)*H) + (V:ℝ)*Real.sqrt (X:ℝ)) := by
  obtain ⟨C,hC,h⟩ := Conjectures.Goldbach.RoughHyperbolicHighConductorTotal
  refine ⟨2*C,by positivity,?_⟩
  intro k χ hc N V A B H Y m hN hV hA hB hY hm α β γ F hcoef hf X
  have hp := (mem_Icc.mp hV).1
  have hV' := (mem_Icc.mp hV).2
  have hA' := (mem_Icc.mp hA).1
  let Z := min H X
  let a := shortA N B α β
  let b := shortB N γ
  let F' (z r : ℕ) (i : Fin (k r)) := kernel N m B (z/r) (χ r i) (F z)
  let J (z r : ℕ) (i : Fin (k r)) :=
    ∑ u ∈ Icc Y Z, ∑ v ∈ Icc 1 N, if (u*v).Coprime (z/r) then
      a u * b v * χ r i (u*v) * F' z r i (u*v) else 0
  let D := (X:ℝ) * (1/(A:ℝ) + 1/Real.sqrt Y) + Real.sqrt ((X:ℝ)*H) + (V:ℝ)*Real.sqrt X
  have hl : 0 ≤ L N := add_nonneg zero_le_one
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))
  have hh : (∑ z ∈ Icc 1 V, (∑ r ∈ z.divisors.filter (fun r => A < r),
      ∑ i : Fin (k r), ‖J z r i‖) / (z.totient:ℝ)) ≤ C * L N ^ 9 * D := by
    by_cases hy : Y ≤ Z
    · have hχ : ∀ r : ℕ, 1 ≤ r →
          (∀ i j : Fin (k r), i ≠ j → ∃ n : ℕ, χ r i n ≠ χ r j n) ∧
          ∀ i : Fin (k r), χ r i 1 = 1 ∧ (∀ m n, χ r i (m*n) = χ r i m * χ r i n) ∧
            (∀ n, χ r i (n+r) = χ r i n) ∧ (∀ n, Nat.Coprime n r → ‖χ r i n‖ = 1) ∧
            (∀ n, ¬Nat.Coprime n r → χ r i n = 0) ∧
            (∀ d, 1 ≤ d → d ∣ r → d < r → ∃ a, Nat.Coprime a r ∧ a % d = 1 % d ∧ χ r i a ≠ 1) := by
        intro r hr
        refine ⟨(hc.2 r hr).2.1,fun i => ?_⟩
        obtain ⟨a,b,c,d,e,g,_⟩ := (hc.2 r hr).2.2 i
        exact ⟨a,b,c,d,e,g⟩
      have hh := h N X Y Z V A hN hY hy (min_le_right _ _) (Nat.div_le_self _ _) hp hV' hA' k χ hχ a b
        (conv_bound (mask_norm B (fun j hj => (hcoef j hj).1))
          (mask_norm 1 (fun j hj => (hcoef j hj).2.1)))
        (conv_bound (mask_norm 1 (fun j hj => (hcoef j hj).2.2)) (fun j _ => by simp)) F' (by
          intro z hz r hr har i
          refine ⟨kernel_ok N m B (z/r) (χ r i) (F z) hN hm hB ?_ (hf z hz),?_⟩
          · obtain ⟨_,_,_,h1,h0,_⟩ := (hc.2 r (by omega)).2.2 i
            by_cases hb : B.Coprime r
            · exact (h1 _ hb).le
            · simp [h0 _ hb]
          · intro j hj
            have ht : ¬m*B*j < N := not_lt.mpr
              (le_of_lt ((Nat.div_lt_iff_lt_mul (show 0 < m*B by positivity)).mp hj |>.trans_eq (mul_comm _ _)))
            simp [F',kernel,ht])
      refine hh.trans ?_
      rw [mul_assoc (C * _)]
      exact mul_le_mul_of_nonneg_left (rescale X Y Z H A V (hY.trans (hy.trans (min_le_right _ _)))
        (min_le_left _ _)) (mul_nonneg hC.le (pow_nonneg hl _))
    · simp only [J,Icc_eq_empty_of_lt (lt_of_not_ge hy),sum_empty,norm_zero,sum_const_zero,zero_div]
      unfold D
      positivity
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  · rw [mul_sum]
    refine sum_le_sum fun z hz => ?_
    rw [← mul_div_assoc,mul_sum]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine sum_le_sum fun r hr => ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hri := (hc.2 r (Nat.pos_of_mem_divisors (mem_filter.mp hr).1)).2.2 i
    rw [row_eq N m B (z/r) H Y hm hB hY _ _ _ _ _ hri.2.1,norm_mul,Complex.norm_ofNat]
  · unfold D
    ring
end MX

namespace MX
open Finset
open scoped Classical
private lemma split_high_row (N B J K P Y : ℕ) (hY : 1 ≤ Y) (α β γ f : ℕ → ℂ) :
    row N B J K P α β γ (big Y) f =
    row N B J K P α β γ (fun g d _ => Y ≤ g*d) f +
    row N B K (min J (Y-1)) P α γ β (fun g e _ => Y ≤ g*e) f := by
  unfold row
  rw [← sum_add_distrib]
  refine sum_congr rfl fun g _ => ?_
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  have eq : B*g*e*d = B*g*d*e := by ring
  have h : cond N B K (min J (Y-1)) P g e d ↔ cond N B J K P g d e ∧ ¬ Y ≤ g*d := by
    unfold cond
    rw [eq,le_min_iff]
    have hh : g*d ≤ Y-1 ↔ ¬ Y ≤ g*d := by omega
    rw [hh]
    tauto
  simp only [h,big,eq]
  by_cases h0 : cond N B J K P g d e <;> by_cases h1 : Y ≤ g*d <;> by_cases h2 : Y ≤ g*e <;>
    simp [h0,h1,h2] <;> ring_nf <;> simp

private noncomputable def agg (V A : ℕ) (k : ℕ → ℕ) (p : (z r : ℕ) → Fin (k r) → ℝ) :=
    ∑ z ∈ Icc 1 V, (∑ r ∈ z.divisors.filter (fun r => A < r), ∑ i : Fin (k r), p z r i) / (z.totient:ℝ)

private lemma agg_mono (V A : ℕ) (k : ℕ → ℕ) (p q : (z r : ℕ) → Fin (k r) → ℝ)
    (h : ∀ z ∈ Icc 1 V, ∀ r i, p z r i ≤ q z r i) :
    agg V A k p ≤ agg V A k q := by
  refine sum_le_sum fun z hz => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact sum_le_sum fun r _ => sum_le_sum fun i _ => h z hz r i

private lemma agg_mix (V A N : ℕ) (k : ℕ → ℕ) (p : Trio → (z r : ℕ) → Fin (k r) → ℝ) :
    agg V A k (fun z r i => ∑ l ∈ cube N, major N l * p l z r i) =
      ∑ l ∈ cube N, major N l * agg V A k (p l) := by
  unfold agg
  simp only [mul_sum,← mul_div_assoc]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_div]
  congr 1
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]

theorem high_fixed :
  ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ → ℕ) (χ : Family k), Ch χ →
    ∀ N V A B H Y m : ℕ, 2 ≤ N → V ∈ Icc 1 N → A ∈ Icc 1 N → 1 ≤ B → 1 ≤ Y → 1 ≤ m →
    ∀ (α β γ : ℕ → ℂ) (F : ℕ → ℕ → ℂ) (J K P : ℕ → ℕ), Coef N α β γ →
      (∀ z ∈ Icc 1 V, J z ≤ H ∧ K z ≤ H ∧ P z ≤ N) →
      (∀ z ∈ Icc 1 V, FunOK N (F z)) →
    let X := N / (m * B)
    (∑ z ∈ Icc 1 V, (∑ r ∈ z.divisors.filter (fun r => A < r), ∑ i : Fin (k r),
      ‖row N B (J z) (K z) (P z) α β γ (big Y) (fun q => T N m q (z/r) (F z) (χ r i))‖) / (z.totient:ℝ))
      ≤ C * L N ^ 23 * ((X:ℝ) * (1/(A:ℝ) + 1/Real.sqrt Y) +
        Real.sqrt ((X:ℝ)*H) + (V:ℝ)*Real.sqrt (X:ℝ)) := by
  obtain ⟨C,hC,hp⟩ := pure_bound
  refine ⟨2 * 2000^3 * C, by positivity, ?_⟩
  intro k χ hχ N V A B H Y m hN hV hA hB hY hm α β γ F J K P hc hj hf X
  have hs : MXBi.Sep := by exact Conjectures.Goldbach.RoughFiniteProductFourierSeparation
  let E := (X:ℝ) * (1/(A:ℝ) + 1/Real.sqrt Y) + Real.sqrt ((X:ℝ)*H) + (V:ℝ)*Real.sqrt (X:ℝ)
  have he : 0 ≤ E := by unfold E; positivity
  have hl : 1 ≤ L N := le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast show 1 ≤ N by omega))
  have hl0 := zero_le_one.trans hl
  let f := fun z r (i : Fin (k r)) q => T N m q (z/r) (F z) (χ r i)
  let part := fun (β γ : ℕ → ℂ) (J K : ℕ → ℕ) z r (i : Fin (k r)) =>
    ‖row N B (J z) (K z) (P z) α β γ (fun g d _ => Y ≤ g*d) (f z r i)‖
  have bnd (β γ : ℕ → ℂ) (J K : ℕ → ℕ) (hc' : Coef N α β γ) (hj' : ∀ z ∈ Icc 1 V, J z ≤ H) :
      agg V A k (part β γ J K) ≤ (2000*L N)^3 * (C * L N ^ 9 * E) := by
    let p := fun l z r (i : Fin (k r)) => ‖twistRow N B Y H α β γ (f z r i) l‖
    refine le_trans (agg_mono V A k _ (fun z r i => ∑ l ∈ cube N, major N l * p l z r i)
      (fun z hz r i => expand_row hs hN B Y H (J z) (K z) (P z) hB (hj' z hz) α β γ (f z r i))) ?_
    rw [agg_mix]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (major_sum N hN) (by positivity))
    rw [sum_mul]
    exact sum_le_sum fun l hl' => mul_le_mul_of_nonneg_left
      (hp k χ hχ N V A B H Y m hN hV hA hB hY hm _ _ _ F (twist_coef hc' l) hf) (major_nn _ _ hl')
  let R := part γ β K (fun z => min (J z) (Y-1))
  have hr : Coef N α γ β := fun j h => ⟨(hc j h).1,(hc j h).2.2,(hc j h).2.1⟩
  have h1 := bnd β γ J K hc (fun z h => (hj z h).1)
  have h2 := bnd γ β K (fun z => min (J z) (Y-1)) hr (fun z h => (hj z h).2.1)
  refine le_trans ?_ ((add_le_add h1 h2).trans ?_)
  · change agg V A k (fun z r i => ‖row N B (J z) (K z) (P z) α β γ (big Y) (f z r i)‖) ≤ _
    have eq : agg V A k (part β γ J K) + agg V A k R =
        agg V A k (fun z r i => part β γ J K z r i + R z r i) := by
      simp only [agg,sum_add_distrib,add_div]
    rw [eq]
    apply agg_mono
    intro z hz r i
    rw [split_high_row _ _ _ _ _ _ hY]
    exact norm_add_le _ _
  · change _ ≤ 2 * 2000^3 * C * L N^23 * E
    apply le_trans (b := 2 * 2000^3 * C * L N^12 * E)
    · exact le_of_eq (by ring)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hl (by decide : 12 ≤ 23)) (by positivity)) he
end MX

namespace MX
open Finset
open scoped Classical
private lemma high_row {k : ℕ → ℕ} (χ : Family k) (hc : Ch χ)
    (N B J K P A Y u : ℕ) (α β γ f : ℕ → ℂ) :
    ‖row N B J K P α β γ (big Y) (hi χ N A u f)‖ ≤
    (∑ r ∈ (v N u).divisors.filter (fun r => A < r), ∑ i : Fin (k r),
      ‖row N B J K P α β γ (big Y) (fun q => T N (a N u) q (v N u/r) f (χ r i))‖) /
      ((v N u).totient:ℝ) := by
  let D := row N B J K P α β γ (big Y)
  have ds {ι : Type} (s : Finset ι) (G : ι → ℕ → ℂ) :
      D (fun q => ∑ i ∈ s, G i q) = ∑ i ∈ s, D (G i) := by
    unfold D row
    rw [sum_comm (s := s)]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_comm (s := s)]
    refine sum_congr rfl fun d _ => ?_
    rw [sum_comm (s := s)]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_ite_irrel, mul_sum, sum_const_zero]
  have dm (c : ℂ) (G : ℕ → ℂ) :
      D (fun q => c * G q) = c * D G := by
    unfold D row
    simp only [mul_sum, mul_ite, mul_zero, mul_left_comm c]
  change ‖D (hi χ N A u f)‖ ≤ _
  unfold hi
  simp only [div_eq_inv_mul, dm, ds, norm_mul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
  refine sum_le_sum fun r hr => (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_star]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  have hrp : 1 ≤ r := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le A)) (mem_filter.mp hr).2
  obtain ⟨_,_,_,h,h',_⟩ := (hc.2 r hrp).2.2 i
  by_cases ht : (N / a N u).Coprime r
  · exact (h _ ht).le
  · simp [h' _ ht]

private lemma high_cost (N B H A U Y m : ℕ) (hm : 1 ≤ m) (hB : 1 ≤ B) :
    let X := N / (m * B)
    (X:ℝ) * (1/(A:ℝ) + 1/Real.sqrt Y) +
        Real.sqrt ((X:ℝ)*H) + ((U/m:ℕ):ℝ)*Real.sqrt (X:ℝ) ≤
    (m:ℝ)⁻¹ * ((N:ℝ)/B * (1/(A:ℝ) + 1/Real.sqrt Y) +
    (U:ℝ)*Real.sqrt ((N:ℝ)/B)) + Real.sqrt ((N:ℝ)*H/B) := by
  intro X
  have hx : (X:ℝ) ≤ (m:ℝ)⁻¹ * ((N:ℝ)/B) := by
    refine (Nat.cast_div_le (m := N) (n := m * B)).trans ?_
    rw [Nat.cast_mul, div_mul_eq_div_div, div_right_comm, div_eq_inv_mul _ (m:ℝ)]
  have hx' : (X:ℝ) ≤ (N:ℝ)/B :=
    le_trans (Nat.cast_le.mpr (Nat.div_le_div_left (Nat.le_mul_of_pos_left B hm) hB)) Nat.cast_div_le
  rw [add_right_comm, mul_add (m:ℝ)⁻¹]
  refine add_le_add (add_le_add ?_ ?_) (Real.sqrt_le_sqrt ?_)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  · rw [← mul_assoc, ← div_eq_inv_mul]
    exact mul_le_mul Nat.cast_div_le (Real.sqrt_le_sqrt hx') (by positivity) (by positivity)
  · rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hx' (by positivity)

theorem high_bound :
  ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ → ℕ) (χ : Family k), Ch χ →
    ∀ N U A B H Y : ℕ, 2 ≤ N → U ∈ Icc 1 N → A ∈ Icc 1 N → 1 ≤ B → 1 ≤ Y →
    ∀ (α β γ : ℕ → ℂ) (F : ℕ → ℕ → ℂ) (J K P : ℕ → ℕ), Coef N α β γ →
      (∀ u ∈ Icc 1 U, J u ≤ H ∧ K u ≤ H ∧ P u ≤ N) →
      (∀ u ∈ Icc 1 U, FunOK N (F u)) →
      (∑ u ∈ us N U A, ‖row N B (J u) (K u) (P u) α β γ (big Y) (hi χ N A u (F u))‖)
      ≤ C * L N ^ 25 * W N B H A U Y := by

  obtain ⟨C,hC,hfix⟩ := high_fixed
  refine ⟨C,hC,?_⟩
  intro k χ hc N U A B H Y hN hU hA hB hY α β γ F J K P hcoef hj hf
  have hu := mem_Icc.mp hU
  have ha := mem_Icc.mp hA
  let M := min A U
  let D := (N:ℝ)/B * (1/(A:ℝ) + 1/Real.sqrt Y) + (U:ℝ)*Real.sqrt ((N:ℝ)/B)
  let E := Real.sqrt ((N:ℝ)*H/B)
  have hl : 1 ≤ L N := le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))
  have maps : ∀ u ∈ us N U A, a N u ∈ Icc 1 M := by
    intro u hu'
    obtain ⟨hu'',hau⟩ := mem_filter.mp hu'
    obtain ⟨hp,hup⟩ := mem_Icc.mp hu''
    exact mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_right N hp, le_min hau
      ((Nat.le_of_dvd hp (Nat.gcd_dvd_right N u)).trans hup)⟩
  rw [← sum_fiberwise_of_maps_to maps]
  apply le_trans (b := ∑ m ∈ Icc 1 M, C * L N ^ 23 * ((m:ℝ)⁻¹ * D + E))
  · refine sum_le_sum fun m hm => ?_
    obtain ⟨hmp,hmm⟩ := mem_Icc.mp hm
    have hv : U/m ∈ Icc 1 N := mem_Icc.mpr
      ⟨(Nat.le_div_iff_mul_le hmp).mpr (by simpa using hmm.trans (min_le_right A U)),
       (Nat.div_le_self U m).trans hu.2⟩
    have hz : ∀ z ∈ Icc 1 (U/m), m*z ∈ Icc 1 U := by
      intro z h
      obtain ⟨h1,h2⟩ := mem_Icc.mp h
      exact mem_Icc.mpr ⟨Nat.mul_pos hmp h1, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hmp).mp h2⟩
    have fixm := hfix k χ hc N (U/m) A B H Y m hN hv hA hB hY hmp α β γ
      (fun z => F (m*z)) (fun z => J (m*z)) (fun z => K (m*z)) (fun z => P (m*z))
      hcoef (fun z h => hj _ (hz z h)) (fun z h => hf _ (hz z h))
    refine le_trans ?_ (fixm.trans (mul_le_mul_of_nonneg_left (high_cost N B H A U Y m hmp hB)
      (by positivity)))
    let s := (us N U A).filter fun u => a N u = m
    have inv : ∀ u ∈ s, m * v N u = u := by
      intro u h
      unfold v
      rw [← (mem_filter.mp h).2]
      exact Nat.mul_div_cancel' (Nat.gcd_dvd_right N u)
    have inj : Set.InjOn (v N) ↑s := by
      intro x hx y hy he
      rw [← inv x hx, ← inv y hy, he]
    have sub : s.image (v N) ⊆ Icc 1 (U/m) := by
      intro z hz'
      obtain ⟨u,h,rfl⟩ := mem_image.mp hz'
      have h' := mem_Icc.mp (mem_filter.mp (mem_filter.mp h).1).1
      refine mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le hmp).mpr ?_⟩
      · exact Nat.div_pos (Nat.le_of_dvd h'.1 (Nat.gcd_dvd_right N u))
          (Nat.gcd_pos_of_pos_right N h'.1)
      · rw [mul_comm, inv u h]
        exact h'.2
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
    rw [sum_image inj]
    refine sum_le_sum fun u h => ?_
    have hh := high_row χ hc N B (J u) (K u) (P u) A Y u α β γ (F u)
    rw [(mem_filter.mp h).2] at hh
    simpa only [inv u h] using hh
  · have har : ∑ m ∈ Icc 1 M, (m:ℝ)⁻¹ ≤ L N := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg (show Icc 1 M ⊆ Icc 1 N from
        Icc_subset_Icc le_rfl ((min_le_left A U).trans ha.2)) (fun _ _ _ => by positivity)) ?_
      simpa [harmonic_eq_sum_Icc,L] using harmonic_le_one_add_log N
    rw [← mul_sum, sum_add_distrib, ← sum_mul, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul]
    have hd : 0 ≤ D := by unfold D; positivity
    have he : 0 ≤ E := by unfold E; positivity
    have hma : (M:ℝ) ≤ A := by exact_mod_cast min_le_left A U
    have hw : W N B H A U Y = D + A * E := by unfold W D E; ring
    rw [hw, show C * L N ^ 25 = C * L N ^ 23 * L N ^ 2 by ring, mul_assoc _ (L N ^ 2), mul_add (L N ^ 2)]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · exact mul_le_mul_of_nonneg_right (har.trans (by nlinarith)) hd
    · exact (mul_le_mul_of_nonneg_right hma he).trans
        (le_mul_of_one_le_left (by positivity) (by nlinarith))
end MX

namespace MX
open Finset
open scoped Classical

private lemma smAbel (N : ℕ) (hN : 2 ≤ N) (f c : ℕ → ℂ) (hf : FunOK N f)
    (hc : ∀ M, 1 ≤ M → M ≤ N → ‖∑ n ∈ Ico 1 M, c n‖ ≤ 2) :
    ‖∑ n ∈ Ico 1 N, c n * f n‖ ≤ 2 := by
  let s := fun M => ∑ n ∈ Ico 1 M, c n
  have he : ∀ M, 1 ≤ M →
      ∑ n ∈ Ico 1 M, c n * f n = s M * f M -
      ∑ n ∈ Ico 1 M, s (n+1) * (f (n+1) - f n) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp [s]
    | succ M hM ih =>
      have hs : s (M+1) = s M + c M := by
        unfold s
        rw [sum_Ico_succ_top hM]
      rw [sum_Ico_succ_top hM, ih, sum_Ico_succ_top hM, hs]
      ring
  rw [he N (by omega)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right (hc N (by omega) le_rfl) (norm_nonneg _))
    (norm_sum_le _ _)).trans ?_
  have ht := hf N (mem_Icc.mpr ⟨by omega, le_rfl⟩)
  refine le_trans ?_ (show 2 * ‖f N‖ + 2 * (∑ n ∈ Ico 1 N, ‖f (n+1) - f n‖) ≤ 2 by linarith)
  rw [mul_sum]
  refine add_le_add le_rfl (sum_le_sum fun n hn => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hc _ (by omega) (mem_Ico.mp hn).2) (norm_nonneg _)

private lemma smCount (M u q r : ℕ) (hu : 1 ≤ u) (hq : 1 ≤ q) (h : u.Coprime q) :
    let C := ((Ico 1 M).filter fun n => u ∣ n ∧ n ≡ r [MOD q]).card
    C ≤ M / (u*q) + 1 ∧ M / (u*q) - 1 ≤ C := by
  let D := u*q
  have hd : 0 < D := Nat.mul_pos hu hq
  let x := Nat.chineseRemainder h 0 r
  have hx : x.val < D := Nat.chineseRemainder_lt_mul h 0 r (by omega) (by omega)
  have iff' (n : ℕ) : (u ∣ n ∧ n ≡ r [MOD q]) ↔ n % D = x.val := by
    rw [← Nat.modEq_zero_iff_dvd]
    have ex : n % D = x.val ↔ n ≡ x.val [MOD D] := by
      unfold Nat.ModEq
      rw [Nat.mod_eq_of_lt hx]
    rw [ex, Nat.modEq_and_modEq_iff_modEq_mul h |>.symm]
    exact ⟨fun a => ⟨a.1.trans x.property.1.symm,a.2.trans x.property.2.symm⟩,
      fun a => ⟨a.1.trans x.property.1,a.2.trans x.property.2⟩⟩
  dsimp only
  simp_rw [iff']
  constructor
  · change _ ≤ M / D + 1
    rw [← card_range (M / D + 1)]
    apply card_le_card_of_injOn (fun n => n / D)
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (mem_Ico.mp (mem_filter.mp hn).1).2.le))
    · intro i hi j hj hij
      change i / D = j / D at hij
      have ei := Nat.mod_add_div i D
      rw [(mem_filter.mp hi).2, hij, ← (mem_filter.mp hj).2, Nat.mod_add_div] at ei
      exact ei.symm
  · change M / D - 1 ≤ _
    rw [← Nat.card_Ico 1 (M / D)]
    apply card_le_card_of_injOn (fun i => x.val + D*i)
    · intro i hi
      obtain ⟨hi,hj⟩ := mem_Ico.mp hi
      change x.val + D*i ∈ _
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by have : 0 < D*i := Nat.mul_pos hd hi; omega, ?_⟩, ?_⟩
      · have hh := (Nat.mul_le_mul_left D hj).trans (Nat.mul_div_le M D)
        rw [Nat.mul_succ] at hh
        omega
      · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    · intro i _ j _ hij
      exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel hij)

private lemma smR (N u q : ℕ) (f : ℕ → ℂ) (hN : 2 ≤ N) (hu : 1 ≤ u)
    (hq : 1 ≤ q) (h : q.Coprime N) (hf : FunOK N f) : ‖R N u q f‖ ≤ 2 := by
  let A := (range q).filter fun r => q.Coprime r
  let F := fun r => ∑ n ∈ Ico 1 N, if u ∣ n ∧ n ≡ r [MOD q] then f n else 0
  have cop (n r : ℕ) (hn : n ≡ r [MOD q]) : n.Coprime q ↔ q.Coprime r := by
    rw [Nat.coprime_comm]
    unfold Nat.Coprime
    rw [Nat.gcd_rec q n, Nat.gcd_rec q r, show n % q = r % q from hn]
  have hsum : (∑ r ∈ A, F r) =
      ∑ n ∈ Ico 1 N, if u ∣ n ∧ n.Coprime q then f n else 0 := by
    unfold F
    rw [sum_comm]
    refine sum_congr rfl fun n hn => ?_
    have he (r : ℕ) (hr : r ∈ A) : (n ≡ r [MOD q]) ↔ n % q = r := by
      unfold Nat.ModEq
      rw [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hr).1)]
    have hm : n % q ∈ A ↔ n.Coprime q := by
      simp only [A, mem_filter, mem_range, Nat.mod_lt n hq, true_and]
      exact (cop n _ (Nat.mod_modEq n q).symm).symm
    calc
      _ = ∑ r ∈ A, if n % q = r then (if u ∣ n then f n else 0) else 0 := by
        refine sum_congr rfl fun r hr => ?_
        by_cases hnr : n % q = r <;> simp [he r hr, hnr]
      _ = _ := by
        rw [sum_ite_eq]
        by_cases hnu : u ∣ n <;> simp [hm, hnu]
  have hdiff (r : ℕ) (hr : r ∈ A) : ‖F N - F r‖ ≤ 2 := by
    by_cases hc : u.Coprime q
    · let c := fun n => (if u ∣ n ∧ n ≡ N [MOD q] then (1:ℂ) else 0) -
          (if u ∣ n ∧ n ≡ r [MOD q] then (1:ℂ) else 0)
      have he : F N - F r = ∑ n ∈ Ico 1 N, c n * f n := by
        simp only [F, c, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib]
      rw [he]
      apply smAbel N hN f c hf
      intro M _ _
      simp only [c, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have hl := smCount M u q N hu hq hc
      have hr' := smCount M u q r hu hq hc
      dsimp only at hl hr'
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_sub_le_iff]
      constructor <;> rw [sub_le_iff_le_add] <;> norm_cast <;> omega
    · have hz (t : ℕ) (ht : q.Coprime t) : F t = 0 := by
        refine sum_eq_zero fun n _ => ite_eq_right fun hn => hc ?_
        exact Nat.Coprime.of_dvd_left hn.1 ((cop n t hn.2).mpr ht)
      rw [hz N h, hz r (mem_filter.mp hr).2, sub_zero, norm_zero]
      norm_num
  have hp : 0 < q.totient := Nat.totient_pos.mpr hq
  have ht : (q.totient:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have he : R N u q f = (∑ r ∈ A, (F N - F r)) / (q.totient:ℂ) := by
    unfold R
    rw [sum_sub_distrib, hsum, sum_const, nsmul_eq_mul, show A.card = q.totient from rfl,
      sub_div, mul_comm, mul_div_cancel_right₀ _ ht]
    congr 1
    refine sum_congr rfl fun n hn => ?_
    simp only [Nat.modEq_iff_dvd' (mem_Ico.mp hn).2.le]
  rw [he, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ((sum_le_sum hdiff).trans ?_)
  rw [sum_const, nsmul_eq_mul, show A.card = q.totient from rfl, mul_comm]

private lemma smSupport (N M : ℕ) (f : ℕ → ℂ) (C : ℝ) (hc : 0 ≤ C)
    (hf : ∀ i ∈ Icc 1 N, ‖f i‖ ≤ if i ≤ M then C else 0) :
    ‖∑ i ∈ Icc 1 N, f i‖ ≤ M * C := by
  refine (norm_sum_le _ _).trans ((sum_le_sum hf).trans ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hc
  have hh : ((Icc 1 N).filter fun i => i ≤ M) ⊆ Icc 1 M := by
    intro i hi
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
  have he := card_le_card hh
  rw [Nat.card_Icc, Nat.add_sub_cancel] at he
  exact_mod_cast he

theorem small_bound (N B Y u J K P : ℕ) (α β γ f : ℕ → ℂ)
    (hN : 2 ≤ N) (hB : 1 ≤ B) (hY : 1 ≤ Y) (hu : 1 ≤ u) (hP : P ≤ N)
    (hc : Coef N α β γ) (hf : FunOK N f) :
    ‖row N B J K P α β γ (small Y) (fun q => R N u q f)‖ ≤ 10 * L N * (Y:ℝ)^2 := by
  have hl : (∑ g ∈ Icc 1 N, (g:ℝ)⁻¹) ≤ L N := by
    have hh := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc] at hh
    push_cast at hh
    exact hh
  unfold row
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 10))
      (sq_nonneg (Y:ℝ))))
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun g hg => ?_
  have hg' := (mem_Icc.mp hg).1
  refine le_trans (b := (Y:ℝ) * (((Y/g:ℕ):ℝ) * 10)) ?_ ?_
  swap
  · have hgy : (g:ℝ) * ((Y/g:ℕ):ℝ) ≤ Y := by exact_mod_cast Nat.mul_div_le Y g
    have hg0 : (0:ℝ) < g := by exact_mod_cast hg'
    have he : ((Y/g:ℕ):ℝ) ≤ Y * (g:ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hg0, mul_comm]
      exact hgy
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 10))
      (Nat.cast_nonneg Y)).trans_eq (by ring)
  · refine smSupport N Y _ _ (by positivity) ?_
    intro d hd
    have hd' := (mem_Icc.mp hd).1
    split_ifs with hdy
    · refine smSupport N (Y/g) _ 10 (by norm_num) ?_
      intro e he
      have he' := (mem_Icc.mp he).1
      split_ifs with hh hem
      · rw [norm_mul, norm_mul, norm_mul]
        have hr := smR N u (B*g*d*e) f hN hu (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hB hg') hd') he') hh.1.2.2.2 hf
        have ha := (hc g hg).1
        have hb := (hc d hd).2.1
        have hγ := (hc e he).2.2
        calc
          _ ≤ 1 * 1 * 1 * (2:ℝ) := by gcongr
          _ ≤ 10 := by norm_num
      · exact (hem ((Nat.le_div_iff_mul_le hg').mpr (by rw [mul_comm]; exact hh.2.2.le))).elim
      · simp
      · simp
    · rw [sum_eq_zero, norm_zero]
      intro e he
      exact ite_eq_right fun hh => hdy ((Nat.le_mul_of_pos_left d hg').trans hh.2.1.le)
end MX

namespace MX
open Finset
open scoped Classical
noncomputable section
lemma row_split (N B J K P Y : ℕ) (α β γ D E : ℕ → ℂ) :
    (∑ g ∈ Icc 1 N, ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N,
        if g*d ≤ J ∧ g*e ≤ K ∧ B*g*d*e ≤ P ∧ (B*g*d*e).Coprime N
          then α g * β d * γ e * D (B*g*d*e) else 0) =
    row N B J K P α β γ (small Y) D +
    row N B J K P α β γ (big Y) (fun q => D q - E q) +
    row N B J K P α β γ (big Y) E := by
  unfold row
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun g _ => sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
  have hh : small Y g d e ↔ ¬ big Y g d e := by unfold big small;omega
  by_cases b : big Y g d e <;> by_cases c : cond N B J K P g d e
  all_goals unfold cond at *
  all_goals simp [b,c,hh,mul_sub]
  all_goals split <;> simp
def SmReq : Prop := ∀ (N B Y u J K P : ℕ) (α β γ f : ℕ → ℂ)
    (hN : 2 ≤ N) (hB : 1 ≤ B) (hY : 1 ≤ Y) (hu : 1 ≤ u) (hP : P ≤ N)
    (hc : Coef N α β γ) (hf : FunOK N f),
    ‖row N B J K P α β γ (small Y) (fun q => R N u q f)‖ ≤ 10 * L N * (Y:ℝ)^2
def HiReq : Prop := 
  ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ → ℕ) (χ : Family k), Ch χ →
    ∀ N U A B H Y : ℕ, 2 ≤ N → U ∈ Icc 1 N → A ∈ Icc 1 N → 1 ≤ B → 1 ≤ Y →
    ∀ (α β γ : ℕ → ℂ) (F : ℕ → ℕ → ℂ) (J K P : ℕ → ℕ), Coef N α β γ →
      (∀ u ∈ Icc 1 U, J u ≤ H ∧ K u ≤ H ∧ P u ≤ N) →
      (∀ u ∈ Icc 1 U, FunOK N (F u)) →
      (∑ u ∈ us N U A, ‖row N B (J u) (K u) (P u) α β γ (big Y) (hi χ N A u (F u))‖)
      ≤ C * L N ^ 25 * W N B H A U Y
lemma main (pr : (by
  classical
  exact
    ∃ (k : ℕ → ℕ) (χ : (r : ℕ) → Fin (k r) → ℕ → ℂ),
      k 1 = 0 ∧
      (∀ r : ℕ, 1 ≤ r →
        k r ≤ r ∧
        (∀ i j : Fin (k r), i ≠ j → ∃ n : ℕ, χ r i n ≠ χ r j n) ∧
        ∀ i : Fin (k r),
          χ r i 1 = 1 ∧
          (∀ m n : ℕ, χ r i (m*n) = χ r i m * χ r i n) ∧
          (∀ n : ℕ, χ r i (n+r) = χ r i n) ∧
          (∀ n : ℕ, Nat.Coprime n r → ‖χ r i n‖ = 1) ∧
          (∀ n : ℕ, ¬ Nat.Coprime n r → χ r i n = 0) ∧
          (∀ d : ℕ, 1 ≤ d → d ∣ r → d < r →
            ∃ a : ℕ, Nat.Coprime a r ∧ a % d = 1 % d ∧ χ r i a ≠ 1) ∧
          (∑ j ∈ Finset.Icc 1 r, χ r i j) = 0) ∧
    ∀ N u q : ℕ, 2 ≤ N → 1 ≤ u → 1 ≤ q → Nat.Coprime q N →
    ∀ F : ℕ → ℂ,
    let I := Finset.Ico 1 N
    let a := Nat.gcd N u
    let v := u / a
    let S := fun (d : ℕ) (f : ℕ → ℂ) =>
      ∑ t ∈ I, if a*q*t < N ∧ t.Coprime d then f t * F (N-a*q*t) else 0
    let P := S v (fun _ => 1) / (v.totient : ℂ)
    let C := (∑ j ∈ I, if u*j < N ∧ j.Coprime q then F (u*j) else 0) /
      (q.totient : ℂ)
    let T := ∑ r ∈ v.divisors, ∑ i : Fin (k r),
      if q.Coprime (v/r) then
        star (χ r i (N/a)) * χ r i q * S (v/r) (χ r i)
      else 0
    ((∑ n ∈ I, if u ∣ n ∧ q ∣ N-n then F n else 0) -
      (∑ n ∈ I, if u ∣ n ∧ n.Coprime q then F n else 0) / (q.totient : ℂ)) =
      (if u.Coprime q then P - C else 0) + T / (v.totient : ℂ))) (low : Low) (high : HiReq) (sm : SmReq) : (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧
    ∀ N Q U A B H Y : ℕ, 2 ≤ N → Q ∈ Finset.Icc 1 N →
      U ∈ Finset.Icc 1 N → A ∈ Finset.Icc 1 N → 1 ≤ B → 1 ≤ Y →
    ∀ (α β γ : ℕ → ℂ) (F : ℕ → ℕ → ℂ) (J K P : ℕ → ℕ),
      (∀ j ∈ Finset.Icc 1 N, ‖α j‖ ≤ 1 ∧ ‖β j‖ ≤ 1 ∧ ‖γ j‖ ≤ 1) →
      (∀ u ∈ Finset.Icc 1 U, J u ≤ H ∧ K u ≤ H ∧ P u ≤ Q) →
      (∀ u ∈ Finset.Icc 1 U, ∀ j ∈ Finset.Icc 1 N, ‖F u j‖ +
        (∑ n ∈ Finset.Ico 1 N, ‖F u (n+1) - F u n‖) ≤ 1) →
    let I := Finset.Icc 1 N
    let R := fun u q : ℕ =>
      (∑ n ∈ Finset.Ico 1 N, if u ∣ n ∧ q ∣ N-n then F u n else 0) -
      (∑ n ∈ Finset.Ico 1 N, if u ∣ n ∧ n.Coprime q then F u n else 0) /
        (q.totient : ℂ)
    let S := fun u : ℕ =>
      ∑ g ∈ I, ∑ d ∈ I, ∑ e ∈ I,
        if g*d ≤ J u ∧ g*e ≤ K u ∧ B*g*d*e ≤ P u ∧ (B*g*d*e).Coprime N
          then α g * β d * γ e * R u (B*g*d*e)
        else 0
    (∑ u ∈ (Finset.Icc 1 U).filter (fun u : ℕ => Nat.gcd N u ≤ A), ‖S u‖) ≤
      C * (1 + Real.log N)^25 *
        ((Q : ℝ)*A^3 + (U : ℝ)*Y^2 +
         (A : ℝ)*Real.sqrt ((N : ℝ)*H/B) +
         (N : ℝ)/B * (1/(A : ℝ) + 1/Real.sqrt Y) +
         (U : ℝ)*Real.sqrt ((N : ℝ)/B))) := by
  obtain ⟨D,hD,hhigh⟩ := high
  obtain ⟨k,χ,h1,h2,he⟩ := pr
  have hc : Ch χ := ⟨h1,h2⟩
  refine ⟨D+14,by positivity,?_⟩
  intro N Q U A B H Y hN hQ hU hA hB hY α β γ F J K P hcoef hp hf I R0 S0
  have hlo := low_bound low χ hc he N Q U A B Y hN hQ hU hA hB α β γ F J K P hcoef
    (fun u hu => (hp u hu).2.2) hf
  have hhi := hhigh k χ hc N U A B H Y hN hU hA hB hY α β γ F J K P hcoef
    (fun u hu => ⟨(hp u hu).1,(hp u hu).2.1,(hp u hu).2.2.trans (mem_Icc.mp hQ).2⟩) hf
  have hL : 1 ≤ L N := le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast (show 1≤N by omega)))
  have hL0 : 0 ≤ L N := zero_le_one.trans hL
  have hsm : (∑ u ∈ us N U A, ‖row N B (J u) (K u) (P u) α β γ (small Y)
      (fun q => R N u q (F u))‖) ≤ U * (10 * L N ^ 25 * (Y:ℝ)^2) := by
    refine le_trans (sum_le_sum fun u hu => sm N B Y u (J u) (K u) (P u) α β γ (F u)
      hN hB hY (mem_Icc.mp (mem_filter.mp hu).1).1 ((hp u (mem_filter.mp hu).1).2.2.trans
        (mem_Icc.mp hQ).2) hcoef (hf u (mem_filter.mp hu).1)) ?_
    rw [sum_const,nsmul_eq_mul]
    have ha : (us N U A).card ≤ U := (card_filter_le _ _).trans (by simp)
    have hb : L N ≤ L N ^ 25 := le_self_pow₀ hL (by decide)
    gcongr
  refine le_trans ?_ ((add_le_add (add_le_add hsm hlo) hhi).trans ?_)
  · rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    have eq : S0 u = _ := row_split N B (J u) (K u) (P u) Y α β γ
      (fun q => R N u q (F u)) (hi χ N A u (F u))
    rw [eq]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  · have hW : 0 ≤ W N B H A U Y := by unfold W;positivity
    have hy : (U:ℝ) ≤ (U:ℝ)*Y^2 := le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by exact_mod_cast hY))
    have hw : 0 ≤ (Q:ℝ)*A^3 := by positivity
    have hz : 0 ≤ (U:ℝ)*Y^2 := by positivity
    have hl : 0 ≤ L N ^ 25 := by positivity
    have ep : (Q:ℝ)*A^3 + (U:ℝ)*Y^2 +
         (A:ℝ)*Real.sqrt ((N:ℝ)*H/B) +
         (N:ℝ)/B * (1/(A:ℝ) + 1/Real.sqrt Y) +
         (U:ℝ)*Real.sqrt ((N:ℝ)/B) = (Q:ℝ)*A^3 + (U:ℝ)*Y^2 + W N B H A U Y := by unfold W;ring
    rw [ep]
    change _ ≤ (D+14)*L N^25*_
    linarith only [mul_le_mul_of_nonneg_left hy hl,mul_nonneg hl hw,mul_nonneg hl hW,
      mul_nonneg (mul_nonneg hD.le hl) (add_nonneg hw hz)]
end
end MX



theorem Conjectures.Goldbach.RoughMaximalTripleReflectedRows : (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧
    ∀ N Q U A B H Y : ℕ, 2 ≤ N → Q ∈ Finset.Icc 1 N →
      U ∈ Finset.Icc 1 N → A ∈ Finset.Icc 1 N → 1 ≤ B → 1 ≤ Y →
    ∀ (α β γ : ℕ → ℂ) (F : ℕ → ℕ → ℂ) (J K P : ℕ → ℕ),
      (∀ j ∈ Finset.Icc 1 N, ‖α j‖ ≤ 1 ∧ ‖β j‖ ≤ 1 ∧ ‖γ j‖ ≤ 1) →
      (∀ u ∈ Finset.Icc 1 U, J u ≤ H ∧ K u ≤ H ∧ P u ≤ Q) →
      (∀ u ∈ Finset.Icc 1 U, ∀ j ∈ Finset.Icc 1 N, ‖F u j‖ +
        (∑ n ∈ Finset.Ico 1 N, ‖F u (n+1) - F u n‖) ≤ 1) →
    let I := Finset.Icc 1 N
    let R := fun u q : ℕ =>
      (∑ n ∈ Finset.Ico 1 N, if u ∣ n ∧ q ∣ N-n then F u n else 0) -
      (∑ n ∈ Finset.Ico 1 N, if u ∣ n ∧ n.Coprime q then F u n else 0) /
        (q.totient : ℂ)
    let S := fun u : ℕ =>
      ∑ g ∈ I, ∑ d ∈ I, ∑ e ∈ I,
        if g*d ≤ J u ∧ g*e ≤ K u ∧ B*g*d*e ≤ P u ∧ (B*g*d*e).Coprime N
          then α g * β d * γ e * R u (B*g*d*e)
        else 0
    (∑ u ∈ (Finset.Icc 1 U).filter (fun u : ℕ => Nat.gcd N u ≤ A), ‖S u‖) ≤
      C * (1 + Real.log N)^25 *
        ((Q : ℝ)*A^3 + (U : ℝ)*Y^2 +
         (A : ℝ)*Real.sqrt ((N : ℝ)*H/B) +
         (N : ℝ)/B * (1/(A : ℝ) + 1/Real.sqrt Y) +
         (U : ℝ)*Real.sqrt ((N : ℝ)/B))) := by
  exact MX.main Conjectures.Goldbach.RoughPrimitiveReflectedCharacterExpansion
    Conjectures.Goldbach.RoughLowConductorPeriodicTransfer MX.high_bound MX.small_bound
