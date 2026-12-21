import Conjectures.Cuts.Refute7e056058e0767656293a7779.P001

noncomputable section
open scoped Classical
open Finset Filter
namespace R3

private lemma exponent_tiny (s : ℕ) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ p : ℕ in atTop, (p:ℝ)^s < c*(2:ℝ)^p := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt s (by norm_num : (1:ℝ)<2)
  filter_upwards [h.eventually (gt_mem_nhds hc)] with p hp
  exact (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^p)).mp hp

private lemma no_double (s : ℕ) {r : ℕ → ℕ}
    (h : ∀ᶠ p : ℕ in atTop, r (2^p) ≤ 2^(scN p s)) :
    ¬ ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (2 : ℝ) ^ (c * n) ≤ r n := by
  rintro ⟨c,hc,hh⟩
  have hl := (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2)).eventually hh
  obtain ⟨p,hp,hu,hs⟩ := (h.and (hl.and (exponent_tiny s c hc))).exists
  change (2 : ℝ) ^ (2 : ℝ) ^ (c * ↑(2^p:ℕ)) ≤ r (2^p) at hu
  have hx := hu.trans (Nat.cast_le.mpr hp)
  apply (not_lt.mpr hx)
  push_cast
  rw [← Real.rpow_natCast]
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
  rw [scN,Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast,Nat.cast_pow]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hs

theorem reject564 (h : Growth) : ¬ ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let hr (r n : ℕ) := sInf {m : ℕ | ∀ c : Finset (Fin m) → Bool,
  ∃ S : Finset (Fin m), S.card = n ∧ ∃ color, ∀ e : Finset (Fin m), e ⊆ S → e.card = r → c e = color};
open Real Filter in
∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (2 : ℝ) ^ (c * n) ≤ hr 3 n
)) := by
  let r (n : ℕ) := sInf {m : ℕ | ∀ c : Finset (Fin m) → Bool,
    ∃ S : Finset (Fin m), S.card = n ∧ ∃ b, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → c e = b}
  apply no_double 1000 (r:=r)
  filter_upwards [h] with p hp
  exact Nat.sInf_le (s:={m : ℕ | ∀ c : Finset (Fin m) → Bool,
    ∃ S : Finset (Fin m), S.card = 2^p ∧ ∃ b, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → c e = b}) hp

end R3

end

/-!
Iteration of the split, in reverse order of the powers of two.
Inactive parts may overlap. The missing mass is estimated separately under
each law returned by the recursion.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3
open Params

namespace Iteration
variable {V : Type} [Fintype V]

private lemma dom_self (P : Prob V) {b : ℝ} (hb : 0 ≤ b) : P.dom b P := by
  intro x
  exact le_mul_of_one_le_left (P.nn x) (Real.one_le_exp hb)

private lemma cover (P : Prob V) (E : V → V → Prop) {n : ℕ} (B : Fin n → V → V → Prop) :
    P.pairMass E ≤ P.pairMass (fun x y => E x y ∧ ¬ ∃ j, B j x y) +
      ∑ j, P.pairMass (B j) := by
  let T := P.prod P
  let h (F : V → V → Prop) (z : V × V) : ℝ := if F z.1 z.2 then 1 else 0
  let D := fun x y => E x y ∧ ¬ ∃ j, B j x y
  change T.avg (h E) ≤ T.avg (h D) + ∑ j, T.avg (h (B j))
  rw [← T.avg_sum univ (fun j => h (B j)),← T.avg_add]
  apply T.avg_mono
  intro z
  have hn (F : V → V → Prop) : 0 ≤ h F z := by unfold h; split <;> norm_num
  have hs : 0 ≤ ∑ j, h (B j) z := sum_nonneg fun _ _ => hn _
  by_cases he : E z.1 z.2
  · by_cases hb : ∃ j, B j z.1 z.2
    · obtain ⟨j,hj⟩ := hb
      have hl : h (B j) z ≤ ∑ i, h (B i) z :=
        single_le_sum (f:=fun i => h (B i) z) (fun _ _ => hn _) (mem_univ j)
      exact (show h E z = h (B j) z by simp [h,he,hj]).le.trans
        (hl.trans (le_add_of_nonneg_left (hn _)))
    · have hd : D z.1 z.2 := ⟨he,hb⟩
      exact (show h E z = h D z by simp only [h,he,hd,ite_true]).le.trans
        (le_add_of_nonneg_right hs)
  · exact (show h E z = 0 by simp [h,he]).le.trans (add_nonneg (hn _) hs)

private lemma descend (p : ℕ) (h : HasSplit (V:=V) p) (hp : 1 ≤ p) (π : Prob V) :
    ∃ ν : Prob V, ν.dom (rCost p p) π ∧
      ν.pairMass Full ≤ (sc p 3)⁻¹ * ((2:ℝ)^p+1)^p := by
  obtain ⟨rare,hfull,hend,hstep⟩ := h
  let n := 2^p
  let z := (sc p 3)⁻¹
  have hz : 0 ≤ z := inv_nonneg.mpr (sc_pos _ _).le
  have hn : 0 < n := by unfold n; positivity
  have aux (k : ℕ) (hk : 1 ≤ k) (hkp : k ≤ p) (q : ℕ) (hq : 1 ≤ q)
      (hqp : q ≤ n^(p-k)) (P : Prob V) (E : Fin q → V → V → Prop)
      (hE : ∀ j, PairOK (E j)) (hr : ∀ j, rare k P (E j)) :
      ∃ ν : Prob V, ν.dom (rCost p k) P ∧
        ∀ j, ν.pairMass (E j) ≤ z*((n:ℝ)+1)^k := by
    induction k, hk using Nat.le_induction generalizing q P with
    | base =>
      exact ⟨P,dom_self _ (r_pos _ _).le,fun j => (hend _ _ (hE _) (hr j)).trans
        (le_mul_of_one_le_right hz (one_le_pow₀ (by simp)))⟩
    | succ k hk ih =>
      have hq' : q ≤ n^p := hqp.trans (Nat.pow_le_pow_right hn (Nat.sub_le ..))
      obtain ⟨μ,B,hB,hBr,hdom,hmiss⟩ := hstep k q hk hkp hq hq' P E hE hr
      let e : Fin q × Fin n ≃ Fin (q*n) := finProdFinEquiv
      let C (j : Fin (q*n)) := B (e.symm j).1 (e.symm j).2
      have hcard : q*n ≤ n^(p-k) := by
        rw [show p-k=p-(k+1)+1 by omega,pow_succ]
        exact Nat.mul_le_mul_right _ hqp
      obtain ⟨ν,hν,hC⟩ := ih (by omega) (q*n) (Nat.mul_pos hq hn) hcard μ C
        (fun j => hB _ _) (fun j => hBr _ _)
      refine ⟨ν,hdom ν hν,fun j => (cover ν (E j) (B j)).trans ?_⟩
      have hh : ∑ l, ν.pairMass (B j l) ≤ n*(z*((n:ℝ)+1)^k) := by
        have hh' (l : Fin n) : ν.pairMass (B j l) ≤ z*((n:ℝ)+1)^k := by
          simpa only [C,Equiv.symm_apply_apply] using hC (e (j,l))
        simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
          sum_le_sum (s:=univ) (fun l _ => hh' l)
      have hz' : z ≤ z * ((n:ℝ)+1)^k := le_mul_of_one_le_right hz (one_le_pow₀ (by simp))
      exact (add_le_add ((hmiss ν hν j).trans hz') hh).trans (le_of_eq (by rw [pow_succ];ring))
  obtain ⟨ν,hν,hm⟩ := aux p hp le_rfl 1 le_rfl (by simp) π (fun _ => Full)
    (fun _ => ⟨fun _ hx => hx rfl,fun _ _ h => Ne.symm h⟩) (fun _ => hfull π)
  refine ⟨ν,hν,?_⟩
  simpa only [n,Nat.cast_pow,Nat.cast_ofNat] using hm 0

private def flat (V : Type) [Fintype V] [Nonempty V] : Prob V where
  w _ := (Fintype.card V : ℝ)⁻¹
  nn _ := by positivity
  total := by simp [Fintype.card_ne_zero]

private lemma separated (ν : Prob V) (h : ∀ x, ν.w x ≤ 1/4) :
    3/4 ≤ ν.pairMass Full := by
  unfold Prob.pairMass Prob.mass
  rw [Prob.avg_prod]
  apply Prob.le_avg
  intro x
  have hd : ν.avg (fun y => if Full x y then (1:ℝ) else 0) = 1 - ν.w x := by
    have hfun (y : V) : (if Full x y then (1:ℝ) else 0) = 1 - (if x = y then 1 else 0) := by
      by_cases he : x = y <;> simp [Full,he]
    simp only [hfun,Prob.avg_sub,Prob.avg_const]
    simp [Prob.avg]
  change 3/4 ≤ ν.avg (fun y => if Full x y then (1:ℝ) else 0)
  linarith only [h x,hd]

private lemma iteration_small :
    ∀ᶠ p : ℕ in atTop, (sc p 3)⁻¹ * ((2:ℝ)^p+1)^p ≤ 1/4 := by
  filter_upwards [eventually_ge_atTop 1,sc_absorb_layer (by decide : 1+1<3) 4 2]
    with p hp hh
  rw [inv_mul_eq_div,div_le_div_iff₀ (sc_pos _ _) (by norm_num),one_mul,n_eq]
  have h2 := sc_two hp 1
  have hb : sc p 1 + 1 ≤ (sc p 1)^2 := by nlinarith
  have h := pow_le_pow_left₀ (by linarith) hb p
  rw [← pow_mul,mul_comm 2] at h
  linarith only [h,hh p le_rfl]

private lemma iteration_large :
    ∀ᶠ p : ℕ in atTop, 4 * Real.exp (rCost p p) ≤
      ((2^(scN p 1000):ℕ):ℝ) := by
  filter_upwards [eventually_ge_atTop 1, sc_absorb_one (by decide : 901<1000) 8] with p hp h
  push_cast
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_exp,Real.log_pow]
  change Real.log 4 + rCost p p ≤ sc p 1000 * Real.log 2
  have h4 : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have h5 := r_upper (p:=p) hp le_rfl
  have h6 := sc_one p 901
  have h7 := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (sc_pos p 1000).le
  linarith only [h,h4,h5,h6,h7]

omit [Fintype V] in
private lemma monochromatic {n : ℕ} {c : Finset V → Bool} {x : Fin n → V} {b : Bool}
    (hx : Clique c b Full x) :
    ∃ S : Finset V, S.card = n ∧ ∃ color, ∀ e : Finset V, e ⊆ S → e.card = 3 → c e = color := by
  classical
  refine ⟨univ.image x,by rw [card_image_of_injective _ hx.1,card_univ,Fintype.card_fin],b,?_⟩
  intro e he h3
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp h3
  obtain ⟨s,_,rfl⟩ := mem_image.mp (he (mem_insert_self i _))
  obtain ⟨t,_,rfl⟩ := mem_image.mp (he (mem_insert_of_mem (mem_insert_self j _)))
  obtain ⟨u,_,rfl⟩ := mem_image.mp (he (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
  exact hx.2.2 s t u (fun h => hij (congrArg x h)) (fun h => hik (congrArg x h))
    (fun h => hjk (congrArg x h))

theorem integrate (h : Splitting) : Growth := by
  filter_upwards [eventually_ge_atTop 1,h,iteration_small,iteration_large] with p hp hs hh hN
  let N := 2^(scN p 1000)
  have hn : 2^p ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    have hh : p ≤ scN p 1000 := by
      exact_mod_cast (show (p:ℝ) ≤ scN p 1000 from le_sc hp (by decide))
    exact Nat.pow_le_pow_right (by norm_num) hh
  have : NeZero N := ⟨by unfold N; positivity⟩
  intro c
  by_cases hb : Avoid c false (2^p)
  · by_cases hr : Avoid c true (2^p)
    · obtain ⟨ν,hν,hv⟩ := descend p (hs (Fin N) hn c hb hr) hp (flat (Fin N))
      have hw (x) : ν.w x ≤ 1/4 := by
        apply (hν x).trans
        change Real.exp (rCost p p) * (Fintype.card (Fin N) : ℝ)⁻¹ ≤ _
        rw [Fintype.card_fin,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
        exact (mul_comm ..).le.trans hN
      exact False.elim (by linarith only [separated ν hw,hv,hh])
    · unfold Avoid at hr
      obtain ⟨x,hx⟩ := not_forall.mp hr
      exact monochromatic (not_not.mp hx)
  · unfold Avoid at hb
    obtain ⟨x,hx⟩ := not_forall.mp hb
    exact monochromatic (not_not.mp hx)

end Iteration

theorem diagonal (h : Splitting) : Growth := Iteration.integrate h

end R3

end
