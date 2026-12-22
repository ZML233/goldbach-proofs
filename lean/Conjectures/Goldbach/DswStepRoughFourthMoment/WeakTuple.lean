import Mathlib.Algebra.BigOperators.Fin
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakCounting
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakWindowOrth

section
-- WeakTuple
open Finset Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
abbrev Rows (K : Type) [Field K] := Fin 4 → (Polynomial K × Polynomial K)
def signed (i : Fin 4) (t : Polynomial K) := if i.val < 2 then t else -t
def prodD (x : Rows K) := ∏ i, (x i).1
def num4 (x : Rows K) := ∑ i, signed i (x i).2 * ∏ k ∈ univ.erase i, (x k).1
def window (D Z : Polynomial K) (j : ℕ) : Prop :=
  Z % D = 0 ∨ (Z % D).natDegree + j < D.natDegree

theorem avg_window (ψ : K → ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) (hne : ∃ x, ψ x≠1) (D P : Polynomial K) (hD : D.Monic) (j : ℕ) :
    (∑ u ∈ Mi.V K j, Mi.E ψ D (u*P)) =
      if window D P j then (Fintype.card K : ℂ)^j else 0 := by
  classical
  have eq (u : Polynomial K) : Mi.E ψ D (u*P)=Mi.E ψ D (u*(P % D)) := by
    unfold Mi.E
    rw [Polynomial.mul_mod u P D,Polynomial.mul_mod u (P % D) D,(Polynomial.mod_eq_self_iff hD.ne_zero).mpr (degree_mod_lt P hD.ne_zero)]
  simp_rw [eq]
  by_cases hp : P % D=0
  · simp [window,hp,Mi.E,char_zero ψ ha hn,Mi.cardV]
  · have hdeg : (P % D).natDegree<D.natDegree := by
      have h := degree_mod_lt P hD.ne_zero
      rw [degree_eq_natDegree hp,degree_eq_natDegree hD.ne_zero] at h
      exact WithBot.coe_lt_coe.mp h
    have G := WeakWindowOrth.avg ψ ha hn hne D (P % D) hD hp hdeg j
    have hq : (Fintype.card K:ℂ)^j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
    have ge := (div_eq_iff hq).mp G
    change (∑ u ∈ (univ : Finset (Fin j → K)).image WeakWindowOrth.val, _) = _
    rw [sum_image (WeakWindowOrth.val_inj j).injOn]
    simpa [window,hp,Mi.E,ite_mul] using ge

lemma E_neg (ψ : K → ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) (D P : Polynomial K) :
    Mi.E ψ D (-P) = conj (Mi.E ψ D P) := by
  apply mul_left_cancel₀ (a:=Mi.E ψ D P) (norm_ne_zero_iff.mp (by unfold Mi.E;rw [hn];norm_num))
  rw [← Mi.eadd ψ ha,add_neg_cancel,Complex.mul_conj']
  simp [Mi.E,char_zero ψ ha hn,hn]

theorem four_expand (ψ : K → ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) (s : Finset (Polynomial K × Polynomial K))
    (hm : ∀ v∈s, v.1.Monic) (θ : Polynomial K) :
    (∑ x ∈ Fintype.piFinset (fun _ : Fin 4 => s), Mi.E ψ (prodD x) (θ*num4 x)) =
      ((‖∑ v ∈ s, Mi.E ψ v.1 (θ*v.2)‖^4:ℝ):ℂ) := by
  classical
  let S : ℂ := ∑ v ∈ s, Mi.E ψ v.1 (θ*v.2)
  have f (i : Fin 4) : (∑ v ∈ s, Mi.E ψ v.1 (θ*signed i v.2)) =
      if i.val<2 then S else conj S := by
    by_cases hi : i.val<2
    · simp [signed,hi,S]
    · simp only [signed,hi,if_false,mul_neg,E_neg ψ ha hn,map_sum,S]
  calc
    _ = ∑ x ∈ Fintype.piFinset (fun _ : Fin 4 => s),
         ∏ i, Mi.E ψ (x i).1 (θ*signed i (x i).2) := by
      apply sum_congr rfl
      intro x hx
      exact (common_phase ψ ha hn (fun i => (x i).1) (fun i => signed i (x i).2)
        (fun i => hm _ (Fintype.mem_piFinset.mp hx i)) θ).symm
    _ = ∏ i : Fin 4, (if i.val<2 then S else conj S) := by
      rw [← Finset.prod_univ_sum (fun _ : Fin 4 => s) (fun i (v : Polynomial K × Polynomial K) => Mi.E ψ v.1 (θ*signed i v.2))]; simp_rw [f]
    _ = _ := by
      change _ = ((‖S‖^4:ℝ):ℂ)
      rw [Fin.prod_univ_four]
      simp only [show ((0:Fin 4):ℕ)<2 by decide, show ((1:Fin 4):ℕ)<2 by decide,
        show ¬((2:Fin 4):ℕ)<2 by decide, show ¬((3:Fin 4):ℕ)<2 by decide,ite_true,ite_false]
      push_cast
      calc
        _ = (S*conj S)^2 := by ring
        _ = _ := by rw [Complex.mul_conj'];ring

theorem four_count (ψ : K → ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) (hne : ∃ x, ψ x≠1) (s : Finset (Polynomial K × Polynomial K))
    (hm : ∀ v∈s, v.1.Monic) (θ : Polynomial K) (j : ℕ) :
    let B := Fintype.piFinset (fun _ : Fin 4 => s)
    let q : ℝ := Fintype.card K
    ((B.filter (fun x => window (prodD x) (θ*num4 x) j)).card:ℝ)*q^j =
      ∑ u ∈ Mi.V K j, ‖∑ v ∈ s, Mi.E ψ v.1 (θ*u*v.2)‖^4 := by
  classical
  let B := Fintype.piFinset (fun _ : Fin 4 => s)
  have hD (x : Rows K) (hx : x∈B) : (prodD x).Monic :=
    monic_prod_of_monic _ _ (fun i _ => hm _ (Fintype.mem_piFinset.mp hx i))
  have hc : (((B.filter (fun x => window (prodD x) (θ*num4 x) j)).card : ℂ) *
      (Fintype.card K:ℂ)^j) =
      ∑ u ∈ Mi.V K j, ((‖∑ v ∈ s, Mi.E ψ v.1 (θ*u*v.2)‖^4:ℝ):ℂ) := by
    calc
      _ = ∑ x ∈ B, (if window (prodD x) (θ*num4 x) j then (Fintype.card K:ℂ)^j else 0) := by
        rw [←Finset.sum_filter]; simp
      _ = ∑ x ∈ B, ∑ u ∈ Mi.V K j, Mi.E ψ (prodD x) (u*(θ*num4 x)) :=
        sum_congr rfl (fun x hx => (avg_window ψ ha hn hne _ _ (hD x hx) j).symm)
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro u _
        simpa only [mul_assoc,mul_left_comm, mul_comm] using four_expand ψ ha hn s hm (θ*u)
  dsimp only
  change ((B.filter (fun x => window (prodD x) (θ*num4 x) j)).card : ℝ) * (Fintype.card K:ℝ)^j = _
  norm_cast at hc ⊢

end DSWWeak
end
end
