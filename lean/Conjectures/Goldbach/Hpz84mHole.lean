import Mathlib
/- Based on the task brief and the collision kernel of Le Cao.
   A missing edge controls one endpoint. A path then controls every value. -/
open Finset
namespace Gap84
noncomputable section
variable {n : ℕ} {H : ℕ} {x : Fin n → ℤ}

lemma grow (h : StrictMono x) {i j : Fin n} (hij : i.val ≤ j.val) :
    x i + j.val ≤ x j + i.val := by
  generalize he : j.val = k at *
  induction k generalizing j with
  | zero =>
    have : i = j := Fin.ext (by omega)
    subst i
    omega
  | succ k ih =>
    by_cases ht : i.val = k + 1
    · have : i = j := Fin.ext (by omega)
      subst i
      omega
    let p : Fin n := ⟨k,by omega⟩
    have h1 := h (show p < j from show k < j.val by omega)
    have h2 := ih (j := p) rfl (by omega)
    omega

lemma dist_imp (h : StrictMono x) (i j : Fin n) (hi : |x i - x j| ≤ (H : ℤ)) :
    Nat.dist i.val j.val ≤ H := by
  rw [abs_le] at hi
  rcases le_total i.val j.val with hij|hij
  · have := grow h hij; unfold Nat.dist; omega
  · have := grow h hij; unfold Nat.dist; omega

lemma missing (hn : 0 < H) (hh : H < n) (h : StrictMono x)
    (hg : ∃ i j : Fin n, i.val+1 = j.val ∧ x i + 1 < x j) :
    ∃ s t : Fin n, Nat.dist s.val t.val ≤ H ∧ ¬ |x s - x t| ≤ (H : ℤ) := by
  obtain ⟨i,j,hij,hx⟩ := hg
  let s : Fin n := ⟨j.val-H,by omega⟩
  let t : Fin n := ⟨s.val+H,by dsimp [s]; omega⟩
  have hl := grow h (i := s) (j := i) (by dsimp [s]; omega)
  have hr := grow h (i := j) (j := t) (by dsimp [s,t]; omega)
  have ht : t.val = s.val+H := rfl
  refine ⟨s,t,by unfold Nat.dist; omega, ?_⟩
  rw [abs_le]
  omega


lemma chain (y : Fin n → ℝ) (E : Fin n → Fin n → ℝ)
    (he : ∀ i j, 0 ≤ E i j)
    (hy : ∀ i j : Fin n, i.val+1 = j.val → (y j-y i)^2 ≤ E i j)
    (i j : Fin n) (h : i.val ≤ j.val) :
    (y j - y i)^2 ≤ ((n:ℝ)-1) * ∑ k, ∑ l, E k l := by
  let z := fun t : ℕ => if ht : t < n then y ⟨t,ht⟩ else 0
  let S := Ico i.val j.val
  have h1 := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun k => z (k+1)-z k)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,S,sum_Ico_sub z h,Nat.card_Ico] at h1
  have hz (a : Fin n) : z a.val = y a := dite_eq_left a.isLt
  rw [hz,hz] at h1
  refine h1.trans (mul_le_mul (by rw [le_sub_iff_add_le]; exact_mod_cast (show j.val-i.val+1 ≤ n by omega)) ?_
    (sum_nonneg fun _ _ => sq_nonneg _) (by apply sub_nonneg.mpr; exact_mod_cast (show 1 ≤ n by omega)))
  rw [sum_fin_eq_sum_range]
  apply le_trans (b := ∑ t ∈ S, if ht : t < n then ∑ l, E ⟨t,ht⟩ l else 0)
  · refine sum_le_sum fun k hk => ?_
    have hmem := mem_Ico.mp hk
    have hk0 : k < n := by omega
    have hk1 : k+1 < n := by omega
    simp only [z,dite_eq_left hk0,dite_eq_left hk1]
    exact (hy ⟨k,hk0⟩ ⟨k+1,hk1⟩ rfl).trans
      (single_le_sum (f := E ⟨k,hk0⟩) (fun _ _ => he _ _) (mem_univ _))
  · refine sum_le_sum_of_subset_of_nonneg (fun k hk => mem_range.mpr ((mem_Ico.mp hk).2.trans j.isLt)) ?_
    intro k hk _
    rw [dite_eq_left (mem_range.mp hk)]
    exact sum_nonneg (fun _ _ => he _ _)


lemma energy (h : StrictMono x) (v w : Fin n → ℝ) (b L : ℝ) (hb : 0 < b)
    (hw : ∀ i, b ≤ v i ∧ 0 ≤ w i) (hw2 : (∑ i, (w i)^2) = 1)
    (eig : ∀ i : Fin n, (∑ j : Fin n, if Nat.dist i.val j.val ≤ H then v j else 0) = L * v i) :
    ∃ E : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ E i j) ∧
      (∀ i j, Nat.dist i.val j.val ≤ H → (b*(w i / v i) - b*(w j / v j))^2 ≤ E i j) ∧
      (∀ i j, Nat.dist i.val j.val ≤ H → ¬ |x i - x j| ≤ (H : ℤ) → (b*(w i / v i))^2 ≤ E i j) ∧
      (∑ i, ∑ j, E i j) = 2 * (L - ∑ i, ∑ j,
        if |x i - x j| ≤ (H : ℤ) then w i * w j else 0) := by
  let r := fun i => w i / v i
  let F := fun i j : Fin n => if Nat.dist i.val j.val ≤ H then (r i)^2 * v i * v j else 0
  let G := fun i j => if |x i - x j| ≤ (H : ℤ) then w i * w j else 0
  let E := fun i j => F i j + F j i - 2 * G i j
  have vp (i) := hb.trans_le (hw i).1
  have rwv (i) : r i * v i = w i := div_mul_cancel₀ _ (vp i).ne'
  have hb2 (i j) : b^2 ≤ v i * v j := by
    rw [sq]; exact mul_le_mul (hw i).1 (hw j).1 hb.le (vp i).le
  have hv2 (i) : (r i)^2 * v i * v i = (w i)^2 := by rw [←rwv i,mul_pow];ring
  have hh (i j : Fin n) (hd : Nat.dist i.val j.val ≤ H) :
      E i j = (r i)^2 * v i * v j + (r j)^2 * v j * v i - 2 * G i j := by
    simp only [E,F,ite_eq_left hd, Nat.dist_comm j.val i.val]
  have hy (i j : Fin n) (hd : Nat.dist i.val j.val ≤ H) :
      (b*r i-b*r j)^2 ≤ E i j := by
    have hg : G i j ≤ w i * w j := by
      unfold G; split; exact le_rfl; exact mul_nonneg (hw i).2 (hw j).2
    rw [hh i j hd]
    rw [← rwv i, ← rwv j] at hg
    nlinarith only [hg,mul_le_mul_of_nonneg_right (hb2 i j) (sq_nonneg (r i-r j))]
  refine ⟨E,?_,hy,?_,?_⟩
  · intro i j
    by_cases hd : Nat.dist i.val j.val ≤ H
    · exact (sq_nonneg _).trans (hy i j hd)
    have hg := mt (dist_imp h i j) hd
    simp [E,F,G,Nat.dist_comm j.val i.val,hd,hg]
  · intro i j hd hne
    rw [hh i j hd, show G i j = 0 by simp [G,hne]]
    change (b*r i)^2 ≤ _
    have h1 := vp i
    have h2 := vp j
    nlinarith only [mul_le_mul_of_nonneg_right (hb2 i j) (sq_nonneg (r i)),
      mul_nonneg (sq_nonneg (r j)) (mul_nonneg h2.le h1.le)]
  · have hf : ∑ i, ∑ j, F i j = L := by
      calc
        _ = ∑ i, L * (w i)^2 := by
          refine sum_congr rfl fun i _ => ?_
          calc
            _ = (r i)^2 * v i * ∑ j : Fin n, if Nat.dist i.val j.val ≤ H then v j else 0 := by
              rw [mul_sum]; simp only [F,mul_ite,mul_zero]
            _ = _ := by rw [eig,←hv2 i]; ring
        _ = _ := by rw [←mul_sum,hw2,mul_one]
    have hf' : ∑ i, ∑ j, F j i = L := by rw [sum_comm]; exact hf
    simp only [E,sum_sub_distrib,sum_add_distrib,hf,hf',←mul_sum]
    unfold G; ring


end
end Gap84



theorem Conjectures.Goldbach.Hpz84mHole : (by
  classical
  exact
    ∀ (n H : ℕ) (x : Fin n → ℤ) (v w : Fin n → ℝ) (b L : ℝ),
      0 < H → H < n → StrictMono x →
      (∃ i j : Fin n, i.val+1 = j.val ∧ x i + 1 < x j) →
      0 < b → (∀ i, b ≤ v i ∧ 0 ≤ w i) →
      (∑ i, (v i)^2) = 1 → (∑ i, (w i)^2) = 1 →
      (∀ i : Fin n, (∑ j : Fin n, if Nat.dist i.val j.val ≤ H then v j else 0) = L * v i) →
      b^2 ≤ 4 * (n : ℝ) * (L - ∑ i, ∑ j,
        if |x i - x j| ≤ (H : ℤ) then w i * w j else 0)) := by
  classical
  intro n H x v w b L hh hn hx hg hb hw hv2 hw2 heig
  obtain ⟨s,t,hst,hg'⟩ := Gap84.missing hh hn hx hg
  obtain ⟨E,hE,h1,h2,h3⟩ := Gap84.energy hx v w b L hb hw hw2 heig
  let y := fun i => b*(w i/v i)
  let D := ∑ i, ∑ j, E i j
  have hs : (y s)^2 ≤ D := by
    apply (h2 s t hst hg').trans
    apply le_trans (b := ∑ j, E s j)
    · exact Finset.single_le_sum (f := E s) (fun j _ => hE _ _) (Finset.mem_univ _)
    · exact Finset.single_le_sum (f := fun i => ∑ j, E i j)
        (fun i _ => Finset.sum_nonneg (fun j _ => hE _ _)) (Finset.mem_univ _)
  have hy (i j : Fin n) (hij : i.val+1 = j.val) : (y j-y i)^2 ≤ E i j := by
    rw [sub_sq_comm]
    exact h1 i j (by unfold Nat.dist; omega)
  have hbound (i) : (y i)^2 ≤ 2*n*D := by
    have hd : (y i-y s)^2 ≤ ((n:ℝ)-1)*D := by
      rcases le_total s.val i.val with h|h
      · exact Gap84.chain y E hE hy s i h
      · rw [sub_sq_comm]; exact Gap84.chain y E hE hy i s h
    nlinarith only [hs,hd,sq_nonneg (y i-2*y s)]
  have hs' : b^2 ≤ 2*n*D := by
    calc
      _ = ∑ i, b^2*(w i)^2 := by rw [←Finset.mul_sum,hw2,mul_one]
      _ ≤ ∑ i, (2*n*D)*(v i)^2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi : y i * v i = b * w i := by
          dsimp [y]
          rw [mul_assoc,div_mul_cancel₀ _ (hb.trans_le (hw i).1).ne']
        rw [← mul_pow,←hi,mul_pow]
        exact mul_le_mul_of_nonneg_right (hbound i) (sq_nonneg _)
      _ = _ := by rw [←Finset.mul_sum,hv2,mul_one]
  unfold D at hs'
  rw [h3] at hs'
  linarith only [hs']
