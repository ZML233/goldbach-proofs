import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Int.Interval
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz69vGaps : (by
  classical
  exact
    ∀ (M A B : Finset ℤ) (L : ℕ) (P : ℤ → ℝ), 0 < L →
      (∀ m ∈ M, ∀ a ∈ A, ∀ b ∈ B, a+b ∉ Finset.Ioc (m-(L : ℤ)) m) →
      (∀ t : ℤ, t ∉ B → P t = P (t-1) - 1) →
      let F := M.product A
      let Y := F.image (fun e => e.1-e.2)
      let C := ∑ y ∈ Y, (((F.filter (fun e => e.1-e.2 = y)).card : ℝ)^2)
      let U := Y.biUnion (fun y => Finset.Icc (y-(L : ℤ)) y)
      let k := (L+1)/2
      let d := (L : ℝ) + k
      (d^3-d)*((M.card : ℝ)*A.card)^2 ≤ 12*(k : ℝ)*C*(∑ t ∈ U, (P t)^2)) := by
  classical
  have merge :
    ∀ (L : ℕ) (Y : Finset ℤ) (P : ℤ → ℝ), 0 < L →
      (∀ y ∈ Y, ∀ t ∈ Finset.Ioc (y-(L : ℤ)) y, P t = P (t-1) - 1) →
      let U := Y.biUnion (fun y => Finset.Icc (y-(L : ℤ)) y)
      let k := (L+1)/2
      let d := (L : ℝ) + k
      (d^3-d)*(Y.card : ℝ) ≤ 12*(k : ℝ)*(∑ t ∈ U, (P t)^2) := by
    have ramp :
      ∀ (L r : ℕ) (c : ℝ), 0 < L → 0 < r →
        let k := (L+1)/2
        let d := (L : ℝ) + k
        let E := ∑ i ∈ Finset.range (L+r), (c-(i : ℝ))^2
        let B := (d^3-d)*(r : ℝ)
        B ≤ 12*(k : ℝ)*E ∧
          (B = 12*(k : ℝ)*E ↔ 2*c+1 = (L : ℝ)+r ∧ (r = k ∨ r = L/2)) := by
      intro L r c hl hr k d E B
      have sum (m : ℕ) : 12*(∑ i ∈ Finset.range m, (c-(i:ℝ))^2) =
          (m:ℝ)^3-m+3*m*(2*c+1-m)^2 := by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ,mul_add,ih,Nat.cast_succ]
          ring
      have hk : (0:ℝ) < k := by exact_mod_cast (show 0 < k by unfold k;omega)
      have hL : (0:ℝ) < L := by exact_mod_cast hl
      have hR : (0:ℝ) < r := by exact_mod_cast hr
      let D := (k:ℝ)*(((L:ℝ)+r)^3-((L:ℝ)+r))-B
      have eq : 12*(k:ℝ)*E-B = D + (3*(k*((L:ℝ)+r)))*(2*c+1-((L:ℝ)+r))^2 := by
        rw [mul_comm 12,mul_assoc]
        unfold E D
        rw [sum,Nat.cast_add]
        ring
      have dp : 0 ≤ D ∧ (D = 0 ↔ r = k ∨ r = L/2) := by
        by_cases e : r=k ∨ r=L/2
        · have u : D = 0 := by
            unfold D B d
            rcases e with e|e
            · rw [e];ring
            · by_cases a : r=k
              · rw [a];ring
              have t : (L:ℝ) = 2*(r:ℝ)+1 := by exact_mod_cast (show L = 2*r+1 by unfold k at a;omega)
              have s : (k:ℝ) = r+1 := by exact_mod_cast (show k = r+1 by unfold k;omega)
              rw [t,s];ring
          exact ⟨u.ge,iff_of_true u e⟩
        have p : 0 < D := by
          rcases (show L = 2*k ∨ L+1 = 2*k by unfold k;omega) with a|a
          · have t : (L:ℝ) = 2*k := by exact_mod_cast a
            have u : D = k*((r:ℝ)-k)*(((r:ℝ)-k)*(r+8*(k:ℝ))+2) := by
              unfold D B d
              rw [t];ring
            rw [u]
            rcases (show r+1 ≤ k ∨ k+1 ≤ r by omega) with b|b
            · have v : (r:ℝ)+1 ≤ k := by exact_mod_cast b
              exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hk (by linarith))
                (by nlinarith [mul_nonneg (show 0 ≤ (k:ℝ)-r-1 by linarith) (show 0 ≤ (r:ℝ)+8*k by linarith)])
            · have v : (k:ℝ)+1 ≤ r := by exact_mod_cast b
              have l : 0 < (r:ℝ)-k := by linarith
              exact mul_pos (mul_pos hk l) (add_pos (mul_pos l (by linarith)) (by norm_num))
          · have t : (L:ℝ) = 2*k-1 := by
              have s : (L:ℝ)+1 = 2*k := by exact_mod_cast a
              linarith
            have u : D = k*((r:ℝ)-k)*((r:ℝ)-k+1)*(r+4*(L:ℝ)) := by
              unfold D B d
              rw [t];ring
            rw [u]
            refine mul_pos ?_ (by linarith)
            rcases (show r+2 ≤ k ∨ k+1 ≤ r by omega) with b|b
            · have v : (r:ℝ)+2 ≤ k := by exact_mod_cast b
              exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hk (by linarith)) (by linarith)
            · have v : (k:ℝ)+1 ≤ r := by exact_mod_cast b
              exact mul_pos (mul_pos hk (by linarith)) (by linarith)
        exact ⟨p.le,iff_of_false p.ne' e⟩
      have m := mul_pos (show (0:ℝ) < 3 by norm_num) (mul_pos hk (add_pos hL hR))
      constructor
      · rw [← sub_nonneg,eq]
        exact add_nonneg dp.1 (mul_nonneg m.le (sq_nonneg _))
      · rw [eq_comm,← sub_eq_zero,eq,add_eq_zero_iff_of_nonneg dp.1 (mul_nonneg m.le (sq_nonneg _)),dp.2]
        simp [m.ne',sub_eq_zero,and_comm]
    intro L Y P hl h U k d
    let I := fun y : ℤ => Finset.Icc (y-(L:ℤ)) y
    change (d^3-d)*(Y.card : ℝ) ≤ 12*(k : ℝ)*(∑ t ∈ Y.biUnion I, (P t)^2)
    clear U
    induction Y using Finset.strongInductionOn with
    | _ Y ih =>
      rcases Y.eq_empty_or_nonempty with e|ne
      · simp [e]
      let a := Y.min' ne
      let b := Y.max' ne
      have ha : a ∈ Y := Finset.min'_mem _ _
      have hb : b ∈ Y := Finset.max'_mem _ _
      have rng (y) (hy : y ∈ Y) : a ≤ y ∧ y ≤ b := ⟨Finset.min'_le _ _ hy,Finset.le_max' _ _ hy⟩
      have ab := (rng b hb).1
      by_cases span : ∀ t : ℤ, a-L < t → t ≤ b → ∃ y ∈ Y, t ∈ Finset.Ioc (y-(L:ℤ)) y
      · have step (t : ℤ) (l : a-L < t) (u : t ≤ b) : P t = P (t-1)-1 := by
          obtain ⟨y,hy,ht⟩ := span t l u
          exact h y hy t ht
        let r := (b+1-a).toNat
        have hr : 0 < r := by unfold r;omega
        have cr : Y.card ≤ r := by
          have sub : Y ⊆ Finset.Icc a b := fun y hy => Finset.mem_Icc.mpr (rng y hy)
          exact (Finset.card_le_card sub).trans_eq (Int.card_Icc _ _)
        let f := fun i : ℕ => a-(L:ℤ)+i
        have fp (i : ℕ) (hi : i < L+r) : P (f i) = P (a-L) - (i:ℝ) := by
          induction i with
          | zero => simp [f]
          | succ i ih =>
            have e : f (i+1) - 1 = f i := by unfold f;omega
            rw [step _ (by unfold f;omega) (by unfold f;unfold r at hi;omega),e,ih (by omega),Nat.cast_succ]
            ring
        have pos : 0 ≤ d^3-d := by
          have dl : 1 ≤ d := by
            unfold d
            exact_mod_cast (show 1 ≤ L+k by omega)
          have t : 0 ≤ d*(d-1)*(d+1) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
          linarith
        have sub : (Finset.range (L+r)).image f ⊆ Y.biUnion I := by
          intro t ht
          obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
          have l := Finset.mem_range.mp hi
          unfold r at l
          by_cases m : f i = a-L
          · exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_Icc.mpr (by omega)⟩
          have left : a-L < f i := by unfold f at m ⊢;omega
          obtain ⟨y,hy,ht⟩ := span (f i) left (by unfold f;omega)
          exact Finset.mem_biUnion.mpr ⟨y,hy,Finset.Ioc_subset_Icc_self ht⟩
        have es : (∑ i ∈ Finset.range (L+r), (P (a-L)-(i:ℝ))^2) ≤ ∑ t ∈ Y.biUnion I, (P t)^2 := by
          apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _))
          rw [Finset.sum_image (show Set.InjOn f ↑(Finset.range (L+r)) from fun i _ j _ e => by unfold f at e;omega)]
          exact le_of_eq (Finset.sum_congr rfl fun i hi => by rw [fp i (Finset.mem_range.mp hi)])
        exact (mul_le_mul_of_nonneg_left (show (Y.card:ℝ) ≤ r by exact_mod_cast cr) pos).trans
          ((ramp L r (P (a-L)) hl hr).1.trans (mul_le_mul_of_nonneg_left es
            (mul_nonneg (by norm_num) (Nat.cast_nonneg _))))
      · push Not at span
        obtain ⟨t,l,u,miss⟩ := span
        let A := Y.filter fun y => y < t
        let B := Y.filter fun y => t ≤ y
        have sep (y) (hy : y ∈ B) : t ≤ y-L := by
          obtain ⟨m,e⟩ := Finset.mem_filter.mp hy
          by_contra! lt
          exact miss y m (Finset.mem_Ioc.mpr ⟨lt,e⟩)
        have sa : A ⊂ Y := ⟨Finset.filter_subset _ _,fun m => (Finset.mem_filter.mp (m hb)).2.not_ge u⟩
        have sb : B ⊂ Y := ⟨Finset.filter_subset _ _,fun m => l.not_ge (sep a (m ha))⟩
        have eq : Y = A ∪ B := by ext y;simp [A,B,← and_or_left,lt_or_ge]
        have dj : Disjoint A B := Finset.disjoint_left.mpr fun _ i j =>
          (Finset.mem_filter.mp i).2.not_ge (Finset.mem_filter.mp j).2
        have dis : Disjoint (A.biUnion I) (B.biUnion I) := by
          apply Finset.disjoint_left.mpr
          intro x m n
          obtain ⟨i,hi,xi⟩ := Finset.mem_biUnion.mp m
          obtain ⟨j,hj,xj⟩ := Finset.mem_biUnion.mp n
          exact (Finset.mem_filter.mp hi).2.not_ge (((sep j hj).trans
            (Finset.mem_Icc.mp xj).1).trans (Finset.mem_Icc.mp xi).2)
        rw [eq,Finset.card_union_of_disjoint dj,Nat.cast_add,Finset.union_biUnion,
          Finset.sum_union dis,mul_add,mul_add]
        exact add_le_add (ih A sa (fun y m => h y (sa.1 m))) (ih B sb (fun y m => h y (sb.1 m)))
  intro M A B L P hl avoid step F Y C U k d
  have h : ∀ y ∈ Y, ∀ t ∈ Finset.Ioc (y-(L : ℤ)) y, P t = P (t-1) - 1 := by
    intro y hy t ht
    obtain ⟨⟨m,a⟩,e,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hm,ha⟩ := Finset.mem_product.mp e
    apply step
    intro hb
    apply avoid m hm a ha t hb
    simp only [Finset.mem_Ioc] at ht ⊢
    omega
  have bound : (d^3-d)*(Y.card : ℝ) ≤ 12*(k : ℝ)*(∑ t ∈ U, (P t)^2) := merge L Y P hl h
  let g := fun e : ℤ × ℤ => e.1-e.2
  let f := fun y => ((F.filter fun e => g e = y).card : ℝ)
  have sum : (M.card : ℝ)*A.card = ∑ y ∈ Y, f y := by
    have eq : F.card = ∑ y ∈ Y, (F.filter fun e => g e = y).card :=
      Finset.card_eq_sum_card_fiberwise (fun e he => Finset.mem_image_of_mem g he)
    rw [show F.card = M.card*A.card from Finset.card_product _ _] at eq
    unfold f
    exact_mod_cast eq
  have pos : 0 ≤ d^3-d := by
    have dl : 1 ≤ d := by
      unfold d
      exact_mod_cast (show 1 ≤ L+k by omega)
    have e : 0 ≤ d*(d-1)*(d+1) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  have cs : ((M.card : ℝ)*A.card)^2 ≤ Y.card*C := by
    rw [sum]
    exact sq_sum_le_card_mul_sum_sq (s := Y) (f := f)
  have cp : 0 ≤ C := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (mul_le_mul_of_nonneg_left cs pos).trans
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right bound cp).trans_eq
  ring
