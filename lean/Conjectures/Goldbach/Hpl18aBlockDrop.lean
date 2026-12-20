import Mathlib

open Finset
set_option maxHeartbeats 1400000 in
theorem Conjectures.Goldbach.Hpl18aBlockDrop : (by
  classical
  exact
    ∀ (n h : ℕ) (p E : ℕ → ℕ), p 0 = 0 → (∀ i < n, p i < p (i+1)) →
    let F := fun d l : ℕ => l*(d/l)^2 + (2*(d/l)+1)*(d % l)
    let D := fun i : ℕ => ((Finset.range (E i+1)).filter
      (fun d => F d (p (i+1)-p i) ≤ E i)).sup id
    ((∃ f : ℕ → ℕ, f 0 = h ∧ f (p n) = 0 ∧
      ∀ i < n, (∑ j ∈ Finset.Ico (p i) (p (i+1)), (Nat.dist (f j) (f (j+1)))^2) ≤ E i)
     ↔ h ≤ ∑ i ∈ Finset.range n, D i)) := by
  classical
  dsimp only
  intro n h p E h0 hp
  let F := fun x p : ℕ => p*(x/p)^2 + (2*(x/p)+1)*(x % p)
  have lower (x p t : ℕ) (ht : t ≤ p) (g : ℕ → ℕ) (hg : x ≤ ∑ i ∈ range t, g i) :
      F x p ≤ ∑ i ∈ range t, (g i)^2 := by
    let k := x / p
    have hs (y : ℕ) : (2*k+1)*y ≤ y^2 + k*(k+1) := by
      rcases le_or_gt y k with h|h
      · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
        rw [hd]
        nlinarith
      · have h' : k+1 ≤ y := h
        obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h'
        rw [hd]
        nlinarith
    have aux : (2*k+1)*x ≤ (∑ i ∈ range t, (g i)^2) + p*(k*(k+1)) := by
      apply (Nat.mul_le_mul_left _ hg).trans
      rw [mul_sum]
      apply (sum_le_sum (fun i _ => hs (g i))).trans
      rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul, Nat.cast_id]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _
    have he : F x p + p*(k*(k+1)) = (2*k+1)*x := by
      have e : x % p + p*k = x := Nat.mod_add_div x p
      calc
        _ = (2*k+1)*(x % p + p*k) := by change p*k^2 + (2*k+1)*(x % p) + p*(k*(k+1)) = _; ring
        _ = _ := by rw [e]
    omega
  have walk (r : ℕ → ℕ) (m t : ℕ) :
      Nat.dist (r m) (r (m+t)) ≤ ∑ i ∈ range t, Nat.dist (r (m+i)) (r (m+i+1)) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ,← Nat.add_assoc]
      exact (Nat.dist.triangle_inequality _ (r (m+t)) _).trans (Nat.add_le_add_right ih _)
  let l := fun i => p (i+1) - p i
  let U := fun i => (range (E i+1)).filter (fun d => F d (l i) ≤ E i)
  let D := fun i => (U i).sup id
  have hD (i : ℕ) : F (D i) (l i) ≤ E i := by
    have ne : (U i).Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),by simp [F]⟩⟩
    obtain ⟨x,hx,he⟩ := exists_mem_eq_sup (U i) ne id
    unfold D
    rw [he]
    exact (mem_filter.mp hx).2
  have shift (i : ℕ) (hi : i < n) : p i + l i = p (i+1) :=
    Nat.add_sub_of_le (hp i hi).le
  let en := fun (f : ℕ → ℕ) i => ∑ j ∈ Ico (p i) (p (i+1)), (Nat.dist (f j) (f (j+1)))^2
  constructor
  · rintro ⟨f,hf,hz,he⟩
    have step (i : ℕ) (hi : i < n) : Nat.dist (f (p i)) (f (p (i+1))) ≤ D i := by
      let d := Nat.dist (f (p i)) (f (p (i+1)))
      let g := fun t => Nat.dist (f (p i+t)) (f (p i+t+1))
      have ht : d ≤ ∑ t ∈ range (l i), g t := by
        have h := walk f (p i) (l i)
        rw [shift i hi] at h
        exact h
      have hu : ∑ t ∈ range (l i), (g t)^2 ≤ E i := by
        have h := he i hi
        rw [sum_Ico_eq_sum_range] at h
        exact h
      have hd : d ≤ E i := ht.trans ((sum_le_sum (fun t _ =>
        show g t ≤ (g t)^2 by nlinarith [Nat.le_mul_self (g t)])).trans hu)
      have hmem : d ∈ U i := mem_filter.mpr ⟨mem_range.mpr (by omega),
        (lower d (l i) (l i) le_rfl g ht).trans hu⟩
      exact le_sup (f:=id) hmem
    have hh := walk (fun i => f (p i)) 0 n
    simp only [zero_add,h0,hf,hz] at hh
    have hl : Nat.dist h 0 = h := by simp [Nat.dist]
    rw [hl] at hh
    exact hh.trans (sum_le_sum (fun i hi => step i (mem_range.mp hi)))
  · intro bound
    let V := fun (x t i : ℕ) => (x / t)*i + min i (x % t)
    have start (x t : ℕ) : V x t 0 = 0 := by simp [V]
    have last (x t : ℕ) (ht : 0 < t) : V x t t = x := by
      unfold V
      rw [min_eq_right (Nat.mod_lt _ ht).le,Nat.mul_comm,Nat.div_add_mod]
    have mono (x t : ℕ) {i j : ℕ} (h : i ≤ j) : V x t i ≤ V x t j :=
      Nat.add_le_add (Nat.mul_le_mul_left _ h) (min_le_min_right _ h)
    have value (x t : ℕ) (ht : 0 < t) :
        (∑ i ∈ range t, (V x t (i+1) - V x t i)^2) = F x t := by
      let k := x/t
      let m := x % t
      have e (i : ℕ) : (V x t (i+1) - V x t i)^2 =
          k^2 + if i < m then 2*k+1 else 0 := by
        change (k*(i+1)+min (i+1) m - (k*i+min i m))^2 = _
        rw [Nat.mul_succ]
        split
        next h =>
          rw [min_eq_left (show i+1 ≤ m from h),min_eq_left h.le,
            show k*i+k+(i+1) - (k*i+i) = k+1 by rw [show k*i+k+(i+1) = k*i+i+(k+1) by ring,Nat.add_sub_cancel_left]]
          ring
        next h =>
          rw [min_eq_right (by omega : m ≤ i+1),min_eq_right (by omega : m ≤ i),
            show k*i+k+m = k*i+m+k by ring,Nat.add_sub_cancel_left,Nat.add_zero]
      have hf : (range t).filter (fun i => i < m) = range m := by
        ext i
        have h : m < t := Nat.mod_lt _ ht
        simp only [mem_filter,mem_range]
        omega
      simp_rw [e]
      rw [sum_add_distrib,← sum_filter,hf,sum_const,sum_const,card_range,card_range,
        nsmul_eq_mul, Nat.cast_id,nsmul_eq_mul, Nat.cast_id,Nat.mul_comm m]
    have hmono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) : p i ≤ p j := by
      induction j,hij using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ih => exact (ih (by omega)).trans (hp _ hj).le
    have build (t : ℕ) (ht : t ≤ n) : ∃ f : ℕ → ℕ, f 0 = h ∧
        f (p t) = h - ∑ i ∈ range t, D i ∧ ∀ i < t, en f i ≤ E i := by
      induction t with
      | zero => exact ⟨fun _ => h,rfl,by simp,by simp⟩
      | succ t ih =>
        obtain ⟨f,hf,hend,he⟩ := ih (by omega)
        have hl : 0 < l t := Nat.sub_pos_of_lt (hp t ht)
        let g := fun j => if j < p t then f j else f (p t) - V (D t) (l t) (j-p t)
        have pre (j : ℕ) (hj : j ≤ p t) : g j = f j := by
          rcases lt_or_eq_of_le hj with h|rfl
          · exact ite_eq_left h
          · simp [g,start]
        have post (j : ℕ) : g (p t+j) = f (p t) - V (D t) (l t) j := by
          unfold g
          rw [ite_eq_right (by omega : ¬ p t+j < p t),Nat.add_sub_cancel_left]
        refine ⟨g,(pre 0 (by omega)).trans hf,?_,?_⟩
        · rw [← shift t ht,post,last _ _ hl,hend,sum_range_succ,Nat.sub_sub]
        · intro i hi
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hil|heq
          · have eq : en g i = en f i := by
              refine sum_congr rfl fun j hj => ?_
              have h1 := (mem_Ico.mp hj).2
              have h2 := hmono (i+1) t hil (by omega)
              rw [pre j (by omega),pre (j+1) (by omega)]
            exact eq.le.trans (he i hil)
          · subst i
            unfold en
            rw [sum_Ico_eq_sum_range]
            refine le_trans ?_ (hD t)
            rw [← value _ _ hl]
            apply sum_le_sum
            intro j hj
            rw [post,Nat.add_assoc,post]
            have diff (x y z : ℕ) (hxy : x ≤ y) : Nat.dist (z-x) (z-y) ≤ y-x := by
              unfold Nat.dist
              omega
            exact Nat.pow_le_pow_left (diff _ _ _ (mono _ _ (Nat.le_succ j))) _
    obtain ⟨f,hf,hend,he⟩ := build n le_rfl
    exact ⟨f,hf,hend.trans (Nat.sub_eq_zero_of_le bound),he⟩
