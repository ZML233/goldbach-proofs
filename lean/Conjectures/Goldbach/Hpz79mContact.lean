import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz79mContact : (by
  classical
  exact
    ∀ (n : ℕ) (w b : ℕ → ℝ), (∀ i < n, 0 < w i) →
    ∃ s : ℕ → ℝ, s n = 0 ∧ ∀ i < n,
      s (i+1) ≤ s i ∧ b i ≤ ∑ j ∈ Finset.range (i+1), w j * s j ∧
      (s (i+1) < s i → b i = ∑ j ∈ Finset.range (i+1), w j * s j)) := by
  classical
  intro n w b hw
  let W := fun i => ∑ j ∈ Finset.range i, w j
  have step (k) : W (k+1) = W k + w k := Finset.sum_range_succ _ _
  have pos (k i : ℕ) (l : k ≤ i) (r : i < n) : 0 < W (i+1)-W k := by
    induction i, l using Nat.le_induction with
    | base => rw [step]; linarith [hw k r]
    | succ i _ ih => rw [step]; linarith [hw (i+1) r, ih (by omega)]
  have aux (k : ℕ) (hk : k ≤ n) (B : ℝ) :
      ∃ s A : ℕ → ℝ, s n = 0 ∧ A k = B ∧ 0 ≤ s k ∧
        (∀ u : ℝ, 0 ≤ u → (∀ i, k ≤ i → i < n → b i ≤ B+(W (i+1)-W k)*u) → s k ≤ u) ∧
        ∀ i, k ≤ i → i < n → A (i+1) = A i+w i*s i ∧ s (i+1) ≤ s i ∧
          b i ≤ A (i+1) ∧ (s (i+1) < s i → b i = A (i+1)) := by
    induction hk using Nat.decreasingInduction generalizing B with
    | self => exact ⟨fun _ => 0,fun _ => B,rfl,rfl,le_rfl,fun _ h _ => h,by intros;omega⟩
    | of_succ k hk ih =>
      let f := fun i => (b i-B)/(W (i+1)-W k)
      obtain ⟨j,hj,mx⟩ := Finset.exists_max_image (Finset.Ico k n) f
        ⟨k,Finset.mem_Ico.mpr ⟨le_rfl,hk⟩⟩
      obtain ⟨jl,jr⟩ := Finset.mem_Ico.mp hj
      let v := max 0 (f j)
      have ok (i) (l : k ≤ i) (r : i < n) : b i ≤ B+(W (i+1)-W k)*v := by
        have e : f i ≤ v := (mx i (Finset.mem_Ico.mpr ⟨l,r⟩)).trans (le_max_right _ _)
        linarith [(div_le_iff₀ (pos k i l r)).mp e]
      obtain ⟨s,A,sn,ak,sk,least,H⟩ := ih (B+w k*v)
      have le : s (k+1) ≤ v := by
        apply least v (le_max_left _ _)
        intro i l r
        rw [step k]
        linarith [ok i (by omega) r]
      refine ⟨fun i => if i=k then v else s i,fun i => if i=k then B else A i,
        by simp [show n ≠ k by omega,sn],by simp,by simp [v],?_,?_⟩
      · intro u h p
        simp only [ite_true, v, max_le_iff]
        exact ⟨h,(div_le_iff₀ (pos k j jl jr)).mpr (by linarith [p j jl jr])⟩
      intro i l r
      rcases l.eq_or_lt with e|e
      · subst i
        simp only [Nat.succ_ne_self,ite_false,ite_true,ak]
        have q := ok k le_rfl r
        rw [step] at q
        refine ⟨trivial,le,by linarith,fun h => ?_⟩
        have vp : 0 < v := sk.trans_lt h
        have vf : v = f j := (max_eq_right (by unfold v at vp; exact le_of_not_gt fun t => by rw [max_eq_left t.le] at vp; exact lt_irrefl _ vp))
        have eq := (eq_div_iff (pos k j jl jr).ne').mp vf
        rcases jl.eq_or_lt with d|d
        · subst j
          rw [step] at eq
          linarith
        have ub : A (j+1) ≤ A (k+1)+(W (j+1)-W (k+1))*s (k+1) := by
          have t (m) (a : k+1 ≤ m) (c : m ≤ n) :
              s m ≤ s (k+1) ∧ A m ≤ A (k+1)+(W m-W (k+1))*s (k+1) := by
            induction m,a using Nat.le_induction with
            | base => simp
            | succ m hm ind =>
              obtain ⟨u,y⟩ := ind (by omega)
              obtain ⟨p,z,_⟩ := H m hm c
              refine ⟨z.trans u,?_⟩
              rw [p,step m]
              linarith [mul_le_mul_of_nonneg_left u (hw m c).le]
          exact (t _ (by omega) jr).2
        have a := (H j d jr).2.2.1
        have p := mul_pos (pos (k+1) j d jr) (sub_pos.mpr h)
        rw [ak,step k] at ub
        rw [step k] at p
        linarith
      · simpa [show i ≠ k by omega,show i+1 ≠ k by omega] using H i e r
  obtain ⟨s,A,sn,a,_,_,H⟩ := aux 0 (Nat.zero_le _) 0
  have p (i) (l : i ≤ n) : A i = ∑ j ∈ Finset.range i, w j*s j := by
    induction i with
    | zero => simpa using a
    | succ i ih => rw [(H i (Nat.zero_le _) l).1,ih (by omega),Finset.sum_range_succ]
  refine ⟨s,sn,fun i l => ?_⟩
  rw [← p (i+1) l]
  exact (H i (Nat.zero_le _) l).2
