import Mathlib

namespace AntimagicResearch

def oddEvenLabel (m i : ℕ) : ℕ :=
  if i < (m+1)/2 then 2*i+1 else 2*(m-i)

theorem oddEven_pos {m i : ℕ} (hi : i < m) : 0 < oddEvenLabel m i := by
  unfold oddEvenLabel
  split <;> omega

theorem oddEven_le {m i : ℕ} (hi : i < m) : oddEvenLabel m i ≤ m := by
  unfold oddEvenLabel
  split <;> omega

theorem oddEven_inj {m i j : ℕ} (hi : i < m) (hj : j < m)
    (eq : oddEvenLabel m i = oddEvenLabel m j) : i=j := by
  unfold oddEvenLabel at eq
  split at eq <;> split at eq <;> omega

theorem oddEven_first {m : ℕ} (hm : 1 ≤ m) : oddEvenLabel m 0=1 := by
  unfold oddEvenLabel
  split <;> omega

theorem oddEven_last {m : ℕ} (hm : 2 ≤ m) : oddEvenLabel m (m-1)=2 := by
  unfold oddEvenLabel
  split <;> omega

def pairLabel (m i : ℕ) := oddEvenLabel m (i-1) + oddEvenLabel m i

theorem pairLabel_eq {m i : ℕ} (hi : 0 < i) (hj : i < m) :
    pairLabel m i = if i < (m+1)/2 then 4*i
      else if i = (m+1)/2 then 2*m-1 else 4*(m-i)+2 := by
  unfold pairLabel oddEvenLabel
  split_ifs at * <;> omega

theorem pairLabel_ge {m i : ℕ} (hi : 0 < i) (hj : i < m) : 3 ≤ pairLabel m i := by
  rw [pairLabel_eq hi hj]
  split_ifs <;> omega

theorem pairLabel_ge_four {m i : ℕ} (hm : 3 ≤ m) (hi : 0 < i) (hj : i < m) :
    4 ≤ pairLabel m i := by
  rw [pairLabel_eq hi hj]
  split_ifs <;> omega

theorem pairLabel_inj {m i j : ℕ} (hi : 0 < i) (him : i < m) (hj : 0 < j) (hjm : j < m)
    (eq : pairLabel m i = pairLabel m j) : i=j := by
  rw [pairLabel_eq hi him,pairLabel_eq hj hjm] at eq
  split_ifs at eq <;> omega

def pathSum (m i : ℕ) : ℕ := if i=0 then 1 else if i=m then 2 else pairLabel m i

theorem pathSum_inj {m i j : ℕ} (him : i ≤ m) (hjm : j ≤ m)
    (eq : pathSum m i = pathSum m j) : i=j := by
  unfold pathSum at eq
  split_ifs at eq <;>
    first | omega | exact pairLabel_inj (by omega) (by omega) (by omega) (by omega) eq |
      have h := pairLabel_ge (by omega : 0 < i) (by omega : i < m); omega |
      have h := pairLabel_ge (by omega : 0 < j) (by omega : j < m); omega

def cycleSum (m i : ℕ) : ℕ := if i=0 then 3 else pairLabel m i

theorem cycleSum_inj {m i j : ℕ} (hm : 3 ≤ m) (him : i < m) (hjm : j < m)
    (eq : cycleSum m i = cycleSum m j) : i=j := by
  unfold cycleSum at eq
  split_ifs at eq <;>
    first | omega | exact pairLabel_inj (by omega) him (by omega) hjm eq |
      have h := pairLabel_ge_four hm (by omega : 0 < i) him; omega |
      have h := pairLabel_ge_four hm (by omega : 0 < j) hjm; omega

def labelPerm (m : ℕ) (i : Fin m) : Fin m :=
  ⟨oddEvenLabel m i - 1, by
    have h1 := oddEven_pos i.isLt
    have h2 := oddEven_le i.isLt
    omega⟩

theorem labelPerm_bijective (m : ℕ) : Function.Bijective (labelPerm m) := by
  have inj : Function.Injective (labelPerm m) := by
    intro i j h
    have he := congrArg Fin.val h
    have hi := oddEven_pos i.isLt
    have hj := oddEven_pos j.isLt
    have hv : oddEvenLabel m i = oddEvenLabel m j := by
      change oddEvenLabel m i - 1 = oddEvenLabel m j - 1 at he
      omega
    exact Fin.ext (oddEven_inj i.isLt j.isLt hv)
  exact ⟨inj,Finite.injective_iff_surjective.mp inj⟩

@[simp] theorem labelPerm_val (m : ℕ) (i : Fin m) :
    (labelPerm m i).val + 1 = oddEvenLabel m i := by
  have h := oddEven_pos i.isLt
  change oddEvenLabel m i - 1 + 1 = _
  omega

end AntimagicResearch
