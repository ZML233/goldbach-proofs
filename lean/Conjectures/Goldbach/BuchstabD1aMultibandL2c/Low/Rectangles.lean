import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Low.Windows

/- A uniform discrepancy estimate for disjoint prime sets suffices on
   every box. No estimate for a single prescribed prime is assumed. -/
noncomputable section
namespace L2c07.Ordered
open Finset
open scoped Classical

abbrev Rect := List (Finset ℕ)
variable {N : ℕ} {l : Box} {s : Finset ℕ} {U : Rect}

def rectangular (U : Rect) (f : ℕ → ℝ) : ℝ :=
  (U.map fun s => ∑ p ∈ s, f p).prod

def factor (m p : ℕ) : ℝ := if p ∣ m then 1 else 0

private theorem all_disjoint (hs : ∀ a ∈ U, Disjoint s a)
    {v : List ℕ} (hv : v ∈ tuples U) : s \ v.toFinset = s := by
  have hd : ∀ p ∈ v, p ∉ s := by
    have h := (tuples_iff.mp hv).2
    clear hv
    induction h with
    | nil => simp
    | @cons p a v U hp _ ih =>
      intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact fun h => disjoint_left.mp (hs _ List.mem_cons_self) h hp
      exact ih (fun b hb => hs b (List.mem_cons_of_mem _ hb)) q hq
  ext p
  exact mem_sdiff.trans ⟨And.left,fun h => ⟨h,fun h' => hd p (List.mem_toFinset.mp h') h⟩⟩

theorem sum_rect (hd : U.Pairwise Disjoint) (f : ℕ → ℝ) :
    (∑ v ∈ tuples U, (v.map f).prod) = rectangular U f := by
  induction U with
  | nil => simp [tuples,rectangular]
  | cons s U ih =>
    obtain ⟨hs,hd⟩ := List.pairwise_cons.mp hd
    rw [tuples_sum]
    have hr : rectangular (s::U) f = (∑ p ∈ s, f p) * rectangular U f := rfl
    rw [hr,← ih hd,mul_sum]
    refine sum_congr rfl fun v hv => ?_
    rw [all_disjoint hs hv,sum_mul]
    rfl

theorem hit_rect (hd : U.Pairwise Disjoint) (m : ℕ) :
    (∑ v ∈ tuples U, hit v m) = rectangular U (factor m) := by
  rw [← sum_rect hd]
  refine sum_congr rfl fun v hv => ?_
  clear hv
  induction v with
  | nil => simp [hit]
  | cons p v ih =>
    simp only [List.map_cons,List.prod_cons,← ih]
    by_cases h : p ∣ m <;> simp [hit,factor,h]

def measured (N : ℕ) (X : Finset ℕ) (f : ℕ → ℝ) (U : Rect) :=
  ∑ p ∈ X, Real.log p * rectangular U (factor (N-p)) * f (N-p)

theorem uniform {X : Finset ℕ} (hN : 2 ≤ N) (he : Even N) (hX : X ⊆ primeInputs N)
    (hl : l.length ≤ 3) (f : ℕ → ℝ) (x e : ℝ) (he' : 0 ≤ e)
    (hr : ∀ U : Rect, List.Forall₂ (· ⊆ ·) U (windows N l) → U.Pairwise Disjoint →
      |measured N X f U - x * rectangular U phiW| ≤ e/27) :
    |(∑ p ∈ X, Real.log p * T l N (N-p) * f (N-p)) - x * P l N| ≤ e := by
  let w (v : List ℕ) := (∑ p ∈ X, Real.log p * hit v (N-p) * f (N-p)) - x * price v
  have hw (U : Rect) : (∑ v ∈ tuples U, w v) =
      (∑ p ∈ X, Real.log p * (∑ v ∈ tuples U, hit v (N-p)) * f (N-p)) -
        x * sumPrice U := by
    unfold w sumPrice
    rw [sum_sub_distrib,sum_comm (s:=tuples U) (t:=X),mul_sum]
    congr 1
    exact sum_congr rfl fun p _ => by rw [mul_sum,sum_mul]
  have hx : (∑ p ∈ X, Real.log p * T l N (N-p) * f (N-p)) =
      ∑ p ∈ X, Real.log p * (∑ v ∈ tuples (windows N l), hit v (N-p)) * f (N-p) := by
    exact sum_congr rfl fun p hp => by rw [T_sum he (hX hp)]
  rw [hx,P,← hw]
  refine Paint.of_disjoint (windows_bounded N l) hN (by simpa [windows]) he' w ?_
  intro U hU hdis
  rw [hw]
  simp_rw [hit_rect hdis]
  have hprice : sumPrice U = rectangular U phiW := sum_rect hdis phiW
  rw [hprice]
  exact hr U hU hdis

end L2c07.Ordered
end
