import Conjectures.TriangleLogSaving.J05.Support

namespace JFive
open Finset

def differB (i j : ℕ) := (supp i ++ supp j).any fun y =>
  decide (y < 891) && ((col y).contains i != (col y).contains j)

def identifyB (i : ℕ) := (supp i).any fun x =>
  decide (x < 891) && (col x).contains i &&
  (col x).all (fun j => i == j || differB i j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
theorem id_check : check 895 identifyB = true := by decide +kernel

lemma different_early {n i j : ℕ} (hn : 891 ≤ n) (hi : i < 895)
    (eq : row n i = row n j) : i = j := by
  have equiv (x : ℕ) (hx : x < 891) : i ∈ col x ↔ j ∈ col x := by
    have he : x ∈ row n i ↔ x ∈ row n j := by rw [eq]
    simpa only [hit,show x < n by omega,true_and] using he
  have h := checked id_check hi
  simp only [identifyB,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    List.contains_iff_mem,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  obtain ⟨x,_,⟨hx,hm⟩,h1⟩ := h
  rcases h1 j ((equiv x hx).mp hm) with r|r
  · exact r
  · simp only [differB,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at r
    obtain ⟨y,_,hy,hne⟩ := r
    exact (hne (Bool.eq_iff_iff.mpr (by simpa only [List.contains_iff_mem] using
      (show (col y).contains i = true ↔ (col y).contains j = true from
        by simpa only [List.contains_iff_mem] using equiv y hy)))).elim

lemma row_inj {n : ℕ} (hn : 891 ≤ n) :
    Set.InjOn (row n) (range (n+4) : Set ℕ) := by
  intro i hi j hj eq
  simp only [mem_coe,mem_range] at hi hj
  by_cases a : i < 895
  · exact different_early hn a eq
  by_cases b : j < 895
  · exact (different_early hn b eq.symm).symm
  have h (k : ℕ) (hk : 895 ≤ k) (klt : k < n+4) : k-4 ∈ row n k := by
    refine hit.mpr ⟨by omega,?_⟩
    have e := newest (by omega : 891 ≤ k-4)
    rwa [Nat.sub_add_cancel (by omega : 4 ≤ k)] at e
  have i1 := h i (by omega) hi
  have j1 := h j (by omega) hj
  rw [eq] at i1
  rw [←eq] at j1
  have := new_limits (by omega : 895 ≤ j) (hit.mp i1).2
  have := new_limits (by omega : 895 ≤ i) (hit.mp j1).2
  omega

def commonKidsB (x : ℕ) :=
  (kids x).all fun i => (supp i).all fun y =>
    x == y || (col y).all fun j =>
      !(col x).contains j || (j == i || j == par i)

def smallX (x y : ℕ) := (col x).filter (fun k => (col y).contains k)
def exceptionalB (x : ℕ) := (tops x).all fun i => (supp i).all fun y =>
  x == y || y == x+179 || y == x+358 || decide ((smallX x y).length ≤ 1)

def matesB (x : ℕ) :=
  decide ((smallX x (x+179)).length ≤ 2) &&
  decide ((smallX x (x+358)).length ≤ 2) &&
  (col (x+179)).any (fun i => (col (x+358)).contains i && !(col x).contains i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
lemma pair_check : check 951 commonKidsB = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
lemma special_check : check 179 exceptionalB = true ∧ check 179 matesB = true := by decide +kernel

end JFive
