import Conjectures.ChromaticTrees.FourBranchingReconstruction.First
import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction.Geometric
noncomputable section
namespace FourHub
open Polynomial
open scoped Polynomial

open TwigTree
variable {L M W : Multiset ℕ} {f : ℕ → F} {a : ℚ} {j : ℕ}

def From (j : ℕ) (L : Multiset ℕ) := ∀ l ∈ L, j ≤ l

theorem mismatch (h : good L) (k : good M) (n : L ≠ M) :
    ∃ A B W : Multiset ℕ, ∃ j : ℕ, L = A+W ∧ M = B+W ∧ good W ∧ 0 < j ∧
      From j A ∧ From j B ∧ (A.count j : ℚ) ≠ (B.count j : ℚ) := by
  have ex : ∃ j, L.count j ≠ M.count j := by
    by_contra! e
    exact n (Multiset.ext.mpr e)
  let j := Nat.find ex
  have dif : L.count j ≠ M.count j := Nat.find_spec ex
  have prev : ∀ i < j, L.count i = M.count i := by
    intro i hi
    exact not_ne_iff.mp (Nat.find_min ex hi)
  refine ⟨L-M,M-L,L∩M,j,(Multiset.sub_add_inter _ _).symm,?_,?_,?_,?_,?_,?_⟩
  · rw [Multiset.inter_comm,Multiset.sub_add_inter]
  · intro i hi
    exact h _ (Multiset.mem_inter.mp hi).1
  · by_contra! t
    have x := Multiset.count_eq_zero_of_notMem (a:=j) (s:=L) (fun a => (h j a).not_ge t)
    have y := Multiset.count_eq_zero_of_notMem (a:=j) (s:=M) (fun a => (k j a).not_ge t)
    exact dif (x.trans y.symm)
  · intro i hi
    by_contra! c
    rw [← Multiset.count_pos,Multiset.count_sub,prev i c] at hi
    omega
  · intro i hi
    by_contra! c
    rw [← Multiset.count_pos,Multiset.count_sub,prev i c] at hi
    omega
  · rw [Multiset.count_sub,Multiset.count_sub]
    exact_mod_cast (show L.count j - M.count j ≠ M.count j - L.count j by omega)

def prodF (f : ℕ → F) (L : Multiset ℕ) := (L.map f).prod
def sumF (f : ℕ → F) (L : Multiset ℕ) := (L.map f).sum

theorem prodF_add (f : ℕ → F) (L M : Multiset ℕ) :
    prodF f (L+M) = prodF f L * prodF f M := by simp [prodF]

theorem sumF_add (f : ℕ → F) (L M : Multiset ℕ) :
    sumF f (L+M) = sumF f L + sumF f M := by simp [sumF]

lemma at_product (e : ∀ i : ℕ, 0 < i → AtZero (f i) 1) (h : good W) :
    AtZero (prodF f W) 1 := by
  induction W using Multiset.induction_on with
  | empty => simpa [prodF] using AtZero.one
  | cons i W ih =>
    simpa [prodF] using (e i (h i (by simp))).mul (ih h.tail)

lemma From.tail {i : ℕ} (h : From j (i ::ₘ L)) : From j L :=
  fun _ hl => h _ (Multiset.mem_cons_of_mem hl)

lemma From.pos (h : From j L) (p : 0 < j) : good L := fun _ m => lt_of_lt_of_le p (h _ m)

lemma first_prod (e : ∀ i : ℕ, 0 < i → AtZero (f i) 1)
    (s : ∀ i : ℕ, 0 < i → First (f i - 1) i a) (p : 0 < j) (h : From j L) :
    First (prodF f L - 1) j ((L.count j : ℚ) * a) := by
  induction L using Multiset.induction_on with
  | empty => simpa [prodF] using First.empty (j:ℤ)
  | cons i L ih =>
    have u := h i (by simp)
    have c := s i (p.trans_le u)
    have r := at_product e (h.tail.pos p)
    have z := ih h.tail
    have q : prodF f (i ::ₘ L) - 1 = (f i - 1)*prodF f L + (prodF f L - 1) := by
      simp only [prodF,Multiset.map_cons,Multiset.prod_cons]
      ring
    rw [q]
    rcases u.eq_or_lt with hji|hj
    · subst i
      rw [Multiset.count_cons_self,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm (_ * a) a]
      simpa using (c.right r).add z
    · rw [Multiset.count_cons_of_ne hj.ne]
      simpa using ((c.smaller (j:=(j:ℤ)) (by omega)).right r).add z

lemma first_sum (s : ∀ i : ℕ, 0 < i → First (f i) i a) (p : 0 < j) (h : From j L) :
    First (sumF f L) j ((L.count j : ℚ) * a) := by
  induction L using Multiset.induction_on with
  | empty => simpa [sumF] using First.empty (j:ℤ)
  | cons i L ih =>
    have u := h i (by simp)
    have c := s i (p.trans_le u)
    have z := ih h.tail
    have q : sumF f (i ::ₘ L) = f i + sumF f L := by simp [sumF]
    rw [q]
    rcases u.eq_or_lt with hji|hj
    · subst i
      rw [Multiset.count_cons_self,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm (_ * a) a]
      exact c.add z
    · rw [Multiset.count_cons_of_ne hj.ne]
      simpa using (c.smaller (j:=(j:ℤ)) (by omega)).add z

lemma first_prod_sub (e : ∀ i : ℕ, 0 < i → AtZero (f i) 1)
    (s : ∀ i : ℕ, 0 < i → First (f i - 1) i a) (p : 0 < j)
    (h : From j L) (k : From j M) (r : good W) :
    First (prodF f (L+W) - prodF f (M+W)) j (((L.count j : ℚ) - M.count j)*a) := by
  rw [prodF_add,prodF_add,← sub_mul,sub_mul (_:ℚ)]
  have b := (first_prod e s p h).sub (first_prod e s p k)
  rw [sub_sub_sub_cancel_right] at b
  simpa only [mul_one] using b.right (at_product e r)

lemma sum_inj (s : ∀ i : ℕ, 0 < i → First (f i) i 1) (h : good L) (k : good M)
    (a : sumF f L = sumF f M) : L = M := by
  by_contra t
  obtain ⟨A,B,W,j,rfl,rfl,_,p,ha,hb,d⟩ := mismatch h k t
  rw [sumF_add,sumF_add] at a
  have c := first_sum s p ha
  rw [add_right_cancel a] at c
  have g := c.unique (first_sum s p hb)
  exact d (by simpa using g)

end FourHub
