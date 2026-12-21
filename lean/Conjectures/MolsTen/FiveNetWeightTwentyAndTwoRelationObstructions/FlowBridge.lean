import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MNorm
open Finset
noncomputable section
abbrev Grid : Type := (Fin 10 × Fin 10)
abbrev Letter : Type := Fin 10
abbrev Net : Type := Fin 5 → Grid → Letter
abbrev Net4 : Type := Fin 4 → Grid → Letter
abbrev Net6 : Type := Fin 6 → Grid → Letter
abbrev Joint : (Grid → Letter) → (Grid → Letter) → Prop :=
    fun f g => Function.Bijective (fun x => (f x, g x))
abbrev Five : Net → Prop := fun P => ∀ i j : Fin 5, i ≠ j → Joint (P i) (P j)
abbrev Four : Net4 → Prop := fun F => ∀ i j : Fin 4, i ≠ j → Joint (F i) (F j)
abbrev Six : Net6 → Prop := fun Q => ∀ i j : Fin 6, i ≠ j → Joint (Q i) (Q j)
abbrev IsRel : Net → (Fin 5 → Finset Letter) → Prop :=
    fun P S => ∀ x : Grid, Even (Finset.univ.filter (fun i : Fin 5 => P i x ∈ S i)).card
abbrev IsRel4 : Net4 → (Fin 4 → Finset Letter) → Prop :=
    fun F R => ∀ x : Grid, Even (Finset.univ.filter (fun i : Fin 4 => F i x ∈ R i)).card
abbrev IncMat6 : Net6 → Matrix Grid (Fin 6 × Letter) (ZMod 2) :=
    fun Q x l => if Q l.1 x = l.2 then 1 else 0
abbrev S24446 : Fin 5 → Finset Letter :=
    ![({0, 1} : Finset Letter), {0, 1, 2, 3}, {0, 1, 2, 3}, {0, 1, 2, 3}, {0, 1, 2, 3, 4, 5}]
abbrev S44444 : Fin 5 → Finset Letter :=
    ![({0, 1, 2, 3} : Finset Letter), {0, 1, 2, 3}, {0, 1, 2, 3}, {0, 1, 2, 3}, {0, 1, 2, 3}]
abbrev NormWeight20 : Net → Prop := fun P =>
    Five P ∧
    (∀ x : Grid, P 0 x = x.1 ∧ P 1 x = x.2) ∧
    (IsRel P S24446 ∨ IsRel P S44444)

lemma move (S T : Finset Letter) (h : S.card = T.card) :
    ∃ f : Equiv.Perm Letter, ∀ x, f x ∈ T ↔ x ∈ S := by
  classical
  let f : {x // x ∈ S} ≃ {x // x ∈ T} := Fintype.equivOfCardEq (by simpa using h)
  let g : {x // x ∉ S} ≃ {x // x ∉ T} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
    simp [h])
  refine ⟨((Equiv.sumCompl (· ∈ S)).symm.trans (Equiv.sumCongr f g)).trans
    (Equiv.sumCompl (· ∈ T)), ?_⟩
  intro x
  by_cases hx : x ∈ S
  · have hx' : (Equiv.sumCompl (· ∈ S)).symm x = Sum.inl ⟨x,hx⟩ := by
      apply (Equiv.sumCompl (· ∈ S)).injective
      rw [Equiv.apply_symm_apply]
      rfl
    simp only [Equiv.trans_apply,hx']
    exact iff_of_true (f ⟨x,hx⟩).property hx
  · have hx' : (Equiv.sumCompl (· ∈ S)).symm x = Sum.inr ⟨x,hx⟩ := by
      apply (Equiv.sumCompl (· ∈ S)).injective
      rw [Equiv.apply_symm_apply]
      rfl
    simp only [Equiv.trans_apply,hx']
    exact iff_of_false (g ⟨x,hx⟩).property hx

theorem norm : (∀ (P : Net) (S : Fin 5 → Finset Letter),
       Five P → IsRel P S →
       (((S 0).card, (S 1).card, (S 2).card, (S 3).card, (S 4).card) = (2, 4, 4, 4, 6) ∨
        ((S 0).card, (S 1).card, (S 2).card, (S 3).card, (S 4).card) = (4, 4, 4, 4, 4)) →
       ∃ P' : Net, NormWeight20 P') := by
  classical
  intro P S hp hr hc
  suffices ∃ T : Fin 5 → Finset Letter, (T = S24446 ∨ T = S44444) ∧ ∀ i, (S i).card = (T i).card by
    obtain ⟨T,ht,he⟩ := this
    choose f hf using fun i => move (S i) (T i) (he i)
    let e : Grid ≃ Grid := Equiv.ofBijective _ (((f 0).prodCongr (f 1)).bijective.comp (hp 0 1 (by decide)))
    let U : Net := fun i x => f i (P i (e.symm x))
    have H : IsRel U T := by
      intro x
      simp only [U,hf]
      exact hr (e.symm x)
    refine ⟨U, ?_, ?_, ?_⟩
    · intro i j hij
      exact ((f i).prodCongr (f j)).bijective.comp ((hp i j hij).comp e.symm.bijective)
    · intro x
      exact ⟨congrArg Prod.fst (e.apply_symm_apply x),congrArg Prod.snd (e.apply_symm_apply x)⟩
    · rcases ht with rfl | rfl
      · exact Or.inl H
      · exact Or.inr H
  rcases hc with h|h
  · refine ⟨S24446,Or.inl rfl,?_⟩
    simp only [Prod.mk.injEq] at h
    intro i
    fin_cases i <;> simp [S24446, h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2]
  · refine ⟨S44444,Or.inr rfl,?_⟩
    simp only [Prod.mk.injEq] at h
    intro i
    fin_cases i <;> simp [S44444,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2]
end
end MNorm

namespace MSix
abbrev Grid : Type := (Fin 10 × Fin 10)
abbrev Letter : Type := Fin 10
abbrev Net6 : Type := Fin 6 → Grid → Letter
abbrev Joint : (Grid → Letter) → (Grid → Letter) → Prop :=
    fun f g => Function.Bijective (fun x => (f x, g x))
abbrev Six : Net6 → Prop := fun Q => ∀ i j : Fin 6, i ≠ j → Joint (Q i) (Q j)
abbrev IncMat6 : Net6 → Matrix Grid (Fin 6 × Letter) (ZMod 2) :=
    fun Q x l => if Q l.1 x = l.2 then 1 else 0

private theorem dot (Q : Net6) (h : Six Q) (i j : Fin 6) (u v : Letter) :
    (∑ x : Grid, (if Q i x=u then (1:ZMod 2) else 0)*(if Q j x=v then 1 else 0)) =
      (if i=j then 0 else 1) := by
  by_cases hij : i=j
  · subst j
    obtain ⟨k,hk⟩ := exists_ne i
    rw [Fintype.sum_equiv (Equiv.ofBijective _ (h i k hk.symm))
       (fun x => (if Q i x=u then (1:ZMod 2) else 0)*(if Q i x=v then 1 else 0))
       (fun z => (if z.1=u then (1:ZMod 2) else 0)*(if z.1=v then 1 else 0))
       (fun _ => rfl), Fintype.sum_prod_type, ite_eq_left rfl]
    apply Finset.sum_eq_zero
    intro a _
    change (∑ _ : Letter, (if a = u then (1:ZMod 2) else 0) * (if a = v then 1 else 0)) = 0
    rw [Finset.sum_const, Finset.card_univ, show Fintype.card Letter = 10 from Fintype.card_fin 10, nsmul_eq_mul]
    have he : (↑(10:ℕ) : ZMod 2) = 0 := by decide
    rw [he,zero_mul]
  · rw [Fintype.sum_equiv (Equiv.ofBijective _ (h i j hij))
       (fun x => (if Q i x=u then (1:ZMod 2) else 0)*(if Q j x=v then 1 else 0))
       (fun z => (if z.1=u then (1:ZMod 2) else 0)*(if z.2=v then 1 else 0))
       (fun _ => rfl), Fintype.sum_prod_type, ite_eq_right hij]
    simp [mul_ite]

theorem six (Q : Net6) (h : Six Q) :
       Module.finrank (ZMod 2) (LinearMap.range (IncMat6 Q).mulVecLin) ≤ 53 ∧
       7 ≤ Module.finrank (ZMod 2) (LinearMap.ker (IncMat6 Q).mulVecLin) := by
  let A := IncMat6 Q
  let B : Matrix (Fin 6 × Letter) (Fin 6) (ZMod 2) := fun l j => if l.1 = j then 0 else 1
  let C : Matrix (Fin 6) (Fin 6 × Letter) (ZMod 2) := fun i l => if l.1=i then 1 else 0
  have gram : A.transpose * A = B*C := by
    apply Matrix.ext
    rintro ⟨i,u⟩ ⟨j,v⟩
    rw [Matrix.mul_apply, Matrix.mul_apply]
    change (∑ x : Grid, (if Q i x=u then (1:ZMod 2) else 0)*(if Q j x=v then 1 else 0)) = _
    rw [dot Q h]
    simp [B,C,mul_ite]
  have hu := (Matrix.rank_mul_le_left B C).trans (Matrix.rank_le_card_width B)
  rw [Fintype.card_fin] at hu
  have hl := Matrix.rank_mul_ge A.transpose A
  rw [Matrix.rank_transpose, gram, show Fintype.card Grid = 100 by simp [Grid]] at hl
  have rank : A.rank ≤ 53 := by omega
  have hh := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, show Fintype.card (Fin 6 × Letter) = 60 by simp [Letter]] at hh
  refine ⟨rank,?_⟩
  unfold Matrix.rank at rank
  change 7 ≤ Module.finrank (ZMod 2) A.mulVecLin.ker
  omega

end MSix

namespace MOrder
theorem order (g : Fin 4 → ℕ) (hs : ∀ i, g i = 1 ∨ g i = 2) (h : ∑ i, g i = 6) :
    ∃ e : Equiv.Perm (Fin 4), g (e 0) = 1 ∧ g (e 1) = 1 ∧ g (e 2) = 2 ∧ g (e 3) = 2 := by
  let e := Tuple.sort g
  have hm : Monotone (fun i => g (e i)) := Tuple.monotone_sort g
  have hu : ∑ i, g (e i) = 6 := (Equiv.sum_comp e g).trans h
  rw [Fin.sum_univ_four] at hu
  refine ⟨e, ?_⟩
  have h01 : g (e 0) ≤ g (e 1) := hm (by decide : (0 : Fin 4) ≤ 1)
  have h12 : g (e 1) ≤ g (e 2) := hm (by decide : (1 : Fin 4) ≤ 2)
  have h23 : g (e 2) ≤ g (e 3) := hm (by decide : (2 : Fin 4) ≤ 3)
  have h0 := hs (e 0)
  have h1 := hs (e 1)
  have h2 := hs (e 2)
  have h3 := hs (e 3)
  omega
end MOrder

namespace MHist
open Finset
theorem hist (A B : Finset (Fin 10)) (ha : A.card=4) (hb : B.card=4) (i : Fin 4) :
    (Finset.univ.filter (fun u => (if u ∈ A then (if u ∈ B then (3:Fin 4) else 2)
      else (if u ∈ B then 1 else 0)) = i)).card =
    (if i=0 then 2+(A∩B).card else if i=3 then (A∩B).card else 4-(A∩B).card) := by
  let f (u : Fin 10) := if u ∈ A then (if u ∈ B then (3:Fin 4) else 2)
      else (if u ∈ B then 1 else 0)
  have h0 : univ.filter (fun u => f u = 0) = univ \ (A ∪ B) := by
    ext u
    by_cases h : u ∈ A <;> by_cases k : u ∈ B <;> simp [f,h,k]
  have h1 : univ.filter (fun u => f u = 1) = B \ (A ∩ B) := by
    ext u
    by_cases h : u ∈ A <;> by_cases k : u ∈ B <;> simp [f,h,k]
  have h2 : univ.filter (fun u => f u = 2) = A \ (A ∩ B) := by
    ext u
    by_cases h : u ∈ A <;> by_cases k : u ∈ B <;> simp [f,h,k]
  have h3 : univ.filter (fun u => f u = 3) = A ∩ B := by
    ext u
    by_cases h : u ∈ A <;> by_cases k : u ∈ B <;> simp [f,h,k]
  fin_cases i
  · refine (congrArg Finset.card h0).trans ?_
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    change 10 - (A ∪ B).card = 2 + (A ∩ B).card
    have := card_union_add_card_inter A B
    omega
  · refine (congrArg Finset.card h1).trans ?_
    rw [card_sdiff_of_subset inter_subset_right, hb]
    rfl
  · refine (congrArg Finset.card h2).trans ?_
    rw [card_sdiff_of_subset inter_subset_left, ha]
    rfl
  · exact congrArg Finset.card h3
end MHist

namespace MCert
open Finset
abbrev Grid := Fin 10 × Fin 10
abbrev Letter := Fin 10
abbrev Net4 := Fin 4 → Grid → Letter
abbrev Four (F : Net4) := ∀ i j, i ≠ j → Function.Bijective (fun x => (F i x,F j x))
abbrev IsRel4 (F : Net4) (S : Fin 4 → Finset Letter) :=
  ∀ x : Grid, Even (univ.filter (fun i : Fin 4 => F i x ∈ S i)).card
def wt : Fin 6 → Fin 4 → Fin 4 → ℕ :=
  ![![![0,0,3,0],![0,0,2,1],![0,2,0,0],![0,0,0,0]],
    ![![0,0,3,0],![0,2,3,0],![3,3,0,0],![2,0,0,0]],
    ![![0,1,0,0],![0,3,0,0],![1,1,0,0],![2,0,0,0]],
    ![![2,0,1,0],![3,3,1,0],![2,0,0,0],![0,0,0,0]],
    ![![2,3,0,0],![1,0,0,0],![2,0,0,0],![0,0,0,0]],
    ![![0,0,3,0],![0,0,0,1],![0,0,0,0],![0,0,0,0]]]
def score (a b c d : Fin 4) := wt 0 a b + wt 1 a c + wt 2 a d +
  wt 3 b c + wt 4 b d + wt 5 c d
def bit (k : ℕ) (i : Fin 4) := (i.val / k) % 2
lemma point : ∀ a b c d : Fin 4,
    (bit 2 a + bit 2 b + bit 2 c + bit 2 d) % 2 = 0 →
    (bit 1 a + bit 1 b + bit 1 c + bit 1 d) % 2 = 0 →
    4 ∣ score a b c d := by decide +kernel

def mass (n : ℕ) (i : Fin 4) := if i=0 then 2+n else if i=3 then n else 4-n
def cost (k : Fin 6) (m n : ℕ) := ∑ i, ∑ j, mass m i * (mass n j * wt k i j)
lemma bad : ¬4 ∣ cost 0 1 1 + cost 1 1 2 + cost 2 1 2 + cost 3 1 2 +
    cost 4 1 2 + cost 5 2 2 := by decide +kernel

lemma groupSum (A : Letter → Fin 4) (n : ℕ)
    (hh : ∀ i, (univ.filter (fun u => A u = i)).card = mass n i)
    (b : Fin 4 → ℕ) : ∑ u, b (A u) = ∑ i, mass n i * b i := by
  rw [← sum_fiberwise univ A]
  refine sum_congr rfl ?_
  intro i _
  rw [← hh i, ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun u hu => congrArg b (mem_filter.mp hu).2

lemma parity (e : Equiv.Perm (Fin 4)) (f : Fin 4 → ℕ) (hp : Even (∑ i, f i)) :
    (f (e 0) + f (e 1) + f (e 2) + f (e 3)) % 2 = 0 := by
  rw [← Equiv.sum_comp e f] at hp
  simp only [Fin.sum_univ_succ, 
    Finset.univ_eq_empty, Finset.sum_empty, add_zero, ← add_assoc, Nat.even_iff] at hp
  exact hp

theorem noSix (F : Net4) (R1 R2 : Fin 4 → Finset Letter) (h : Four F)
    (h1 : IsRel4 F R1) (h2 : IsRel4 F R2)
    (hc : ∀ i : Fin 4, (R1 i).card = 4 ∧ (R2 i).card = 4)
    (hs : ∀ i : Fin 4, (R1 i ∩ R2 i).card = 1 ∨ (R1 i ∩ R2 i).card = 2) :
    (∑ i : Fin 4, (R1 i ∩ R2 i).card) ≠ 6 := by
  intro he
  let g := fun i => (R1 i ∩ R2 i).card
  obtain ⟨e, e0, e1, e2, e3⟩ := MOrder.order g hs he
  let A := fun (i : Fin 4) (u : Letter) => if u ∈ R1 i then
    (if u ∈ R2 i then (3:Fin 4) else 2) else (if u ∈ R2 i then 1 else 0)
  let L := fun i x => A (e i) (F (e i) x)
  have hx (x : Grid) : 4 ∣ score (L 0 x) (L 1 x) (L 2 x) (L 3 x) := by
    apply point
    · apply parity e (fun i => bit 2 (A i (F i x)))
      have hx1 := h1 x
      rw [card_filter] at hx1
      refine Eq.mp (congrArg Even (sum_congr rfl ?_)) hx1
      intro i _
      by_cases ha : F i x ∈ R1 i <;> by_cases hb : F i x ∈ R2 i <;>
        simp only [A,ha,hb,ite_true,ite_false] <;> decide
    · apply parity e (fun i => bit 1 (A i (F i x)))
      have hx2 := h2 x
      rw [card_filter] at hx2
      refine Eq.mp (congrArg Even (sum_congr rfl ?_)) hx2
      intro i _
      by_cases ha : F i x ∈ R1 i <;> by_cases hb : F i x ∈ R2 i <;>
        simp only [A,ha,hb,ite_true,ite_false] <;> decide
  have pair (k : Fin 6) (i j : Fin 4) (hij : i ≠ j) :
      (∑ x, wt k (L i x) (L j x)) = cost k (g (e i)) (g (e j)) := by
    have hh (r : Fin 4) (a : Fin 4) :
        (univ.filter (fun u => A r u = a)).card = mass (g r) a :=
      MHist.hist (R1 r) (R2 r) (hc r).1 (hc r).2 a
    rw [Fintype.sum_equiv (Equiv.ofBijective _ (h (e i) (e j) (e.injective.ne hij)))
      (fun x => wt k (L i x) (L j x))
      (fun z => wt k (A (e i) z.1) (A (e j) z.2)) (fun _ => rfl),
      Fintype.sum_prod_type]
    refine Eq.trans (groupSum (A (e i)) _ (hh _) (fun a => ∑ v, wt k a (A (e j) v))) ?_
    unfold cost
    refine sum_congr rfl ?_
    intro a _
    rw [groupSum (A (e j)) _ (hh _) (wt k a), Finset.mul_sum]
  have H := dvd_sum (s := (univ : Finset Grid)) (fun x _ => hx x)
  simp only [score, sum_add_distrib] at H
  rw [pair 0 0 1 (by decide), pair 1 0 2 (by decide), pair 2 0 3 (by decide),
    pair 3 1 2 (by decide), pair 4 1 3 (by decide), pair 5 2 3 (by decide),
    e0,e1,e2,e3] at H
  exact bad H

end MCert

namespace MTwo
open Finset
abbrev Grid := Fin 10 × Fin 10
abbrev Letter := Fin 10
abbrev Net4 := Fin 4 → Grid → Letter
abbrev Joint (f g : Grid → Letter) := Function.Bijective (fun x => (f x, g x))
abbrev Four (F : Net4) := ∀ i j, i ≠ j → Joint (F i) (F j)
abbrev IsRel4 (F : Net4) (R : Fin 4 → Finset Letter) :=
  ∀ x : Grid, Even (univ.filter (fun i : Fin 4 => F i x ∈ R i)).card
abbrev B := Fin 4 → Bool
def ok (a : B) := Even (univ.filter (fun i => a i = true)).card
def s (a b : Bool) : ℤ := if a = b then 1 else -1
def test (u : Fin 4 → ℤ) :=
  u 0 * u 1 = u 2 * u 3 ∧ u 0 * u 2 = u 1 * u 3 ∧ u 0 * u 3 = u 1 * u 2
def valid (z : B) := (if z 0 then 1 else (-1:ℤ)) * (if z 1 then 1 else (-1:ℤ)) =
  (if z 2 then 1 else (-1:ℤ)) * (if z 3 then 1 else (-1:ℤ))
def sign (z : B) (i : Fin 4) : ℤ := if z i then 1 else -1
def pos (k : ℤ) (u : Fin 4 → ℤ) (z : B) :=
  k - 10 * (sign z 0 * u 0 + sign z 1 * u 1 + sign z 2 * u 2 + sign z 3 * u 3) +
    sign z 0 * sign z 1 * (u 0 * u 1) + sign z 0 * sign z 2 * (u 0 * u 2) +
    sign z 0 * sign z 3 * (u 0 * u 3)
theorem local1 : ∀ a b : B, ok a → ok b → test (fun i => s (a i) (b i)) := by
  unfold ok test
  decide +kernel
theorem local2 : ∀ a b z : B, ok a → ok b → valid z →
    let u := fun i => s (a i) (b i)
    0 ≤ 1 - (sign z 0 * u 0 + sign z 1 * u 1 + sign z 2 * u 2 + sign z 3 * u 3) +
      sign z 0 * sign z 1 * (u 0 * u 1) + sign z 0 * sign z 2 * (u 0 * u 2) +
      sign z 0 * sign z 3 * (u 0 * u 3) := by
  unfold ok valid
  decide +kernel
theorem num : ∀ x : Fin 4 → Fin 5, let d := fun i => 4 * ((x i).val : ℤ) - 6
    test d → (∀ z, valid z → 0 ≤ pos 100 d z) →
    (∀ i, (x i).val = 4) ∨
    ((∀ i, (x i).val = 1 ∨ (x i).val = 2) ∧
      (∑ i, (x i).val) ≠ 5 ∧ (∑ i, (x i).val) ≠ 7) := by
  unfold test valid
  decide +kernel
theorem pairS (A B : Finset Letter) (ha : A.card = 4) (hb : B.card = 4) :
    (∑ u : Letter, s (decide (u ∈ A)) (decide (u ∈ B))) = 4*((A ∩ B).card : ℤ) - 6 := by
  have e (u : Letter) : s (decide (u ∈ A)) (decide (u ∈ B)) =
      1 - (if u ∈ A then 2 else 0) - (if u ∈ B then 2 else 0) +
      (if u ∈ A ∩ B then 4 else 0) := by
    by_cases h : u ∈ A <;> by_cases k : u ∈ B <;> norm_num [s,h,k]
  have hf (C : Finset Letter) (n : ℤ) :
      (∑ u : Letter, if u ∈ C then n else 0) = C.card * n := by
    rw [← sum_filter, show univ.filter (fun u => u ∈ C) = C by ext; simp, sum_const, nsmul_eq_mul]
  simp_rw [e, sum_add_distrib, sum_sub_distrib, hf, ha, hb]
  simp [Letter]
  ring_nf

theorem twoBase (F : Net4) (R1 R2 : Fin 4 → Finset Letter) (h : Four F)
    (h1 : IsRel4 F R1) (h2 : IsRel4 F R2) (hne : R1 ≠ R2)
    (hc : ∀ i, (R1 i).card = 4 ∧ (R2 i).card = 4) :
    (∀ i, (R1 i ∩ R2 i).card = 1 ∨ (R1 i ∩ R2 i).card = 2) ∧
    (∑ i, (R1 i ∩ R2 i).card) ≠ 5 ∧ (∑ i, (R1 i ∩ R2 i).card) ≠ 7 := by
  let x (i : Fin 4) : Fin 5 := ⟨(R1 i ∩ R2 i).card, by
    have := card_le_card (inter_subset_left (s₁ := R1 i) (s₂ := R2 i))
    have := (hc i).1
    omega⟩
  let d (i : Fin 4) := 4 * ((x i).val : ℤ) - 6
  let w (i : Fin 4) (u : Letter) := s (decide (u ∈ R1 i)) (decide (u ∈ R2 i))
  let a (p : Grid) (i : Fin 4) := decide (F i p ∈ R1 i)
  let b (p : Grid) (i : Fin 4) := decide (F i p ∈ R2 i)
  let u (p : Grid) (i : Fin 4) := w i (F i p)
  have ho (p : Grid) : ok (a p) := by simpa [ok,a] using h1 p
  have hb (p : Grid) : ok (b p) := by simpa [ok,b] using h2 p
  have ht (p : Grid) : test (u p) := local1 _ _ (ho p) (hb p)
  have hsum (i : Fin 4) : ∑ v, w i v = d i := pairS _ _ (hc i).1 (hc i).2
  have hd (i j : Fin 4) (ij : i ≠ j) : (∑ p, u p i * u p j) = d i * d j := by
    let e : Grid ≃ Letter × Letter := Equiv.ofBijective _ (h i j ij)
    calc
      _ = ∑ v : Letter × Letter, w i v.1 * w j v.2 := e.sum_comp _
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp_rw [← mul_sum, hsum, ← sum_mul, hsum]
  have hm (i : Fin 4) : (∑ p, u p i) = 10 * d i := by
    obtain ⟨j, hj⟩ := exists_ne i
    let e : Grid ≃ Letter × Letter := Equiv.ofBijective _ (h i j hj.symm)
    calc
      _ = ∑ v : Letter × Letter, w i v.1 := e.sum_comp _
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp_rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, hsum]
        rfl
  have ti : test d := by
    refine ⟨?_,?_,?_⟩
    · rw [← hd 0 1 (by decide), ← hd 2 3 (by decide)]
      exact sum_congr rfl (fun p _ => (ht p).1)
    · rw [← hd 0 2 (by decide), ← hd 1 3 (by decide)]
      exact sum_congr rfl (fun p _ => (ht p).2.1)
    · rw [← hd 0 3 (by decide), ← hd 1 2 (by decide)]
      exact sum_congr rfl (fun p _ => (ht p).2.2)
  have tp (z : B) (hz : valid z) : 0 ≤ pos 100 d z := by
    have hp := Finset.sum_nonneg (s := univ) (fun p _ => local2 (a p) (b p) z (ho p) (hb p) hz)
    change 0 ≤ ∑ p, (1 - (sign z 0 * u p 0 + sign z 1 * u p 1 + sign z 2 * u p 2 +
      sign z 3 * u p 3) + sign z 0 * sign z 1 * (u p 0 * u p 1) +
        sign z 0 * sign z 2 * (u p 0 * u p 2) + sign z 0 * sign z 3 * (u p 0 * u p 3)) at hp
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hm, hd 0 1 (by decide),
      hd 0 2 (by decide), hd 0 3 (by decide), sum_const,
      show (univ : Finset Grid).card = 100 by simp [Grid], nsmul_eq_mul] at hp
    unfold pos
    convert hp using 1
    ring
  rcases num x ti tp with ht' | hh
  · exfalso
    apply hne
    funext i
    have eq : (R1 i ∩ R2 i).card = 4 := ht' i
    exact (eq_of_subset_of_card_le inter_subset_left (by rw [eq, (hc i).1])).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (by rw [eq, (hc i).2]))
  · exact hh
end MTwo
