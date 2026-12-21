import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Finset
open scoped Classical
namespace Locate85
variable {m n t : ℕ} {α : Type}
def Part (N : ℕ) (f : Fin m → Fin n → α) (U : Fin m → Prop) (V : Fin n → Prop) :=
  ∃ (X : Fin N → Finset (Fin m)) (Y : Fin N → Finset (Fin n)) (T : Fin N → α),
    (∀ i j, ∃! k, i ∈ X k ∧ j ∈ Y k) ∧
    ∀ k, ∀ i ∈ X k, ∀ j ∈ Y k, U i → V j → f i j = T k
lemma constP {N : ℕ} (hN : 0 < N) {f : Fin m → Fin n → α}
    {U : Fin m → Prop} {V : Fin n → Prop} (c : α)
    (h : ∀ i j, U i → V j → f i j = c) : Part N f U V := by
  let z : Fin N := ⟨0,hN⟩
  refine ⟨(fun k => if k = z then univ else ∅),(fun _ => univ),fun _ => c,?_,
    fun _ i _ j _ => h i j⟩
  intro i j
  refine ⟨z,by simp,?_⟩
  intro y hy
  by_contra e
  simp [e] at hy
lemma join {N : ℕ} {f : Fin m → Fin n → α} {U : Fin m → Prop} {V : Fin n → Prop}
    {R C : Type} [Fintype R] [Fintype C] (r : Fin m → R) (c : R → Fin n → C)
    (h : ∀ a b, Part N f (fun i => U i ∧ r i = a) (fun j => V j ∧ c a j = b)) :
    Part (Fintype.card R * (Fintype.card C * N)) f U V := by
  unfold Part at *
  choose X Y T ht using h
  let e : (R × C × Fin N) ≃ Fin (Fintype.card R * (Fintype.card C * N)) :=
    Fintype.equivFinOfCardEq (by simp)
  let L := fun z : R × C × Fin N => (X z.1 z.2.1 z.2.2).filter (fun i => r i = z.1)
  let H := fun z : R × C × Fin N => (Y z.1 z.2.1 z.2.2).filter (fun j => c z.1 j = z.2.1)
  refine ⟨L ∘ e.symm,H ∘ e.symm,fun z => T (e.symm z).1 (e.symm z).2.1 (e.symm z).2.2,?_,?_⟩
  · intro i j
    change ∃! z, i ∈ L (e.symm z) ∧ j ∈ H (e.symm z)
    apply (Equiv.existsUnique_congr_right (q:=fun z => i ∈ L z ∧ j ∈ H z) e.symm).mpr
    obtain ⟨k,⟨u,v⟩,uniq⟩ := (ht (r i) (c (r i) j)).1 i j
    refine ⟨(r i,c (r i) j,k),⟨mem_filter.mpr ⟨u,rfl⟩,mem_filter.mpr ⟨v,rfl⟩⟩,?_⟩
    rintro ⟨a,b,l⟩ ⟨ha,hb⟩
    simp only [L,H,mem_filter] at ha hb
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,rfl⟩ := hb
    rw [uniq l ⟨x,y⟩]
  intro z i hi j hj u v
  obtain ⟨x,a⟩ := mem_filter.mp hi
  obtain ⟨y,b⟩ := mem_filter.mp hj
  exact (ht _ _).2 _ i x j y ⟨u,a⟩ ⟨v,b⟩
lemma pick {β : Type} (P : β → Prop) :
    ∃ x : Option β, (∀ a, x = some a → P a) ∧ (x = none → ∀ a, ¬P a) := by
  by_cases h : ∃ a, P a
  · obtain ⟨a,ha⟩ := h
    exact ⟨some a,by simp [ha]⟩
  exact ⟨none,by simpa using not_exists.mp h⟩
lemma recP (A : Fin m → Finset (Fin t)) (B : Fin n → Finset (Fin t))
    (h : ∀ i j, (A i ∩ B j).card ≤ 1)
    (k : ℕ) (S : Finset (Fin t)) (sz : S.card < 2^k)
    (U : Fin m → Prop) (V : Fin n → Prop) (inc : ∀ i j, U i → V j → A i ∩ B j ⊆ S) :
    Part (((t+1)*(2*(t+1)))^k) (fun i j => A i ∩ B j) U V := by
  induction k generalizing S U V with
  | zero =>
    apply constP (by simp) ∅
    intro i j u v
    exact subset_empty.mp ((inc i j u v).trans (by simpa using (card_eq_zero.mp (by simpa using sz) : S = ∅).subset))
  | succ k ih =>
    rw [pow_succ'] at sz
    let nb := fun a : Fin t => S.filter fun b => b ≠ a ∧ ∃ i, a ∈ A i ∧ b ∈ A i
    let low := fun a => (nb a).card < 2^k
    choose r hr using fun i => pick (fun a => a ∈ S ∧ a ∈ A i ∧ low a)
    choose w hw using fun j => pick (fun a => a ∈ S ∧ a ∈ B j ∧ ¬low a)
    let c := fun (a : Option (Fin t)) (j : Fin n) => (decide (∃ x ∈ B j, a = some x),w j)
    have hn : 0 < ((t+1)*(2*(t+1)))^k := by positivity
    rw [pow_succ',mul_assoc (t+1) (2*(t+1))]
    have e : Fintype.card (Option (Fin t)) * (Fintype.card (Bool × Option (Fin t)) *
        ((t+1)*(2*(t+1)))^k) = (t+1)*(2*(t+1)*((t+1)*(2*(t+1)))^k) := by simp
    rw [← e]
    apply join r c
    rintro a ⟨b,y⟩
    cases a with
    | some x =>
      by_cases l : low x
      · by_cases z : b = true
        · apply constP hn {x}
          rintro i j ⟨u,ri⟩ ⟨v,cj⟩
          have xj : x ∈ B j := by simpa [c,z] using (congrArg Prod.fst cj)
          have xm : x ∈ A i ∩ B j := mem_inter.mpr ⟨((hr i).1 _ ri).2.1,xj⟩
          exact eq_singleton_iff_unique_mem.mpr ⟨xm,fun a ha => card_le_one.mp (h i j) a ha x xm⟩
        apply ih (nb x) l
        rintro i j ⟨u,ri⟩ ⟨v,cj⟩ a ha
        have xj : x ∉ B j := by
          intro hx
          apply z
          simpa [c,hx] using (congrArg Prod.fst cj).symm
        exact mem_filter.mpr ⟨inc i j u v ha,fun he => xj (he ▸ (mem_inter.mp ha).2),
          i,((hr i).1 _ ri).2.1,(mem_inter.mp ha).1⟩
      apply constP hn ∅
      exact fun i _ u _ => (l ((hr i).1 _ u.2).2.2).elim
    | none =>
      cases y with
      | none =>
        apply constP hn ∅
        rintro i j ⟨u,ri⟩ ⟨v,cj⟩
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        have ss := inc i j u v ha
        exact (hw j).2 (congrArg Prod.snd cj) a ⟨ss,(mem_inter.mp ha).2,
          fun hl => (hr i).2 ri a ⟨ss,(mem_inter.mp ha).1,hl⟩⟩
      | some y =>
        by_cases l : low y
        · apply constP hn ∅
          exact fun _ j _ v => (((hw j).1 y (congrArg Prod.snd v.2)).2.2 l).elim
        apply ih (S \ nb y) (by
          rw [card_sdiff_of_subset (filter_subset _ _)]
          unfold low nb at l;omega)
        rintro i j ⟨u,ri⟩ ⟨v,cj⟩ a ha
        refine mem_sdiff.mpr ⟨inc i j u v ha,?_⟩
        intro ma
        obtain ⟨_,ne,z,hz,az⟩ := mem_filter.mp ma
        exact ne (card_le_one.mp (h z j) a (mem_inter.mpr ⟨az,(mem_inter.mp ha).2⟩)
          y (mem_inter.mpr ⟨hz,((hw j).1 y (congrArg Prod.snd cj)).2.1⟩))
end Locate85

theorem Conjectures.LogRank.DepthLocate : (by
  classical
  exact
    ∀ (m n t : ℕ) (A : Fin m → Finset (Fin t)) (B : Fin n → Finset (Fin t)),
      (∀ i j, (A i ∩ B j).card ≤ 1) →
      ∃ u : ℕ, u ≤ 2^(8*(1+Nat.log 2 t)^2) ∧
        ∃ (X : Fin u → Finset (Fin m)) (Y : Fin u → Finset (Fin n)) (T : Fin u → Finset (Fin t)),
          (∀ i j, ∃! k, i ∈ X k ∧ j ∈ Y k) ∧
          ∀ k, ∀ i ∈ X k, ∀ j ∈ Y k, A i ∩ B j = T k) := by
  classical
  intro m n t A B h
  let k := Nat.log 2 t + 1
  have b : t < 2^k := Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨((t+1)*(2*(t+1)))^k,?_,?_⟩
  · have le : t+1 ≤ 2^k := b
    calc
      _ ≤ (2^k*(2*2^k))^k := Nat.pow_le_pow_left (Nat.mul_le_mul le (Nat.mul_le_mul_left _ le)) _
      _ = 2^((k+(1+k))*k) := by rw [pow_mul,pow_add (2:ℕ) k (1+k), pow_add (2:ℕ) 1 k,pow_one]
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        rw [Nat.add_comm 1 (Nat.log 2 t)]
        change _ ≤ 8*k^2
        have : 1 ≤ k := Nat.succ_pos _
        nlinarith
  obtain ⟨X,Y,T,u,v⟩ := Locate85.recP A B h k univ (by simpa using b)
    (fun _ => True) (fun _ => True) (fun _ _ _ _ => subset_univ _)
  exact ⟨X,Y,T,u,fun a i hi j hj => v a i hi j hj trivial trivial⟩
