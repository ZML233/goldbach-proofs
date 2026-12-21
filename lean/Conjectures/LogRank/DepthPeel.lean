import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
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
lemma pad [Nonempty α] {M N : ℕ} {f : Fin m → Fin n → α} {U : Fin m → Prop} {V : Fin n → Prop}
    (mn : M ≤ N) (h : Part M f U V) : Part N f U V := by
  obtain ⟨X,Y,T,u,v⟩ := h
  by_cases emp : Nonempty α
  · let w : Fin N → Fin M → Prop := fun a b => b.castLE mn = a
    let L := fun a => univ.filter fun i => ∃ b, w a b ∧ i ∈ X b
    let R := fun a => univ.filter fun j => ∃ b, w a b ∧ j ∈ Y b
    let c := fun a : Fin N => if e : a.val < M then T ⟨a.val,e⟩ else Classical.choice emp
    refine ⟨L,R,c,?_,?_⟩
    · intro i j
      obtain ⟨b,⟨l,r⟩,uniq⟩ := u i j
      refine ⟨b.castLE mn,⟨mem_filter.mpr ⟨mem_univ _,b,rfl,l⟩,mem_filter.mpr ⟨mem_univ _,b,rfl,r⟩⟩,?_⟩
      rintro a ⟨x,y⟩
      obtain ⟨d,hd,xd⟩ := (mem_filter.mp x).2
      obtain ⟨e,he,ye⟩ := (mem_filter.mp y).2
      change d.castLE mn = a at hd
      change e.castLE mn = a at he
      have eq : e = d := Fin.ext ((congrArg (fun x : Fin N => x.val)) (he.trans hd.symm))
      subst e
      exact hd.symm.trans (congrArg _ (uniq d ⟨xd,ye⟩))
    intro a i hi j hj p q
    obtain ⟨d,hd,xd⟩ := (mem_filter.mp hi).2
    obtain ⟨e,he,ye⟩ := (mem_filter.mp hj).2
    change d.castLE mn = a at hd
    change e.castLE mn = a at he
    have eq : e = d := Fin.ext ((congrArg (fun x : Fin N => x.val)) (he.trans hd.symm))
    subst e
    subst a
    simpa [c,d.isLt] using v d i xd j ye p q
  exact (emp inferInstance).elim
lemma refineP {M N : ℕ} {β : Type} {f : Fin m → Fin n → α} {g : Fin m → Fin n → β}
    {U : Fin m → Prop} {V : Fin n → Prop} (h : Part M g U V)
    (go : ∀ (X : Finset (Fin m)) (Y : Finset (Fin n)) (t : β),
      (∀ i ∈ X, ∀ j ∈ Y, U i → V j → g i j = t) →
      Part N f (fun i => U i ∧ i ∈ X) (fun j => V j ∧ j ∈ Y)) : Part (M*N) f U V := by
  obtain ⟨X,Y,T,u,v⟩ := h
  have aux (l : Fin M) := go (X l) (Y l) (T l) (v l)
  unfold Part at aux
  choose A B C h using aux
  let e : (Fin M × Fin N) ≃ Fin (M*N) := Fintype.equivFinOfCardEq (by simp)
  let L := fun z : Fin M × Fin N => X z.1 ∩ A z.1 z.2
  let R := fun z : Fin M × Fin N => Y z.1 ∩ B z.1 z.2
  refine ⟨L ∘ e.symm,R ∘ e.symm,fun z => C (e.symm z).1 (e.symm z).2,?_,?_⟩
  · intro i j
    apply (Equiv.existsUnique_congr_right (q:=fun z => i ∈ L z ∧ j ∈ R z) e.symm).mpr
    obtain ⟨k,⟨x,y⟩,uk⟩ := u i j
    obtain ⟨l,⟨a,b⟩,ul⟩ := (h k).1 i j
    refine ⟨(k,l),⟨mem_inter.mpr ⟨x,a⟩,mem_inter.mpr ⟨y,b⟩⟩,?_⟩
    rintro ⟨p,q⟩ ⟨hi,hj⟩
    simp only [L,R,mem_inter] at hi hj
    obtain rfl := uk p ⟨hi.1,hj.1⟩
    rw [ul q ⟨hi.2,hj.2⟩]
  intro z i hi j hj a b
  exact (h _).2 _ i (mem_inter.mp hi).2 j (mem_inter.mp hj).2
    ⟨a,(mem_inter.mp hi).1⟩ ⟨b,(mem_inter.mp hj).1⟩
lemma peel (A : Fin m → Finset (Fin t)) (B : Fin n → Finset (Fin t))
    (D K : ℕ) (hk : 0 < K)
    (cap : ∀ r, 0 < r → r ≤ D → t.choose r < 2^K)
    (k : ℕ) (kd : k ≤ D) (U : Fin m → Prop) (V : Fin n → Prop)
    (inc : ∀ i j, U i → V j → (A i ∩ B j).card ≤ k) :
    Part ((2^(3*K^2))^k) (fun i j => A i ∩ B j) U V := by
  induction k generalizing U V with
  | zero =>
    apply constP (by simp) ∅
    exact fun i j u v => card_eq_zero.mp (Nat.eq_zero_of_le_zero (inc i j u v))
  | succ k ih =>
    let z := t.choose (k+1)
    let e : Fin z ≃ {s : Finset (Fin t) // s.card=k+1} :=
      (Fintype.equivFinOfCardEq (by simp [z])).symm
    let a := fun i => univ.filter fun l : Fin z => U i ∧ (e l).val ⊆ A i
    let b := fun j => univ.filter fun l : Fin z => V j ∧ (e l).val ⊆ B j
    have sub (i j l) (hl : l ∈ a i ∩ b j) : (e l).val = A i ∩ B j := by
      obtain ⟨r,s⟩ := mem_inter.mp hl
      obtain ⟨u,x⟩ := (mem_filter.mp r).2
      obtain ⟨v,y⟩ := (mem_filter.mp s).2
      exact eq_of_subset_of_card_le (subset_inter x y) (by rw [(e l).property];exact inc i j u v)
    have one (i j) : (a i ∩ b j).card ≤ 1 := by
      apply card_le_one.mpr
      intro l hl r hr
      exact e.injective (Subtype.ext ((sub i j l hl).trans (sub i j r hr).symm))
    have small : z < 2^K := cap _ (by omega) kd
    have P := recP a b one K univ (by simpa using small) U V (fun _ _ _ _ => subset_univ _)
    have size : ((z+1)*(2*(z+1)))^K ≤ 2^(3*K^2) := by
      calc
        _ ≤ (2^K*(2*2^K))^K := Nat.pow_le_pow_left (Nat.mul_le_mul small (Nat.mul_le_mul_left _ small)) _
        _ = 2^((K+(1+K))*K) := by rw [pow_mul,pow_add (2:ℕ) K (1+K),pow_add (2:ℕ) 1 K,pow_one]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)
    rw [pow_succ']
    apply refineP (pad size P)
    intro X Y T h
    rcases T.eq_empty_or_nonempty with emp|ne
    · apply ih (by omega)
      rintro i j ⟨u,x⟩ ⟨v,y⟩
      by_contra! more
      obtain ⟨S,ss,sc⟩ := exists_subset_card_eq (show k+1 ≤ (A i ∩ B j).card from more)
      let l := e.symm ⟨S,sc⟩
      have sl : (e l).val = S := by simp [l]
      have hl : l ∈ a i ∩ b j := mem_inter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,u,sl ▸ ss.trans inter_subset_left⟩,
         mem_filter.mpr ⟨mem_univ _,v,sl ▸ ss.trans inter_subset_right⟩⟩
      rw [h i x j y u v,emp] at hl
      exact notMem_empty l hl
    obtain ⟨l,hl⟩ := ne
    apply constP (by positivity) (e l).val
    rintro i j ⟨u,x⟩ ⟨v,y⟩
    exact (sub i j l (by rwa [h i x j y u v])).symm
end Locate85

theorem Conjectures.LogRank.DepthPeel : (by
  classical
  exact
    ∀ (m n t d : ℕ) (M : Matrix (Fin m) (Fin n) ℝ)
      (A : Fin t → Finset (Fin m)) (B : Fin t → Finset (Fin n)) (neg : Fin t → Bool),
      (∀ i j, M i j = 0 ∨ M i j = 1) →
      (∀ i j, M i j = ∑ k : Fin t, if i ∈ A k ∧ j ∈ B k then
        (if neg k then (-1 : ℝ) else 1) else 0) →
      (∀ i j, (Finset.univ.filter fun k => i ∈ A k ∧ j ∈ B k ∧ neg k = true).card ≤ d) →
      ∃ u : ℕ, u ≤ 2^(64*(d+1)^3*(1+Nat.log 2 t)^2) ∧
        ∃ (X : Fin u → Finset (Fin m)) (Y : Fin u → Finset (Fin n)) (color : Fin u → ℝ),
          (∀ i j, ∃! k, i ∈ X k ∧ j ∈ Y k) ∧
          ∀ k, ∀ i ∈ X k, ∀ j ∈ Y k, M i j = color k) := by
  classical
  intro m n t d M A B neg hc rep bound
  let R := fun i => univ.filter fun k => i ∈ A k
  let S := fun j => univ.filter fun k => j ∈ B k
  let C := fun T : Finset (Fin t) => ∑ k ∈ T, if neg k then (-1:ℝ) else 1
  have f (i j) : M i j = C (R i ∩ S j) := by
    rw [rep,← sum_filter]
    have e : R i ∩ S j = univ.filter (fun k => i ∈ A k ∧ j ∈ B k) := by ext;simp [R,S]
    rw [e]
  let D := 2*(d+1)
  have small (i j) : (R i ∩ S j).card ≤ D := by
    let T := R i ∩ S j
    let N := T.filter (fun k => neg k = true)
    have e : N = univ.filter (fun k => i ∈ A k ∧ j ∈ B k ∧ neg k = true) := by
      ext;simp [N,T,R,S,and_assoc]
    have hn : N.card ≤ d := e ▸ bound i j
    have w (k : Fin t) : (if neg k then (-1:ℝ) else 1) = 1 - 2*(if neg k then 1 else 0) := by
      split <;> norm_num
    have z : M i j = (T.card:ℝ) - 2*(N.card:ℝ) := by
      rw [f]
      change C T = _
      unfold C
      simp_rw [w]
      rw [sum_sub_distrib,← mul_sum,← sum_filter]
      simp [N]
    have u : M i j ≤ 1 := by rcases hc i j with a|a <;> rw [a] <;> norm_num
    have y : (T.card:ℝ) ≤ 2*N.card+1 := by linarith
    have l : T.card ≤ 2*N.card+1 := by exact_mod_cast y
    change T.card ≤ 2*(d+1)
    omega
  let H := 1+Nat.log 2 t
  let K := H*D
  have hd : 0 < D := by unfold D;omega
  have hh : 0 < H := by unfold H;omega
  have hk : 0 < K := Nat.mul_pos hh hd
  have cap (r) (hr : 0 < r) (le : r ≤ D) : t.choose r < 2^K := by
    have b : t < 2^H := by unfold H;rw [Nat.add_comm];exact Nat.lt_pow_succ_log_self (by decide) _
    have l : t^r < (2^H)^r := Nat.pow_lt_pow_left b hr.ne'
    exact (Nat.choose_le_pow t r).trans_lt (l.trans_le (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left H le)))
  obtain ⟨X,Y,T,u,v⟩ := Locate85.peel R S D K hk cap D le_rfl (fun _ => True)
    (fun _ => True) (fun i j _ _ => small i j)
  refine ⟨(2^(3*K^2))^D,?_,X,Y,fun i => C (T i),u,?_⟩
  · rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    calc
      3*K^2*D = 24*(d+1)^3*(1+Nat.log 2 t)^2 := by unfold K H D;ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  intro k i a j b
  exact (f i j).trans (congrArg C (v k i a j b trivial trivial))
