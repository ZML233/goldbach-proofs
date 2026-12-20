import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Data.List.PeriodicityLemma

private theorem xor_exchange (a b c d : Bool) (h : (a ^^ b) = (c ^^ d)) :
    (a ^^ c) = (b ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem xor_eq_false (a b : Bool) : (a ^^ b) = false → a = b := by
  cases a <;> cases b <;> simp

private theorem labelsSurj (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    let g := m.gcd n
    let K := m+n-g
    let right := fun (y : Fin (n-g) → Bool) (i : Fin n) =>
      if h : g ≤ i.val then y ⟨i.val-g, by omega⟩ else false
    let D := fun (z : (Fin m → Bool) × (Fin (n-g) → Bool)) (i : Fin K) =>
      z.1 ⟨i.val % m, Nat.mod_lt _ hm⟩ ^^ right z.2 ⟨i.val % n, Nat.mod_lt _ hn⟩
    Function.Surjective D := by
  intro g K right D
  classical
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have hgm : g ≤ m := Nat.gcd_le_left _ hm
  have hgn : g ≤ n := Nat.gcd_le_right _ hn
  have hmK : m ≤ K := by dsimp [K]; omega
  have hnK : n ≤ K := by dsimp [K]; omega
  have cardeq : Fintype.card ((Fin m → Bool) × (Fin (n-g) → Bool)) = Fintype.card (Fin K → Bool) := by
    simp [Fintype.card_prod,K,← pow_add]
    omega
  apply (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq cardeq)).mp
  intro z₁ z₂ hh
  let A (i : ℕ) := z₁.1 ⟨i % m,Nat.mod_lt _ hm⟩ ^^ z₂.1 ⟨i % m,Nat.mod_lt _ hm⟩
  let B (i : ℕ) := right z₁.2 ⟨i % n,Nat.mod_lt _ hn⟩ ^^ right z₂.2 ⟨i % n,Nat.mod_lt _ hn⟩
  have e (i : ℕ) (hi : i < K) : A i = B i :=
    xor_exchange _ _ _ _ (congrFun hh ⟨i,hi⟩)
  let w := List.ofFn (fun i : Fin K => A i)
  have get (i : ℕ) (hi : i < K) : w[i]? = some (A i) := by
    rw [List.getElem?_eq_getElem (by simpa [w] using hi)]
    simp [w]
  have perM : w.HasPeriod m := by
    rw [List.hasPeriod_iff_forall_getElem?_mod]
    intro i hi
    have hi' : i < K := by simpa [w] using hi
    rw [get _ hi', get _ ((Nat.mod_lt _ hm).trans_le hmK)]
    simp [A]
  have perN : w.HasPeriod n := by
    rw [List.hasPeriod_iff_forall_getElem?_mod]
    intro i hi
    have hi' : i < K := by simpa [w] using hi
    have hmod := (Nat.mod_lt i hn).trans_le hnK
    rw [get _ hi', get _ hmod, e _ hi', e _ hmod]
    simp [B]
  have perG : w.HasPeriod g := perM.gcd perN (by simp [w,K,g])
  have zg (r : ℕ) (hr : r < g) : B r = false := by
    have rh : r < n := hr.trans_le hgn
    simp [B,right,Nat.mod_eq_of_lt rh,show ¬ g ≤ r by omega]
  have zA (i : ℕ) (hi : i < K) : A i = false := by
    have hmod : i % g < g := Nat.mod_lt _ hg
    have hmod' : i % g < K := hmod.trans_le (hgn.trans hnK)
    have eq := (List.hasPeriod_iff_forall_getElem?_mod.mp perG) i (by simpa [w] using hi)
    rw [get _ hi, get _ hmod', e _ hmod', zg _ hmod] at eq
    exact Option.some.inj eq
  apply Prod.ext
  · funext i
    apply xor_eq_false
    simpa [A,Nat.mod_eq_of_lt i.isLt] using zA i (i.isLt.trans_le hmK)
  · funext i
    have hi : g+i.val < n := by have := i.isLt; omega
    have hiK := hi.trans_le hnK
    apply xor_eq_false
    have hB : B (g+i.val) = false := (e _ hiK).symm.trans (zA _ hiK)
    simpa [B,right,Nat.mod_eq_of_lt hi] using hB

private theorem orientedValue (a b c q : Bool) (h : (a ^^ b) = q) (hq : q = true → a = c)
    (z : ℤ) :
    (if ((a ^^ c) ^^ true) = true then z else 0) - (if ((b ^^ c) ^^ true) = true then z else 0) =
      if q = true then z else 0 := by
  cases a <;> cases b <;> cases c <;> cases q <;> simp_all

private theorem unitCut (m n L : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hL : L ≤ m+n-m.gcd n) (t : ℕ) (ht : t < L) :
    ∃ I J : Finset ℕ, I ⊆ Finset.range m ∧ J ⊆ Finset.range n ∧
      ∀ f : ℕ → ℤ,
        (∑ i ∈ (Finset.range L).filter (fun i => i % m ∈ I), f i) -
        (∑ i ∈ (Finset.range L).filter (fun i => i % n ∈ J), f i) = f t := by
  classical
  let g := m.gcd n
  let K := m+n-g
  let tgt (i : Fin K) := decide (i.val = t)
  obtain ⟨z,hz⟩ := labelsSurj m n hm hn tgt
  let A (i : ℕ) := if h : i < m then z.1 ⟨i,h⟩ else false
  let B (i : ℕ) := if h : g ≤ i ∧ i < n then z.2 ⟨i-g,by omega⟩ else false
  have he (i : ℕ) (hi : i < K) : (A (i % m) ^^ B (i % n)) = decide (i = t) := by
    have hp := congrFun hz ⟨i,hi⟩
    simpa [A,B,tgt,Nat.mod_lt _ hm,Nat.mod_lt _ hn,g] using hp
  let c := A (t % m)
  let I := (Finset.range m).filter (fun i => ((A i ^^ c) ^^ true) = true)
  let J := (Finset.range n).filter (fun i => ((B i ^^ c) ^^ true) = true)
  refine ⟨I,J,Finset.filter_subset _ _,Finset.filter_subset _ _,?_⟩
  intro f
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ i ∈ Finset.range L, if i = t then f i else 0 := by
      apply Finset.sum_congr rfl
      intro i h
      have hi : i < K := (Finset.mem_range.mp h).trans_le hL
      have hz' (hq : decide (i = t) = true) : A (i % m) = c := by
        have : i = t := of_decide_eq_true hq
        subst i
        rfl
      simpa [I,J,Nat.mod_lt _ hm,Nat.mod_lt _ hn] using
        orientedValue (A (i % m)) (B (i % n)) c (decide (i=t)) (he i hi) hz' (f i)
    _ = f t := by simp [ht]

theorem Conjectures.Goldbach.Hpi18mUnitCut : (by
  classical
  exact
    ∀ m n L : ℕ, 0 < m → 0 < n → L ≤ m+n-Nat.gcd m n →
    ∀ t < L, ∃ I J : Finset ℕ, I ⊆ Finset.range m ∧ J ⊆ Finset.range n ∧
      ∀ f : ℕ → ℤ,
        (∑ i ∈ (Finset.range L).filter (fun i => i % m ∈ I), f i) -
        (∑ i ∈ (Finset.range L).filter (fun i => i % n ∈ J), f i) = f t) := by
  classical
  exact unitCut

