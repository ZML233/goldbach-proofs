import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Group.List.Basic

private def w (M a b : ℕ) (l : List ℕ) : Prop :=
  (∀ j ∈ l, 0 < j ∧ j ≤ M) ∧ l.sum = a ∧ (l.map fun j => j^2).sum = b

private theorem existsTable (n M : ℕ) :
    ∃ D : ℕ → ℕ → ℕ, D 0 0 = 0 ∧ ∀ a b,
    D a b ≤ n+1 ∧
    (∀ j, 0 < j → j ≤ M → j ≤ a → j^2 ≤ b → D a b ≤ D (a-j) (b-j^2)+1) ∧
    (0 < a+b → D a b ≤ n → ∃ j, 0 < j ∧ j ≤ M ∧ j ≤ a ∧ j^2 ≤ b ∧
      D a b = D (a-j) (b-j^2)+1) := by
  classical
  let P (a b d : ℕ) := d = n+1 ∨ ∃ l : List ℕ, l.length = d ∧ w M a b l
  have hP (a b : ℕ) : ∃ d, P a b d := ⟨n+1, Or.inl rfl⟩
  let D (a b : ℕ) := Nat.find (hP a b)
  have minP (a b d : ℕ) (h : P a b d) : D a b ≤ d := Nat.find_min' (hP a b) h
  have cap (a b : ℕ) : D a b ≤ n+1 := minP _ _ _ (Or.inl rfl)
  have obtainW (a b : ℕ) (h : D a b ≤ n) :
      ∃ l : List ℕ, l.length = D a b ∧ w M a b l := by
    rcases Nat.find_spec (hP a b) with hs | hw
    · change D a b = n+1 at hs
      omega
    · exact hw
  have recur (a b j : ℕ) (h0 : 0 < j) (hm : j ≤ M) (ha : j ≤ a) (hb : j^2 ≤ b) :
      D a b ≤ D (a-j) (b-j^2)+1 := by
    by_cases hc : D (a-j) (b-j^2) ≤ n
    · obtain ⟨l, hl, hv, hs, hq⟩ := obtainW _ _ hc
      apply minP
      refine Or.inr ⟨j::l, by simpa using hl, ?_⟩
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact ⟨h0,hm⟩
        · exact hv x hx
      · simp only [List.sum_cons, hs]; omega
      · simp only [List.map_cons, List.sum_cons, hq]; omega
    · have := cap a b
      omega
  refine ⟨D, Nat.eq_zero_of_le_zero (minP 0 0 0 (Or.inr ⟨[], rfl, by simp [w]⟩)), ?_⟩
  intro a b
  refine ⟨cap a b, recur a b, ?_⟩
  intro hpos hn
  obtain ⟨l, hl, hv, hs, hq⟩ := obtainW a b hn
  cases l with
  | nil => simp at hs hq; omega
  | cons j l =>
    have hj := hv j (by simp)
    simp only [List.sum_cons, List.map_cons] at hs hq
    have ha : j ≤ a := by omega
    have hb : j^2 ≤ b := by omega
    have ht : w M (a-j) (b-j^2) l := ⟨fun x hx => hv x (by simp [hx]), by omega, by omega⟩
    have hpre := minP (a-j) (b-j^2) l.length (Or.inr ⟨l,rfl,ht⟩)
    have hpost := recur a b j hj.1 hj.2 ha hb
    simp only [List.length_cons] at hl
    exact ⟨j,hj.1,hj.2,ha,hb,by omega⟩

private theorem tableIff (n M L H : ℕ) (D : ℕ → ℕ → ℕ)
    (hz : D 0 0 = 0)
    (hd : ∀ a ≤ L, ∀ b ≤ H, D a b ≤ n+1 ∧
      (∀ j, 0 < j → j ≤ M → j ≤ a → j^2 ≤ b → D a b ≤ D (a-j) (b-j^2)+1) ∧
      (0 < a+b → D a b ≤ n → ∃ j, 0 < j ∧ j ≤ M ∧ j ≤ a ∧ j^2 ≤ b ∧
        D a b = D (a-j) (b-j^2)+1)) :
    ∀ a ≤ L, ∀ b ≤ H, ∀ k ≤ n,
    D a b ≤ k ↔ ∃ l : List ℕ, l.length ≤ k ∧ w M a b l := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro ha b hb k hk
    have step := hd a ha b hb
    constructor
    · intro h
      by_cases h0 : a+b = 0
      · have ea : a = 0 := by omega
        have eb : b = 0 := by omega
        subst a; subst b
        exact ⟨[], by simp, by simp [w]⟩
      · obtain ⟨j,j0,jM,ja,jb,e⟩ := step.2.2 (by omega) (h.trans hk)
        have lower := ih (a-j) (by omega) (by omega) (b-j^2) (by omega) (k-1) (by omega)
        obtain ⟨l, hl, hv, hs, hq⟩ := lower.mp (by omega)
        refine ⟨j::l, by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl|hx
          · exact ⟨j0,jM⟩
          · exact hv x hx
        · simp only [List.sum_cons, hs]; omega
        · simp only [List.map_cons, List.sum_cons, hq]; omega
    · rintro ⟨l,lk,hv,hs,hq⟩
      cases l with
      | nil => simp at hs hq; subst a; subst b; simp [hz]
      | cons j l =>
        have hj := hv j (by simp)
        simp only [List.sum_cons, List.map_cons] at hs hq
        simp only [List.length_cons] at lk
        have ht : w M (a-j) (b-j^2) l := ⟨fun x hx => hv x (by simp [hx]), by omega, by omega⟩
        have lower := ih (a-j) (by omega) (by omega) (b-j^2) (by omega) (k-1) (by omega)
        have hpre := lower.mpr ⟨l,by omega,ht⟩
        have hpost := step.2.1 j hj.1 hj.2 (by omega) (by omega)
        omega

private theorem filterWeight (l : List ℕ) (g : ℕ → ℕ) (hg : g 0 = 0) :
    ((l.filter fun j => decide (0 < j)).map g).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases hp : 0 < x
    · simp [hp,ih]
    · have he : x = 0 := by omega
      simp [he,hg,ih]

private theorem filterLength (l : List ℕ) :
    (l.filter fun j => decide (0 < j)).length = (l.map fun j => if 0 < j then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases hp : 0 < x <;> simp [hp,ih,Nat.add_comm]

private theorem ofFnFacts (n : ℕ) (f : ℕ → ℕ) :
    let s := List.ofFn (fun i : Fin n => f i)
    let l := s.filter fun j => decide (0 < j)
    l.length = ((Finset.range n).filter fun i => 0 < f i).card ∧
    l.sum = ∑ i ∈ Finset.range n, f i ∧
    (l.map fun j => j^2).sum = ∑ i ∈ Finset.range n, (f i)^2 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [filterLength, List.map_ofFn, List.sum_ofFn, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Fin.sum_univ_eq_sum_range (fun i => if 0 < f i then 1 else 0) n
  · have h := filterWeight (List.ofFn fun i : Fin n => f i) id rfl
    simp only [List.map_id_fun, id_eq] at h
    rw [h, List.sum_ofFn]
    exact Fin.sum_univ_eq_sum_range f n
  · rw [filterWeight _ _ (by simp), List.map_ofFn, List.sum_ofFn]
    exact Fin.sum_univ_eq_sum_range (fun i => (f i)^2) n

private theorem rangeList (n M a b k : ℕ) (hk : k ≤ n) :
    (∃ l : List ℕ, l.length ≤ k ∧ w M a b l) ↔
    (∃ f : ℕ → ℕ, (∀ i < n, f i ≤ M) ∧
      (∑ i ∈ Finset.range n, f i) = a ∧ (∑ i ∈ Finset.range n, (f i)^2) = b ∧
      ((Finset.range n).filter (fun i => 0 < f i)).card ≤ k) := by
  constructor
  · rintro ⟨l, hl, hp, ha, hb⟩
    let s := l ++ List.replicate (n-l.length) 0
    have hs : s.length = n := by simp [s]; omega
    let f (i : ℕ) := if h : i < s.length then s[i] else 0
    have hofs : List.ofFn (fun i : Fin n => f i) = s := by
      apply List.ext_getElem
      · simp [hs]
      · intro i hi hj
        simp [f,hj]
    have hfil : (s.filter fun j => decide (0 < j)) = l := by
      have hf : (l.filter fun j => decide (0 < j)) = l :=
        List.filter_eq_self.mpr (fun x hx => by simpa using (hp x hx).1)
      simp [s,List.filter_append,hf]
    have ⟨hc,hsa,hsb⟩ := ofFnFacts n f
    rw [hofs,hfil] at hc hsa hsb
    refine ⟨f, ?_, hsa.symm.trans ha, hsb.symm.trans hb, hc ▸ hl⟩
    intro i hi
    have hi' : i < s.length := by simpa [hs] using hi
    have hm : s[i] ∈ s := List.getElem_mem hi'
    change s[i]'hi' ∈ l ++ List.replicate (n-l.length) 0 at hm
    rcases List.mem_append.mp hm with hh|hh
    · simpa [f,hi'] using (hp _ hh).2
    · have eq := List.eq_of_mem_replicate hh
      simp [f,hi',eq]
  · rintro ⟨f,hf,ha,hb,hc⟩
    let l := (List.ofFn fun i : Fin n => f i).filter fun j => decide (0 < j)
    have ⟨hl,hsa,hsb⟩ := ofFnFacts n f
    change l.length = _ at hl
    change l.sum = _ at hsa
    change (l.map fun j => j^2).sum = _ at hsb
    refine ⟨l,hl.trans_le hc,?_,hsa.trans ha,hsb.trans hb⟩
    intro j hj
    obtain ⟨hj, hp⟩ := List.mem_filter.mp hj
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
    exact ⟨of_decide_eq_true hp,hf i i.isLt⟩

 theorem Conjectures.Goldbach.Hpj18vExactTable : (by
  classical
  exact
    ∀ n M L H : ℕ,
    let ok := fun D : ℕ → ℕ → ℕ => D 0 0 = 0 ∧
      ∀ a ≤ L, ∀ b ≤ H,
        D a b ≤ n+1 ∧
        (∀ j : ℕ, 0 < j → j ≤ M → j ≤ a → j^2 ≤ b →
          D a b ≤ D (a-j) (b-j^2) + 1) ∧
        (0 < a+b → D a b ≤ n →
          ∃ j : ℕ, 0 < j ∧ j ≤ M ∧ j ≤ a ∧ j^2 ≤ b ∧ D a b = D (a-j) (b-j^2)+1)
    (∃ D, ok D) ∧ ∀ D : ℕ → ℕ → ℕ, ok D →
      ∀ a ≤ L, ∀ b ≤ H, ∀ k ≤ n,
      (D a b ≤ k ↔ (∃ f : ℕ → ℕ, (∀ i < n, f i ≤ M) ∧
        (∑ i ∈ Finset.range n, f i) = a ∧ (∑ i ∈ Finset.range n, (f i)^2) = b ∧
        ((Finset.range n).filter (fun i => 0 < f i)).card ≤ k))) := by
  classical
  intro n M L H ok
  constructor
  · obtain ⟨D, hz, hd⟩ := existsTable n M
    exact ⟨D,hz,fun a _ b _ => hd a b⟩
  · intro D hD a ha b hb k hk
    exact (tableIff n M L H D hD.1 hD.2 a ha b hb k hk).trans
      (rangeList n M a b k hk)

