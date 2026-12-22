import Mathlib

/- Bound overlap edges by charging ordered starts and realize a complete graph. -/

section
namespace EP
def live (a b : ℕ → Bool → ℕ) (i t : ℕ) :=
      ∃ j : Bool, a i j ≤ t ∧ t < b i j
def peak (n d : ℕ) (a b : ℕ → Bool → ℕ) :=
      ∀ t : ℕ, ((List.range n).filter (fun i =>
        (decide (a i false ≤ t ∧ t < b i false)) || (decide (a i true ≤ t ∧ t < b i true)))).length ≤ d
def legal (n : ℕ) (a b : ℕ → Bool → ℕ) :=
      ∀ i, i < n → a i false < b i false ∧ b i false < a i true ∧ a i true < b i true
def fits (n k : ℕ) (a b : ℕ → Bool → ℕ) :=
      ∃ c : Fin n → Fin k, ∀ i j, i ≠ j → (∃ t, live a b i.val t ∧ live a b j.val t) → c i ≠ c j
end EP
end

section
namespace EP
open Finset
open scoped Classical
theorem cap {n d : ℕ} {a b : ℕ → Bool → ℕ} (h : peak n d a b)
    (t : ℕ) : (univ.filter (fun i : Fin n => live a b i t)).card ≤ d := by
  specialize h t
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)] at h
  apply le_trans _ h
  apply card_le_card_of_injOn Fin.val
  · intro i hi
    obtain ⟨j,u,v⟩ := (mem_filter.mp hi).2
    cases j <;> simp [i.isLt,u,v]
  · exact Fin.val_injective.injOn

theorem degree {n r : ℕ} (R T : Fin n → Fin n → Prop) [DecidableRel R] [DecidableRel T]
    (h : ∀ i j, R i j → T i j ∨ T j i) (S : Finset (Fin n))
    (hp : ∀ i ∈ S, (S.filter (T i)).card ≤ r)
    (hu : ∃ i ∈ S, (S.filter (T i)).card < r) :
    ∃ i ∈ S, (S.filter (R i)).card < 2*r := by
  have lt : ∑ i ∈ S, (S.filter (T i)).card < ∑ _i ∈ S, r := sum_lt_sum hp hu
  have eq : ∑ i ∈ S, (S.filter fun j => T j i).card = ∑ i ∈ S, (S.filter (T i)).card := by
    simp only [card_filter]
    rw [sum_comm]
  have le : ∑ i ∈ S, (S.filter (R i)).card ≤ ∑ i ∈ S, ((S.filter (T i)).card + (S.filter fun j => T j i).card) := by
    apply sum_le_sum
    intro i _
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro j hj
    obtain ⟨u,v⟩ := mem_filter.mp hj
    simp only [mem_union,mem_filter,u,true_and]
    exact h i j v
  rw [sum_add_distrib,eq] at le
  by_contra! hn
  have f := sum_le_sum hn
  simp only [sum_const,smul_eq_mul] at lt f
  rw [show S.card * (2*r) = 2*(S.card*r) by ring] at f
  omega
end EP
end

section
namespace EP
open Finset

theorem greedy {n k : ℕ} (hk : 0 < k) (R : Fin n → Fin n → Prop) [DecidableRel R]
    (hs : ∀ i j, R i j → R j i) (hi : ∀ i, ¬ R i i)
    (h : ∀ S : Finset (Fin n), S.Nonempty → ∃ i ∈ S, (S.filter (R i)).card < k) :
    ∃ c : Fin n → Fin k, ∀ i j, R i j → c i ≠ c j := by
  have aux : ∀ S : Finset (Fin n), ∃ c : Fin n → Fin k,
      ∀ i ∈ S, ∀ j ∈ S, R i j → c i ≠ c j := by
    intro S
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases hh : S.Nonempty
      · obtain ⟨i,hiS,hd⟩ := h S hh
        obtain ⟨c,hc⟩ := ih (S.erase i) (erase_ssubset hiS)
        have hl : ((S.filter (R i)).image c).card < (univ : Finset (Fin k)).card := by
          simpa using (card_image_le.trans_lt hd : ((S.filter (R i)).image c).card < k)
        obtain ⟨u,_,hu⟩ := exists_mem_notMem_of_card_lt_card hl
        have hf : ∀ j ∈ S, R i j → c j ≠ u := fun j hj hr he =>
          hu (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,hr⟩,he⟩)
        refine ⟨fun j => if j = i then u else c j,?_⟩
        intro x hx y hy hr
        by_cases hxi : x = i
        · subst x
          have hyi : y ≠ i := fun he => hi i (he ▸ hr)
          simpa [hyi] using (hf y hy hr).symm
        by_cases hyi : y = i
        · subst y
          simpa [hxi] using hf x hx (hs _ _ hr)
        simpa [hxi,hyi] using hc x (mem_erase.mpr ⟨hxi,hx⟩) y (mem_erase.mpr ⟨hyi,hy⟩) hr
      · exact ⟨fun _ => ⟨0,hk⟩,fun i hi => (hh ⟨i,hi⟩).elim⟩
  obtain ⟨c,hc⟩ := aux univ
  exact ⟨c,fun i j => hc i (mem_univ _) j (mem_univ _)⟩

end EP
end

section
namespace EP
open Finset
set_option maxHeartbeats 800000 in
theorem upper (n d : ℕ) (a b : ℕ → Bool → ℕ) (hd : 2 ≤ d) (hl : legal n a b)
    (hp : peak n d a b) : fits n (4*(d-1)) a b := by
  classical
  let R := fun i j : Fin n => i ≠ j ∧ ∃ t, live a b i t ∧ live a b j t
  let F := fun (i : Fin n) (u : Bool) (j : Fin n) =>
    j ≠ i ∧ live a b j (a i u) ∧ (a j false < a i u ∨ (a j false = a i u ∧ j < i))
  let T := fun i j => F i false j ∨ F i true j
  have cov (i j : Fin n) (h : R i j) : T i j ∨ T j i := by
    obtain ⟨hne,t,⟨u,hu,hv⟩,⟨v,hw,hz⟩⟩ := h
    have hi := hl i i.isLt
    have hj := hl j j.isLt
    have e : F i u j ∨ F j v i := by
      have ai : a i false ≤ a i u := by cases u <;> omega
      have aj : a j false ≤ a j v := by cases v <;> omega
      by_cases he : a j v ≤ a i u ∧ (a j false < a i u ∨ (a j false = a i u ∧ j < i))
      · exact Or.inl ⟨hne.symm,⟨v,he.1,by omega⟩,he.2⟩
      · exact Or.inr ⟨hne,⟨u,by omega,by omega⟩,by omega⟩
    rcases e with e | e
    · left; cases u; exact Or.inl e; exact Or.inr e
    · right; cases v; exact Or.inl e; exact Or.inr e
  have cnt (S : Finset (Fin n)) (i : Fin n) (u : Bool) :
      (S.filter (F i u)).card ≤ d-1 := by
    have v : i ∉ S.filter (F i u) := by simp [F]
    have e : insert i (S.filter (F i u)) ⊆ univ.filter (fun j : Fin n => live a b j (a i u)) := by
      intro j hj
      rw [mem_filter]
      refine ⟨mem_univ _,?_⟩
      rcases mem_insert.mp hj with rfl | hj
      · have h := hl j j.isLt
        exact ⟨u,le_rfl,by cases u <;> omega⟩
      · exact (mem_filter.mp hj).2.2.1
    have l := le_trans (card_le_card e) (cap hp (a i u))
    rw [card_insert_of_notMem v] at l
    omega
  have deg (S : Finset (Fin n)) (hS : S.Nonempty) : ∃ i ∈ S, (S.filter (R i)).card < 4*(d-1) := by
    have ll (i : Fin n) : (S.filter (T i)).card ≤
        (S.filter (F i false)).card + (S.filter (F i true)).card := by
      unfold T
      rw [filter_or]
      exact card_union_le _ _
    rw [show 4*(d-1) = 2*(2*(d-1)) by omega]
    apply degree R T cov S
    · intro i _
      have := ll i
      have := cnt S i true
      have := cnt S i false
      omega
    · obtain ⟨v,hv,hm⟩ := exists_min_image S (fun i => a i false) hS
      let V := S.filter (fun i : Fin n => a i false = a v false)
      have vn : V.Nonempty := ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩
      let i := V.min' vn
      obtain ⟨hi,he⟩ := mem_filter.mp (V.min'_mem vn)
      refine ⟨i,hi,?_⟩
      have ze : S.filter (F i false) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro j hj
        obtain ⟨hj,_,_,orh⟩ := mem_filter.mp hj
        have := hm j hj
        have ie : a i false = a v false := he
        have jv : j ∈ V := mem_filter.mpr ⟨hj,by omega⟩
        have ji : i ≤ j := min'_le _ _ jv
        omega
      have l := ll i
      rw [ze,card_empty] at l
      have := cnt S i true
      omega
  obtain ⟨c,hc⟩ := greedy (by omega : 0 < 4*(d-1)) R
    (by rintro i j ⟨u,t,v,w⟩;exact ⟨u.symm,t,w,v⟩)
    (fun i h => h.1 rfl) deg
  exact ⟨c,fun i j h v => hc i j ⟨h,v⟩⟩
end EP
end

section
namespace EP
open Finset
private def lowA (i : ℕ) (j : Bool) : ℕ :=
  if j then (if i % 4=0 then 12 else if i % 4=1 then 16 else if i % 4=2 then 10 else 14)
  else 2*(i % 4)
private def lowB (i : ℕ) (j : Bool) := lowA i j+3

private lemma lowLeg (i : ℕ) :
    lowA i false < lowB i false ∧ lowB i false < lowA i true ∧ lowA i true < lowB i true := by
  simp only [lowB,lowA,ite_true,Bool.false_eq_true,ite_false]
  split_ifs <;> omega

private lemma lowAll : ∀ i j : Fin 4, ∃ t : Fin 19,
    (∃ s : Bool, lowA i s ≤ t.val ∧ t.val < lowB i s) ∧
    (∃ s : Bool, lowA j s ≤ t.val ∧ t.val < lowB j s) := by decide

private lemma lowOverlap (i j : ℕ) : ∃ t, live lowA lowB i t ∧ live lowA lowB j t := by
  obtain ⟨t,ht⟩ := lowAll ⟨i % 4,by omega⟩ ⟨j % 4,by omega⟩
  refine ⟨t.val,?_⟩
  simpa only [live,lowB,lowA,Nat.mod_mod] using ht

private lemma lowFits (h k : ℕ) : fits (4*h) k lowA lowB ↔ 4*h ≤ k := by
  constructor
  · rintro ⟨c,hc⟩
    have hi : Function.Injective c := by
      intro i j hij
      by_contra hne
      exact hc i j hne (lowOverlap i j) hij
    simpa using Fintype.card_le_of_injective c hi
  · intro hk
    exact ⟨Fin.castLE hk,fun i j hij _ he => hij (Fin.ext (congrArg (fun x : Fin k => x.val) he))⟩

private def lowBit (t i : ℕ) :=
  decide (lowA i false ≤ t ∧ t < lowB i false) || decide (lowA i true ≤ t ∧ t < lowB i true)

private lemma lowPeak4 : ∀ t : Fin 20, (([0,1,2,3] : List ℕ).filter (lowBit t)).length ≤ 2 := by
  decide

private lemma lowEq (t h i : ℕ) : lowBit t (4*h+i) = lowBit (min t 19) i := by
  have hm : (4*h+i) % 4=i % 4 := by omega
  simp only [lowBit,lowB,lowA,hm,ite_true,Bool.false_eq_true,ite_false]
  split_ifs <;> grind

private lemma lowPeak (t h : ℕ) : ((List.range (4*h)).filter (lowBit t)).length ≤ 2*h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have ha : List.range (4*(h+1)) = List.range (4*h) ++ [4*h+0,4*h+1,4*h+2,4*h+3] := by
      rw [Nat.mul_succ]
      simp [List.range_succ]
    rw [ha,List.filter_append,List.length_append,Nat.mul_succ]
    refine Nat.add_le_add ih ?_
    have he := lowPeak4 ⟨min t 19,by omega⟩
    simpa only [List.filter_cons,lowEq,List.filter_nil,apply_ite List.length,List.length_cons,List.length_nil] using he

theorem lower : ∀ h : ℕ, 1 ≤ h → ∃ a b, legal (4*h) a b ∧ peak (4*h) (2*h) a b ∧
      ∀ k, (fits (4*h) k a b ↔ 4*h ≤ k) :=
  fun h _ => ⟨lowA,lowB,fun i _ => lowLeg i,fun t => lowPeak t h,lowFits h⟩
end EP
end

section
theorem Conjectures.Goldbach.TmTwoEpochCellReuse : (by
  exact
    let live := fun (a b : ℕ → Bool → ℕ) (i t : ℕ) =>
      ∃ j : Bool, a i j ≤ t ∧ t < b i j
    let peak := fun (n d : ℕ) (a b : ℕ → Bool → ℕ) =>
      ∀ t : ℕ, ((List.range n).filter (fun i =>
        (decide (a i false ≤ t ∧ t < b i false)) || (decide (a i true ≤ t ∧ t < b i true)))).length ≤ d
    let legal := fun (n : ℕ) (a b : ℕ → Bool → ℕ) =>
      ∀ i, i < n → a i false < b i false ∧ b i false < a i true ∧ a i true < b i true
    let fits := fun (n k : ℕ) (a b : ℕ → Bool → ℕ) =>
      ∃ c : Fin n → Fin k, ∀ i j, i ≠ j → (∃ t, live a b i.val t ∧ live a b j.val t) → c i ≠ c j
    (∀ n d a b, 2 ≤ d → legal n a b → peak n d a b → fits n (4*(d-1)) a b) ∧
    (∀ h : ℕ, 1 ≤ h → ∃ a b, legal (4*h) a b ∧ peak (4*h) (2*h) a b ∧
      ∀ k, (fits (4*h) k a b ↔ 4*h ≤ k))) := by
  exact ⟨EP.upper, EP.lower⟩
end
