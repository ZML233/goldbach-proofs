import Conjectures.AntimagicGraphs.RegularGraphsComplete.LinkShift

namespace AntimagicResearch.RegularEven

open Finset
variable {X Y : Type*} [DecidableEq X] {R : X → Y → Prop} [DecidableRel R]
variable {S : Finset X} (F : LinkPack R S) (x : X)

/-- Alternating chain of endpoint slots, with no repeated centers. -/
structure LinkChain (n : ℕ) where
  slot : Fin (n+1) → S × Bool
  distinct : Function.Injective (fun i=> (slot i).1)
  start : R x (F.endpoints (slot 0))
  hop : ∀ i : Fin n, R (slot i.castSucc).1.val (F.endpoints (slot i.succ))

def LinkChain.entry {n : ℕ} (C : LinkChain F x n) : Fin (n+1) ↪ Y :=
  ⟨fun i=>F.endpoints (C.slot i),
   fun _ _ he=>C.distinct (congrArg Prod.fst (F.endpoints.injective he))⟩

def LinkChain.one (i : S × Bool) (h : R x (F.endpoints i)) : LinkChain F x 0 where
  slot := fun _=>i
  distinct := fun a b _=>Fin.ext (by have ha := a.isLt; have hb := b.isLt; omega)
  start := h
  hop := fun i=>Fin.elim0 i

def LinkChain.take {m n : ℕ} (C : LinkChain F x n) (h : m≤n) : LinkChain F x m where
  slot := fun i=>C.slot (i.castLE (Nat.succ_le_succ h))
  distinct := fun _ _ e=>Fin.ext (congrArg (fun j : Fin (n+1)=>j.val) (C.distinct e))
  start := C.start
  hop := fun i=> by
    have h₁ : i.castSucc.castLE (Nat.succ_le_succ h) = (i.castLE h).castSucc := rfl
    have h₂ : i.succ.castLE (Nat.succ_le_succ h) = (i.castLE h).succ := rfl
    rw [h₁,h₂]
    exact C.hop (i.castLE h)

/-- Append another link when its center has not occurred before. -/
def LinkChain.snoc {n : ℕ} (C : LinkChain F x n)
    (j : S × Bool) (hj : ∀ i, (C.slot i).1 ≠ j.1)
    (hr : R (C.slot (Fin.last n)).1.val (F.endpoints j)) : LinkChain F x (n+1) where
  slot := Fin.snoc C.slot j
  distinct := by
    intro a b h
    refine Fin.lastCases ?_ (fun i=>?_) a h
    · refine Fin.lastCases ?_ (fun k=>?_) b
      · intro _; rfl
      · intro he
        simp only [Fin.snoc_last,Fin.snoc_castSucc] at he
        exact False.elim (hj k he.symm)
    · refine Fin.lastCases ?_ (fun k=>?_) b
      · intro he
        simp only [Fin.snoc_last,Fin.snoc_castSucc] at he
        exact False.elim (hj i he)
      · intro he
        simp only [Fin.snoc_castSucc] at he
        exact congrArg Fin.castSucc (C.distinct he)
  start := by
    have he : (0 : Fin (n+1+1)) = (0 : Fin (n+1)).castSucc := rfl
    rw [he,Fin.snoc_castSucc]
    exact C.start
  hop := by
    intro i
    refine Fin.lastCases ?_ (fun t=>?_) i
    · have he : (Fin.last n).succ = Fin.last (n+1) := rfl
      rw [he,Fin.snoc_last,Fin.snoc_castSucc]
      exact hr
    · have he : t.castSucc.succ = t.succ.castSucc := rfl
      rw [he,Fin.snoc_castSucc,Fin.snoc_castSucc]
      exact C.hop t

omit [DecidableEq X] [DecidableRel R] in
theorem longest_link_chain (i : S × Bool) (h : R x (F.endpoints i)) :
    ∃ n, Nonempty (LinkChain F x n) ∧
      ∀ k, Nonempty (LinkChain F x k) → k≤n := by
  classical
  let P (n : ℕ) := Nonempty (LinkChain F x n)
  have hzero : P 0 := ⟨LinkChain.one F x i h⟩
  have hm := Nat.findGreatest_spec (P:=P) (Nat.zero_le S.card) hzero
  refine ⟨Nat.findGreatest P S.card,hm,?_⟩
  rintro k ⟨C⟩
  have hk := Fintype.card_le_of_injective (fun j => (C.slot j).1) C.distinct
  rw [Fintype.card_fin,Fintype.card_coe] at hk
  exact Nat.le_findGreatest (by omega) ⟨C⟩

/-- A chain plus one unused neighbor of its last center can augment the
family. The outsider's second neighbor is independently unused. -/
theorem LinkChain.extend_free {n : ℕ} (C : LinkChain F x n)
    {a z : Y} (ha : a ∉ Set.range F.endpoints) (hz : z ∉ Set.range F.endpoints)
    (haz : a≠z) (hxa : R x a) (htz : R (C.slot (Fin.last n)).1.val z) :
    Nonempty (LinkPack R (insert x S)) := by
  classical
  let slot : Fin (n+1) ↪ S × Bool :=
    ⟨C.slot,fun _ _ he=>C.distinct (congrArg Prod.fst he)⟩
  let v : Fin (n+1+1) ↪ Y :=
    ⟨Fin.snoc (C.entry F x) z,by
      intro a b h
      refine Fin.lastCases ?_ (fun i=>?_) a h
      · refine Fin.lastCases ?_ (fun k=>?_) b
        · intro _; rfl
        · intro he
          simp only [Fin.snoc_last,Fin.snoc_castSucc] at he
          exact False.elim (hz ⟨C.slot k,he.symm⟩)
      · refine Fin.lastCases ?_ (fun k=>?_) b
        · intro he
          simp only [Fin.snoc_last,Fin.snoc_castSucc] at he
          exact False.elim (hz ⟨C.slot i,he⟩)
        · intro he
          simp only [Fin.snoc_castSucc] at he
          exact congrArg Fin.castSucc ((C.entry F x).injective he)⟩
  have vh (i : Fin (n+1)) : v i.castSucc = F.endpoints (C.slot i) := by
    change @Fin.snoc (n+1) (fun _=>Y) (C.entry F x) z i.castSucc = _
    rw [Fin.snoc_castSucc]
    rfl
  have vl : v (Fin.last (n+1))=z := by
    change @Fin.snoc (n+1) (fun _=>Y) (C.entry F x) z (Fin.last (n+1)) = _
    exact Fin.snoc_last _ _
  have vzero : v 0=F.endpoints (C.slot 0) := vh 0
  refine F.augment_path R slot v (fun i=>(vh i).symm) ?_ ?_ ha ?_ (by rwa [vl]) ?_ hxa
  · intro i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · change R (C.slot (Fin.last n)).1.val (v (Fin.last (n+1)))
      rwa [vl]
    · have h := C.hop j
      change R (C.slot j.castSucc).1.val (v j.castSucc.succ)
      rw [show j.castSucc.succ=j.succ.castSucc by rfl, vh]
      exact h
  · rwa [vl]
  · rw [vzero]
    exact fun he=>ha ⟨C.slot 0,he.symm⟩
  · simpa only [vzero] using C.start

/-- Replacing the last center succeeds along every such simple chain:
all earlier centers remain, and the last center's entry becomes free. -/
theorem LinkChain.exchange_last [DecidableEq Y] {n : ℕ} (C : LinkChain F x n)
    {a : Y} (ha : a ∉ Set.range F.endpoints) (hx : R x a) :
    Nonempty (LinkPack R (insert x (S.erase (C.slot (Fin.last n)).1.val))) := by
  let t := (C.slot (Fin.last n)).1
  have hne (i : Fin n) : (C.slot i.castSucc).1.val ≠ t.val := by
    intro he
    have hf := C.distinct (Subtype.ext he)
    exact (Fin.castSucc_lt_last i).ne hf
  let slot : Fin n ↪ {u : X // u ∈ S.erase t.val} × Bool :=
    ⟨fun i=>(⟨(C.slot i.castSucc).1.val,mem_erase.mpr ⟨hne i,(C.slot i.castSucc).1.prop⟩⟩,
      (C.slot i.castSucc).2),
     fun i j h=>Fin.ext (congrArg (fun q : Fin (n+1)=>q.val)
      (C.distinct (Subtype.ext (congrArg (fun q : {u : X // u ∈ S.erase t.val} × Bool=>q.1.val) h))))⟩
  exact F.exchange_path R t.prop (C.slot (Fin.last n)).2 slot (C.entry F x)
    (fun _=>rfl) C.hop rfl ha (fun he=>ha ⟨C.slot 0,he.symm⟩) C.start hx

end AntimagicResearch.RegularEven
