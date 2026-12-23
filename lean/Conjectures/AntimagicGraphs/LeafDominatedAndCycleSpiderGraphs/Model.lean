import Conjectures.AntimagicGraphs.LeafDominatedAndCycleSpiderGraphs.Split
import Conjectures.AntimagicGraphs.LeafDominatedAndCycleSpiderGraphs.Rooted
open SimpleGraph Finset
open scoped Classical
namespace LeafCyclePeel
variable {r t:ℕ} (b:Fin t→ℕ)
abbrev W (r:ℕ) {t:ℕ} (b:Fin t→ℕ) := Fin r ⊕ (Σ i:Fin t, Fin (b i))
def rel : W r b → W r b → Prop
  | .inl u,.inl v => (u.val+1) % r = v.val
  | .inl u,.inr ⟨_,s⟩ => u.val=0 ∧ s.val=0
  | .inr ⟨i,s⟩,.inr ⟨j,z⟩ => i=j ∧ s.val+1=z.val
  | _,_ => False
abbrev Model := SimpleGraph.fromRel (rel (r:=r) b)
def root (hr:3≤r) : W r b := .inl ⟨0,by omega⟩
def last (hr:3≤r) : W r b := .inl ⟨r-1,by omega⟩
abbrev Tree (hr:3≤r) := split (Model b) (root b hr) (last b hr)

def parent (hr:3≤r) : Option (W r b) → Option (W r b)
  | none => some (last b hr)
  | some (.inl i) => some (.inl ⟨i.val-1,by have:=i.isLt;omega⟩)
  | some (.inr ⟨i,s⟩) => if s.val=0 then some (root b hr)
      else some (.inr ⟨i,⟨s.val-1,by have:=s.isLt;omega⟩⟩)

def depth : Option (W r b) → ℕ
  | none => r
  | some (.inl i) => i.val
  | some (.inr ⟨_,s⟩) => s.val+1

def child : Option (W r b) → Option (W r b)
  | none => none
  | some (.inl i) => if h:i.val+1<r then some (.inl ⟨i.val+1,h⟩) else none
  | some (.inr ⟨i,s⟩) => if h:s.val+1<b i then some (.inr ⟨i,⟨s.val+1,h⟩⟩) else none

lemma descending (hr:3≤r) : ∀ y, y≠some (root b hr) →
    depth b (parent b hr y) < depth b y := by
  rintro (_|i|⟨j,s⟩) h
  · simp [parent,last,depth];omega
  · simp [root,Fin.ext_iff] at h
    simp [parent,depth];omega
  · by_cases z:s.val=0 <;> simp [parent,z,root,depth] <;> omega

lemma recover (hr:3≤r) : ∀ y, y≠some (root b hr) →
    parent b hr y≠some (root b hr) → child b (parent b hr y)=y := by
  rintro (_|i|⟨j,s⟩) h hz
  · simp [parent,last,child,show ¬(r-1+1<r) by omega]
  · simp [root,Fin.ext_iff] at h
    have he:i.val-1+1=i.val:=by omega
    simp [parent,child,he,i.isLt]
  · by_cases z:s.val=0
    · simp [parent,z] at hz
    · have he:s.val-1+1=s.val:=by omega
      simp [parent,child,z,he,s.isLt]

lemma forward_wrap (hr:3≤r) (x y:Fin r) :
    (x.val+1) % r = y.val ↔ x.val+1=y.val ∨ (x.val=r-1 ∧ y.val=0) := by
  have hx:=x.isLt
  by_cases lt:x.val+1<r
  · rw [Nat.mod_eq_of_lt lt];omega
  · have eq:x.val+1=r:=by omega
    rw [eq,Nat.mod_self];have hy:=y.isLt;omega

lemma actual (hr:3≤r) : ∀x y,(Tree b hr).Adj x y ↔
    Comes (some (root b hr)) (parent b hr) x y := by
  rintro (_|i|⟨j,s⟩) (_|k|⟨l,v⟩)
  all_goals try simp [Tree,split,Comes,parent,root,last,Model,SimpleGraph.fromRel_adj,
    rel,Sym2.eq_iff,forward_wrap hr,Fin.ext_iff,eq_comm]
  all_goals try omega
  case some.inr.some.inr =>
    by_cases jl:j=l
    · subst l
      split_ifs <;> simp_all [Fin.ext_iff] <;> omega
    · have ne:j.val≠l.val := fun e=>jl (Fin.ext e)
      split_ifs <;> simp_all [Fin.ext_iff]
  all_goals split_ifs <;> simp_all [Fin.ext_iff]

lemma link (hr:3≤r) : (Model b).Adj (root b hr) (last b hr) := by
  refine ⟨by simp [root,last,Fin.ext_iff];omega,Or.inr ?_⟩
  change (r-1+1) % r = 0
  rw [show r-1+1=r by omega,Nat.mod_self]

lemma branches (hr:3≤r) : ∀ x:Option (W r b),x≠some (root b hr)→(Tree b hr).degree x≤2 := by
  classical
  intro x ne
  apply deg_at_most_two _ _ _ (actual b hr)
  intro a d ha hd pa pd
  have ha' := recover b hr a ha (pa ▸ ne)
  have hd' := recover b hr d hd (pd ▸ ne)
  rw [pa] at ha';rw [pd] at hd'
  exact ha'.symm.trans hd'

lemma central (hr:3≤r) (ht:1≤t) (hb:∀i,1≤b i) : 2 ≤ (Tree b hr).degree (some (root b hr)) := by
  classical
  let i : Fin t := ⟨0,by omega⟩
  let y : Option (W r b) := some (.inl ⟨1,by omega⟩)
  let z : Option (W r b) := some (.inr ⟨i,⟨0,by have:=hb i; omega⟩⟩)
  have yz : y≠z := by simp [y,z]
  have yA : y∈(Tree b hr).neighborFinset (some (root b hr)) := by
    apply ((Tree b hr).mem_neighborFinset _ _).mpr
    apply (actual b hr _ _).mpr
    right;simp [y,parent,root,Fin.ext_iff]
  have zA : z∈(Tree b hr).neighborFinset (some (root b hr)) := by
    apply ((Tree b hr).mem_neighborFinset _ _).mpr
    apply (actual b hr _ _).mpr
    right;simp [z,parent,root]
  have h : ({y,z}:Finset _ )⊆(Tree b hr).neighborFinset (some (root b hr)) := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|h
    · exact yA
    · simpa [Finset.mem_singleton.mp h] using zA
  have := Finset.card_le_card h
  simpa [yz,SimpleGraph.card_neighborFinset_eq_degree] using this

end LeafCyclePeel
