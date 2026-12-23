import Conjectures.ListEdgeColouring.Deg5Order7EliminationAndOrder8K35Dichotomy.Frame

namespace DegFiveSmall
open Finset
theorem decode_case {n k lo hi cap:ℕ} {allow:Bool}
    (cat : CatOK n) (exclude : ∀ X:Frame n k lo hi cap allow, Covers X.w 0 0 → False)
    (H:SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (low:∀a,lo≤H.degree a) (high:∀a,H.degree a≤hi)
    (gap:∀a b,a≠b → ¬H.Adj a b → H.degree a+H.degree b≤cap) :
    Mat k (fun i j => decide (H.Adj i j)) ∨
      (allow=true ∧ Cut (fun i j => decide (H.Adj i j))) := by
  classical
  let A := fun (p:Equiv.Perm (Fin n)) (i j:Fin n) => decide (H.Adj (p i) (p j))
  obtain ⟨p,_,best⟩ := Finset.exists_max_image Finset.univ (fun p:Equiv.Perm (Fin n) => word (A p)) Finset.univ_nonempty
  let w := valOf (A p)
  have rel : atCode (n:=n) w = A p := by
    funext a b
    exact at_val cat (A p) (fun i j => by
      by_cases h : H.Adj (p i) (p j)
      · simp [A,h,h.symm]
      · have h' : ¬H.Adj (p j) (p i) := fun h' => h h'.symm
        simp [A,h,h']) (fun i => by simp [A]) a b
  have rows (a:Fin n) : row (A p) a = H.degree (p a) := by
    rw [← H.card_neighborFinset_eq_degree]
    apply Finset.card_equiv p
    intro i; simp [A,SimpleGraph.mem_neighborFinset]
  by_contra! bad
  have nom : ¬ Mat k (atCode (n:=n) w) := by
    rw [rel]; intro h
    obtain ⟨f,good⟩ := h
    exact bad.1 ⟨f.trans p.toEmbedding,good⟩
  have noc : allow=true → ¬ Cut (atCode (n:=n) w) := by
    intro ha
    rw [rel]; rintro ⟨s,sz,pairs⟩
    apply bad.2 ha
    refine ⟨s.map p.toEmbedding,by simpa using sz,?_⟩
    intro a ha' b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp ha'
    have no : p.symm b ∉ s := by
      intro hb'; exact hb (Finset.mem_map.mpr ⟨p.symm b,hb',p.apply_symm_apply b⟩)
    simpa [A] using pairs a ha (p.symm b) no
  let X : Frame n k lo hi cap allow :=
    { w := w
      low := fun a => by rw [rel,rows]; exact low _
      high := fun a => by rw [rel,rows]; exact high _
      gap := fun a b ne neg => by
        rw [rel] at neg ⊢
        rw [rows,rows]
        exact gap _ _ (p.injective.ne ne) (by simpa [A] using neg)
      nm := nom
      nc := noc
      can := fun a b => by
        rw [rel]
        exact best ((Equiv.swap a b).trans p) (Finset.mem_univ _) }
  exact exclude X (by simp [Covers,lb,ub])

end DegFiveSmall
