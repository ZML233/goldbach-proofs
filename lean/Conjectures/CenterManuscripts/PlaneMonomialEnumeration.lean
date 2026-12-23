import Mathlib

theorem Conjectures.CenterManuscripts.PlaneMonomialEnumeration : (by
  classical
  exact ∃ grid : ℕ → List (ℕ × ℕ), Primrec grid ∧ ∀ d, (grid d).Nodup ∧ ∀ k, (k ∈ grid d ↔ k.1 + k.2 ≤ d)) := by
  let sq := fun d : ℕ => List.range (d+1) ×ˢ List.range (d+1)
  have hr : Primrec (fun d : ℕ => List.range (d+1)) := Primrec.list_range.comp Primrec.succ
  have hs : Primrec sq := by
    change Primrec (fun d : ℕ => (List.range (d+1)).flatMap (fun i => (List.range (d+1)).map (Prod.mk i)))
    apply Primrec.list_flatMap hr
    exact Primrec.list_map (hr.comp Primrec.fst) (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have ht : PrimrecRel (fun (k : ℕ × ℕ) d => k.1 + k.2 ≤ d) :=
    Primrec.nat_le.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)) Primrec.snd
  refine ⟨fun d => (sq d).filter (fun k => decide (k.1 + k.2 ≤ d)),ht.listFilter.comp hs Primrec.id,?_⟩
  intro d
  refine ⟨(List.nodup_range.product List.nodup_range).filter _,?_⟩
  rintro ⟨a,b⟩
  simp [sq,List.mem_product]
  omega
