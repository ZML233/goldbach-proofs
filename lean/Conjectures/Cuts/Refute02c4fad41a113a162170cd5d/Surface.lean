import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Quota

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP

def Dirty (s : Bool) (w : Word) := s = true → 0 < w.length → false ∈ w
def Carry (s : Bool) (i : ℕ) (w : Word) := ¬ Backup i → Dirty s w

theorem empty_carry (s : Bool) (i : ℕ) : Carry s i [] := by simp [Carry,Dirty]

theorem plain_cool {i k : ℕ} (h : Plain i) (he : k % 32 = (i+4) % 32) : ¬ Hot k := by
  unfold Plain at h
  unfold Hot Writer Backup
  omega

theorem slab_cool {i k : ℕ} (h : Writer i) (he : k % 32 = (i+3) % 32) : ¬ Hot k := by
  unfold Writer at h
  unfold Hot Writer Backup
  omega

theorem safe_bounds {t : ℕ} {a : Word} (ht : 32 ≤ t) (h : SafeLane t a.length) :
    a.length < t-2 := by unfold SafeLane at h; omega

theorem surface_split {t : ℕ} {a y : Word} (hl : a.length ≤ t)
    (hy : y.length = t+1) :
    ∃ x b, a++y = x++b ∧ x.length = t+1 ∧ b.length = a.length ∧
      (∀ j < t+1, x[j]? = (a++y)[j]?) ∧
      (∀ j < a.length, b[j]? = y[t+1-a.length+j]?) := by
  let z := a++y
  have hz : z.length = a.length + (t+1) := by rw [show z = a++y from rfl,List.length_append,hy]
  refine ⟨z.take (t+1),z.drop (t+1),(List.take_append_drop _ _).symm,
    List.length_take_of_le (by omega), by rw [List.length_drop,hz]; omega,?_,?_⟩
  · intro j hj
    rw [List.getElem?_take_of_lt hj]
  · intro j _
    rw [List.getElem?_drop, show z = a++y from rfl,
      List.getElem?_append_right (by omega), show t+1+j-a.length = t+1-a.length+j by omega]

theorem mesh_row {t i : ℕ} {p s : Bool} {a : Word} (ht : 32 ≤ t)
    (h : SafeLane t a.length) (hp : p = true → a.length = 0) :
    ∃ x b, a ++ mesh t = x++b ∧ YBlock t s i p x ∧ b.length = a.length ∧ Dirty s b := by
  have ha := safe_bounds ht h
  obtain ⟨x,b,he,hx,hb,ex,eb⟩ := surface_split (show a.length ≤ t by omega) (mesh_length t)
  refine ⟨x,b,he,⟨hx,?_,?_,?_⟩,hb,?_⟩
  · rw [ex t (by omega), List.getElem?_append_right (by omega), mesh_get (by omega)]
    have hn : ¬ Pin t (t-a.length) := by unfold Pin; unfold SafeLane at h; omega
    simp [hn]
  · intro _ _
    refine ⟨a.length,ha,?_⟩
    rw [ex _ (by omega), List.getElem?_append_right (le_refl _), Nat.sub_self, mesh_get (by omega)]
    simp [Pin]
  · intro _ h₁ j hpin
    have hl := hp h₁
    have hj : j < t+1 := by unfold Pin at hpin; omega
    rw [ex j hj,List.getElem?_append_right (by omega), hl,Nat.sub_zero,mesh_get hj]
    simp [hpin]
  · intro _ hpos
    unfold SafeLane at h
    have hg := eb (a.length-3) (by omega)
    rw [show t+1-a.length+(a.length-3)=t-2 by omega,mesh_get (by omega)] at hg
    simp [Pin] at hg
    exact List.mem_of_getElem? hg

theorem white_row {t i : ℕ} {s : Bool} {a : Word} (ht : 32 ≤ t)
    (h : SafeLane t a.length) (hd : Dirty s a)
    (hc : s = true → a.length = 0 → ¬ Hot i) :
    ∃ x b, a ++ white (t+1) = x++b ∧ YBlock t s i false x ∧ b.length = a.length := by
  have ha := safe_bounds ht h
  obtain ⟨x,b,he,hx,hb,ex,_⟩ := surface_split (show a.length ≤ t by omega) (white_length (t+1))
  refine ⟨x,b,he,⟨hx,?_,?_,by simp⟩,hb⟩
  · rw [ex t (by omega), List.getElem?_append_right (by omega), white_get (by omega)]
  · intro hs hhot
    have h₁ : a.length ≠ 0 := fun e => hc hs e hhot
    obtain ⟨j,hj⟩ := List.getElem?_of_mem (hd hs (by omega))
    have := slot_ok hj
    exact ⟨j, by omega, by rw [ex _ (by omega), List.getElem?_append_left this,hj]⟩

theorem no_next_plain {i : ℕ} (h : Plain i) : Backup (i+1) := by
  unfold Plain at h; unfold Backup; omega

theorem mesh_marked {t : ℕ} (ht : 32 ≤ t) : Marks t (mesh t) := by
  intro j hj
  rw [mesh_get (by unfold Pin at hj; omega)]
  simp [hj]

end ThreePCP
