import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Film
import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Boot

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP

theorem mesh_complete {t k : ℕ} {s p : Bool} (ht : 32 ≤ t) :
    Band t s k p [false] (mesh t) false := by
  apply Band.oneY
  refine ⟨mesh_length _,?_,?_,fun _ _ => mesh_marked ht⟩
  · rw [mesh_get (by omega)]
    have h : ¬ Pin t t := by unfold Pin; omega
    simp [h]
  · exact fun _ _ => ⟨0,by omega,mesh_marked ht 0 (Or.inl rfl)⟩

theorem mesh_many {t : ℕ} (ht : 32 ≤ t) (s : Bool) (k n : ℕ) :
    Band t s k false (black n) (copies n (mesh t)) false := by
  induction n generalizing k with
  | zero => exact .nil _ _
  | succ n ih =>
    rw [copies.succ]
    exact (mesh_complete (k:=k) ht).append (ih _)

theorem slab_clean {t i : ℕ} {s : Bool} (hc : s = true → ¬Hot i) :
    Band t s i false [false] (white (t+1)) false :=
  Band.oneY ⟨white_length _,white_get (by omega),
    fun hs hh => False.elim (hc hs hh),by simp⟩

namespace Board
variable (B : Board)

theorem mod_t : B.t ≡ 1 [MOD B.D] := by
  exact ((Nat.modEq_iff_dvd' B.tpos).mpr B.period).symm
theorem t32 : B.t % 32 = 1 := by
  have h := Nat.mod_eq_zero_of_dvd (dvd_trans B.aligned B.period)
  have := B.large
  omega

theorem plain_idx (i : ℕ) : Plain (i % B.D) ↔ Plain i := by
  unfold Plain; rw [B.idx32]

theorem y_nonwrap {i : ℕ} (hi : i % B.D + 1 < B.D) :
    B.rowY i = if Plain i then white (B.t+1) else mesh B.t := by
  have hn : i % B.D ≠ B.D-1 := by omega
  simp [rowY,hn,B.last,B.plain_idx]

theorem after_pending {i : ℕ} (hi : i % B.D + 1 < B.D) :
    pending B.D (i+1) = false := by
  simp [pending, B.next_eq (show i % B.D ≠ B.D-1 by omega)]

theorem blank_row {i k : ℕ} {p s : Bool} {a : Word} (hi : i % B.D+1 < B.D)
    (ha : SafeLane B.t a.length) (hc : Carry s i a)
    (hp : p = true → i % B.D = 0 ∧ a.length = 0)
    (he : s = true → a.length = 0 → k % 32 = (i+4) % 32) :
    ∃ x b, a++B.rowY i = x++b ∧ YBlock B.t s k p x ∧ b.length = a.length ∧ Carry s (i+1) b := by
  rw [B.y_nonwrap hi]
  by_cases h : Plain i
  · rw [ite_eq_left h]
    have h32 := B.idx32 i
    have e : p = false := by
      cases p with
      | false => rfl
      | true =>
        have := (hp rfl).1
        unfold Plain at h
        omega
    subst p
    have hd := hc (by unfold Backup; unfold Plain at h; omega)
    obtain ⟨x,b,eq,hx,hb⟩ := white_row (i:=k) B.large ha hd
      (fun hs hl => plain_cool h (he hs hl))
    exact ⟨x,b,eq,hx,hb,fun hh => False.elim (hh (no_next_plain h))⟩
  · rw [ite_eq_right h]
    obtain ⟨x,b,eq,hx,hb,hd⟩ := mesh_row (i:=k) (s:=s) (p:=p) B.large ha (fun h => (hp h).2)
    exact ⟨x,b,eq,hx,hb,fun _ => hd⟩

theorem blanks {i k n : ℕ} {a : Word} {p s : Bool} (hn : 0 < n) (hi : i % B.D + n < B.D)
    (ha : SafeLane B.t a.length) (hc : Carry s i a)
    (hp : p = true → i % B.D = 0 ∧ a.length = 0)
    (he : s = true → a.length = 0 → k % 32 = (i+4) % 32) :
    ∃ x b, a++B.emit i (black n) = x++b ∧ Band B.t s k p (black n) x false ∧
      b.length = a.length ∧ Carry s (i+n) b := by
  induction n generalizing i k a p with
  | zero => omega
  | succ n ih =>
    obtain ⟨x,b,eq,hx,hb,hc'⟩ := B.blank_row (i:=i) (k:=k) (by omega) ha hc hp he
    rw [show black (n+1) = false :: black n from rfl, emit,
      show B.printCmd i false = B.rowY i from rfl, ← List.append_assoc,eq,List.append_assoc]
    by_cases e : n = 0
    · subst n
      rw [show B.emit (i+1) (black 0) = [] from rfl,List.append_nil]
      exact ⟨x,b,rfl,.oneY hx,hb,hc'⟩
    have hi' : (i+1) % B.D + n < B.D := by rw [B.next_eq (by omega)]; omega
    obtain ⟨y,d,ed,hy,hd,hd'⟩ := ih (k:=k+1) (p:=false) (by omega) hi'
      (by rwa [hb]) hc' (by simp) (by intro h₁ h₂; have := he h₁ (by omega);omega)
    rw [ed,← List.append_assoc,show i+(n+1) = i+1+n by omega]
    exact ⟨_,d,rfl,.y hx hy,hd.trans hb,hd'⟩

theorem zero_blanks {i k n : ℕ} {s : Bool} (hn : 0 < n) (hi : i % B.D + n < B.D)
    (he : s = true → k % 32 = (i+4) % 32) :
    Band B.t s k (pending B.D i) (black n) (B.emit i (black n)) false := by
  obtain ⟨x,b,eq,hx,hb,_⟩ := B.blanks hn hi (.inl rfl) (empty_carry s i)
    (p:=pending B.D i) (by simp [pending]) (fun h _ => he h)
  have hb' := List.length_eq_zero_iff.mp hb
  subst b
  rw [List.nil_append,List.append_nil] at eq
  rwa [eq]

theorem one_blank {L : Loom} {i k j : ℕ} (s : Bool) (hc : agreeClock B.D i k j) :
    ∃ c, Turn B L s i k j [false] [] c := by
  have hi := B.index i
  have h32 := clock32 B.aligned hc
  have hnext : agreeClock B.D (i+1) (k+1) (clock L j []) := by
    change k+1 ≡ i+1+4+qSize*j [MOD B.D]
    rw [show i+1+4+qSize*j = i+4+qSize*j+1 by omega]
    exact Nat.ModEq.add_right _ hc
  by_cases e : i % B.D = B.D-1
  · have hk : k % 32 = 3 := by
      have h := B.idx32 i
      rw [e,B.last_mod] at h; omega
    refine ⟨[true],⟨?_,(Chunk.dummy hk).single,le_refl _,hnext,by simp⟩⟩
    change Band B.t s k (pending B.D i) [true] (B.emit i [false]) (pending B.D (i+1))
    have hw := B.wide
    have h₁ : pending B.D i = false := by simp [pending,e,show B.D-1 ≠ 0 by omega]
    have h₂ : pending B.D (i+1) = true := by simp [pending,B.next_zero e]
    rw [h₁,h₂,B.emit_one,show B.printCmd i false = B.rowY i from rfl,rowY,ite_eq_left e]
    exact Band.oneX (.inl hk)
  · refine ⟨[false],⟨?_,(Chunk.blank _).single,le_refl _,hnext,by simp⟩⟩
    change Band B.t s k _ [false] _ (pending B.D (i+1))
    rw [B.after_pending (by omega)]
    exact B.zero_blanks (by decide : 0 < 1) (by omega) (fun _ => h32)

end Board
end ThreePCP
