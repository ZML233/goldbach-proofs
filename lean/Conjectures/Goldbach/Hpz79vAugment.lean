import Mathlib

open Finset

namespace Hpz79v

/-- A set of board cells is good when it has at most one cell per row and per column. -/
def Good (S : Finset (ℕ × ℕ)) : Prop :=
  Set.InjOn Prod.fst (↑S : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (↑S : Set (ℕ × ℕ))

/-- Two cells conflict when they share a row or a column. -/
def Adj (e f : ℕ × ℕ) : Prop := e.1 = f.1 ∨ e.2 = f.2

/-- Side `b` coordinate: `false` = row, `true` = column. -/
def Side (b : Bool) (e : ℕ × ℕ) : ℕ := if b then e.2 else e.1

/-- A finite set of cells is connected when every nontrivial cut has a conflicting pair. -/
def CutConn (C : Finset (ℕ × ℕ)) : Prop :=
  ∀ J ⊆ C, J.Nonempty → (C \ J).Nonempty → ∃ e ∈ J, ∃ f ∈ C \ J, Adj e f

lemma good_iff {S : Finset (ℕ × ℕ)} :
    Good S ↔ ∀ a ∈ S, ∀ b ∈ S, Adj a b → a = b := by
  constructor
  · rintro ⟨h1, h2⟩ a ha b hb hab
    rcases hab with h | h
    · exact h1 (by simpa using ha) (by simpa using hb) h
    · exact h2 (by simpa using ha) (by simpa using hb) h
  · intro h
    constructor
    · intro a ha b hb hab
      exact h a (by simpa using ha) b (by simpa using hb) (Or.inl hab)
    · intro a ha b hb hab
      exact h a (by simpa using ha) b (by simpa using hb) (Or.inr hab)

lemma good_subset {S T : Finset (ℕ × ℕ)} (h : Good T) (hST : S ⊆ T) : Good S := by
  rw [good_iff] at *
  intro a ha b hb hab
  exact h a (hST ha) b (hST hb) hab

@[simp] lemma side_false (e : ℕ × ℕ) : Side false e = e.1 := rfl
@[simp] lemma side_true (e : ℕ × ℕ) : Side true e = e.2 := rfl

lemma adj_of_side {b : Bool} {e f : ℕ × ℕ} (h : Side b e = Side b f) : Adj e f := by
  cases b
  · exact Or.inl (by simpa using h)
  · exact Or.inr (by simpa using h)

lemma side_cases_of_adj {b : Bool} {x y : ℕ × ℕ} (h : Adj x y) :
    Side b x = Side b y ∨ Side (!b) x = Side (!b) y := by
  rcases h with h | h
  · cases b
    · exact Or.inl (by simpa using h)
    · exact Or.inr (by simpa using h)
  · cases b
    · exact Or.inr (by simpa using h)
    · exact Or.inl (by simpa using h)

lemma mem_H_iff {A B : Finset (ℕ × ℕ)} {e : ℕ × ℕ} :
    e ∈ (A \ B) ∪ (B \ A) ↔ (e ∈ A ∧ e ∉ B) ∨ (e ∈ B ∧ e ∉ A) := by
  simp only [Finset.mem_union, Finset.mem_sdiff]

lemma opp_of_adj {A B : Finset (ℕ × ℕ)} (hA : Good A) (hB : Good B) {e f : ℕ × ℕ}
    (he : e ∈ (A \ B) ∪ (B \ A)) (hf : f ∈ (A \ B) ∪ (B \ A))
    (hne : e ≠ f) (hsh : Adj e f) :
    (e ∈ A ∧ f ∈ B) ∨ (e ∈ B ∧ f ∈ A) := by
  rcases mem_H_iff.mp he with ⟨heA, heB⟩ | ⟨heB, heA⟩
  · rcases mem_H_iff.mp hf with ⟨hfA, _⟩ | ⟨hfB, _⟩
    · exact absurd (good_iff.mp hA e heA f hfA hsh) hne
    · exact Or.inl ⟨heA, hfB⟩
  · rcases mem_H_iff.mp hf with ⟨hfA, _⟩ | ⟨hfB, _⟩
    · exact Or.inr ⟨heB, hfA⟩
    · exact absurd (good_iff.mp hB e heB f hfB hsh) hne

lemma share_unique {A B : Finset (ℕ × ℕ)} (hA : Good A) (hB : Good B)
    {C : Finset (ℕ × ℕ)} (hC : C ⊆ (A \ B) ∪ (B \ A)) {b : Bool} {e f g : ℕ × ℕ}
    (he : e ∈ C) (hf : f ∈ C) (hg : g ∈ C) (hfe : f ≠ e) (hge : g ≠ e)
    (hfb : Side b f = Side b e) (hgb : Side b g = Side b e) : f = g := by
  have hfg : Adj f g := adj_of_side (hfb.trans hgb.symm)
  rcases mem_H_iff.mp (hC he) with ⟨heA, heB⟩ | ⟨heB, heA⟩
  · rcases opp_of_adj hA hB (hC he) (hC hf) (fun h => hfe h.symm)
      (adj_of_side hfb.symm) with ⟨_, hfB⟩ | ⟨hEB, _⟩
    · rcases opp_of_adj hA hB (hC he) (hC hg) (fun h => hge h.symm)
        (adj_of_side hgb.symm) with ⟨_, hgB⟩ | ⟨hEB2, _⟩
      · exact good_iff.mp hB f hfB g hgB hfg
      · exact absurd hEB2 heB
    · exact absurd hEB heB
  · rcases opp_of_adj hA hB (hC he) (hC hf) (fun h => hfe h.symm)
      (adj_of_side hfb.symm) with ⟨hEA, _⟩ | ⟨_, hfA⟩
    · exact absurd hEA heA
    · rcases opp_of_adj hA hB (hC he) (hC hg) (fun h => hge h.symm)
        (adj_of_side hgb.symm) with ⟨hEA2, _⟩ | ⟨_, hgA⟩
      · exact absurd hEA2 heA
      · exact good_iff.mp hA f hfA g hgA hfg

lemma adj_symm {a b : ℕ × ℕ} (h : Adj a b) : Adj b a := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr h.symm

lemma side_cases_of_adj' {b : Bool} {x y : ℕ × ℕ} (h : Adj x y) :
    Side b x = Side b y ∨ Side (!b) x = Side (!b) y := side_cases_of_adj h

section Count

variable {A B : Finset (ℕ × ℕ)}

lemma count_le (hA : Good A) (hB : Good B) :
    ∀ C : Finset (ℕ × ℕ), C ⊆ (A \ B) ∪ (B \ A) → CutConn C →
      (C ∩ B).card ≤ (C ∩ A).card + 1 := by
  intro C
  induction C using Finset.strongInduction with
  | H C IH =>
    intro hC hconn
    rcases Nat.lt_or_ge C.card 2 with hlt | hge
    · have h1 : (C ∩ B).card ≤ 1 := by
        have h2 : (C ∩ B).card ≤ C.card := Finset.card_le_card Finset.inter_subset_left
        omega
      omega
    · by_cases hleaf : ∃ e ∈ C, ∃ b : Bool, ¬ ∃ f ∈ C, f ≠ e ∧ Side b f = Side b e
      · obtain ⟨e, heC, b, hb⟩ := hleaf
        have hbne : ∀ f ∈ C, f ≠ e → Side b f ≠ Side b e := by
          intro f hf hfe h
          exact hb ⟨f, hf, hfe, h⟩
        have hother : ∃ f ∈ C, f ≠ e ∧ Side (!b) f = Side (!b) e := by
          by_contra hno
          have hno' : ∀ f ∈ C, f ≠ e → Side (!b) f ≠ Side (!b) e := by
            intro f hf hfe h
            exact hno ⟨f, hf, hfe, h⟩
          have hiso : ∀ f ∈ C, f ≠ e → ¬ Adj e f := by
            intro f hf hfe hadj
            rcases side_cases_of_adj (b := b) hadj with hs | hs
            · exact hbne f hf hfe hs.symm
            · exact hno' f hf hfe hs.symm
          have hsub : ({e} : Finset (ℕ × ℕ)) ⊆ C := by
            intro x hx
            rw [Finset.mem_singleton] at hx
            rw [hx]
            exact heC
          have hne1 : ({e} : Finset (ℕ × ℕ)).Nonempty :=
            ⟨e, Finset.mem_singleton_self e⟩
          have hcomp : (C \ {e}).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hempty
            have h1 : C ⊆ ({e} : Finset (ℕ × ℕ)) := by
              intro x hx
              by_contra hx'
              have hx'' : x ∈ C \ {e} := Finset.mem_sdiff.mpr ⟨hx, by simpa using hx'⟩
              rw [hempty] at hx''
              exact Finset.notMem_empty x hx''
            have h2 : C.card ≤ 1 := by
              calc C.card ≤ ({e} : Finset (ℕ × ℕ)).card := Finset.card_le_card h1
                _ = 1 := Finset.card_singleton e
            omega
          obtain ⟨x, hx, y, hy, hxy⟩ := hconn {e} hsub hne1 hcomp
          rw [Finset.mem_singleton] at hx
          have hyC : y ∈ C := (Finset.mem_sdiff.mp hy).1
          have hyne : y ≠ e := by
            intro h
            exact (Finset.mem_sdiff.mp hy).2 (by simp [h])
          exact hiso y hyC hyne (hx ▸ hxy)
        obtain ⟨f, hfC, hfe, hfs⟩ := hother
        have huniq : ∀ g ∈ C, g ≠ e → Side (!b) g = Side (!b) e → g = f := by
          intro g hg hge hgs
          exact share_unique hA hB hC heC hg hfC hge hfe hgs hfs
        have hN_e : ∀ g ∈ C, g ≠ e → Adj g e → g = f := by
          intro g hg hge hadj
          rcases side_cases_of_adj (b := b) hadj with hs | hs
          · exact absurd hs (hbne g hg hge)
          · exact huniq g hg hge hs
        let C' : Finset (ℕ × ℕ) := (C.erase e).erase f
        have hC'sub : C' ⊆ C := by
          intro x hx
          simp only [C', Finset.mem_erase] at hx
          exact hx.2.2
        have hmemC' : ∀ x, x ∈ C' ↔ x ∈ C ∧ x ≠ e ∧ x ≠ f := by
          intro x
          simp only [C', Finset.mem_erase]
          constructor
          · rintro ⟨h1, h2, h3⟩
            exact ⟨h3, h2, h1⟩
          · rintro ⟨h1, h2, h3⟩
            exact ⟨h3, h2, h1⟩
        have hC'card : C'.card = C.card - 2 := by
          have hf' : f ∈ C.erase e := by
            simp only [Finset.mem_erase]
            exact ⟨hfe, hfC⟩
          have h1 : (C.erase e).card = C.card - 1 := Finset.card_erase_of_mem heC
          have h2 : C'.card = (C.erase e).card - 1 := Finset.card_erase_of_mem hf'
          omega
        have hC'conn : CutConn C' := by
          by_contra hnot
          unfold CutConn at hnot
          push_neg at hnot
          obtain ⟨J, hJsub, hJne, hKne, hnoJ⟩ := hnot
          have hJsubC : J ⊆ C := hJsub.trans hC'sub
          have hfCJ : f ∈ C \ J := by
            refine Finset.mem_sdiff.mpr ⟨hfC, ?_⟩
            intro hfJ
            have h := hJsub hfJ
            rw [hmemC' f] at h
            exact h.2.2 rfl
          obtain ⟨x, hxJ, y, hyCJ, hxy⟩ := hconn J hJsubC hJne ⟨f, hfCJ⟩
          have hyC : y ∈ C := (Finset.mem_sdiff.mp hyCJ).1
          have hyJ : y ∉ J := (Finset.mem_sdiff.mp hyCJ).2
          have hxC' : x ∈ C' := hJsub hxJ
          have hxC : x ∈ C := hC'sub hxC'
          have hxne : x ≠ e ∧ x ≠ f := by
            rw [hmemC' x] at hxC'
            exact ⟨hxC'.2.1, hxC'.2.2⟩
          by_cases hyC' : y ∈ C'
          · exact hnoJ x hxJ y (Finset.mem_sdiff.mpr ⟨hyC', hyJ⟩) hxy
          · have hy_ef : y = e ∨ y = f := by
              by_contra h
              push_neg at h
              exact hyC' (by rw [hmemC' y]; exact ⟨hyC, h.1, h.2⟩)
            rcases hy_ef with hye | hyf
            · rw [hye] at hxy
              exact hxne.2 (hN_e x hxC hxne.1 hxy)
            · rw [hyf] at hxy
              have hx_b : Side b x = Side b f := by
                rcases side_cases_of_adj (b := b) hxy with h | h
                · exact h
                · exact absurd (huniq x hxC hxne.1 (h.trans hfs)) hxne.2
              have hx_uniq : ∀ k ∈ C', Adj k f → k = x := by
                intro k hk hkf
                rw [hmemC' k] at hk
                rcases side_cases_of_adj (b := b) hkf with h | h
                · exact share_unique hA hB hC hfC hk.1 hxC hk.2.2 hxne.2 h hx_b
                · exact absurd (huniq k hk.1 hk.2.1 (h.trans hfs)) hk.2.2
              have hCKne : (C \ (C' \ J)).Nonempty := by
                refine ⟨x, Finset.mem_sdiff.mpr ⟨hxC, ?_⟩⟩
                intro hx'
                exact (Finset.mem_sdiff.mp hx').2 hxJ
              obtain ⟨k, hkK, y2, hy2, hk2⟩ :=
                hconn (C' \ J) (Finset.sdiff_subset.trans hC'sub) hKne hCKne
              have hkC' : k ∈ C' := (Finset.mem_sdiff.mp hkK).1
              have hkC : k ∈ C := hC'sub hkC'
              have hkmerase := (hmemC' k).mp hkC'
              have hy2C : y2 ∈ C := (Finset.mem_sdiff.mp hy2).1
              by_cases hy2J : y2 ∈ J
              · exact hnoJ y2 hy2J k hkK (adj_symm hk2)
              · have hy2C' : y2 ∉ C' := by
                  intro h
                  exact (Finset.mem_sdiff.mp hy2).2 (Finset.mem_sdiff.mpr ⟨h, hy2J⟩)
                have hy2ef : y2 = e ∨ y2 = f := by
                  by_contra h
                  push_neg at h
                  exact hy2C' (by rw [hmemC' y2]; exact ⟨hy2C, h.1, h.2⟩)
                rcases hy2ef with h2e | h2f
                · rw [h2e] at hk2
                  exact hkmerase.2.2 (hN_e k hkC hkmerase.2.1 hk2)
                · rw [h2f] at hk2
                  have hkx : k = x := hx_uniq k hkC' hk2
                  exact (Finset.mem_sdiff.mp hkK).2 (hkx ▸ hxJ)
        have hproper : C' ⊂ C := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hC'sub, ?_⟩
          intro h
          rw [h] at hC'card
          omega
        have IH' : (C' ∩ B).card ≤ (C' ∩ A).card + 1 := IH C' hproper (hC'sub.trans hC) hC'conn
        have hef : e ≠ f := fun h => hfe h.symm
        have hadjef : Adj e f := adj_symm (adj_of_side hfs)
        have hmeme := mem_H_iff.mp (hC heC)
        have hpairB : ({e, f} ∩ B).card = 1 := by
          rcases opp_of_adj hA hB (hC heC) (hC hfC) hef hadjef with ⟨heA, hfB⟩ | ⟨heB, hfA⟩
          · have heBn : e ∉ B := by
              rcases hmeme with ⟨_, h⟩ | ⟨_, h⟩
              · exact h
              · exact absurd heA h
            have hset : ({e, f} : Finset (ℕ × ℕ)) ∩ B = {f} := by
              ext x
              simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hx⟩
                · exact absurd hx heBn
                · rfl
              · intro hx
                subst hx
                exact ⟨Or.inr rfl, hfB⟩
            rw [hset, Finset.card_singleton]
          · have hfBn : f ∉ B := by
              rcases mem_H_iff.mp (hC hfC) with ⟨_, h⟩ | ⟨_, h⟩
              · exact h
              · exact absurd hfA h
            have hset : ({e, f} : Finset (ℕ × ℕ)) ∩ B = {e} := by
              ext x
              simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hx⟩
                · rfl
                · exact absurd hx hfBn
              · intro hx
                subst hx
                exact ⟨Or.inl rfl, heB⟩
            rw [hset, Finset.card_singleton]
        have hpairA : ({e, f} ∩ A).card = 1 := by
          rcases opp_of_adj hA hB (hC heC) (hC hfC) hef hadjef with ⟨heA, hfB⟩ | ⟨heB, hfA⟩
          · have hfAn : f ∉ A := by
              rcases mem_H_iff.mp (hC hfC) with ⟨_, h⟩ | ⟨_, h⟩
              · exact absurd hfB h
              · exact h
            have hset : ({e, f} : Finset (ℕ × ℕ)) ∩ A = {e} := by
              ext x
              simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hx⟩
                · rfl
                · exact absurd hx hfAn
              · intro hx
                subst hx
                exact ⟨Or.inl rfl, heA⟩
            rw [hset, Finset.card_singleton]
          · have heAn : e ∉ A := by
              rcases hmeme with ⟨_, h⟩ | ⟨_, h⟩
              · exact absurd heB h
              · exact h
            have hset : ({e, f} : Finset (ℕ × ℕ)) ∩ A = {f} := by
              ext x
              simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hx⟩
                · exact absurd hx heAn
                · rfl
              · intro hx
                subst hx
                exact ⟨Or.inr rfl, hfA⟩
            rw [hset, Finset.card_singleton]
        have hCeq : C = C' ∪ {e, f} := by
          ext x
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx
            by_cases hxe : x = e
            · exact Or.inr (Or.inl hxe)
            · by_cases hxf : x = f
              · exact Or.inr (Or.inr hxf)
              · exact Or.inl ((hmemC' x).mpr ⟨hx, hxe, hxf⟩)
          · rintro (hx | rfl | rfl)
            · exact ((hmemC' x).mp hx).1
            · exact heC
            · exact hfC
        have hBcard : (C ∩ B).card = (C' ∩ B).card + 1 := by
          have h1 : C ∩ B = (C' ∩ B) ∪ ({e, f} ∩ B) := by
            rw [hCeq, Finset.union_inter_distrib_right]
          have hdisj : Disjoint (C' ∩ B) ({e, f} ∩ B) := by
            rw [Finset.disjoint_left]
            intro x hx hx2
            have hxC' := (Finset.mem_inter.mp hx).1
            have hx2' := (Finset.mem_inter.mp hx2).1
            rw [hmemC' x] at hxC'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx2'
            rcases hx2' with rfl | rfl
            · exact hxC'.2.1 rfl
            · exact hxC'.2.2 rfl
          rw [h1, Finset.card_union_of_disjoint hdisj, hpairB]
        have hAcard : (C ∩ A).card = (C' ∩ A).card + 1 := by
          have h1 : C ∩ A = (C' ∩ A) ∪ ({e, f} ∩ A) := by
            rw [hCeq, Finset.union_inter_distrib_right]
          have hdisj : Disjoint (C' ∩ A) ({e, f} ∩ A) := by
            rw [Finset.disjoint_left]
            intro x hx hx2
            have hxC' := (Finset.mem_inter.mp hx).1
            have hx2' := (Finset.mem_inter.mp hx2).1
            rw [hmemC' x] at hxC'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx2'
            rcases hx2' with rfl | rfl
            · exact hxC'.2.1 rfl
            · exact hxC'.2.2 rfl
          rw [h1, Finset.card_union_of_disjoint hdisj, hpairA]
        omega
      · push_neg at hleaf
        have hrow : ∀ e ∈ C, ∃ f ∈ C, f ≠ e ∧ f.1 = e.1 := by
          intro e he
          simpa using hleaf e he false
        set R : Finset ℕ := C.image (fun e : ℕ × ℕ => e.1) with hR
        have hfib : ∀ r ∈ R, (C.filter (fun e : ℕ × ℕ => e.1 = r)).card = 2 := by
          intro r hr
          obtain ⟨e0, he0C, rfl⟩ := Finset.mem_image.mp hr
          obtain ⟨f, hfC, hfe, hf1⟩ := hrow e0 he0C
          have hfe' : e0 ≠ f := fun h => hfe h.symm
          have he0Fr : e0 ∈ C.filter (fun e : ℕ × ℕ => e.1 = e0.1) := by
            simp [he0C]
          have hfFr : f ∈ C.filter (fun e : ℕ × ℕ => e.1 = e0.1) := by
            simp [hfC, hf1]
          have hsub : C.filter (fun e : ℕ × ℕ => e.1 = e0.1) ⊆ {e0, f} := by
            intro g hg
            simp only [Finset.mem_filter] at hg
            simp only [Finset.mem_insert, Finset.mem_singleton]
            by_cases hge : g = e0
            · exact Or.inl hge
            · have hgs : Side false g = Side false e0 := by simpa using hg.2
              have hfs : Side false f = Side false e0 := by simpa using hf1
              exact Or.inr (share_unique hA hB hC he0C hg.1 hfC hge hfe hgs hfs)
          have hEq : C.filter (fun e : ℕ × ℕ => e.1 = e0.1) = {e0, f} := by
            apply Finset.Subset.antisymm hsub
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · exact he0Fr
            · exact hfFr
          rw [hEq, Finset.card_pair_eq_two_iff]
          exact hfe'
        have hfibA : ∀ r ∈ R, ((C ∩ A).filter (fun e : ℕ × ℕ => e.1 = r)).card = 1 := by
          intro r hr
          obtain ⟨e0, he0C, rfl⟩ := Finset.mem_image.mp hr
          obtain ⟨f, hfC, hfe, hf1⟩ := hrow e0 he0C
          have he0f : e0 ≠ f := fun h => hfe h.symm
          have hfs : Side false f = Side false e0 := by simpa using hf1
          have hopp : (e0 ∈ A ∧ f ∈ B) ∨ (e0 ∈ B ∧ f ∈ A) :=
            opp_of_adj hA hB (hC he0C) (hC hfC) he0f (Or.inl hf1.symm)
          rcases hopp with ⟨he0A, hfB⟩ | ⟨he0B, hfA⟩
          · have hfnA : f ∉ A := by
              rcases mem_H_iff.mp (hC hfC) with ⟨_, h⟩ | ⟨_, h⟩
              · exact absurd hfB h
              · exact h
            have hset : (C ∩ A).filter (fun e : ℕ × ℕ => e.1 = e0.1) = {e0} := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_singleton]
              constructor
              · rintro ⟨⟨hxC, hxA⟩, hx1⟩
                by_contra hxe
                have hxs : Side false x = Side false e0 := by simpa using hx1
                have hxf : f = x := share_unique hA hB hC he0C hfC hxC hfe hxe hfs hxs
                exact hfnA (hxf ▸ hxA)
              · intro hx
                subst hx
                exact ⟨⟨he0C, he0A⟩, rfl⟩
            rw [hset, Finset.card_singleton]
          · have he0nA : e0 ∉ A := by
              rcases mem_H_iff.mp (hC he0C) with ⟨_, h⟩ | ⟨_, h⟩
              · exact absurd he0B h
              · exact h
            have hset : (C ∩ A).filter (fun e : ℕ × ℕ => e.1 = e0.1) = {f} := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_singleton]
              constructor
              · rintro ⟨⟨hxC, hxA⟩, hx1⟩
                by_contra hxf
                have hxne0 : x ≠ e0 := by
                  intro h; rw [h] at hxA; exact he0nA hxA
                have hxs : Side false x = Side false e0 := by simpa using hx1
                have hfx : f = x := share_unique hA hB hC he0C hfC hxC hfe hxne0 hfs hxs
                exact hxf hfx.symm
              · intro hx
                subst hx
                exact ⟨⟨hfC, hfA⟩, hf1⟩
            rw [hset, Finset.card_singleton]
        have hA_sum : (C ∩ A).card = R.card := by
          have h := Finset.card_eq_sum_card_fiberwise (f := fun e : ℕ × ℕ => e.1)
            (s := C ∩ A) (t := R)
            (fun x hx => Finset.mem_image.mpr ⟨x, (Finset.mem_inter.mp hx).1, rfl⟩)
          rw [h]
          calc ∑ b ∈ R, #((C ∩ A).filter fun a => a.1 = b) = ∑ _b ∈ R, 1 := by
                exact Finset.sum_congr rfl hfibA
            _ = R.card := by simp
        have hC_sum : C.card = 2 * R.card := by
          have h := Finset.card_eq_sum_card_fiberwise (f := fun e : ℕ × ℕ => e.1)
            (s := C) (t := R)
            (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩)
          rw [h]
          calc ∑ b ∈ R, #(C.filter fun a => a.1 = b) = ∑ _b ∈ R, 2 := by
                exact Finset.sum_congr rfl hfib
            _ = 2 * R.card := by
                rw [Finset.sum_const, smul_eq_mul]
                ring
        have hunion : (C ∩ A) ∪ (C ∩ B) = C := by
          ext x
          simp only [Finset.mem_union, Finset.mem_inter]
          constructor
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩)
            · exact hx
            · exact hx
          · intro hx
            rcases mem_H_iff.mp (hC hx) with ⟨hA', _⟩ | ⟨hB', _⟩
            · exact Or.inl ⟨hx, hA'⟩
            · exact Or.inr ⟨hx, hB'⟩
        have hdisjAB : Disjoint (C ∩ A) (C ∩ B) := by
          rw [Finset.disjoint_left]
          intro x hx hx2
          have hxC : x ∈ C := (Finset.mem_inter.mp hx).1
          have hxA : x ∈ A := (Finset.mem_inter.mp hx).2
          have hxB : x ∈ B := (Finset.mem_inter.mp hx2).2
          rcases mem_H_iff.mp (hC hxC) with ⟨_, h⟩ | ⟨_, h⟩
          · exact h hxB
          · exact h hxA
        have hcard := Finset.card_union_of_disjoint hdisjAB
        rw [hunion] at hcard
        omega

end Count

/-- `C` is closed inside `H` when no cell of `C` conflicts with a cell of `H \ C`. -/
def ClosedIn (H C : Finset (ℕ × ℕ)) : Prop :=
  ∀ e ∈ C, ∀ f ∈ H, Adj e f → f ∈ C

/-- Flipping a closed connected chunk of `X Δ Y` out of `X` keeps it good. -/
lemma flip_good {X Y C : Finset (ℕ × ℕ)} (hX : Good X) (hY : Good Y)
    (hC : C ⊆ (X \ Y) ∪ (Y \ X))
    (hclosed : ClosedIn ((X \ Y) ∪ (Y \ X)) C) :
    Good ((X \ C) ∪ (C \ X)) := by
  rw [good_iff]
  intro a ha b hb hadj
  rcases Finset.mem_union.mp ha with ha' | ha'
  · rcases Finset.mem_union.mp hb with hb' | hb'
    · exact good_iff.mp hX a (Finset.mem_sdiff.mp ha').1 b (Finset.mem_sdiff.mp hb').1 hadj
    · have haX : a ∈ X := (Finset.mem_sdiff.mp ha').1
      have haC : a ∉ C := (Finset.mem_sdiff.mp ha').2
      have hbC : b ∈ C := (Finset.mem_sdiff.mp hb').1
      have hbX : b ∉ X := (Finset.mem_sdiff.mp hb').2
      have hbY : b ∈ Y := by
        rcases mem_H_iff.mp (hC hbC) with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h hbX
        · exact h
      have haH : a ∈ (X \ Y) ∪ (Y \ X) := by
        by_cases haY : a ∈ Y
        · exfalso
          have h : a = b := good_iff.mp hY a haY b hbY hadj
          exact haC (h ▸ hbC)
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨haX, haY⟩))
      exact absurd (hclosed b hbC a haH (adj_symm hadj)) haC
  · rcases Finset.mem_union.mp hb with hb' | hb'
    · have haC : a ∈ C := (Finset.mem_sdiff.mp ha').1
      have haX : a ∉ X := (Finset.mem_sdiff.mp ha').2
      have hbX : b ∈ X := (Finset.mem_sdiff.mp hb').1
      have hbC : b ∉ C := (Finset.mem_sdiff.mp hb').2
      have haY : a ∈ Y := by
        rcases mem_H_iff.mp (hC haC) with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h haX
        · exact h
      have hbH : b ∈ (X \ Y) ∪ (Y \ X) := by
        by_cases hbY : b ∈ Y
        · exfalso
          have h : b = a := good_iff.mp hY b hbY a haY (adj_symm hadj)
          exact hbC (h ▸ haC)
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hbX, hbY⟩))
      exact absurd (hclosed a haC b hbH hadj) hbC
    · have haC : a ∈ C := (Finset.mem_sdiff.mp ha').1
      have hbC : b ∈ C := (Finset.mem_sdiff.mp hb').1
      have haY : a ∈ Y := by
        rcases mem_H_iff.mp (hC haC) with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h (Finset.mem_sdiff.mp ha').2
        · exact h
      have hbY : b ∈ Y := by
        rcases mem_H_iff.mp (hC hbC) with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h (Finset.mem_sdiff.mp hb').2
        · exact h
      exact good_iff.mp hY a haY b hbY hadj

/-- Inside `A Δ B`, some closed connected chunk has surplus one for `B`. -/
lemma exists_cutconn {A B : Finset (ℕ × ℕ)} (hA : Good A) (hB : Good B) :
    ∀ S : Finset (ℕ × ℕ), S ⊆ (A \ B) ∪ (B \ A) → ClosedIn ((A \ B) ∪ (B \ A)) S →
      (S ∩ B).card ≥ (S ∩ A).card + 1 →
      ∃ C : Finset (ℕ × ℕ), C ⊆ S ∧ CutConn C ∧ ClosedIn ((A \ B) ∪ (B \ A)) C ∧
        (C ∩ B).card = (C ∩ A).card + 1 := by
  intro S
  induction S using Finset.strongInduction with
  | H S IH =>
    intro hS hclosed hδ
    by_cases hconn : CutConn S
    · refine ⟨S, Finset.Subset.refl S, hconn, hclosed, ?_⟩
      have hle := count_le hA hB S hS hconn
      omega
    · unfold CutConn at hconn
      push_neg at hconn
      obtain ⟨J, hJsub, hJne, hKne, hnoJ⟩ := hconn
      have hclosedJ : ClosedIn ((A \ B) ∪ (B \ A)) J := by
        intro e he f hf hadj
        by_cases hfS : f ∈ S
        · by_cases hfJ : f ∈ J
          · exact hfJ
          · exact absurd hadj (hnoJ e he f (Finset.mem_sdiff.mpr ⟨hfS, hfJ⟩))
        · exact absurd (hclosed e (hJsub he) f hf hadj) hfS
      have hclosedK : ClosedIn ((A \ B) ∪ (B \ A)) (S \ J) := by
        intro e he f hf hadj
        have heS : e ∈ S := (Finset.mem_sdiff.mp he).1
        have heJ : e ∉ J := (Finset.mem_sdiff.mp he).2
        by_cases hfS : f ∈ S
        · by_cases hfJ : f ∈ J
          · exact absurd (adj_symm hadj) (hnoJ f hfJ e (Finset.mem_sdiff.mpr ⟨heS, heJ⟩))
          · exact Finset.mem_sdiff.mpr ⟨hfS, hfJ⟩
        · exact absurd (hclosed e heS f hf hadj) hfS
      have hBadd : (S ∩ B).card = (J ∩ B).card + ((S \ J) ∩ B).card := by
        have hunion : S ∩ B = (J ∩ B) ∪ ((S \ J) ∩ B) := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
          tauto
        have hdisj : Disjoint (J ∩ B) ((S \ J) ∩ B) := by
          rw [Finset.disjoint_left]
          intro x hx hx2
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).1).2
            (Finset.mem_inter.mp hx).1
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hAadd : (S ∩ A).card = (J ∩ A).card + ((S \ J) ∩ A).card := by
        have hunion : S ∩ A = (J ∩ A) ∪ ((S \ J) ∩ A) := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
          tauto
        have hdisj : Disjoint (J ∩ A) ((S \ J) ∩ A) := by
          rw [Finset.disjoint_left]
          intro x hx hx2
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).1).2
            (Finset.mem_inter.mp hx).1
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hcase : (J ∩ B).card ≥ (J ∩ A).card + 1 ∨
          ((S \ J) ∩ B).card ≥ ((S \ J) ∩ A).card + 1 := by omega
      rcases hcase with hcase | hcase
      · have hproper : J ⊂ S := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hJsub, ?_⟩
          intro hJS
          obtain ⟨x, hx⟩ := hKne
          have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
          have hxJ : x ∈ J := by rw [hJS]; exact hxS
          exact (Finset.mem_sdiff.mp hx).2 hxJ
        obtain ⟨C, hCS, hCconn, hCclosed, hCeq⟩ :=
          IH J hproper (hJsub.trans hS) hclosedJ hcase
        exact ⟨C, hCS.trans hJsub, hCconn, hCclosed, hCeq⟩
      · have hproper : S \ J ⊂ S := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.sdiff_subset, ?_⟩
          intro hKS
          obtain ⟨x, hx⟩ := hJne
          have hxS : x ∈ S := hJsub hx
          have hx' : x ∈ S \ J := by rw [hKS]; exact hxS
          exact (Finset.mem_sdiff.mp hx').2 hx
        obtain ⟨C, hCS, hCconn, hCclosed, hCeq⟩ :=
          IH (S \ J) hproper (Finset.sdiff_subset.trans hS) hclosedK hcase
        exact ⟨C, hCS.trans Finset.sdiff_subset, hCconn, hCclosed, hCeq⟩

end Hpz79v

open Hpz79v

theorem Conjectures.Goldbach.Hpz79vAugment : (by
  classical
  exact
    ∀ (P Q : Finset ℕ) (E : Finset (ℕ × ℕ)), E ⊆ P ×ˢ Q →
      let good := fun S : Finset (ℕ × ℕ) =>
        Set.InjOn Prod.fst (↑S : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (↑S : Set (ℕ × ℕ))
      ∀ (w : ℕ × ℕ → ℤ) (k : ℕ),
      let F := fun j : ℕ => {S : Finset (ℕ × ℕ) | S ⊆ E ∧ good S ∧ S.card = j}
      let W := fun S : Finset (ℕ × ℕ) => ∑ e ∈ S, w e
      ∀ A ∈ F k, (∀ S ∈ F k, W S ≤ W A) → (F (k+1)).Nonempty →
      ∃ B ∈ F (k+1), (∀ S ∈ F (k+1), W S ≤ W B) ∧
        let H := (A \ B) ∪ (B \ A)
        ∀ J ⊆ H, J.Nonempty → (H \ J).Nonempty →
          ∃ e ∈ J, ∃ f ∈ H \ J, e.1 = f.1 ∨ e.2 = f.2) := by
  classical
  intro P Q E hE good w k F W A hA hAopt hne
  have hAmem : A ⊆ E ∧ Good A ∧ A.card = k := by
    simpa only [F, Set.mem_setOf_eq, good, Good] using hA
  obtain ⟨hAE, hAgood, hAcard⟩ := hAmem
  have hcandne : (E.powerset.filter (fun S : Finset (ℕ × ℕ) =>
      Good S ∧ S.card = k + 1)).Nonempty := by
    obtain ⟨S0, hS0⟩ := hne
    simp only [F, Set.mem_setOf_eq, good] at hS0
    exact ⟨S0, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS0.1, ⟨hS0.2.1, hS0.2.2⟩⟩⟩
  obtain ⟨B, hBmem, hBmax⟩ :=
    Finset.exists_max_image
      (E.powerset.filter (fun S : Finset (ℕ × ℕ) => Good S ∧ S.card = k + 1))
      (fun S : Finset (ℕ × ℕ) => W S) hcandne
  obtain ⟨hBpow, hBgood, hBcard⟩ := Finset.mem_filter.mp hBmem
  have hBE : B ⊆ E := Finset.mem_powerset.mp hBpow
  have hBopt : ∀ S ∈ F (k + 1), W S ≤ W B := by
    intro S hS
    simp only [F, Set.mem_setOf_eq, good] at hS
    exact hBmax S (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS.1, ⟨hS.2.1, hS.2.2⟩⟩)
  set H : Finset (ℕ × ℕ) := (A \ B) ∪ (B \ A) with hH
  have hHB : H ∩ B = B \ A := by
    ext x
    rw [hH]
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hHA : H ∩ A = A \ B := by
    ext x
    rw [hH]
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hdeltaH : (H ∩ B).card = (H ∩ A).card + 1 := by
    rw [hHB, hHA]
    have h1 : (B \ A).card = B.card - (A ∩ B).card := Finset.card_sdiff
    have h2 : (A \ B).card = A.card - (A ∩ B).card := by
      rw [Finset.card_sdiff, Finset.inter_comm B A]
    have hm : (A ∩ B).card ≤ k := by
      have h := Finset.card_le_card (Finset.inter_subset_left : A ∩ B ⊆ A)
      omega
    omega
  have hHsub : H ⊆ (A \ B) ∪ (B \ A) := by
    rw [hH]
  have hHclosed : ClosedIn ((A \ B) ∪ (B \ A)) H := by
    intro e he f hf hadj
    rw [hH] at he ⊢
    exact hf
  obtain ⟨C, hCH, hCconn, hCclosed, hCeq⟩ :=
    exists_cutconn hAgood hBgood H hHsub hHclosed (le_of_eq hdeltaH.symm)
  have hCH' : C ⊆ (A \ B) ∪ (B \ A) := by
    rw [← hH]
    exact hCH
  set Bs : Finset (ℕ × ℕ) := (A \ C) ∪ (C \ A) with hBs
  have hCAeq : C \ A = C ∩ B := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · intro hx
      exact ⟨hx.1, by
        rcases mem_H_iff.mp (hCH' hx.1) with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h hx.2
        · exact h⟩
    · intro hx
      exact ⟨hx.1, by
        rcases mem_H_iff.mp (hCH' hx.1) with ⟨_, h⟩ | ⟨_, h⟩
        · exact absurd hx.2 h
        · exact h⟩
  have hCBeq : C \ B = C ∩ A := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · intro hx
      exact ⟨hx.1, by
        rcases mem_H_iff.mp (hCH' hx.1) with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact absurd h hx.2⟩
    · intro hx
      exact ⟨hx.1, by
        rcases mem_H_iff.mp (hCH' hx.1) with ⟨_, h⟩ | ⟨_, h⟩
        · exact h
        · exact absurd hx.2 h⟩
  have hBsE : Bs ⊆ E := by
    intro x hx
    rw [hBs] at hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hAE (Finset.mem_sdiff.mp h).1
    · have hxH : x ∈ H := hCH (Finset.mem_sdiff.mp h).1
      rw [hH] at hxH
      rcases mem_H_iff.mp hxH with ⟨hA, _⟩ | ⟨hB, _⟩
      · exact absurd hA (Finset.mem_sdiff.mp h).2
      · exact hBE hB
  have hBsgood : Good Bs := by
    have h := flip_good hAgood hBgood hCH' hCclosed
    rw [hBs]
    exact h
  have hBs_card : Bs.card = k + 1 := by
    rw [hBs]
    have hdisj : Disjoint (A \ C) (C \ A) := by
      rw [Finset.disjoint_left]
      intro x hx hx2
      exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx).1
    rw [Finset.card_union_of_disjoint hdisj, hCAeq]
    have h1 : (A \ C).card = A.card - (C ∩ A).card := Finset.card_sdiff
    have h3 : (C ∩ A).card ≤ k := by
      have h := Finset.card_le_card (Finset.inter_subset_right : C ∩ A ⊆ A)
      omega
    omega
  have hBs_mem : Bs ∈ F (k + 1) := by
    simp only [F, Set.mem_setOf_eq, good]
    exact ⟨hBsE, hBsgood, hBs_card⟩
  have hWle1 : W Bs ≤ W B := hBopt Bs hBs_mem
  -- the other flip
  have hCHsym : C ⊆ (B \ A) ∪ (A \ B) := by
    intro x hx
    rcases Finset.mem_union.mp (hCH' hx) with h | h
    · exact Finset.mem_union.mpr (Or.inr h)
    · exact Finset.mem_union.mpr (Or.inl h)
  have hclsym : ClosedIn ((B \ A) ∪ (A \ B)) C := by
    intro e he f hf hadj
    have hf' : f ∈ (A \ B) ∪ (B \ A) := by
      rcases Finset.mem_union.mp hf with h | h
      · exact Finset.mem_union.mpr (Or.inr h)
      · exact Finset.mem_union.mpr (Or.inl h)
    exact hCclosed e he f hf' hadj
  have hBfgood : Good ((B \ C) ∪ (C \ B)) := flip_good hBgood hAgood hCHsym hclsym
  have hBfE : ((B \ C) ∪ (C \ B)) ⊆ E := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hBE (Finset.mem_sdiff.mp h).1
    · have hxH : x ∈ H := hCH (Finset.mem_sdiff.mp h).1
      rw [hH] at hxH
      rcases mem_H_iff.mp hxH with ⟨hA, _⟩ | ⟨hB, _⟩
      · exact hAE hA
      · exact hBE hB
  have hBfcard : ((B \ C) ∪ (C \ B)).card = k := by
    have hdisj : Disjoint (B \ C) (C \ B) := by
      rw [Finset.disjoint_left]
      intro x hx hx2
      exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx).1
    rw [Finset.card_union_of_disjoint hdisj, hCBeq]
    have h1 : (B \ C).card = B.card - (C ∩ B).card := Finset.card_sdiff
    have h3 : (C ∩ B).card ≤ k + 1 := by
      have h := Finset.card_le_card (Finset.inter_subset_right : C ∩ B ⊆ B)
      omega
    omega
  have hBf_mem : ((B \ C) ∪ (C \ B)) ∈ F k := by
    simp only [F, Set.mem_setOf_eq, good]
    exact ⟨hBfE, hBfgood, hBfcard⟩
  have hWle2 : W ((B \ C) ∪ (C \ B)) ≤ W A := hAopt _ hBf_mem
  have he1 : W Bs + (∑ e ∈ C ∩ A, w e) = W A + (∑ e ∈ C ∩ B, w e) := by
    rw [hBs]
    simp only [W]
    have hdisj : Disjoint (A \ C) (C \ A) := by
      rw [Finset.disjoint_left]
      intro x hx hx2
      exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx).1
    rw [Finset.sum_union hdisj, hCAeq]
    have hACeq : A \ C = A \ (A ∩ C) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hs1 := Finset.sum_sdiff (s₁ := A ∩ C) (s₂ := A) (f := w)
      (Finset.inter_subset_left : A ∩ C ⊆ A)
    rw [← hACeq] at hs1
    rw [← hs1]
    have h2 : ∑ x ∈ C ∩ A, w x = ∑ x ∈ A ∩ C, w x := by rw [Finset.inter_comm]
    rw [h2]
    ring
  have he2 : W ((B \ C) ∪ (C \ B)) + (∑ e ∈ C ∩ B, w e) = W B + (∑ e ∈ C ∩ A, w e) := by
    simp only [W]
    have hdisj : Disjoint (B \ C) (C \ B) := by
      rw [Finset.disjoint_left]
      intro x hx hx2
      exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx).1
    rw [Finset.sum_union hdisj, hCBeq]
    have hBCeq : B \ C = B \ (B ∩ C) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hs1 := Finset.sum_sdiff (s₁ := B ∩ C) (s₂ := B) (f := w)
      (Finset.inter_subset_left : B ∩ C ⊆ B)
    rw [← hBCeq] at hs1
    rw [← hs1]
    have h2 : ∑ x ∈ C ∩ B, w x = ∑ x ∈ B ∩ C, w x := by rw [Finset.inter_comm]
    rw [h2]
    ring
  have hWBs_eq : W Bs = W B := by omega
  refine ⟨Bs, hBs_mem, ?_, ?_⟩
  · intro S hS
    rw [hWBs_eq]
    exact hBopt S hS
  · show CutConn ((A \ Bs) ∪ (Bs \ A))
    have hHBs : (A \ Bs) ∪ (Bs \ A) = C := by
      rw [hBs]
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    rw [hHBs]
    exact hCconn

