import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Relay

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP

theorem moves_pos {t : ℕ} {v : Word} (ht : 0 < t) (hv : 0 < v.length) :
    0 < (moves t v).length := by
  cases v with
  | nil => contradiction
  | cons b v =>
    rw [moves_cons, List.length_append]
    cases b with
    | false => change 0 < 1+_; omega
    | true => change 0 < (white t).length+_; rw [white_length]; omega

structure Ready (B : Board) (i j : ℕ) (c x : Word) : Prop where
  big : packSize < c.length
  sync : agreeClock B.D i (i+c.length) j
  band : ∃ p, Band B.t true i p c x (pending B.D i)

namespace Relay
variable {B : Board} {L : Loom} {i j : ℕ} {a b x w : Word} {l : List ℕ}

theorem step (H : Relay B L) (hc : Chunk B.D i a l) (hn : l ≠ [L.target])
    (hs : Ready B i j (a++b) x) :
    ∃ c y, Chain B.D (i+(a++b).length) c (sendLabels L j l) ∧
      Ready B (i+a.length) (clock L j l) (b++c) y ∧
      (B.sheet.Can (B.phase (i+a.length)) y → B.sheet.Can (B.phase i) x) ∧
      ∀ w, B.sheet.Sol (B.phase i) x w → ∃ w', w'.length < w.length ∧
        B.sheet.Sol (B.phase (i+a.length)) y w' := by
  obtain ⟨c,hc'⟩ := H true hc hs.sync (fun _ => hn)
  obtain ⟨p,hband⟩ := hs.band
  obtain ⟨u,v,r,rfl,ha,hb⟩ := hband.split
  have ha' := hc.bounds
  have hbig := hs.big
  rw [List.length_append] at hbig
  have hs' := hc'.sync
  have hnew := hc'.band
  rw [List.length_append, ← Nat.add_assoc i] at hs' hnew
  refine ⟨c, v ++ B.emit i a, hc'.chain, ⟨?_, ?_, r, hb.append hnew⟩, ?_, ?_⟩
  · have := hc'.grow
    rw [List.length_append]; omega
  · rw [List.length_append, ← Nat.add_assoc]; exact hs'
  · intro h
    exact h.prepend (B.trace ha.form) (ha.read (S:=B.sheet))
  · intro w hw
    have hg : r = true → Marks B.t v := by
      intro er
      subst r
      exact hb.start (by intro e; rw [e, List.length_nil] at hbig; omega)
    obtain ⟨z,rfl,hz⟩ := B.forced ha hg hw
    have := moves_pos B.tpos ha'.1
    exact ⟨z, by rw [List.length_append]; omega, hz⟩

theorem sound (H : Relay B L) (hc : Chain B.D i a l) (hs : Ready B i j a x)
    (hw : B.sheet.Sol (B.phase i) x w) : L.Reaches j l := by
  generalize he : w.length = n
  induction n using Nat.strong_induction_on generalizing i j a x w l with
  | ind n ih =>
    obtain ⟨v,u,y,z,rfl,rfl,hv,hu⟩ := hc.pop (lt_of_le_of_lt (Nat.zero_le _) hs.big)
    by_cases hn : y = [L.target]
    · subst y; exact ⟨0,.now⟩
    obtain ⟨c,t,hc',ht,_,hg⟩ := H.step hv hn hs
    obtain ⟨w',hshort,hw'⟩ := hg w hw
    rw [List.length_append, ← Nat.add_assoc] at hc'
    have hh := ih _ (by omega : w'.length < n) (hu.append hc') ht hw' rfl
    cases hv with
    | blank | dummy => simpa [sendLabels,clock] using hh
    | packet h =>
      obtain ⟨m,hm⟩ := hh
      exact ⟨m+1, .next (fun e => hn (congrArg (fun k => [k]) e)) hm⟩

theorem complete (H : Relay B L) (hc : Chain B.D i a l) (hs : Ready B i j a x)
    (hh : L.Reaches j l) : B.sheet.Can (B.phase i) x := by
  obtain ⟨n,hn⟩ := hh
  induction n using Nat.strong_induction_on generalizing i j a x l with
  | ind n ih =>
    suffices aux : ∀ (m : ℕ) (i j : ℕ) (a b x : Word) (l : List ℕ), a.length = m →
        Chain B.D i a l → Chain B.D (i+a.length) b [] →
        Ready B i j (a++b) x → L.Hit j l n → B.sheet.Can (B.phase i) x by
      exact aux a.length i j a [] x l rfl hc (.nil _) (by simpa using hs) hn
    intro m
    induction m using Nat.strong_induction_on with
    | ind m smaller =>
      intro i j a b x l he h₁ h₂ hr hh
      have ha : 0 < a.length := by
        by_contra h
        have hp : a = [] := List.length_eq_zero_iff.mp (by omega)
        subst a
        have nil_labels : l = [] := by
          generalize eq : ([] : Word) = a at h₁
          cases h₁ with
          | nil => rfl
          | cons h _ =>
            have hl := h.bounds
            have hlen := congrArg List.length eq
            rw [List.length_nil, List.length_append] at hlen
            omega
        subst l; cases hh
      obtain ⟨u,v,y,z,rfl,rfl,hu,hv⟩ := h₁.pop ha
      rw [List.length_append, ← Nat.add_assoc] at h₂
      rw [List.append_assoc] at hr
      by_cases h : y = [L.target]
      · subst y
        obtain ⟨_,hband⟩ := hr.band
        exact H.finish hu (hv.append h₂) hr.sync hband
      obtain ⟨c,t,hc',ht,hprev,_⟩ := H.step hu h hr
      apply hprev
      rw [List.length_append, List.length_append, ← Nat.add_assoc i, ← Nat.add_assoc] at hc'
      have hsmall := hu.bounds
      rw [List.length_append] at he
      have silent (hy : y = []) : B.sheet.Can (B.phase (i+u.length)) t := by
        subst y
        rw [List.append_assoc] at ht
        exact smaller v.length (by omega) _ j v (b++c) t z rfl hv (h₂.join hc') ht hh
      cases hu with
      | blank | dummy => exact silent rfl
      | packet hp =>
        have hg := (hv.append h₂)
        rw [List.append_nil] at hg
        rw [Nat.add_assoc _ v.length b.length, ← List.length_append] at hc'
        have hn' := hg.append hc'
        cases hh with
        | now => exact False.elim (h rfl)
        | next _ hh' => exact ih _ (Nat.lt_succ_self _) hn' ht hh'

theorem equiv (H : Relay B L) (hc : Chain B.D i a l) (hs : Ready B i j a x) :
    B.sheet.Can (B.phase i) x ↔ L.Reaches j l := by
  exact ⟨fun ⟨_,h⟩ => H.sound hc hs h, H.complete hc hs⟩

end Relay
end ThreePCP
