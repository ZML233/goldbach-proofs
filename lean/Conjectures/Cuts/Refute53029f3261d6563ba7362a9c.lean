import Mathlib
import Conjectures.Cuts.Refute53029f3261d6563ba7362a9c.Bridge
import Conjectures.Cuts.Refute53029f3261d6563ba7362a9c.Middle

theorem Conjectures.Cuts.Refute53029f3261d6563ba7362a9c : ¬ (open scoped Classical in
let test3 := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)).card
let full := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ d : ℕ → ℝ, (∀ U ∈ H,
    (∑ x ∈ D, if x ∈ U then -d x else d x) = 0) → ∀ x ∈ D, d x = 0
let D := Finset.range 171
let S := Finset.Ico 84 164
let G := Finset.range 28
let codes := (Finset.range 196).filter fun r => r < 168 ∨ r % 4 = 0
let perm := fun f : ℕ → ℕ => G.image f = G
∃ a b c d e : ℕ → ℕ, perm a ∧ perm b ∧ perm c ∧ perm d ∧ perm e ∧
  (∀ t ∈ G, a t % 7 = (t+1) % 7 ∧ b t % 7 = (t+6) % 7 ∧ c t % 7 = t % 7 ∧
    c t ≠ t ∧ d t % 7 = (t+2) % 7 ∧ e t % 7 = (t+5) % 7) ∧
  ∃ tags : ℕ → Finset (ℕ × ℕ),
  (∀ t ∈ G, tags t = {(t,0),(a t,1),(b t,2)} ∧
    tags (28+t) = {(a t,1),(c t,3),(d t,4)} ∧
    tags (56+t) = {(b t,2),(c t,4),(e t,3)}) ∧
  (∀ x ∈ Finset.Ico 84 171, (tags x).card = 3 ∧
    (∀ u ∈ tags x, u.1 < 28 ∧ 3 ≤ u.2 ∧ u.2 ≤ 6 ∧ (u.2 = 6 → u.1 % 4 = 0)) ∧
    ∃ i ∈ Finset.range 7, (tags x).image (fun u => u.1 % 7) = {i,(i+1) % 7,(i+2) % 7}) ∧
  let row := fun r : ℕ => D.filter fun x =>
    ∃ u ∈ tags x, u.1 = r % 28 ∧ (r / 28 = 0 ∨ r / 28 = u.2)
  let H := codes.image row
  H.card = 175 ∧ ∅ ∉ H ∧ (∀ U ∈ H, Even (U ∩ S).card) ∧
  test3 D H ∧ ∀ E ∈ H, full D (H.erase E)) := by
  classical
  intro h
  obtain ⟨a,b,c,d,e,ha,hb,hc,hd,he,hres,T,hfirst,hlate,htest⟩ := h
  obtain ⟨s⟩ := TriadBound.fromTags a b c d e ha hb hc hd he hres T hfirst hlate
    ((Finset.range 196).filter fun r => r < 168 ∨ r % 4 = 0) htest.2.2.2.1
  exact s.impossible
