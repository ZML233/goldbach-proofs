import Mathlib
import Conjectures.TriangleLogSaving.Jz10.Tests
import Conjectures.TriangleLogSaving.Jz10.Recovery

theorem Conjectures.TriangleLogSaving.Jz10 : (open scoped Classical in
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let test3 := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)).card
let noFour := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ¬ ∃ W ∈ H.powerset, W.card = 4 ∧ ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧
    ∀ U ∈ W, 2 * (∑ x ∈ U, m x) = ∑ x ∈ D, m x
let full := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ d : ℕ → ℝ, (∀ U ∈ H,
    (∑ x ∈ D, if x ∈ U then -d x else d x) = 0) → ∀ x ∈ D, d x = 0
let seeds : ℕ → Finset (ℕ × ℕ) := fun i =>
  if i = 0 then {(0,0),(29,1),(34,2)} else
  if i = 1 then {(29,1),(21,3),(2,4)} else
  if i = 2 then {(34,2),(21,4),(12,3)} else
  if i = 3 then {(0,4),(15,4),(2,3)} else {(0,4),(8,3),(23,3)}
let D := Finset.range 175 \ {105,107,117,158}
let row := fun r : ℕ => D.filter fun x =>
  ∃ e ∈ seeds (x / 35), (e.1 + x % 35) % 35 = r % 35 ∧ (r / 35 = 0 ∨ e.2 = r / 35)
let test4 := fun (H : Finset (Finset ℕ)) =>
  ∀ W ∈ D.powerset, W.card = 4 → ∀ E ∈ H,
    3 ≤ (W.filter fun x => ∃ U ∈ H.erase E,
      W ∩ U = {x} ∨ W \ U = {x}).card
let rank3 := fun H : Finset (Finset ℕ) =>
  ∀ F ∈ H.powersetCard 3, full D (H \ F)
let H := (Finset.range 175).image row
H.card = 175 ∧ test3 D H ∧ test4 H ∧ noFour D H ∧ rank3 H ∧
  ∀ e ∈ Finset.range 175,
    ((∃ w v : ℕ → ℝ, (∀ x ∈ D, 0 < w x ∧ 0 < v x) ∧
       (∃ x ∈ D, w x ≠ v x) ∧
       ∀ U ∈ H.erase (row e), sq D U w = sq D U v) ↔ (e = 77 ∨ e = 174))) := by
  classical
  intro sq test3 noFour full seeds D row test4 rank3 H
  have seed_eq : seeds = Puncture.pattern := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | _+4 => rfl
  have row_eq : row = TwoHoles.row := by
    funext r
    ext x
    have aux (p : ℕ → Prop) (dec : DecidablePred p) (h : ∀ t, p t ↔ Puncture.hit t r) :
        x ∈ @Finset.filter ℕ p dec D ↔ x ∈ Puncture.R r ∩ D := by
      letI : DecidablePred p := dec
      rw [Finset.mem_filter,Finset.mem_inter,Puncture.mem,h]
      exact ⟨fun a => ⟨⟨TwoHoles.subD a.1,a.2⟩,a.1⟩,fun a => ⟨a.2,a.1.2⟩⟩
    exact aux (fun t => ∃ e ∈ seeds (t / 35),
      (e.1 + t % 35) % 35 = r % 35 ∧ (r / 35 = 0 ∨ e.2 = r / 35))
      (fun _ => Classical.propDecidable _) (fun _ => by rw [seed_eq]; rfl)
  dsimp only [H]
  rw [row_eq]
  exact ⟨TwoHoles.hcard,TwoHoles.triples,TwoHoles.fours,TwoHoles.forbidden,
    TwoHoles.rank3,TwoHoles.exactly⟩
