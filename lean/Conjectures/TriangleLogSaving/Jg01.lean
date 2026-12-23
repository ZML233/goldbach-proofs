import Mathlib
import Conjectures.TriangleLogSaving.Jg01.FreezeFamily
import Conjectures.TriangleLogSaving.Jg01.RankFamily
import Conjectures.TriangleLogSaving.Jg01.Four

/-! Explicit finite certificates for JG01. The mod-35 seed design is due to
carl-joseph-lee (JE01); the 179-cut family is due to alkaid910 (JZ02), following
Buyi, §§7.2–7.3 and 12.3, as identified in the frozen statement. -/

theorem Conjectures.TriangleLogSaving.Jg01 : (open scoped Classical in
let seeds : ℕ → Finset (ℕ × ℕ) := fun i =>
  if i = 0 then {(0,0),(29,1),(34,2)} else
  if i = 1 then {(29,1),(21,3),(2,4)} else
  if i = 2 then {(34,2),(21,4),(12,3)} else
  if i = 3 then {(0,4),(15,4),(2,3)} else {(0,4),(8,3),(23,3)}
let D := Finset.range 175 \ {105,109,115,129}
let row := fun r : ℕ => D.filter fun x =>
  ∃ e ∈ seeds (x / 35), (e.1 + x % 35) % 35 = r % 35 ∧ (r / 35 = 0 ∨ e.2 = r / 35)
let H := (Finset.range 175).image row
let bad := fun S : Finset ℕ => H.filter fun U => Odd (U ∩ S).card
let fixed := fun S : Finset ℕ => H \ bad S
let baseS := D.filter fun x => ((38893435900344661700296186410259609322176873792547392 : ℕ) / 2^x) % 2 = 1
let ext : Finset ℕ := {4096, 524288, 4294967296, 69793218562, 140737488359488, 1125899906875904, 4835703278458516698830848, 618970019642690137450348544, 5070602400912917605993255272448, 46768096996079373520513934277965453341107370860544, 375617700476769005723571694573284762627786177266566}
let G := fixed baseS ∪ ext.image fun a => D.filter fun x => (a / 2^x) % 2 = 1
let rankIs := fun (D : Finset ℕ) (K : Finset (Finset ℕ)) (n : ℕ) =>
  let A : Matrix (↥K) (↥D) ℝ := fun U x => if x.val ∈ U.val then -1 else 1
  A.rank = n
rankIs D G 168 ∧
  (G.filter fun E => rankIs D (G.erase E) 167).card = 100 ∧
  (G.filter fun E => rankIs D (G.erase E) 168).card = 79 ∧
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, ∀ w ∈ D, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
    let K := G.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (z ∈ U ↔ w ∈ U)
    (K.card < 2 ↔ ({x,y} : Finset ℕ) = {110,145} ∧ ({z,w} : Finset ℕ) = {13,160}) ∧
    (K.card < 2 → K = {{56,100,110,159,174}})) := by
  classical
  intro seeds D row H bad fixed baseS ext G rankIs
  have hbase : baseS = Conjectures.TriangleLogSaving.Jg01Data.decode Conjectures.TriangleLogSaving.Jg01Data.sMask :=
    Conjectures.TriangleLogSaving.Jg01Data.divDecode _
  have eG : G=Conjectures.TriangleLogSaving.Jg01Data.G := by
    change fixed baseS ∪ ext.image (fun a => D.filter fun x => (a/2^x) % 2=1)=_
    rw [hbase]
    change (H \ H.filter (fun U=>Odd (U ∩ Conjectures.TriangleLogSaving.Jg01Data.decode _).card)) ∪
      Conjectures.TriangleLogSaving.Jg01Data.extMasks.image (fun a=>Conjectures.TriangleLogSaving.Jg01Data.D.filter fun x=>(a/2^x) % 2=1) = _
    simp_rw [Conjectures.TriangleLogSaving.Jg01Data.divDecode]
    exact Conjectures.TriangleLogSaving.Jg01Data.frozenFamily_eq
  rw [eG]
  exact ⟨Conjectures.TriangleLogSaving.Jg01Data.rank_G,
    Conjectures.TriangleLogSaving.Jg01Data.count_rank167,
    Conjectures.TriangleLogSaving.Jg01Data.count_rank168,
    Conjectures.TriangleLogSaving.Jg01Four.four_point⟩
