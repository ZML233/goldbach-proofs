import Conjectures.TriangleLogSaving.Jr13.G279Jr13GeometryAndDisjointDataPart20
import Conjectures.TriangleLogSaving.Jr13.G277Jr13Frozen
import Conjectures.TriangleLogSaving.Jr13.G285Jr13Eventual
import Conjectures.TriangleLogSaving.Jr13.G285Jr13TrustedRoots
import Conjectures.TriangleLogSaving.Jr13.G286Jr13LegacyBoxes
import Conjectures.TriangleLogSaving.Jr13.G286Jr13ChangedBoxDataPart22
import Conjectures.TriangleLogSaving.Jr13.G286Jr13HintedPairDataPart16

theorem Conjectures.TriangleLogSaving.Jr13 : open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let robust := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
let ok := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  H ⊆ D.powerset ∧ H.card = D.card + 4 ∧ robust D H
∃ N : ℕ, 8 ≤ N ∧ ∀ n : ℕ, N ≤ n → let D := Finset.range n
  ∀ S ∈ D.powersetCard 8, ∃ H, ok D H ∧ ∀ U ∈ H, Even (U ∩ S).card := by
  letI : JR13.TableGeometry := JR13.certifiedGeometry
  letI : JR13.DisjointCertificates :=
    JR13.certifiedDisjoint (JR13.certifiedBoxSound JR13.trustedLegacyBoxes) JR13.certifiedHintedPairs
  letI : JR13.PacketCertificates := JR13.certifiedPackets
  obtain ⟨N,h⟩ := JR13.eventual_recovery
  exact JR13.frozen_of_eventual N (fun L hk hv => JR13.robust_of_recovers (h L hk hv))
