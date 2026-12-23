import Conjectures.Goldbach.BsdClosureExportRadcomC03V2
import Conjectures.Bsd.ClosureExportRadcomC03ext
import Conjectures.Bsd.ClosureExportRadcomC03ext2
import Conjectures.Bsd.ClosureExportRadcomC03ext3
import Conjectures.Bsd.ClosureExportRadcomC03ext4
import Conjectures.Bsd.ClosureExportRadcomC03ext5a
import Conjectures.Bsd.ClosureExportRadcomC03ext5b1
import Conjectures.Bsd.ClosureExportRadcomC03ext5b2

/-
BSD desk C03 extension 5c export: Coh.Core (strict + metric + tilted tensor
compatibility + free shape on the generic category) and Coh.Here (places at
all rational places, weight one, extended, coprime) with Map.Here/Map.place.
Built over C03ext5b2 (TiltCompat, SheetFlag/TransportFlag) + C03ext5b1 (Flag
proof stack / FlagTheory instance) + C03ext5a (AR interface) + C03ext4 /
C03ext3 / C03ext2 / C03ext + C03V2 (which already exports Coh.Strict,
Coh.Metric, Sheet.FreeShape, Coh.Trimmed, Coh.Scaled, Place/Extended/Coprime,
Map.Places/SpecPlaces, RP, KB).
Carrier: source lemmas PacketGrid.depth_pos / PacketGrid.depth_mem
(C04/Fan/Grid.lean:30-35) inlined Mathlib-only (depth a n = a / (2^n)^2).
-/

noncomputable section

namespace Conjectures.Bsd.SeedC03.Coh
open Sheet
variable (W : Coh)

/-- The standard package: strict metric coherent arithmetic category,
tilted tensor compatibility, free shape on generic category. -/
class Core extends W.Strict, W.Metric, W.TiltCompat where
  free : W.G.FreeShape

instance coreFree (W : Coh) [W.Core] : W.G.FreeShape := Core.free

end Conjectures.Bsd.SeedC03.Coh

namespace Conjectures.Bsd.SeedC03.Coh

/-- Here systems: arithmetic systems viewed only through places
(all rational places, including infinity; weight one; extended; coprime). -/
class Here (W : Coh) extends W.Core where
  places : RP → W.Place
  weight (r) : (places r).weight = 1
  extended (r) : (places r).Extended
  coprime {r q} : r ≠ q → (places r).Coprime (places q)

variable (W : Coh) [W.Here]

/-- The place attached to a rational place. -/
abbrev place (r : RP) : W.Place := Here.places r

@[simp] lemma place_weight (r) : (W.place r).weight = 1 := Here.weight _
lemma extended (r) : (W.place r).Extended := Here.extended _
lemma coprime {r q} (h : r ≠ q) : (W.place r).Coprime (W.place q) := Here.coprime h

namespace Map
variable {W : Coh} {V : Coh} [W.Here] [V.Here]

/-- Place correspondence for a map of here systems. -/
class Here (F : W.Map V) : Prop where
  places (r) : F.SpecPlaces (W.place r) (V.place r)

lemma place (F : W.Map V) [F.Here] (r) : F.SpecPlaces (W.place r) (V.place r) :=
  Here.places _

end Map
end Conjectures.Bsd.SeedC03.Coh

namespace Conjectures.Bsd

theorem ClosureExportRadcomC03ext5c {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 < a / (2 ^ n : ℝ) ^ 2 ∧ a / (2 ^ n : ℝ) ^ 2 ≤ a := by
  constructor
  · exact div_pos ha (by positivity)
  · exact div_le_self ha.le (one_le_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))

end Conjectures.Bsd
