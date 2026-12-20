import Conjectures.Erdos.P114.M0020
import Conjectures.Erdos.P114.M0019
namespace EHP.Certificates
def octicStripCaps : ℕ → ℚ
  | 1 => 271/500
  | 2 => 189772/1000000 | 3 => 67368/1000000 | 4 => 321133/1000000
  | 5 => 507656/1000000 | 6 => 778323/1000000
  | 8 => 1 | _ => 0
def octicGridX (i : ℕ) : ℕ := stripAngleMargin 32 i 1
def octicGridY (k i : ℕ) : ℕ := stripAngleMargin 256 (i+4*k) 5 / 2
theorem octicGridX_lt (i : ℕ) : octicGridX i < 16 := by
  have h := Nat.mod_lt i (by decide : 0 < 32)
  dsimp [octicGridX,stripAngleMargin]
  omega
theorem octicGridY_lt (k i : ℕ) : octicGridY k i < 65 := by
  have h := Nat.mod_lt (i+4*k) (by decide : 0 < 256)
  dsimp [octicGridY,stripAngleMargin]
  omega
def OcticGridHeight (x y b : ℕ) : Prop :=
  0 < b → sliceProductTest 7 octicStripCaps ((b:ℚ)/512)
    (stripSineLower 32 x) ((271/500)*stripSineLower 256 (2*y))
instance (x y b : ℕ) : Decidable (OcticGridHeight x y b) := by
  unfold OcticGridHeight sliceProductTest
  infer_instance
end EHP.Certificates
