import Conjectures.Erdos.P114.M2833
section
namespace EHP.Certificates.FineStrip
theorem Grid.covered_of_rows (g : Grid) (n d : ℕ) (height : Bin → ℕ × ℕ) (units : ℕ)
    (b : Phase) (radix : ℕ) (top low : WordRow)
    (ht : g.topCorrect n b.topStart b.topWidth radix top)
    (hl : g.lowCorrect d b.lowStart b.lowWidth low)
    (mass : units ≤ g.rowMass height radix top low) : Covered g n d height units b :=
  .terminal b (mass.trans_eq (g.rowMass_eq n d height b radix top low ht hl))
end EHP.Certificates.FineStrip
end
section
namespace EHP.Certificates.FineStrip
def WordRow.window (r : WordRow) (offset : ℕ) : WordRow :=
  ⟨r.bits, r.word >>> (r.bits * offset)⟩
theorem WordRow.window_get (r : WordRow) (offset i : ℕ) :
    (r.window offset).get i = r.get (i + offset) := by
  simp only [WordRow.window, WordRow.get, ← Nat.shiftRight_add, ← Nat.mul_add,
    Nat.add_comm offset i]
theorem Grid.lowCorrect_of_window (g : Grid) (start h len : ℕ) (r : WordRow)
    (ok : ∀ i : Fin len, g.lowAt 1 start h i.val = r.get i.val)
    (offset : ℕ) (fits : g.count + offset ≤ len) :
    g.lowCorrect 1 (start + offset) h (r.window offset) := by
  intro i
  rw [WordRow.window_get]
  have valid : i.val + offset < len := by omega
  have eq := ok ⟨i.val + offset,valid⟩
  simp only [Grid.lowAt, one_mul] at eq ⊢
  rw [show i.val + (start + offset) = i.val + offset + start by omega]
  exact eq
end EHP.Certificates.FineStrip
end
