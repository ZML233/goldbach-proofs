import Conjectures.Erdos.P114.M2831
namespace EHP.Certificates.FineStrip
structure WordRow where
  bits : ℕ
  word : ℕ
def WordRow.get (row : WordRow) (i : ℕ) : ℕ :=
  (row.word >>> (row.bits * i)) % 2^row.bits
def Grid.xAt (g : Grid) (n i : ℕ) : ℕ :=
  magBin g.xDen (sinBox g.count (n*i) n)
def Grid.prodAt (g : Grid) (n a w i : ℕ) : ℤ :=
  productBin g.prodDen (sinBox g.count (n*i) n)
    (sinBox g.count ((n-2)*i+a) (n-2+w))
def Grid.lowAt (g : Grid) (d c h i : ℕ) : ℕ :=
  magBin g.yDen (sinBox g.count (d*i+c) (d+h))
def Grid.topCorrect (g : Grid) (n a w radix : ℕ) (row : WordRow) : Prop :=
  ∀ i : Fin g.count, g.xAt n i.val = row.get i.val/radix ∧
    g.prodAt n a w i.val = ((row.get i.val % radix : ℕ) : ℤ) - g.prodDen
def Grid.lowCorrect (g : Grid) (d c h : ℕ) (row : WordRow) : Prop :=
  ∀ i : Fin g.count, g.lowAt d c h i.val = row.get i.val
instance (g : Grid) (n a w radix : ℕ) (row : WordRow) :
    Decidable (g.topCorrect n a w radix row) := by unfold Grid.topCorrect; infer_instance
instance (g : Grid) (d c h : ℕ) (row : WordRow) :
    Decidable (g.lowCorrect d c h row) := by unfold Grid.lowCorrect; infer_instance
def Grid.rowMass (g : Grid) (height : Bin → ℕ × ℕ) (radix : ℕ)
    (top low : WordRow) : ℕ :=
  PairedStripGrid.heightSum (fun i =>
    let entry := top.get i
    let h := height ⟨entry/radix,low.get i,((entry % radix : ℕ) : ℤ)-g.prodDen⟩
    h.1+h.2) g.count
theorem Grid.rowMass_eq (g : Grid) (n d : ℕ) (height : Bin → ℕ × ℕ) (b : Phase)
    (radix : ℕ) (top low : WordRow)
    (ht : g.topCorrect n b.topStart b.topWidth radix top)
    (hl : g.lowCorrect d b.lowStart b.lowWidth low) :
    g.rowMass height radix top low = g.mass n d height b := by
  unfold Grid.rowMass Grid.mass
  rw [PairedStripGrid.heightSum_eq]
  apply Finset.sum_congr rfl
  intro i hi
  let k : Fin g.count := ⟨i,Finset.mem_range.mp hi⟩
  have tx := (ht k).1
  have ta := (ht k).2
  have ty := hl k
  dsimp only [k] at tx ta ty
  dsimp only
  rw [←tx,←ta,←ty]
  rfl
end EHP.Certificates.FineStrip
