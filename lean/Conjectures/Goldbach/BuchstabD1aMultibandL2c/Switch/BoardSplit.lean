import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.BoardData

/- A long vertex table can be checked in independent half-open intervals. -/
noncomputable section
namespace EXBrick.SW613.Cones

def Board.basicCheck (P : Board) (n : ℕ) (u : ℕ → Mix) (N : List (ℕ × Mix)) : Bool :=
  ((List.range P.m).all fun r => rowOK n (P.row r)) &&
    P.checkBounded n u && P.checkFaces n N

def Board.vertexSpan (P : Board) (n a b : ℕ) : Bool :=
  (List.range' a (b-a)).all (P.checkVertex n)

theorem Board.span_join {P : Board} {n a b c : ℕ}
    (h : P.vertexSpan n a b = true) (k : P.vertexSpan n b c = true) :
    P.vertexSpan n a c = true := by
  simp only [vertexSpan,List.all_eq_true,List.mem_range'_1] at h k ⊢
  intro i hi
  by_cases hb : i < b
  · exact h i (by omega)
  · exact k i (by omega)

theorem Board.check_parts {P : Board} {n : ℕ} {u : ℕ → Mix} {N : List (ℕ × Mix)} {v : ℕ}
    (h : P.basicCheck n u N = true) (k : P.vertexSpan n 0 v = true) (hv : P.v = v) :
    P.check n u N = true := by
  refine Bool.and_eq_true_iff.mpr ⟨h,?_⟩
  simp only [vertexSpan,List.all_eq_true,List.mem_range'_1,List.mem_range] at k ⊢
  exact fun i hi => k i (by omega)

end EXBrick.SW613.Cones
