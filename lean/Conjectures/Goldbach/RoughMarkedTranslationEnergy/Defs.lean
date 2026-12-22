import Conjectures.Goldbach.RoughAllRankHingeIsometry
import Conjectures.Goldbach.RoughSimplexLaplaceGram

/- Uses the verified HingeSpace construction of carl-joseph-lee and the
Laplace Gram formula of xiaoshihou514. -/
noncomputable section
open Finset MeasureTheory HingeSpace
open scoped Classical
namespace QMark



def D := Set.Icc (0:ℝ) 1
def U (f : ℝ → ℝ) (k : ℕ) (x : Fin (k+1) → ℝ) :=
  ∑ J ∈ (univ : Finset (Fin (k+1))).powerset,
    (-1:ℝ)^J.card * (-(∫ v in Set.Icc 0 (∑ i ∈ J, x i), f v))
def h (t : ℝ) := 1 / (t * Real.sqrt t)
def b (d t : ℝ) := max (h t - h d) 0
def W (d : ℝ) (k : ℕ) (x : Fin (k+1) → ℝ) := h d + ∑ i, b d (x i)
def K (f : ℝ → ℝ) (t : ℝ) := ∫ v in Set.Icc 0 (1-t), (f (v+t) - f v)^2
def R (f : ℝ → ℝ) (d t : ℝ) := b d t * K f t / t
def Sq (f : ℝ → ℝ) (u : ℝ) (k : ℕ) := mass k u (fun x => (U f k x)^2)
def A (f : ℝ → ℝ) (k : ℕ) := mass k 1 (U f k)
def HH (f : ℝ → ℝ) (d : ℝ) (k : ℕ) := mass k 1 (fun x => (U f k x)^2 * W d k x)
def P (a : ℝ) (k : ℕ) (x : Fin (k+1) → ℝ) := ∏ i, (1 - Real.exp (-a*x i))
lemma gram {u : ℝ} (hu : 0 < u) : GramAt u :=
  fun a b ha hb => (Conjectures.Goldbach.RoughSimplexLaplaceGram a b ha hb).1 u hu

end QMark
