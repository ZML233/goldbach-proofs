import Mathlib

noncomputable section
namespace LaurentSteps
open Polynomial Matrix

abbrev Poly := Polynomial ℤ
abbrev F := FractionRing Poly
abbrev Mat (R : Type) := Matrix (Fin 2) (Fin 2) R
abbrev inc : Poly →+* F := algebraMap Poly F
def t : F := inc X

def lin (a b : ℤ) : Poly := C a * X + C b
def lines : Set F := {x | ∃ a b : ℤ, IsCoprime a b ∧ x = inc (lin a b)}

def diag₁ (x : F) : Mat F := !![x,0;0,1]
def diag₂ (x : F) : Mat F := !![1,0;0,x]
def up (x : F) : Mat F := !![1,x;0,1]
def lo (x : F) : Mat F := !![1,0;x,1]
def swap : Mat F := !![0,1;1,0]
def liftZ (M : Mat ℤ) : Mat F := M.map (Int.castRingHom F)

inductive Gen (S : Set F) : Mat F → Prop
  | fixed (M : Mat ℤ) (h : IsUnit M.det) : Gen S (liftZ M)
  | pos {x : F} (h : x ∈ S) : Gen S (diag₁ x)
  | neg {x : F} (h : x ∈ S) : Gen S (diag₁ x⁻¹)
  | mul {M N : Mat F} (a : Gen S M) (b : Gen S N) : Gen S (M*N)

def Wide : Prop := ∀ (M : Mat Poly) (n : ℕ), M.det = X^n → Gen lines (M.map inc)

def Descent : Prop := ∀ (M : Mat Poly) (n : ℕ), M.det = X^n →
  Gen lines (M.map inc) → Gen {t} (M.map inc)

theorem inc_inj : Function.Injective inc := IsFractionRing.injective _ _

theorem inc_ne {a : Poly} (h : a ≠ 0) : inc a ≠ 0 :=
  fun e => h (inc_inj (by simpa using e))

theorem t_ne : t ≠ 0 := inc_ne X_ne_zero

end LaurentSteps
