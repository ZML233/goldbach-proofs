import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

private def δ5 (a b : Fin 5) : ℝ := if a = b then 1 else 0

private lemma sum_δ5_mul (f : Fin 5 → ℝ) (a : Fin 5) :
    (∑ b : Fin 5, δ5 a b * f b) = f a := by
  simp only [δ5, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma δ5_symm (a b : Fin 5) : δ5 a b = δ5 b a := by
  by_cases h : a = b
  · subst h
    rfl
  · have h' : b ≠ a := Ne.symm h
    simp only [δ5, eq_false h, eq_false h', ↓reduceIte]

private lemma δ5_sq (a b : Fin 5) : δ5 a b * δ5 a b = δ5 a b := by
  by_cases h : a = b
  · subst h
    simp only [δ5, ↓reduceIte, mul_one]
  · simp only [δ5, eq_false h, ↓reduceIte, mul_zero]

private def Q4 (x : Fin 5 → ℝ) (a b c d : Fin 5) : ℝ :=
  δ5 a b * (x c * x d) + δ5 a c * (x b * x d) + δ5 a d * (x b * x c)
    + δ5 b c * (x a * x d) + δ5 b d * (x a * x c) + δ5 c d * (x a * x b)

private def R4 (a b c d : Fin 5) : ℝ :=
  δ5 a b * δ5 c d + δ5 a c * δ5 b d + δ5 a d * δ5 b c

private noncomputable def T4 (x : Fin 5 → ℝ) (a b c d : Fin 5) : ℝ :=
  x a * x b * x c * x d - (1 / 9 : ℝ) * Q4 x a b c d + (1 / 63 : ℝ) * R4 a b c d

private lemma lem_PP (x y : Fin 5 → ℝ) :
    (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      (x a * x b * x c * x d) * (y a * y b * y c * y d)) = (∑ l : Fin 5, x l * y l) ^ 4 := by
  set t : ℝ := ∑ l : Fin 5, x l * y l
  have h1 : ∀ a b c : Fin 5,
      (∑ d : Fin 5, (x a * x b * x c * x d) * (y a * y b * y c * y d)) =
        (x a * y a) * (x b * y b) * (x c * y c) * t := by
    intro a b c
    calc
      ∑ d : Fin 5, (x a * x b * x c * x d) * (y a * y b * y c * y d)
          = ∑ d : Fin 5, ((x a * y a) * (x b * y b) * (x c * y c)) * (x d * y d) :=
            Finset.sum_congr rfl fun d _ => by ring
      _ = (x a * y a) * (x b * y b) * (x c * y c) * t := by rw [← Finset.mul_sum]
  simp_rw [h1]
  have h2 : ∀ a b : Fin 5,
      (∑ c : Fin 5, (x a * y a) * (x b * y b) * (x c * y c) * t) =
        (x a * y a) * (x b * y b) * t ^ 2 := by
    intro a b
    calc
      ∑ c : Fin 5, (x a * y a) * (x b * y b) * (x c * y c) * t
          = ∑ c : Fin 5, ((x a * y a) * (x b * y b) * t) * (x c * y c) :=
            Finset.sum_congr rfl fun c _ => by ring
      _ = ((x a * y a) * (x b * y b) * t) * t := by rw [← Finset.mul_sum]
      _ = (x a * y a) * (x b * y b) * t ^ 2 := by ring
  simp_rw [h2]
  have h3 : ∀ a : Fin 5,
      (∑ b : Fin 5, (x a * y a) * (x b * y b) * t ^ 2) = (x a * y a) * t ^ 3 := by
    intro a
    calc
      ∑ b : Fin 5, (x a * y a) * (x b * y b) * t ^ 2
          = ∑ b : Fin 5, ((x a * y a) * t ^ 2) * (x b * y b) :=
            Finset.sum_congr rfl fun b _ => by ring
      _ = ((x a * y a) * t ^ 2) * t := by rw [← Finset.mul_sum]
      _ = (x a * y a) * t ^ 3 := by ring
  simp_rw [h3, ← Finset.sum_mul]
  ring

private lemma lem_P1 (u v : Fin 5 → ℝ) (hu : (∑ l : Fin 5, u l * u l) = 1) :
    (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      (u a * u b * u c * u d) * (δ5 a b * (v c * v d))) = (∑ l : Fin 5, u l * v l) ^ 2 := by
  have h1 : ∀ a b c : Fin 5,
      (∑ d : Fin 5, (u a * u b * u c * u d) * (δ5 a b * (v c * v d))) =
        (δ5 a b * (u a * u b)) * (u c * v c) * (∑ d : Fin 5, u d * v d) := by
    intro a b c
    calc
      ∑ d : Fin 5, (u a * u b * u c * u d) * (δ5 a b * (v c * v d))
          = ∑ d : Fin 5, ((δ5 a b * (u a * u b)) * (u c * v c)) * (u d * v d) :=
            Finset.sum_congr rfl fun d _ => by ring
      _ = (δ5 a b * (u a * u b)) * (u c * v c) * (∑ d : Fin 5, u d * v d) := by
            rw [← Finset.mul_sum]
  simp_rw [h1]
  have h2 : ∀ a b : Fin 5,
      (∑ c : Fin 5, (δ5 a b * (u a * u b)) * (u c * v c) * (∑ d : Fin 5, u d * v d)) =
        δ5 a b * (u a * u b) * (∑ l : Fin 5, u l * v l) ^ 2 := by
    intro a b
    calc
      ∑ c : Fin 5, (δ5 a b * (u a * u b)) * (u c * v c) * (∑ d : Fin 5, u d * v d)
          = ∑ c : Fin 5, (δ5 a b * (u a * u b) * (∑ d : Fin 5, u d * v d)) * (u c * v c) :=
            Finset.sum_congr rfl fun c _ => by ring
      _ = (δ5 a b * (u a * u b) * (∑ d : Fin 5, u d * v d)) * (∑ c : Fin 5, u c * v c) := by
            rw [← Finset.mul_sum]
      _ = δ5 a b * (u a * u b) * (∑ l : Fin 5, u l * v l) ^ 2 := by ring
  simp_rw [h2]
  have h3 : ∀ a : Fin 5,
      (∑ b : Fin 5, δ5 a b * (u a * u b) * (∑ l : Fin 5, u l * v l) ^ 2) =
        (u a * u a) * (∑ l : Fin 5, u l * v l) ^ 2 := by
    intro a
    calc
      ∑ b : Fin 5, δ5 a b * (u a * u b) * (∑ l : Fin 5, u l * v l) ^ 2
          = ∑ b : Fin 5, δ5 a b * ((u a * u b) * (∑ l : Fin 5, u l * v l) ^ 2) :=
            Finset.sum_congr rfl fun b _ => by ring
      _ = (u a * u a) * (∑ l : Fin 5, u l * v l) ^ 2 := sum_δ5_mul _ a
  simp_rw [h3, ← Finset.sum_mul, hu, one_mul]

private lemma lem_PQ (u v : Fin 5 → ℝ) (hu : (∑ l : Fin 5, u l * u l) = 1) :
    (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      (u a * u b * u c * u d) * Q4 v a b c d) = 6 * (∑ l : Fin 5, u l * v l) ^ 2 := by
  have hbase := lem_P1 u v hu
  have h_ac : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      (u a * u b * u c * u d) * (δ5 a c * (v b * v d))) = (∑ l : Fin 5, u l * v l) ^ 2 := by
    calc
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, (u a * u b * u c * u d) * (δ5 a c * (v b * v d))
          = ∑ a : Fin 5, ∑ c : Fin 5, ∑ b : Fin 5, ∑ d : Fin 5, (u a * u c * u b * u d) * (δ5 a c * (v b * v d)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun d _ => by ring
      _ = (∑ l : Fin 5, u l * v l) ^ 2 := hbase
  have h_ad : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      (u a * u b * u c * u d) * (δ5 a d * (v b * v c))) = (∑ l : Fin 5, u l * v l) ^ 2 := by
    calc
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, (u a * u b * u c * u d) * (δ5 a d * (v b * v c))
          = ∑ a : Fin 5, ∑ b : Fin 5, ∑ d : Fin 5, ∑ c : Fin 5, (u a * u d * u b * u c) * (δ5 a d * (v b * v c)) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ a : Fin 5, ∑ d : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, (u a * u d * u b * u c) * (δ5 a d * (v b * v c)) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = (∑ l : Fin 5, u l * v l) ^ 2 := hbase
  have h_bc : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      (u a * u b * u c * u d) * (δ5 b c * (v a * v d))) = (∑ l : Fin 5, u l * v l) ^ 2 := by
    calc
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, (u a * u b * u c * u d) * (δ5 b c * (v a * v d))
          = ∑ b : Fin 5, ∑ a : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, (u b * u c * u a * u d) * (δ5 b c * (v a * v d)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
      _ = ∑ b : Fin 5, ∑ c : Fin 5, ∑ a : Fin 5, ∑ d : Fin 5, (u b * u c * u a * u d) * (δ5 b c * (v a * v d)) :=
            Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = (∑ l : Fin 5, u l * v l) ^ 2 := hbase
  have h_bd : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      (u a * u b * u c * u d) * (δ5 b d * (v a * v c))) = (∑ l : Fin 5, u l * v l) ^ 2 := by
    calc
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, (u a * u b * u c * u d) * (δ5 b d * (v a * v c))
          = ∑ b : Fin 5, ∑ a : Fin 5, ∑ d : Fin 5, ∑ c : Fin 5, (u b * u d * u a * u c) * (δ5 b d * (v a * v c)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ b : Fin 5, ∑ d : Fin 5, ∑ a : Fin 5, ∑ c : Fin 5, (u b * u d * u a * u c) * (δ5 b d * (v a * v c)) :=
            Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = (∑ l : Fin 5, u l * v l) ^ 2 := hbase
  have h_cd : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      (u a * u b * u c * u d) * (δ5 c d * (v a * v b))) = (∑ l : Fin 5, u l * v l) ^ 2 := by
    calc
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, (u a * u b * u c * u d) * (δ5 c d * (v a * v b))
          = ∑ c : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5, ∑ d : Fin 5, (u c * u d * u a * u b) * (δ5 c d * (v a * v b)) := by
            calc
              ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, (u a * u b * u c * u d) * (δ5 c d * (v a * v b))
                  = ∑ a : Fin 5, ∑ c : Fin 5, ∑ b : Fin 5, ∑ d : Fin 5,
                      (u c * u d * u a * u b) * (δ5 c d * (v a * v b)) := by
                    refine Finset.sum_congr rfl fun a _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
                      Finset.sum_congr rfl fun d _ => by ring
              _ = ∑ c : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5, ∑ d : Fin 5,
                    (u c * u d * u a * u b) * (δ5 c d * (v a * v b)) := Finset.sum_comm
      _ = ∑ c : Fin 5, ∑ d : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5, (u c * u d * u a * u b) * (δ5 c d * (v a * v b)) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            calc
              ∑ a : Fin 5, ∑ b : Fin 5, ∑ d : Fin 5, (u c * u d * u a * u b) * (δ5 c d * (v a * v b))
                  = ∑ a : Fin 5, ∑ d : Fin 5, ∑ b : Fin 5, (u c * u d * u a * u b) * (δ5 c d * (v a * v b)) :=
                    Finset.sum_congr rfl fun a _ => Finset.sum_comm
              _ = ∑ d : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5, (u c * u d * u a * u b) * (δ5 c d * (v a * v b)) :=
                    Finset.sum_comm
      _ = (∑ l : Fin 5, u l * v l) ^ 2 := hbase
  dsimp only [Q4]
  simp_rw [mul_add, Finset.sum_add_distrib]
  linarith

private lemma lem_PR (u : Fin 5 → ℝ) (hu : (∑ l : Fin 5, u l * u l) = 1) :
    (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      (u a * u b * u c * u d) * R4 a b c d) = 3 := by
  have h1 : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      (u a * u b * u c * u d) * (δ5 a b * δ5 c d)) = 1 := by
    have ha : ∀ a b c : Fin 5,
        (∑ d : Fin 5, (u a * u b * u c * u d) * (δ5 a b * δ5 c d)) =
          δ5 a b * (u a * u b) * (u c * u c) := by
      intro a b c
      calc
        ∑ d : Fin 5, (u a * u b * u c * u d) * (δ5 a b * δ5 c d)
            = ∑ d : Fin 5, δ5 c d * (δ5 a b * (u a * u b) * (u c * u d)) :=
              Finset.sum_congr rfl fun d _ => by ring
        _ = δ5 a b * (u a * u b) * (u c * u c) := sum_δ5_mul _ c
    simp_rw [ha, ← Finset.mul_sum, hu, mul_one]
    have hb : ∀ a : Fin 5, (∑ b : Fin 5, δ5 a b * (u a * u b)) = u a * u a := fun a => sum_δ5_mul _ a
    simp_rw [hb, hu]
  have h2 : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      (u a * u b * u c * u d) * (δ5 a c * δ5 b d)) = 1 := by
    calc
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, (u a * u b * u c * u d) * (δ5 a c * δ5 b d)
          = ∑ a : Fin 5, ∑ c : Fin 5, ∑ b : Fin 5, ∑ d : Fin 5, (u a * u c * u b * u d) * (δ5 a c * δ5 b d) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun d _ => by ring
      _ = 1 := h1
  have h3 : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      (u a * u b * u c * u d) * (δ5 a d * δ5 b c)) = 1 := by
    calc
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, (u a * u b * u c * u d) * (δ5 a d * δ5 b c)
          = ∑ a : Fin 5, ∑ d : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, (u a * u d * u b * u c) * (δ5 a d * δ5 b c) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            calc
              ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, (u a * u b * u c * u d) * (δ5 a d * δ5 b c)
                  = ∑ b : Fin 5, ∑ d : Fin 5, ∑ c : Fin 5, (u a * u d * u b * u c) * (δ5 a d * δ5 b c) := by
                    refine Finset.sum_congr rfl fun b _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring
              _ = ∑ d : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, (u a * u d * u b * u c) * (δ5 a d * δ5 b c) :=
                    Finset.sum_comm
      _ = 1 := h1
  dsimp only [R4]
  simp_rw [mul_add, Finset.sum_add_distrib]
  linarith

private lemma lem_Q4_symm (x : Fin 5 → ℝ) (a b c d : Fin 5) :
    Q4 x a b c d = Q4 x a c b d ∧ Q4 x a b c d = Q4 x a d b c ∧
    Q4 x a b c d = Q4 x b c a d ∧ Q4 x a b c d = Q4 x b d a c ∧ Q4 x a b c d = Q4 x c d a b := by
  dsimp only [Q4]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [δ5_symm b c, δ5_symm b d, δ5_symm c d, δ5_symm a b, δ5_symm a c, δ5_symm a d] <;> ring

private lemma lem_Q_one (u v : Fin 5 → ℝ)
    (hu : (∑ l : Fin 5, u l * u l) = 1) (hv : (∑ l : Fin 5, v l * v l) = 1) :
    (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      Q4 u a b c d * (δ5 a b * (v c * v d))) = 9 * (∑ l : Fin 5, u l * v l) ^ 2 + 1 := by
  have hxy : ∀ p q : Fin 5 → ℝ,
      (∑ a : Fin 5, ∑ b : Fin 5, p a * q a * (p b * q b)) = (∑ l : Fin 5, p l * q l) ^ 2 := by
    intro p q
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have s1 : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      (δ5 a b * (u c * u d)) * (δ5 a b * (v c * v d))) = 5 * (∑ l : Fin 5, u l * v l) ^ 2 := by
    have h1 : ∀ a b : Fin 5,
        (∑ c : Fin 5, ∑ d : Fin 5, (δ5 a b * (u c * u d)) * (δ5 a b * (v c * v d))) =
          δ5 a b * (∑ l : Fin 5, u l * v l) ^ 2 := by
      intro a b
      calc
        ∑ c : Fin 5, ∑ d : Fin 5, (δ5 a b * (u c * u d)) * (δ5 a b * (v c * v d))
            = ∑ c : Fin 5, ∑ d : Fin 5, (δ5 a b * δ5 a b) * (u c * v c * (u d * v d)) :=
              Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
        _ = δ5 a b * ∑ c : Fin 5, ∑ d : Fin 5, u c * v c * (u d * v d) := by
              rw [δ5_sq]; simp_rw [← Finset.mul_sum]
        _ = δ5 a b * (∑ l : Fin 5, u l * v l) ^ 2 := by rw [hxy u v]
    simp_rw [h1]
    have h2 : ∀ a : Fin 5, (∑ b : Fin 5, δ5 a b * (∑ l : Fin 5, u l * v l) ^ 2) =
        (∑ l : Fin 5, u l * v l) ^ 2 := fun a => sum_δ5_mul _ a
    simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hov : ∀ p q : Fin 5 → ℝ,
      (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
        (δ5 a b * (p c * p d)) * (δ5 a c * (q b * q d))) = (∑ l : Fin 5, p l * q l) ^ 2 := by
    intro p q
    have h1 : ∀ a b c : Fin 5,
        (∑ d : Fin 5, (δ5 a b * (p c * p d)) * (δ5 a c * (q b * q d))) =
          (δ5 a b * δ5 a c * (p c * q b)) * (∑ l : Fin 5, p l * q l) := by
      intro a b c
      calc
        ∑ d : Fin 5, (δ5 a b * (p c * p d)) * (δ5 a c * (q b * q d))
            = ∑ d : Fin 5, (δ5 a b * δ5 a c * (p c * q b)) * (p d * q d) :=
              Finset.sum_congr rfl fun d _ => by ring
        _ = (δ5 a b * δ5 a c * (p c * q b)) * (∑ l : Fin 5, p l * q l) := by rw [← Finset.mul_sum]
    simp_rw [h1]
    have h2 : ∀ a b : Fin 5,
        (∑ c : Fin 5, δ5 a b * δ5 a c * (p c * q b) * (∑ l : Fin 5, p l * q l)) =
          δ5 a b * (p a * q b * (∑ l : Fin 5, p l * q l)) := by
      intro a b
      calc
        ∑ c : Fin 5, δ5 a b * δ5 a c * (p c * q b) * (∑ l : Fin 5, p l * q l)
            = ∑ c : Fin 5, δ5 a c * (δ5 a b * (p c * q b * (∑ l : Fin 5, p l * q l))) :=
              Finset.sum_congr rfl fun c _ => by ring
        _ = δ5 a b * (p a * q b * (∑ l : Fin 5, p l * q l)) := sum_δ5_mul _ a
    simp_rw [h2]
    have h3 : ∀ a : Fin 5,
        (∑ b : Fin 5, δ5 a b * (p a * q b * (∑ l : Fin 5, p l * q l))) =
          p a * q a * (∑ l : Fin 5, p l * q l) := fun a => sum_δ5_mul _ a
    simp_rw [h3, ← Finset.sum_mul]
    ring
  have hcomm_dot : (∑ l : Fin 5, v l * u l) = ∑ l : Fin 5, u l * v l :=
    Finset.sum_congr rfl fun l _ => mul_comm _ _
  have s2 : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      (δ5 a c * (u b * u d)) * (δ5 a b * (v c * v d))) = (∑ l : Fin 5, u l * v l) ^ 2 := by
    calc
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, (δ5 a c * (u b * u d)) * (δ5 a b * (v c * v d))
          = ∑ a : Fin 5, ∑ c : Fin 5, ∑ b : Fin 5, ∑ d : Fin 5, (δ5 a c * (u b * u d)) * (δ5 a b * (v c * v d)) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = (∑ l : Fin 5, u l * v l) ^ 2 := hov u v
  have s3 : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      (δ5 a d * (u b * u c)) * (δ5 a b * (v c * v d))) = (∑ l : Fin 5, u l * v l) ^ 2 := by
    calc
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, (δ5 a d * (u b * u c)) * (δ5 a b * (v c * v d))
          = ∑ a : Fin 5, ∑ b : Fin 5, ∑ d : Fin 5, ∑ c : Fin 5, (δ5 a b * (v d * v c)) * (δ5 a d * (u b * u c)) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring
      _ = (∑ l : Fin 5, v l * u l) ^ 2 := hov v u
      _ = (∑ l : Fin 5, u l * v l) ^ 2 := by rw [hcomm_dot]
  have s4 : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      (δ5 b c * (u a * u d)) * (δ5 a b * (v c * v d))) = (∑ l : Fin 5, u l * v l) ^ 2 := by
    calc
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, (δ5 b c * (u a * u d)) * (δ5 a b * (v c * v d))
          = ∑ b : Fin 5, ∑ a : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, (δ5 b a * (v c * v d)) * (δ5 b c * (u a * u d)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by rw [δ5_symm a b]; ring
      _ = (∑ l : Fin 5, v l * u l) ^ 2 := hov v u
      _ = (∑ l : Fin 5, u l * v l) ^ 2 := by rw [hcomm_dot]
  have s5 : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      (δ5 b d * (u a * u c)) * (δ5 a b * (v c * v d))) = (∑ l : Fin 5, u l * v l) ^ 2 := by
    calc
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, (δ5 b d * (u a * u c)) * (δ5 a b * (v c * v d))
          = ∑ b : Fin 5, ∑ a : Fin 5, ∑ d : Fin 5, ∑ c : Fin 5, (δ5 b a * (v d * v c)) * (δ5 b d * (u a * u c)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by rw [δ5_symm a b]; ring
      _ = (∑ l : Fin 5, v l * u l) ^ 2 := hov v u
      _ = (∑ l : Fin 5, u l * v l) ^ 2 := by rw [hcomm_dot]
  have s6 : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      (δ5 c d * (u a * u b)) * (δ5 a b * (v c * v d))) = 1 := by
    have h1 : ∀ a b c : Fin 5,
        (∑ d : Fin 5, (δ5 c d * (u a * u b)) * (δ5 a b * (v c * v d))) =
          δ5 a b * (u a * u b) * (v c * v c) := by
      intro a b c
      calc
        ∑ d : Fin 5, (δ5 c d * (u a * u b)) * (δ5 a b * (v c * v d))
            = ∑ d : Fin 5, δ5 c d * (δ5 a b * (u a * u b) * (v c * v d)) :=
              Finset.sum_congr rfl fun d _ => by ring
        _ = δ5 a b * (u a * u b) * (v c * v c) := sum_δ5_mul _ c
    simp_rw [h1, ← Finset.mul_sum, hv, mul_one]
    have h2 : ∀ a : Fin 5, (∑ b : Fin 5, δ5 a b * (u a * u b)) = u a * u a := fun a => sum_δ5_mul _ a
    simp_rw [h2, hu]
  dsimp only [Q4]
  simp_rw [add_mul, Finset.sum_add_distrib]
  linarith

private lemma lem_QQ (x y : Fin 5 → ℝ)
    (hx : (∑ l : Fin 5, x l * x l) = 1) (hy : (∑ l : Fin 5, y l * y l) = 1) :
    (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, Q4 x a b c d * Q4 y a b c d) =
      54 * (∑ l : Fin 5, x l * y l) ^ 2 + 6 := by
  have h0 := lem_Q_one x y hx hy
  have h_ac : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      Q4 x a b c d * (δ5 a c * (y b * y d))) = 9 * (∑ l : Fin 5, x l * y l) ^ 2 + 1 := by
    calc
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, Q4 x a b c d * (δ5 a c * (y b * y d))
          = ∑ a : Fin 5, ∑ c : Fin 5, ∑ b : Fin 5, ∑ d : Fin 5, Q4 x a c b d * (δ5 a c * (y b * y d)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun d _ => by rw [(lem_Q4_symm x a b c d).1]
      _ = 9 * (∑ l : Fin 5, x l * y l) ^ 2 + 1 := h0
  have h_ad : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      Q4 x a b c d * (δ5 a d * (y b * y c))) = 9 * (∑ l : Fin 5, x l * y l) ^ 2 + 1 := by
    calc
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, Q4 x a b c d * (δ5 a d * (y b * y c))
          = ∑ a : Fin 5, ∑ d : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, Q4 x a d b c * (δ5 a d * (y b * y c)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            calc
              ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, Q4 x a b c d * (δ5 a d * (y b * y c))
                  = ∑ b : Fin 5, ∑ d : Fin 5, ∑ c : Fin 5, Q4 x a d b c * (δ5 a d * (y b * y c)) := by
                    refine Finset.sum_congr rfl fun b _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by
                      rw [(lem_Q4_symm x a b c d).2.1]
              _ = ∑ d : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, Q4 x a d b c * (δ5 a d * (y b * y c)) :=
                    Finset.sum_comm
      _ = 9 * (∑ l : Fin 5, x l * y l) ^ 2 + 1 := h0
  have h_bc : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      Q4 x a b c d * (δ5 b c * (y a * y d))) = 9 * (∑ l : Fin 5, x l * y l) ^ 2 + 1 := by
    calc
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, Q4 x a b c d * (δ5 b c * (y a * y d))
          = ∑ b : Fin 5, ∑ c : Fin 5, ∑ a : Fin 5, ∑ d : Fin 5, Q4 x b c a d * (δ5 b c * (y a * y d)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun d _ => by rw [(lem_Q4_symm x a b c d).2.2.1]
      _ = 9 * (∑ l : Fin 5, x l * y l) ^ 2 + 1 := h0
  have h_bd : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      Q4 x a b c d * (δ5 b d * (y a * y c))) = 9 * (∑ l : Fin 5, x l * y l) ^ 2 + 1 := by
    calc
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, Q4 x a b c d * (δ5 b d * (y a * y c))
          = ∑ b : Fin 5, ∑ d : Fin 5, ∑ a : Fin 5, ∑ c : Fin 5, Q4 x b d a c * (δ5 b d * (y a * y c)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            calc
              ∑ a : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, Q4 x a b c d * (δ5 b d * (y a * y c))
                  = ∑ a : Fin 5, ∑ d : Fin 5, ∑ c : Fin 5, Q4 x b d a c * (δ5 b d * (y a * y c)) := by
                    refine Finset.sum_congr rfl fun a _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by
                      rw [(lem_Q4_symm x a b c d).2.2.2.1]
              _ = ∑ d : Fin 5, ∑ a : Fin 5, ∑ c : Fin 5, Q4 x b d a c * (δ5 b d * (y a * y c)) :=
                    Finset.sum_comm
      _ = 9 * (∑ l : Fin 5, x l * y l) ^ 2 + 1 := h0
  have h_cd : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      Q4 x a b c d * (δ5 c d * (y a * y b))) = 9 * (∑ l : Fin 5, x l * y l) ^ 2 + 1 := by
    calc
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, Q4 x a b c d * (δ5 c d * (y a * y b))
          = ∑ c : Fin 5, ∑ d : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5, Q4 x c d a b * (δ5 c d * (y a * y b)) := by
            calc
              ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, Q4 x a b c d * (δ5 c d * (y a * y b))
                  = ∑ c : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5, ∑ d : Fin 5, Q4 x c d a b * (δ5 c d * (y a * y b)) := by
                    calc
                      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, Q4 x a b c d * (δ5 c d * (y a * y b))
                          = ∑ a : Fin 5, ∑ c : Fin 5, ∑ b : Fin 5, ∑ d : Fin 5,
                              Q4 x c d a b * (δ5 c d * (y a * y b)) := by
                            refine Finset.sum_congr rfl fun a _ => ?_
                            rw [Finset.sum_comm]
                            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
                              Finset.sum_congr rfl fun d _ => by rw [(lem_Q4_symm x a b c d).2.2.2.2]
                      _ = ∑ c : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5, ∑ d : Fin 5,
                            Q4 x c d a b * (δ5 c d * (y a * y b)) := Finset.sum_comm
              _ = ∑ c : Fin 5, ∑ d : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5,
                    Q4 x c d a b * (δ5 c d * (y a * y b)) := by
                    refine Finset.sum_congr rfl fun c _ => ?_
                    calc
                      ∑ a : Fin 5, ∑ b : Fin 5, ∑ d : Fin 5, Q4 x c d a b * (δ5 c d * (y a * y b))
                          = ∑ a : Fin 5, ∑ d : Fin 5, ∑ b : Fin 5, Q4 x c d a b * (δ5 c d * (y a * y b)) :=
                            Finset.sum_congr rfl fun a _ => Finset.sum_comm
                      _ = ∑ d : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5, Q4 x c d a b * (δ5 c d * (y a * y b)) :=
                            Finset.sum_comm
      _ = 9 * (∑ l : Fin 5, x l * y l) ^ 2 + 1 := h0
  conv_lhs =>
    arg 2; ext a; arg 2; ext b; arg 2; ext c; arg 2; ext d
    rw [show Q4 x a b c d * Q4 y a b c d =
      Q4 x a b c d * (δ5 a b * (y c * y d)) + Q4 x a b c d * (δ5 a c * (y b * y d)) +
      Q4 x a b c d * (δ5 a d * (y b * y c)) + Q4 x a b c d * (δ5 b c * (y a * y d)) +
      Q4 x a b c d * (δ5 b d * (y a * y c)) + Q4 x a b c d * (δ5 c d * (y a * y b)) by dsimp only [Q4]; ring]
  simp_rw [Finset.sum_add_distrib]
  linarith

private lemma lem_QR (u : Fin 5 → ℝ) (hu : (∑ l : Fin 5, u l * u l) = 1) :
    (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, Q4 u a b c d * R4 a b c d) = 42 := by
  have h0 : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      (δ5 a b * (u c * u d)) * R4 a b c d) = 7 := by
    have r1 : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
        (δ5 a b * (u c * u d)) * (δ5 a b * δ5 c d)) = 5 := by
      have h1 : ∀ a b c : Fin 5,
          (∑ d : Fin 5, (δ5 a b * (u c * u d)) * (δ5 a b * δ5 c d)) = δ5 a b * (u c * u c) := by
        intro a b c
        calc
          ∑ d : Fin 5, (δ5 a b * (u c * u d)) * (δ5 a b * δ5 c d)
              = ∑ d : Fin 5, δ5 c d * ((δ5 a b * δ5 a b) * (u c * u d)) :=
                Finset.sum_congr rfl fun d _ => by ring
          _ = (δ5 a b * δ5 a b) * (u c * u c) := sum_δ5_mul _ c
          _ = δ5 a b * (u c * u c) := by rw [δ5_sq]
      simp_rw [h1, ← Finset.mul_sum, hu, mul_one]
      have h2 : ∀ a : Fin 5, (∑ b : Fin 5, δ5 a b) = 1 := by
        intro a
        simpa only [mul_one] using sum_δ5_mul (fun _ => (1 : ℝ)) a
      simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    have r2 : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
        (δ5 a b * (u c * u d)) * (δ5 a c * δ5 b d)) = 1 := by
      have h1 : ∀ a b c : Fin 5,
          (∑ d : Fin 5, (δ5 a b * (u c * u d)) * (δ5 a c * δ5 b d)) =
            δ5 a b * δ5 a c * (u c * u b) := by
        intro a b c
        calc
          ∑ d : Fin 5, (δ5 a b * (u c * u d)) * (δ5 a c * δ5 b d)
              = ∑ d : Fin 5, δ5 b d * (δ5 a b * δ5 a c * (u c * u d)) :=
                Finset.sum_congr rfl fun d _ => by ring
          _ = δ5 a b * δ5 a c * (u c * u b) := sum_δ5_mul _ b
      simp_rw [h1]
      have h2 : ∀ a b : Fin 5,
          (∑ c : Fin 5, δ5 a b * δ5 a c * (u c * u b)) = δ5 a b * (u a * u b) := by
        intro a b
        calc
          ∑ c : Fin 5, δ5 a b * δ5 a c * (u c * u b)
              = ∑ c : Fin 5, δ5 a c * (δ5 a b * (u c * u b)) :=
                Finset.sum_congr rfl fun c _ => by ring
          _ = δ5 a b * (u a * u b) := sum_δ5_mul _ a
      simp_rw [h2]
      have h3 : ∀ a : Fin 5, (∑ b : Fin 5, δ5 a b * (u a * u b)) = u a * u a := fun a => sum_δ5_mul _ a
      simp_rw [h3, hu]
    have r3 : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
        (δ5 a b * (u c * u d)) * (δ5 a d * δ5 b c)) = 1 := by
      calc
        ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, (δ5 a b * (u c * u d)) * (δ5 a d * δ5 b c)
            = ∑ a : Fin 5, ∑ b : Fin 5, ∑ d : Fin 5, ∑ c : Fin 5, (δ5 a b * (u d * u c)) * (δ5 a d * δ5 b c) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring
        _ = 1 := r2
    dsimp only [R4]
    simp_rw [mul_add, Finset.sum_add_distrib]
    linarith
  have hR_symm : ∀ a b c d : Fin 5,
      R4 a b c d = R4 a c b d ∧ R4 a b c d = R4 a d b c ∧
      R4 a b c d = R4 b c a d ∧ R4 a b c d = R4 b d a c ∧ R4 a b c d = R4 c d a b := by
    intro a b c d
    dsimp only [R4]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [δ5_symm b c, δ5_symm b d, δ5_symm c d, δ5_symm a b, δ5_symm a c, δ5_symm a d] <;> ring
  have h_ac : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      (δ5 a c * (u b * u d)) * R4 a b c d) = 7 := by
    calc
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, (δ5 a c * (u b * u d)) * R4 a b c d
          = ∑ a : Fin 5, ∑ c : Fin 5, ∑ b : Fin 5, ∑ d : Fin 5, (δ5 a c * (u b * u d)) * R4 a c b d := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun d _ => by rw [(hR_symm a b c d).1]
      _ = 7 := h0
  have h_ad : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      (δ5 a d * (u b * u c)) * R4 a b c d) = 7 := by
    calc
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, (δ5 a d * (u b * u c)) * R4 a b c d
          = ∑ a : Fin 5, ∑ d : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, (δ5 a d * (u b * u c)) * R4 a d b c := by
            refine Finset.sum_congr rfl fun a _ => ?_
            calc
              ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, (δ5 a d * (u b * u c)) * R4 a b c d
                  = ∑ b : Fin 5, ∑ d : Fin 5, ∑ c : Fin 5, (δ5 a d * (u b * u c)) * R4 a d b c := by
                    refine Finset.sum_congr rfl fun b _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by
                      rw [(hR_symm a b c d).2.1]
              _ = ∑ d : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, (δ5 a d * (u b * u c)) * R4 a d b c :=
                    Finset.sum_comm
      _ = 7 := h0
  have h_bc : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      (δ5 b c * (u a * u d)) * R4 a b c d) = 7 := by
    calc
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, (δ5 b c * (u a * u d)) * R4 a b c d
          = ∑ b : Fin 5, ∑ c : Fin 5, ∑ a : Fin 5, ∑ d : Fin 5, (δ5 b c * (u a * u d)) * R4 b c a d := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun d _ => by rw [(hR_symm a b c d).2.2.1]
      _ = 7 := h0
  have h_bd : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      (δ5 b d * (u a * u c)) * R4 a b c d) = 7 := by
    calc
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, (δ5 b d * (u a * u c)) * R4 a b c d
          = ∑ b : Fin 5, ∑ d : Fin 5, ∑ a : Fin 5, ∑ c : Fin 5, (δ5 b d * (u a * u c)) * R4 b d a c := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            calc
              ∑ a : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, (δ5 b d * (u a * u c)) * R4 a b c d
                  = ∑ a : Fin 5, ∑ d : Fin 5, ∑ c : Fin 5, (δ5 b d * (u a * u c)) * R4 b d a c := by
                    refine Finset.sum_congr rfl fun a _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by
                      rw [(hR_symm a b c d).2.2.2.1]
              _ = ∑ d : Fin 5, ∑ a : Fin 5, ∑ c : Fin 5, (δ5 b d * (u a * u c)) * R4 b d a c :=
                    Finset.sum_comm
      _ = 7 := h0
  have h_cd : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      (δ5 c d * (u a * u b)) * R4 a b c d) = 7 := by
    calc
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, (δ5 c d * (u a * u b)) * R4 a b c d
          = ∑ c : Fin 5, ∑ d : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5, (δ5 c d * (u a * u b)) * R4 c d a b := by
            calc
              ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, (δ5 c d * (u a * u b)) * R4 a b c d
                  = ∑ c : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5, ∑ d : Fin 5, (δ5 c d * (u a * u b)) * R4 c d a b := by
                    calc
                      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, (δ5 c d * (u a * u b)) * R4 a b c d
                          = ∑ a : Fin 5, ∑ c : Fin 5, ∑ b : Fin 5, ∑ d : Fin 5,
                              (δ5 c d * (u a * u b)) * R4 c d a b := by
                            refine Finset.sum_congr rfl fun a _ => ?_
                            rw [Finset.sum_comm]
                            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
                              Finset.sum_congr rfl fun d _ => by rw [(hR_symm a b c d).2.2.2.2]
                      _ = ∑ c : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5, ∑ d : Fin 5,
                            (δ5 c d * (u a * u b)) * R4 c d a b := Finset.sum_comm
              _ = ∑ c : Fin 5, ∑ d : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5,
                    (δ5 c d * (u a * u b)) * R4 c d a b := by
                    refine Finset.sum_congr rfl fun c _ => ?_
                    calc
                      ∑ a : Fin 5, ∑ b : Fin 5, ∑ d : Fin 5, (δ5 c d * (u a * u b)) * R4 c d a b
                          = ∑ a : Fin 5, ∑ d : Fin 5, ∑ b : Fin 5, (δ5 c d * (u a * u b)) * R4 c d a b :=
                            Finset.sum_congr rfl fun a _ => Finset.sum_comm
                      _ = ∑ d : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5, (δ5 c d * (u a * u b)) * R4 c d a b :=
                            Finset.sum_comm
      _ = 7 := h0
  dsimp only [Q4]
  simp_rw [add_mul, Finset.sum_add_distrib]
  linarith

private lemma lem_RR :
    (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, R4 a b c d * R4 a b c d) = 105 := by
  have h_same : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      (δ5 a b * δ5 c d) * (δ5 a b * δ5 c d)) = 25 := by
    have h1 : ∀ a b c : Fin 5,
        (∑ d : Fin 5, (δ5 a b * δ5 c d) * (δ5 a b * δ5 c d)) = δ5 a b := by
      intro a b c
      calc
        ∑ d : Fin 5, (δ5 a b * δ5 c d) * (δ5 a b * δ5 c d)
            = ∑ d : Fin 5, δ5 c d * (δ5 a b * δ5 a b * δ5 c d) :=
              Finset.sum_congr rfl fun d _ => by ring
        _ = δ5 a b * δ5 a b * δ5 c c := sum_δ5_mul _ c
        _ = δ5 a b := by rw [δ5_sq]; simp only [δ5, ↓reduceIte, mul_one]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have h2 : ∀ a : Fin 5, (∑ b : Fin 5, (5 : ℕ) • δ5 a b) = 5 := by
      intro a
      calc
        ∑ b : Fin 5, (5 : ℕ) • δ5 a b = ∑ b : Fin 5, δ5 a b * (5 : ℝ) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [nsmul_eq_mul]; ring
        _ = 5 := sum_δ5_mul _ a
    simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have h_cross : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      (δ5 a b * δ5 c d) * (δ5 a c * δ5 b d)) = 5 := by
    have h1 : ∀ a b c : Fin 5,
        (∑ d : Fin 5, (δ5 a b * δ5 c d) * (δ5 a c * δ5 b d)) = δ5 a b * δ5 a c * δ5 c b := by
      intro a b c
      calc
        ∑ d : Fin 5, (δ5 a b * δ5 c d) * (δ5 a c * δ5 b d)
            = ∑ d : Fin 5, δ5 b d * (δ5 a b * δ5 a c * δ5 c d) :=
              Finset.sum_congr rfl fun d _ => by ring
        _ = δ5 a b * δ5 a c * δ5 c b := sum_δ5_mul _ b
    simp_rw [h1]
    have h2 : ∀ a b : Fin 5, (∑ c : Fin 5, δ5 a b * δ5 a c * δ5 c b) = δ5 a b := by
      intro a b
      calc
        ∑ c : Fin 5, δ5 a b * δ5 a c * δ5 c b
            = ∑ c : Fin 5, δ5 a c * (δ5 a b * δ5 c b) :=
              Finset.sum_congr rfl fun c _ => by ring
        _ = δ5 a b * δ5 a b := sum_δ5_mul _ a
        _ = δ5 a b := δ5_sq a b
    simp_rw [h2]
    have h3 : ∀ a : Fin 5, (∑ b : Fin 5, δ5 a b) = 1 := by
      intro a
      simpa only [mul_one] using sum_δ5_mul (fun _ => (1 : ℝ)) a
    simp_rw [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have h_one : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      (δ5 a b * δ5 c d) * R4 a b c d) = 35 := by
    have h_cr2 : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
        (δ5 a b * δ5 c d) * (δ5 a d * δ5 b c)) = 5 := by
      calc
        ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, (δ5 a b * δ5 c d) * (δ5 a d * δ5 b c)
            = ∑ a : Fin 5, ∑ b : Fin 5, ∑ d : Fin 5, ∑ c : Fin 5, (δ5 a b * δ5 d c) * (δ5 a d * δ5 b c) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by rw [δ5_symm c d]
        _ = 5 := h_cross
    dsimp only [R4]
    simp_rw [mul_add, Finset.sum_add_distrib]
    linarith
  have hR_symm2 : ∀ a b c d : Fin 5, R4 a b c d = R4 a c b d ∧ R4 a b c d = R4 a d b c := by
    intro a b c d
    dsimp only [R4]
    refine ⟨?_, ?_⟩ <;> simp only [δ5_symm b c, δ5_symm b d, δ5_symm c d] <;> ring
  have h_two : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      (δ5 a c * δ5 b d) * R4 a b c d) = 35 := by
    calc
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, (δ5 a c * δ5 b d) * R4 a b c d
          = ∑ a : Fin 5, ∑ c : Fin 5, ∑ b : Fin 5, ∑ d : Fin 5, (δ5 a c * δ5 b d) * R4 a c b d := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun d _ => by rw [(hR_symm2 a b c d).1]
      _ = 35 := h_one
  have h_three : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      (δ5 a d * δ5 b c) * R4 a b c d) = 35 := by
    calc
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, (δ5 a d * δ5 b c) * R4 a b c d
          = ∑ a : Fin 5, ∑ d : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, (δ5 a d * δ5 b c) * R4 a d b c := by
            refine Finset.sum_congr rfl fun a _ => ?_
            calc
              ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, (δ5 a d * δ5 b c) * R4 a b c d
                  = ∑ b : Fin 5, ∑ d : Fin 5, ∑ c : Fin 5, (δ5 a d * δ5 b c) * R4 a d b c := by
                    refine Finset.sum_congr rfl fun b _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by
                      rw [(hR_symm2 a b c d).2]
              _ = ∑ d : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, (δ5 a d * δ5 b c) * R4 a d b c :=
                    Finset.sum_comm
      _ = 35 := h_one
  have hexp : ∀ a b c d : Fin 5,
      R4 a b c d * R4 a b c d =
        (δ5 a b * δ5 c d) * R4 a b c d + (δ5 a c * δ5 b d) * R4 a b c d + (δ5 a d * δ5 b c) * R4 a b c d := by
    intro a b c d; dsimp only [R4]; ring
  simp_rw [hexp, Finset.sum_add_distrib]
  linarith

private lemma sum4_T4_mul (x y : Fin 5 → ℝ)
    (hx : (∑ l : Fin 5, x l * x l) = 1)
    (hy : (∑ l : Fin 5, y l * y l) = 1) :
    (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, T4 x a b c d * T4 y a b c d) =
      (∑ l : Fin 5, x l * y l) ^ 4 - (2 / 3 : ℝ) * (∑ l : Fin 5, x l * y l) ^ 2 + 1 / 21 := by
  have hPP := lem_PP x y
  have hPQ_xy := lem_PQ x y hx
  have hPQ_yx : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      Q4 x a b c d * (y a * y b * y c * y d)) = 6 * (∑ l : Fin 5, x l * y l) ^ 2 := by
    have h1 := lem_PQ y x hy
    have ht : (∑ l : Fin 5, y l * x l) = ∑ l : Fin 5, x l * y l := Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [ht] at h1
    calc
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, Q4 x a b c d * (y a * y b * y c * y d)
          = ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, (y a * y b * y c * y d) * Q4 x a b c d :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => mul_comm _ _
      _ = 6 * (∑ l : Fin 5, x l * y l) ^ 2 := h1
  have hPR_x := lem_PR x hx
  have hPR_y : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      R4 a b c d * (y a * y b * y c * y d)) = 3 := by
    calc
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, R4 a b c d * (y a * y b * y c * y d)
          = ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, (y a * y b * y c * y d) * R4 a b c d :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => mul_comm _ _
      _ = 3 := lem_PR y hy
  have hQQ := lem_QQ x y hx hy
  have hQR_x := lem_QR x hx
  have hQR_y : (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
      R4 a b c d * Q4 y a b c d) = 42 := by
    calc
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, R4 a b c d * Q4 y a b c d
          = ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, Q4 y a b c d * R4 a b c d :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => mul_comm _ _
      _ = 42 := lem_QR y hy
  have hRR := lem_RR
  have hexp : ∀ a b c d : Fin 5,
      T4 x a b c d * T4 y a b c d =
        (x a * x b * x c * x d) * (y a * y b * y c * y d)
        + (-1 / 9 : ℝ) * ((x a * x b * x c * x d) * Q4 y a b c d)
        + (1 / 63 : ℝ) * ((x a * x b * x c * x d) * R4 a b c d)
        + (-1 / 9 : ℝ) * (Q4 x a b c d * (y a * y b * y c * y d))
        + (1 / 81 : ℝ) * (Q4 x a b c d * Q4 y a b c d)
        + (-1 / 567 : ℝ) * (Q4 x a b c d * R4 a b c d)
        + (1 / 63 : ℝ) * (R4 a b c d * (y a * y b * y c * y d))
        + (-1 / 567 : ℝ) * (R4 a b c d * Q4 y a b c d)
        + (1 / 3969 : ℝ) * (R4 a b c d * R4 a b c d) := by
    intro a b c d
    dsimp only [T4]
    ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hPP, hPQ_xy, hPR_x, hPQ_yx, hQQ, hQR_x, hPR_y, hQR_y, hRR]
  ring

theorem Conjectures.AiFoundations.AttentionAntipodalCapacity : (by
  classical
  exact
    ∀ n : ℕ, ∀ X : Fin n → Fin 5 → ℝ,
    let D := fun x y : Fin 5 → ℝ => ∑ l, x l * y l
    (∀ i, D (X i) (X i) = 1) →
    (∀ i j, i ≠ j → D (X i) (X j) ≤ 1/2) →
    (∀ i, ∃ j, ∀ l, X j l = -X i l) → n ≤ 40) := by
  intro n X D hnorm hdot hanti
  let opp : Fin n → Fin n := fun i => Classical.choose (hanti i)
  have hopp : ∀ i l, X (opp i) l = -X i l := fun i => Classical.choose_spec (hanti i)
  have hX_inj : ∀ i j, (∀ l, X i l = X j l) → i = j := by
    intro i j hij
    by_contra hne
    have h1 : D (X i) (X j) = 1 := by
      have := hnorm i
      dsimp only [D] at this ⊢
      simpa only [hij] using this
    have h2 : D (X i) (X j) ≤ 1 / 2 := hdot i j hne
    linarith
  have hopp_ne : ∀ i, opp i ≠ i := by
    intro i heq
    have h0 : ∀ l, X i l = 0 := by
      intro l
      have := hopp i l
      rw [heq] at this
      linarith
    have h1 : D (X i) (X i) = 0 := by
      dsimp only [D]
      exact Finset.sum_eq_zero fun l _ => by rw [h0 l, mul_zero]
    linarith [hnorm i]
  have hopp_invol : ∀ i, opp (opp i) = i := by
    intro i
    apply hX_inj
    intro l
    rw [hopp (opp i) l, hopp i l, neg_neg]
  have hD_opp : ∀ i j, D (X i) (X (opp j)) = -D (X i) (X j) := by
    intro i j
    dsimp only [D]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [hopp j l]; ring
  have heven : Even n := by
    have hcard_even : ∀ k : ℕ, ∀ s : Finset (Fin n), s.card = k →
        (∀ x ∈ s, opp x ∈ s) → Even k := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro s hs hcl
        by_cases hemp : s = ∅
        · rw [hemp, Finset.card_empty] at hs
          subst hs
          exact ⟨0, rfl⟩
        · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨a, ha⟩
          have hoa : opp a ∈ s := hcl a ha
          have hne : opp a ≠ a := hopp_ne a
          let s' := (s.erase a).erase (opp a)
          have hcard' : s'.card + 2 = k := by
            have h1 : (s.erase a).card + 1 = s.card := Finset.card_erase_add_one ha
            have hoa' : opp a ∈ s.erase a := Finset.mem_erase.mpr ⟨hne, hoa⟩
            have h2 : s'.card + 1 = (s.erase a).card := Finset.card_erase_add_one hoa'
            omega
          have hcl' : ∀ x ∈ s', opp x ∈ s' := by
            intro x hx
            have hx1 : x ≠ opp a := (Finset.mem_erase.mp hx).1
            have hx2 : x ∈ s.erase a := (Finset.mem_erase.mp hx).2
            have hx3 : x ≠ a := (Finset.mem_erase.mp hx2).1
            have hx4 : x ∈ s := (Finset.mem_erase.mp hx2).2
            have hox : opp x ∈ s := hcl x hx4
            have hox1 : opp x ≠ opp a := fun h => hx3 (by rw [← hopp_invol x, ← hopp_invol a, h])
            have hox2 : opp x ≠ a := fun h => hx1 (by rw [← hopp_invol x, h])
            exact Finset.mem_erase.mpr ⟨hox1, Finset.mem_erase.mpr ⟨hox2, hox⟩⟩
          rcases ih s'.card (by omega) s' rfl hcl' with ⟨m, hm⟩
          exact ⟨m + 1, by omega⟩
    exact hcard_even n Finset.univ (by rw [Finset.card_univ, Fintype.card_fin]) (fun x _ => Finset.mem_univ _)
  let F : ℝ → ℝ := fun t => t ^ 2 * (t ^ 2 - 1 / 4)
  have hF_off : ∀ i j, j ≠ i → j ≠ opp i → F (D (X i) (X j)) ≤ 0 := by
    intro i j h1 h2
    have hle1 : D (X i) (X j) ≤ 1 / 2 := hdot i j h1.symm
    have hne_oj : i ≠ opp j := fun h => h2 (by rw [h, hopp_invol])
    have hle2 : -D (X i) (X j) ≤ 1 / 2 := by
      rw [← hD_opp i j]
      exact hdot i (opp j) hne_oj
    have hsq : (D (X i) (X j)) ^ 2 ≤ 1 / 4 := by nlinarith
    have hsq0 : 0 ≤ (D (X i) (X j)) ^ 2 := sq_nonneg _
    dsimp only [F]
    nlinarith
  have hF_diag : ∀ i, F (D (X i) (X i)) = 3 / 4 ∧ F (D (X i) (X (opp i))) = 3 / 4 := by
    intro i
    have h1 : D (X i) (X i) = 1 := hnorm i
    have h2 : D (X i) (X (opp i)) = -1 := by rw [hD_opp i i, h1]
    dsimp only [F]
    rw [h1, h2]
    exact ⟨by norm_num, by norm_num⟩
  have hSOS2 :
      (∑ i : Fin n, ∑ j : Fin n, (5 * (D (X i) (X j)) ^ 2 - 1)) =
        5 * ∑ a : Fin 5, ∑ b : Fin 5, ((∑ i : Fin n, X i a * X i b) - (n : ℝ) / 5 * δ5 a b) ^ 2 := by
    have hA : (∑ a : Fin 5, ∑ b : Fin 5, (∑ i : Fin n, X i a * X i b) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, (D (X i) (X j)) ^ 2 := by
      have hsq : ∀ a b : Fin 5, (∑ i : Fin n, X i a * X i b) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, (X i a * X j a) * (X i b * X j b) := by
        intro a b
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hsq]
      calc
        ∑ a : Fin 5, ∑ b : Fin 5, ∑ i : Fin n, ∑ j : Fin n, (X i a * X j a) * (X i b * X j b)
            = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin 5, ∑ b : Fin 5, (X i a * X j a) * (X i b * X j b) := by
              calc
                ∑ a : Fin 5, ∑ b : Fin 5, ∑ i : Fin n, ∑ j : Fin n, (X i a * X j a) * (X i b * X j b)
                    = ∑ a : Fin 5, ∑ i : Fin n, ∑ b : Fin 5, ∑ j : Fin n, (X i a * X j a) * (X i b * X j b) :=
                      Finset.sum_congr rfl fun a _ => Finset.sum_comm
                _ = ∑ i : Fin n, ∑ a : Fin 5, ∑ b : Fin 5, ∑ j : Fin n, (X i a * X j a) * (X i b * X j b) :=
                      Finset.sum_comm
                _ = ∑ i : Fin n, ∑ a : Fin 5, ∑ j : Fin n, ∑ b : Fin 5, (X i a * X j a) * (X i b * X j b) :=
                      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
                _ = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin 5, ∑ b : Fin 5, (X i a * X j a) * (X i b * X j b) :=
                      Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i : Fin n, ∑ j : Fin n, (D (X i) (X j)) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              dsimp only [D]
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
              ring
    have hB : (∑ a : Fin 5, ∑ b : Fin 5, (∑ i : Fin n, X i a * X i b) * δ5 a b) = (n : ℝ) := by
      have h1 : ∀ a : Fin 5, (∑ b : Fin 5, (∑ i : Fin n, X i a * X i b) * δ5 a b) =
          ∑ i : Fin n, X i a * X i a := by
        intro a
        calc
          ∑ b : Fin 5, (∑ i : Fin n, X i a * X i b) * δ5 a b
              = ∑ b : Fin 5, δ5 a b * (∑ i : Fin n, X i a * X i b) :=
                Finset.sum_congr rfl fun b _ => mul_comm _ _
          _ = ∑ i : Fin n, X i a * X i a := sum_δ5_mul _ a
      simp_rw [h1]
      rw [Finset.sum_comm]
      have h2 : ∀ i : Fin n, (∑ a : Fin 5, X i a * X i a) = 1 := hnorm
      simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hC : (∑ a : Fin 5, ∑ b : Fin 5, (δ5 a b) ^ 2) = 5 := by
      have h1 : ∀ a : Fin 5, (∑ b : Fin 5, (δ5 a b) ^ 2) = 1 := by
        intro a
        have h2 : ∀ b : Fin 5, (δ5 a b) ^ 2 = δ5 a b * 1 := by
          intro b; rw [sq, δ5_sq, mul_one]
        simp_rw [h2]
        exact sum_δ5_mul _ a
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    have hexp : ∀ a b : Fin 5,
        ((∑ i : Fin n, X i a * X i b) - (n : ℝ) / 5 * δ5 a b) ^ 2 =
          (∑ i : Fin n, X i a * X i b) ^ 2
          + (-2 * (n : ℝ) / 5) * ((∑ i : Fin n, X i a * X i b) * δ5 a b)
          + ((n : ℝ) ^ 2 / 25) * (δ5 a b) ^ 2 := fun a b => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hA, hB, hC]
    have hconst : (∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ)) = (n : ℝ) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      ring
    have hL : (∑ i : Fin n, ∑ j : Fin n, (5 * (D (X i) (X j)) ^ 2 - 1)) =
        5 * (∑ i : Fin n, ∑ j : Fin n, (D (X i) (X j)) ^ 2) - (n : ℝ) ^ 2 := by
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hconst]
    rw [hL]
    ring
  have hSOS4 :
      (∑ i : Fin n, ∑ j : Fin n, ((D (X i) (X j)) ^ 4 - (2 / 3 : ℝ) * (D (X i) (X j)) ^ 2 + 1 / 21)) =
        ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, (∑ i : Fin n, T4 (X i) a b c d) ^ 2 := by
    have hsq : ∀ a b c d : Fin 5, (∑ i : Fin n, T4 (X i) a b c d) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, T4 (X i) a b c d * T4 (X j) a b c d := by
      intro a b c d
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    simp_rw [hsq]
    have h1 : ∀ (f : Fin 5 → Fin n → Fin n → ℝ),
        (∑ x : Fin 5, ∑ i : Fin n, ∑ j : Fin n, f x i j) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ x : Fin 5, f x i j := by
      intro f
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    simp_rw [h1]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact (sum4_T4_mul (X i) (X j) (hnorm i) (hnorm j)).symm
  let S2 : ℝ := ∑ a : Fin 5, ∑ b : Fin 5, ((∑ i : Fin n, X i a * X i b) - (n : ℝ) / 5 * δ5 a b) ^ 2
  let S4 : ℝ := ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, (∑ i : Fin n, T4 (X i) a b c d) ^ 2
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have hS4_nn : 0 ≤ S4 := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ => sq_nonneg _
  have hF_sum_eq : (∑ i : Fin n, ∑ j : Fin n, F (D (X i) (X j))) =
      S4 + (5 / 12 : ℝ) * S2 + (n : ℝ) ^ 2 / 28 := by
    let A4 : Fin n → Fin n → ℝ := fun i j => (D (X i) (X j)) ^ 4 - (2 / 3 : ℝ) * (D (X i) (X j)) ^ 2 + 1 / 21
    let A2 : Fin n → Fin n → ℝ := fun i j => 5 * (D (X i) (X j)) ^ 2 - 1
    have hpt : ∀ i j : Fin n, F (D (X i) (X j)) = A4 i j + (1 / 12 : ℝ) * A2 i j + 1 / 28 := by
      intro i j; dsimp only [F, A4, A2]; ring
    have hsum_A4 : (∑ i : Fin n, ∑ j : Fin n, A4 i j) = S4 := hSOS4
    have hsum_A2 : (∑ i : Fin n, ∑ j : Fin n, A2 i j) = 5 * S2 := hSOS2
    have hconst : (∑ _i : Fin n, ∑ _j : Fin n, (1 / 28 : ℝ)) = (n : ℝ) ^ 2 / 28 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    calc
      ∑ i : Fin n, ∑ j : Fin n, F (D (X i) (X j))
          = ∑ i : Fin n, ∑ j : Fin n, (A4 i j + (1 / 12 : ℝ) * A2 i j + 1 / 28) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpt i j
      _ = (∑ i : Fin n, ∑ j : Fin n, A4 i j) +
            (1 / 12 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, A2 i j) +
            (∑ _i : Fin n, ∑ _j : Fin n, (1 / 28 : ℝ)) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = S4 + (5 / 12 : ℝ) * S2 + (n : ℝ) ^ 2 / 28 := by
            rw [hsum_A4, hsum_A2, hconst]; ring
  have hrow_eq : ∀ i : Fin n,
      (∑ j : Fin n, F (D (X i) (X j))) =
        3 / 2 + ∑ j ∈ (Finset.univ.erase i).erase (opp i), F (D (X i) (X j)) := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hoi : opp i ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hopp_ne i, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hoi]
    have hd := hF_diag i
    linarith
  have hoff_le : ∀ i : Fin n,
      (∑ j ∈ (Finset.univ.erase i).erase (opp i), F (D (X i) (X j))) ≤ 0 := by
    intro i
    refine Finset.sum_nonpos fun j hj => ?_
    have h1 : j ≠ opp i := (Finset.mem_erase.mp hj).1
    have h2 : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    exact hF_off i j h2 h1
  let OffSum : ℝ := ∑ i : Fin n, ∑ j ∈ (Finset.univ.erase i).erase (opp i), F (D (X i) (X j))
  have hOff_le : OffSum ≤ 0 := Finset.sum_nonpos fun i _ => hoff_le i
  have hF_upper_eq : (∑ i : Fin n, ∑ j : Fin n, F (D (X i) (X j))) = (3 / 2 : ℝ) * (n : ℝ) + OffSum := by
    simp_rw [hrow_eq, Finset.sum_add_distrib]
    have hconst : (∑ _i : Fin n, (3 / 2 : ℝ)) = (3 / 2 : ℝ) * (n : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hconst]
  have hn_le42 : n ≤ 42 := by
    by_contra hgt
    have hn43 : (43 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 43 ≤ n by omega)
    nlinarith
  by_contra hgt40
  have hn42 : n = 42 := by
    rcases heven with ⟨m, hm⟩
    omega
  have hn_real : (n : ℝ) = 42 := by exact_mod_cast hn42
  have hS2_zero : S2 = 0 := by nlinarith
  have hOff_zero : OffSum = 0 := by nlinarith
  have hframe : ∀ a b : Fin 5, (∑ j : Fin n, X j a * X j b) = (42 / 5 : ℝ) * δ5 a b := by
    intro a b
    have hrow0 : (∑ b' : Fin 5, ((∑ i : Fin n, X i a * X i b') - (n : ℝ) / 5 * δ5 a b') ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun a' _ => Finset.sum_nonneg fun b' _ => sq_nonneg _)).mp hS2_zero a (Finset.mem_univ a)
    have hterm0 : ((∑ i : Fin n, X i a * X i b) - (n : ℝ) / 5 * δ5 a b) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun b' _ => sq_nonneg _)).mp hrow0 b (Finset.mem_univ b)
    have hsub0 : (∑ i : Fin n, X i a * X i b) - (n : ℝ) / 5 * δ5 a b = 0 := sq_eq_zero_iff.mp hterm0
    rw [hn_real] at hsub0
    linarith
  let i₀ : Fin n := ⟨0, by omega⟩
  have hrow_off0 : (∑ j ∈ (Finset.univ.erase i₀).erase (opp i₀), F (D (X i₀) (X j))) = 0 := by
    have hneg : (∑ i : Fin n, -(∑ j ∈ (Finset.univ.erase i).erase (opp i), F (D (X i) (X j)))) = 0 := by
      rw [Finset.sum_neg_distrib]
      linarith
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => neg_nonneg.mpr (hoff_le i))).mp hneg i₀ (Finset.mem_univ i₀)
    linarith
  have hoff_term0 : ∀ j : Fin n, j ≠ i₀ → j ≠ opp i₀ → F (D (X i₀) (X j)) = 0 := by
    intro j hj1 hj2
    have hneg : (∑ j' ∈ (Finset.univ.erase i₀).erase (opp i₀), -F (D (X i₀) (X j'))) = 0 := by
      rw [Finset.sum_neg_distrib, hrow_off0, neg_zero]
    have hmem : j ∈ (Finset.univ.erase i₀).erase (opp i₀) :=
      Finset.mem_erase.mpr ⟨hj2, Finset.mem_erase.mpr ⟨hj1, Finset.mem_univ j⟩⟩
    have hnn : ∀ j' ∈ (Finset.univ.erase i₀).erase (opp i₀), 0 ≤ -F (D (X i₀) (X j')) := by
      intro j' hj'
      exact neg_nonneg.mpr (hF_off i₀ j' (Finset.mem_erase.mp (Finset.mem_erase.mp hj').2).1 (Finset.mem_erase.mp hj').1)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hneg j hmem
    linarith
  have hsum_sq : (∑ j : Fin n, (D (X i₀) (X j)) ^ 2) = 42 / 5 := by
    have hrew : ∀ j : Fin n, (D (X i₀) (X j)) ^ 2 =
        ∑ a : Fin 5, ∑ b : Fin 5, X i₀ a * X i₀ b * (X j a * X j b) := by
      intro j
      dsimp only [D]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hrew]
    calc
      ∑ j : Fin n, ∑ a : Fin 5, ∑ b : Fin 5, X i₀ a * X i₀ b * (X j a * X j b)
          = ∑ a : Fin 5, ∑ b : Fin 5, ∑ j : Fin n, X i₀ a * X i₀ b * (X j a * X j b) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a : Fin 5, ∑ b : Fin 5, X i₀ a * X i₀ b * ((42 / 5 : ℝ) * δ5 a b) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [← Finset.mul_sum, hframe a b]
      _ = (42 / 5 : ℝ) * ∑ a : Fin 5, X i₀ a * X i₀ a := by
            have h1 : ∀ a : Fin 5,
                (∑ b : Fin 5, X i₀ a * X i₀ b * ((42 / 5 : ℝ) * δ5 a b)) =
                  (42 / 5 : ℝ) * (X i₀ a * X i₀ a) := by
              intro a
              calc
                ∑ b : Fin 5, X i₀ a * X i₀ b * ((42 / 5 : ℝ) * δ5 a b)
                    = ∑ b : Fin 5, δ5 a b * ((42 / 5 : ℝ) * (X i₀ a * X i₀ b)) :=
                      Finset.sum_congr rfl fun b _ => by ring
                _ = (42 / 5 : ℝ) * (X i₀ a * X i₀ a) := sum_δ5_mul _ a
            simp_rw [h1, ← Finset.mul_sum]
      _ = 42 / 5 := by
            have hn0 : (∑ a : Fin 5, X i₀ a * X i₀ a) = 1 := hnorm i₀
            rw [hn0, mul_one]
  have hnat : ∀ j : Fin n, ∃ m : ℕ, 4 * (D (X i₀) (X j)) ^ 2 = (m : ℝ) := by
    intro j
    by_cases h1 : j = i₀
    · subst h1
      refine ⟨4, ?_⟩
      rw [hnorm i₀]
      norm_num
    · by_cases h2 : j = opp i₀
      · subst h2
        refine ⟨4, ?_⟩
        rw [hD_opp i₀ i₀, hnorm i₀]
        norm_num
      · have hf0 : (D (X i₀) (X j)) ^ 2 * ((D (X i₀) (X j)) ^ 2 - 1 / 4) = 0 := hoff_term0 j h1 h2
        rcases mul_eq_zero.mp hf0 with hz | hq
        · refine ⟨0, ?_⟩
          rw [hz]
          norm_num
        · refine ⟨1, ?_⟩
          rw [Nat.cast_one]
          linarith
  choose m hm using hnat
  have htot : ((∑ j : Fin n, m j : ℕ) : ℝ) = 168 / 5 := by
    rw [Nat.cast_sum]
    calc
      ∑ j : Fin n, (m j : ℝ) = ∑ j : Fin n, 4 * (D (X i₀) (X j)) ^ 2 :=
        Finset.sum_congr rfl fun j _ => (hm j).symm
      _ = 4 * ∑ j : Fin n, (D (X i₀) (X j)) ^ 2 := by rw [← Finset.mul_sum]
      _ = 168 / 5 := by rw [hsum_sq]; norm_num
  have h5 : (5 * (∑ j : Fin n, m j) : ℕ) = 168 := by
    have hreal : ((5 * (∑ j : Fin n, m j) : ℕ) : ℝ) = (168 : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, htot]
      norm_num
    exact Nat.cast_injective hreal
  omega
