import Conjectures.Erdos.P1174.Layers

namespace E1174

structure Hist (H : Type) where
  r : H → H → Prop
  wf : WellFounded r
  tag : H → H → ℕ
  trans : ∀ {s t h}, r s t → r t h → r s h
  split : ∀ {h k}, h ≠ k → ¬ r h k → ¬ r k h →
    ∃ t, r t h ∧ r t k ∧ tag h t ≠ tag k t
  tiny : ∀ S : Set H, (∀ h ∈ S, ∀ k ∈ S, h ≠ k → r h k ∨ r k h) → S.Countable
  repeatColor : ∀ f : H → ℕ, ∃ (s : ℕ → H) (c : ℕ),
    (∀ n m : ℕ, n < m → r (s n) (s m)) ∧
    (∀ n, f (s n) = c) ∧ (∀ n t, r t (s n) → tag (s n) t = f t)

structure Blocks (H I J : Type) [LinearOrder I] [LinearOrder J] where
  b : I → J
  p : I → H → J
  q : I → H → I → ℕ
  earlier : ∀ {x y}, b x < b y → x < y
  cover : ∀ (P : H → J) (Z : H → I → ℕ), ∃ y : I,
    (∀ h, P h < b y) ∧ (∀ h, p y h = P h) ∧
    ∀ t v, b v < b y → q y t v = Z t v

abbrev Action (H I : Type) := H × (H → I → ℕ)

variable {H I J : Type} [LinearOrder I] [LinearOrder J]

def meets (T : Hist H) (B : Blocks H I J) (x : I) (a : Action H I) (y : I) : Prop :=
  B.b x < B.b y ∧ B.p y a.1 = B.b x ∧
  ∀ t, T.r t a.1 → (∀ v, B.b v < B.b y → B.q y t v = a.2 t v) ∧
    a.2 t y = T.tag a.1 t

end E1174
