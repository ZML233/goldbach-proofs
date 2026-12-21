import Mathlib

/-!
Pointwise triple averages. The local approximation strategy is inspired by
J. Qiu, Jump inequalities for linear multiple ergodic averages over the
integers and the primes, Hexagon 2612.03576v1, sections 2 to 5.
Only ordinary integer averages with slopes 1, 2 and 3 are needed here.
-/
noncomputable section
open Filter
open scoped Classical
namespace Triple

structure Law (α : Type) where
  ι : Type
  [fin : Fintype ι]
  mass : ι → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1
  out : ι → α

instance Law.finOut {α : Type} (P : Law α) : Fintype P.ι := P.fin

namespace Law
variable {α β : Type}

def expect (P : Law α) (f : α → ℝ) : ℝ :=
  letI := P.fin
  ∑ i, P.mass i * f (P.out i)

def support (P : Law α) : Set α := Set.range P.out

def Close (P Q : Law α) (ε : ℝ) : Prop :=
  ∀ f : α → ℝ, (∀ a, |f a| ≤ 1) → |P.expect f - Q.expect f| ≤ ε

def map (P : Law α) (f : α → β) : Law β :=
  ⟨P.ι,P.mass,P.nonneg,P.total,f ∘ P.out⟩

def prod (P : Law α) (Q : Law β) : Law (α × β) :=
  letI := P.fin
  letI := Q.fin
  ⟨P.ι × Q.ι, fun i => P.mass i.1 * Q.mass i.2,
    fun i => mul_nonneg (P.nonneg _) (Q.nonneg _), by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, Q.total, mul_one, P.total],
    fun i => (P.out i.1,Q.out i.2)⟩

def pure (a : α) : Law α :=
  ⟨Unit,fun _ => 1,fun _ => zero_le_one,by simp,fun _ => a⟩

def uniform (s : Finset α) (hs : s.Nonempty) : Law α :=
  ⟨↥s, fun _ => (s.card : ℝ)⁻¹, fun _ => by positivity, by
    have h : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
    simp [h], fun a => a.val⟩

def ofMass [Fintype α] (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (h : ∑ x, w x = 1) : Law α :=
  ⟨{x : α // w x ≠ 0}, fun x => w x, fun x => hw _, by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun x => w x ≠ 0) w] at h
    have h0 : ∑ x : {y : α // ¬ w y ≠ 0}, w x = 0 :=
      Finset.sum_eq_zero fun x _ => not_not.mp x.property
    rw [h0,add_zero] at h
    exact h, fun x => x.val⟩

def weight (P : Law α) [DecidableEq α] (a : α) : ℝ :=
  P.expect (fun x => if x = a then 1 else 0)

def shift [Add α] (P : Law α) (t : α) : Law α :=
  P.map (fun x => x + t)

def conv [Add α] (P Q : Law α) : Law α :=
  (P.prod Q).map (fun u => u.1 + u.2)
end Law

structure Box (p : ℕ) where
  Γ : Finset (ZMod p)
  w : ℝ
  pos : 0 < w
  small : w ≤ 1

namespace Box
variable {p : ℕ} [Fact p.Prime]
def phase (Γ : Finset (ZMod p)) (x : ZMod p) : ℝ :=
  (insert 0 Γ).sup' (by simp) (fun i => ‖ZMod.stdAddChar (i*x)-1‖)
def near (K : Box p) (x : ZMod p) : Prop := phase K.Γ x ≤ K.w
def cost (K : Box p) (R : ℝ) : Prop :=
  (K.Γ.card : ℝ) ≤ R ∧ Real.exp (-R) ≤ K.w
def tent (K : Box p) (x : ZMod p) : ℝ := max 0 (1 - phase K.Γ x / K.w)
def ν (K : Box p) : Law (ZMod p) :=
  Law.ofMass (fun x => K.tent x / ∑ y, K.tent y)
    (fun _ => div_nonneg (le_max_left ..) (Finset.sum_nonneg fun _ _ => le_max_left ..))
    (by
      have ht : K.tent 0 = 1 := by simp [tent, phase]
      have hp : 0 < ∑ y, K.tent y :=
        Finset.sum_pos' (fun _ _ => le_max_left ..) ⟨0, Finset.mem_univ _, ht.symm ▸ zero_lt_one⟩
      rw [← Finset.sum_div, div_self hp.ne'])
end Box

abbrev Tuple := Fin 3 → ℤ → ℝ

def Bounded (f : Tuple) : Prop := ∀ i x, |f i x| ≤ 1

def avg (f : Tuple) (i : ℤ) (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
    f 0 (i+n) * f 1 (i+2*n) * f 2 (i+3*n)

def Grid (b J : ℕ) : Finset ℕ :=
  (Finset.range (J+1)).biUnion fun j =>
    (Finset.range b).image fun k => 2^j + k*2^j/b

def Interior (i N : ℕ) : Prop :=
  i % (64 * 2^(Nat.log 2 N)) < 58 * 2^(Nat.log 2 N)

def HasJumps (D : ℕ → Prop) (ε : ℝ) (H : ℕ) (v : ℕ → ℝ) : Prop :=
  ∃ S : Finset (ℕ × ℕ), H ≤ S.card ∧
    (∀ p ∈ S, D p.1 ∧ D p.2 ∧ p.1 < p.2 ∧ ε < |v p.1-v p.2|) ∧
    (S : Set (ℕ × ℕ)).Pairwise (fun p q => p.2 < q.1 ∨ q.2 < p.1)

def FiniteJump : Prop :=
  ∀ ε η : ℝ, 0 < ε → ε ≤ 1 → 0 < η → η ≤ 1 →
  ∃ b H : ℕ, 0 < b ∧ 1 ≤ (b:ℝ)*ε ∧ 0 < H ∧
    ∀ (J : ℕ) (f : Tuple), Bounded f →
      (((Finset.range (64 * 2^J)).filter fun i =>
        HasJumps (fun N => N ∈ Grid b J ∧ Interior i N) ε H (avg f i)).card : ℝ) ≤
        η * (64 * 2^J)

abbrev Frequencies := Finset (AddChar ℤ Circle)

def SmallPhase (Γ : Frequencies) (s : ℤ) (ρ : ℝ) : Prop :=
  ∀ χ ∈ Γ, ‖(χ s : ℂ)-1‖ ≤ ρ

def Atom (R : ℝ) (f : ℤ → ℝ) : Prop :=
  (∀ z, |f z| ≤ 1) ∧ ∃ Γ : Frequencies, (Γ.card : ℝ) ≤ R ∧
  ∃ (A : Type) (P : Law A) (b₁ b₂ b₃ : A → ℤ → ℤ → ℤ → ℝ),
    (∀ a x y z, |b₁ a x y z| ≤ 1) ∧
    (∀ a x y z, |b₂ a x y z| ≤ 1) ∧
    (∀ a x y z, |b₃ a x y z| ≤ 1) ∧
    ∀ (ρ : ℝ), 0 ≤ ρ → ∀ z s₁ s₂ s₃ : ℤ,
      SmallPhase Γ s₁ ρ → SmallPhase Γ s₂ ρ → SmallPhase Γ s₃ ρ →
      |f (z+s₁+s₂+s₃) - P.expect (fun a =>
        b₁ a z s₂ s₃ * b₂ a z s₁ s₃ * b₃ a z s₁ s₂)| ≤ Real.exp R * ρ

def Structured (R : ℝ) (f : ℤ → ℝ) : Prop :=
  ∃ (c : ℝ) (g : ℤ → ℝ), |c| ≤ R ∧ Atom R g ∧ ∀ x, f x = c * g x

def LocalDetection : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ (R τ : ℝ), 2 ≤ R → 1 ≤ R * τ → τ ≤ 1 →
    ∀ (j a N : ℕ), 2^j ≤ N → N < 2^(j+1) →
    ∀ (f : Tuple) (i : Fin 3),
      (∀ x, |f i x| ≤ 2) → (∀ k, k ≠ i → ∀ x, |f k x| ≤ 1) →
      let J := Finset.Ico a (a+64*2^j)
      Real.exp (-R) * J.card ≤
        ((J.filter fun x => x < a+58*2^j ∧ τ < |avg f x N|).card : ℝ) →
      ∃ D : ℤ → ℝ, Atom (R^C) D ∧
        (τ / 2)^C * J.card ≤ ∑ x ∈ J, f i x * D x

def Sparse (b : ℕ) (T : Finset ℕ) : Prop :=
  (∀ n ∈ T, 0 < n) ∧ ∀ j : ℕ, (T.filter fun n => Nat.log 2 n = j).card ≤ b

def Segment (T S : Finset ℕ) : Prop :=
  S ⊆ T ∧ ∀ m ∈ S, ∀ n ∈ S, ∀ i ∈ T, m ≤ i → i ≤ n → i ∈ S

def Conflict (L : ℕ) (N M : ℕ → ℕ) (x y : ℕ) : Prop :=
  N y < 2^L * M x ∧ N x < 2^L * M y

def Stable (R A : ℝ) (L : ℕ) (f g : Tuple) (S : Finset ℕ) : Prop :=
  ∀ U ∈ S, ∀ a l : ℕ, U ≤ l → l ≤ 64*U →
    ∀ X : Finset ℕ, X ⊆ Finset.Ico a (a+l) →
    ∀ N M : ℕ → ℕ,
      (∀ x ∈ X, N x ∈ S ∧ M x ∈ S ∧ N x ≤ M x ∧ M x ≤ U) →
    ∀ γ : ℝ, 0 ≤ γ →
      (((X ×ˢ X).filter fun p => Conflict L N M p.1 p.2).card : ℝ)
        ≤ γ^(2^27:ℕ) * (l:ℝ)^2 →
      (∑ x ∈ X, |(avg f x (N x)-avg g x (N x)) - (avg f x (M x)-avg g x (M x))|) ≤
        (l:ℝ) * A * (γ + Real.exp (-R))

def StructuredMean : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ (R : ℝ), 2 ≤ R → ∀ b : ℕ, (b:ℝ) ≤ R →
    ∀ (T : Finset ℕ), Sparse b T → ∀ f g : Tuple,
      (∀ i, Structured R (f i)) → (∀ i, Structured R (g i)) →
    ∃ (L : ℕ) (D : Finset ℕ) (Q : Finset (Finset ℕ)),
      0 < L ∧ (L:ℝ) ≤ R^C ∧ (D.card:ℝ) ≤ R^C ∧ (Q.card:ℝ) ≤ R^C ∧
      (∀ n ∈ T, n ∈ D ∨ ∃ S ∈ Q, n ∈ S) ∧
      ∀ S ∈ Q, Segment T S ∧ Stable R (R^C) L f g S

end Triple
