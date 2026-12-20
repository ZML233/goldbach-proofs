import Mathlib
import Conjectures.BenGreen.U4Indexed.Finish

namespace Conjectures.BenGreen.U4Sumset

open scoped Classical Pointwise
open Finset
open Conjectures.BenGreen.U4Cubic.Middle
open Conjectures.BenGreen.U4Indexed

noncomputable section

def Prem (m : ℕ) (H : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ n : ℕ,
    let V := Fin n → ZMod p
    let N := (p : ℝ) ^ n
    let dif := fun D : Finset V =>
      (D ×ˢ D).image (fun z => z.1 - z.2)
    ∀ (D : Finset V) (a d : ℝ),
    D.Nonempty → 0 ≤ a → 0 ≤ d →
    N * (p : ℝ) ^ (-a) ≤ D.card →
    ((dif D).card : ℝ) ≤ (p : ℝ) ^ d * D.card →
    ∃ U : Submodule (ZMod p) V,
      ((n - Module.finrank (ZMod p) U : ℕ) : ℝ) ≤
        H * (1 + a + Real.log p * (1 + d)) ∧
      (∀ v ∈ U, ∃ x y : Fin m → V,
        (∀ i, x i ∈ D ∧ y i ∈ D) ∧
        v = ∑ i, (x i - y i))

abbrev Pt (p n : ℕ) := V p n × V p n

abbrev Tri (G : Type) := G × G × G

abbrev Word (m : ℕ) (G : Type) :=
  Fin m → Tri G × Tri G

def tri {G : Type} [AddCommGroup G] (z : Tri G) :=
  z.1 + z.2.1 - z.2.2

def total {m : ℕ} {G : Type} [AddCommGroup G]
    (w : Word m G) :=
  ∑ i, (tri (w i).1 - tri (w i).2)

def within {G : Type} (T : Finset G) (z : Tri G) : Prop :=
  z.1 ∈ T ∧ z.2.1 ∈ T ∧ z.2.2 ∈ T

def words (m : ℕ) {G : Type}
    [AddCommGroup G] [Fintype G]
    (T : Finset G) (z : G) :=
  (univ : Finset (Word m G)).filter fun w =>
    total w = z ∧
    ∀ i, within T (w i).1 ∧ within T (w i).2

variable {p n : ℕ} [Fact p.Prime]

def Small (T : Finset (Pt p n)) (q : ℝ) : Prop :=
  0 ≤ q ∧
  2 ≤ (p : ℝ) ^ q ∧
  (p : ℝ) ^ (-q) * (p : ℝ) ^ n ≤ T.card ∧
  (T.card : ℝ) ≤ (p : ℝ) ^ n ∧
  ((T + T).card : ℝ) ≤ (p : ℝ) ^ q * (p : ℝ) ^ n

def Popular : Prop :=
  ∀ (m p n : ℕ) [Fact p.Prime],
    1 ≤ m → 5 ≤ p →
    ∀ (T : Finset (Pt p n)) (q : ℝ), Small T q →
    ∃ D ⊆ T, (T.card : ℝ) ≤ 2 * D.card ∧
      ∀ z ∈ m • D - m • D,
        (p : ℝ) ^ (-(30 * (m : ℝ) * q)) *
          (((p : ℝ) ^ n) ^ (6 * m) / (p : ℝ) ^ n) ≤
            (words m T z).card

def cut (m p : ℕ) (H q : ℝ) :=
  2 * q + H * (2 + (12 * (m : ℝ) + 1) * q +
    Real.log p * (1 + 5 * q))

def Model : Prop :=
  ∀ (m : ℕ) (H : ℝ), 1 ≤ m → 0 < H → Prem m H →
    ∀ (p n : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ (T D : Finset (Pt p n)) (q : ℝ),
    Small T q → D ⊆ T →
    (T.card : ℝ) ≤ 2 * D.card →
    ∃ U : Submodule (ZMod p) (Pt p n),
      (p : ℝ) ^ (-cut m p H q) * (p : ℝ) ^ n ≤
        Fintype.card U ∧
      ∀ z ∈ U, z ∈ m • D - m • D

def scale (m : ℕ) (H : ℝ) :=
  (m : ℝ) * (1 + H)

def budget (m p : ℕ) (H a q : ℝ) :=
  bill p (scale m H) a q

variable {f : V p n → ℂ} {d a b : ℝ}
  {P : Packet f d a}

structure Book (P : Packet f d a) (b : ℝ) where
  I : Type
  s : ℝ
  pos : 0 < s
  mass :
    (p : ℝ) ^ (-b) * (p : ℝ) ^ n ≤ P.H.card
  U : V p n → Submodule (ZMod p) (V p n)
  large :
    ∀ h ∈ P.H,
      (p : ℝ) ^ (-b) * (p : ℝ) ^ n ≤ Fintype.card (U h)
  L : V p n → Mat p n
  menu : V p n → Finset I
  cap :
    ∀ x, ((menu x).card : ℝ) ≤ (p : ℝ) ^ b * s
  A : I → Mat p n
  c : I → V p n
  r : V p n → V p n → Finset I
  sub :
    ∀ h ∈ P.H, ∀ x, r h x ⊆ menu x
  many :
    ∀ h ∈ P.H, ∀ x ∈ U h,
      (p : ℝ) ^ (-b) * s ≤ (r h x).card
  eqn :
    ∀ h ∈ P.H, ∀ x, ∀ i ∈ r h x,
      A i h + c i = L h x
  E : V p n → Finset (V p n)
  size :
    ∀ h ∈ P.H, ((E h).card : ℝ) ≤ (p : ℝ) ^ b
  mem :
    ∀ h ∈ P.H, ∀ x, ∀ i ∈ r h x,
      L h x - P.M h x ∈ E h

def Build : Prop :=
  Popular → Model →
  ∀ (m : ℕ) (H : ℝ),
  1 ≤ m → 0 < H → Prem m H →
  ∀ (p n : ℕ) [Fact p.Prime], 5 ≤ p →
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
  ∀ (f : V p n → ℂ)
    (P : Packet f (δ / 2) (cost Q₀ δ)),
    Nonempty (Book P
      (budget m p H (cost Q₀ δ) (bits p δ)))

def support (B : Book P b) (x : V p n) (i : B.I) :=
  P.H.filter fun h => i ∈ B.r h x

def Selected (B : Book P b) (h : V p n) : Prop :=
  h ∈ P.H ∧
  avg univ (fun x : B.U h =>
    avg (B.r h x) (fun i =>
      loss p n (support B x i))) ≤ 10 * b ∧
  avg univ (fun x : B.U h =>
    avg univ (fun y : B.U h =>
      avg (B.r h x) (fun i =>
        avg (B.r h y) (fun j =>
          avg (B.r h (x.val + y.val)) (fun k =>
            rk (B.A i + B.A j - B.A k)))))) ≤ 10 * b

def Probe : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ (f : V p n → ℂ) (d a b : ℝ)
      (P : Packet f d a),
    1 ≤ b → ∀ B : Book P b, ∃ h, Selected B h

def RecoverFit : Prop :=
  ∀ K : ℝ, 0 < K → rankBound K →
  ∀ (p n : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ (f : V p n → ℂ) (d a b w : ℝ)
      (P : Packet f d a),
    1 ≤ b → (100 + 100 * K) * b ≤ w →
    ∀ (B : Book P b) (h : V p n), Selected B h →
      Nonempty (Fit P.H P.M w (6 * w))

theorem assemble
    (pop : Popular)
    (model : Model)
    (build : Build)
    (probe : Probe)
    (recover : RecoverFit) :
    ∀ (m : ℕ) (H : ℝ),
    1 ≤ m → 0 < H → Prem m H →
    ∃ K : ℝ, 0 < K ∧
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ) (f : V p n → ℂ),
    (∀ x, ‖f x‖ ≤ 1) →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    δ ^ 16 ≤ u4 f →
    cubic f (c * δ ^ (K * Real.log p)) := by
  intro m H hm hH hyp
  obtain ⟨K, hK, hr⟩ := rank_available
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  let C := (100 + 100 * K) * scale m H
  have hs : 1 ≤ scale m H :=
    one_le_mul_of_one_le_of_one_le hm' (by linarith)
  have hC : 0 < C :=
    mul_pos (by linarith) (by linarith)
  refine ⟨rate C, by unfold rate; positivity, ?_⟩
  intro p _ hp
  have hp0 : 0 < (p : ℝ) :=
    Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  refine ⟨(p : ℝ) ^ (-(rate C * Real.log p)),
    by positivity, ?_⟩
  intro n f hf δ hd hd' hu
  obtain ⟨P⟩ :=
    Conjectures.BenGreen.U4Cubic.MiddleExtract.extract
      Conjectures.BenGreen.U4Cubic.MiddleFourth.fourth
      p hp n f hf δ Q₀ hd hd'
      (by norm_num [Q₀]) quad0 hu
  let a := cost Q₀ δ
  let q := bits p δ
  let b := budget m p H a q
  have he : 1 / 2 ≤ ell δ := by
    unfold ell
    linarith [Real.log_two_gt_d9,
      Real.log_nonneg ((one_le_div hd).mpr hd')]
  have ha : 1 ≤ a := by
    unfold a cost Q₀
    linarith
  have hl := Real.log_pos (show (1 : ℝ) < p by
    exact_mod_cast (show 1 < p by omega))
  have hq : 0 ≤ q :=
    div_nonneg (by linarith) hl.le
  have hq1 : 0 ≤ 1 + q := by linarith
  have hb : 1 ≤ b :=
    one_le_mul_of_one_le_of_one_le hs
      (by linarith [mul_nonneg hl.le hq1])
  have hw : (100 + 100 * K) * b ≤ width p C a q := by
    unfold width bill C b budget
    unfold bill
    linarith only [ha]
  obtain ⟨B⟩ :=
    build pop model m H hm hH hyp p n hp δ hd hd' f P
  obtain ⟨h, hh⟩ :=
    probe p n hp f _ a b P hb B
  obtain ⟨F⟩ :=
    recover K hK hr p n hp f _ a b _ P hb hw B h hh
  exact Conjectures.BenGreen.U4Indexed.finish C hC p hp n f hf δ hd hd' P F

end

end Conjectures.BenGreen.U4Sumset
