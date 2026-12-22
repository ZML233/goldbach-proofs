import Conjectures.Goldbach.RoughLeastPrimeLayerDistributionWithWindows.Defs

noncomputable section
open Finset Filter
open scoped Classical
namespace Lay


def PNT (N : ℕ) (C : ℝ) := ∀ u : ℝ, L N / 4 ≤ Real.log u → 1 ≤ u →
    cnt u ≤ C * u / L N ∧ ∀ t ∈ I, |cnt (t*u) - t*u / Real.log u| ≤ C * u / L N^2
def QD (N : ℕ) (C : ℝ) := ∀ (a b M D : ℝ) (f : ℝ → ℝ), 0 ≤ a → b ≤ 1 → 0 ≤ M → 0 ≤ D →
    peak a b f M → ls a b f D →
    |(∑ p ∈ box N a b, X N p / p * f (X N p)) - (∫ x in Set.Icc a b, f x)| ≤
      C * (M + D) / L N
def large (N : ℕ) := 2 ≤ N ∧ 1 ≤ L N ∧ L N ^ 8 ≤ (N:ℝ)
def M (N p : ℕ) := (N:ℝ) / p
def mid (N p : ℕ) (a b : ℝ → ℝ) :=
  box N (max (X N p) (a (X N p))) (min ((1-X N p)/2) (b (X N p)))
def after (p : ℕ) (Y : ℝ) := (Nat.primesLE ⌊Y⌋₊).filter (p < ·)
def nAfter (p : ℕ) (Y : ℝ) := ((after p Y).card:ℝ)
def bigger (N p : ℕ) (a b : ℝ → ℝ) := (mid N p a b).filter (p < ·)
def raw (N p : ℕ) (t : ℝ) := (Icc 1 N).filter fun n : ℕ =>
  n.minFac = p ∧ Squarefree n ∧ (n:ℝ) ≤ t*N ∧
    (n.primeFactors.card = 2 ∨ n.primeFactors.card = 3)
def approx (N p : ℕ) (W a b : ℝ → ℝ) (R : ℝ → ℝ → ℝ) (t : ℝ) :=
  W (X N p) * nAfter p (t * M N p) +
  ∑ q ∈ bigger N p a b, R (X N p) (X N q) * nAfter q (t * (M N p / q))

variable {N n p q r : ℕ} {η t : ℝ} {a b : ℝ → ℝ}

theorem large.lp (h : large N) : 0 < L N := zero_lt_one.trans_le h.2.1
theorem large.nr (h : large N) : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := h.1; omega)
theorem large.np (h : large N) : 0 < N := Nat.cast_pos.mp h.nr
theorem prime_p (h : p ∈ P N η) : p.Prime := (mem_filter.mp h).2.1
theorem pnod (h : p ∈ P N η) : ¬p ∣ N := (mem_filter.mp h).2.2.1
theorem p2 (h : p ∈ P N η) : p^2 ≤ N := (mem_filter.mp h).2.2.2.2
theorem p_lt (h : p ∈ P N η) : p < N := (mem_Ico.mp (mem_filter.mp h).1).2

theorem log_lower (h : large N) {d : ℕ} (hd : 0 < d) :
    (N:ℝ)^η ≤ d ↔ η ≤ X N d := by
  rw [X,le_div_iff₀ h.lp,L,← Real.log_rpow h.nr,Real.log_le_log_iff (by have := h.nr; positivity)
    (by positivity)]

theorem log_mono (h : large N) (hp : 0 < p) (hq : 0 < q) :
    X N p ≤ X N q ↔ p ≤ q := by
  rw [X,X,div_le_div_iff_of_pos_right h.lp,Real.log_le_log_iff (by positivity) (by positivity)]
  exact Nat.cast_le

theorem log_sq (h : large N) (hq : 0 < q) : X N q ≤ 1/2 ↔ q^2 ≤ N := by
  have hq' : (0:ℝ) < q := by positivity
  have hn := h.nr
  rw [X,div_le_iff₀ h.lp,L,show Real.log (q:ℝ) ≤ 1/2*Real.log N ↔
    2*Real.log q ≤ Real.log N by constructor <;> intro <;> linarith]
  rw [← show Real.log ((q:ℝ)^2) = 2*Real.log q by simp [Real.log_pow],Real.log_le_log_iff (by positivity) hn]
  norm_cast

theorem pX (h : large N) (hp : p ∈ P N η) : η ≤ X N p ∧ X N p ≤ 1/2 :=
  ⟨(log_lower h (prime_p hp).pos).mp (mem_filter.mp hp).2.2.2.1,(log_sq h (prime_p hp).pos).2 (p2 hp)⟩

theorem pI (h : large N) (he : 0 < η) (hp : p ∈ P N η) : X N p ∈ I :=
  ⟨he.le.trans (pX h hp).1,(pX h hp).2.trans (by norm_num)⟩

theorem logM (h : large N) (hp : 0 < p) :
    Real.log (M N p) = (1-X N p) * L N := by
  rw [M,Real.log_div h.nr.ne' (by positivity),X,sub_mul,one_mul,div_mul_cancel₀ _ h.lp.ne']
  rfl

theorem mass_pos (h : large N) (hp : 0 < p) : 0 < M N p := div_pos h.nr (by positivity)

theorem log_pair (h : large N) (hp : 0 < p) (hq : 0 < q) :
    X N q ≤ (1-X N p)/2 ↔ p*(q*q) ≤ N := by
  have hpr : (0:ℝ) < p := by positivity
  have hqr : (0:ℝ) < q := by positivity
  rw [show X N q = Real.log q / L N by rfl,div_le_iff₀ h.lp,
    show Real.log q ≤ (1-X N p)/2*L N ↔ 2*Real.log q ≤ (1-X N p)*L N by
      constructor <;> intro <;> linarith,← logM h hp,← show Real.log ((q:ℝ)^2) = 2*Real.log q by simp [Real.log_pow],
    Real.log_le_log_iff (by positivity) (mass_pos h hp),M,le_div_iff₀ hpr,sq,mul_comm]
  norm_cast

theorem mid_iff (h : large N) (hp : 0 < p) :
    q ∈ mid N p a b ↔ q.Prime ∧ p ≤ q ∧ p*(q*q) ≤ N ∧
      a (X N p) ≤ X N q ∧ X N q ≤ b (X N p) := by
  rw [mid,box,mem_filter,Nat.mem_primesLE,max_le_iff,le_min_iff]
  constructor
  · rintro ⟨⟨_,hq⟩,⟨h1,h2⟩,h3,h4⟩
    exact ⟨hq,(log_mono h hp hq.pos).mp h1,(log_pair h hp hq.pos).mp h3,h2,h4⟩
  · rintro ⟨hq,h1,h2,h3,h4⟩
    have hqN : q ≤ N := (Nat.le_mul_of_pos_right q hq.pos).trans
      ((Nat.le_mul_of_pos_left _ hp).trans h2)
    exact ⟨⟨hqN,hq⟩,⟨(log_mono h hp hq.pos).mpr h1,h3⟩,(log_pair h hp hq.pos).mpr h2,h4⟩

theorem mem_after {Y : ℝ} (hy : 0 ≤ Y) : q ∈ after p Y ↔ q.Prime ∧ p < q ∧ (q:ℝ) ≤ Y := by
  rw [after,mem_filter,Nat.mem_primesLE,Nat.le_floor_iff hy]
  tauto

end Lay
