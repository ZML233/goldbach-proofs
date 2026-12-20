import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.GridBounds

/-!
A single upper bound for the largest stride simultaneously leaves
space for the fine box, the density loss, and the geometric packing.
In particular the modulus enters the stride exactly once.
-/

namespace GN06.GridScale

open GN06.Segments GN06.Intersections GN06.ReuseRows GN06.GridStep
open GN06.GridBounds

variable {s k Q M ρ d : ℕ}

theorem stride_margin (Q M ρ d : ℕ) :
    strideMax Q M ρ d = M * margin Q ρ d 1 := by
  rw [strideMax_closed, margin, Nat.mul_one, Nat.mul_assoc]

theorem margin_pos (hq : 0 < Q) (hr : 0 < ρ) (d : ℕ) : 0 < margin Q ρ d 1 := by
  rw [margin, Nat.mul_one]
  exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))

theorem bit_lower (hs : 0 < s) : 16*2^s ≤ bits s :=
  Nat.le_mul_of_pos_left _ hs

theorem dim_le (hs : 0 < s) : dimension s ≤ bits s := by
  have := bit_lower hs
  have hp : 0 < 2^s := Nat.pow_pos (by decide)
  unfold dimension
  omega

theorem dim_four (hs : 0 < s) : 4 * dimension s ≤ 2^bits s := by
  have hb : s < 2^s := Nat.lt_two_pow_self
  have hh := bit_lower hs
  calc
    _ ≤ 32 * 2^s := by unfold dimension; omega
    _ = 2^(5+s) := by rw [Nat.pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem pack_factor (hs : 0 < s) :
    300*2^s*(2^s+3) ≤ 2^bits s := by
  have hb : s < 2^s := Nat.lt_two_pow_self
  have hh := bit_lower hs
  calc
    _ ≤ 300*2^s*(4*2^s) := Nat.mul_le_mul_left _ (by omega)
    _ = (300*4)*(2^s*2^s) := by ac_rfl
    _ ≤ 2^11 * (2^s*2^s) := Nat.mul_le_mul_right _ (by decide)
    _ = 2^(11+(s+s)) := by rw [Nat.pow_add, Nat.pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- The first factor pays for the dimension loss. The second
factor has exponent at least one and pays for the extra 4ρ. -/
theorem density_square (hs : 0 < s) (hq : 0 < Q) (hm : 0 < M) (hr : 0 < ρ) :
    2^dimension s * (4*ρ)^(2^bits s) ≤
      strideMax Q M ρ (bits s) * strideMax Q M ρ (bits s) := by
  have hd := bits_pos hs
  have ht : 1 ≤ 2^bits s - 1 := by
    have := (Nat.lt_two_pow_self (n := bits s))
    omega
  have hfirst : 2^dimension s ≤ M * (2*Q)^bits s :=
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (dim_le hs)).trans
      (Nat.pow_le_pow_left (by omega : 2 ≤ 2*Q) _)).trans (Nat.le_mul_of_pos_left _ hm)
  have hsecond : 4*ρ ≤ (4*ρ)^(2^bits s-1) := by
    have hh := Nat.pow_le_pow_right (by omega : 0 < 4*ρ) ht
    simpa only [Nat.pow_one] using hh
  have hbig : 4*ρ ≤ strideMax Q M ρ (bits s) := by
    rw [strideMax_closed]
    exact hsecond.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hm (Nat.pow_pos (by omega))))
  have hleft := Nat.mul_le_mul_right ((4*ρ)^(2^bits s-1)) hfirst
  rw [← strideMax_closed] at hleft
  have heq : (4*ρ)^(2^bits s) = (4*ρ)^(2^bits s-1)*(4*ρ) := by
    rw [← Nat.pow_succ, show Nat.succ (2^bits s-1) = 2^bits s by omega]
  rw [heq, ← Nat.mul_assoc]
  exact Nat.mul_le_mul hleft hbig

/-- Parameters for the common construction at scale k. -/
structure Control (s k Q M ρ : ℕ) : Prop where
  spos : 0 < s
  qpos : 0 < Q
  mpos : 0 < M
  rpos : 0 < ρ
  limit : strideMax Q M ρ (bits s) ≤ 2^(k/16)

namespace Control

variable (h : Control s k Q M ρ)

include h

theorem mod_le : M ≤ strideMax Q M ρ (bits s) := by
  rw [stride_margin]
  exact Nat.le_mul_of_pos_right _ (margin_pos h.qpos h.rpos _)

theorem margin_le : margin Q ρ (bits s) 1 ≤ strideMax Q M ρ (bits s) := by
  rw [stride_margin]
  exact Nat.le_mul_of_pos_left _ h.mpos

theorem bits_le : 2^bits s ≤ strideMax Q M ρ (bits s) := by
  apply Nat.le_trans _ h.margin_le
  rw [margin, Nat.mul_one]
  exact (Nat.pow_le_pow_left (by have := h.qpos; omega : 2 ≤ 2*Q) _).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by have := h.rpos; omega)))

theorem square : strideMax Q M ρ (bits s) * strideMax Q M ρ (bits s) ≤ 2^(k/8) := by
  apply (Nat.mul_le_mul h.limit h.limit).trans
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem dense : 2^dimension s * (4*ρ)^(2^bits s) ≤ 2^(k/8) :=
  (density_square h.spos h.qpos h.mpos h.rpos).trans h.square

theorem enough : 300*2^s*(2^s+3) * strideMax Q M ρ (bits s) ≤ copies k :=
  ((Nat.mul_le_mul_right _ ((pack_factor h.spos).trans h.bits_le)).trans h.square).trans
    (Nat.pow_le_pow_right (by decide) (Nat.div_le_self k 8))

theorem wide : 4 * dimension s * margin Q ρ (bits s) 1 ≤ 2^(3*k) :=
  ((Nat.mul_le_mul ((dim_four h.spos).trans h.bits_le) h.margin_le).trans h.square).trans
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem eight : 8 * strideMax Q M ρ (bits s) * M ≤ copies k := by
  have h₀ : 3 ≤ bits s := by
    have hp := bit_lower h.spos
    have := (Nat.pow_pos (n := s) (by decide : 0 < 2))
    omega
  have h₁ : 8 ≤ strideMax Q M ρ (bits s) :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) h₀).trans h.bits_le
  rw [Nat.mul_assoc]
  apply (Nat.mul_le_mul (h₁.trans h.limit)
    ((Nat.mul_le_mul_left _ h.mod_le).trans h.square)).trans
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem narrow_side {q : ℕ} (hq : q ≤ 2^(3*k)) :
    8 * strideMax Q M ρ (bits s) * (M*q) ≤ scale k := by
  rw [← Nat.mul_assoc]
  apply (Nat.mul_le_mul h.eight hq).trans_eq
  rw [copies, ← Nat.pow_add, scale, show k+3*k = 4*k by omega]

end Control

variable {B : AnchorBox s} {S : Segment} {C : B.ChainFor S}

theorem Control.of_ready (hr : B.Ready S k)
    (hl : strideMax B.Q B.M B.R (bits s) ≤ 2^(k/16)) :
    Control s k B.Q B.M B.R :=
  ⟨hr.spos, by have := hr.q; omega, hr.m,
    Nat.pos_of_mul_pos_right (hr.volume_pos.trans_le hr.density),hl⟩

theorem Control.narrow (h : Control s k B.Q B.M B.R) (hb : B.fine ≤ 2^(3*k)) :
    Narrow B k := h.narrow_side hb

theorem Control.cell (h : Control s k B.Q B.M B.R) (T : B.Cell C) :
    B.fine^dimension s ≤ 2^(k/8)*T.points.card :=
  ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans T.dense).trans
    (Nat.mul_le_mul_right _ h.dense)

/-- The three fields needed at the translation sieve. -/
theorem Control.room (h : Control s k B.Q B.M B.R) (hf : B.fine = 2^(3*k)) :
    2^(3*k) ≤ B.fine ∧ Narrow B k ∧
    2^dimension s * (4*B.R)^(2^bits s) ≤ 4 * 2^(k/8) :=
  ⟨hf.ge,h.narrow hf.le,h.dense.trans (Nat.le_mul_of_pos_left _ (by decide))⟩

theorem Control.ready (h : Control s k B.Q B.M B.R) (hq : 2 ≤ B.Q)
    (hg : 200*(2^s)*bits s * (2*(2^s+3)) ≤ B.Q)
    (hp : (diagram S s).Admits B.W (fun _ p => High (2^s) k p.toNat) (fun _ _ _ => True))
    (hsub : B.W ⊆ box B.M B.c B.side) (hd : B.volume ≤ B.R * B.W.card)
    (hf : B.fine = 2^(3*k)) (hside : ∀ i, B.fine ≤ B.side i) : B.Ready S k :=
  ⟨h.spos,hq,h.mpos,hg,h.enough,hp,hsub,hd,
    fun i => h.wide.trans (hf.ge.trans (hside i)),by rw [hf]; exact Nat.pow_pos (by decide),hside⟩

/-! The existing modulus bound supplies its share of the exponent. -/

theorem root_estimate {a : ℕ} (ha : a ≠ 0) (hk : 4*k ≤ k/32*a)
    (hm : M^a ≤ scale k) : M ≤ 2^(k/32) := by
  apply (Nat.pow_le_pow_iff_left ha).mp
  rw [← Nat.pow_mul]
  exact hm.trans (Nat.pow_le_pow_right (by decide) hk)

theorem modulus_le (hk : 32 ≤ k) (hm : M^100000 ≤ scale k) : M ≤ 2^(k/32) :=
  root_estimate (by decide : (100000:ℕ) ≠ 0) (by omega) hm

theorem Control.of_margin (hs : 0 < s) (hq : 0 < Q) (hm : 0 < M) (hr : 0 < ρ)
    (hm' : M ≤ 2^(k/32)) (hgap : margin Q ρ (bits s) 1 ≤ 2^(k/32)) :
    Control s k Q M ρ := by
  refine ⟨hs,hq,hm,hr,?_⟩
  rw [stride_margin]
  apply (Nat.mul_le_mul hm' hgap).trans
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem Control.of_segment {j : ℕ}
    (hold : S.Fits (2^s) j) (hj : 6 ≤ j) (hk : 32 ≤ advance j)
    (hz : 239 ≤ cut (2^s) j) (hs : 32 ≤ s)
    (hq : 0 < Q) (hm : 0 < M) (hr : 0 < ρ)
    (hm' : M ≤ (baseModulus S (2^s) j)^7)
    (hgap : margin Q ρ (bits s) 1 ≤ 2^(advance j/32)) :
    Control s (advance j) Q M ρ :=
  Control.of_margin (by omega) hq hm hr
    (modulus_le hk (enlarged_modulus hold hj hz (Nat.pow_le_pow_right (by decide) hs) hm')) hgap

/-! A fully numerical margin bound when Q and ρ have polynomial
growth in k. The degree may depend on the fixed diagram. -/

theorem square_two {u : ℕ} (hu : 4 ≤ u) : u*u ≤ 2^u := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ u hu ih =>
    have hh := Nat.mul_le_mul_right u hu
    rw [Nat.succ_mul, Nat.mul_succ, Nat.pow_succ]
    omega

theorem quotient_square {c : ℕ} (hc : 2 ≤ c) (hk : 2*c*c ≤ k) :
    k ≤ 2^(k/c) := by
  have hp : 0 < c := by omega
  have hq := (Nat.le_div_iff_mul_le hp).mpr hk
  have h₁ := Nat.mod_add_div k c
  have h₂ := Nat.mod_lt k hp
  have h₃ := Nat.mul_le_mul_left c (by omega : 1 ≤ k/c)
  have h₄ := Nat.mul_le_mul_right (k/c) hq
  rw [Nat.mul_assoc] at h₄
  rw [Nat.mul_one] at h₃
  exact Nat.le_trans (by omega) (square_two (by omega : 4 ≤ k/c))

def start (t : ℕ) : ℕ := 2*(32*(t+1))*(32*(t+1))

theorem start_le {t : ℕ} (hk : start t ≤ k) : 32 ≤ k := by
  have h := Nat.le_mul_of_pos_left (32*(t+1)) (by omega : 0 < 2*(32*(t+1)))
  exact (Nat.le_trans (by omega) h).trans hk

theorem polynomial {t : ℕ} (hk : start t ≤ k) : k^t ≤ 2^(k/32) := by
  let c := 32*(t+1)
  have hc : 2 ≤ c := by unfold c; omega
  have hl : t*32 ≤ c := by unfold c; omega
  have hb : k/c*t ≤ k/32 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 32), Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ hl).trans (Nat.div_mul_le_self _ _)
  apply (Nat.pow_le_pow_left (quotient_square hc hk) t).trans
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) hb

def degree (d p : ℕ) : ℕ := (p+1)*(d+(2^d-1))

theorem margin_polynomial {p : ℕ} (hk : 4 ≤ k) (hQ : Q ≤ k^p) (hr : ρ ≤ k^p) (d : ℕ) :
    margin Q ρ d 1 ≤ k^degree d p := by
  have h₁ : 2*Q ≤ k^(p+1) := by
    rw [Nat.pow_succ']
    exact Nat.mul_le_mul (by omega) hQ
  have h₂ : 4*ρ ≤ k^(p+1) := by
    rw [Nat.pow_succ']
    exact Nat.mul_le_mul hk hr
  rw [margin, Nat.mul_one, degree, Nat.pow_mul, Nat.pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left h₁ _) (Nat.pow_le_pow_left h₂ _)

theorem margin_small {p : ℕ} (hk : start (degree d p) ≤ k) (hQ : Q ≤ k^p) (hr : ρ ≤ k^p) :
    margin Q ρ d 1 ≤ 2^(k/32) :=
  (margin_polynomial ((by decide : 4 ≤ 32).trans (start_le hk)) hQ hr d).trans
    (polynomial hk)

theorem Control.polynomial {j p : ℕ} (hold : S.Fits (2^s) j) (hj : 6 ≤ j)
    (hz : 239 ≤ cut (2^s) j) (hs : 32 ≤ s)
    (hq : 0 < Q) (hm : 0 < M) (hr : 0 < ρ)
    (hm' : M ≤ (baseModulus S (2^s) j)^7)
    (hk : start (degree (bits s) p) ≤ advance j)
    (hQ : Q ≤ (advance j)^p) (hρ : ρ ≤ (advance j)^p) :
    Control s (advance j) Q M ρ :=
  Control.of_segment hold hj (start_le hk) hz hs hq hm hr hm' (margin_small hk hQ hρ)


end GN06.GridScale
