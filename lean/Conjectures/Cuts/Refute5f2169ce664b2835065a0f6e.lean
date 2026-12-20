import Conjectures.Cuts.Refute5f2169ce664b2835065a0f6e.Analysis
import Conjectures.Cuts.Refute5f2169ce664b2835065a0f6e.Budget
import Conjectures.Cuts.Refute5f2169ce664b2835065a0f6e.Separation

/- The character n ↦ exp(iω log n) is far from a constant, yet has
small phase changes modulo a turn at all the tested ratios. Subtract
a smooth staircase from the translated stationary phase to realize those
changes as small real numbers off the strips. The thin transition strips
control the mismatch. Wider strips suffice for all the tested pairs. -/
open Winding

set_option maxHeartbeats 2000000 in
theorem Conjectures.Cuts.Refute5f2169ce664b2835065a0f6e : ¬ (let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
∀ P : ℝ, 1 < P →
∀ (w : ℝ → ℝ) (D : ℕ → ℝ), (∀ order : ℕ, ContDiff ℝ order w) → w (1/2) = 1 →
 (∀ x ∈ Set.Ioo (0:ℝ) 1, 0 < w x) → (∀ x : ℝ, x ∉ Set.Ioo (0:ℝ) 1 → w x = 0) →
 MonotoneOn w (Set.Icc 0 (1/2)) → AntitoneOn w (Set.Icc (1/2) 1) →
 (∀ j, 0 < D j) →
∀ δ : ℝ, 0 < δ → δ < 1/2 →
∀ M : ℝ, 0 < M → ∃ C X₀ : ℝ, 0 < C ∧ 10 ≤ X₀ ∧ ∀ (X u T h ε : ℝ) (K : ℕ) (B : ℝ → ℝ),
 X₀ ≤ X → 0 < T → 0 < h → h < 1/10 → 0 ≤ ε → 4*X ≤ (K:ℝ) → (K:ℝ) ≤ X^P →
let J := Set.Icc u (u+T)
let W : ℝ → ℝ := fun y => w ((y-u)/T)
let Y : ℝ → ℝ := fun y => Real.exp (-deriv B y)
let s : ℝ → ℝ := fun y => 2*Real.pi*deriv Y y
(∀ order : ℕ, ContDiff ℝ order B) → (∀ y ∈ J, 5/7 ≤ s y ∧ s y ≤ 5/3) →
(∀ j : ℕ, 2 ≤ j → ∀ y ∈ J, |iteratedDeriv j B y| ≤ D j*X^((1:ℤ)-(j:ℤ))) →
X/2 ≤ Y u → Y (u+T) ≤ 2*X →
(∀ y ∈ J, 1/4 ≤ W y ↔ X ≤ Y y ∧ Y y ≤ (1+δ)*X) →
∀ τ : ℝ → ℝ, (∀ x ∈ Set.Icc (Y u) (Y (u+T)), τ x ∈ J ∧ Y (τ x) = x) →
let Θ : ℕ → ℝ := fun k => B (τ k) + τ k*Real.log k
∀ a : ℕ → ℂ, (∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1) →
 (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m*a n) →
let A : ℝ := ∫ u : ℝ, W u
let I : ℕ → ℂ := fun k => ∫ u : ℝ, (W u:ℂ)*e (B u+u*Real.log k)
let ρ : ℕ → ℝ := fun k => ‖I k‖/(A*Real.sqrt k)
let R := Finset.Icc ⌈X⌉₊ ⌊(1+δ)*X⌋₊
let β : ℕ → ℝ := fun k => Complex.arg (I k)
let ψ : ℕ → ℝ := fun k => Θ k-2*Real.pi*(k:ℝ)
let U := ⌈2/δ⌉₊
let Z := ∑ k ∈ Finset.Icc 1 K, ρ k
0 < Z → (∀ k ∈ R, 0 < ρ k ∧ |Complex.arg (e (β k-Θ k+Real.pi/4))| ≤ ε) →
let mis := (∑ k ∈ Finset.Icc 1 K, ρ k*‖a k-e (β k)‖^2)/Z
let cost := (1/δ+Real.log X)*mis*δ*X/h^2
let ok : Finset ℕ → ℕ → Prop := fun S k => k ∈ R ∧ k ∉ S ∧ ‖a k-e (β k)‖ ≤ h
let inc : ℝ → Finset ℕ → ℝ → Prop := fun σ S M =>
  (S.card:ℝ) ≤ M*cost ∧ ∀ j ∈ Finset.Icc U (U+⌈Real.log X⌉₊), ∀ m : ℕ,
   ok S (j*m) → ok S ((j+1)*m) →
   |ψ ((j+1)*m)-ψ (j*m)-σ*Real.log (1+1/(j:ℝ))| ≤ M*(h+ε)
∀ (σ : ℝ) (S : Finset ℕ), inc σ S M →
  ∃ (b : ℝ) (E : Finset ℕ), (E.card:ℝ) ≤ C*cost ∧
    ∀ k ∈ R, k ∉ E → |Complex.arg (e (β k-σ*Real.log k-b))| ≤ C*(h+ε)) := by
  intro claim
  obtain ⟨D,hD,hfamily⟩ := family
  obtain ⟨H,hH⟩ := analytic D hD
  obtain ⟨C,X₀,hC,_,hmain⟩ := claim 2 (by norm_num) win D win_smooth win_mid win_pos win_zero
    win_inc win_dec hD (1/4) (by norm_num) (by norm_num) 20 (by norm_num)
  obtain ⟨N,L,ω,r,s,hs,hf,hL,hsmall⟩ :=
    hfamily (max (max H X₀) (max 100000 (100000*C)))
  obtain ⟨hl,hu⟩ := max_le_iff.mp hL
  obtain ⟨hl₁,hl₂⟩ := max_le_iff.mp hl
  have hcr : 100000*C*r ≤ 1 := by
    apply le_trans _ hsmall
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) s.rp.le
  have est := hH s hs hf hl₁
  obtain ⟨h,hp,hr,ht,hcost⟩ := choose_h s hs est
  have hK : 4*(N:ℝ) ≤ ((4*N:ℕ):ℝ) := by push_cast; exact le_rfl
  have hK' : ((4*N:ℕ):ℝ) ≤ (N:ℝ)^(2:ℝ) := by
    rw [Real.rpow_two]
    push_cast
    nlinarith [s.xl]
  have hinc := hmain N (start N ω) (width N) h r (4*N) (B N L ω)
    (hl₂.trans s.lx) (width_pos s.xp) hp ht s.rp.le hK hK' (B_smooth N L ω)
    (speed s.xp hs) hf (edges s).1 (edges s).2 (win_scan s hs)
    (invY N L ω) (inv_spec s.xp L ω) (twist ω) (fun _ _ => e_norm _) (twist_mul ω)
    (total_pos s est) (est.angle s) 0 (strips N ω r)
  have hcard : ((strips N ω r).card:ℝ) ≤
      20*((1/(1/4) + Real.log N) * mismatch N L ω * (1/4) * N / h^2) := by
    rw [hcost]
    exact paid_strips s
  have hstep (j : ℕ) (hj : j ∈ Finset.Icc ⌈(2:ℝ)/(1/4)⌉₊
      (⌈(2:ℝ)/(1/4)⌉₊ + ⌈Real.log N⌉₊)) (m : ℕ)
      (ha : j*m ∈ core N ∧ j*m ∉ strips N ω r ∧ discrepancy N L ω (j*m) ≤ h)
      (hb : (j+1)*m ∈ core N ∧ (j+1)*m ∉ strips N ω r ∧ discrepancy N L ω ((j+1)*m) ≤ h) :
      |(theta N L ω ((j+1)*m)-2*Real.pi*↑((j+1)*m)) -
        (theta N L ω (j*m)-2*Real.pi*↑(j*m)) - 0*Real.log (1+1/(j:ℝ))| ≤ 20*(h+r) := by
    rw [show ⌈(2:ℝ)/(1/4)⌉₊ = 8 by norm_num] at hj
    rw [zero_mul,sub_zero]
    exact (increments s hs j m hj ha.1 ha.2.1 hb.1 hb.2.1).trans (by linarith [s.rp])
  obtain ⟨b,E,he,hclose⟩ := hinc ⟨hcard,hstep⟩
  apply obstruction s hs est (max_le_iff.mp hu).1 hC hcr hr b E
  · rw [← hcost]
    exact he
  intro k hk ho
  have hβ : |Complex.arg (e (beta N L ω k - 0*Real.log k - b))| ≤ C*(h+r) :=
    hclose k hk ho
  rwa [zero_mul,sub_zero] at hβ
