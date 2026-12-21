import Conjectures.ArxivProblems.PointwiseThree.Common
import Conjectures.ArxivProblems.PointwiseThree.LawTools

noncomputable section
open Filter
open scoped Classical
namespace Triple

namespace Mean4

/- The integer kernel and cancellation steps use the strategy of Qiu,
Hexagon 2612.03576v1, Section 4. We replace lattice sampling by
short representatives selected by a packing argument. -/
def lam (R : ℝ) : ℝ := Real.exp (-((2:ℝ)^30 * R))

def distB (Γ : Frequencies) (t : ℤ) : ℝ :=
  (↑(Γ.sup (fun χ => ‖(χ t : ℂ) - 1‖₊)) : ℝ)

def steps (Γ : Frequencies) (l : ℝ) : ℝ :=
  18 * (17:ℝ)^(2*Γ.card) / l

def rho (Γ : Frequencies) (l : ℝ) : ℝ := l / (6080 * steps Γ l)

def width (Γ : Frequencies) (l : ℝ) (m : ℕ) : ℝ :=
  (l^2 / 48) / (320 * steps Γ l)^(m+1)

def zeta (Γ : Frequencies) (l : ℝ) : ℝ := width Γ l 18 / (40 * steps Γ l)

def Represents (Γ : Frequencies) (M U : ℕ) (l : ℝ) (r : ℤ → ℤ) : Prop :=
  r 0 = 0 ∧ ∀ v : ℤ, |v| ≤ 16*(U:ℤ) →
    |(r v:ℝ)| ≤ rho Γ l * M ∧ distB Γ (v-r v) ≤ zeta Γ l

def AtomAt (Γ : Frequencies) (R : ℝ) (f : ℤ → ℝ) : Prop :=
  (∀ z, |f z| ≤ 1) ∧
  ∃ (A : Type) (P : Law A) (b₁ b₂ b₃ : A → ℤ → ℤ → ℤ → ℝ),
    (∀ a x y z, |b₁ a x y z| ≤ 1) ∧
    (∀ a x y z, |b₂ a x y z| ≤ 1) ∧
    (∀ a x y z, |b₃ a x y z| ≤ 1) ∧
    ∀ (ρ : ℝ), 0 ≤ ρ → ∀ z s₁ s₂ s₃ : ℤ,
      SmallPhase Γ s₁ ρ → SmallPhase Γ s₂ ρ → SmallPhase Γ s₃ ρ →
      |f (z+s₁+s₂+s₃) - P.expect (fun a =>
        b₁ a z s₂ s₃ * b₂ a z s₁ s₃ * b₃ a z s₁ s₂)| ≤ Real.exp R * ρ

structure KernelFamily (M U : ℕ) (lam : ℝ) where
  ϑ : Law ℤ
  ν : ℕ → Law ℤ
  μ : ℕ → ℕ → Law ℤ
  split : ∀ (m N : ℕ), m < 18 → M ≤ N → N ≤ U →
    μ m N = (ν m).conv (μ (m+1) N)
  shiftϑ : ∀ (m N : ℕ), m ≤ 18 → M ≤ N → N ≤ U →
    ∀ t ∈ (μ m N).support, (ϑ.shift t).Close ϑ (2*lam)
  shiftμ : ∀ (m N N' : ℕ), m < 18 → M ≤ N → N ≤ U → M ≤ N' → N' ≤ U →
    (N':ℝ) ≤ lam * N → ∀ t ∈ (μ (m+1) N').support,
    ((μ m N).shift t).Close (μ m N) (6*lam)

structure Rebuild (Γ : Frequencies) (M U : ℕ) (lam : ℝ) where
  K : KernelFamily M U lam
  p : ℤ → ℤ
  p_zero : p 0 = 0
  small : ∀ N : ℕ, M ≤ N → N ≤ U → ∀ τ ∈ (K.μ 0 N).support,
    ∀ u₂ ∈ K.ϑ.support, ∀ u₃ ∈ K.ϑ.support, ∀ Y : ℤ, |Y| ≤ 16 * (U:ℤ) →
    ∀ i : ℤ, 1 ≤ i → i ≤ 3 →
      SmallPhase Γ (i * ((τ-u₂-u₃)+p Y)) (3*lam^2) ∧
      SmallPhase Γ (i * (u₂+p Y)) (3*lam^2) ∧
      SmallPhase Γ (i * (u₃+p Y)) (3*lam^2)
  law : ∀ N : ℕ, M ≤ N → N ≤ U →
    ∀ Y₁ Y₂ Y₃ : ℤ → ℤ,
      (∀ y ∈ Finset.Icc (1:ℤ) U, Y₁ y + Y₂ y + Y₃ y = y ∧
        |Y₁ y| ≤ 16 * (U:ℤ) ∧ |Y₂ y| ≤ 16 * (U:ℤ) ∧ |Y₃ y| ≤ 16 * (U:ℤ)) →
    ∀ F : ℤ → ℝ, (∀ z, |F z| ≤ 1) →
      |(U:ℝ)⁻¹ * (∑ y ∈ Finset.Icc (1:ℤ) U,
        (K.μ 0 N).expect (fun τ => F (y+p (Y₁ y)+p (Y₂ y)+p (Y₃ y)+τ))) -
        (N:ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1:ℤ) N, F n| ≤ 4*lam

/- Parameters for the integer averaging kernels in the stability argument
of section 4 of the cited manuscript. -/
theorem lam_pos (R : ℝ) : 0 < lam R := Real.exp_pos _

theorem lam_small {R : ℝ} (hR : 2 ≤ R) : lam R ≤ 1/100 := by
  rw [lam, Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  linarith [Real.add_one_le_exp ((2:ℝ)^30 * R)]

theorem lam_le {R : ℝ} (hR : 2 ≤ R) : lam R ≤ Real.exp (-R) ^ (2^27:ℕ) := by
  rw [lam, ← Real.exp_nat_mul, Real.exp_le_exp]
  push_cast
  linarith

theorem steps_ge (Γ : Frequencies) {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1/100) :
  1 ≤ steps Γ l := by
  rw [steps, le_div_iff₀ hl]
  have h : 1 ≤ (17:ℝ)^(2*Γ.card) := one_le_pow₀ (by norm_num)
  linarith

theorem rho_range (Γ : Frequencies) {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1/100) :
  0 < rho Γ l ∧ rho Γ l ≤ 1 := by
  have h := steps_ge Γ hl hl'
  have hj : 0 < steps Γ l := zero_lt_one.trans_le h
  unfold rho
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem zeta_range (Γ : Frequencies) {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1/100) :
  0 < zeta Γ l ∧ zeta Γ l ≤ 1 := by
  have h := steps_ge Γ hl hl'
  have hj : 0 < steps Γ l := zero_lt_one.trans_le h
  have hw : 1 ≤ (320 * steps Γ l)^(18+1) := one_le_pow₀ (by linarith)
  unfold zeta width
  refine ⟨by positivity, ?_⟩
  apply div_le_one_of_le₀ _ (by positivity)
  refine le_trans ?_ (show 1 ≤ 40 * steps Γ l by linarith)
  rw [div_le_iff₀ (by positivity)]
  have hll : l^2 ≤ 1 := pow_le_one₀ hl.le (by linarith)
  rw [one_mul]
  exact le_trans (by linarith only [hll] : l^2 / 48 ≤ 1) hw

/- The chordal distance works on the full integer line. Along with the time
coordinate, its real and imaginary coordinates give a finite covering bound.
These integer tents replace the lattice step of Qiu, Hexagon 2612.03576v1 §4. -/

theorem distB_nonneg (Γ : Frequencies) (t : ℤ) : 0 ≤ distB Γ t :=
  NNReal.coe_nonneg _

theorem distB_le (Γ : Frequencies) (t : ℤ) {a : ℝ} (ha : 0 ≤ a) :
    distB Γ t ≤ a ↔ SmallPhase Γ t a := by
  change (Γ.sup (fun χ => ‖(χ t : ℂ) - 1‖₊) ≤ ⟨a, ha⟩) ↔ _
  exact Finset.sup_le_iff

theorem distB_zero (Γ : Frequencies) : distB Γ 0 = 0 := by
  refine le_antisymm ((distB_le Γ 0 le_rfl).2 ?_) (distB_nonneg Γ 0)
  intro χ _
  simp

private theorem geomChord (χ : AddChar ℤ Circle) (s t : ℤ) :
    ‖(χ (s-t) : ℂ)-1‖ = ‖(χ s : ℂ)-(χ t : ℂ)‖ := by
  have h : (χ (s-t) : ℂ) * (χ t : ℂ) = (χ s : ℂ) := by
    rw [← Circle.coe_mul, ← χ.map_add_eq_mul, sub_add_cancel]
  calc
    _ = ‖((χ (s-t) : ℂ)-1)*(χ t : ℂ)‖ := by rw [norm_mul, Circle.norm_coe, mul_one]
    _ = _ := by rw [sub_mul, h, one_mul]

private theorem geomPhase (Γ : Frequencies) (t : ℤ) : SmallPhase Γ t (distB Γ t) :=
  (distB_le Γ t (distB_nonneg Γ t)).1 le_rfl

theorem distB_neg (Γ : Frequencies) (t : ℤ) : distB Γ (-t) = distB Γ t := by
  have aux (s : ℤ) : distB Γ (-s) ≤ distB Γ s := by
    refine (distB_le Γ _ (distB_nonneg Γ s)).2 ?_
    intro χ hχ
    rw [← zero_sub s, geomChord, χ.map_zero_eq_one, Circle.coe_one, norm_sub_rev]
    exact geomPhase Γ s χ hχ
  exact le_antisymm (aux t) (by simpa using aux (-t))

theorem distB_add (Γ : Frequencies) (s t : ℤ) : distB Γ (s+t) ≤ distB Γ s + distB Γ t := by
  refine (distB_le Γ _ (add_nonneg (distB_nonneg Γ s) (distB_nonneg Γ t))).2 ?_
  intro χ hχ
  have h := geomPhase Γ s χ hχ
  rw [← add_sub_cancel_right s t, geomChord, add_sub_cancel_right] at h
  rw [← dist_eq_norm]
  refine (dist_triangle _ (χ t : ℂ) _).trans ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact add_le_add h (geomPhase Γ t χ hχ)

private def geomBin (R b x : ℝ) : Fin (⌊2*R/b⌋₊+1) :=
  ⟨min ⌊(x+R)/b⌋₊ ⌊2*R/b⌋₊, Nat.lt_succ_of_le (min_le_right ..)⟩

private theorem geomBin_le {R b x y : ℝ} (hb : 0 < b) (hx : |x| ≤ R) (hy : |y| ≤ R)
    (he : geomBin R b x = geomBin R b y) : |x-y| ≤ b := by
  have bound (z : ℝ) (hz : |z| ≤ R) :
      (geomBin R b z).val = ⌊(z+R)/b⌋₊ := by
    apply min_eq_left
    exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [(abs_le.mp hz).2]) hb.le)
  have he' := congrArg Fin.val he
  rw [bound x hx, bound y hy] at he'
  have hx₀ := Nat.floor_le (div_nonneg (show 0 ≤ x+R by linarith [(abs_le.mp hx).1]) hb.le)
  have hy₀ := Nat.floor_le (div_nonneg (show 0 ≤ y+R by linarith [(abs_le.mp hy).1]) hb.le)
  have hx₁ := Nat.lt_floor_add_one ((x+R)/b)
  have hy₁ := Nat.lt_floor_add_one ((y+R)/b)
  rw [he'] at hx₀ hx₁
  rw [le_div_iff₀ hb] at hx₀ hy₀
  rw [div_lt_iff₀ hb] at hx₁ hy₁
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private def geomCode (R b : ℝ) (u : ℂ) :=
  (geomBin R b u.re, geomBin R b u.im)

private theorem geomCode_le {R b : ℝ} {u v : ℂ} (hb : 0 < b) (hu : ‖u‖ ≤ R)
    (hv : ‖v‖ ≤ R) (he : geomCode R b u = geomCode R b v) : ‖u-v‖ ≤ 2*b := by
  have hre := geomBin_le hb ((Complex.abs_re_le_norm u).trans hu)
    ((Complex.abs_re_le_norm v).trans hv) (congrArg Prod.fst he)
  have him := geomBin_le hb ((Complex.abs_im_le_norm u).trans hu)
    ((Complex.abs_im_le_norm v).trans hv) (congrArg Prod.snd he)
  rw [two_mul]
  simpa only [Complex.sub_re, Complex.sub_im] using
    (Complex.norm_le_abs_re_add_abs_im (u-v)).trans (add_le_add hre him)

theorem packing (Γ : Frequencies) {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1)
    (E : Finset ℤ) (h : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → z < distB Γ (x-y)) :
    (E.card : ℝ) ≤ (10/z)^(2*Γ.card) := by
  let c := fun (x : ↥E) (χ : ↥Γ) => geomCode 1 (z/4) ((χ.val x.val : Circle) : ℂ)
  have hi : Function.Injective c := by
    intro x y he
    apply Subtype.ext
    by_contra hne
    apply not_le_of_gt (h _ x.property _ y.property hne)
    apply (distB_le Γ _ hz.le).2
    intro χ hχ
    rw [geomChord]
    exact (geomCode_le (R := 1) (b := z/4) (by positivity) (Circle.norm_coe _).le
      (Circle.norm_coe _).le (congrFun he ⟨χ,hχ⟩)).trans (by linarith)
  have hc := Fintype.card_le_of_injective c hi
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe, Fintype.card_prod,
    Fintype.card_fin, ← sq, ← pow_mul] at hc
  have hz₀ : (0:ℝ) ≤ 2*1/(z/4) := by positivity
  have hb : ((⌊(2:ℝ)*1/(z/4)⌋₊+1 : ℕ) : ℝ) ≤ 10/z := by
    push_cast
    have hh := Nat.floor_le hz₀
    apply le_trans (add_le_add_left hh 1)
    field_simp
    linarith
  exact le_trans (by exact_mod_cast hc :
    (E.card : ℝ) ≤ ((⌊(2:ℝ)*1/(z/4)⌋₊+1 : ℕ) : ℝ)^(2*Γ.card))
    (pow_le_pow_left₀ (by positivity) hb _)

private def geomD (Γ : Frequencies) (H a : ℝ) (x : ℤ) :=
  max (|(x:ℝ)|/H) (distB Γ x/a)

private theorem geomD_le {Γ : Frequencies} {H a : ℝ} {x : ℤ} {r : ℝ}
    (hH : 0 < H) (ha : 0 < a) :
    geomD Γ H a x ≤ r ↔ |(x:ℝ)| ≤ r*H ∧ distB Γ x ≤ r*a := by
  rw [geomD, max_le_iff, div_le_iff₀ hH, div_le_iff₀ ha]

private theorem geomD_zero (Γ : Frequencies) (H a : ℝ) : geomD Γ H a 0 = 0 := by
  simp [geomD, distB_zero]

private theorem geomD_neg (Γ : Frequencies) (H a : ℝ) (x : ℤ) :
    geomD Γ H a (-x) = geomD Γ H a x := by
  simp [geomD, distB_neg]

private theorem geomD_add (Γ : Frequencies) {H a : ℝ} (hH : 0 < H) (ha : 0 < a) (x y : ℤ) :
    geomD Γ H a (x+y) ≤ geomD Γ H a x + geomD Γ H a y := by
  unfold geomD
  rw [Int.cast_add]
  refine max_le ?_ ?_
  · refine (div_le_div_of_nonneg_right (abs_add_le ..) hH.le).trans ?_
    rw [add_div]
    exact add_le_add (le_max_left ..) (le_max_left ..)
  · refine (div_le_div_of_nonneg_right (distB_add Γ _ _) ha.le).trans ?_
    rw [add_div]
    exact add_le_add (le_max_right ..) (le_max_right ..)

private def geomBall (Γ : Frequencies) (H a r : ℝ) : Finset ℤ :=
  (Finset.Icc (-⌊r*H⌋) ⌊r*H⌋).filter fun x => geomD Γ H a x ≤ r

private theorem mem_geomBall {Γ : Frequencies} {H a r : ℝ} {x : ℤ}
    (hH : 0 < H) (ha : 0 < a) :
    x ∈ geomBall Γ H a r ↔ geomD Γ H a x ≤ r := by
  rw [geomBall, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun h => h.2, fun hx => ⟨?_, hx⟩⟩
  have h := abs_le.mp ((geomD_le hH ha).mp hx).1
  refine ⟨neg_le.mp ?_, Int.le_floor.mpr h.2⟩
  apply Int.le_floor.mpr
  rw [Int.cast_neg]
  linarith

private theorem geomDoubling (Γ : Frequencies) {H a : ℝ} (hH : 0 < H) (ha : 0 < a) :
    (geomBall Γ H a 2).card ≤
      9 * 17^(2*Γ.card) * (geomBall Γ H a (1/2)).card := by
  let B := geomBall Γ H a 2
  let C := geomBall Γ H a (1/2)
  let _ : Nonempty ↥B :=
    ⟨⟨0, (mem_geomBall hH ha).2 (by rw [geomD_zero]; norm_num)⟩⟩
  let code := fun (x : ↥B) =>
    (geomBin (2*H) (H/2) (x.val : ℝ),
      fun χ : ↥Γ => geomCode (2*a) (a/4) ((χ.val x.val : ℂ)-1))
  have bound (x : ↥B) := (geomD_le hH ha).1 ((mem_geomBall hH ha).1 x.property)
  have he (x y : ↥B) (h : code x = code y) : x.val-y.val ∈ C := by
    refine (mem_geomBall hH ha).2 ((geomD_le hH ha).2 ⟨?_, ?_⟩)
    · rw [Int.cast_sub, one_div, inv_mul_eq_div]
      exact geomBin_le (by positivity) (bound x).1 (bound y).1 (congrArg Prod.fst h)
    · refine (distB_le Γ _ (by positivity)).2 ?_
      intro χ hχ
      have hχx := (geomPhase Γ _ χ hχ).trans (bound x).2
      have hχy := (geomPhase Γ _ χ hχ).trans (bound y).2
      have ht := geomCode_le (b := a/4) (by positivity) hχx hχy
        (congrFun (congrArg Prod.snd h) ⟨χ,hχ⟩)
      rw [sub_sub_sub_cancel_right] at ht
      rw [geomChord]
      exact ht.trans (by linarith)
  let c := fun x : ↥B =>
    (code x, (⟨x.val - (Function.invFun code (code x)).val,
      he x _ (Function.apply_invFun_apply (f := code) (a := x)).symm⟩ : ↥C))
  have hinj : Function.Injective c := by
    intro x y h
    have h₁ : code x = code y := congrArg Prod.fst h
    have h₂ : x.val - (Function.invFun code (code x)).val =
        y.val - (Function.invFun code (code y)).val := congrArg Subtype.val (congrArg Prod.snd h)
    rw [h₁] at h₂
    exact Subtype.ext (sub_left_inj.mp h₂)
  have hc := Fintype.card_le_of_injective c hinj
  have h1 : 2*(2*H)/(H/2) = 8 := by field_simp; ring
  have h2 : 2*(2*a)/(a/4) = 16 := by field_simp; ring
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    h1, h2, show ⌊(8:ℝ)⌋₊+1 = 9 by norm_num, show ⌊(16:ℝ)⌋₊+1 = 17 by norm_num, pow_mul,
    sq] using hc

private def geomF (Γ : Frequencies) (H a : ℝ) (x : ℤ) : ℝ :=
  max (1 - geomD Γ H a x) 0

private theorem geomF_lip (Γ : Frequencies) {H a : ℝ} (hH : 0 < H) (ha : 0 < a)
    (x v : ℤ) : |geomF Γ H a (x-v) - geomF Γ H a x| ≤ geomD Γ H a v := by
  have hu := geomD_add Γ hH ha x (-v)
  rw [geomD_neg, ← sub_eq_add_neg] at hu
  have hl := geomD_add Γ hH ha (x-v) v
  rw [sub_add_cancel] at hl
  apply (abs_max_sub_max_le_abs ..).trans
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem geomF_of_ne {Γ : Frequencies} {H a : ℝ} {x : ℤ}
    (h : geomF Γ H a x ≠ 0) : geomD Γ H a x ≤ 1 := by
  contrapose! h
  exact max_eq_right (sub_nonpos.mpr h.le)

private theorem geomF_sum (Γ : Frequencies) {H a : ℝ} (hH : 0 < H) (ha : 0 < a) :
    ((geomBall Γ H a (1/2)).card : ℝ)/2 ≤
      ∑ x ∈ geomBall Γ H a 2, geomF Γ H a x := by
  calc
    _ = ∑ _x ∈ geomBall Γ H a (1/2), (1:ℝ)/2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ ∑ x ∈ geomBall Γ H a (1/2), geomF Γ H a x := by
      refine Finset.sum_le_sum fun x hx => le_max_of_le_left ?_
      linarith [(mem_geomBall hH ha).1 hx]
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => le_max_right ..)
      exact fun x hx => (mem_geomBall hH ha).2 (((mem_geomBall hH ha).1 hx).trans (by norm_num))

private theorem geomF_change (Γ : Frequencies) {H a : ℝ} (hH : 0 < H) (ha : 0 < a)
    (v : ℤ) (hv : geomD Γ H a v ≤ 1) (f : ℤ → ℝ) :
    (∑ x ∈ geomBall Γ H a 2, geomF Γ H a x * f (x+v)) =
      ∑ x ∈ geomBall Γ H a 2, geomF Γ H a (x-v) * f x := by
  refine Finset.sum_bij_ne_zero (fun x _ _ => x+v) ?_ ?_ ?_ ?_
  · intro x _ hx
    have h := geomF_of_ne (left_ne_zero_of_mul hx)
    exact (mem_geomBall hH ha).2 ((geomD_add Γ hH ha _ _).trans (by linarith))
  · intro x _ _ y _ _ he
    exact add_right_cancel he
  · intro y _ hy
    have h := geomF_of_ne (left_ne_zero_of_mul hy)
    refine ⟨y-v, (mem_geomBall hH ha).2 (by linarith), ?_, sub_add_cancel ..⟩
    simpa only [sub_add_cancel] using hy
  · intro x _ _
    rw [add_sub_cancel_right]

private theorem geomF_error (Γ : Frequencies) {H a : ℝ} (hH : 0 < H) (ha : 0 < a)
    (v : ℤ) (hv : geomD Γ H a v ≤ 1) (f : ℤ → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |(∑ x ∈ geomBall Γ H a 2, geomF Γ H a x * f (x+v)) -
      ∑ x ∈ geomBall Γ H a 2, geomF Γ H a x * f x| ≤
        (geomBall Γ H a 2).card * geomD Γ H a v := by
  rw [geomF_change Γ hH ha v hv, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← sub_mul, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hf x)).trans (geomF_lip Γ hH ha x v)

private theorem geomF_ratio (Γ : Frequencies) {l H a : ℝ} (hl : 0 < l)
    (hH : 0 < H) (ha : 0 < a) (v : ℤ) (hv : geomD Γ H a v ≤ 1 / steps Γ l) :
    (geomBall Γ H a 2).card * geomD Γ H a v ≤
      l * ∑ x ∈ geomBall Γ H a 2, geomF Γ H a x := by
  have hc : ((geomBall Γ H a 2).card : ℝ) ≤
      9 * (17:ℝ)^(2*Γ.card) * (geomBall Γ H a (1/2)).card := by
    exact_mod_cast geomDoubling Γ hH ha
  have hs : 0 < steps Γ l := by unfold steps; positivity
  calc
    _ ≤ (geomBall Γ H a 2).card * (1 / steps Γ l) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ ≤ (9 * (17:ℝ)^(2*Γ.card) * (geomBall Γ H a (1/2)).card) * (1 / steps Γ l) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = l * ((geomBall Γ H a (1/2)).card / 2 : ℝ) := by
      unfold steps
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (geomF_sum Γ hH ha) hl.le

theorem kernel_exists (Γ : Frequencies) {l H a : ℝ} (hl : 0 < l) (hl' : l ≤ 1/100)
    (hH : 0 < H) (ha : 0 < a) :
    ∃ ν : Law ℤ, (∀ t ∈ ν.support, |(t:ℝ)| ≤ 2*H ∧ distB Γ t ≤ 2*a) ∧
      ∀ v : ℤ, |(v:ℝ)| ≤ H / steps Γ l → distB Γ v ≤ a / steps Γ l →
      (ν.shift v).Close ν (2*l) := by
  let B := geomBall Γ H a 2
  let F := geomF Γ H a
  let S : ℝ := ∑ x ∈ B, F x
  have h0 : 0 ∈ B := (mem_geomBall hH ha).2 (by rw [geomD_zero]; norm_num)
  have hF (x : ℤ) : 0 ≤ F x := le_max_right ..
  have hs : 0 < S := Finset.sum_pos' (fun x _ => hF x)
    ⟨0, h0, by simp [F, geomF, geomD_zero]⟩
  let ν : Law ℤ := ⟨↥B, (fun x => F x.val/S), (fun x => div_nonneg (hF x.val) hs.le),
    by rw [← Finset.sum_div, Finset.sum_coe_sort, div_self hs.ne'], fun x => x.val⟩
  refine ⟨ν, ?_, ?_⟩
  · rintro t ⟨x,rfl⟩
    exact (geomD_le hH ha).1 ((mem_geomBall hH ha).1 x.property)
  intro v hv₁ hv₂ f hf
  have hv : geomD Γ H a v ≤ 1 / steps Γ l := by
    rw [geomD_le hH ha, one_div, inv_mul_eq_div, inv_mul_eq_div]
    exact ⟨hv₁,hv₂⟩
  have hv' : geomD Γ H a v ≤ 1 := hv.trans (one_div_le_one_div_of_le zero_lt_one
    (steps_ge Γ hl hl') |>.trans (by norm_num))
  have he (g : ℤ → ℝ) :
      (∑ x : ↥B, F x.val / S * g x.val) = (∑ x ∈ B, F x * g x)/S := by
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    congr 1
    exact Finset.sum_coe_sort B (fun x => F x * g x)
  change |(∑ x : ↥B, F x.val / S * f (x.val+v)) -
    (∑ x : ↥B, F x.val / S * f x.val)| ≤ 2*l
  rw [he (fun x => f (x+v)), he f, ← sub_div, abs_div, abs_of_pos hs]
  refine le_trans ?_ (show l ≤ 2*l by linarith)
  exact (div_le_iff₀ hs).2 ((geomF_error Γ hH ha v hv' f hf).trans
    (geomF_ratio Γ hl hH ha v hv))

/- Finite packing in place of the lattice construction in Qiu,
Hexagon 2612.03576v1, section 4. The level records the largest power
of two witnessed by a separated set in a bounded interval. -/
private def SegApart (Γ : Frequencies) (z : ℝ) (E : Finset ℤ) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, x ≠ y → z < distB Γ (x-y)

private def SegFits (Γ : Frequencies) (z a : ℝ) (k : ℕ) : Prop :=
  ∃ E : Finset ℤ, SegApart Γ z E ∧ (∀ x ∈ E, |(x:ℝ)| ≤ a) ∧ 2^k ≤ E.card

private def segLevel (Γ : Frequencies) (z : ℝ) (B : ℕ) (a : ℝ) : ℕ :=
  Nat.findGreatest (SegFits Γ z a) B

private theorem seg_mono (Γ : Frequencies) (z : ℝ) (B : ℕ) :
    Monotone (segLevel Γ z B) := by
  intro a b hab
  apply Nat.findGreatest_mono_left
  rintro k ⟨E,he,hr,hk⟩
  exact ⟨E,he,fun x hx => (hr x hx).trans hab,hk⟩

private theorem seg_bound (Γ : Frequencies) (z : ℝ) (B : ℕ) (a : ℝ) :
    segLevel Γ z B a ≤ B := Nat.findGreatest_le _

private theorem seg_attained (Γ : Frequencies) (z : ℝ) (B : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    SegFits Γ z a (segLevel Γ z B a) := by
  apply Nat.findGreatest_spec (Nat.zero_le B)
  refine ⟨{0}, ?_, ?_, by simp⟩
  · simp [SegApart]
  · simpa using ha

private theorem seg_double {Γ : Frequencies} {z a : ℝ} (hz : 0 ≤ z)
    {k : ℕ} {v : ℤ} (hfit : SegFits Γ z a k)
    (hfar : ∀ r : ℤ, |(r:ℝ)| ≤ 2*a → z < distB Γ (v-r)) :
    SegFits Γ z (a + |(v:ℝ)|) (k+1) := by
  obtain ⟨E,he,hr,hk⟩ := hfit
  let F := E.image (fun x => x+v)
  have hcross (x : ℤ) (hx : x ∈ E) (y : ℤ) (hy : y ∈ F) : z < distB Γ (y-x) := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
    rw [show t+v-x = v-(x-t) by abel]
    apply hfar
    rw [Int.cast_sub]
    exact (abs_sub _ _).trans (by linarith [hr x hx, hr t ht])
  have hd : Disjoint E F := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    have h := hcross x hx x hy
    rw [sub_self,distB_zero] at h
    exact hz.not_gt h
  refine ⟨E ∪ F, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact he x hx y hy hxy
    · rw [← distB_neg, neg_sub]
      exact hcross x hx y hy
    · exact hcross y hy x hx
    · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
      rw [add_sub_add_right_eq_sub]
      exact he s hs t ht (fun h => hxy (congrArg (· + v) h))
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (hr x hx).trans (le_add_of_nonneg_right (abs_nonneg _))
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
      rw [Int.cast_add]
      exact (abs_add_le _ _).trans (add_le_add_left (hr t ht) _)
  · have hcard : F.card = E.card :=
      Finset.card_image_of_injective E (fun _ _ h => add_right_cancel h)
    rw [Finset.card_union_of_disjoint hd, hcard, pow_succ]
    omega


private theorem seg_has_short {Γ : Frequencies} {B : ℕ} {z a b : ℝ}
    (hz : 0 ≤ z) (hcap : ∀ E : Finset ℤ, SegApart Γ z E → E.card ≤ 2^B)
    (ha : 0 ≤ a) (he : segLevel Γ z B a = segLevel Γ z B b)
    (v : ℤ) (hv : a + |(v:ℝ)| ≤ b) :
    ∃ r : ℤ, |(r:ℝ)| ≤ 2*a ∧ distB Γ (v-r) ≤ z := by
  by_contra! hfar
  have hh := seg_double hz (v := v) (seg_attained Γ z B ha) hfar
  obtain ⟨E,hE,hsize,hcard⟩ := hh
  have hB : segLevel Γ z B a + 1 ≤ B :=
    (pow_le_pow_iff_right₀ (show 1 < (2:ℕ) by decide)).mp (hcard.trans (hcap E hE))
  have hd : SegFits Γ z b (segLevel Γ z B a + 1) :=
    ⟨E,hE,fun t ht => (hsize t ht).trans hv,hcard⟩
  have hh' : segLevel Γ z B a + 1 ≤ segLevel Γ z B b := Nat.le_findGreatest hB hd
  omega

private theorem seg_repr {Γ : Frequencies} {l : ℝ} {B M U : ℕ}
    (hr : 0 < rho Γ l ∧ rho Γ l ≤ 1) (hz : 0 < zeta Γ l ∧ zeta Γ l ≤ 1)
    (hp : ∀ E : Finset ℤ, SegApart Γ (zeta Γ l) E → E.card ≤ 2^B)
    (hMU : M ≤ U)
    (he : segLevel Γ (zeta Γ l) B (rho Γ l * M / 2) =
      segLevel Γ (zeta Γ l) B (17 * U)) :
    ∃ r : ℤ → ℤ, Represents Γ M U l r := by
  have h0 : 0 ≤ rho Γ l * M := mul_nonneg hr.1.le (Nat.cast_nonneg _)
  have h (v : ℤ) : ∃ s : ℤ, (v = 0 → s = 0) ∧
      (|v| ≤ 16*(U:ℤ) → |(s:ℝ)| ≤ rho Γ l * M ∧ distB Γ (v-s) ≤ zeta Γ l) := by
    by_cases hv : v = 0
    · subst v
      exact ⟨0,fun _ => rfl,fun _ => by simpa [distB_zero] using And.intro h0 hz.1.le⟩
    by_cases hs : |v| ≤ 16*(U:ℤ)
    · have hc : |(v:ℝ)| ≤ 16*(U:ℝ) := by exact_mod_cast hs
      have hr' : rho Γ l * M ≤ (U:ℝ) :=
        (mul_le_of_le_one_left (Nat.cast_nonneg _) hr.2).trans (Nat.cast_le.mpr hMU)
      obtain ⟨s,h1,h2⟩ := seg_has_short hz.1.le hp (div_nonneg h0 (by norm_num))
        he v (by linarith)
      exact ⟨s,fun h' => (hv h').elim,fun _ => ⟨by linarith,h2⟩⟩
    · exact ⟨0,fun _ => rfl,fun t => (hs t).elim⟩
  choose r hr' using h
  exact ⟨r,(hr' 0).1 rfl,fun v => (hr' v).2⟩


private theorem seg_fiber_count {T : Finset ℕ} {b F : ℕ}
    (hT : Sparse b T) (S : Finset ℕ) (hS : S ⊆ T)
    (hspan : ∀ m ∈ S, ∀ n ∈ S, n < m * 2^F) :
    S.card ≤ (F+1)*b := by
  by_cases hn : S.Nonempty
  · let m := S.min' hn
    have hm : m ∈ S := S.min'_mem hn
    let j := Nat.log 2 m
    let bins := Finset.Icc j (j+F)
    have hmap : (S : Set ℕ).MapsTo (Nat.log 2) bins := by
      intro n hn'
      have hnm : m ≤ n := S.min'_le n hn'
      have hpos : 0 < n := hT.1 n (hS hn')
      have hupper : n < 2^(j+F+1) := by
        rw [show j+F+1 = j+1+F by omega, pow_add]
        exact (hspan m hm n hn').trans_le
          (Nat.mul_le_mul_right _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le)
      exact Finset.mem_Icc.mpr ⟨Nat.log_mono_right hnm,
        Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow hpos.ne' hupper)⟩
    have hcb : bins.card = F+1 := by
      unfold bins
      rw [Nat.card_Icc]
      omega
    rw [Finset.card_eq_sum_card_fiberwise hmap, ← hcb, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i _ =>
      (Finset.card_le_card (Finset.filter_subset_filter _ hS)).trans (hT.2 i)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
    exact Nat.zero_le _

private theorem seg_bad_count {T : Finset ℕ} {b B F : ℕ} {r : ℝ}
    (hT : Sparse b T) (hr : 0 < r) (hF : 34 ≤ r * (2:ℝ)^F)
    (e : ℝ → ℕ) (he : Monotone e) (hb : ∀ x, e x ≤ B) :
    (T.filter fun (n : ℕ) => e (r*n/2) < e (17*n)).card ≤ (B+1)*((F+1)*b) := by
  let D := T.filter fun (n : ℕ) => e (r*n/2) < e (17*n)
  let low : ℕ → ℕ := fun n => e (r*n/2)
  have hm : (D : Set ℕ).MapsTo low (Finset.range (B+1)) :=
    fun n _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hb _))
  change D.card ≤ _
  rw [Finset.card_eq_sum_card_fiberwise hm]
  calc
    _ ≤ ∑ _i ∈ Finset.range (B+1), (F+1)*b := by
      apply Finset.sum_le_sum
      intro i _
      apply seg_fiber_count hT
      · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      intro m hm' n hn'
      obtain ⟨hm'',hmi⟩ := Finset.mem_filter.mp hm'
      have hni := (Finset.mem_filter.mp hn').2
      have hl : e (r*n/2) < e (17*m) :=
        (hni.trans hmi.symm).trans_lt (Finset.mem_filter.mp hm'').2
      have hlt := lt_of_not_ge (fun hh => hl.not_ge (he hh))
      have hcast : (n:ℝ) < m * (2:ℝ)^F := by
        apply (mul_lt_mul_iff_right₀ hr).mp
        linarith only [hlt, mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg (α := ℝ) m)]
      exact_mod_cast hcast
    _ = _ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

private theorem seg_partition {T : Finset ℕ} {b B F : ℕ} {Γ : Frequencies} {l : ℝ}
    (hT : Sparse b T) (hr : 0 < rho Γ l ∧ rho Γ l ≤ 1)
    (hz : 0 < zeta Γ l ∧ zeta Γ l ≤ 1)
    (hp : ∀ E : Finset ℤ, SegApart Γ (zeta Γ l) E → E.card ≤ 2^B)
    (hF : 34 ≤ rho Γ l * (2:ℝ)^F) :
    ∃ (D : Finset ℕ) (Q : Finset (Finset ℕ)),
      D.card ≤ (B+1)*((F+1)*b) ∧ Q.card ≤ B+1 ∧
      (∀ n ∈ T, n ∈ D ∨ ∃ S ∈ Q, n ∈ S) ∧
      ∀ S ∈ Q, Segment T S ∧
        ∀ M ∈ S, ∀ U ∈ S, M ≤ U → ∃ r : ℤ → ℤ, Represents Γ M U l r := by
  let e := segLevel Γ (zeta Γ l) B
  have he : Monotone e := seg_mono _ _ _
  have hb : ∀ a, e a ≤ B := seg_bound _ _ _
  let lo : ℕ → ℕ := fun n => e (rho Γ l*n/2)
  let hi : ℕ → ℕ := fun n => e (17*n)
  have hlo : Monotone lo := by
    intro m n hmn
    apply he
    have hr0 := hr.1.le
    gcongr
  have hhi : Monotone hi := by
    intro m n hmn
    apply he
    gcongr
  have hle (n : ℕ) : lo n ≤ hi n := by
    apply he
    linarith [mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) n) hr.2]
  let D := T.filter fun n => lo n < hi n
  let S (k : ℕ) := T.filter fun n => lo n = k ∧ hi n = k
  let Q := (Finset.range (B+1)).image S
  refine ⟨D,Q,seg_bad_count hT hr.1 hF e he hb,?_,?_,?_⟩
  · exact Finset.card_image_le.trans_eq (Finset.card_range _)
  · intro n hn
    rcases (hle n).eq_or_lt with h | h
    · have hk : hi n ∈ Finset.range (B+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (hb _))
      exact Or.inr ⟨S (hi n),Finset.mem_image_of_mem S hk,Finset.mem_filter.mpr ⟨hn,h,rfl⟩⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨hn,h⟩)
  · intro A hA
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hA
    constructor
    · refine ⟨Finset.filter_subset _ _,?_⟩
      intro m hm n hn i hi' hmi hin
      obtain ⟨h1,h2⟩ := (Finset.mem_filter.mp hm).2
      obtain ⟨h3,h4⟩ := (Finset.mem_filter.mp hn).2
      apply Finset.mem_filter.mpr
      exact ⟨hi', le_antisymm ((hlo hin).trans_eq h3) (h1.ge.trans (hlo hmi)),
        le_antisymm ((hhi hin).trans_eq h4) (h2.ge.trans (hhi hmi))⟩
    · intro m hm n hn hmn
      exact seg_repr hr hz hp hmn
        ((Finset.mem_filter.mp hm).2.1.trans (Finset.mem_filter.mp hn).2.2.symm)


/- All scales are bounded first by powers of X = exp(2^32 R).
The dyadic logarithm of X has a linear bound, so the number of
levels and the number of discarded lengths incur polynomial costs. -/
private def segScale (R : ℝ) : ℕ := 2 * (2^32 * ⌈R⌉₊)

private theorem seg_exp_upper (R : ℝ) :
    Real.exp ((2:ℝ)^32 * R) ≤ (2:ℝ)^segScale R := by
  let k : ℕ := 2^32 * ⌈R⌉₊
  have hk : (2:ℝ)^32 * R ≤ k := by
    unfold k
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil R) (show 0 ≤ (2:ℝ)^32 by positivity)
  calc
    _ ≤ Real.exp (k * (1:ℝ)) := Real.exp_le_exp.mpr (by rwa [mul_one])
    _ = Real.exp 1 ^ k := Real.exp_nat_mul _ _
    _ ≤ ((2:ℝ)^2)^k :=
      pow_le_pow_left₀ (Real.exp_pos _).le
        (Real.exp_one_lt_three.le.trans (by norm_num)) _
    _ = _ := (pow_mul (2:ℝ) 2 k).symm

private theorem seg_exp_bounds {R : ℝ} (hR : 2 ≤ R) {Γ : Frequencies}
    (hΓ : (Γ.card:ℝ) ≤ 6*R) :
    let X := Real.exp ((2:ℝ)^32 * R)
    34 * 6080 ≤ X ∧ (lam R)⁻¹ ≤ X ∧ steps Γ (lam R) ≤ X := by
  dsimp only
  have h1 : 34 * 6080 ≤ Real.exp ((2:ℝ)^32 * R) :=
    (show (34:ℝ)*6080 ≤ (2:ℝ)^32 * R + 1 by linarith).trans (Real.add_one_le_exp _)
  have hi : (lam R)⁻¹ = Real.exp ((2:ℝ)^30 * R) := by
    rw [lam, Real.exp_neg, inv_inv]
  refine ⟨h1,?_,?_⟩
  · rw [hi, Real.exp_le_exp]
    linarith
  rw [steps, div_eq_mul_inv, hi]
  calc
    _ ≤ Real.exp 18 * Real.exp 17 ^ (2*Γ.card) * Real.exp ((2:ℝ)^30 * R) := by
      gcongr
      · linarith [Real.add_one_le_exp 18]
      · linarith [Real.add_one_le_exp 17]
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      push_cast
      linarith

private theorem seg_rho_cost {l X : ℝ} {Γ : Frequencies}
    (hX : 34 * 6080 ≤ X) (hl : 0 < l) (hl' : l ≤ 1/100)
    (h1 : l⁻¹ ≤ X) (h2 : steps Γ l ≤ X) :
    34 / rho Γ l ≤ X ^ 3 := by
  have hj := steps_ge Γ hl hl'
  have hp : 0 < steps Γ l := by linarith
  calc
    _ = (34*6080) * steps Γ l * l⁻¹ := by rw [rho, div_div_eq_mul_div, div_eq_mul_inv]; ring
    _ ≤ X * X * X := by gcongr
    _ = _ := by ring

private theorem seg_zeta_cost {l X : ℝ} {Γ : Frequencies}
    (hX : 34 * 6080 ≤ X) (hl : 0 < l) (hl' : l ≤ 1/100)
    (h1 : l⁻¹ ≤ X) (h2 : steps Γ l ≤ X) :
    10 / zeta Γ l ≤ X ^ 44 := by
  have hj := steps_ge Γ hl hl'
  have hp : 0 < steps Γ l := by linarith
  have hx : 0 < X := by linarith
  calc
    _ = 10 * (40*steps Γ l) * (320*steps Γ l)^19 * 48 * (l⁻¹)^2 := by
      rw [zeta, width, div_div_eq_mul_div, div_div_eq_mul_div,
        div_div_eq_mul_div, div_eq_mul_inv, inv_pow]
    _ ≤ X * (X*X) * (X*X)^19 * X * X^2 := by gcongr <;> linarith only [hX]
    _ = _ := by ring


private theorem seg_scale_le {R : ℝ} (hR : 2 ≤ R) :
    0 < segScale R ∧ (segScale R:ℝ) ≤ (2:ℝ)^34 * R := by
  have hr : 0 < R := by linarith
  have hceil : 0 < ⌈R⌉₊ := Nat.ceil_pos.mpr hr
  unfold segScale
  refine ⟨by positivity, ?_⟩
  push_cast
  linarith [Nat.ceil_lt_add_one hr.le]

private theorem seg_card_est {R : ℝ} {s g b : ℕ}
    (hR : 2 ≤ R) (hs : (s:ℝ) ≤ (2:ℝ)^34 * R)
    (hg : (g:ℝ) ≤ 6*R) (hb : (b:ℝ) ≤ R) :
    let B := s * 44 * (2*g)
    let F := s * 3
    (s:ℝ) ≤ R^100 ∧ ((B+1:ℕ):ℝ) ≤ R^100 ∧
      (((B+1)*((F+1)*b):ℕ):ℝ) ≤ R^100 := by
  dsimp only
  have hr : 1 ≤ R := by linarith
  have hp : 0 ≤ R := by linarith
  have he : ∀ i j : ℕ, i ≤ j → R^i ≤ R^j :=
    fun _ _ h => pow_le_pow_right₀ hr h
  have hpow (k : ℕ) : (2:ℝ) ^ k ≤ R ^ k := pow_le_pow_left₀ (by norm_num) hR k
  have hB : ((s*44*(2*g)+1:ℕ):ℝ) ≤ R^47 := by
    push_cast
    calc
      _ ≤ ((2:ℝ)^34 * R) * 44 * (2*(6*R)) + 1 := by gcongr
      _ ≤ (2:ℝ)^45 * R^2 := by nlinarith [one_le_pow₀ (n := 2) hr]
      _ ≤ R^45 * R^2 := by gcongr
      _ = _ := (pow_add R 45 2).symm
  have hF : ((s*3+1:ℕ):ℝ) ≤ R^37 := by
    push_cast
    calc
      _ ≤ (2:ℝ)^36 * R := by linarith
      _ ≤ R^36 * R := mul_le_mul_of_nonneg_right (hpow _) hp
      _ = _ := (pow_succ R 36).symm
  refine ⟨?_,hB.trans (he _ _ (by decide)),?_⟩
  · calc
      _ ≤ _ := hs
      _ ≤ R^34 * R := mul_le_mul_of_nonneg_right (hpow _) hp
      _ = R^35 := (pow_succ R 34).symm
      _ ≤ _ := he _ _ (by decide)
  · rw [Nat.cast_mul, Nat.cast_mul]
    calc
      _ ≤ R^47 * (R^37 * R) := by gcongr
      _ = R^85 := by rw [← pow_succ, ← pow_add]
      _ ≤ _ := he _ _ (by decide)


theorem stable_segments (R : ℝ) (hR : 2 ≤ R) (b : ℕ) (hb : (b:ℝ) ≤ R)
    (T : Finset ℕ) (hT : Sparse b T) (Γ : Frequencies) (hΓ : (Γ.card:ℝ) ≤ 6*R) :
    ∃ (L : ℕ) (D : Finset ℕ) (Q : Finset (Finset ℕ)),
      0 < L ∧ (L:ℝ) ≤ R^100 ∧ 1 ≤ lam R * (2:ℝ)^L ∧
      (D.card:ℝ) ≤ R^100 ∧ (Q.card:ℝ) ≤ R^100 ∧
      (∀ n ∈ T, n ∈ D ∨ ∃ S ∈ Q, n ∈ S) ∧
      ∀ S ∈ Q, Segment T S ∧
        ∀ M ∈ S, ∀ U ∈ S, M ≤ U → ∃ r : ℤ → ℤ, Represents Γ M U (lam R) r := by
  let s := segScale R
  let B := s * 44 * (2*Γ.card)
  let F := s * 3
  let X := Real.exp ((2:ℝ)^32 * R)
  have hXpos : 0 < X := Real.exp_pos _
  have hx : X ≤ (2:ℝ)^s := seg_exp_upper R
  have hl := lam_pos R
  have hl' := lam_small hR
  obtain ⟨hX,h1,h2⟩ := seg_exp_bounds hR hΓ
  obtain ⟨hs,hs'⟩ := seg_scale_le hR
  have hr := rho_range Γ hl hl'
  have hz := zeta_range Γ hl hl'
  have hF : 34 ≤ rho Γ (lam R) * (2:ℝ)^F := by
    rw [mul_comm, ← div_le_iff₀ hr.1]
    exact (seg_rho_cost hX hl hl' h1 h2).trans
      ((pow_le_pow_left₀ hXpos.le hx 3).trans_eq (pow_mul (2:ℝ) s 3).symm)
  have hp (E : Finset ℤ) (he : SegApart Γ (zeta Γ (lam R)) E) : E.card ≤ 2^B := by
    have he' := packing Γ hz.1 hz.2 E he
    have hcost := seg_zeta_cost hX hl hl' h1 h2
    have hv : (E.card:ℝ) ≤ (2:ℝ)^B := by
      calc
        _ ≤ _ := he'
        _ ≤ (X^44)^(2*Γ.card) :=
          pow_le_pow_left₀ (div_nonneg (by norm_num) hz.1.le) hcost _
        _ ≤ (((2:ℝ)^s)^44)^(2*Γ.card) := by gcongr
        _ = _ := by unfold B; rw [pow_mul (2:ℝ) (s * 44), pow_mul (2:ℝ) s]
    exact_mod_cast hv
  obtain ⟨D,Q,hD,hQ,hcover,hstable⟩ := seg_partition hT hr hz hp hF
  obtain ⟨hsc,hBc,hFc⟩ := seg_card_est hR hs' hΓ hb
  refine ⟨s,D,Q,hs,hsc,(inv_le_iff_one_le_mul₀' hl).mp (h1.trans hx),?_,?_,hcover,hstable⟩
  · exact (Nat.cast_le.mpr hD).trans hFc
  · exact (Nat.cast_le.mpr hQ).trans hBc


/- The short representatives give a discrete substitute for the lattice and
continuous box sampling of Section 4 of Hexagon 2612.03576v1. -/

private structure PadSetup where
  Γ : Frequencies
  M : ℕ
  U : ℕ
  l : ℝ
  r : ℤ → ℤ
  hM : 0 < M
  hU : M ≤ U
  hl : 0 < l
  hu : l ≤ 1/100
  rep : Represents Γ M U l r

namespace PadSetup

private abbrev J (b : PadSetup) := steps b.Γ b.l
private abbrev w (b : PadSetup) := width b.Γ b.l
private abbrev a (b : PadSetup) : ℝ := b.l^2 / 48
private abbrev H (b : PadSetup) : ℝ := b.l * b.M / 152
private abbrev z (b : PadSetup) := zeta b.Γ b.l
private abbrev eps (b : PadSetup) := rho b.Γ b.l * b.M
private def k (b : PadSetup) (n : ℤ) : ℤ := n - b.r n

private lemma J_ge (b : PadSetup) : 1 ≤ b.J := steps_ge _ b.hl b.hu
private lemma J_pos (b : PadSetup) : 0 < b.J := lt_of_lt_of_le zero_lt_one b.J_ge
private lemma z_pos (b : PadSetup) : 0 < b.z := (zeta_range _ b.hl b.hu).1
private lemma H_pos (b : PadSetup) : 0 < b.H := by
  have := b.hM
  have := b.hl
  unfold H
  positivity

private lemma a_pos (b : PadSetup) : 0 < b.a := by
  have := b.hl
  unfold a
  positivity

private lemma w_pos (b : PadSetup) (j : ℕ) : 0 < b.w j := by
  change 0 < b.a / (320*b.J)^(j+1)
  have := b.a_pos
  have := b.J_pos
  positivity

private lemma w_mono (b : PadSetup) {i j : ℕ} (h : i ≤ j) : b.w j ≤ b.w i := by
  change b.a / (320*b.J)^(j+1) ≤ b.a / (320*b.J)^(i+1)
  have hJ := b.J_ge
  have hp : 1 ≤ 320 * b.J := by linarith
  exact div_le_div_of_nonneg_left b.a_pos.le (by positivity)
    (pow_le_pow_right₀ hp (by omega))

private lemma w_step (b : PadSetup) (i : ℕ) :
    320 * b.w (i+1) = b.w i / b.J := by
  change 320 * (b.a / (320*b.J)^(i+1+1)) = b.a / (320*b.J)^(i+1) / b.J
  rw [pow_succ _ (i+1)]
  ring

private lemma w_large (b : PadSetup) :
    320 * b.w 0 = b.a / b.J := by
  change 320 * (b.a / (320*b.J)^(0+1)) = b.a / b.J
  ring

private lemma z_le (b : PadSetup) {m : ℕ} (h : m ≤ 18) : 40 * b.z ≤ b.w m / b.J := by
  calc
    _ = b.w 18 / b.J := by
      change 40 * (b.w 18 / (40*b.J)) = b.w 18 / b.J
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (b.w_mono h) b.J_pos.le

private lemma z_w (b : PadSetup) {m : ℕ} (h : m ≤ 18) : b.z ≤ b.w m := by
  have hu := div_le_self (b.w_pos m).le b.J_ge
  linarith [b.z_le h,b.z_pos]

private lemma w_a (b : PadSetup) (m : ℕ) : 40 * b.w m ≤ b.a / b.J := by
  linarith [b.w_large,b.w_mono (Nat.zero_le m),b.w_pos m]

private lemma eps_pos (b : PadSetup) : 0 < b.eps :=
  mul_pos (rho_range _ b.hl b.hu).1 (by exact_mod_cast b.hM)

private lemma eps_H (b : PadSetup) : 40 * b.eps = b.H / b.J := by
  change 40 * (b.l/(6080*b.J) * (b.M:ℝ)) = b.l * b.M / 152 / b.J
  ring

private lemma eps_le (b : PadSetup) : b.eps ≤ b.H := by
  linarith [div_le_self b.H_pos.le b.J_ge,b.eps_H,b.eps_pos]

private lemma H_le (b : PadSetup) {N : ℕ} (hn : b.M ≤ N) :
    152 * b.H ≤ b.l * N := by
  have h := mul_le_mul_of_nonneg_left (show (b.M:ℝ) ≤ N by exact_mod_cast hn) b.hl.le
  unfold H
  linarith

private lemma small_H (b : PadSetup) {N : ℕ} (hn : b.M ≤ N) : 40 * b.H ≤ (N:ℝ) := by
  have h := mul_le_mul_of_nonneg_right b.hu (Nat.cast_nonneg (α:=ℝ) N)
  linarith [b.H_le hn,b.H_pos]

private lemma k_small (b : PadSetup) (v : ℤ) (hv : |v| ≤ 16 * (b.U:ℤ)) :
    distB b.Γ (b.k v) ≤ b.z := (b.rep.2 v hv).2

private lemma r_small (b : PadSetup) (v : ℤ) (hv : |v| ≤ 16 * (b.U:ℤ)) :
    |(b.r v:ℝ)| ≤ b.eps := (b.rep.2 v hv).1

end PadSetup

private lemma distB_sub (Γ : Frequencies) (x y : ℤ) :
    distB Γ (x-y) ≤ distB Γ x + distB Γ y := by
  rw [sub_eq_add_neg]
  exact (distB_add Γ x (-y)).trans_eq (by rw [distB_neg])

private def rectLaw (N : ℕ) : Law ℤ :=
  if h : 0 < N then Law.uniform (Finset.Icc (1:ℤ) N)
    (Finset.nonempty_Icc.mpr (by omega)) else Law.pure 0

private lemma rectLaw_mem {N : ℕ} (hN : 0 < N) (n : ℤ) :
    n ∈ (rectLaw N).support ↔ n ∈ Finset.Icc (1:ℤ) N := by
  rw [rectLaw,dite_eq_left hN,Law.mem_support_uniform]

private lemma rectLaw_apply {N : ℕ} (hN : 0 < N) (f : ℤ → ℝ) :
    (rectLaw N).expect f = (N:ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1:ℤ) N, f n := by
  rw [rectLaw,dite_eq_left hN,Law.expect_uniform]
  simp

private lemma rectLaw_close {N : ℕ} (hN : 0 < N) (t : ℤ) :
    ((rectLaw N).shift t).Close (rectLaw N) (2*|(t:ℝ)| / N) := by
  rw [rectLaw,dite_eq_left hN]
  exact Law.uniform_Icc_shift _ _ _

private lemma law_diff {α : Type} (P : Law α) {f g : α → ℝ} {δ : ℝ}
    (h : ∀ x ∈ P.support, |f x - g x| ≤ δ) : |P.expect f - P.expect g| ≤ δ := by
  rw [← Law.expect_sub]
  exact P.abs_expect_le_of_bound h

private structure Pads (b : PadSetup) where
  Z : ℕ → Law ℤ
  small : ∀ m : ℕ, ∀ t ∈ (Z m).support, |(t:ℝ)| ≤ 2*b.H ∧ distB b.Γ t ≤ 2*b.w m
  close : ∀ m : ℕ, ∀ t : ℤ, |(t:ℝ)| ≤ b.H/b.J → distB b.Γ t ≤ b.w m/b.J →
    ((Z m).shift t).Close (Z m) (2*b.l)

private lemma pads_exist (b : PadSetup) : Nonempty (Pads b) := by
  choose Z hs hc using fun m => kernel_exists b.Γ b.hl b.hu b.H_pos (b.w_pos m)
  exact ⟨⟨Z,hs,hc⟩⟩

namespace Pads
variable {b : PadSetup}

private def stack (s : Pads b) (X : Law ℤ) : ℕ → Law ℤ
  | 0 => X
  | j+1 => (s.Z (18-j)).conv (s.stack X j)

private def noise (s : Pads b) (m : ℕ) : Law ℤ :=
  s.stack (Law.pure 0) (19-m)

private def kernel (s : Pads b) (m N : ℕ) : Law ℤ :=
  s.stack ((rectLaw N).map b.k) (19-m)

private lemma peel (s : Pads b) (X : Law ℤ) {m : ℕ} (hm : m ≤ 18) :
    s.stack X (19-m) = (s.Z m).conv (s.stack X (19-(m+1))) := by
  rw [show 19 - m = 19 - (m+1) + 1 by omega, stack,
    show 18 - (19 - (m + 1)) = m by omega]

private lemma split (s : Pads b) (m N : ℕ) (hm : m < 18) :
    s.kernel m N = (s.Z m).conv (s.kernel (m+1) N) := s.peel _ hm.le

private lemma expect_stack (s : Pads b) (X : Law ℤ) (j : ℕ) (F : ℤ → ℝ) :
    (s.stack X j).expect F =
      X.expect (fun n => (s.stack (Law.pure 0) j).expect (fun t => F (n+t))) := by
  induction j generalizing F with
  | zero => simp only [stack,Law.expect_pure,add_zero]
  | succ j ih =>
    simp only [stack,Law.expect_conv]
    rw [Law.expect_swap X (s.Z (18-j))]
    apply Law.expect_congr
    intro y _
    rw [ih]
    simp only [add_left_comm y]

private lemma expect_kernel (s : Pads b) (m N : ℕ) (F : ℤ → ℝ) :
    (s.kernel m N).expect F = (rectLaw N).expect
      (fun n => (s.noise m).expect (fun t => F (b.k n + t))) := by
  rw [kernel,expect_stack,Law.expect_map]
  rfl

private lemma mem_stack (s : Pads b) (X : Law ℤ) (j : ℕ) (u : ℤ)
    (hu : u ∈ (s.stack X j).support) :
    ∃ n ∈ X.support, ∃ t ∈ (s.stack (Law.pure 0) j).support, n+t=u := by
  induction j generalizing u with
  | zero => exact ⟨u,hu,0,(Law.mem_support_pure 0 0).mpr rfl,add_zero u⟩
  | succ j ih =>
    rw [stack,Law.mem_support_conv] at hu
    obtain ⟨y,hy,z,hz,rfl⟩ := hu
    obtain ⟨n,hn,t,ht,rfl⟩ := ih z hz
    refine ⟨n,hn,y+t,?_,add_left_comm _ _ _⟩
    rw [stack,Law.mem_support_conv]
    exact ⟨y,hy,t,ht,rfl⟩

private lemma stack_small (s : Pads b) {j : ℕ} (hj : j ≤ 19) (t : ℤ)
    (ht : t ∈ (s.stack (Law.pure 0) j).support) :
    |(t:ℝ)| ≤ 2*j*b.H ∧ distB b.Γ t ≤ 2*j*b.w (19-j) := by
  induction j generalizing t with
  | zero =>
    rw [stack,Law.mem_support_pure] at ht
    simp [ht,distB_zero]
  | succ j ih =>
    rw [stack,Law.mem_support_conv] at ht
    obtain ⟨x,hx,y,hy,rfl⟩ := ht
    obtain ⟨h₁,h₂⟩ := s.small _ _ hx
    obtain ⟨h₃,h₄⟩ := ih (by omega) y hy
    rw [show 19-(j+1) = 18-j by omega]
    have hw := b.w_mono (show 18-j ≤ 19-j by omega)
    push_cast
    constructor
    · linarith only [abs_add_le (x:ℝ) y,h₁,h₃]
    · have h := mul_le_mul_of_nonneg_left hw (show 0 ≤ 2*(j:ℝ) by positivity)
      linarith only [distB_add b.Γ x y,h₂,h₄,h]

private lemma noise_small (s : Pads b) {m : ℕ} (hm : m ≤ 18) (t : ℤ)
    (ht : t ∈ (s.noise m).support) :
    |(t:ℝ)| ≤ 38*b.H ∧ distB b.Γ t ≤ 38*b.w m := by
  obtain ⟨h,h'⟩ := s.stack_small (j:=19-m) (by omega) t ht
  rw [show 19-(19-m) = m by omega] at h'
  have hj : (2:ℝ)*((19-m:ℕ):ℝ) ≤ 38 := by exact_mod_cast (show 2*(19-m) ≤ 38 by omega)
  exact ⟨h.trans (mul_le_mul_of_nonneg_right hj b.H_pos.le),
    h'.trans (mul_le_mul_of_nonneg_right hj (b.w_pos _).le)⟩

private lemma noise_shift (s : Pads b) {m : ℕ} (hm : m ≤ 18)
    {v : ℤ} (hv : |(v:ℝ)| ≤ b.H/b.J) (hd : distB b.Γ v ≤ b.w m/b.J) :
    ((s.noise m).shift v).Close (s.noise m) (2*b.l) := by
  unfold noise
  rw [s.peel _ hm]
  intro F hF
  rw [Law.expect_shift,Law.expect_conv,Law.expect_conv]
  have h := (s.close m v hv hd).conv_right (s.stack (Law.pure 0) (19-(m+1))) F hF
  rw [Law.expect_conv,Law.expect_shift,Law.expect_conv] at h
  simpa only [add_right_comm _ v] using h

private lemma kernel_small (s : Pads b) {m N : ℕ} (hm : m ≤ 18) (hn : b.M ≤ N)
    (hu : N ≤ b.U) (x : ℤ) (hx : x ∈ (s.kernel m N).support) :
    |(x:ℝ)| ≤ 2*N ∧ distB b.Γ x ≤ 40*b.w m := by
  obtain ⟨y,hy,t,ht,rfl⟩ := s.mem_stack ((rectLaw N).map b.k) (19-m) _ hx
  obtain ⟨n,hn',rfl⟩ := (Law.mem_support_map _ _ _).mp hy
  rw [rectLaw_mem (b.hM.trans_le hn),Finset.mem_Icc] at hn'
  have hab : |(n:ℝ)| ≤ N := by exact_mod_cast (show |n| ≤ (N:ℤ) by rw [abs_le]; omega)
  have hn16 : |n| ≤ 16*(b.U:ℤ) := by rw [abs_le]; omega
  obtain ⟨ht₁,ht₂⟩ := s.noise_small hm t ht
  constructor
  · rw [PadSetup.k,Int.cast_add,Int.cast_sub]
    linarith only [abs_add_le ((n:ℝ)-b.r n) t, abs_sub (n:ℝ) (b.r n),
      b.r_small n hn16,hab,ht₁,b.eps_le,b.small_H hn,b.H_pos]
  · linarith only [distB_add b.Γ (b.k n) t,ht₂,b.k_small n hn16,b.z_w hm,b.w_pos m]
end Pads

namespace Pads
variable {b : PadSetup}

private lemma move (s : Pads b) {m : ℕ} (hm : m ≤ 18) (F : ℤ → ℝ)
    (hF : ∀ n, |F n| ≤ 1) (x y : ℤ) (ht : |((x-y:ℤ):ℝ)| ≤ b.H/b.J)
    (hd : distB b.Γ (x-y) ≤ b.w m/b.J) :
    |(s.noise m).expect (fun t => F (x+t)) - (s.noise m).expect (fun t => F (y+t))| ≤
      2*b.l := by
  have h := s.noise_shift hm ht hd (fun t => F (y+t)) (fun t => hF _)
  rw [Law.expect_shift] at h
  simpa only [show ∀ t : ℤ, y + (t+(x-y)) = x+t by intro; ring] using h

private lemma shiftμ (s : Pads b) (m N N' : ℕ) (hm : m < 18)
    (hn : b.M ≤ N) (hu : N ≤ b.U) (hn' : b.M ≤ N') (hu' : N' ≤ b.U)
    (hgap : (N':ℝ) ≤ b.l * N) (v : ℤ) (hv : v ∈ (s.kernel (m+1) N').support) :
    ((s.kernel m N).shift v).Close (s.kernel m N) (6*b.l) := by
  obtain ⟨hv₁,hv₂⟩ := s.kernel_small hm hn' hu' v hv
  have hvI : |v| ≤ 2*(N':ℤ) := by exact_mod_cast hv₁
  have hvN : 2*|(v:ℝ)| / N ≤ 4*b.l := by
    rw [div_le_iff₀ (by exact_mod_cast (b.hM.trans_le hn))]
    linarith only [hv₁,hgap]
  have hp : 0 < N := b.hM.trans_le hn
  intro F hF
  rw [Law.expect_shift,expect_kernel,expect_kernel]
  let G := fun n => (s.noise m).expect (fun t => F (b.k n+t))
  have hG : ∀ n, |G n| ≤ 1 :=
    fun _ => Law.abs_expect_le_of_bound _ (fun _ _ => hF _)
  have hg := rectLaw_close hp v G hG
  rw [Law.expect_shift] at hg
  apply le_trans (abs_sub_le _ ((rectLaw N).expect (fun n => G (n+v))) _)
  rw [show 6*b.l = 2*b.l + 4*b.l by ring]
  apply add_le_add _ (hg.trans hvN)
  apply law_diff
  intro n h
  rw [rectLaw_mem hp,Finset.mem_Icc] at h
  have hs : |n| ≤ 16*(b.U:ℤ) := by rw [abs_le]; omega
  have ht : |n+v| ≤ 16*(b.U:ℤ) := by rw [abs_le] at hvI ⊢; omega
  dsimp only [G]
  simp only [add_right_comm (b.k n) _ v]
  apply s.move hm.le F hF
  · rw [show b.k n + v - b.k (n+v) = b.r (n+v) - b.r n by unfold PadSetup.k; ring,
      Int.cast_sub]
    linarith only [abs_sub (b.r (n+v):ℝ) (b.r n),b.r_small _ ht,b.r_small _ hs,b.eps_H,
      b.eps_pos]
  · rw [add_comm (b.k n) v]
    have hs₁ := distB_add b.Γ v (b.k n)
    have hs₂ := distB_sub b.Γ (v+b.k n) (b.k (n+v))
    linarith only [hs₁,hs₂,b.k_small _ ht,b.k_small _ hs,hv₂,b.z_le hm.le,b.w_step m,b.w_pos (m+1)]

private lemma wide (s : Pads b) :
    ∃ ϑ : Law ℤ, (∀ t ∈ ϑ.support, distB b.Γ t ≤ 2*b.a) ∧
      ∀ (m N : ℕ), m ≤ 18 → b.M ≤ N → N ≤ b.U →
        ∀ v ∈ (s.kernel m N).support, (ϑ.shift v).Close ϑ (2*b.l) := by
  have hp : 0 < b.U := b.hM.trans_le b.hU
  have hj := b.J_pos
  obtain ⟨ϑ,hϑ,ht⟩ := kernel_exists b.Γ (H := 4*b.J*b.U) b.hl b.hu (by positivity) b.a_pos
  refine ⟨ϑ,fun t h => (hϑ t h).2,?_⟩
  intro m N hm hn hu v hv
  obtain ⟨hv₁,hv₂⟩ := s.kernel_small hm hn hu v hv
  apply ht v _ (hv₂.trans (b.w_a m))
  change |(v:ℝ)| ≤ 4*b.J*b.U/b.J
  rw [mul_right_comm, mul_div_cancel_right₀ _ hj.ne']
  have hnU : (N:ℝ) ≤ b.U := by exact_mod_cast hu
  linarith

end Pads

/- For a uniform rectangle, the simultaneous shift of both coordinates by a
function of their difference preserves all but a boundary strip. -/

private lemma sum_remainder {α : Type} {A S : Finset α} (h : A ⊆ S)
    (F : α → ℝ) (hF : ∀ x, |F x| ≤ 1) :
    |∑ x ∈ S, F x - ∑ x ∈ A, F x| ≤ (S.card:ℝ) - A.card := by
  rw [← Finset.sum_sdiff_eq_sub h]
  calc
    _ ≤ ∑ x ∈ S \ A, |F x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ S \ A, (1:ℝ) := Finset.sum_le_sum fun x _ => hF x
    _ = _ := by simp [Finset.card_sdiff_of_subset h, Nat.cast_sub (Finset.card_le_card h)]

private lemma shear_aux {α : Type} {A S : Finset α} (h : A ⊆ S)
    (e : α → α) (he : Function.Injective e) (ha : ∀ x ∈ A, e x ∈ S)
    (F : α → ℝ) (hF : ∀ x, |F x| ≤ 1) :
    |∑ x ∈ S, F (e x) - ∑ x ∈ S, F x| ≤ 2*((S.card:ℝ) - A.card) := by
  have h' : A.image e ⊆ S := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact ha _ hx
  have hb := sum_remainder h' F hF
  rw [Finset.sum_image he.injOn,Finset.card_image_of_injective _ he,abs_sub_comm] at hb
  apply le_trans (abs_sub_le _ (∑ x ∈ A, F (e x)) _)
  rw [two_mul]
  exact add_le_add (sum_remainder h (fun x => F (e x)) fun x => hF _) hb

private def shear (r : ℤ → ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 - r (p.1-p.2), p.2 - r (p.1-p.2))

private lemma shear_inj (r : ℤ → ℤ) : Function.Injective (shear r) := by
  rintro ⟨x,y⟩ ⟨z,w⟩ h
  simp only [shear,Prod.mk.injEq] at h
  have he : x-y=z-w := by omega
  rw [he] at h
  ext <;> simp only <;> omega

private def inset (N : ℕ) (v : ℤ) := Finset.Icc (1+v) ((N:ℤ)-v)

private lemma inset_count (N : ℕ) (v : ℤ) (_hv : 0 ≤ v) (hN : 2*v ≤ N) :
    ((inset N v).card : ℝ) = (N:ℝ)-2*v := by
  unfold inset
  rw [Int.card_Icc]
  have hx : 0 ≤ ((N:ℤ)-v)+1-(1+v) := by omega
  rw [← Int.cast_natCast,Int.toNat_of_nonneg hx]
  push_cast
  ring

private lemma shear_sum (b : PadSetup) {N : ℕ} (hn : b.M ≤ N) (hu : N ≤ b.U)
    (F : ℤ → ℝ) (hF : ∀ n, |F n| ≤ 1) :
    |(∑ n ∈ Finset.Icc (1:ℤ) N, ∑ y ∈ Finset.Icc (1:ℤ) b.U, F (n-b.r (n-y))) -
      (∑ n ∈ Finset.Icc (1:ℤ) N, ∑ _y ∈ Finset.Icc (1:ℤ) b.U, F n)| ≤
      8*b.eps*b.U := by
  let v := ⌊b.eps⌋
  have hv : 0 ≤ v := Int.floor_nonneg.mpr b.eps_pos.le
  have hv' : (v:ℝ) ≤ b.eps := Int.floor_le _
  have h1 : 2*v ≤ (N:ℤ) := by
    have h : 2*(v:ℝ) ≤ (N:ℝ) := by linarith [b.eps_le,b.small_H hn,b.H_pos]
    exact_mod_cast h
  have h2 : 2*v ≤ (b.U:ℤ) := by omega
  let A := inset N v ×ˢ inset b.U v
  let S := Finset.Icc (1:ℤ) N ×ˢ Finset.Icc (1:ℤ) b.U
  have hsub : A ⊆ S := by
    intro p hp
    simp only [A,S,inset,Finset.mem_product,Finset.mem_Icc] at hp ⊢
    omega
  have hmap : ∀ p ∈ A, shear b.r p ∈ S := by
    rintro ⟨n,y⟩ hp
    simp only [A,S,inset,Finset.mem_product,Finset.mem_Icc,shear] at hp ⊢
    have ha : |b.r (n-y)| ≤ v := by
      apply Int.le_floor.mpr
      simpa only [Int.cast_abs] using b.r_small (n-y)
        (by rw [abs_le]; omega)
    rw [abs_le] at ha
    omega
  have h := shear_aux hsub (shear b.r) (shear_inj _) hmap (fun p => F p.1) (fun p => hF _)
  simp only [A,S,shear,Finset.sum_product,Finset.card_product,Nat.cast_mul,
    inset_count N v hv h1,inset_count b.U v hv h2] at h
  apply h.trans
  have cu : (N:ℝ) ≤ b.U := by exact_mod_cast hu
  have cv : 0 ≤ (v:ℝ) := by exact_mod_cast hv
  have cc (j : ℕ) : ((Finset.Icc (1:ℤ) j).card : ℝ) = j := by simp
  rw [cc,cc]
  nlinarith only [mul_le_mul_of_nonneg_left cu cv,
    mul_le_mul_of_nonneg_right hv' (Nat.cast_nonneg (α:=ℝ) b.U),sq_nonneg (v:ℝ)]

private lemma shear_law (b : PadSetup) {N : ℕ} (hn : b.M ≤ N) (hu : N ≤ b.U)
    (F : ℤ → ℝ) (hF : ∀ n, |F n| ≤ 1) :
    |(rectLaw b.U).expect (fun y => (rectLaw N).expect
      (fun n => F (n-b.r (n-y)))) - (rectLaw N).expect F| ≤ b.l := by
  have hN : 0 < N := b.hM.trans_le hn
  have hU : 0 < b.U := hN.trans_le hu
  have hnr : 0 < (N:ℝ) := by exact_mod_cast hN
  have hur : 0 < (b.U:ℝ) := by exact_mod_cast hU
  have hs := shear_sum b hn hu F hF
  rw [Law.expect_swap]
  have hconst : (rectLaw N).expect F =
      (rectLaw N).expect (fun n => (rectLaw b.U).expect (fun _ => F n)) := by
    simp only [Law.expect_const]
  rw [hconst]
  simp only [rectLaw_apply hN,rectLaw_apply hU,← Finset.mul_sum]
  rw [← mul_sub,← mul_sub,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hnr),
      abs_of_pos (inv_pos.mpr hur),inv_mul_le_iff₀ hnr,inv_mul_le_iff₀ hur]
  apply hs.trans
  have h : 8*b.eps ≤ (N:ℝ)*b.l := by nlinarith only [b.eps_le,b.H_le hn,b.H_pos]
  exact (mul_le_mul_of_nonneg_right h hur.le).trans_eq (mul_comm _ _)

namespace PadSetup

private def p (b : PadSetup) (Y : ℤ) := -b.k Y

private lemma align (b : PadSetup) (y n u v w : ℤ) (he : u+v+w=y)
    (hn : |n| ≤ 16*(b.U:ℤ)) (hy : |n-y| ≤ 16*(b.U:ℤ))
    (hu : |u| ≤ 16*(b.U:ℤ)) (hv : |v| ≤ 16*(b.U:ℤ)) (hw : |w| ≤ 16*(b.U:ℤ)) :
    let x := y + b.p u + b.p v + b.p w + b.k n
    let z := n - b.r (n-y)
    |((x-z:ℤ):ℝ)| ≤ b.H/b.J ∧ distB b.Γ (x-z) ≤ b.w 0/b.J := by
  intro x z
  constructor
  · have hd : x-z=b.r u+b.r v+b.r w-b.r n+b.r (n-y) := by
      unfold x z p k
      omega
    rw [hd,← b.eps_H]
    push_cast
    have hu' := b.r_small u hu
    have hv' := b.r_small v hv
    have hw' := b.r_small w hw
    have hn' := b.r_small n hn
    have hy' := b.r_small _ hy
    rw [abs_le] at hu' hv' hw' hn' hy' ⊢
    constructor <;> linarith [b.eps_pos]
  · have hd : x-z=b.k n-b.k u-b.k v-b.k w-b.k (n-y) := by
      unfold x z p k
      ring
    rw [hd]
    linarith only [distB_sub b.Γ (b.k n) (b.k u),
      distB_sub b.Γ (b.k n-b.k u) (b.k v),
      distB_sub b.Γ (b.k n-b.k u-b.k v) (b.k w),
      distB_sub b.Γ (b.k n-b.k u-b.k v-b.k w) (b.k (n-y)),
      b.k_small _ hn,b.k_small _ hu,b.k_small _ hv,b.k_small _ hw,b.k_small _ hy,
      b.z_le (show 0 ≤ 18 by decide),b.z_pos]

private lemma phase (b : PadSetup) {t : ℤ} (ht : distB b.Γ t ≤ b.l^2)
    {i : ℤ} (hi : 1 ≤ i) (hi' : i ≤ 3) : SmallPhase b.Γ (i*t) (3*b.l^2) := by
  apply (distB_le _ _ (by positivity)).mp
  interval_cases i
  · rw [one_mul]
    linarith [sq_nonneg b.l]
  · rw [two_mul]
    linarith [distB_add b.Γ t t,sq_nonneg b.l]
  · rw [show 3*t=t+t+t by ring]
    linarith [distB_add b.Γ t t,distB_add b.Γ (t+t) t]

end PadSetup

namespace Pads
variable {b : PadSetup}

private lemma uniform_noise (s : Pads b) {N : ℕ} (hn : b.M ≤ N)
    (F : ℤ → ℝ) (hF : ∀ z, |F z| ≤ 1) :
    |(rectLaw N).expect (fun n => (s.noise 0).expect (fun t => F (n+t))) -
      (rectLaw N).expect F| ≤ b.l := by
  rw [Law.expect_swap]
  conv_lhs =>
    enter [1,2]
    rw [← Law.expect_const (s.noise 0) ((rectLaw N).expect F)]
  apply law_diff
  intro t ht
  have h := rectLaw_close (b.hM.trans_le hn) t F hF
  rw [Law.expect_shift] at h
  apply h.trans
  rw [div_le_iff₀ (by exact_mod_cast (b.hM.trans_le hn))]
  linarith only [(s.noise_small (show 0 ≤ 18 by decide) t ht).1,b.H_le hn,b.H_pos]

private lemma uniform_rebuild (s : Pads b) (N : ℕ) (hn : b.M ≤ N) (hu : N ≤ b.U)
    (Y₁ Y₂ Y₃ : ℤ → ℤ)
    (hY : ∀ y ∈ Finset.Icc (1:ℤ) b.U, Y₁ y + Y₂ y + Y₃ y = y ∧
        |Y₁ y| ≤ 16 * (b.U:ℤ) ∧ |Y₂ y| ≤ 16 * (b.U:ℤ) ∧ |Y₃ y| ≤ 16 * (b.U:ℤ))
    (F : ℤ → ℝ) (hF : ∀ z, |F z| ≤ 1) :
    |(rectLaw b.U).expect (fun y =>
        (s.kernel 0 N).expect (fun τ => F (y+b.p (Y₁ y)+b.p (Y₂ y)+b.p (Y₃ y)+τ))) -
        (rectLaw N).expect F| ≤ 4*b.l := by
  let G := fun n => (s.noise 0).expect (fun t => F (n+t))
  have hG : ∀ n, |G n| ≤ 1 :=
    fun _ => Law.abs_expect_le_of_bound _ (fun _ _ => hF _)
  apply le_trans (abs_sub_le _ ((rectLaw b.U).expect (fun y => (rectLaw N).expect
    (fun n => G (n-b.r (n-y))))) _)
  rw [show 4*b.l=2*b.l+(b.l+b.l) by ring]
  refine add_le_add ?_ ((abs_sub_le _ ((rectLaw N).expect G) _).trans
    (add_le_add (shear_law b hn hu G hG) (s.uniform_noise hn F hF)))
  apply law_diff
  intro y hy
  rw [rectLaw_mem (b.hM.trans_le b.hU)] at hy
  obtain ⟨he,h₁,h₂,h₃⟩ := hY y hy
  rw [s.expect_kernel]
  apply law_diff
  intro n hn'
  rw [rectLaw_mem (b.hM.trans_le hn),Finset.mem_Icc] at hn'
  rw [Finset.mem_Icc] at hy
  have hx := b.align y n _ _ _ he (by rw [abs_le]; omega) (by rw [abs_le]; omega) h₁ h₂ h₃
  dsimp only [G]
  simp only [← add_assoc]
  exact s.move (by decide) F hF _ _ hx.1 hx.2

private lemma kernel_phase (s : Pads b) {ϑ : Law ℤ} (hp : ∀ t ∈ ϑ.support, distB b.Γ t ≤ 2*b.a)
    (N : ℕ) (hn : b.M ≤ N) (hu : N ≤ b.U)
    (τ : ℤ) (hτ : τ ∈ (s.kernel 0 N).support)
    (u₂ : ℤ) (h₂ : u₂ ∈ ϑ.support) (u₃ : ℤ) (h₃ : u₃ ∈ ϑ.support)
    (Y : ℤ) (hY : |Y| ≤ 16 * (b.U:ℤ)) (i : ℤ) (hi : 1 ≤ i) (hi' : i ≤ 3) :
      SmallPhase b.Γ (i * ((τ-u₂-u₃)+b.p Y)) (3*b.l^2) ∧
      SmallPhase b.Γ (i * (u₂+b.p Y)) (3*b.l^2) ∧
      SmallPhase b.Γ (i * (u₃+b.p Y)) (3*b.l^2) := by
  have ht := (s.kernel_small (by decide) hn hu τ hτ).2
  have hw := (b.w_a 0).trans (div_le_self b.a_pos.le b.J_ge)
  have hy : distB b.Γ (b.p Y) ≤ b.w 0 := by
    rw [PadSetup.p, distB_neg]
    exact (b.k_small _ hY).trans (b.z_w (by decide))
  have hl : b.l^2 = 48*b.a := by unfold PadSetup.a; ring
  have hh₂ := hp u₂ h₂
  have hh₃ := hp u₃ h₃
  refine ⟨b.phase ?_ hi hi',b.phase ?_ hi hi',b.phase ?_ hi hi'⟩
  · linarith only [distB_add b.Γ (τ-u₂-u₃) (b.p Y),distB_sub b.Γ τ u₂,
      distB_sub b.Γ (τ-u₂) u₃,hy,ht,hw,hl,hh₂,hh₃,b.w_pos 0]
  · linarith only [distB_add b.Γ u₂ (b.p Y),hy,hw,hl,hh₂,b.w_pos 0]
  · linarith only [distB_add b.Γ u₃ (b.p Y),hy,hw,hl,hh₃,b.w_pos 0]

private lemma finish (s : Pads b) : Nonempty (Rebuild b.Γ b.M b.U b.l) := by
  obtain ⟨ϑ,hϑ,hv⟩ := s.wide
  let K : KernelFamily b.M b.U b.l := ⟨ϑ,s.Z,s.kernel,fun m N hm _ _ => s.split m N hm,
    hv,s.shiftμ⟩
  refine ⟨⟨K,b.p,?_,s.kernel_phase hϑ,?_⟩⟩
  · simp [PadSetup.p,PadSetup.k,b.rep.1]
  · intro N hn hu Y₁ Y₂ Y₃ hY F hF
    have hh := s.uniform_rebuild N hn hu Y₁ Y₂ Y₃ hY F hF
    rw [rectLaw_apply (b.hM.trans_le b.hU),rectLaw_apply (b.hM.trans_le hn)] at hh
    exact hh

end Pads

theorem rebuild_exists (Γ : Frequencies) {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1/100)
    {M U : ℕ} (hM : 0 < M) (hU : M ≤ U) {r : ℤ → ℤ} (hr : Represents Γ M U l r) :
    Nonempty (Rebuild Γ M U l) := by
  let b : PadSetup := ⟨Γ,M,U,l,r,hM,hU,hl,hl',hr⟩
  obtain ⟨s⟩ := pads_exist b
  exact s.finish

/- Finite real version of Qiu, Hexagon 2612.03576v1, Lemma 4.1.
The third column needs no row restriction. We erase six positions in
each of the other two columns. A single finite vector samples all
the auxiliary kernel lengths at a given stage. -/
namespace CancelAux

open Function

abbrev V := Fin 6 → ℤ
abbrev X := ℤ × ℤ × ℤ
abbrev Test := V → X → ℝ

def axis (q : ℕ) (t : ℤ) : X :=
  if q = 0 then (t,0,0) else if q = 1 then (0,t,0) else (0,0,t)

lemma axis_add (q : ℕ) (a b : ℤ) : axis q (a+b) = axis q a + axis q b := by
  unfold axis
  by_cases h : q = 0 <;> by_cases k : q = 1 <;> simp [h,k]

def Small (F : Test) : Prop := ∀ v x, |F v x| ≤ 1
def Row (i : Fin 6) (F : Test) : Prop :=
  ∀ (v : V) (a : ℤ) (x : X), F (update v i a) x = F v x
def Col (q : ℕ) (F : Test) : Prop :=
  ∀ (v : V) (x : X) (t : ℤ), F v (x + axis q t) = F v x

lemma unit_mul {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans (by norm_num)

lemma Small.mul {F G : Test} (h : Small F) (k : Small G) :
    Small (fun v x => F v x * G v x) :=
  fun v x => unit_mul (h v x) (k v x)

lemma Row.mul {i : Fin 6} {F G : Test} (h : Row i F) (k : Row i G) :
    Row i (fun v x => F v x * G v x) := by
  intro v a x
  dsimp only; rw [h, k]

lemma Col.mul {q : ℕ} {F G : Test} (h : Col q F) (k : Col q G) :
    Col q (fun v x => F v x * G v x) := by
  intro v x t
  dsimp only; rw [h, k]

/-- Products in the remaining positions after erasing the first m cells. -/
inductive Allowed (m : ℕ) : Test → Prop
  | cell {F : Test} (i : Fin 6) (q : ℕ) (hq : q < 2) (hi : m ≤ 6*q+i.val)
      (hs : Small F) (hr : Row i F) (hc : Col q F) : Allowed m F
  | finalCol {F : Test} (hs : Small F) (hc : Col 2 F) : Allowed m F
  | join {F G : Test} (hf : Allowed m F) (hg : Allowed m G) :
      Allowed m (fun v x => F v x * G v x)

lemma Allowed.small {m : ℕ} {F : Test} (h : Allowed m F) : Small F := by
  induction h with
  | cell _ _ _ _ hs => exact hs
  | finalCol hs => exact hs
  | join _ _ ih ik => exact ih.mul ik

lemma Allowed.last {F : Test} (h : Allowed 12 F) : Col 2 F := by
  induction h with
  | cell i q hq hi => omega
  | finalCol _ hc => exact hc
  | join _ _ ih ik => exact ih.mul ik

lemma allowed_one (m : ℕ) : Allowed m (fun _ _ => 1) :=
  .finalCol (by intro v x; simp) (fun _ _ _ => rfl)

lemma allowed_prod {m : ℕ} (F : Fin 6 → Test) (h : ∀ i, Allowed m (F i)) (s : Finset (Fin 6)) :
    Allowed m (fun v x => ∏ i ∈ s, F i v x) := by
  induction s using Finset.induction_on with
  | empty => simpa using allowed_one m
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).join ih

lemma Allowed.peel {m q : ℕ} {F : Test} (h : Allowed m F) (i : Fin 6) (hm : m = 6*q+i.val) :
    ∃ B G : Test, Small B ∧ Row i B ∧ Col q B ∧ Allowed (m+1) G ∧
      ∀ v x, F v x = B v x * G v x := by
  induction h with
  | @cell F j l hl hj hs hr hc =>
    by_cases e : m = 6*l+j.val
    · have hq : q = l := by omega
      have hi : i = j := Fin.ext (by omega)
      subst j l
      exact ⟨F, _, hs, hr, hc, allowed_one _, by simp⟩
    · exact ⟨fun _ _ => 1, F, by intro v x; simp, fun _ _ _ => rfl,
        fun _ _ _ => rfl, .cell j l hl (by omega) hs hr hc, by simp⟩
  | @finalCol F hs hc =>
    exact ⟨fun _ _ => 1, F, by intro v x; simp, fun _ _ _ => rfl,
      fun _ _ _ => rfl, .finalCol hs hc, by simp⟩
  | join _ _ ih ik =>
    obtain ⟨A, B, ha, ra, ca, hb, h⟩ := ih
    obtain ⟨C, D, hc, rc, cc, hd, k⟩ := ik
    refine ⟨_, _, ha.mul hc, ra.mul rc, ca.mul cc, hb.join hd, ?_⟩
    intro v x
    simp only [h, k]
    ring

lemma Allowed.first {m : ℕ} {F : Test} (h : Allowed m F) (q : ℕ) (b : ℤ) :
    Allowed m (fun v x => F v (x + axis q b)) := by
  induction h with
  | cell i l hl hi hs hr hc =>
    exact .cell i l hl hi (fun v x => hs v _) (fun v a x => hr v a _) (by
      intro v x t
      dsimp only; rw [add_right_comm, hc])
  | finalCol hs hc =>
    exact .finalCol (fun v x => hs v _) (by intro v x t; dsimp only; rw [add_right_comm, hc])
  | join _ _ ih ik => exact ih.join ik

lemma Allowed.second {m q : ℕ} {F : Test} (h : Allowed (m+1) F) (i : Fin 6)
    (hm : m = 6*q+i.val) (a : ℤ) (z : V → ℤ) :
    Allowed (m+1) (fun v x => F (update v i a) (x + axis q (z (update v i a)))) := by
  induction h with
  | @cell F j l hl hj hs hr hc =>
    by_cases e : l = q
    · subst l
      have hij : j ≠ i := by intro H; subst j; omega
      simp only [show ∀ v t u, F v (t + axis q u) = F v t from hc]
      exact .cell j q hl hj (fun v x => hs _ _) (by
        intro v d x
        dsimp only; rw [update_comm hij, hr]) (fun v x t => hc _ _ _)
    · refine .cell i l hl (by omega) (fun v x => hs _ _) ?_ ?_
      · intro v d x
        simp only [update_idem]
      · intro v x t
        dsimp only; rw [add_right_comm, hc]
  | finalCol hs hc =>
    exact .finalCol (fun _ _ => hs _ _) (by intro v x t; dsimp only; rw [add_right_comm, hc])
  | join _ _ ih ik => exact ih.join ik

/-- Common finite sample for a finite family of laws with different underlying types. -/
lemma sampler (μ : ℕ → Law ℤ) (n : ℕ) :
    ∃ R : Law (ℕ → ℤ), ∀ j, j < n → ∀ f : ℤ → ℝ,
      R.expect (fun h => f (h j)) = (μ j).expect f := by
  induction n with
  | zero => exact ⟨Law.pure 0, fun j h => by omega⟩
  | succ n ih =>
    obtain ⟨R,hR⟩ := ih
    refine ⟨(R.prod (μ n)).map (fun p => update p.1 n p.2), ?_⟩
    intro j hj f
    rw [Law.expect_map, Law.expect_prod]
    by_cases h : j = n
    · subst j
      simp only [update_self, Law.expect_const]
    · simp only [update_of_ne h, Law.expect_const]
      exact hR j (by omega) f

lemma diff_exp {α : Type} (P : Law α) {f g : α → ℝ} {b : ℝ}
    (h : ∀ a ∈ P.support, |f a - g a| ≤ b) :
    |P.expect f - P.expect g| ≤ b := by
  rw [← P.expect_sub]
  exact P.abs_expect_le_of_bound h

lemma diff_diff {a b c d e : ℝ} (h : |a - b| ≤ e) (k : |c - d| ≤ e) :
    |(a-c) - (b-d)| ≤ 2*e := by
  rw [show a-c-(b-d) = (a-b)-(c-d) by ring, two_mul]
  exact (abs_sub _ _).trans (add_le_add h k)

lemma diff_coeff {a b r e : ℝ} (hr : |r| ≤ 1) (h : |a-b| ≤ e) :
    |r*a-r*b| ≤ e := by
  rw [← mul_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans h

def cloud (A : Law ℤ) : Law X :=
  (A.prod A).map fun p => (-p.1-p.2,p.1,p.2)

lemma cloud_exp (A : Law ℤ) (f : X → ℝ) :
    (cloud A).expect f = A.expect (fun a => A.expect (fun b => f (-a-b,a,b))) := by
  rw [cloud, Law.expect_map, Law.expect_prod]

/-- Moving a free coordinate onto the dependent one costs one shift. -/
lemma move_zero (A : Law ℤ) (f : X → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (q : ℕ) (t : ℤ) (e : ℝ) (ht : (A.shift t).Close A e) :
    |(cloud A).expect (fun y => f (y + axis q t)) -
      (cloud A).expect (fun y => f (y + axis 0 t))| ≤ e := by
  rw [cloud_exp, cloud_exp]
  by_cases h : q = 0
  · subst q
    rw [sub_self, abs_zero]
    simpa only [Law.expect_const, sub_self, abs_zero] using
      ht (fun _ => 0) (by simp)
  by_cases k : q = 1
  · subst q
    have hh := ht (fun a => A.expect (fun b => f (-a-b+t,a,b)))
      (fun a => A.abs_expect_le_of_bound fun _ _ => hf _)
    rw [Law.expect_shift] at hh
    simp only [show ∀ a b : ℤ, -(a+t)-b+t = -a-b by intros; omega] at hh
    simpa [axis] using hh
  · apply diff_exp
    intro a _
    have hh := ht (fun b => f (-a-b+t,a,b)) (fun _ => hf _)
    rw [Law.expect_shift] at hh
    simpa [axis, h, k, show ∀ b : ℤ, -a-(b+t)+t = -a-b by intros; omega] using hh

structure Setup where
  M : ℕ
  U : ℕ
  l : ℝ
  γ : ℝ
  θ : ℝ
  K : KernelFamily M U l
  hM : 0 < M
  hl : 0 < l
  hl' : l ≤ 1 / 100
  hg : 0 ≤ γ
  ht : 0 < θ
  ht' : θ ≤ 1
  he : l ≤ θ ^ (2^27 : ℕ)
  P : Law V
  rv : Law ℤ
  res : ∀ (i : Fin 6) (f : V → ℝ),
    P.expect f = P.expect (fun v => rv.expect (fun a => f (update v i a)))
  N : V → ℕ
  L : V → ℕ
  ranges : ∀ v, M ≤ N v ∧ N v ≤ L v ∧ L v ≤ U
  E : V → Prop
  conf : ∀ (i : Fin 6) (v : V),
    rv.expect (fun a => rv.expect (fun b =>
      let x := update v i a
      let y := update v i b
      if E x ∧ E y ∧ l * N y < L x ∧ l * N x < L y
      then (1:ℝ) else 0)) ≤ 4096 * γ ^ (2^27 : ℕ)

namespace Setup
variable (s : Setup)

def coeff (c : V → ℝ) : Prop := (∀ v, |c v| ≤ 1) ∧ ∀ v, ¬ s.E v → c v = 0

def diff (m : ℕ) (v : V) (f : ℤ → ℝ) : ℝ :=
  (s.K.μ m (s.N v)).expect f - (s.K.μ m (s.L v)).expect f

lemma diff_bound (m : ℕ) (v : V) (f : ℤ → ℝ) (hf : ∀ t, |f t| ≤ 1) :
    |s.diff m v f| ≤ 2 := by
  unfold diff
  exact (abs_sub _ _).trans <| by
    simpa only [one_add_one_eq_two] using add_le_add
      ((s.K.μ m (s.N v)).abs_expect_le_of_bound (f := f) (fun t _ => hf t))
      ((s.K.μ m (s.L v)).abs_expect_le_of_bound (f := f) (fun t _ => hf t))

lemma diff_free (m : ℕ) (v : V) (f : ℤ → ℝ) (k : ℝ) :
    s.diff m v (fun t => k * f t) = k * s.diff m v f := by
  rw [diff, diff, Law.mul_expect, Law.mul_expect, mul_sub]

lemma diff_swap {α : Type} (m : ℕ) (v : V) (P : Law α) (f : α → ℤ → ℝ) :
    P.expect (fun a => s.diff m v (f a)) =
      s.diff m v (fun t => P.expect (fun a => f a t)) := by
  unfold diff
  rw [Law.expect_sub, Law.expect_swap P, Law.expect_swap P]

lemma diff_comm (m n : ℕ) (v w : V) (f : ℤ → ℤ → ℝ) :
    s.diff m v (fun a => s.diff n w (f a)) =
      s.diff n w (fun b => s.diff m v (fun a => f a b)) := by
  unfold diff
  simp only [Law.expect_sub]
  rw [Law.expect_swap (s.K.μ m (s.N v)) (s.K.μ n (s.N w)),
    Law.expect_swap (s.K.μ m (s.N v)) (s.K.μ n (s.L w)),
    Law.expect_swap (s.K.μ m (s.L v)) (s.K.μ n (s.N w)),
    Law.expect_swap (s.K.μ m (s.L v)) (s.K.μ n (s.L w))]
  ring

lemma diff_split {m : ℕ} (hm : m < 12) (v : V) (f : ℤ → ℝ) :
    s.diff m v f = (s.K.ν m).expect (fun b => s.diff (m+1) v (fun u => f (b+u))) := by
  obtain ⟨h₁,h₂,h₃⟩ := s.ranges v
  unfold diff
  rw [s.K.split m _ (by omega) h₁ (h₂.trans h₃),
    s.K.split m _ (by omega) (h₁.trans h₂) h₃, Law.expect_conv, Law.expect_conv, Law.expect_sub]

def localAvg (m q : ℕ) (F : Test) (v : V) (y : X) : ℝ :=
  s.diff m v fun t => F v (y + axis q t)

def avgPair (m q : ℕ) (c : V → ℝ) (F : Test) : ℝ :=
  s.P.expect fun v => (cloud s.K.ϑ).expect fun y => c v * s.localAvg m q F v y

lemma avg_unroll (m q : ℕ) (c : V → ℝ) (F : Test) :
    s.avgPair m q c F = s.P.expect (fun v => c v *
      s.diff m v (fun t => (cloud s.K.ϑ).expect (fun y => F v (y + axis q t)))) := by
  apply s.P.expect_congr
  intro v _
  rw [Law.mul_expect]
  unfold localAvg
  rw [diff_swap]

lemma avg_move {m : ℕ} (hm : m ≤ 12) (q : ℕ) {c : V → ℝ} (hc : s.coeff c)
    {F : Test} (hf : Small F) :
    |s.avgPair m q c F - s.avgPair m 0 c F| ≤ 4*s.l := by
  rw [avg_unroll, avg_unroll]
  apply diff_exp
  intro v _
  apply diff_coeff (hc.1 v)
  rw [diff, diff, show 4*s.l = 2*(2*s.l) by ring]
  obtain ⟨h₁,h₂,h₃⟩ := s.ranges v
  exact diff_diff
    (diff_exp _ fun t h => move_zero _ _ (hf v) q t _ (s.K.shiftϑ m _ (by omega) h₁
      (h₂.trans h₃) t h))
    (diff_exp _ fun t h => move_zero _ _ (hf v) q t _ (s.K.shiftϑ m _ (by omega)
      (h₁.trans h₂) h₃ t h))

def joint (i : Fin 6) (R : V → V → ℝ) : ℝ :=
  s.P.expect fun v => s.rv.expect fun a => s.rv.expect fun b =>
    R (update v i a) (update v i b)

lemma joint_symm (i : Fin 6) (R : V → V → ℝ) :
    s.joint i (fun v w => R w v) = s.joint i R := by
  exact s.P.expect_congr fun v _ => s.rv.expect_swap s.rv
    (fun a b => R (update v i b) (update v i a))

lemma joint_reduce (i : Fin 6) (R : V → V → ℝ) :
    s.joint i R = s.rv.expect (fun a => s.P.expect (fun v => R v (update v i a))) := by
  rw [Law.expect_swap s.rv s.P, s.res i (fun v => s.rv.expect (fun a => R v (update v i a)))]
  unfold joint
  simp only [update_idem]

lemma joint_add (i : Fin 6) (R T : V → V → ℝ) :
    s.joint i (fun v w => R v w + T v w) = s.joint i R + s.joint i T := by
  simp only [joint, Law.expect_add]

lemma joint_mono (i : Fin 6) {R T : V → V → ℝ} (h : ∀ v w, R v w ≤ T v w) :
    s.joint i R ≤ s.joint i T :=
  s.P.expect_mono fun _ _ => s.rv.expect_mono fun _ _ => s.rv.expect_mono fun _ _ => h _ _

def cross (m q : ℕ) (G : Test) (v w : V) : ℝ :=
  (cloud s.K.ϑ).expect fun y => s.localAvg m q G v y * s.localAvg m q G w y

lemma cross_symm (m q : ℕ) (G : Test) (v w : V) :
    s.cross m q G v w = s.cross m q G w v := by
  exact (cloud s.K.ϑ).expect_congr fun _ _ => mul_comm _ _

lemma cross_bound (m q : ℕ) {G : Test} (hg : Small G) (v w : V) :
    |s.cross m q G v w| ≤ 4 := by
  apply Law.abs_expect_le_of_bound
  intro y _
  rw [abs_mul]
  calc
    _ ≤ (2:ℝ) * 2 := mul_le_mul
      (s.diff_bound m v _ fun _ => hg _ _)
      (s.diff_bound m w _ fun _ => hg _ _) (abs_nonneg _) (by norm_num)
    _ = _ := by norm_num

lemma local_prod (m q : ℕ) {F B G : Test}
    (h : ∀ v x, F v x = B v x * G v x) (hB : Col q B) (v : V) (y : X) :
    s.localAvg m q F v y = B v y * s.localAvg m q G v y := by
  unfold localAvg
  simp only [h, show ∀ v x t, B v (x + axis q t) = B v x from hB]
  exact s.diff_free _ _ _ _

lemma local_square (m q : ℕ) (i : Fin 6) (c : V → ℝ) (G : Test) (v : V) :
    (cloud s.K.ϑ).expect (fun y =>
      (s.rv.expect (fun a => c (update v i a) * s.localAvg m q G (update v i a) y))^2) =
      s.rv.expect (fun a => s.rv.expect (fun b =>
        c (update v i a) * c (update v i b) *
        s.cross m q G (update v i a) (update v i b))) := by
  let A := cloud s.K.ϑ
  let Z := fun y a => c (update v i a) * s.localAvg m q G (update v i a) y
  calc
    _ = A.expect (fun y => s.rv.expect fun a => s.rv.expect fun b =>
        Z y a * Z y b) := by
      simp only [Z, A, Law.mul_expect, Law.expect_mul, sq]
    _ = _ := by
      rw [Law.expect_swap A s.rv]
      apply s.rv.expect_congr
      intro a _
      rw [Law.expect_swap A s.rv]
      apply s.rv.expect_congr
      intro b _
      unfold cross
      rw [← Law.mul_expect]
      apply A.expect_congr
      intro y _
      unfold Z
      ring

/-- The Cauchy–Schwarz step with two independent refreshes of one row. -/
lemma erase_one (m q : ℕ) (i : Fin 6) (c : V → ℝ) {F B G : Test}
    (hb : Small B) (hr : Row i B) (hx : Col q B)
    (h : ∀ v x, F v x = B v x * G v x) :
    s.avgPair m q c F ^ 2 ≤ s.joint i (fun v w => c v * c w * s.cross m q G v w) := by
  let A := cloud s.K.ϑ
  unfold avgPair joint
  rw [s.res i (fun v => A.expect fun y => c v * s.localAvg m q F v y)]
  apply (s.P.sq_expect_le _).trans
  apply s.P.expect_mono
  intro v _
  rw [← s.local_square m q i c G v, Law.expect_swap s.rv A]
  apply (A.sq_expect_le _).trans
  apply A.expect_mono
  intro y _
  have he :
      s.rv.expect (fun a => c (update v i a) * s.localAvg m q F (update v i a) y)
      = B v y * s.rv.expect (fun a =>
          c (update v i a) * s.localAvg m q G (update v i a) y) := by
    rw [← Law.mul_expect]
    apply s.rv.expect_congr
    intro a _
    rw [s.local_prod m q h hx, hr, mul_left_comm]
  rw [he, mul_pow]
  apply mul_le_of_le_one_left (sq_nonneg _)
  simpa using pow_le_pow_left₀ (abs_nonneg _) (hb v y) 2

def before (v w : V) : Prop := (s.L v : ℝ) ≤ s.l * s.N w

lemma before_asymm {v w : V} (h : s.before v w) : ¬ s.before w v := by
  have aux (z : V) : s.l * s.N z < s.L z := by
    have hp : (0:ℝ) < s.N z := by exact_mod_cast s.hM.trans_le (s.ranges z).1
    exact (mul_lt_of_lt_one_left hp (by linarith only [s.hl'] : s.l < 1)).trans_le
      (by exact_mod_cast (s.ranges z).2.1)
  exact not_le.mpr ((aux v).trans_le h |>.trans (aux w))

def coef (c : V → ℝ) (v w : V) : ℝ := if s.before v w then c v * c w else 0

def bad (v w : V) : ℝ :=
  if s.E v ∧ s.E w ∧ s.l * s.N w < s.L v ∧ s.l * s.N v < s.L w then 1 else 0

lemma bad_nonneg (v w : V) : 0 ≤ s.bad v w := by unfold bad; split <;> norm_num

lemma ordered_split (m q : ℕ) {c : V → ℝ} (hc : s.coeff c) {G : Test} (hg : Small G)
    (v w : V) :
    c v * c w * s.cross m q G v w ≤ s.coef c v w * s.cross m q G v w +
      s.coef c w v * s.cross m q G w v + 4 * s.bad v w := by
  have hb := s.bad_nonneg v w
  rw [s.cross_symm m q G w v]
  by_cases hvw : s.before v w
  · simp only [coef, ite_eq_left hvw, ite_eq_right (s.before_asymm hvw), zero_mul, add_zero]
    exact le_add_of_nonneg_right (by positivity)
  by_cases hwv : s.before w v
  · simp only [coef, ite_eq_right hvw, ite_eq_left hwv, zero_mul, zero_add, mul_comm (c w) (c v)]
    exact le_add_of_nonneg_right (by positivity)
  simp only [coef, ite_eq_right hvw, ite_eq_right hwv, zero_mul, zero_add]
  by_cases hv : s.E v
  · by_cases hw : s.E w
    · rw [bad, ite_eq_left ⟨hv,hw,lt_of_not_ge hvw,lt_of_not_ge hwv⟩, mul_one]
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (unit_mul (hc.1 v) (hc.1 w))).trans
        (s.cross_bound m q hg v w)
    · rw [hc.2 _ hw, mul_zero, zero_mul]
      positivity
  · rw [hc.2 _ hv, zero_mul, zero_mul]
    positivity

lemma bound_pairs (m q : ℕ) (i : Fin 6) {c : V → ℝ} (hc : s.coeff c)
    {G : Test} (hg : Small G) :
    s.joint i (fun v w => c v * c w * s.cross m q G v w) ≤
      2 * s.joint i (fun v w => s.coef c v w * s.cross m q G v w) +
        16384 * s.γ ^ (2^27 : ℕ) := by
  apply (s.joint_mono i (s.ordered_split m q hc hg)).trans
  rw [joint_add, joint_add, s.joint_symm i (fun v w => s.coef c v w * s.cross m q G v w),
    two_mul]
  apply add_le_add_right
  have h : s.joint i s.bad ≤ 4096 * s.γ ^ (2^27:ℕ) := s.P.expect_le (fun v _ => s.conf i v)
  have eq : s.joint i (fun v w => 4*s.bad v w) = 4*s.joint i s.bad := by
    simp only [joint, Law.mul_expect]
  rw [eq]
  linarith only [h]

lemma diff_right (m : ℕ) (v : V) (f : ℤ → ℝ) (k : ℝ) :
    s.diff m v (fun t => f t * k) = s.diff m v f * k := by
  rw [diff, diff, Law.expect_mul, Law.expect_mul, sub_mul]

lemma shift_long {m : ℕ} (hm : m < 12) {v w : V} (h : s.before v w)
    {n : ℕ} (hn : s.M ≤ n) (hn' : n ≤ s.L v) {u : ℤ}
    (hu : u ∈ (s.K.μ (m+1) n).support) (g : ℤ → ℝ) (hg : ∀ t, |g t| ≤ 1) :
    |s.diff m w g - s.diff m w (fun t => g (t+u))| ≤ 12*s.l := by
  obtain ⟨hw, hw', hw''⟩ := s.ranges w
  have H (l : ℕ) (hl : s.N w ≤ l) (hl' : l ≤ s.U) :
      |(s.K.μ m l).expect g - (s.K.μ m l).expect (fun t => g (t+u))| ≤ 6*s.l := by
    have hr : (n:ℝ) ≤ s.l*l := calc
      (n : ℝ) ≤ s.L v := by exact_mod_cast hn'
      _ ≤ s.l * s.N w := h
      _ ≤ s.l*l := mul_le_mul_of_nonneg_left (by exact_mod_cast hl) s.hl.le
    have ht := s.K.shiftμ m l n (by omega) (hw.trans hl) hl' hn
      (hn'.trans (s.ranges v).2.2) hr u hu g hg
    rw [Law.expect_shift, abs_sub_comm] at ht
    exact ht
  rw [diff, diff, show 12*s.l = 2*(6*s.l) by ring]
  exact diff_diff (H _ le_rfl (hw'.trans hw'')) (H _ hw' hw'')

/-- Replace the longer kernel's argument by h+u, after splitting the shorter one. -/
lemma shift_pair {m : ℕ} (hm : m < 12) {v w : V} (h : s.before v w)
    (f g : ℤ → ℝ) (hf : ∀ t, |f t| ≤ 1) (hg : ∀ t, |g t| ≤ 1) :
    |s.diff m v f * s.diff m w g -
      (s.K.ν m).expect (fun b => s.diff m w fun t =>
        s.diff (m+1) v fun u => f (b+u) * g (t+u))| ≤ 24*s.l := by
  rw [s.diff_split hm, ← Law.expect_mul]
  apply diff_exp
  intro b _
  rw [← s.diff_right, s.diff_comm m (m+1) w v]
  have H (n : ℕ) (hn : s.M ≤ n) (hn' : n ≤ s.L v) :
      |(s.K.μ (m+1) n).expect (fun u => f (b+u) * s.diff m w g) -
        (s.K.μ (m+1) n).expect (fun u => s.diff m w fun t => f (b+u) * g (t+u))| ≤
        12*s.l := by
    apply diff_exp
    intro u hu
    rw [s.diff_free]
    exact diff_coeff (hf _) (s.shift_long hm h hn hn' hu g hg)
  obtain ⟨hv,hv',_⟩ := s.ranges v
  rw [show 24*s.l = 2*(12*s.l) by ring]
  exact diff_diff (H _ hv hv') (H _ (hv.trans hv') le_rfl)

def joined (m q : ℕ) (G : Test) (v w : V) (b t : ℤ) : ℝ :=
  (cloud s.K.ϑ).expect fun y => s.diff (m+1) v fun u =>
    G v (y + axis q (b+u)) * G w (y + axis q (t+u))

def main (m q : ℕ) (G : Test) (v w : V) : ℝ :=
  (s.K.ν m).expect fun b => s.diff m w (s.joined m q G v w b)

lemma shift_cross {m : ℕ} (hm : m < 12) (q : ℕ) {G : Test} (hg : Small G)
    {v w : V} (h : s.before v w) :
    |s.cross m q G v w - s.main m q G v w| ≤ 24*s.l := by
  unfold main joined
  simp_rw [← s.diff_swap]
  rw [Law.expect_swap (s.K.ν m)]
  apply diff_exp
  intro y _
  exact s.shift_pair hm h (fun t => G v (y + axis q t)) (fun t => G w (y + axis q t))
    (fun _ => hg _ _) (fun _ => hg _ _)

lemma apply_shift {m : ℕ} (hm : m < 12) (q : ℕ) (i : Fin 6)
    {c : V → ℝ} (hc : s.coeff c) {G : Test} (hg : Small G) :
    s.joint i (fun v w => s.coef c v w * s.cross m q G v w) ≤
      s.joint i (fun v w => s.coef c v w * s.main m q G v w) + 24*s.l := by
  have eq : s.joint i (fun _ _ => 24*s.l) = 24*s.l := by simp only [joint, Law.expect_const]
  nth_rw 1 [← eq]
  rw [← s.joint_add]
  apply s.joint_mono
  intro v w
  by_cases h : s.before v w
  · rw [coef, ite_eq_left h]
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans
      (diff_coeff (unit_mul (hc.1 v) (hc.1 w)) (s.shift_cross hm q hg h)))
  · rw [coef, ite_eq_right h, zero_mul, zero_mul, zero_add]
    exact mul_nonneg (by norm_num) s.hl.le

def Bound (m : ℕ) (B : ℝ) : Prop :=
  ∀ c : V → ℝ, s.coeff c → ∀ F : Test, Allowed m F →
    |s.avgPair m (m/6) c F| ≤ B

lemma move_bound {m : ℕ} (hm : m ≤ 12) (q : ℕ) {B : ℝ} (hb : s.Bound m B)
    {c : V → ℝ} (hc : s.coeff c) {F : Test} (hf : Allowed m F) :
    |s.avgPair m q c F| ≤ B + 8*s.l := by
  have h₁ := s.avg_move hm q hc hf.small
  have h₂ := s.avg_move hm (m/6) hc hf.small
  have h₃ := hb c hc F hf
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith

lemma coeff_pair {c : V → ℝ} (hc : s.coeff c) (i : Fin 6) (a : ℤ) :
    s.coeff (fun v => s.coef c v (update v i a)) := by
  constructor
  · intro v
    unfold coef
    dsimp only
    split
    · exact unit_mul (hc.1 _) (hc.1 _)
    · simp
  · intro v h
    simp only [coef, hc.2 v h, zero_mul, ite_self]

def doubled (G : Test) (q : ℕ) (i : Fin 6) (a b : ℤ) (z : V → ℤ) : Test :=
  fun v x => G v (x + axis q b) * G (update v i a) (x + axis q (z (update v i a)))

lemma joined_eq (m q : ℕ) (G : Test) (i : Fin 6) (a b : ℤ) (z : V → ℤ) (v : V) :
    s.joined m q G v (update v i a) b (z (update v i a)) =
      (cloud s.K.ϑ).expect (s.localAvg (m+1) q (doubled G q i a b z) v) := by
  unfold joined localAvg doubled
  simp only [axis_add,
    ← add_assoc, add_right_comm _ (axis q b), add_right_comm _ (axis q (z (update v i a)))]

lemma joined_bound {m q : ℕ} (hm : m < 12) (i : Fin 6) (he : m = 6*q+i.val)
    {B : ℝ} (hb : s.Bound (m+1) B)
    {c : V → ℝ} (hc : s.coeff c) {G : Test} (hg : Allowed (m+1) G)
    (a b : ℤ) (z : V → ℤ) :
    |s.P.expect (fun v => s.coef c v (update v i a) *
      s.joined m q G v (update v i a) b (z (update v i a)))| ≤ B + 8*s.l := by
  have hh : Allowed (m+1) (doubled G q i a b z) :=
    (hg.first q b).join (hg.second i he a z)
  have ht := s.move_bound hm q hb (s.coeff_pair hc i a) hh
  unfold avgPair at ht
  simp only [Law.mul_expect] at ht
  simp_rw [s.joined_eq]
  exact ht

/-- Aggregate the second copy using a random vector indexed by all lengths. -/
lemma main_bound {m q : ℕ} (hm : m < 12) (i : Fin 6) (he : m = 6*q+i.val)
    {B : ℝ} (hb : s.Bound (m+1) B)
    {c : V → ℝ} (hc : s.coeff c) {G : Test} (hg : Allowed (m+1) G) :
    s.joint i (fun v w => s.coef c v w * s.main m q G v w) ≤ 2*(B+8*s.l) := by
  obtain ⟨R, hR⟩ := sampler (s.K.μ m) (s.U+1)
  rw [s.joint_reduce]
  apply s.rv.expect_le
  intro a _
  unfold main
  simp_rw [← Law.mul_expect]
  rw [Law.expect_swap s.P (s.K.ν m)]
  apply Law.expect_le
  intro b _
  let J := fun (v : V) (h : ℕ → ℤ) (z : V → ℕ) =>
    s.coef c v (update v i a) * s.joined m q G v (update v i a) b (h (z (update v i a)))
  have ha (v : V) :
      s.coef c v (update v i a) * s.diff m (update v i a) (s.joined m q G v (update v i a) b) =
      R.expect (fun h => J v h s.N - J v h s.L) := by
    let w := update v i a
    obtain ⟨_,hn,hl⟩ := s.ranges w
    dsimp only [J]
    rw [Law.expect_sub, Law.mul_expect, Law.mul_expect,
      hR _ (Nat.lt_succ_of_le (hn.trans hl)), hR _ (Nat.lt_succ_of_le hl), diff, mul_sub]
  simp_rw [ha]
  rw [Law.expect_swap s.P R]
  apply R.expect_le
  intro h _
  rw [Law.expect_sub]
  have hn := s.joined_bound hm i he hb hc hg a b (fun w => h (s.N w))
  have hl := s.joined_bound hm i he hb hc hg a b (fun w => h (s.L w))
  change s.P.expect (fun v => J v h s.N) -
    s.P.expect (fun v => J v h s.L) ≤ _
  exact (sub_le_sub (abs_le.mp hn).2 (abs_le.mp hl).1).trans (by linarith)

lemma step {m : ℕ} (hm : m < 12) {B : ℝ} (hb : s.Bound (m+1) B)
    {c : V → ℝ} (hc : s.coeff c) {F : Test} (hf : Allowed m F) :
    s.avgPair m (m/6) c F ^ 2 ≤
      16384 * s.γ ^ (2^27 : ℕ) + 80*s.l + 4*B := by
  let i : Fin 6 := ⟨m % 6, Nat.mod_lt _ (by decide)⟩
  have he : m = 6*(m/6)+i.val := by dsimp [i]; omega
  obtain ⟨A,G,ha,hr,hx,hg,h⟩ := hf.peel i he
  apply (s.erase_one m (m/6) i c ha hr hx h).trans
  apply (s.bound_pairs m (m/6) i hc hg.small).trans
  have h₁ := s.apply_shift hm (m/6) i hc hg.small
  have h₂ := s.main_bound hm i he hb hc hg
  linarith only [h₁,h₂]

lemma last_bound (B : ℝ) (hB : 0 ≤ B) : s.Bound 12 B := by
  intro c _ F hf
  have eq : s.avgPair 12 (12/6) c F = 0 := by
    change s.avgPair 12 2 c F = 0
    have H : ∀ v x t, F v (x + axis 2 t) = F v x := hf.last
    simp only [avgPair, localAvg, H, diff, Law.expect_const, sub_self, mul_zero]
  rw [eq, abs_zero]
  exact hB

lemma induction_bound (h : s.γ+s.θ ≤ 1) {m : ℕ} (hm : m ≤ 12) :
    s.Bound m (512 * (s.γ+s.θ) ^ (2^m : ℕ)) := by
  have ht := s.ht
  have hg := s.hg
  have hn : 0 ≤ s.γ+s.θ := add_nonneg hg ht.le
  induction hm using Nat.decreasingInduction with
  | self => exact s.last_bound _ (by positivity)
  | of_succ m hm ih =>
    intro c hc F hf
    have he : 2^(m+1) ≤ (2^27 : ℕ) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h₁ : s.γ ^ (2^27 : ℕ) ≤ (s.γ+s.θ) ^ (2^(m+1) : ℕ) :=
      (pow_le_pow_left₀ hg (le_add_of_nonneg_right ht.le) _).trans
        (pow_le_pow_of_le_one hn h he)
    have h₂ : s.l ≤ (s.γ+s.θ) ^ (2^(m+1) : ℕ) :=
      s.he.trans ((pow_le_pow_left₀ ht.le (le_add_of_nonneg_left hg) _).trans
        (pow_le_pow_of_le_one hn h he))
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, mul_pow, ← pow_mul, ← pow_succ]
    apply (s.step hm ih hc hf).trans
    linarith only [h₁,h₂, pow_nonneg hn (2^(m+1) : ℕ)]

lemma initial : s.Bound 0 (512*(s.γ+s.θ)) := by
  by_cases h : s.γ+s.θ ≤ 1
  · simpa only [pow_zero,pow_one] using (s.induction_bound h (m := 0) (by decide))
  intro c hc F hf
  apply (show |s.avgPair 0 0 c F| ≤ 2 from ?_).trans (by linarith)
  apply s.P.abs_expect_le_of_bound
  intro v _
  apply Law.abs_expect_le_of_bound
  intro y _
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hc.1 v)).trans
    (s.diff_bound _ _ _ fun t => hf.small _ _)

end Setup

def combined (F G : Fin 6 → V → ℤ → ℤ → ℝ) (H : V → ℤ → ℤ → ℝ) : Test :=
  fun v x => (∏ i, F i v x.2.1 x.2.2) * (∏ i, G i v x.1 x.2.2) * H v x.1 x.2.1

lemma allowed_combined
    (F G : Fin 6 → V → ℤ → ℤ → ℝ) (H : V → ℤ → ℤ → ℝ)
    (hf : ∀ i v a b, |F i v a b| ≤ 1) (hg : ∀ i v a b, |G i v a b| ≤ 1)
    (hh : ∀ v a b, |H v a b| ≤ 1)
    (hf' : ∀ i v t a b, F i (update v i t) a b = F i v a b)
    (hg' : ∀ i v t a b, G i (update v i t) a b = G i v a b) :
    Allowed 0 (combined F G H) := by
  have h₁ : Allowed 0 (fun v x => ∏ i, F i v x.2.1 x.2.2) := by
    apply allowed_prod (fun i v x => F i v x.2.1 x.2.2)
    intro i
    exact .cell i 0 (by decide) (Nat.zero_le _) (fun _ _ => hf _ _ _ _)
      (fun _ _ _ => hf' _ _ _ _ _) (by intro v x t; simp [axis])
  have h₂ : Allowed 0 (fun v x => ∏ i, G i v x.1 x.2.2) := by
    apply allowed_prod (fun i v x => G i v x.1 x.2.2)
    intro i
    exact .cell i 1 (by decide) (Nat.zero_le _) (fun _ _ => hg _ _ _ _)
      (fun _ _ _ => hg' _ _ _ _ _) (by intro v x t; simp [axis])
  have h₃ : Allowed 0 (fun v x => H v x.1 x.2.1) :=
    .finalCol (fun _ _ => hh _ _ _) (by intro v x t; simp [axis])
  exact (h₁.join h₂).join h₃

end CancelAux

open CancelAux in
theorem cancel {M U : ℕ} {lam γ θ : ℝ} (K : KernelFamily M U lam) (hM : 0 < M)
    (hlam : 0 < lam) (hlam' : lam ≤ 1 / 100)
    (hg : 0 ≤ γ) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (ht : lam ≤ θ ^ (2^27 : ℕ))
    (P : Law (Fin 6 → ℤ)) (rv : Law ℤ)
    (hres : ∀ (i : Fin 6) (f : (Fin 6 → ℤ) → ℝ),
      P.expect f = P.expect (fun v => rv.expect (fun a => f (Function.update v i a))))
    (N L : (Fin 6 → ℤ) → ℕ)
    (hNL : ∀ v, M ≤ N v ∧ N v ≤ L v ∧ L v ≤ U)
    (c : (Fin 6 → ℤ) → ℝ) (hc : ∀ v, |c v| ≤ 1)
    (E : (Fin 6 → ℤ) → Prop) (hczero : ∀ v, ¬ E v → c v = 0)
    (hconf : ∀ (i : Fin 6) (v : Fin 6 → ℤ),
      rv.expect (fun a => rv.expect (fun b =>
        let x := Function.update v i a
        let y := Function.update v i b
        if E x ∧ E y ∧ lam * N y < L x ∧ lam * N x < L y
        then (1:ℝ) else 0)) ≤ 4096 * γ ^ (2^27 : ℕ))
    (F G : Fin 6 → (Fin 6 → ℤ) → ℤ → ℤ → ℝ) (H : (Fin 6 → ℤ) → ℤ → ℤ → ℝ)
    (hf : ∀ i v a b, |F i v a b| ≤ 1) (hgf : ∀ i v a b, |G i v a b| ≤ 1)
    (hh : ∀ v a b, |H v a b| ≤ 1)
    (hf' : ∀ i v t a b, F i (Function.update v i t) a b = F i v a b)
    (hgf' : ∀ i v t a b, G i (Function.update v i t) a b = G i v a b) :
    let term := fun v n => (K.μ 0 n).expect (fun τ => K.ϑ.expect (fun u₂ =>
      K.ϑ.expect (fun u₃ =>
        let u₁ := τ - u₂ - u₃
        (∏ i, F i v u₂ u₃) * (∏ i, G i v u₁ u₃) * H v u₁ u₂)))
    |P.expect (fun v => c v * (term v (N v) - term v (L v)))| ≤ 512 * (γ + θ) := by
  let s : Setup := ⟨M,U,lam,γ,θ,K,hM,hlam,hlam',hg,hθ,hθ',ht,P,rv,hres,N,L,hNL,E,hconf⟩
  have h := s.initial c ⟨hc,hczero⟩ _ (allowed_combined F G H hf hgf hh hf' hgf')
  rw [Setup.avg_unroll] at h
  have he (a b t : ℤ) : -a-b+t = t-a-b := by omega
  simpa only [s, Setup.diff, cloud_exp, combined, axis, ite_true, zero_div,
    Prod.fst_add, Prod.snd_add, add_zero, he] using h

/- Qiu, Hexagon 2612.03576v1, Section 4, (4.23)–(4.29).
The third column is never eliminated. Six auxiliary coordinates suffice.
We sum over the entire enlarged rectangle, including the zero coefficients,
so that resampling a coordinate never needs a conditional law. -/
namespace ApplyAux

open Finset

abbrev Row := Fin 6 → ℤ
abbrev Point := ℤ × ℤ

def times (U : ℕ) : Finset ℤ := Icc 1 U

lemma times_card (U : ℕ) : (times U).card = U := by
  simp [times, Int.card_Icc]

lemma times_ne {U : ℕ} (h : 0 < U) : (times U).Nonempty :=
  card_pos.mp ((times_card U).symm ▸ h)

def oneLaw {U : ℕ} (h : 0 < U) : Law ℤ := Law.uniform (times U) (times_ne h)

def rowLaw {U : ℕ} (h : 0 < U) : Law Row := Law.iid (Fin 6) (oneLaw h)

def Valid (U : ℕ) (v : Row) : Prop := ∀ i, v i ∈ times U

lemma valid_of_mem {U : ℕ} {h : 0 < U} {v : Row} (hv : v ∈ (rowLaw h).support) :
    Valid U v := by
  intro i
  exact (Law.mem_support_uniform _ _ _).mp ((Law.mem_support_iid _ _ _).mp hv i)

lemma one_expect {U : ℕ} (h : 0 < U) (g : ℤ → ℝ) :
    (oneLaw h).expect g = (U : ℝ)⁻¹ * ∑ t ∈ times U, g t := by
  rw [oneLaw, Law.expect_uniform, times_card]

def offset (v : Row) : ℤ :=
  v 0 + 2 * v 1 + 3 * v 2 + v 3 + 2 * v 4 + 3 * v 5

def second (v : Row) : ℤ := v 3 + v 4 + v 5
def total (v : Row) : ℤ := v 0 + v 1 + v 2 + second v

lemma row_ranges {U : ℕ} {v : Row} (hv : Valid U v) :
    0 ≤ offset v ∧ offset v ≤ 12 * (U:ℤ) ∧ 0 ≤ total v ∧ total v ≤ 6 * (U:ℤ) ∧
    0 ≤ second v ∧ second v ≤ 3 * (U:ℤ) := by
  have h (i : Fin 6) : 1 ≤ v i ∧ v i ≤ (U:ℤ) := mem_Icc.mp (hv i)
  have := h 0
  have := h 1
  have := h 2
  have := h 3
  have := h 4
  have := h 5
  unfold offset total second
  omega

def xx (z : Point) (v : Row) : ℤ := z.1 - offset v
def yy (z : Point) (v : Row) : ℤ := z.2 + total v
def atX (z : Point) (v : Row) : ℕ := (xx z v).toNat
def active (X : Finset ℕ) (U : ℕ) (z : Point) (v : Row) : Prop :=
  0 ≤ xx z v ∧ atX z v ∈ X ∧ yy z v ∈ times U

def place (v : Row) (x : ℕ) (y : ℤ) : Point := ((x : ℤ) + offset v, y - total v)

lemma place_x (v : Row) (x : ℕ) (y : ℤ) : xx (place v x y) v = x := by
  simp [xx, place]

lemma place_y (v : Row) (x : ℕ) (y : ℤ) : yy (place v x y) v = y := by
  simp [yy, place]

lemma place_index (v : Row) (x : ℕ) (y : ℤ) : atX (place v x y) v = x := by
  simp [atX, place_x]

lemma place_active {X : Finset ℕ} {U x : ℕ} {y : ℤ} (v : Row)
    (hx : x ∈ X) (hy : y ∈ times U) : active X U (place v x y) v :=
  ⟨by rw [place_x]; exact_mod_cast Nat.zero_le x, (place_index v x y).symm ▸ hx,
    (place_y v x y).symm ▸ hy⟩

def rect (a l U : ℕ) : Finset Point :=
  Ico (a : ℤ) ((a : ℤ) + l + 12*U) ×ˢ Icc (1 - 6*(U:ℤ)) U

lemma rect_card (a l U : ℕ) (hul : U ≤ l) :
    ((rect a l U).card : ℝ) ≤ 91 * l * U := by
  have hx : (Ico (a : ℤ) ((a : ℤ) + l + 12*U)).card = l + 12*U := by
    rw [Int.card_Ico]
    omega
  have hy : (Icc (1 - 6*(U:ℤ)) U).card = 7*U := by
    rw [Int.card_Icc]
    omega
  rw [rect, card_product, hx, hy]
  have hl : (l + 12*U) * (7*U) ≤ (91*l)*U := by
    calc
      _ ≤ (13*l) * (7*U) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  exact_mod_cast hl

lemma place_mem {X : Finset ℕ} {a l U x : ℕ} {y : ℤ} {v : Row}
    (hX : X ⊆ Ico a (a+l)) (hv : Valid U v) (hx : x ∈ X) (hy : y ∈ times U) :
    place v x y ∈ rect a l U := by
  have h₁ := mem_Ico.mp (hX hx)
  have h₂ : 1 ≤ y ∧ y ≤ (U : ℤ) := mem_Icc.mp hy
  have h₃ := row_ranges hv
  simp only [place, rect, mem_product, mem_Ico, mem_Icc]
  omega

lemma sum_place {X : Finset ℕ} {a l U : ℕ} {v : Row}
    (hX : X ⊆ Ico a (a+l)) (hv : Valid U v) (g : Point → ℝ) :
    (∑ z ∈ rect a l U, if active X U z v then g z else 0) =
      ∑ x ∈ X, ∑ y ∈ times U, g (place v x y) := by
  let S := (rect a l U).filter (fun z => active X U z v)
  rw [← sum_filter]
  calc
    (∑ z ∈ S, g z) =
        ∑ p ∈ X ×ˢ times U, g (place v p.1 p.2) := by
      refine sum_bij' (fun z _ => (atX z v, yy z v)) (fun p _ => place v p.1 p.2)
        ?_ ?_ ?_ ?_ ?_
      · exact fun z hz => mem_product.mpr (mem_filter.mp hz).2.2
      · intro p hp
        obtain ⟨hx, hy⟩ := mem_product.mp hp
        exact mem_filter.mpr ⟨place_mem hX hv hx hy, place_active v hx hy⟩
      · intro z hz
        have h := (mem_filter.mp hz).2.1
        unfold xx at h
        apply Prod.ext <;> simp only [place, atX, xx, yy] <;> omega
      · intro p hp
        simp only [place_index, place_y]
      · intro z hz
        have h := (mem_filter.mp hz).2.1
        congr 1
        unfold xx at h
        apply Prod.ext <;> simp only [place, atX, xx, yy] <;> omega
    _ = _ := sum_product _ _ _

lemma row_inj {z : Point} {v : Row} (i : Fin 6) {a b : ℤ}
    (ha : 0 ≤ xx z (Function.update v i a))
    (hb : 0 ≤ xx z (Function.update v i b))
    (h : atX z (Function.update v i a) = atX z (Function.update v i b)) :
    a = b := by
  have he := congrArg Int.ofNat h
  simp only [atX, Int.ofNat_eq_natCast, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb] at he
  fin_cases i <;> norm_num [xx, offset, Function.update_apply] at he <;> omega

def endpoint (X : Finset ℕ) (U low : ℕ) (z : Point) (N : ℕ → ℕ) (v : Row) : ℕ :=
  if active X U z v then N (atX z v) else low

lemma real_to_nat_clash {r₀ : ℝ} {L n m : ℕ} (hL : 1 ≤ r₀ * (2:ℝ)^L)
    (h : r₀ * (n:ℝ) < m) : n < 2^L * m := by
  have he : (n:ℝ) < 2^L * (m:ℝ) := by
    calc
      (n:ℝ) = 1*n := (one_mul _).symm
      _ ≤ (r₀ * 2^L) * n := by gcongr
      _ = 2^L * (r₀ * n) := by ring
      _ < 2^L * (m:ℝ) := by gcongr
  exact_mod_cast he

lemma pair_average {U : ℕ} (hu : 0 < U) (E : ℤ → ℤ → Prop) [DecidableRel E] :
    (oneLaw hu).expect (fun x => (oneLaw hu).expect (fun y => if E x y then (1:ℝ) else 0)) =
    (U:ℝ)⁻¹ * ((U:ℝ)⁻¹ * (((times U ×ˢ times U).filter fun p => E p.1 p.2).card : ℝ)) := by
  simp only [one_expect, ← Finset.mul_sum]
  congr 2
  rw [← Finset.sum_product (times U) (times U) (fun p => if E p.1 p.2 then (1:ℝ) else 0),
    ← sum_filter]
  simp

lemma scaled_card {U l : ℕ} {b c : ℝ} (hu : 0 < U) (hlu : l ≤ 64*U)
    (hc : 0 ≤ c) (h : b ≤ c*(l:ℝ)^2) :
    (U:ℝ)⁻¹ * ((U:ℝ)⁻¹ * b) ≤ 4096*c := by
  have hu' : 0 < (U:ℝ) := by exact_mod_cast hu
  have hl : (l:ℝ) ≤ 64*U := by exact_mod_cast hlu
  rw [inv_mul_le_iff₀ hu', inv_mul_le_iff₀ hu']
  calc
    b ≤ c*(l:ℝ)^2 := h
    _ ≤ c*(64*(U:ℝ))^2 := by gcongr
    _ = _ := by ring

lemma active_conflict {X : Finset ℕ} {U low L : ℕ} {r₀ γ : ℝ}
    (hu : 0 < U) {l : ℕ} (hlu : l ≤ 64*U) (hL : 1 ≤ r₀ * (2:ℝ)^L)
    (N M : ℕ → ℕ) (hg : 0 ≤ γ)
    (hconf : (((X ×ˢ X).filter fun p => Conflict L N M p.1 p.2).card : ℝ)
        ≤ γ^(2^27:ℕ) * (l:ℝ)^2)
    (z : Point) (i : Fin 6) (v : Row) :
    (oneLaw hu).expect (fun a => (oneLaw hu).expect (fun b =>
      let x := Function.update v i a
      let y := Function.update v i b
      if active X U z x ∧ active X U z y ∧
        r₀ * endpoint X U low z N y < endpoint X U low z M x ∧
        r₀ * endpoint X U low z N x < endpoint X U low z M y
      then (1:ℝ) else 0)) ≤ 4096*γ^(2^27:ℕ) := by
  let v' (a : ℤ) := Function.update v i a
  let ev (a b : ℤ) := active X U z (v' a) ∧ active X U z (v' b) ∧
    r₀ * endpoint X U low z N (v' b) < endpoint X U low z M (v' a) ∧
    r₀ * endpoint X U low z N (v' a) < endpoint X U low z M (v' b)
  let S := (times U ×ˢ times U).filter fun p => ev p.1 p.2
  let T := (X ×ˢ X).filter fun p => Conflict L N M p.1 p.2
  let r (a : ℤ) := atX z (v' a)
  have hinj : S.card ≤ T.card := by
    apply card_le_card_of_injOn (fun p : ℤ × ℤ => (r p.1, r p.2))
    · intro p hp
      obtain ⟨ha, hb, h₁, h₂⟩ := (mem_filter.mp hp).2
      simp only [endpoint, ite_eq_left ha, ite_eq_left hb] at h₁ h₂
      exact mem_filter.mpr ⟨mem_product.mpr ⟨ha.2.1, hb.2.1⟩,
        real_to_nat_clash hL h₁, real_to_nat_clash hL h₂⟩
    · intro p hp q hq e
      have hp' := (mem_filter.mp hp).2
      have hq' := (mem_filter.mp hq).2
      exact Prod.ext (row_inj i hp'.1.1 hq'.1.1 (congrArg Prod.fst e))
        (row_inj i hp'.2.1.1 hq'.2.1.1 (congrArg Prod.snd e))
  change (oneLaw hu).expect (fun a => (oneLaw hu).expect
    (fun b => if ev a b then (1:ℝ) else 0)) ≤ _
  rw [pair_average hu ev]
  apply scaled_card hu hlu (pow_nonneg hg _)
  exact le_trans (Nat.cast_le.mpr hinj) hconf

/- Each of the three slopes retains its own sampling law. -/
structure Cube where
  A : Type
  P : Law A
  b₁ : A → ℤ → ℤ → ℤ → ℝ
  b₂ : A → ℤ → ℤ → ℤ → ℝ
  b₃ : A → ℤ → ℤ → ℤ → ℝ
  h₁ : ∀ a x y z, |b₁ a x y z| ≤ 1
  h₂ : ∀ a x y z, |b₂ a x y z| ≤ 1
  h₃ : ∀ a x y z, |b₃ a x y z| ≤ 1

def Cube.val (C : Cube) (a : C.A) (x s t u : ℤ) : ℝ :=
  C.b₁ a x t u * C.b₂ a x s u * C.b₃ a x s t

def Cube.mean (C : Cube) (x s t u : ℤ) : ℝ :=
  C.P.expect (fun a => C.val a x s t u)

def Fits (Γ : Frequencies) (R : ℝ) (f : ℤ → ℝ) (C : Cube) : Prop :=
  ∀ (r : ℝ), 0 ≤ r → ∀ x s t u : ℤ,
    SmallPhase Γ s r → SmallPhase Γ t r → SmallPhase Γ u r →
    |f (x+s+t+u) - C.mean x s t u| ≤ Real.exp R * r

lemma get_cube {Γ : Frequencies} {R : ℝ} {f : ℤ → ℝ}
    (h : AtomAt Γ R f) : ∃ C, Fits Γ R f C := by
  obtain ⟨A, P, b, c, d, hb, hc, hd, he⟩ := h.2
  exact ⟨⟨A,P,b,c,d,hb,hc,hd⟩,he⟩

lemma abs_three {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |a*b*c| ≤ 1 := by
  rw [abs_mul, abs_mul]
  calc
    |a| * |b| * |c| ≤ (1:ℝ) * 1 * 1 := by gcongr
    _ = 1 := by norm_num

lemma Cube.mean_bound (C : Cube) (x s t u : ℤ) : |C.mean x s t u| ≤ 1 :=
  C.P.abs_expect_le_of_bound fun a _ =>
    abs_three (C.h₁ a x t u) (C.h₂ a x s u) (C.h₃ a x s t)

lemma three_error {a b c x y z e : ℝ}
    (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (ha' : |a-x| ≤ e) (hb' : |b-y| ≤ e) (hc' : |c-z| ≤ e) :
    |a*b*c-x*y*z| ≤ 3 * e := by
  have he : 0 ≤ e := (abs_nonneg _).trans ha'
  rw [show a*b*c-x*y*z = (a-x)*b*c + x*(b-y)*c + x*y*(c-z) by ring]
  calc
    _ ≤ |(a-x)*b*c| + |x*(b-y)*c| + |x*y*(c-z)| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ e*1*1 + 1*e*1 + 1*1*e := by
      simp only [abs_mul]
      gcongr
    _ = _ := by ring

structure Pack where
  p : Cube
  q : Cube
  r : Cube

abbrev Pack.Sample (C : Pack) := C.p.A × C.q.A × C.r.A

def Pack.sample (C : Pack) : Law C.Sample := C.p.P.prod (C.q.P.prod C.r.P)

def Pack.value (C : Pack) (a : C.Sample) (x y s t u : ℤ) : ℝ :=
  C.p.val a.1 (x+y) s t u *
    C.q.val a.2.1 (x+2*y) (2*s) (2*t) (2*u) *
    C.r.val a.2.2 (x+3*y) (3*s) (3*t) (3*u)

def Pack.good (C : Pack) (Γ : Frequencies) (R : ℝ) (f : Tuple) : Prop :=
  Fits Γ R (f 0) C.p ∧ Fits Γ R (f 1) C.q ∧ Fits Γ R (f 2) C.r

lemma Pack.factor (C : Pack) (x y s t u : ℤ) :
    C.sample.expect (fun a => C.value a x y s t u) =
    C.p.mean (x+y) s t u * C.q.mean (x+2*y) (2*s) (2*t) (2*u) *
      C.r.mean (x+3*y) (3*s) (3*t) (3*u) := by
  unfold sample value Cube.mean
  simp only [Law.expect_prod, Law.mul_expect, Law.expect_mul]

def atTime (f : Tuple) (x n : ℤ) : ℝ :=
  f 0 (x+n) * f 1 (x+2*n) * f 2 (x+3*n)

lemma time_bound {f : Tuple} (hf : Bounded f) (x n : ℤ) : |atTime f x n| ≤ 1 :=
  abs_three (hf _ _) (hf _ _) (hf _ _)

lemma time_avg (f : Tuple) (x : ℤ) (N : ℕ) :
    (N:ℝ)⁻¹ * (∑ n ∈ times N, atTime f x n) = avg f x N := by
  unfold avg
  congr 1
  refine sum_bij' (fun (n : ℤ) _ => n.toNat) (fun (n : ℕ) _ => (n : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    have := mem_Icc.mp ha
    exact mem_Icc.mpr (by omega)
  · intro a ha
    have := mem_Icc.mp ha
    exact mem_Icc.mpr (by omega)
  · intro a ha
    have := mem_Icc.mp ha
    omega
  · intro a ha
    omega
  · intro a ha
    have := mem_Icc.mp ha
    rw [Int.toNat_of_nonneg (show 0 ≤ a by omega)]
    rfl

lemma Pack.approx {Γ : Frequencies} {C : Pack} {R : ℝ} {f : Tuple}
    (hg : C.good Γ R f) (hf : Bounded f) {x y s t u : ℤ} {r : ℝ} (hr : 0 ≤ r)
    (hs : ∀ i : ℤ, 1 ≤ i → i ≤ 3 →
      SmallPhase Γ (i*s) r ∧ SmallPhase Γ (i*t) r ∧ SmallPhase Γ (i*u) r) :
    |atTime f x (y+s+t+u) - C.sample.expect (fun a => C.value a x y s t u)| ≤
      3 * (Real.exp R * r) := by
  rw [C.factor]
  have ha := hs 1 le_rfl (by decide)
  simp only [one_mul] at ha
  have hb := hs 2 (by decide) (by decide)
  have hc := hs 3 (by decide) le_rfl
  unfold atTime
  rw [show x + (y+s+t+u) = x+y+s+t+u by ring,
    show x + 2*(y+s+t+u) = x+2*y+2*s+2*t+2*u by ring,
    show x + 3*(y+s+t+u) = x+3*y+3*s+3*t+3*u by ring]
  exact three_error (hf _ _) (hf _ _) (C.p.mean_bound ..) (C.q.mean_bound ..)
    (hg.1 r hr _ _ _ _ ha.1 ha.2.1 ha.2.2)
    (hg.2.1 r hr _ _ _ _ hb.1 hb.2.1 hb.2.2)
    (hg.2.2 r hr _ _ _ _ hc.1 hc.2.1 hc.2.2)

variable {Γ : Frequencies} {M₀ U : ℕ} {R : ℝ}

lemma mean_error {A : Type} (P : Law A) {f g : A → ℝ} {e : ℝ}
    (h : ∀ a ∈ P.support, |f a - g a| ≤ e) : |P.expect f - P.expect g| ≤ e := by
  rw [← P.expect_sub]
  exact P.abs_expect_le_of_bound h

lemma fixed_error {A : Type} (P : Law A) {f : A → ℝ} {x e : ℝ}
    (h : ∀ a ∈ P.support, |x - f a| ≤ e) : |x - P.expect f| ≤ e := by
  have h' := mean_error P (f := fun _ => x) (g := f) h
  rw [P.expect_const] at h'
  exact h'

lemma sweep {A : Type} (P : Law A) (Q T : Law ℤ) (g : A → ℤ → ℤ → ℤ → ℝ) :
    P.expect (fun a => Q.expect (fun t => T.expect (fun y => T.expect (fun z => g a t y z)))) =
    Q.expect (fun t => T.expect (fun y => T.expect (fun z => P.expect (fun a => g a t y z)))) := by
  rw [P.expect_swap Q (fun a t => T.expect (fun y => T.expect (fun z => g a t y z)))]
  apply Q.expect_congr
  intro t _
  rw [P.expect_swap T (fun a y => T.expect (fun z => g a t y z))]
  apply T.expect_congr
  intro y _
  exact P.expect_swap T (fun a z => g a t y z)

def tested (D : Rebuild Γ M₀ U (lam R)) (C : Pack)
    (z : Point) (v : Row) (a : C.Sample) (n : ℕ) : ℝ :=
  (D.K.μ 0 n).expect (fun τ => D.K.ϑ.expect (fun u₂ => D.K.ϑ.expect (fun u₃ =>
    C.value a (xx z v) (yy z v) (τ-u₂-u₃+D.p (yy z v-second v)) (u₂+D.p (second v)) u₃)))

def realTime (D : Rebuild Γ M₀ U (lam R)) (v : Row) (y τ : ℤ) : ℤ :=
  y + D.p (y-second v) + D.p (second v) + D.p 0 + τ

lemma components {v : Row} (hv : Valid U v) {y : ℤ} (hy : y ∈ times U) :
    y-second v + second v + 0 = y ∧
      |y-second v| ≤ 16*(U:ℤ) ∧ |second v| ≤ 16*(U:ℤ) ∧ |(0:ℤ)| ≤ 16*(U:ℤ) := by
  have h := row_ranges hv
  have h' := mem_Icc.mp hy
  simp only [abs_le]
  omega

lemma time_small (D : Rebuild Γ M₀ U (lam R)) {v : Row} (hv : Valid U v)
    {n : ℕ} (hn : M₀ ≤ n) (hn' : n ≤ U) {y : ℤ} (hy : y ∈ times U)
    {τ u₂ u₃ : ℤ} (ht : τ ∈ (D.K.μ 0 n).support) (h₂ : u₂ ∈ D.K.ϑ.support)
    (h₃ : u₃ ∈ D.K.ϑ.support) (i : ℤ) (hi : 1 ≤ i) (hi' : i ≤ 3) :
    SmallPhase Γ (i*(τ-u₂-u₃+D.p (y-second v))) (3*lam R^2) ∧
    SmallPhase Γ (i*(u₂+D.p (second v))) (3*lam R^2) ∧
    SmallPhase Γ (i*u₃) (3*lam R^2) := by
  have h := D.small n hn hn' τ ht u₂ h₂ u₃ h₃
  obtain ⟨_,hp,hq,hr⟩ := components hv hy
  refine ⟨(h _ hp i hi hi').1, (h _ hq i hi hi').2.1, ?_⟩
  simpa only [D.p_zero, add_zero] using (h _ hr i hi hi').2.2

lemma test_error (D : Rebuild Γ M₀ U (lam R)) {C : Pack} {f : Tuple}
    (hg : C.good Γ R f) (hf : Bounded f) {v : Row} (hv : Valid U v) (x : ℕ)
    {n : ℕ} (hn : M₀ ≤ n) (hn' : n ≤ U) {y : ℤ} (hy : y ∈ times U) :
    |(D.K.μ 0 n).expect (fun τ => atTime f x (realTime D v y τ)) -
      C.sample.expect (fun a => tested D C (place v x y) v a n)| ≤
      3 * (Real.exp R * (3*lam R^2)) := by
  simp only [tested, place_x, place_y]
  rw [sweep C.sample (D.K.μ 0 n) D.K.ϑ (fun a τ u₂ u₃ =>
    C.value a x y (τ-u₂-u₃+D.p (y-second v)) (u₂+D.p (second v)) u₃)]
  apply mean_error
  intro τ ht
  apply fixed_error
  intro u₂ h₂
  apply fixed_error
  intro u₃ h₃
  rw [show realTime D v y τ =
    y+(τ-u₂-u₃+D.p (y-second v))+(u₂+D.p (second v))+u₃ by
      unfold realTime
      rw [D.p_zero]
      omega]
  exact Pack.approx hg hf (by positivity) (time_small D hv hn hn' hy ht h₂ h₃)

lemma error_budget (hR : 2 ≤ R) :
    4*lam R + 3 * (Real.exp R * (3*lam R^2)) ≤ 13 * Real.exp (-R) := by
  have h₀ : lam R ≤ Real.exp (-R) := by
    apply Real.exp_le_exp.mpr
    norm_num
    linarith
  have h₁ : lam R ^ 2 ≤ Real.exp (-R) ^ 2 := by
    have hp := lam_pos R
    gcongr
  calc
    _ ≤ 4*Real.exp (-R) + 3*(Real.exp R * (3*Real.exp (-R)^2)) := by gcongr
    _ = _ := by
      rw [show Real.exp R * (3*Real.exp (-R)^2) =
          3*(Real.exp R * Real.exp (-R))*Real.exp (-R) by ring,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      ring

lemma endpoint_error (hR : 2 ≤ R) (hu : 0 < U) (D : Rebuild Γ M₀ U (lam R))
    {C : Pack} {f : Tuple} (hg : C.good Γ R f) (hf : Bounded f) {v : Row}
    (hv : Valid U v) (x : ℕ) {n : ℕ} (hn : M₀ ≤ n) (hn' : n ≤ U) :
    |avg f x n - (oneLaw hu).expect (fun y =>
      C.sample.expect (fun a => tested D C (place v x y) v a n))| ≤ 13*Real.exp (-R) := by
  let F (y : ℤ) := (D.K.μ 0 n).expect (fun τ => atTime f x (realTime D v y τ))
  have hr : |avg f x n - (oneLaw hu).expect F| ≤ 4*lam R := by
    rw [one_expect, ← time_avg, abs_sub_comm]
    exact D.law n hn hn' (fun y => y-second v) (fun _ => second v) (fun _ => 0)
      (fun _ hy => components hv hy) (atTime f x) (time_bound hf x)
  refine le_trans (abs_sub_le _ ((oneLaw hu).expect F) _)
    ((add_le_add hr ?_).trans (error_budget hR))
  apply mean_error
  intro y hy
  exact test_error D hg hf hv x hn hn' ((Law.mem_support_uniform _ _ _).mp hy)

/- Each nonconstant entry in the first two columns omits its own row
coordinate. The formulas below hold even outside the active event. -/
def colF (p : ℤ → ℤ) (C : Pack) (z : Point) (a : C.Sample)
    (i : Fin 6) (v : Row) (t u : ℤ) : ℝ :=
  let x := xx z v
  let y := yy z v
  let b := t + p (second v)
  ![C.p.b₁ a.1 (x+y) b u, C.q.b₁ a.2.1 (x+2*y) (2*b) (2*u),
    C.r.b₁ a.2.2 (x+3*y) (3*b) (3*u), 1, 1, 1] i

def colG (p : ℤ → ℤ) (C : Pack) (z : Point) (a : C.Sample)
    (i : Fin 6) (v : Row) (s u : ℤ) : ℝ :=
  let x := xx z v
  let y := yy z v
  let b := s + p (y-second v)
  ![1, 1, 1, C.p.b₂ a.1 (x+y) b u, C.q.b₂ a.2.1 (x+2*y) (2*b) (2*u),
    C.r.b₂ a.2.2 (x+3*y) (3*b) (3*u)] i

def colH (p : ℤ → ℤ) (C : Pack) (z : Point) (a : C.Sample)
    (v : Row) (s t : ℤ) : ℝ :=
  let x := xx z v
  let y := yy z v
  let b := s + p (y-second v)
  let c := t + p (second v)
  C.p.b₃ a.1 (x+y) b c * C.q.b₃ a.2.1 (x+2*y) (2*b) (2*c) *
    C.r.b₃ a.2.2 (x+3*y) (3*b) (3*c)

lemma boundF (p : ℤ → ℤ) (C : Pack) (z : Point) (a : C.Sample)
    (i : Fin 6) (v : Row) (t u : ℤ) : |colF p C z a i v t u| ≤ 1 := by
  fin_cases i <;> simp [colF, C.p.h₁, C.q.h₁, C.r.h₁]

lemma boundG (p : ℤ → ℤ) (C : Pack) (z : Point) (a : C.Sample)
    (i : Fin 6) (v : Row) (s u : ℤ) : |colG p C z a i v s u| ≤ 1 := by
  fin_cases i <;> simp [colG, C.p.h₂, C.q.h₂, C.r.h₂]

lemma boundH (p : ℤ → ℤ) (C : Pack) (z : Point) (a : C.Sample)
    (v : Row) (s t : ℤ) : |colH p C z a v s t| ≤ 1 :=
  abs_three (C.p.h₃ ..) (C.q.h₃ ..) (C.r.h₃ ..)

lemma omitF (p : ℤ → ℤ) (C : Pack) (z : Point) (a : C.Sample)
    (i : Fin 6) (v : Row) (r t u : ℤ) :
    colF p C z a i (Function.update v i r) t u = colF p C z a i v t u := by
  fin_cases i <;> norm_num [colF, xx, yy, offset, total, second, Function.update_apply] <;>
    congr 1 <;> omega

lemma omitG (p : ℤ → ℤ) (C : Pack) (z : Point) (a : C.Sample)
    (i : Fin 6) (v : Row) (r s u : ℤ) :
    colG p C z a i (Function.update v i r) s u = colG p C z a i v s u := by
  have h : ∀ w : Row, yy z w - second w = z.2 + w 0 + w 1 + w 2 := by
    intro w
    unfold yy total
    omega
  fin_cases i <;> norm_num [colG, h, Function.update_apply] <;>
    congr 1 <;> norm_num [xx, yy, offset, total, second, Function.update_apply] <;> omega

lemma cols (p : ℤ → ℤ) (C : Pack) (z : Point) (a : C.Sample)
    (v : Row) (s t u : ℤ) :
    (∏ i, colF p C z a i v t u) * (∏ i, colG p C z a i v s u) * colH p C z a v s t =
    C.value a (xx z v) (yy z v) (s+p (yy z v-second v)) (t+p (second v)) u := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, colF, colG, colH, Pack.value, Cube.val,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

def coeff (X : Finset ℕ) (U : ℕ) (w : ℕ → ℝ) (z : Point) (v : Row) : ℝ :=
  if active X U z v then w (atX z v) else 0

def entry (D : Rebuild Γ M₀ U (lam R)) (C : Pack) (X : Finset ℕ) (w : ℕ → ℝ)
    (N M : ℕ → ℕ) (z : Point) (v : Row) (a : C.Sample) : ℝ :=
  coeff X U w z v *
    (tested D C z v a (endpoint X U M₀ z N v) -
     tested D C z v a (endpoint X U M₀ z M v))

lemma entry_bound (hR : 2 ≤ R) (hM : 0 < M₀) (hU : M₀ ≤ U)
    (D : Rebuild Γ M₀ U (lam R)) (C : Pack) (X : Finset ℕ)
    (w : ℕ → ℝ) (hw : ∀ x, |w x| ≤ 1)
    (N M : ℕ → ℕ) (hNM : ∀ x ∈ X, M₀ ≤ N x ∧ N x ≤ M x ∧ M x ≤ U)
    {L l : ℕ} (hL : 1 ≤ lam R * (2:ℝ)^L) (hlu : l ≤ 64 * U)
    {γ : ℝ} (hg : 0 ≤ γ)
    (hconf : (((X ×ˢ X).filter fun p => Conflict L N M p.1 p.2).card : ℝ)
      ≤ γ^(2^27:ℕ) * (l:ℝ)^2)
    (z : Point) (a : C.Sample) :
    |(rowLaw (hM.trans_le hU)).expect (fun v => entry D C X w N M z v a)| ≤
      512 * (γ + Real.exp (-R)) := by
  have hu := hM.trans_le hU
  have hends : ∀ v, M₀ ≤ endpoint X U M₀ z N v ∧
      endpoint X U M₀ z N v ≤ endpoint X U M₀ z M v ∧ endpoint X U M₀ z M v ≤ U := by
    intro v
    by_cases he : active X U z v
    · simpa only [endpoint, ite_eq_left he] using hNM (atX z v) he.2.1
    · simp [endpoint, he, hU]
  have hc : ∀ v, |coeff X U w z v| ≤ 1 := by
    intro v
    unfold coeff
    split
    · exact hw _
    · simp
  have hb := cancel D.K hM (lam_pos R) (lam_small hR) hg (Real.exp_pos (-R))
    (Real.exp_le_one_iff.mpr (by linarith)) (lam_le hR)
    (rowLaw hu) (oneLaw hu) (Law.expect_update (oneLaw hu))
    (endpoint X U M₀ z N) (endpoint X U M₀ z M) hends
    (coeff X U w z) hc (active X U z) (fun v hv => by simp [coeff, hv])
    (active_conflict (low := M₀) hu hlu hL N M hg hconf z)
    (colF D.p C z a) (colG D.p C z a) (colH D.p C z a)
    (boundF D.p C z a) (boundG D.p C z a) (boundH D.p C z a)
    (omitF D.p C z a) (omitG D.p C z a)
  simp only [cols] at hb
  exact hb

def sign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

lemma sign_bound (x : ℝ) : |sign x| ≤ 1 := by
  unfold sign
  split <;> norm_num

lemma sign_error {a b s t e : ℝ} (hs : |a-s| ≤ e) (ht : |b-t| ≤ e) :
    |a-b| ≤ sign (a-b) * (s-t) + 2*e := by
  rw [abs_le] at hs ht
  unfold sign
  split
  · rename_i h
    rw [abs_of_nonneg h]
    linarith
  · rename_i h
    rw [abs_of_neg (not_le.mp h)]
    linarith

def phase (f : Tuple) (N M : ℕ → ℕ) (x : ℕ) :=
  sign (avg f x (N x) - avg f x (M x))

def cost (D : Rebuild Γ M₀ U (lam R)) (C : Pack) (X : Finset ℕ)
    (f : Tuple) (N M : ℕ → ℕ) (z : Point) (v : Row) : ℝ :=
  C.sample.expect (entry D C X (phase f N M) N M z v)

lemma rectangle_identity (D : Rebuild Γ M₀ U (lam R)) (C : Pack) (f : Tuple)
    (N M : ℕ → ℕ) {a l : ℕ} {X : Finset ℕ} (hX : X ⊆ Ico a (a+l))
    {v : Row} (hv : Valid U v) :
    (∑ x ∈ X, ∑ y ∈ times U, cost D C X f N M (place v x y) v) =
    ∑ z ∈ rect a l U, cost D C X f N M z v := by
  rw [← sum_place hX hv (fun z => cost D C X f N M z v)]
  apply sum_congr rfl
  intro z hz
  by_cases he : active X U z v
  · exact ite_eq_left he
  · rw [ite_eq_right he]
    delta cost entry
    simp only [coeff, ite_eq_right he, zero_mul, Law.expect_zero]

def readout (hu : 0 < U) (D : Rebuild Γ M₀ U (lam R)) (C : Pack)
    (v : Row) (x n : ℕ) : ℝ :=
  (oneLaw hu).expect (fun y =>
    C.sample.expect (fun a => tested D C (place v x y) v a n))

lemma signed_identity (hu : 0 < U) (D : Rebuild Γ M₀ U (lam R)) (C : Pack)
    (f : Tuple) (N M : ℕ → ℕ) {X : Finset ℕ} {x : ℕ} (hx : x ∈ X) (v : Row) :
    (oneLaw hu).expect (fun y => cost D C X f N M (place v x y) v) =
      phase f N M x * (readout hu D C v x (N x) - readout hu D C v x (M x)) := by
  unfold readout
  rw [← Law.expect_sub, ← Law.mul_expect]
  apply Law.expect_congr
  intro y hy
  have h := place_active v hx ((Law.mem_support_uniform _ _ _).mp hy)
  delta cost entry
  simp only [coeff, endpoint, ite_eq_left h, place_index,
    Law.mul_expect, Law.expect_sub]

lemma one_row_bound (hR : 2 ≤ R) (hu : 0 < U) (D : Rebuild Γ M₀ U (lam R))
    {C : Pack} {f : Tuple} (hg : C.good Γ R f) (hf : Bounded f)
    {v : Row} (hv : Valid U v) (N M : ℕ → ℕ) {x : ℕ} {X : Finset ℕ} (hx : x ∈ X)
    (hn : M₀ ≤ N x ∧ N x ≤ M x ∧ M x ≤ U) :
    (U:ℝ) * |avg f x (N x) - avg f x (M x)| ≤
      (∑ y ∈ times U, cost D C X f N M (place v x y) v) + (U:ℝ)*(26*Real.exp (-R)) := by
  have ha : |avg f x (N x) - readout hu D C v x (N x)| ≤ 13*Real.exp (-R) :=
    endpoint_error hR hu D hg hf hv x hn.1 (hn.2.1.trans hn.2.2)
  have hb : |avg f x (M x) - readout hu D C v x (M x)| ≤ 13*Real.exp (-R) :=
    endpoint_error hR hu D hg hf hv x (hn.1.trans hn.2.1) hn.2.2
  have h := sign_error ha hb
  have he := signed_identity hu D C f N M hx v
  rw [one_expect] at he
  unfold phase at he
  rw [← he] at h
  have hu' : 0 < (U:ℝ) := by exact_mod_cast hu
  calc
    _ ≤ (U:ℝ) * ((U:ℝ)⁻¹ * (∑ y ∈ times U, cost D C X f N M (place v x y) v) +
        2*(13*Real.exp (-R))) := mul_le_mul_of_nonneg_left h hu'.le
    _ = _ := by
      rw [mul_add, mul_inv_cancel_left₀ hu'.ne']
      ring

lemma row_bound (hR : 2 ≤ R) (hu : 0 < U) (D : Rebuild Γ M₀ U (lam R))
    {C : Pack} {f : Tuple} (hg : C.good Γ R f) (hf : Bounded f)
    {a l : ℕ} {X : Finset ℕ} (hX : X ⊆ Ico a (a+l)) (N M : ℕ → ℕ)
    (hNM : ∀ x ∈ X, M₀ ≤ N x ∧ N x ≤ M x ∧ M x ≤ U)
    {v : Row} (hv : Valid U v) :
    (U:ℝ) * (∑ x ∈ X, |avg f x (N x) - avg f x (M x)|) ≤
      (∑ z ∈ rect a l U, cost D C X f N M z v) + X.card*((U:ℝ)*(26*Real.exp (-R))) := by
  rw [mul_sum, ← rectangle_identity D C f N M hX hv]
  calc
    _ ≤ ∑ x ∈ X, ((∑ y ∈ times U, cost D C X f N M (place v x y) v) +
        (U:ℝ)*(26*Real.exp (-R))) :=
      sum_le_sum fun x hx => one_row_bound hR hu D hg hf hv N M hx (hNM x hx)
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]

lemma cost_bound (hR : 2 ≤ R) (hM : 0 < M₀) (hU : M₀ ≤ U)
    (D : Rebuild Γ M₀ U (lam R)) (C : Pack) (X : Finset ℕ)
    (f : Tuple) (N M : ℕ → ℕ) (hNM : ∀ x ∈ X, M₀ ≤ N x ∧ N x ≤ M x ∧ M x ≤ U)
    {L l : ℕ} (hL : 1 ≤ lam R * (2:ℝ)^L) (hlu : l ≤ 64 * U)
    {γ : ℝ} (hg : 0 ≤ γ)
    (hconf : (((X ×ˢ X).filter fun p => Conflict L N M p.1 p.2).card : ℝ)
      ≤ γ^(2^27:ℕ) * (l:ℝ)^2) (z : Point) :
    (rowLaw (hM.trans_le hU)).expect (cost D C X f N M z) ≤ 512 * (γ + Real.exp (-R)) := by
  unfold cost
  rw [Law.expect_swap _ C.sample (entry D C X (phase f N M) N M z)]
  apply Law.expect_le
  intro a _
  exact (le_abs_self _).trans (entry_bound hR hM hU D C X (phase f N M)
    (fun _ => sign_bound _) N M hNM hL hlu hg hconf z a)

lemma final_budget {l U c b : ℕ} {d γ θ : ℝ}
    (hu : 0 < U) (hg : 0 ≤ γ) (hθ : 0 ≤ θ)
    (hc : (c:ℝ) ≤ 91 * l * U) (hb : (b:ℝ) ≤ l)
    (h : (U:ℝ) * d ≤ c * (512*(γ+θ)) + b*((U:ℝ)*(26*θ))) :
    d ≤ (l:ℝ)*10^12*(γ+θ) := by
  have hu' : 0 < (U:ℝ) := by exact_mod_cast hu
  apply le_of_mul_le_mul_left _ hu'
  calc
    _ ≤ _ := h
    _ ≤ (91*(l:ℝ)*U)*(512*(γ+θ)) + l*((U:ℝ)*(26*(γ+θ))) := by gcongr; linarith
    _ = (U:ℝ) * ((l:ℝ)*46618*(γ+θ)) := by ring
    _ ≤ _ := by gcongr; norm_num

end ApplyAux

open ApplyAux in
theorem apply_mean (R : ℝ) (hR : 2 ≤ R) (Γ : Frequencies) (M₀ U : ℕ)
    (hM : 0 < M₀) (hU : M₀ ≤ U) (D : Rebuild Γ M₀ U (lam R))
    (f : Tuple) (hf : ∀ i, AtomAt Γ R (f i)) (L : ℕ) (hL : 1 ≤ lam R * (2:ℝ)^L)
    (a l : ℕ) (hul : U ≤ l) (hlu : l ≤ 64*U)
    (X : Finset ℕ) (hX : X ⊆ Finset.Ico a (a+l)) (N M : ℕ → ℕ)
    (hNM : ∀ x ∈ X, M₀ ≤ N x ∧ N x ≤ M x ∧ M x ≤ U)
    (γ : ℝ) (hg : 0 ≤ γ)
    (hconf : (((X ×ˢ X).filter fun p => Conflict L N M p.1 p.2).card : ℝ)
        ≤ γ^(2^27:ℕ) * (l:ℝ)^2) :
    (∑ x ∈ X, |avg f x (N x) - avg f x (M x)|) ≤
      (l:ℝ) * 10^12 * (γ + Real.exp (-R)) := by
  have hu := hM.trans_le hU
  have hb : Bounded f := fun i => (hf i).1
  obtain ⟨p, hp⟩ := get_cube (hf 0)
  obtain ⟨q, hq⟩ := get_cube (hf 1)
  obtain ⟨r, hr⟩ := get_cube (hf 2)
  let C : Pack := ⟨p,q,r⟩
  have hc : C.good Γ R f := ⟨hp,hq,hr⟩
  have hsize : X.card ≤ l :=
    (Finset.card_le_card hX).trans (by simp)
  refine final_budget hu hg (Real.exp_pos _).le (rect_card a l U hul)
    (Nat.cast_le.mpr hsize) ?_
  let P := rowLaw hu
  let g := cost D C X f N M
  let b := (X.card:ℝ) * ((U:ℝ)*(26 * Real.exp (-R)))
  have hsum : (U:ℝ) * (∑ x ∈ X, |avg f x (N x) - avg f x (M x)|) ≤
      P.expect (fun v => (∑ z ∈ rect a l U, g z v) + b) :=
    P.le_expect fun _ hv => row_bound hR hu D hc hb hX N M hNM (valid_of_mem hv)
  rw [P.expect_add, P.expect_sum _ g, P.expect_const] at hsum
  apply hsum.trans
  apply add_le_add_left
  calc
    _ ≤ ∑ _z ∈ rect a l U, 512 * (γ + Real.exp (-R)) :=
      Finset.sum_le_sum fun z _ => cost_bound hR hM hU D C X f N M hNM hL hlu hg hconf z
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma atomAt_mono {R : ℝ} {g : ℤ → ℝ} {Γ Δ : Frequencies}
    (hg : AtomAt Γ R g) (h : Γ ⊆ Δ) : AtomAt Δ R g := by
  obtain ⟨b,A,P,b₁,b₂,b₃,h₁,h₂,h₃,H⟩ := hg
  refine ⟨b,A,P,b₁,b₂,b₃,h₁,h₂,h₃,?_⟩
  intro ρ hp z t u v ht hu hv
  exact H ρ hp z t u v (fun χ hχ => ht _ (h hχ)) (fun χ hχ => hu _ (h hχ))
    (fun χ hχ => hv _ (h hχ))

private lemma struct_r (R : ℝ) (f : Tuple) (hf : ∀ i, Structured R (f i)) :
    ∃ (Γ : Frequencies) (F : Tuple) (C : ℝ), (Γ.card:ℝ) ≤ 3*R ∧
      (∀ i, AtomAt Γ R (F i)) ∧ |C| ≤ R^3 ∧
      ∀ x n, avg f x n = C * avg F x n := by
  choose c F hc hF he using hf
  have ha (i : Fin 3) : ∃ G : Frequencies, (G.card:ℝ) ≤ R ∧ AtomAt G R (F i) := by
    obtain ⟨bd,G,hG,H⟩ := hF i
    exact ⟨G,hG,bd,H⟩
  choose G hG h using ha
  let Γ := Finset.univ.biUnion G
  have hR : 0 ≤ R := le_trans (abs_nonneg _) (hc 0)
  refine ⟨Γ,F,c 0 * c 1 * c 2,?_,?_,?_,?_⟩
  · have hU := Finset.card_biUnion_le (s := Finset.univ) (t := G)
    calc
      _ ≤ ∑ i, ((G i).card:ℝ) := by exact_mod_cast hU
      _ ≤ ∑ _ : Fin 3, R := Finset.sum_le_sum (fun i _ => hG i)
      _ = 3*R := by simp
  · exact fun i => atomAt_mono (h i)
      (fun _ hχ => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hχ⟩)
  · rw [abs_mul,abs_mul]
    calc
      _ ≤ R*R*R := mul_le_mul (mul_le_mul (hc 0) (hc 1) (abs_nonneg _) hR)
        (hc 2) (abs_nonneg _) (mul_nonneg hR hR)
      _ = R^3 := by ring
  · intro x n
    unfold avg
    rw [mul_left_comm (c 0 * c 1 * c 2), Finset.mul_sum (a := c 0 * c 1 * c 2)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [he]
    ring

private lemma stable_add (R : ℝ) (hR : 2 ≤ R) (L : ℕ) (hl : 1 ≤ lam R * (2:ℝ)^L)
    {f g F G : Tuple} {c d : ℝ} {Γ : Frequencies} {S : Finset ℕ}
    (hf : ∀ x n, avg f x n = c * avg F x n) (hg : ∀ x n, avg g x n = d * avg G x n)
    (hc : |c| ≤ R^3) (hd : |d| ≤ R^3)
    (hF : ∀ i, AtomAt Γ R (F i)) (hG : ∀ i, AtomAt Γ R (G i))
    (hp : ∀ n ∈ S, 0 < n)
    (hr : ∀ M ∈ S, ∀ U ∈ S, M ≤ U → ∃ r : ℤ → ℤ, Represents Γ M U (lam R) r) :
    Stable R (R^100) L f g S := by
  intro U hU a l hul hlu X hX N M hNM γ hγ hconf
  let m := S.min' ⟨U,hU⟩
  have hm : m ∈ S := Finset.min'_mem S _
  have hu : m ≤ U := Finset.min'_le S U hU
  obtain ⟨r,hrep⟩ := hr m hm U hU hu
  obtain ⟨D⟩ := rebuild_exists Γ (lam_pos R) (lam_small hR) (hp m hm) hu hrep
  have hnm : ∀ x ∈ X, m ≤ N x ∧ N x ≤ M x ∧ M x ≤ U := by
    intro x hx
    exact ⟨Finset.min'_le S _ (hNM x hx).1,(hNM x hx).2.2⟩
  have h₁ := apply_mean R hR Γ m U (hp m hm) hu D F hF L hl a l hul hlu X hX N M hnm γ hγ hconf
  have h₂ := apply_mean R hR Γ m U (hp m hm) hu D G hG L hl a l hul hlu X hX N M hnm γ hγ hconf
  have hR0 : 0 ≤ R := by linarith
  have hcst : 2 * (10:ℝ)^12 * R^3 ≤ R^100 := by
    have hh : 2 * (10:ℝ)^12 ≤ R^97 := by
      exact le_trans (by norm_num : 2 * (10:ℝ)^12 ≤ 2^97)
        (pow_le_pow_left₀ (by norm_num) hR _)
    exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ R^3)).trans_eq
      (by rw [← pow_add])
  calc
    _ ≤ ∑ x ∈ X, R^3 * |avg F x (N x) - avg F x (M x)| +
        ∑ x ∈ X, R^3 * |avg G x (N x) - avg G x (M x)| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum ?_
      intro x _
      rw [hf,hg,hf,hg,sub_sub_sub_comm,← mul_sub,← mul_sub]
      exact (abs_sub _ _).trans (by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hd (abs_nonneg _)))
    _ ≤ l * (2 * 10^12 * R^3) * (γ + Real.exp (-R)) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      exact (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ R^3))
        (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ R^3))).trans_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcst (by positivity))
      (by positivity)

theorem conclusion : StructuredMean := by
  refine ⟨100,by decide,?_⟩
  intro R hR b hb T hT f g hf hg
  obtain ⟨Γ,F,c,hΓ,hF,hc,hf'⟩ := struct_r R f hf
  obtain ⟨Δ,G,d,hΔ,hG,hd,hg'⟩ := struct_r R g hg
  have hn : ((Γ ∪ Δ).card:ℝ) ≤ 6*R := by
    have ha : ((Γ ∪ Δ).card:ℝ) ≤ (Γ.card:ℝ) + Δ.card := by
      exact_mod_cast Finset.card_union_le Γ Δ
    linarith
  obtain ⟨L,D,Q,hL,hL',hl,hD,hQ,hcover,hs⟩ := stable_segments R hR b hb T hT (Γ ∪ Δ) hn
  refine ⟨L,D,Q,hL,hL',hD,hQ,hcover,?_⟩
  intro S hS
  obtain ⟨hseg,hr⟩ := hs S hS
  exact ⟨hseg,stable_add R hR L hl hf' hg' hc hd
    (fun i => atomAt_mono (hF i) Finset.subset_union_left)
    (fun i => atomAt_mono (hG i) Finset.subset_union_right)
    (fun n h => hT.1 n (hseg.1 h)) hr⟩


end Mean4

theorem structured_mean : StructuredMean := Mean4.conclusion

end Triple
