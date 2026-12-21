import Conjectures.ArxivProblems.PointwiseLinear.LawTools

noncomputable section
open Filter
open scoped Classical
namespace Multi

namespace MeanLin

/- Finite integer kernels and signed slopes. Based on Section 4 of Qiu,
Hexagon 2612.03576v1, and the integer sampling argument developed
by this team for three observables. -/
def lam (B : ℝ) : ℝ := Real.exp (-(256 * B^2))

def distB (Γ : Frequencies) (t : ℤ) : ℝ :=
  (↑(Γ.sup (fun χ => ‖(χ t : ℂ) - 1‖₊)) : ℝ)

def steps (Γ : Frequencies) (l : ℝ) : ℝ :=
  18 * (17:ℝ)^(2*Γ.card) / l

def rho (Γ : Frequencies) (B l : ℝ) : ℝ := l / (128 * steps Γ l * B^2)

def width (Γ : Frequencies) (B l : ℝ) (m : ℕ) : ℝ :=
  (l^2 / (16*B)) / (32 * steps Γ l * B)^(m+1)

def zeta (Γ : Frequencies) (B l : ℝ) (D : ℕ) : ℝ :=
  width Γ B l D / (16 * steps Γ l * B)

def Represents (Γ : Frequencies) (M U P D : ℕ) (B l : ℝ) (r : ℤ → ℤ) : Prop :=
  r 0 = 0 ∧ ∀ v : ℤ, |v| ≤ 4*(P:ℤ)*U →
    |(r v:ℝ)| ≤ rho Γ B l * M ∧ distB Γ (v-r v) ≤ zeta Γ B l D

def AtomAt (p : Profile) (Γ : Frequencies) (R : ℝ) (f : ℤ → ℝ) : Prop :=
  (∀ z, |f z| ≤ 1) ∧
  ∃ (A : Type) (P : Law A) (b : A → Fin p.m → ℤ → (Fin p.m → ℤ) → ℝ),
    (∀ a q z s, |b a q z s| ≤ 1) ∧
    ∀ (ρ : ℝ), 0 ≤ ρ → ∀ (z : ℤ) (s : Fin p.m → ℤ),
      (∀ q, SmallPhase Γ (s q) ρ) →
      |f (z + ∑ q, s q) - P.expect (fun a =>
        ∏ q, b a q z (Function.update s q 0))| ≤ Real.exp R * ρ

structure Large (p : Profile) (B : ℝ) : Prop where
  floor : 64 ≤ B
  slope : 64 * (p.M:ℝ) ≤ B
  count : 2 * (p.k:ℝ) ≤ B
  dir : (p.m:ℝ) + 2 ≤ B
  aux : ((p.k*p.m:ℕ):ℝ) + 1 ≤ B
  depth : ((p.k*p.m*p.m:ℕ):ℝ) + 1 ≤ B
  power : ((2^(p.k*p.m*p.m):ℕ):ℝ) ≤ B

def anchor (p : Profile) : Fin p.m := ⟨0, p.hm⟩

def pivot {m : ℕ} (q₀ : Fin m) (τ : ℤ) (u : Fin m → ℤ) : Fin m → ℤ :=
  Function.update u q₀ (τ - ∑ q ∈ Finset.univ.erase q₀, u q)

structure KernelFamily (p : Profile) (M U : ℕ) (lam : ℝ) where
  ϑ : Law ℤ
  ν : ℕ → Law ℤ
  μ : ℕ → ℕ → Law ℤ
  split : ∀ (m N : ℕ), m < p.k*p.m*p.m → M ≤ N → N ≤ U →
    μ m N = (ν m).conv (μ (m+1) N)
  shiftϑ : ∀ (m N : ℕ), m ≤ p.k*p.m*p.m → M ≤ N → N ≤ U →
    ∀ t ∈ (μ m N).support, (ϑ.shift t).Close ϑ (2*lam)
  shiftμ : ∀ (m N N' : ℕ), m < p.k*p.m*p.m → M ≤ N → N ≤ U → M ≤ N' → N' ≤ U →
    (N':ℝ) ≤ lam * N → ∀ t ∈ (μ (m+1) N').support,
    ((μ m N).shift t).Close (μ m N) (6*lam)

structure Rebuild (prof : Profile) (Γ : Frequencies) (M U : ℕ) (B : ℝ) where
  K : KernelFamily prof M U (lam B)
  p : ℤ → ℤ
  p_zero : p 0 = 0
  small : ∀ N : ℕ, M ≤ N → N ≤ U → ∀ τ ∈ (K.μ 0 N).support,
    ∀ u ∈ (Law.iid (Fin prof.m) K.ϑ).support, ∀ Y : ℤ, |Y| ≤ 4*((prof.k*prof.m:ℕ):ℤ)*U →
    ∀ q : Fin prof.m, SmallPhase Γ (pivot (anchor prof) τ u q + p Y) ((lam B)^2)
  law : ∀ N : ℕ, M ≤ N → N ≤ U →
    ∀ Y : ℤ → Fin prof.m → ℤ,
      (∀ y ∈ Finset.Icc (1:ℤ) U, (∑ q, Y y q) = y ∧
        ∀ q, |Y y q| ≤ 4*((prof.k*prof.m:ℕ):ℤ)*U) →
    ∀ F : ℤ → ℝ, (∀ z, |F z| ≤ 1) →
      |(U:ℝ)⁻¹ * (∑ y ∈ Finset.Icc (1:ℤ) U,
        (K.μ 0 N).expect (fun τ => F (y+(∑ q, p (Y y q))+τ))) -
        (N:ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1:ℤ) N, F n| ≤ 4*lam B

structure Pack (p : Profile) where
  A : Type
  H : Law A
  b : A → Fin p.k → Fin p.m → ℤ → (Fin p.m → ℤ) → ℝ
  bound : ∀ a i q z t, |b a i q z t| ≤ 1
  miss : ∀ a i q z t s, b a i q z (Function.update t q s) = b a i q z t

def Pack.Fits {p : Profile} (C : Pack p) (Γ : Frequencies) (B : ℝ)
    (f : Fin p.k → ℤ → ℝ) : Prop :=
  ∀ (x y : ℤ) (t : Fin p.m → ℤ), (∀ q, SmallPhase Γ (t q) ((lam B)^2)) →
    |(∏ i, f i (x+p.a i*(y+∑ q, t q))) -
      C.H.expect (fun a => ∏ i, ∏ q, C.b a i q (x+p.a i*y) t)| ≤ B^2 * Real.exp (-B)

def tested {p : Profile} {Γ : Frequencies} {M U : ℕ} {B : ℝ}
    (D : Rebuild p Γ M U B) (C : Pack p) (a : C.A) (x y : ℤ)
    (Y : Fin p.m → ℤ) (n : ℕ) : ℝ :=
  (D.K.μ 0 n).expect (fun τ => (Law.iid (Fin p.m) D.K.ϑ).expect (fun u =>
    ∏ i, ∏ q, C.b a i q (x+p.a i*y) (fun j => pivot (anchor p) τ u j + D.p (Y j))))

/- Bounds for the parameters of the finite stability argument.
Here B may depend on the number of directions and the slopes. -/
theorem lam_pos (B : ℝ) : 0 < lam B := Real.exp_pos _

theorem lam_small {B : ℝ} (hB : 2 ≤ B) : lam B ≤ 1/100 := by
  rw [lam, Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  nlinarith [Real.add_one_le_exp (256*B^2)]

theorem lam_le {B : ℝ} (hB : 2 ≤ B) {E : ℕ} (hE : (E:ℝ) ≤ B) :
    lam B ≤ Real.exp (-B) ^ E := by
  rw [lam, ← Real.exp_nat_mul, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left hE (show 0 ≤ B by linarith)]

theorem steps_ge (Γ : Frequencies) {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1/100) :
    1 ≤ steps Γ l := by
  rw [steps, le_div_iff₀ hl]
  have h : 1 ≤ (17:ℝ)^(2*Γ.card) := one_le_pow₀ (by norm_num)
  linarith

theorem rho_range (Γ : Frequencies) {B l : ℝ} (hB : 2 ≤ B) (hl : 0 < l) (hl' : l ≤ 1/100) :
    0 < rho Γ B l ∧ rho Γ B l ≤ 1 := by
  have h := steps_ge Γ hl hl'
  have hj : 0 < steps Γ l := zero_lt_one.trans_le h
  have hp : 1 ≤ B := by linarith
  have ht : 1 ≤ 128 * steps Γ l * B^2 :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hp)
  unfold rho
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem zeta_range (Γ : Frequencies) {B l : ℝ} (hB : 2 ≤ B) (hl : 0 < l)
    (hl' : l ≤ 1/100) (D : ℕ) :
    0 < zeta Γ B l D ∧ zeta Γ B l D ≤ 1 := by
  have hj := steps_ge Γ hl hl'
  have hp : 1 ≤ B := by linarith
  have h1 : 1 ≤ 16 * steps Γ l * B :=
    one_le_mul_of_one_le_of_one_le (by linarith) hp
  have h2 : 1 ≤ (32 * steps Γ l * B)^(D+1) :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) hp)
  have h3 : l^2 / (16 * B) ≤ 1 :=
    div_le_one_of_le₀ ((pow_le_one₀ hl.le (by linarith)).trans (by linarith)) (by linarith)
  unfold zeta width
  refine ⟨by positivity, ?_⟩
  exact div_le_one_of_le₀ ((div_le_one_of_le₀ (h3.trans h2) (zero_le_one.trans h2)).trans h1)
    (zero_le_one.trans h1)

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

/- Along an arbitrary integer slope only the absolute value enters.
The finite sum bound is also used after the change of pivot. -/
theorem distB_mul (Γ : Frequencies) (a t : ℤ) :
    distB Γ (a*t) ≤ |(a:ℝ)| * distB Γ t := by
  have hu (n : ℕ) : distB Γ ((n:ℤ)*t) ≤ (n:ℝ) * distB Γ t := by
    induction n with
    | zero => simp [distB_zero]
    | succ n ih =>
      rw [Nat.cast_succ, Nat.cast_succ, add_mul, one_mul, add_mul, one_mul]
      exact (distB_add Γ _ _).trans (add_le_add_left ih _)
  obtain ⟨n,rfl | rfl⟩ := Int.eq_nat_or_neg a
  · rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact hu n
  · rw [neg_mul, distB_neg, Int.cast_neg, abs_neg, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact hu n

theorem distB_sum {ι : Type} (Γ : Frequencies) (S : Finset ι) (f : ι → ℤ) :
    distB Γ (∑ i ∈ S, f i) ≤ ∑ i ∈ S, distB Γ (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [distB_zero]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (distB_add Γ _ _).trans (add_le_add_right ih _)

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

private theorem seg_repr {Γ : Frequencies} {R l : ℝ} {B M U P depth : ℕ} (hP : 0 < P)
    (hr : 0 < rho Γ R l ∧ rho Γ R l ≤ 1) (hz : 0 < zeta Γ R l depth ∧ zeta Γ R l depth ≤ 1)
    (hp : ∀ E : Finset ℤ, SegApart Γ (zeta Γ R l depth) E → E.card ≤ 2^B)
    (hMU : M ≤ U)
    (he : segLevel Γ (zeta Γ R l depth) B (rho Γ R l * M / 2) =
      segLevel Γ (zeta Γ R l depth) B (5*(P:ℝ)*U)) :
    ∃ r : ℤ → ℤ, Represents Γ M U P depth R l r := by
  have h0 : 0 ≤ rho Γ R l * M := mul_nonneg hr.1.le (Nat.cast_nonneg _)
  have h (v : ℤ) : ∃ s : ℤ, (v = 0 → s = 0) ∧
      (|v| ≤ 4*(P:ℤ)*U → |(s:ℝ)| ≤ rho Γ R l * M ∧ distB Γ (v-s) ≤ zeta Γ R l depth) := by
    by_cases hv : v = 0
    · subst v
      exact ⟨0,fun _ => rfl,fun _ => by simpa [distB_zero] using And.intro h0 hz.1.le⟩
    by_cases hs : |v| ≤ 4*(P:ℤ)*U
    · have hc : |(v:ℝ)| ≤ 4*(P:ℝ)*U := by exact_mod_cast hs
      have hr' : rho Γ R l * M ≤ (U:ℝ) :=
        (mul_le_of_le_one_left (Nat.cast_nonneg _) hr.2).trans (Nat.cast_le.mpr hMU)
      obtain ⟨s,h1,h2⟩ := seg_has_short hz.1.le hp (div_nonneg h0 (by norm_num))
        he v (by
          have hh : 1 ≤ (P:ℝ) := by exact_mod_cast hP
          have ht := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) U)
          linarith)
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

private theorem seg_bad_count {T : Finset ℕ} {b B F P : ℕ} {r : ℝ}
    (hT : Sparse b T) (hr : 0 < r) (hF : 10 * (P:ℝ) ≤ r * (2:ℝ)^F)
    (e : ℝ → ℕ) (he : Monotone e) (hb : ∀ x, e x ≤ B) :
    (T.filter fun (n : ℕ) => e (r*n/2) < e (5*(P:ℝ)*n)).card ≤ (B+1)*((F+1)*b) := by
  let D := T.filter fun (n : ℕ) => e (r*n/2) < e (5*(P:ℝ)*n)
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
      have hl : e (r*n/2) < e (5*(P:ℝ)*m) :=
        (hni.trans hmi.symm).trans_lt (Finset.mem_filter.mp hm'').2
      have hlt := lt_of_not_ge (fun hh => hl.not_ge (he hh))
      have hcast : (n:ℝ) < m * (2:ℝ)^F := by
        apply (mul_lt_mul_iff_right₀ hr).mp
        linarith only [hlt, mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg (α := ℝ) m)]
      exact_mod_cast hcast
    _ = _ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

private theorem seg_partition {T : Finset ℕ} {b B F P depth : ℕ} {Γ : Frequencies} {R l : ℝ}
    (hP : 0 < P)
    (hT : Sparse b T) (hr : 0 < rho Γ R l ∧ rho Γ R l ≤ 1)
    (hz : 0 < zeta Γ R l depth ∧ zeta Γ R l depth ≤ 1)
    (hp : ∀ E : Finset ℤ, SegApart Γ (zeta Γ R l depth) E → E.card ≤ 2^B)
    (hF : 10 * (P:ℝ) ≤ rho Γ R l * (2:ℝ)^F) :
    ∃ (D : Finset ℕ) (Q : Finset (Finset ℕ)),
      D.card ≤ (B+1)*((F+1)*b) ∧ Q.card ≤ B+1 ∧
      (∀ n ∈ T, n ∈ D ∨ ∃ S ∈ Q, n ∈ S) ∧
      ∀ S ∈ Q, Segment T S ∧
        ∀ M ∈ S, ∀ U ∈ S, M ≤ U → ∃ r : ℤ → ℤ, Represents Γ M U P depth R l r := by
  let e := segLevel Γ (zeta Γ R l depth) B
  have he : Monotone e := seg_mono _ _ _
  have hb : ∀ a, e a ≤ B := seg_bound _ _ _
  let lo : ℕ → ℕ := fun n => e (rho Γ R l*n/2)
  let hi : ℕ → ℕ := fun n => e (5*(P:ℝ)*n)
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
    have hh : 1 ≤ (P:ℝ) := by exact_mod_cast hP
    have ht := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) n)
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
      exact seg_repr hP hr hz hp hmn
        ((Finset.mem_filter.mp hm).2.1.trans (Finset.mem_filter.mp hn).2.2.symm)


/- We pay for the number of rows in the time bound and for the depth
in the phase bound. Both of these are at most B. -/
private def segScale (B : ℝ) : ℕ := 2 * (1024 * ⌈B⌉₊^2)

private theorem seg_exp_upper {B : ℝ} (hB : 2 ≤ B) :
    Real.exp (1024 * B^2) ≤ (2:ℝ)^segScale B := by
  let k : ℕ := 1024 * ⌈B⌉₊^2
  have hk : 1024 * B^2 ≤ k := by
    have hc := Nat.le_ceil B
    have hb : 0 ≤ B := by linarith
    unfold k
    push_cast
    gcongr
  calc
    _ ≤ Real.exp (k * (1:ℝ)) := Real.exp_le_exp.mpr (by rwa [mul_one])
    _ = Real.exp 1 ^ k := Real.exp_nat_mul _ _
    _ ≤ ((2:ℝ)^2)^k :=
      pow_le_pow_left₀ (Real.exp_pos _).le
        (Real.exp_one_lt_three.le.trans (by norm_num)) _
    _ = _ := (pow_mul (2:ℝ) 2 k).symm

private theorem seg_exp_bounds {B : ℝ} (hB : 2 ≤ B) {Γ : Frequencies}
    (hΓ : (Γ.card:ℝ) ≤ 2*B^2) :
    let X := Real.exp (1024 * B^2)
    128*B^2 ≤ X ∧ (lam B)⁻¹ ≤ X ∧ steps Γ (lam B) ≤ X := by
  dsimp only
  have h1 : 128*B^2 ≤ Real.exp (1024 * B^2) :=
    (show 128*B^2 ≤ 1024 * B^2 + 1 by nlinarith).trans (Real.add_one_le_exp _)
  have hi : (lam B)⁻¹ = Real.exp (256 * B^2) := by
    rw [lam, Real.exp_neg, inv_inv]
  refine ⟨h1,?_,?_⟩
  · rw [hi, Real.exp_le_exp]
    nlinarith
  rw [steps, div_eq_mul_inv, hi]
  calc
    _ ≤ Real.exp 18 * Real.exp 17 ^ (2*Γ.card) * Real.exp (256 * B^2) := by
      gcongr
      · linarith [Real.add_one_le_exp 18]
      · linarith [Real.add_one_le_exp 17]
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      push_cast
      nlinarith

private theorem seg_rho_cost {l X B : ℝ} {Γ : Frequencies} {P : ℕ}
    (hX : 128*B^2 ≤ X) (hB : 2 ≤ B) (hP : (P:ℝ) ≤ B)
    (hl : 0 < l) (hl' : l ≤ 1/100)
    (h1 : l⁻¹ ≤ X) (h2 : steps Γ l ≤ X) :
    10*(P:ℝ) / rho Γ B l ≤ X ^ 4 := by
  have hj := steps_ge Γ hl hl'
  have hp : 0 < steps Γ l := by linarith
  have hx : 0 < X := by linarith
  have h3 : 10*(P:ℝ) ≤ X := by nlinarith
  calc
    _ = 10*(P:ℝ) * (128*B^2) * steps Γ l * l⁻¹ := by
      rw [rho, div_div_eq_mul_div, div_eq_mul_inv]
      ring
    _ ≤ X * X * X * X := by gcongr
    _ = _ := by ring

private theorem seg_zeta_cost {l X B : ℝ} {Γ : Frequencies} (D : ℕ)
    (hX : 128*B^2 ≤ X) (hB : 2 ≤ B) (hl : 0 < l) (hl' : l ≤ 1/100)
    (h1 : l⁻¹ ≤ X) (h2 : steps Γ l ≤ X) :
    10 / zeta Γ B l D ≤ X ^ (2*D+8) := by
  have hj := steps_ge Γ hl hl'
  have hp : 0 < steps Γ l := by linarith
  have hx : 0 < X := by linarith
  have ha : 10 ≤ X := by nlinarith
  have hb : 16*B ≤ X := by nlinarith
  have hc : 32*B ≤ X := by nlinarith
  calc
    _ = 10 * (16*B*steps Γ l) * (32*B*steps Γ l)^(D+1) * (16*B) * (l⁻¹)^2 := by
      rw [zeta, width, div_div_eq_mul_div, div_div_eq_mul_div,
        div_div_eq_mul_div, div_eq_mul_inv, inv_pow]
      ring
    _ ≤ X * (X*X) * (X*X)^(D+1) * X * X^2 := by gcongr
    _ = _ := by rw [pow_add X (2*D) 8, pow_mul X 2 D]; ring


private theorem seg_scale_le {B : ℝ} (hB : 2 ≤ B) :
    0 < segScale B ∧ (segScale B:ℝ) ≤ (2:ℝ)^13 * B^2 := by
  have hr : 0 < B := by linarith
  have hceil : 0 < ⌈B⌉₊ := Nat.ceil_pos.mpr hr
  have hc : (⌈B⌉₊ : ℝ) ≤ 2*B := by linarith [Nat.ceil_lt_add_one hr.le]
  unfold segScale
  refine ⟨by positivity, ?_⟩
  push_cast
  calc
    _ ≤ 2 * (1024 * (2*B)^2) := by gcongr
    _ = _ := by ring

private theorem seg_card_est {B : ℝ} {s g b D : ℕ}
    (hB : 2 ≤ B) (hs : (s:ℝ) ≤ (2:ℝ)^13 * B^2)
    (hg : (g:ℝ) ≤ 2*B^2) (hb : (b:ℝ) ≤ B) (hd : (D:ℝ) ≤ B) :
    let A := s * (2*D+8) * (2*g)
    let F := s * 4
    (s:ℝ) ≤ B^100 ∧ ((A+1:ℕ):ℝ) ≤ B^100 ∧
      (((A+1)*((F+1)*b):ℕ):ℝ) ≤ B^100 := by
  dsimp only
  have hr : 1 ≤ B := by linarith
  have hp : 0 ≤ B := by linarith
  have he : ∀ i j : ℕ, i ≤ j → B^i ≤ B^j :=
    fun _ _ h => pow_le_pow_right₀ hr h
  have hpow (k : ℕ) : (2:ℝ) ^ k ≤ B ^ k := pow_le_pow_left₀ (by norm_num) hB k
  have ha : ((s*(2*D+8)*(2*g)+1:ℕ):ℝ) ≤ B^24 := by
    push_cast
    have hd' : 2*(D:ℝ)+8 ≤ 6*B := by linarith
    calc
      _ ≤ ((2:ℝ)^13 * B^2) * (6*B) * (2*(2*B^2)) + 1 := by gcongr
      _ ≤ (2:ℝ)^19 * B^5 := by nlinarith only [one_le_pow₀ (n := 5) hr]
      _ ≤ B^19 * B^5 := mul_le_mul_of_nonneg_right (hpow _) (by positivity)
      _ = _ := (pow_add B 19 5).symm
  have hf : ((s*4+1:ℕ):ℝ) ≤ B^18 := by
    push_cast
    calc
      _ ≤ (2:ℝ)^16 * B^2 := by linarith [one_le_pow₀ (n := 2) hr]
      _ ≤ B^16 * B^2 := mul_le_mul_of_nonneg_right (hpow _) (by positivity)
      _ = _ := (pow_add B 16 2).symm
  refine ⟨?_,ha.trans (he _ _ (by decide)),?_⟩
  · calc
      _ ≤ _ := hs
      _ ≤ B^13 * B^2 := mul_le_mul_of_nonneg_right (hpow _) (by positivity)
      _ = B^15 := (pow_add B 13 2).symm
      _ ≤ _ := he _ _ (by decide)
  · rw [Nat.cast_mul, Nat.cast_mul]
    calc
      _ ≤ B^24 * (B^18 * B) := by gcongr
      _ = B^43 := by rw [← pow_succ, ← pow_add]
      _ ≤ _ := he _ _ (by decide)


theorem stable_segments (B : ℝ) (hB : 2 ≤ B) (b : ℕ) (hb : (b:ℝ) ≤ B)
    (T : Finset ℕ) (hT : Sparse b T) (Γ : Frequencies) (hΓ : (Γ.card:ℝ) ≤ 2*B^2)
    (P D : ℕ) (hp : 0 < P) (hP : (P:ℝ) ≤ B) (hD : (D:ℝ) ≤ B) :
    ∃ (L : ℕ) (A : Finset ℕ) (Q : Finset (Finset ℕ)),
      0 < L ∧ (L:ℝ) ≤ B^100 ∧ 1 ≤ lam B * (2:ℝ)^L ∧
      (A.card:ℝ) ≤ B^100 ∧ (Q.card:ℝ) ≤ B^100 ∧
      (∀ n ∈ T, n ∈ A ∨ ∃ S ∈ Q, n ∈ S) ∧
      ∀ S ∈ Q, Segment T S ∧
        ∀ M ∈ S, ∀ U ∈ S, M ≤ U → ∃ r : ℤ → ℤ, Represents Γ M U P D B (lam B) r := by
  let s := segScale B
  let K := s * (2*D+8) * (2*Γ.card)
  let F := s * 4
  let X := Real.exp (1024 * B^2)
  have hXpos : 0 < X := Real.exp_pos _
  have hx : X ≤ (2:ℝ)^s := seg_exp_upper hB
  have hl := lam_pos B
  have hl' := lam_small hB
  obtain ⟨hX,h1,h2⟩ := seg_exp_bounds hB hΓ
  obtain ⟨hs,hs'⟩ := seg_scale_le hB
  have hr := rho_range Γ hB hl hl'
  have hz := zeta_range Γ hB hl hl' D
  have hF : 10*(P:ℝ) ≤ rho Γ B (lam B) * (2:ℝ)^F := by
    rw [mul_comm (rho Γ B (lam B)), ← div_le_iff₀ hr.1]
    exact (seg_rho_cost hX hB hP hl hl' h1 h2).trans
      ((pow_le_pow_left₀ hXpos.le hx 4).trans_eq (pow_mul (2:ℝ) s 4).symm)
  have hpack (E : Finset ℤ) (he : SegApart Γ (zeta Γ B (lam B) D) E) : E.card ≤ 2^K := by
    have he' := packing Γ hz.1 hz.2 E he
    have hcost := seg_zeta_cost D hX hB hl hl' h1 h2
    have hv : (E.card:ℝ) ≤ (2:ℝ)^K := by
      calc
        _ ≤ _ := he'
        _ ≤ (X^(2*D+8))^(2*Γ.card) :=
          pow_le_pow_left₀ (div_nonneg (by norm_num) hz.1.le) hcost _
        _ ≤ (((2:ℝ)^s)^(2*D+8))^(2*Γ.card) := by gcongr
        _ = _ := by unfold K; rw [pow_mul (2:ℝ) (s * (2*D+8)), pow_mul (2:ℝ) s]
    exact_mod_cast hv
  obtain ⟨A,Q,hA,hQ,hcover,hstable⟩ := seg_partition hp hT hr hz hpack hF
  obtain ⟨hsc,hKc,hFc⟩ := seg_card_est hB hs' hΓ hb hD
  refine ⟨s,A,Q,hs,hsc,(inv_le_iff_one_le_mul₀' hl).mp (h1.trans hx),?_,?_,hcover,hstable⟩
  · exact (Nat.cast_le.mpr hA).trans hFc
  · exact (Nat.cast_le.mpr hQ).trans hKc


/- Arbitrarily many columns in the integer replacement of Section 4
of Qiu, Hexagon 2612.03576v1. The scale parameter B bounds both
the number of noise terms and the number of omitted coordinates. -/

private structure PadSetup where
  π : Profile
  Γ : Frequencies
  M : ℕ
  U : ℕ
  B : ℝ
  l : ℝ
  r : ℤ → ℤ
  hM : 0 < M
  hU : M ≤ U
  hB : Large π B
  hl : 0 < l
  hu : l ≤ 1/100
  rep : Represents Γ M U (π.k*π.m) (π.k*π.m*π.m) B l r

namespace PadSetup

private abbrev D (b : PadSetup) := b.π.k * b.π.m * b.π.m
private abbrev P (b : PadSetup) := b.π.k * b.π.m
private abbrev J (b : PadSetup) := steps b.Γ b.l
private abbrev w (b : PadSetup) := width b.Γ b.B b.l
private abbrev a (b : PadSetup) : ℝ := b.l^2 / (16*b.B)
private abbrev H (b : PadSetup) : ℝ := b.l * b.M / (16*b.B)
private abbrev z (b : PadSetup) := zeta b.Γ b.B b.l b.D
private abbrev eps (b : PadSetup) := rho b.Γ b.B b.l * b.M
private def k (b : PadSetup) (n : ℤ) : ℤ := n - b.r n

private lemma B_ge (b : PadSetup) : 2 ≤ b.B := by linarith only [b.hB.floor]
private lemma B_pos (b : PadSetup) : 0 < b.B := by linarith only [b.B_ge]
private lemma B_mul (b : PadSetup) {x : ℝ} (hx : 0 ≤ x) : 2*x ≤ b.B*x :=
  mul_le_mul_of_nonneg_right b.B_ge hx

private lemma P_bound (b : PadSetup) : 3*(b.U:ℤ) ≤ 4*(b.P:ℤ)*b.U := by
  have h : 0 < b.P := Nat.mul_pos (by have := b.π.hk; omega) b.π.hm
  exact mul_le_mul_of_nonneg_right (by omega) (by positivity)

private lemma J_ge (b : PadSetup) : 1 ≤ b.J := steps_ge _ b.hl b.hu
private lemma J_pos (b : PadSetup) : 0 < b.J := lt_of_lt_of_le zero_lt_one b.J_ge
private lemma z_pos (b : PadSetup) : 0 < b.z := (zeta_range _ b.B_ge b.hl b.hu _).1
private lemma H_pos (b : PadSetup) : 0 < b.H := by
  have := b.hM
  have := b.hl
  have := b.B_pos
  unfold H
  positivity

private lemma a_pos (b : PadSetup) : 0 < b.a := by
  have := b.hl
  have := b.B_pos
  unfold a
  positivity

private lemma a_eq (b : PadSetup) : 16 * b.B * b.a = b.l^2 := by
  exact mul_div_cancel₀ _ (by have := b.B_pos; positivity)

private lemma w_pos (b : PadSetup) (j : ℕ) : 0 < b.w j := by
  change 0 < b.a / (32*b.J*b.B)^(j+1)
  have := b.a_pos
  have := b.J_pos
  have := b.B_pos
  positivity

private lemma w_mono (b : PadSetup) {i j : ℕ} (h : i ≤ j) : b.w j ≤ b.w i := by
  change b.a / (32*b.J*b.B)^(j+1) ≤ b.a / (32*b.J*b.B)^(i+1)
  have hJ := b.J_ge
  have hB := b.B_ge
  have hp : 1 ≤ 32 * b.J * b.B := by nlinarith
  exact div_le_div_of_nonneg_left b.a_pos.le (by positivity)
    (pow_le_pow_right₀ hp (by omega))

private lemma w_step (b : PadSetup) (i : ℕ) :
    32 * b.B * b.w (i+1) = b.w i / b.J := by
  change 32*b.B*(b.a/(32*b.J*b.B)^(i+1+1)) = b.a/(32*b.J*b.B)^(i+1)/b.J
  rw [pow_succ _ (i+1)]
  have := b.J_pos
  have := b.B_pos
  field_simp

private lemma w_large (b : PadSetup) :
    32 * b.B * b.w 0 = b.a / b.J := by
  change 32*b.B*(b.a/(32*b.J*b.B)^(0+1)) = b.a/b.J
  have := b.J_pos
  have := b.B_pos
  field_simp
  ring

private lemma z_le (b : PadSetup) {m : ℕ} (h : m ≤ b.D) :
    16 * b.B * b.z ≤ b.w m / b.J := by
  calc
    _ = b.w b.D / b.J := by
      change 16*b.B*(b.w b.D/(16*b.J*b.B)) = b.w b.D / b.J
      have := b.J_pos
      have := b.B_pos
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (b.w_mono h) b.J_pos.le

private lemma z_w (b : PadSetup) {m : ℕ} (h : m ≤ b.D) : b.z ≤ b.w m := by
  have hu := div_le_self (b.w_pos m).le b.J_ge
  linarith only [hu,b.z_le h,b.z_pos,b.B_mul b.z_pos.le]

private lemma w_a (b : PadSetup) (m : ℕ) : 3 * b.B * b.w m ≤ b.a / b.J := by
  have h := mul_le_mul_of_nonneg_left (b.w_mono (Nat.zero_le m)) b.B_pos.le
  linarith only [b.w_large,h,b.w_pos m,b.B_mul (b.w_pos m).le]

private lemma eps_pos (b : PadSetup) : 0 < b.eps :=
  mul_pos (rho_range _ b.B_ge b.hl b.hu).1 (by exact_mod_cast b.hM)

private lemma eps_H (b : PadSetup) : 8 * b.B * b.eps = b.H / b.J := by
  change 8*b.B*(b.l/(128*b.J*b.B^2)*(b.M:ℝ)) = b.l*b.M/(16*b.B)/b.J
  have := b.J_pos
  have := b.B_pos
  field_simp
  ring

private lemma eps_le (b : PadSetup) : b.eps ≤ b.H := by
  linarith only [div_le_self b.H_pos.le b.J_ge,b.eps_H,b.eps_pos,b.B_mul b.eps_pos.le]

private lemma H_le (b : PadSetup) {N : ℕ} (hn : b.M ≤ N) :
    16 * b.B * b.H ≤ b.l * N := by
  have h := mul_le_mul_of_nonneg_left (show (b.M:ℝ) ≤ N by exact_mod_cast hn) b.hl.le
  unfold H
  rwa [mul_div_cancel₀ _ (by have := b.B_pos; positivity)]

private lemma small_H (b : PadSetup) {N : ℕ} (hn : b.M ≤ N) : 4 * b.B * b.H ≤ (N:ℝ) := by
  have h := mul_le_mul_of_nonneg_right b.hu (Nat.cast_nonneg (α:=ℝ) N)
  linarith only [h,b.H_le hn,b.H_pos,b.B_mul b.H_pos.le]

private lemma k_small (b : PadSetup) (v : ℤ) (hv : |v| ≤ 4*(b.P:ℤ)*b.U) :
    distB b.Γ (b.k v) ≤ b.z := (b.rep.2 v hv).2

private lemma r_small (b : PadSetup) (v : ℤ) (hv : |v| ≤ 4*(b.P:ℤ)*b.U) :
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
  | j+1 => (s.Z (b.D-j)).conv (s.stack X j)

private def noise (s : Pads b) (m : ℕ) : Law ℤ :=
  s.stack (Law.pure 0) ((b.D+1)-m)

private def kernel (s : Pads b) (m N : ℕ) : Law ℤ :=
  s.stack ((rectLaw N).map b.k) ((b.D+1)-m)

private lemma peel (s : Pads b) (X : Law ℤ) {m : ℕ} (hm : m ≤ b.D) :
    s.stack X ((b.D+1)-m) = (s.Z m).conv (s.stack X ((b.D+1)-(m+1))) := by
  rw [show (b.D+1) - m = (b.D+1) - (m+1) + 1 by omega, stack,
    show b.D - ((b.D+1) - (m + 1)) = m by omega]

private lemma split (s : Pads b) (m N : ℕ) (hm : m < b.D) :
    s.kernel m N = (s.Z m).conv (s.kernel (m+1) N) := s.peel _ hm.le

private lemma expect_stack (s : Pads b) (X : Law ℤ) (j : ℕ) (F : ℤ → ℝ) :
    (s.stack X j).expect F =
      X.expect (fun n => (s.stack (Law.pure 0) j).expect (fun t => F (n+t))) := by
  induction j generalizing F with
  | zero => simp only [stack,Law.expect_pure,add_zero]
  | succ j ih =>
    simp only [stack,Law.expect_conv]
    rw [Law.expect_swap X (s.Z (b.D-j))]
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

private lemma stack_small (s : Pads b) {j : ℕ} (hj : j ≤ (b.D+1)) (t : ℤ)
    (ht : t ∈ (s.stack (Law.pure 0) j).support) :
    |(t:ℝ)| ≤ 2*j*b.H ∧ distB b.Γ t ≤ 2*j*b.w ((b.D+1)-j) := by
  induction j generalizing t with
  | zero =>
    rw [stack,Law.mem_support_pure] at ht
    simp [ht,distB_zero]
  | succ j ih =>
    rw [stack,Law.mem_support_conv] at ht
    obtain ⟨x,hx,y,hy,rfl⟩ := ht
    obtain ⟨h₁,h₂⟩ := s.small _ _ hx
    obtain ⟨h₃,h₄⟩ := ih (by omega) y hy
    rw [show (b.D+1)-(j+1) = b.D-j by omega]
    have hw := b.w_mono (show b.D-j ≤ (b.D+1)-j by omega)
    push_cast
    constructor
    · linarith only [abs_add_le (x:ℝ) y,h₁,h₃]
    · have h := mul_le_mul_of_nonneg_left hw (show 0 ≤ 2*(j:ℝ) by positivity)
      linarith only [distB_add b.Γ x y,h₂,h₄,h]

private lemma noise_small (s : Pads b) {m : ℕ} (hm : m ≤ b.D) (t : ℤ)
    (ht : t ∈ (s.noise m).support) :
    |(t:ℝ)| ≤ 2*b.B*b.H ∧ distB b.Γ t ≤ 2*b.B*b.w m := by
  obtain ⟨h,h'⟩ := s.stack_small (j:=(b.D+1)-m) (by omega) t ht
  rw [show (b.D+1)-((b.D+1)-m) = m by omega] at h'
  have hj : (2:ℝ)*(((b.D+1)-m:ℕ):ℝ) ≤ 2*b.B := by
    have h₀ : (((b.D+1)-m:ℕ):ℝ) ≤ ((b.D+1:ℕ):ℝ) :=
      Nat.cast_le.mpr (Nat.sub_le _ _)
    have he : ((b.D:ℕ):ℝ) + 1 ≤ b.B := b.hB.depth
    rw [Nat.cast_add,Nat.cast_one] at h₀
    linarith only [h₀,he]
  exact ⟨h.trans (mul_le_mul_of_nonneg_right hj b.H_pos.le),
    h'.trans (mul_le_mul_of_nonneg_right hj (b.w_pos _).le)⟩

private lemma noise_shift (s : Pads b) {m : ℕ} (hm : m ≤ b.D)
    {v : ℤ} (hv : |(v:ℝ)| ≤ b.H/b.J) (hd : distB b.Γ v ≤ b.w m/b.J) :
    ((s.noise m).shift v).Close (s.noise m) (2*b.l) := by
  unfold noise
  rw [s.peel _ hm]
  intro F hF
  rw [Law.expect_shift,Law.expect_conv,Law.expect_conv]
  have h := (s.close m v hv hd).conv_right (s.stack (Law.pure 0) ((b.D+1)-(m+1))) F hF
  rw [Law.expect_conv,Law.expect_shift,Law.expect_conv] at h
  simpa only [add_right_comm _ v] using h

private lemma kernel_small (s : Pads b) {m N : ℕ} (hm : m ≤ b.D) (hn : b.M ≤ N)
    (hu : N ≤ b.U) (x : ℤ) (hx : x ∈ (s.kernel m N).support) :
    |(x:ℝ)| ≤ 2*N ∧ distB b.Γ x ≤ 3*b.B*b.w m := by
  obtain ⟨y,hy,t,ht,rfl⟩ := s.mem_stack ((rectLaw N).map b.k) ((b.D+1)-m) _ hx
  obtain ⟨n,hn',rfl⟩ := (Law.mem_support_map _ _ _).mp hy
  rw [rectLaw_mem (b.hM.trans_le hn),Finset.mem_Icc] at hn'
  have hab : |(n:ℝ)| ≤ N := by exact_mod_cast (show |n| ≤ (N:ℤ) by rw [abs_le]; omega)
  have hn16 : |n| ≤ 4*(b.P:ℤ)*b.U := le_trans (by rw [abs_le]; omega) b.P_bound
  obtain ⟨ht₁,ht₂⟩ := s.noise_small hm t ht
  constructor
  · rw [PadSetup.k,Int.cast_add,Int.cast_sub]
    linarith only [abs_add_le ((n:ℝ)-b.r n) t, abs_sub (n:ℝ) (b.r n),
      b.r_small n hn16,hab,ht₁,b.eps_le,b.small_H hn,b.H_pos,b.B_mul b.H_pos.le]
  · linarith only [distB_add b.Γ (b.k n) t,ht₂,b.k_small n hn16,b.z_w hm,b.w_pos m,b.B_mul (b.w_pos m).le]
end Pads

namespace Pads
variable {b : PadSetup}

private lemma move (s : Pads b) {m : ℕ} (hm : m ≤ b.D) (F : ℤ → ℝ)
    (hF : ∀ n, |F n| ≤ 1) (x y : ℤ) (ht : |((x-y:ℤ):ℝ)| ≤ b.H/b.J)
    (hd : distB b.Γ (x-y) ≤ b.w m/b.J) :
    |(s.noise m).expect (fun t => F (x+t)) - (s.noise m).expect (fun t => F (y+t))| ≤
      2*b.l := by
  have h := s.noise_shift hm ht hd (fun t => F (y+t)) (fun t => hF _)
  rw [Law.expect_shift] at h
  simpa only [show ∀ t : ℤ, y + (t+(x-y)) = x+t by intro; ring] using h

private lemma shiftμ (s : Pads b) (m N N' : ℕ) (hm : m < b.D)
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
  have hs : |n| ≤ 4*(b.P:ℤ)*b.U := le_trans (by rw [abs_le]; omega) b.P_bound
  have ht : |n+v| ≤ 4*(b.P:ℤ)*b.U :=
    le_trans (by rw [abs_le] at hvI ⊢; omega) b.P_bound
  dsimp only [G]
  simp only [add_right_comm (b.k n) _ v]
  apply s.move hm.le F hF
  · rw [show b.k n + v - b.k (n+v) = b.r (n+v) - b.r n by unfold PadSetup.k; ring,
      Int.cast_sub]
    linarith only [abs_sub (b.r (n+v):ℝ) (b.r n),b.r_small _ ht,b.r_small _ hs,b.eps_H,
      b.eps_pos,b.B_mul b.eps_pos.le]
  · rw [add_comm (b.k n) v]
    have hs₁ := distB_add b.Γ v (b.k n)
    have hs₂ := distB_sub b.Γ (v+b.k n) (b.k (n+v))
    linarith only [hs₁,hs₂,b.k_small _ ht,b.k_small _ hs,hv₂,b.z_le hm.le,b.w_step m,
      b.w_pos (m+1),b.z_pos,b.B_mul b.z_pos.le,b.B_mul (b.w_pos (m+1)).le]

private lemma wide (s : Pads b) :
    ∃ ϑ : Law ℤ, (∀ t ∈ ϑ.support, distB b.Γ t ≤ 2*b.a) ∧
      ∀ (m N : ℕ), m ≤ b.D → b.M ≤ N → N ≤ b.U →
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
    have h : 2*(v:ℝ) ≤ (N:ℝ) := by linarith [b.eps_le,b.small_H hn,b.H_pos,b.B_mul b.H_pos.le]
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
        (le_trans (by rw [abs_le]; omega) b.P_bound)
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
  have h : 8*b.eps ≤ (N:ℝ)*b.l := by nlinarith only [b.eps_le,b.H_le hn,b.H_pos,b.B_mul b.H_pos.le]
  exact (mul_le_mul_of_nonneg_right h hur.le).trans_eq (mul_comm _ _)

namespace PadSetup

private def p (b : PadSetup) (Y : ℤ) := -b.k Y

private lemma align (b : PadSetup) (y n : ℤ) (u : Fin b.π.m → ℤ)
    (he : ∑ i, u i = y) (hn : |n| ≤ 4*(b.P:ℤ)*b.U) (hy : |n-y| ≤ 4*(b.P:ℤ)*b.U)
    (hu : ∀ i, |u i| ≤ 4*(b.P:ℤ)*b.U) :
    let x := y + (∑ i, b.p (u i)) + b.k n
    let z := n - b.r (n-y)
    |((x-z:ℤ):ℝ)| ≤ b.H/b.J ∧ distB b.Γ (x-z) ≤ b.w 0/b.J := by
  intro x z
  constructor
  · have hd : x-z=(∑ i, b.r (u i))-b.r n+b.r (n-y) := by
      simp only [x,z,p,k,Finset.sum_neg_distrib,Finset.sum_sub_distrib,he]
      ring
    have ha : |∑ i, (b.r (u i):ℝ)| ≤ (b.π.m:ℝ)*b.eps := by
      calc
        _ ≤ ∑ i, |(b.r (u i):ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin b.π.m, b.eps :=
          Finset.sum_le_sum fun i _ => b.r_small _ (hu i)
        _ = _ := by simp
    rw [hd,← b.eps_H,Int.cast_add,Int.cast_sub,Int.cast_sum]
    have hn' := b.r_small n hn
    have hy' := b.r_small _ hy
    have hb := mul_le_mul_of_nonneg_right b.hB.dir b.eps_pos.le
    rw [abs_le] at ha hn' hy' ⊢
    constructor <;> linarith only [ha,hn',hy',hb,b.B_mul b.eps_pos.le,b.eps_pos]
  · have hd : x-z=b.k n-(∑ i, b.k (u i))-b.k (n-y) := by
      simp only [x,z,p,k,Finset.sum_neg_distrib]
      ring
    have ha : distB b.Γ (∑ i, b.k (u i)) ≤ (b.π.m:ℝ)*b.z := by
      calc
        _ ≤ ∑ i, distB b.Γ (b.k (u i)) := distB_sum b.Γ _ _
        _ ≤ ∑ _i : Fin b.π.m, b.z :=
          Finset.sum_le_sum fun i _ => b.k_small _ (hu i)
        _ = _ := by simp
    rw [hd]
    have hb := mul_le_mul_of_nonneg_right b.hB.dir b.z_pos.le
    linarith only [distB_sub b.Γ (b.k n) (∑ i, b.k (u i)),
      distB_sub b.Γ (b.k n - ∑ i, b.k (u i)) (b.k (n-y)),
      b.k_small _ hn,b.k_small _ hy,ha,hb,b.z_le (Nat.zero_le b.D),b.B_mul b.z_pos.le,
      b.z_pos]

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
  linarith only [(s.noise_small (Nat.zero_le b.D) t ht).1,b.H_le hn,b.H_pos,b.B_mul b.H_pos.le]

private lemma uniform_rebuild (s : Pads b) (N : ℕ) (hn : b.M ≤ N) (hu : N ≤ b.U)
    (Y : ℤ → Fin b.π.m → ℤ)
    (hY : ∀ y ∈ Finset.Icc (1:ℤ) b.U, (∑ q, Y y q) = y ∧
      ∀ q, |Y y q| ≤ 4*(b.P:ℤ)*b.U)
    (F : ℤ → ℝ) (hF : ∀ z, |F z| ≤ 1) :
    |(rectLaw b.U).expect (fun y =>
        (s.kernel 0 N).expect (fun τ => F (y+(∑ q, b.p (Y y q))+τ))) -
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
  obtain ⟨he,h₁⟩ := hY y hy
  rw [s.expect_kernel]
  apply law_diff
  intro n hn'
  rw [rectLaw_mem (b.hM.trans_le hn),Finset.mem_Icc] at hn'
  rw [Finset.mem_Icc] at hy
  have hx := b.align y n (Y y) he (le_trans (by rw [abs_le]; omega) b.P_bound)
    (le_trans (by rw [abs_le]; omega) b.P_bound) h₁
  dsimp only [G]
  simp only [← add_assoc]
  exact s.move (Nat.zero_le b.D) F hF _ _ hx.1 hx.2

private lemma kernel_phase (s : Pads b) {ϑ : Law ℤ} (hp : ∀ t ∈ ϑ.support, distB b.Γ t ≤ 2*b.a)
    (N : ℕ) (hn : b.M ≤ N) (hu : N ≤ b.U)
    (τ : ℤ) (hτ : τ ∈ (s.kernel 0 N).support) (u : Fin b.π.m → ℤ)
    (hu' : u ∈ (Law.iid (Fin b.π.m) ϑ).support)
    (Y : ℤ) (hY : |Y| ≤ 4*(b.P:ℤ)*b.U) (q : Fin b.π.m) :
    SmallPhase b.Γ (pivot (anchor b.π) τ u q + b.p Y) (b.l^2) := by
  have ht := (s.kernel_small (Nat.zero_le b.D) hn hu τ hτ).2
  have hw := (b.w_a 0).trans (div_le_self b.a_pos.le b.J_ge)
  have hy : distB b.Γ (b.p Y) ≤ b.w 0 := by
    rw [PadSetup.p, distB_neg]
    exact (b.k_small _ hY).trans (b.z_w (Nat.zero_le b.D))
  have hq : ∀ i, distB b.Γ (u i) ≤ 2*b.a :=
    fun i => hp _ ((Law.mem_support_iid _ _ _).mp hu' i)
  have hj := b.B_mul (b.w_pos 0).le
  have hB := b.B_mul b.a_pos.le
  apply (distB_le _ _ (sq_nonneg _)).mp
  apply (distB_add _ _ _).trans
  by_cases he : q = anchor b.π
  · rw [pivot,he,Function.update_self]
    let I := Finset.univ.erase (anchor b.π)
    have hs : distB b.Γ (∑ j ∈ I, u j) ≤ (b.π.m:ℝ)*(2*b.a) := by
      calc
        _ ≤ ∑ j ∈ I, distB b.Γ (u j) := distB_sum b.Γ _ u
        _ ≤ ∑ _j ∈ I, 2*b.a := Finset.sum_le_sum fun i _ => hq i
        _ ≤ ∑ _j : Fin b.π.m, 2*b.a := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) fun _ _ _ => by have := b.a_pos; positivity
        _ = _ := by simp
    have hd := mul_le_mul_of_nonneg_right b.hB.dir b.a_pos.le
    linarith only [distB_sub b.Γ τ (∑ j ∈ I, u j),hs,ht,hw,hy,hj,hB,hd,b.a_eq,
      b.a_pos,b.w_pos 0]
  · rw [pivot,Function.update_of_ne he]
    linarith only [hq q,hw,hy,hj,hB,b.a_eq,b.a_pos,b.w_pos 0]

private lemma finish (s : Pads b) (hl : b.l = lam b.B) :
    Nonempty (Rebuild b.π b.Γ b.M b.U b.B) := by
  obtain ⟨ϑ,hϑ,hv⟩ := s.wide
  let K : KernelFamily b.π b.M b.U (lam b.B) :=
    ⟨ϑ,s.Z,s.kernel,fun m N hm _ _ => s.split m N hm,
      by simpa only [hl] using hv,by simpa only [hl] using s.shiftμ⟩
  refine ⟨⟨K,b.p,by simp [PadSetup.p,PadSetup.k,b.rep.1],?_,?_⟩⟩
  · simpa only [hl] using s.kernel_phase hϑ
  · intro N hn hu Y hY F hF
    have hh := s.uniform_rebuild N hn hu Y hY F hF
    rw [rectLaw_apply (b.hM.trans_le b.hU),rectLaw_apply (b.hM.trans_le hn)] at hh
    simpa only [hl] using hh

end Pads

theorem rebuild_exists (p : Profile) (Γ : Frequencies) {B : ℝ} (hB : Large p B)
    {M U : ℕ} (hM : 0 < M) (hU : M ≤ U) {r : ℤ → ℤ}
    (hr : Represents Γ M U (p.k*p.m) (p.k*p.m*p.m) B (lam B) r) :
    Nonempty (Rebuild p Γ M U B) := by
  let b : PadSetup := ⟨p,Γ,M,U,B,lam B,r,hM,hU,hB,lam_pos B,lam_small (by linarith [hB.floor]),hr⟩
  obtain ⟨s⟩ := pads_exist b
  exact s.finish rfl


end MeanLin

end Multi
