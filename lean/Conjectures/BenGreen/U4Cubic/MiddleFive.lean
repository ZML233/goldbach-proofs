import Mathlib
import Conjectures.BenGreen.U4Cubic.MiddleDefs
import Conjectures.BenGreen.U4Five
import Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge

namespace Conjectures.BenGreen.U4Cubic.MiddleFive

open scoped BigOperators Classical Pointwise
open Finset
open Conjectures.BenGreen.U4Cubic.Middle
open Conjectures.BenGreen.U4Transfer.QuadLift
open Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge

noncomputable section

/-- Lemma 8 in product form. The sum and the projection of the second
point determine the projection of the first point, hence its representative. -/
theorem projection_bound {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [DecidableEq A] [DecidableEq B] (π : A →+ B)
    {E D : Finset A} (hD : D ⊆ E) :
    (E.image π).card * D.card ≤ (E + E).card * (D.image π).card := by
  have hx : ∀ z ∈ E.image π, ∃ x ∈ E, π x = z := fun _ hz => mem_image.mp hz
  choose! r hr hπ using hx
  rw [← card_product, ← card_product]
  refine card_le_card_of_injOn (fun w : B × A => (r w.1 + w.2, π w.2)) ?_ ?_
  · rintro ⟨z, y⟩ hw
    obtain ⟨hz, hy⟩ := mem_product.mp hw
    exact mem_product.mpr ⟨add_mem_add (hr z hz) (hD hy), mem_image_of_mem π hy⟩
  · rintro ⟨z, y⟩ hw ⟨z', y'⟩ hw' he
    obtain ⟨hs, hp⟩ : r z + y = r z' + y' ∧ π y = π y' := Prod.mk.inj he
    have heq := congrArg π hs
    rw [map_add, map_add, hπ z (mem_product.mp hw).1, hπ z' (mem_product.mp hw').1,
      hp] at heq
    obtain rfl := add_right_cancel heq
    exact Prod.ext rfl (add_left_cancel hs)

variable {p n : ℕ} [Fact p.Prime]

private def shear (A : Mat p n) :
    (V p n × V p n) ≃ₗ[ZMod p] (V p n × V p n) :=
  (LinearEquiv.refl _ _).skewProd (LinearEquiv.refl _ _) (-A)

private lemma shear_apply (A : Mat p n) (z : V p n × V p n) :
    shear A z = (z.1, z.2 - A z.1) := by
  simp [shear, sub_eq_add_neg]

private lemma shear_card (A : Mat p n) (T : Finset (V p n × V p n)) :
    (T.image (shear A)).card = T.card :=
  card_image_of_injective T (shear A).injective

private lemma shear_sum_card (A : Mat p n) (T : Finset (V p n × V p n)) :
    (T.image (shear A) + T.image (shear A)).card = (T + T).card := by
  rw [← Finset.image_add, shear_card]

private lemma shear_graph (A M : Mat p n) (b : V p n)
    (D : Finset (V p n × V p n)) (hD : ∀ z ∈ D, z.2 = M z.1 + b) :
    (((D.image (shear A)).image Prod.snd).card : ℝ) ≤ (p : ℝ) ^ rk (M - A) := by
  let W := LinearMap.range (M - A)
  have sub : (D.image (shear A)).image Prod.snd ⊆
      (univ : Finset W).image (fun x => x.val + b) := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
    refine mem_image.mpr ⟨⟨(M - A) z.1, ⟨z.1, rfl⟩⟩, mem_univ _, ?_⟩
    simp only [shear_apply, LinearMap.sub_apply, hD z hz]
    abel
  have hc : ((D.image (shear A)).image Prod.snd).card ≤ Fintype.card W :=
    (card_le_card sub).trans (card_image_le.trans_eq card_univ)
  rw [Module.card_eq_pow_finrank (K := ZMod p) (V := W), ZMod.card] at hc
  rw [rk, Real.rpow_natCast]
  exact_mod_cast hc

private lemma frequency_bound (A M : Mat p n) (b : V p n)
    (T : Finset (V p n × V p n)) {a R K : ℝ}
    (hclose : rk (M - A) ≤ R)
    (hhit : (p : ℝ) ^ (-a / 2) * (p : ℝ) ^ n ≤
      ((T.filter (fun z => z.2 = M z.1 + b)).card : ℝ))
    (hsmall : ((T + T).card : ℝ) ≤ K * (p : ℝ) ^ n)
    (hK : K ≤ (p : ℝ) ^ (a / 2)) :
    (((T.image (shear A)).image Prod.snd).card : ℝ) ≤ (p : ℝ) ^ (R + a) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  let E := T.image (shear A)
  let D := T.filter (fun z => z.2 = M z.1 + b)
  let D' := D.image (shear A)
  have hd : D' ⊆ E := image_mono (shear A) (filter_subset _ _)
  have hproj : ((E.image Prod.snd).card : ℝ) * D'.card ≤
      ((E + E).card : ℝ) * (D'.image Prod.snd).card := by
    exact_mod_cast projection_bound (AddMonoidHom.snd (V p n) (V p n)) hd
  have h1 : (p : ℝ) ^ (-a / 2) * (p : ℝ) ^ n ≤ D'.card := by
    rw [show D'.card = D.card from shear_card A D]
    exact hhit
  have h2 : ((E + E).card : ℝ) ≤ (p : ℝ) ^ (a / 2) * (p : ℝ) ^ n := by
    rw [show (E + E).card = (T + T).card from shear_sum_card A T]
    exact hsmall.trans (mul_le_mul_of_nonneg_right hK (by positivity))
  have h3 : ((D'.image Prod.snd).card : ℝ) ≤ (p : ℝ) ^ R :=
    (shear_graph A M b D (fun _ hz => (mem_filter.mp hz).2)).trans
      (Real.rpow_le_rpow_of_exponent_le hp1 hclose)
  apply le_of_mul_le_mul_right _ (show 0 < (p : ℝ) ^ (-a / 2) * (p : ℝ) ^ n by positivity)
  refine (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans
    (hproj.trans ((mul_le_mul h2 h3 (by positivity) (by positivity)).trans_eq ?_))
  rw [mul_right_comm, ← Real.rpow_add hp, ← mul_assoc, ← Real.rpow_add hp]
  ring_nf


/- The two conversions from powers of d to powers of p used in (52) and (56). -/
private lemma cost_bounds (hp : 5 ≤ p) {δ Q : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hQ : 10 ≤ Q) :
    ((δ / 2) ^ 2300)⁻¹ ≤ (p : ℝ) ^ (cost Q δ / 2) ∧
    (p : ℝ) ^ (-cost Q δ) ≤ (δ / 2) ^ 18579 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hlog : 1 ≤ Real.log p := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 2)
      (show (2 : ℝ) ^ 2 ≤ p by exact_mod_cast (show 2 ^ 2 ≤ p by omega))
    rw [Real.log_pow] at h
    push_cast at h
    linarith [Real.log_two_gt_d9]
  have he : Real.log (δ / 2) = -ell δ := by
    unfold ell
    rw [Real.log_div hδ.ne' (by norm_num), one_div, Real.log_inv]
    ring
  have hA : 10 ≤ Q * Real.log p :=
    hQ.trans (le_mul_of_one_le_right (by linarith) hlog)
  have conv (t : ℝ) (k : ℕ) (hk : (k : ℝ) ≤ t * (Q * Real.log p)) :
      (p : ℝ) ^ (-(t * Q * ell δ)) ≤ (δ / 2) ^ k := by
    have eq : (p : ℝ) ^ (-(t * Q * ell δ)) = (δ / 2) ^ (t * (Q * Real.log p)) := by
      rw [Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos (by positivity : 0 < δ / 2), he]
      congr 1
      ring
    rw [eq, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) hk
  constructor
  · have h := conv 15000 2300 (by push_cast; linarith only [hA])
    rw [Real.rpow_neg hp0.le] at h
    rw [show cost Q δ / 2 = 15000 * Q * ell δ by unfold cost; ring]
    simpa only [inv_inv] using (inv_le_inv₀ (by positivity) (by positivity)).mpr h
  · exact conv 30000 18579 (by push_cast; linarith only [hA])

section Estimates

variable {d u N ε M a R : ℝ}

private lemma u_lower (hd : 0 < d) (hN : 0 < N) {s : ℝ}
    (hs : d ^ 134 * N ≤ s) :
    d ^ 144 ≤ d ^ 10 * s / N := by
  rw [le_div_iff₀ hN, show 144 = 10 + 134 by rfl, pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

private lemma bad_bound (hd : 0 < d) (hd' : d ≤ 1 / 2) (hN : 0 < N)
    (hu : d ^ 144 ≤ u) :
    d ^ 1200 * N ≤ u ^ 8 * N / 256 := by
  have h8 : d ^ 8 ≤ 1 / 256 :=
    (pow_le_pow_left₀ hd.le hd' 8).trans_eq (by norm_num)
  calc
    _ ≤ d ^ 1160 * N :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hd.le (by linarith)
        (by decide : 1160 ≤ 1200)) hN.le
    _ = (d ^ 144) ^ 8 * d ^ 8 * N := by
      rw [← pow_mul, ← pow_add]
    _ ≤ u ^ 8 * (1 / 256) * N :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ (by positivity) hu 8) h8
          (by positivity) (by positivity)) hN.le
    _ = _ := by ring

private lemma epsilon_lower (hd : 0 < d) (hd' : d ≤ 1 / 2) (hu : d ^ 144 ≤ u) :
    d ^ 1800 ≤ u ^ 4 / (16 * Real.sqrt ((d ^ 2300)⁻¹)) := by
  have h4 : d ^ 4 ≤ 1 / 16 :=
    (pow_le_pow_left₀ hd.le hd' 4).trans_eq (by norm_num)
  have hs : Real.sqrt ((d ^ 2300)⁻¹) = (d ^ 1150)⁻¹ := by
    rw [Real.sqrt_inv, show 2300 = 1150 * 2 by rfl, pow_mul, Real.sqrt_sq (by positivity)]
  calc
    _ ≤ d ^ 1730 := pow_le_pow_of_le_one hd.le (by linarith) (by decide : 1730 ≤ 1800)
    _ = (d ^ 144) ^ 4 * d ^ 1150 * d ^ 4 := by
      rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ u ^ 4 * d ^ 1150 * (1 / 16) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu 4)
        (by positivity)) h4 (by positivity) (by positivity)
    _ = _ := by rw [hs, div_mul_eq_div_div, div_inv_eq_mul]; ring

private lemma tuple_lower (hd : 0 < d) (hd' : d ≤ 1 / 2) (hN : 0 < N)
    (hu : d ^ 144 ≤ u) (he : d ^ 1800 ≤ ε) :
    d ^ 18579 * N ^ 5 ≤ u ^ 4 * ε ^ 10 * N ^ 5 / 8 := by
  have h3 : d ^ 3 ≤ 1 / 8 :=
    (pow_le_pow_left₀ hd.le hd' 3).trans_eq (by norm_num)
  calc
    _ = (d ^ 144) ^ 4 * (d ^ 1800) ^ 10 * d ^ 3 * N ^ 5 := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    _ ≤ u ^ 4 * ε ^ 10 * (1 / 8) * N ^ 5 := by
      gcongr
    _ = _ := by ring

private lemma fourier_lower (hd : 0 < d) (hd' : d ≤ 1 / 2)
    (ha : (p : ℝ) ^ (-a) ≤ d ^ 18579)
    (hu : d ^ 144 ≤ u) (hM : 0 < M) (hM' : M ≤ (p : ℝ) ^ (R + a))
    {c : ℝ} (hc : u ^ 2 / (2 * Real.sqrt M) ≤ c) :
    (p : ℝ) ^ (-(R + 2 * a)) ≤ c ^ 2 := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have h2 : d ^ 2 ≤ 1 / 4 :=
    (pow_le_pow_left₀ hd.le hd' 2).trans_eq (by norm_num)
  have h : (p : ℝ) ^ (-a) ≤ u ^ 4 / 4 := by
    calc
      _ ≤ d ^ 578 := ha.trans (pow_le_pow_of_le_one hd.le (by linarith)
        (by decide : 578 ≤ 18579))
      _ = (d ^ 144) ^ 4 * d ^ 2 := by rw [← pow_mul, ← pow_add]
      _ ≤ u ^ 4 * (1 / 4) := mul_le_mul (pow_le_pow_left₀ (by positivity) hu 4)
        h2 (by positivity) (by positivity)
      _ = _ := by ring
  calc
    _ = (p : ℝ) ^ (-a) / (p : ℝ) ^ (R + a) := by
      rw [← Real.rpow_sub hp]
      congr 1
      ring
    _ ≤ u ^ 4 / 4 / M := by gcongr
    _ = (u ^ 2 / (2 * Real.sqrt M)) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hM.le, ← pow_mul, ← div_mul_eq_div_div]
      ring
    _ ≤ c ^ 2 := pow_le_pow_left₀ (by positivity) hc 2

end Estimates


private def alt {A : Type*} [AddCommGroup A] (x : Fin 5 → A) : A :=
  x 0 - x 1 + x 2 - x 3 + x 4

set_option maxHeartbeats 800000 in
/-- Apply the five-reflection estimate and give all five positions the same
peak threshold, including the exceptional middle position. -/
private lemma five_reflections (hp : 5 ≤ p)
    (g : V p n → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1)
    (E : Finset (V p n × V p n)) (B : Finset (V p n))
    {a d R : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 2)
    (ha : (p : ℝ) ^ (-a) ≤ d ^ 18579)
    (hlo : d ^ 134 * (p : ℝ) ^ n ≤ E.card)
    (hhi : (E.card : ℝ) ≤ (p : ℝ) ^ n)
    (hsmall : ((E + E).card : ℝ) ≤ (d ^ 2300)⁻¹ * (p : ℝ) ^ n)
    (hfreq : ((E.image Prod.snd).card : ℝ) ≤ (p : ℝ) ^ (R + a))
    (hbad : (B.card : ℝ) ≤ d ^ 1200 * (p : ℝ) ^ n)
    (hpeak : ∀ z ∈ E, z.1 ∉ B ∧ d ^ 10 ≤ ‖wigner g z.1 z.2‖) :
    (p : ℝ) ^ (-a) * ((p : ℝ) ^ n) ^ 5 ≤
      ((univ.filter (fun z : Fin 5 → V p n =>
        ∃ ξ : Fin 5 → V p n,
          (∀ i, z i ∉ B ∧ d ^ 1800 ≤ ‖wigner g (z i) (ξ i)‖) ∧
          (p : ℝ) ^ (-(R + 2 * a)) ≤ ‖fourierCoeff g (alt ξ)‖ ^ 2)).card : ℝ) := by
  let N := (p : ℝ) ^ n
  let K := (d ^ 2300)⁻¹
  let M := ((E.image Prod.snd).card : ℝ)
  let u := d ^ 10 * E.card / N
  let ε := u ^ 4 / (16 * Real.sqrt K)
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hN : 0 < N := pow_pos hp0 n
  have hE : E.Nonempty :=
    card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hlo))
  have hM : 0 < M := Nat.cast_pos.mpr (card_pos.mpr (hE.image _))
  have hK : 1 ≤ K :=
    (one_le_inv₀ (by positivity : 0 < d ^ 2300)).mpr
      (pow_le_one₀ hd.le (by linarith))
  have hu : d ^ 144 ≤ u := u_lower hd hN hlo
  have he : d ^ 1800 ≤ ε := epsilon_lower hd hd' hu
  have hB : (B.card : ℝ) ≤ u ^ 8 * N / 256 :=
    hbad.trans (bad_bound hd hd' hN hu)
  have hw : ∀ z ∈ E, d ^ 10 ≤ ‖wigner g z.1 z.2‖ := fun z hz => (hpeak z hz).2
  have href := Conjectures.BenGreen.U4Five p hp n g hg E K hE hhi hK
    (by rw [Finset.image_add_product]; exact hsmall)
    (d ^ 10) (by positivity) (by simpa only [wigner, dotV, eChar_std] using hw)
    B hB (fun z hz => (hpeak z hz).1)
  let good := fun z : Fin 5 → V p n =>
    ∃ ξ : Fin 5 → V p n,
      (∀ i, i ≠ 2 → (z i, ξ i) ∈ E) ∧ z 2 ∉ B ∧
      ε ≤ ‖wigner g (z 2) (ξ 2)‖ ∧
      u ^ 2 / (2 * Real.sqrt M) ≤ ‖fourierCoeff g (alt ξ)‖
  have hcount : u ^ 4 * ε ^ 10 * N ^ 5 / 8 ≤ ((univ.filter good).card : ℝ) := by
    simpa only [good, alt, wigner, U4Transfer.U4Steps1to4Bridge.fourierCoeff, eChar_std, dotV, u, ε, M, N] using href
  refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans
    ((tuple_lower hd hd' hN hu he).trans (hcount.trans (Nat.cast_le.mpr (card_le_card ?_))))
  intro z hz
  obtain ⟨ξ, hzE, hzB, hmid, hc⟩ := (mem_filter.mp hz).2
  refine mem_filter.mpr ⟨mem_univ _, ξ, ?_, fourier_lower hd hd' ha hu hM hfreq hc⟩
  intro i
  by_cases hi : i = 2
  · subst i
    exact ⟨hzB, he.trans hmid⟩
  · obtain ⟨hb, hw'⟩ := hpeak _ (hzE i hi)
    exact ⟨hb, (pow_le_pow_of_le_one hd.le (by linarith) (by decide : 10 ≤ 1800)).trans hw'⟩


section Labels

variable {f : V p n → ℂ} {d a R : ℝ}

/- Evaluation in the second argument is linear in h, via the flipped map. -/
private def modeBase (P : Packet f d a) (S : Mat p n)
    (z : Fin 5 → V p n) (i : Fin 5 → Fin P.J) : V p n :=
  alt (fun k => P.q (z k) (i k) - S (z k))

private def modeLinear (P : Packet f d a) (T : Family p n)
    (z : Fin 5 → V p n) (i : Fin 5 → Fin P.J) : Mat p n :=
  alt (fun k => P.Q (z k) (i k) - T.flip (z k))

private lemma affine_alt (P : Packet f d a) (S : Mat p n) (T : Family p n)
    (h : V p n) (z ξ : Fin 5 → V p n) (i : Fin 5 → Fin P.J)
    (hξ : ∀ k, ξ k + (S + T h) (z k) = P.Q (z k) (i k) h + P.q (z k) (i k)) :
    alt ξ = modeBase P S z i + modeLinear P T z i h := by
  have he (k : Fin 5) : ξ k = P.Q (z k) (i k) h + P.q (z k) (i k) - (S + T h) (z k) :=
    eq_sub_iff_add_eq.mpr (hξ k)
  simp only [modeBase, modeLinear, alt, he, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.flip_apply]
  abel


private lemma shear_peaks (hp : 5 ≤ p) (P : Packet f d a)
    (F : Fit P.H P.M a R) (h : V p n) (hh : h ∈ F.G) :
    ∀ z ∈ (P.T h).image (shear (F.S + F.T h)),
      z.1 ∉ P.B h ∧ d ^ 10 ≤
        ‖wigner (quadMod (centeredDeriv f h) (F.S + F.T h)) z.1 z.2‖ := by
  intro z hz
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
  rw [shear_apply, wigner_quadMod hp _ _ (F.sym h)]
  simpa only [sub_add_cancel] using P.peak h (F.sub hh) w hw

private lemma many_labels (hp : 5 ≤ p) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hd : 0 < d) (hd' : d ≤ 1 / 2)
    (hK : (d ^ 2300)⁻¹ ≤ (p : ℝ) ^ (a / 2))
    (ha : (p : ℝ) ^ (-a) ≤ d ^ 18579)
    (P : Packet f d a) (F : Fit P.H P.M a R)
    (h : V p n) (hh : h ∈ F.G) :
    (p : ℝ) ^ (-a) * ((p : ℝ) ^ n) ^ 5 ≤
      ((univ.filter (fun z =>
        ∃ i, (p : ℝ) ^ (-(R + 2 * a)) ≤
          ‖fourierCoeff (quadMod (centeredDeriv f h) (F.S + F.T h))
            (modeBase P F.S z i + modeLinear P F.T z i h)‖ ^ 2)).card : ℝ) := by
  let A := F.S + F.T h
  let E := (P.T h).image (shear A)
  let g := quadMod (centeredDeriv f h) A
  have hh' := F.sub hh
  have hg : ∀ x, ‖g x‖ ≤ 1 := quadMod_norm_le (centeredDeriv_norm_le hf h) A
  have hsize : d ^ 134 * (p : ℝ) ^ n ≤ E.card ∧ (E.card : ℝ) ≤ (p : ℝ) ^ n := by
    rw [show E.card = (P.T h).card from shear_card A _]
    exact P.size h hh'
  have hsmall : ((E + E).card : ℝ) ≤ (d ^ 2300)⁻¹ * (p : ℝ) ^ n := by
    rw [show (E + E).card = (P.T h + P.T h).card from shear_sum_card A _]
    exact P.small h hh'
  have hfreq := frequency_bound A (P.M h) (P.b h) (P.T h)
    (F.close h hh) (P.hit h hh') (P.small h hh') hK
  have href := five_reflections hp g hg E (P.B h) hd hd' ha hsize.1 hsize.2
    hsmall hfreq (P.bad h hh') (shear_peaks hp P F h hh)
  refine href.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro z hz
  obtain ⟨ξ, hw, hc⟩ := (mem_filter.mp hz).2
  have hcover (k : Fin 5) :
      ∃ j, ξ k + A (z k) = P.Q (z k) j h + P.q (z k) j := by
    apply P.cover h hh' (z k) (hw k).1
    rw [← wigner_centeredDeriv_eq_wigner_midProd,
      ← wigner_quadMod hp _ A (F.sym h)]
    exact (hw k).2
  choose i hi using hcover
  rw [affine_alt P F.S F.T h z ξ i hi] at hc
  exact mem_filter.mpr ⟨mem_univ _, i, hc⟩

end Labels

theorem five : Five := by
  intro p _ hp n f hf δ Q R hδ hδ' hQ _ P F
  obtain ⟨hK, ha⟩ := cost_bounds hp hδ hδ' hQ
  exact ⟨{
    J := P.J
    count := P.count
    b := modeBase P F.S
    L := modeLinear P F.T
    many := many_labels hp hf (by positivity) (by linarith) hK ha P F
  }⟩

end

end Conjectures.BenGreen.U4Cubic.MiddleFive
