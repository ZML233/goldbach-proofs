import Conjectures.Oeis.Sun24ExceptionalSet11Part16.Setup
import Conjectures.Oeis.Sun24ExceptionalSet11Part16.Averaging

/-!
# Interval coefficients on multiples of a divisor

Rotation by the progression step and the two endpoint harmonic sums.
Proof by allezgavin with Codex (GPT-6.2-Sol and GPT-6.3-Astra).
-/

section XVCoeffPart

noncomputable section
open Finset
open scoped Classical
namespace S24

def xvSegCoeff (q : ℕ) [NeZero q] (B : Finset ℕ) (h : ZMod q) : ℂ :=
  (q:ℂ)⁻¹ * ∑ x ∈ B, ZMod.stdAddChar (-(h*(x:ZMod q)))

def XVProgressionL1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (q L a u d : ℕ) [NeZero q], 1 ≤ L → q.Coprime L → 1 ≤ d → d ∣ q →
      (∑ h ∈ (univ : Finset (ZMod q)).filter (fun h => h ≠ 0 ∧ d ∣ h.val),
        ‖xvSegCoeff q (seg L a u) h‖) ≤ C * (q:ℝ)^ε / (d:ℝ)

end S24
end

end XVCoeffPart

section XGGeomPart

/- The progression estimate uses the Fourier conventions and chord and
   geometric sum bounds from S24.XWave, XChord and XMean. -/
noncomputable section
namespace S24.XG
open Finset
open scoped Classical

lemma seg_sum {L : ℕ} (hL : 1 ≤ L) (a u : ℕ) :
    ∃ M : ℕ, ∀ f : ℕ → ℂ, (∑ x ∈ seg L a u, f x) =
      ∑ i ∈ range M, f (a % L + L*i) := by
  by_cases ha : a % L ≤ u
  · refine ⟨(u - a % L)/L + 1, fun f => ?_⟩
    symm
    refine sum_bij (fun i _ => a % L + L*i) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi
      have he := (Nat.le_div_iff_mul_le hL).mp (Nat.le_of_lt_succ (mem_range.mp hi))
      rw [mul_comm i] at he
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), by rw [Nat.add_mul_mod_self_left,Nat.mod_mod]⟩
    · intro i _ j _ hij
      exact Nat.mul_left_cancel hL (Nat.add_left_cancel hij)
    · intro x hx
      obtain ⟨hx',hxa⟩ := mem_filter.mp hx
      have he := Nat.mod_add_div x L
      rw [hxa] at he
      refine ⟨x/L,mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hL).mpr ?_)),he⟩
      rw [mul_comm _ L]
      have := mem_range.mp hx'
      omega
  · have he : seg L a u = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro x hx h
      have := mem_range.mp hx
      have := Nat.mod_le x L
      omega
    exact ⟨0,fun f => by simp [he]⟩

lemma phase {q : ℕ} [NeZero q] (h : ZMod q) (x : ℕ) :
    ZMod.stdAddChar (-(h*(x:ZMod q))) = back q h.val x := by
  simpa [wav] using (wav_product (d:=q) h.val 0 x).symm

lemma seg_norm {q L : ℕ} [NeZero q] (hL : 1 ≤ L) (a u : ℕ) (h : ZMod q) :
    ∃ M : ℕ, ‖xvSegCoeff q (seg L a u) h‖ =
      (q:ℝ)⁻¹ * ‖∑ i : Fin M, back q (h*L).val i.val‖ := by
  obtain ⟨M,he⟩ := seg_sum hL a u
  refine ⟨M,?_⟩
  have hterm (i : ℕ) :
      ZMod.stdAddChar (-(h*((↑(a % L+L*i)):ZMod q))) =
        back q h.val (a % L) * back q (h*L).val i := by
    rw [← phase,← phase]
    push_cast
    rw [mul_add,← mul_assoc,neg_add,AddChar.map_add_eq_mul]
  rw [xvSegCoeff,norm_mul,norm_inv,Complex.norm_natCast,he,
    Fin.sum_univ_eq_sum_range (fun i => back q (h*L).val i)]
  simp_rw [hterm]
  rw [← mul_sum,norm_mul,back_norm,one_mul]

lemma coeff_le {q L : ℕ} [NeZero q] (hL : 1 ≤ L) (a u : ℕ) (h : ZMod q)
    (hz : (h*L).val ≠ 0) :
    ‖xvSegCoeff q (seg L a u) h‖ ≤ (edge q (h*L).val)⁻¹ := by
  obtain ⟨M,he⟩ := seg_norm hL a u h
  have hq := NeZero.pos q
  have hk := ZMod.val_lt (h*(L:ZMod q))
  have hp : 0 < edge q (h*L).val := by
    unfold edge
    exact_mod_cast (by omega : 0 < min (h*L).val (q-(h*L).val))
  have hgeom := (mul_le_mul_of_nonneg_left (back_one_lower hq hk.le)
    (norm_nonneg _)).trans (back_geom M q (h*L).val)
  rw [he,← one_div (edge q (h*L).val),le_div_iff₀ hp]
  rw [div_eq_mul_inv] at hgeom
  linarith only [hgeom]

end S24.XG
end

end XGGeomPart

section XGHarmPart

noncomputable section
namespace S24.XG
open Finset
open scoped Classical

lemma harmonic_slice {α : Type} {q d : ℕ} (hd : 1 ≤ d)
    (B : Finset α) (f : α → ℕ) (hi : Set.InjOn f B)
    (hr : ∀ x ∈ B, 1 ≤ f x ∧ f x ≤ q ∧ d ∣ f x) :
    (∑ x ∈ B, (f x : ℝ)⁻¹) ≤ (1 + Real.log q) / d := by
  let g (x : α) := f x / d
  have hg (x : α) (hx : x ∈ B) : g x * d = f x := Nat.div_mul_cancel (hr x hx).2.2
  have hinj : Set.InjOn g B := by
    intro x hx y hy he
    apply hi hx hy
    rw [← hg x hx,← hg y hy,he]
  have hb : B.image g ⊆ Icc 1 q := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hp,hq,hdiv⟩ := hr x hx
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hdiv) hd,(Nat.div_le_self ..).trans hq⟩
  have hsum : (∑ k ∈ Icc 1 q, (k:ℝ)⁻¹) ≤ 1 + Real.log q := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      using harmonic_le_one_add_log q
  calc
    _ = (∑ k ∈ B.image g, (k:ℝ)⁻¹) / d := by
      rw [sum_image hinj,sum_div]
      refine sum_congr rfl fun x hx => ?_
      rw [← hg x hx,Nat.cast_mul,mul_inv,div_eq_mul_inv]
    _ ≤ (1 + Real.log q) / d := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact (sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ => by positivity)).trans hsum

lemma edge_sum {α : Type} {q d : ℕ} (hd : 1 ≤ d) (hdq : d ∣ q)
    (B : Finset α) (f : α → ℕ) (hi : Set.InjOn f B)
    (hr : ∀ x ∈ B, 1 ≤ f x ∧ f x < q ∧ d ∣ f x) :
    (∑ x ∈ B, (edge q (f x))⁻¹) ≤ 2 * (1 + Real.log q) / d := by
  have hi' : Set.InjOn (fun x => q - f x) B := by
    intro x hx y hy he
    apply hi hx hy
    have := (hr x hx).2.1
    have := (hr y hy).2.1
    dsimp at he
    omega
  have h₁ := harmonic_slice (q:=q) hd B f hi (fun x hx =>
    ⟨(hr x hx).1,(hr x hx).2.1.le,(hr x hx).2.2⟩)
  have h₂ := harmonic_slice (q:=q) hd B (fun x => q - f x) hi' (fun x hx =>
    ⟨Nat.sub_pos_of_lt (hr x hx).2.1,Nat.sub_le ..,Nat.dvd_sub hdq (hr x hx).2.2⟩)
  rw [two_mul,add_div]
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  unfold edge
  rcases le_total (f x) (q-f x) with h|h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right h]
    exact le_add_of_nonneg_left (by positivity)

end S24.XG
end

end XGHarmPart

section XGLonePart

noncomputable section
namespace S24
open Finset
open scoped Classical

namespace XG

lemma progression {q L d : ℕ} [NeZero q] (hL : 1 ≤ L) (hc : q.Coprime L)
    (hd : 1 ≤ d) (hdq : d ∣ q) (a u : ℕ) :
    (∑ h ∈ (univ : Finset (ZMod q)).filter (fun h => h ≠ 0 ∧ d ∣ h.val),
      ‖xvSegCoeff q (seg L a u) h‖) ≤ 2 * (1 + Real.log q) / d := by
  let B := (univ : Finset (ZMod q)).filter (fun h => h ≠ 0 ∧ d ∣ h.val)
  let f (h : ZMod q) := (h*L).val
  have hunit : IsUnit (L : ZMod q) := (ZMod.isUnit_iff_coprime L q).mpr hc.symm
  have hinj : Function.Injective f := by
    intro x y he
    apply hunit.mul_left_inj.mp
    simpa only [f,ZMod.natCast_zmod_val] using congrArg (fun k : ℕ => (k:ZMod q)) he
  have hz (h : ZMod q) (hh : h ∈ B) : f h ≠ 0 := by
    intro he
    exact (mem_filter.mp hh).2.1 (hinj (he.trans (by simp [f] : 0 = f 0)))
  have hr (h : ZMod q) (hh : h ∈ B) : 1 ≤ f h ∧ f h < q ∧ d ∣ f h := by
    refine ⟨Nat.one_le_iff_ne_zero.mpr (hz h hh),ZMod.val_lt _,?_⟩
    unfold f
    rw [ZMod.val_mul,Nat.dvd_mod_iff hdq]
    exact dvd_mul_of_dvd_left (mem_filter.mp hh).2.2 _
  exact (sum_le_sum (fun h hh => coeff_le hL a u h (hz h hh))).trans
    (edge_sum hd hdq B f hinj.injOn hr)

end XG

theorem xvProgressionL1 : XVProgressionL1 := by
  intro ε hε
  refine ⟨2 * (1 + 1/ε),by positivity,?_⟩
  intro q L a u d inst hL hc hd hdq
  refine (XG.progression hL hc hd hdq a u).trans ?_
  have hq : (1:ℝ) ≤ q := by exact_mod_cast (NeZero.pos q : 1 ≤ q)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [add_mul,one_mul,one_div,inv_mul_eq_div]
  exact add_le_add (Real.one_le_rpow hq hε.le)
    (Real.log_le_rpow_div (Nat.cast_nonneg q) hε)

end S24
end

end XGLonePart
