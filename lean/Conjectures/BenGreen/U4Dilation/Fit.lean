import Conjectures.BenGreen.U4Dilation.Cost
import Conjectures.BenGreen.U4Dilation.Many

namespace GreenDilation
noncomputable section
open Finset
open scoped Classical BigOperators

variable {p n : ℕ} [Fact p.Prime] {P r : ℝ}

lemma fit_tail (M : V p n → Mat p n) (D : Finset (V p n)) (c : ZMod p)
    (U : Submodule (ZMod p) (V p n)) (L : U →ₗ[ZMod p] Mat p n) (hP : 2 ≤ P)
    (hs : (Fintype.card (V p n) : ℝ)^4 ≤
      4 * P^2 * (univ.sigma (goodSamples M D c U L r)).card) :
    ∃ (b : Mat p n) (T : V p n →ₗ[ZMod p] Mat p n) (H : Finset (V p n)),
      H ⊆ D ∧ (Fintype.card (V p n) : ℝ) ≤ P^4 * H.card ∧
      ∀ x ∈ H, rk (M x - (b + T x)) ≤ 4*r := by
  let s := univ.sigma (goodSamples M D c U L r)
  let N := (Fintype.card (V p n) : ℝ)
  have hN : 0 < N := by unfold N; positivity
  have hn : s.Nonempty := by
    by_contra! he
    change N^4 ≤ 4*P^2*s.card at hs
    rw [he, card_empty, Nat.cast_zero, mul_zero] at hs
    exact (pow_pos hN 4).not_ge hs
  let f : (Σ _v : U, Four (V p n)) → (Fin 3 → V p n) := fun q => Fin.tail q.2
  obtain ⟨t, _, ht⟩ := pick_fibre s hn f
  let w := s.filter fun q => f q = t
  let g : (Σ _v : U, Four (V p n)) → V p n := fun q => q.2 0
  have hw {v : U} {x : Four (V p n)} (h : Sigma.mk v x ∈ w) :
      ((∀ i, x i ∈ D) ∧ probe c x = v.val) ∧
      rk (sampleMat M c x - L v) ≤ 4*r ∧ Fin.tail x = t := by
    obtain ⟨hu, he⟩ := mem_filter.mp h
    obtain ⟨hm, hr⟩ := mem_filter.mp (mem_sigma.mp hu).2
    exact ⟨mem_reps.mp hm, hr, he⟩
  have hi : Set.InjOn g w := by
    rintro ⟨v,x⟩ hx ⟨u,y⟩ hy e
    obtain ⟨⟨_, hv⟩, _, ex⟩ := hw hx
    obtain ⟨⟨_, hu⟩, _, ey⟩ := hw hy
    have exy : x = y := by
      funext i
      exact Fin.cases (show x 0 = y 0 from e) (fun j => congrFun (ex.trans ey.symm) j) i
    subst y
    have : v = u := Subtype.ext (hv.symm.trans hu)
    subst u
    rfl
  obtain ⟨T, hT⟩ := L.exists_extend
  let b := M (t 0) - T (t 0) - c • ((M (t 1) - T (t 1)) - (M (t 2) - T (t 2)))
  refine ⟨b,T,w.image g,?_,?_,?_⟩
  · intro x hx
    obtain ⟨⟨v,y⟩,hy,rfl⟩ := mem_image.mp hx
    exact (hw hy).1.1 0
  · rw [card_image_of_injOn hi]
    have hm : (s.image f).card ≤ Fintype.card (V p n)^3 := by
      simpa only [Fintype.card_fun, Fintype.card_fin] using card_le_univ (s.image f)
    have hsw : (s.card : ℝ) ≤ N^3 * w.card := by
      unfold N w
      exact_mod_cast ht.trans (Nat.mul_le_mul_right _ hm)
    apply le_of_mul_le_mul_right _ (pow_pos hN 3)
    calc
      N * N^3 = N^4 := by ring
      _ ≤ 4 * P^2 * s.card := hs
      _ ≤ 4 * P^2 * (N^3 * w.card) := mul_le_mul_of_nonneg_left hsw (by positivity)
      _ = 4 * (P^2 * w.card * N^3) := by ring
      _ ≤ P^2 * (P^2 * w.card * N^3) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hP]) (by positivity)
      _ = _ := by ring
  · intro z hz
    obtain ⟨⟨v,x⟩,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨⟨_, he⟩, h1, h2⟩ := hw hx
    have e1 : x 1 = t 0 := congrFun h2 0
    have e2 : x 2 = t 1 := congrFun h2 1
    have e3 : x 3 = t 2 := congrFun h2 2
    have ee : T v.val = L v := LinearMap.congr_fun hT v
    change rk (M (x 0) - (b + T (x 0))) ≤ _
    convert h1 using 2
    rw [← ee, ← he]
    simp only [b, sampleMat, probe, e1, e2, e3, map_add, map_sub, map_smul, smul_sub]
    abel

def rankExp (C : ℝ) := ⌈8 * (1 + 4*C) * 19⌉₊

theorem fit_columns (M : V p n → Mat p n) (E : V p n → Finset (V p n))
    (A H : Finset (V p n)) {C : ℝ} (hc : 0 < C) (hs : RankStability C)
    (hp : 5 ≤ p) (hP : 2 ≤ P) (hpP : (p : ℝ) ≤ P)
    (hA : (Fintype.card (V p n) : ℝ) ≤ P * A.card)
    (hE : ∀ h, ((E h).card : ℝ) ≤ P) (hM : ∀ h ∈ H, Sym (M h))
    (ha : ∀ m ∈ A, ∃ (U : Submodule (ZMod p) (V p n)) (D : Finset (V p n)) (c : ZMod p),
      D ⊆ H ∧ Matches M E m D ∧ (Fintype.card (V p n) : ℝ) ≤ P * Fintype.card U ∧
      ∀ v : U, (Fintype.card (V p n) : ℝ)^3 ≤ P * (reps D c v.val).card) :
    ∃ (S : Mat p n) (T : V p n →ₗ[ZMod p] Mat p n) (B : Finset (V p n)),
      B ⊆ H ∧ (Fintype.card (V p n) : ℝ) ≤ P^4 * B.card ∧
      (∀ x, Sym (S + T x)) ∧ ∀ x ∈ B, price (M x - (S + T x)) ≤ P^rankExp C := by
  obtain ⟨m, hm, hcost⟩ := choose_column M E A hP hpP hA hE
  obtain ⟨U,D,c,hD,hmat,hu,hr⟩ := ha m hm
  have ha' := mean_cost M E hmat U c hP hu hr hcost
  have hn (v : U) : (reps D c v.val).Nonempty := by
    by_contra! he
    have h := hr v
    rw [he, card_empty, Nat.cast_zero, mul_zero] at h
    exact (by positivity : 0 < (Fintype.card (V p n) : ℝ)^3).not_ge h
  obtain ⟨L,hL⟩ := mean_fit hp hc hs (sampleMat M c) (fun v : U => reps D c v.val) hn
  let r := (1 + 4*C) * meanTri M U D c
  obtain ⟨b,T,B,hB,hd,hb⟩ := fit_tail (r := r) M D c U L hP (many_samples M D c U L hP hu hr hL)
  refine ⟨symmMap p n b, (symmMap p n).comp T, B, hB.trans hD, hd, ?_, ?_⟩
  · intro x
    rw [LinearMap.comp_apply, ← map_add]
    exact symmMap_symm _
  intro x hx
  rw [LinearMap.comp_apply, ← map_add]
  have h1 := (symmMap_error hp (hM x (hD (hB hx))) (b + T x)).trans
    (mul_le_mul_of_nonneg_left (hb x hx) (by norm_num))
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
  have hlog' : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  have h0 : 0 < P := by linarith
  have h0' : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  rw [price, Real.rpow_def_of_pos h0', ← Real.exp_log h0, ← Real.exp_nat_mul, Real.exp_le_exp]
  calc
    _ ≤ Real.log p * (2 * (4*r)) := mul_le_mul_of_nonneg_left h1 hlog
    _ = 8 * (1 + 4*C) * (Real.log p * meanTri M U D c) := by unfold r; ring
    _ ≤ 8 * (1 + 4*C) * (19 * Real.log P) :=
      mul_le_mul_of_nonneg_left ha' (by positivity)
    _ = 8 * (1 + 4*C) * 19 * Real.log P := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hlog'

end
end GreenDilation
