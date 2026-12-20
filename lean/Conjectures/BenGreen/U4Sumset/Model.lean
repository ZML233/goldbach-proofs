import Mathlib
import Conjectures.BenGreen.U4Sumset.Defs

namespace Conjectures.BenGreen.U4Sumset

open scoped Classical Pointwise
open Finset
open Conjectures.BenGreen.U4Cubic.Middle

noncomputable section

variable {p n : ℕ} [Fact p.Prime]

-- The same growth estimate controls both the doubling in the model
-- and the set of possible defects of an additive lift.
private lemma growth_bound {T D : Finset (Pt p n)} {q : ℝ}
    (hT : Small T q) (hDT : D ⊆ T)
    (hsize : (T.card : ℝ) ≤ 2 * D.card) (r : ℕ) :
    ((r • D - r • D).card : ℝ) ≤
      (p : ℝ) ^ ((4 * (r : ℝ) + 1) * q) * D.card := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  obtain ⟨_, htwo, hlo, _, hsum⟩ := hT
  have ht : 0 < (T.card : ℝ) := lt_of_lt_of_le (by positivity) hlo
  have hne := card_pos.mp (Nat.cast_pos.mp ht)
  rw [Real.rpow_neg hp.le, inv_mul_le_iff₀ (by positivity)] at hlo
  have hratio : ((T + D).card : ℝ) / T.card ≤ (p : ℝ) ^ (2 * q) := by
    rw [div_le_iff₀ ht, two_mul, Real.rpow_add hp, mul_assoc]
    have hsub : (T + D).card ≤ (T + T).card :=
      card_le_card (Finset.add_subset_add (Subset.refl _) hDT)
    exact (Nat.cast_le.mpr hsub).trans
      (hsum.trans (mul_le_mul_of_nonneg_left hlo (by positivity)))
  have hpr := (NNRat.cast_le (K := ℝ)).mpr
    (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hne D r r)
  push_cast at hpr
  have htd : (T.card : ℝ) ≤ (p : ℝ) ^ q * D.card :=
    hsize.trans (mul_le_mul_of_nonneg_right htwo (by positivity))
  calc
    _ ≤ _ := hpr
    _ ≤ ((p : ℝ) ^ (2 * q)) ^ (r + r) * ((p : ℝ) ^ q * D.card) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hratio _) htd
        (by positivity) (by positivity)
    _ = _ := by
      rw [← mul_assoc, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
      push_cast
      ring_nf

omit [Fact p.Prime] in
private lemma clog_bounds {s : ℕ} (hp : 1 < p) (hs : 0 < s) :
    s ≤ p ^ Nat.clog p s ∧ p ^ Nat.clog p s ≤ p * s := by
  refine ⟨Nat.le_pow_clog hp s, ?_⟩
  by_cases h : 1 < s
  · have hk := Nat.clog_pos hp h
    calc
      _ = p * p ^ (Nat.clog p s).pred := by
        rw [← pow_succ', ← Nat.succ_eq_add_one, Nat.succ_pred_eq_of_pos hk]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self p h).le
  · have : s = 1 := by omega
    simp [this, hp.le]

theorem avoid_short {k : ℕ} (S : Finset (Pt p n))
    (h0 : 0 ∈ S) (hk : S.card ≤ p^k) :
    ∃ π : Pt p n →ₗ[ZMod p] V p k,
      ∀ z ∈ S, π z = 0 → z = 0 := by
  let M := Pt p n →ₗ[ZMod p] V p k
  let : Fintype M :=
    Fintype.ofInjective
      (fun l : M => fun v => l v)
      (fun l r e => LinearMap.ext (congrFun e))
  let bad (z : Pt p n) :=
    (univ : Finset M).filter fun π => π z = 0
  have step (z : Pt p n) (hz : z ≠ 0) :
      p^k * (bad z).card ≤ Fintype.card M := by
    obtain ⟨φ,hφ⟩ :=
      Module.Projective.exists_dual_eq_one (ZMod p) hz
    have he : (univ : Finset (V p k)).card = p^k := by
      simp [V, ZMod.card]
    rw [← he, ← card_product, ← card_univ]
    refine card_le_card_of_injOn
      (fun a : V p k × M => φ.smulRight a.1 + a.2)
      (fun _ _ => mem_univ _) ?_
    rintro ⟨v,f⟩ hf ⟨w,g⟩ hg e
    change φ.smulRight v + f =
      φ.smulRight w + g at e
    have ef : f z = 0 :=
      (mem_filter.mp (mem_product.mp hf).2).2
    have eg : g z = 0 :=
      (mem_filter.mp (mem_product.mp hg).2).2
    have ev : φ z • v + f z = φ z • w + g z :=
      DFunLike.congr_fun e z
    simp only [hφ, one_smul, ef, eg, add_zero] at ev
    subst w
    exact Prod.ext rfl (add_left_cancel e)
  let T := S.erase 0
  have ht : T.card < p^k :=
    (card_erase_lt_of_mem h0).trans_le hk
  have hcard : (T.biUnion bad).card < Fintype.card M := by
    apply Nat.lt_of_mul_lt_mul_left (a := p^k)
    calc
      _ ≤ p^k * ∑ z ∈ T, (bad z).card :=
        Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ _z ∈ T, Fintype.card M := by
        rw [mul_sum]
        exact sum_le_sum fun z hz =>
          step z (mem_erase.mp hz).1
      _ = T.card * Fintype.card M := by
        rw [sum_const, smul_eq_mul]
      _ < _ := Nat.mul_lt_mul_of_pos_right
        ht Fintype.card_pos
  obtain ⟨π,_,hπ⟩ :=
    exists_mem_notMem_of_card_lt_card
      (hcard.trans_eq card_univ.symm)
  refine ⟨π, fun z hz he => by
    by_contra hn
    exact hπ (mem_biUnion.mpr
      ⟨z, mem_erase.mpr ⟨hn,hz⟩,
        mem_filter.mpr ⟨mem_univ _, he⟩⟩)⟩

theorem lift_short {k m : ℕ}
    (D : Finset (Pt p n))
    (π : Pt p n →ₗ[ZMod p] V p k)
    (U : Submodule (ZMod p) (V p k))
    (avoid : ∀ z ∈ (3*m) • D - (3*m) • D,
      π z = 0 → z = 0)
    (liftable : ∀ x : U,
      ∃ z ∈ m • D - m • D, π z = x.val) :
    ∃ L : U →ₗ[ZMod p] Pt p n,
      ∀ x, L x ∈ m • D - m • D ∧
        π (L x) = x.val := by
  choose l hl he using liftable
  have hadd (x y : U) : l (x + y) = l x + l y := by
    apply sub_eq_zero.mp
    apply avoid
    · obtain ⟨a, ha, b, hb, h⟩ :=
        mem_sub.mp (hl (x+y))
      obtain ⟨c, hc, d, hd, h'⟩ :=
        mem_sub.mp (hl x)
      obtain ⟨e, he', f, hf, h''⟩ :=
        mem_sub.mp (hl y)
      rw [← h, ← h', ← h'',
        show (3*m) = m + m + m by omega, add_nsmul, add_nsmul,
        show (a-b)-(c-d+(e-f)) =
          (a+d+f)-(b+c+e) by abel]
      exact sub_mem_sub
        (add_mem_add (add_mem_add ha hd) hf)
        (add_mem_add (add_mem_add hb hc) he')
    · simp only [map_sub, map_add, he,
        Submodule.coe_add, sub_self]
  let g : U →+ Pt p n := {
    toFun := l
    map_add' := hadd
    map_zero' := by simpa using (hadd 0 0).symm }
  exact ⟨g.toZModLinearMap p,
    fun x => ⟨hl x, he x⟩⟩

private lemma model_image_sub {k : ℕ} (π : Pt p n →ₗ[ZMod p] V p k)
    (A : Finset (Pt p n)) :
    (A - A).image π = A.image π - A.image π :=
  image_image₂_distrib (map_sub π)

private lemma model_injective {k m : ℕ} (hm : 1 ≤ m)
    (D : Finset (Pt p n)) (π : Pt p n →ₗ[ZMod p] V p k)
    (avoid : ∀ z ∈ (3*m) • D - (3*m) • D, π z = 0 → z = 0) :
    (D.image π).card = D.card := by
  apply card_image_iff.mpr
  intro x hx y hy hxy
  apply sub_eq_zero.mp
  apply avoid
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show 1 ≤ 3*m by omega)
    rw [hr, add_nsmul, one_smul]
    have hpad : r • x ∈ r • D := nsmul_mem_nsmul hx
    exact mem_sub.mpr
      ⟨_, add_mem_add hx hpad, _, add_mem_add hy hpad, add_sub_add_right_eq_sub _ _ _⟩
  · rw [map_sub, hxy, sub_self]

private lemma model_liftable {k m : ℕ} (D : Finset (Pt p n))
    (π : Pt p n →ₗ[ZMod p] V p k)
    (U : Submodule (ZMod p) (V p k))
    (hU : ∀ v ∈ U, ∃ x y : Fin m → V p k,
      (∀ i, x i ∈ D.image π ∧ y i ∈ D.image π) ∧
      v = ∑ i, (x i - y i)) :
    ∀ v : U, ∃ z ∈ m • D - m • D, π z = v.val := by
  intro v
  obtain ⟨x, y, hxy, he⟩ := hU v v.property
  have hmem (f : Fin m → V p k) (hf : ∀ i, f i ∈ D.image π) :
      ∑ i, f i ∈ m • D.image π :=
    mem_nsmul.mpr ⟨fun i => ⟨f i, hf i⟩, Fin.sum_ofFn f⟩
  rw [← mem_image, model_image_sub, image_nsmul, he, sum_sub_distrib]
  exact sub_mem_sub (hmem x fun i => (hxy i).1) (hmem y fun i => (hxy i).2)

private lemma model_card {k : ℕ} (U : Submodule (ZMod p) (V p k))
    {b : ℝ} (hb : ((k - Module.finrank (ZMod p) U : ℕ) : ℝ) ≤ b) :
    (p : ℝ) ^ (-b) * (p : ℝ) ^ k ≤ Fintype.card U := by
  have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : 0 < (p : ℝ) := lt_of_lt_of_le zero_lt_one hp
  have hdim : (k : ℝ) ≤ ((k - Module.finrank (ZMod p) U : ℕ) : ℝ) +
      (Module.finrank (ZMod p) U : ℝ) := by
    exact_mod_cast (show k ≤ k - Module.finrank (ZMod p) U +
      Module.finrank (ZMod p) U by omega)
  rw [Module.card_eq_pow_finrank (K := ZMod p) (V := U), ZMod.card,
    Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hp0]
  exact Real.rpow_le_rpow_of_exponent_le hp (by linarith only [hdim, hb])

private lemma model_size {T D : Finset (Pt p n)} {q : ℝ}
    (hT : Small T q) (hsize : (T.card : ℝ) ≤ 2 * D.card) :
    (p : ℝ) ^ (-(2 * q)) * (p : ℝ) ^ n ≤ D.card := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [two_mul, neg_add, Real.rpow_add hp, mul_assoc,
    Real.rpow_neg hp.le, inv_mul_le_iff₀ (by positivity)]
  have hlo := hT.2.2.1
  rw [Real.rpow_neg hp.le] at hlo
  exact hlo.trans (hsize.trans (mul_le_mul_of_nonneg_right hT.2.1 (by positivity)))

private lemma model_density {k s c : ℕ} {e : ℝ}
    (hk : p ^ k ≤ p * s) (hs : (s : ℝ) ≤ (p : ℝ) ^ e * c) :
    (p : ℝ) ^ k * (p : ℝ) ^ (-(1 + e)) ≤ c := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [mul_comm, Real.rpow_neg hp.le, inv_mul_le_iff₀ (by positivity),
    Real.rpow_add hp, Real.rpow_one, mul_assoc]
  exact (show (p : ℝ) ^ k ≤ p * (s : ℝ) by exact_mod_cast hk).trans
    (mul_le_mul_of_nonneg_left hs hp.le)

private lemma lift_card {k : ℕ} (U : Submodule (ZMod p) (V p k))
    (W : Submodule (ZMod p) (Pt p n)) (e : U ≃ W) :
    Fintype.card U = Fintype.card W :=
  Fintype.card_congr e

theorem model : Model := by
  intro m H hm _ prem p n inst hp T D q hT hDT hsize
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hq := hT.1
  have hlarge := model_size hT hsize
  have hD : D.Nonempty := card_pos.mp (Nat.cast_pos.mp
    (lt_of_lt_of_le (by positivity) hlarge))
  let S := (3*m) • D - (3*m) • D
  have hzero : 0 ∈ S := by
    obtain ⟨x, hx⟩ := hD
    have hx' : (3*m) • x ∈ (3*m) • D := nsmul_mem_nsmul hx
    simpa only [sub_self] using sub_mem_sub hx' hx'
  let k := Nat.clog p S.card
  obtain ⟨hk, hk'⟩ := clog_bounds (p := p) (by omega) (card_pos.mpr ⟨0, hzero⟩)
  obtain ⟨π, hπ⟩ := avoid_short (k := k) S hzero hk
  have hcard := model_injective hm D π hπ
  let e := (12 * (m : ℝ) + 1) * q
  have hS : (S.card : ℝ) ≤ (p : ℝ) ^ e * D.card := by
    have h := growth_bound hT hDT hsize (3*m)
    rw [show 4 * ((3*m : ℕ) : ℝ) = 12 * (m : ℝ) by push_cast; ring] at h
    exact h
  have hdensity : (p : ℝ) ^ k * (p : ℝ) ^ (-(1 + e)) ≤ (D.image π).card := by
    rw [hcard]
    exact model_density hk' hS
  have hdiff : ((D.image π - D.image π).card : ℝ) ≤
      (p : ℝ) ^ (5 * q) * (D.image π).card := by
    rw [hcard, ← model_image_sub]
    refine (Nat.cast_le.mpr card_image_le).trans ?_
    simpa only [one_smul, Nat.cast_one, show (4 : ℝ) * 1 + 1 = 5 by norm_num]
      using growth_bound hT hDT hsize 1
  obtain ⟨U, hcodim, hrep⟩ := prem p hp k (D.image π) (1 + e) (5 * q)
    (hD.image π) (by unfold e; positivity) (by positivity) hdensity hdiff
  obtain ⟨L, hL⟩ := lift_short D π U hπ (model_liftable D π U hrep)
  have hinj : Function.Injective L := by
    intro x y h
    exact Subtype.ext ((hL x).2.symm.trans ((congrArg π h).trans (hL y).2))
  refine ⟨LinearMap.range L, ?_, ?_⟩
  · have hcap : D.card ≤ p ^ k := by
      rw [← hcard]
      simpa [V, ZMod.card] using card_le_univ (D.image π)
    let b := H * (2 + e + Real.log p * (1 + 5 * q))
    have hb : ((k - Module.finrank (ZMod p) U : ℕ) : ℝ) ≤ b := by
      rw [show (1 : ℝ) + (1 + e) = 2 + e by ring] at hcodim
      exact hcodim
    rw [← lift_card U L.range (LinearEquiv.ofInjective L hinj).toEquiv]
    calc
      _ = (p : ℝ) ^ (-b) * ((p : ℝ) ^ (-(2 * q)) * (p : ℝ) ^ n) := by
        rw [← mul_assoc, ← Real.rpow_add hp0,
          show -cut m p H q = -b + -(2 * q) by unfold cut b e; ring]
      _ ≤ (p : ℝ) ^ (-b) * (p : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left (hlarge.trans (by exact_mod_cast hcap)) (by positivity)
      _ ≤ (Fintype.card U : ℝ) := model_card U hb
  · rintro z ⟨x, rfl⟩
    exact (hL x).1

end

end Conjectures.BenGreen.U4Sumset
