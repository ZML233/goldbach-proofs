import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.EligibleBase

/-!
Use residue zero at the small primes. A potential exit excludes one
residue of the arm length, so each source excludes at most seven classes.
Only the middle primes require a simultaneous choice over the sources.
-/

namespace Drift

open Finset Filter

namespace Eligible

variable {t y z q p a : ℕ}

private def forbidden (y q : ℕ) : Finset ℕ :=
  ((Local.right y).image fun u => ((q-1)*(y-11+u)) % q) ∪
  ((Local.left y).image fun u => (y-11+u) % q)

private theorem forbidden_card (y q : ℕ) : (forbidden y q).card ≤ 8 := by
  unfold forbidden
  exact (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans
    ((Local.card_le y).trans (by decide)))

private theorem excluded (hq : q.Prime) (hm : p+20 ≤ y)
    (hz : z ∈ Out y p) (hd : q ∣ z) : p % q ∈ forbidden y q := by
  rcases mem_union.mp hz with hr | hl
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp hr
    refine mem_union_left _ (mem_image.mpr ⟨u, hu, ?_⟩)
    symm
    change p ≡ (q-1)*(y-11+u) [MOD q]
    apply Nat.ModEq.add_right_cancel' (y-11+u)
    rw [show p+(y-11+u) = y+p-11+u by omega, ← Nat.succ_mul,
      show (q-1).succ = q by have := hq.two_le; omega]
    exact (Nat.modEq_zero_iff_dvd.mpr hd).trans
      (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right q _)).symm
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp hl
    refine mem_union_right _ (mem_image.mpr ⟨u, hu, ?_⟩)
    symm
    change p ≡ y-11+u [MOD q]
    rw [show y-11+u = p+(y-p-11+u) by omega]
    simpa only [Nat.add_zero] using
      (Nat.ModEq.refl p).add (Nat.modEq_zero_iff_dvd.mpr hd).symm

private theorem out_card (y p : ℕ) : (Out y p).card ≤ 7 := by
  unfold Out R Lft
  exact (card_union_le _ _).trans
    ((Nat.add_le_add card_image_le card_image_le).trans (Local.card_le y))

private theorem out_pos (hz : z ∈ Out y p) :
    ∃ u ∈ Icc 2 20, z = y+p-11+u ∨ z = y-p-11+u := by
  rcases mem_union.mp hz with hr | hl
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp hr
    obtain ⟨h1,h2,_⟩ := Local.limits_right hu
    exact ⟨u, mem_Icc.mpr ⟨h1,h2⟩, .inl rfl⟩
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp hl
    obtain ⟨h1,h2,_⟩ := Local.limits_left hu
    exact ⟨u, mem_Icc.mpr ⟨h1,h2⟩, .inr rfl⟩

private theorem next_source (hy : Source y) (hp : p.Prime)
    (ha : 2 < p) (hb : p % 105 = Local.residue y)
    (hm : p+20 ≤ y) (hz : z ∈ Out y p) : Source z := by
  have ho := hy.1
  have hp2 := hp.eq_two_or_odd
  rcases mem_union.mp hz with hr | hl
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp hr
    have := (Local.limits_right hu).2.2.2
    exact ⟨by omega, Local.right_unit hy.2 hb hm hu⟩
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp hl
    have := (Local.limits_left hu).2.2.2
    exact ⟨by omega, Local.left_unit hy.2 hb hm hu⟩

private theorem small_prime (hz : Source z) (hq : q.Prime) (hb : q < 11) :
    ¬ q ∣ z := by
  intro hd
  have H : ∀ r : Fin 11, r.val.Prime → r.val = 2 ∨ r.val ∣ 105 := by decide +kernel
  rcases H ⟨q,hb⟩ hq with h2 | h105
  · change q = 2 at h2
    have := hz.1
    subst q
    omega
  · have := (hz.2.of_dvd_left hd).eq_one_of_dvd h105
    exact hq.ne_one this

private def initial (t y a : ℕ) : Finset ℕ :=
  (Ioc a (a + 2^(t^2))).filter fun p =>
    p.Prime ∧ p % 105 = Local.residue y % 105 ∧
    ∀ q ∈ (Icc 11 (t^100)).filter Nat.Prime, p % q ∉ forbidden y q

private theorem initial_sub : initial t y a ⊆ Ioc a (a+2^(t^2)) := filter_subset _ _

private theorem initial_gap (hw : a + 2^(t^2) + 20 ≤ y) (hp : p ∈ initial t y a) :
    p + 20 ≤ y := by
  have := (mem_Ioc.mp (initial_sub hp)).2
  omega

private theorem initial_size (hs : Small.Supply t) (hy : Source y) (hw : GoodWindow t a) :
    2^(t^2) / t^6 ≤ (initial t y a).card :=
  Nat.div_le_of_le_mul <|
    hs a (Local.residue y) hw.1 hw.2.2.2.1 (Local.residue_unit hy.2) hw.2.2.2.2
      (forbidden y) (fun q _ _ _ => forbidden_card y q)

private theorem kept_spec {v : ℕ → ℕ} (ht : 11 ≤ t^100) (hy : Source y)
    (hw : GoodWindow t a) (ha : a + 2^(t^2) + 20 ≤ y)
    (hp : p ∈ Middle.kept t v (initial t y a) (Out y)) :
    p ∈ Ioc a (a + 2^(t^2)) ∧ p.Prime ∧ p % 105 = Local.residue y ∧
      ∀ z ∈ Out y p, Safe t (fun q => if q ≤ t^100 then 0 else v q) z := by
  obtain ⟨hi,hc⟩ := Middle.mem_kept.mp hp
  have hm := initial_gap ha hi
  obtain ⟨hpI, hpr, hres, hcut⟩ := mem_filter.mp hi
  rw [Nat.mod_eq_of_lt (Local.residue_lt y)] at hres
  have hl : 2 < p := lt_trans (lt_of_le_of_lt (by omega) hw.1) (mem_Ioc.mp hpI).1
  refine ⟨hpI, hpr, hres, fun z hz => ?_⟩
  have hs := next_source hy hpr hl hres hm hz
  refine ⟨hs, fun q hq hbound => ?_⟩
  by_cases hsmall : q ≤ t^100
  · simp only [ite_eq_left hsmall, Nat.zero_add]
    by_cases hlow : q < 11
    · exact small_prime hs hq hlow
    intro hd
    exact hcut q (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hsmall⟩,hq⟩)
      (excluded hq hm hz hd)
  · simp only [ite_eq_right hsmall]
    intro hd
    exact hc z hz q hq (by omega) hbound (Nat.mod_eq_zero_of_dvd hd)

end Eligible

open Eligible in
theorem eligible : ∀ᶠ t : ℕ in atTop, Small.Supply t → Middle.Supply t → Eligible t := by
  filter_upwards [eventually_ge_atTop 11] with t ht
  have ht' : 11 ≤ t^100 := ht.trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 1 ≤ 100))
  intro hs hm S a hsize hsrc hwin
  let P (y : ℕ) := initial t y (a y)
  obtain ⟨v, hv⟩ := hm S a P Out hsize (fun _ _ => initial_sub)
    (fun y hy => initial_size hs (hsrc y hy) (hwin y hy).1)
    (fun y hy _ hp => initial_gap (hwin y hy).2 hp)
    (fun y _ p _ => out_card y p)
    (fun _ _ _ _ _ hz => out_pos hz)
  refine ⟨fun q => if q ≤ t^100 then 0 else v q,
    fun y => Middle.kept t v (P y) (Out y), fun q hq => ite_eq_left (by omega), ?_⟩
  intro y hy
  refine ⟨hv y hy, ?_, fun _ hp => kept_spec ht' (hsrc y hy) (hwin y hy).1 (hwin y hy).2 hp⟩
  have hsub : Middle.kept t v (P y) (Out y) ⊆ Ioc (a y) (a y + 2^(t^2)) :=
    fun _ hp => initial_sub (Middle.mem_kept.mp hp).1
  simpa only [Nat.card_Ioc, Nat.add_sub_cancel_left] using card_le_card hsub

end Drift
