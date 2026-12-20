import Conjectures.Erdos.Oai14Beal.CyclicPart03
import Conjectures.Erdos.Oai14Beal.SpectralBoundPart01
import Conjectures.Goldbach.FnsIrreducibility.Proof025
import Conjectures.Goldbach.FnsIrreducibility.Proof026

/- Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0.
   Descent23 with modifications for Goldbach, version 4.36 and the indicated heights. -/
section
namespace Direct.Mordell23

open UpperHalfPlane in
private theorem hermite {v w : ℂ} {d : ℝ}
    (hw : w.im * v.re - w.re * v.im = d) (hd : 0 < d) :
    ∃ p q : ℤ × ℤ, det p q = 1 ∧
      3 * (Complex.normSq (p.1 * v + p.2 * w)) ^ 2 ≤ 4 * d ^ 2 := by
  have hv : v ≠ 0 := by
    intro h
    simp [h] at hw
    exact hd.ne hw
  have hi : (w / v).im = d / Complex.normSq v := by
    rw [Complex.div_im, ← sub_div, hw]
  let z : ℍ := ⟨w / v, hi.symm ▸ div_pos hd (Complex.normSq_pos.mpr hv)⟩
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  refine ⟨(g 1 1, g 1 0), (g 0 1, g 0 0), ?_, ?_⟩
  · simpa only [det, Matrix.det_fin_two, mul_comm] using g.property
  · have hx := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hg
    have hz : z.im = _ := hi
    rw [ModularGroup.im_smul_eq_div_normSq, hz, div_div, div_pow, ← mul_div_assoc,
      le_div_iff₀ (pow_pos (mul_pos (Complex.normSq_pos.mpr hv)
        (normSq_denom_pos _ z.im_ne_zero)) _), ← map_mul, ModularGroup.denom_apply] at hx
    rw [show v * (g 1 0 * (z : ℂ) + g 1 1) = g 1 1 * v + g 1 0 * w by
          change v * (_ * (w / v) + _) = _
          field_simp
          ring] at hx
    exact hx

namespace Cubic

private theorem real_root {f : Cubic ℝ} (hf : f.Valid) (hz : f.disc ≠ 0) :
    ∃ r, f.F r = 0 ∧ 0 < f.H r := by
  let u (x : ℝ) := f.F (x, 1 - x ^ 2)
  have hc : Continuous u := by unfold u F; fun_prop
  have hv : 0 ∈ Set.uIcc (u (-1)) (u 1) := by
    rw [show u (-1) = -u 1 by unfold u F; ring, Set.mem_uIcc]
    grind
  obtain ⟨x, -, hx⟩ := intermediate_value_uIcc hc.continuousOn hv
  let r := (x, 1 - x ^ 2)
  change f.F r = 0 at hx
  refine ⟨r, hx, ?_⟩
  have hs := hf.syzygy r
  rw [hx, zero_pow (by decide), mul_zero, add_zero] at hs
  have hb := hf.bracket r (-1, x)
  rw [hx, show det r (-1, x) = 1 by unfold det r; ring] at hb
  apply (show Odd 3 by decide).pow_pos_iff.mp
  rw [← hs]
  exact sq_pos_of_ne_zero (by grind)

private theorem short_bounds {f : Cubic ℝ} (hf : f.Valid) (hz : f.disc ≠ 0) {r p : ℝ × ℝ}
    (hr : f.F r = 0) (hh : 0 < f.H r)
    (hq : 3 * (f.h r p ^ 2 + |f.disc| * det r p ^ 2) ^ 2 ≤ 4 * |f.disc| * f.H r ^ 2) :
    3 * f.H p ^ 2 ≤ 4 * |f.disc| ∧ 27 * f.F p ^ 4 ≤ 256 * |f.disc| := by
  let u := f.h r p ^ 2
  let v := f.disc * det r p ^ 2
  have hu : 0 ≤ u := sq_nonneg _
  have hv : |v| = |f.disc| * det r p ^ 2 := by rw [abs_mul, abs_sq]
  rw [← hv] at hq
  have hu' : u = f.H r * f.H p + v := f.dot_sq r p
  constructor
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos hh)
    apply le_trans _ hq
    rw [mul_assoc, ← mul_pow, mul_comm (f.H p), ← sub_eq_iff_eq_add.mpr hu']
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [← sq_abs]
    gcongr
    simpa [abs_of_nonneg hu] using abs_sub u v
  have he : |f.disc| * f.F p ^ 2 * f.H r ^ 3 ≤ 2 * (u + |v|) ^ 3 := by
    calc
      _ = |v| * (3 * u + v) ^ 2 := by
        rw [hv, hu']
        have hb := hf.bracket r p
        have hs := hf.syzygy r
        rw [hr] at hb hs
        dsimp only [v]
        clear * - hb hs
        grobner
      _ ≤ |v| * (3 * u + |v|) ^ 2 := by
        rw [← sq_abs]
        gcongr
        simpa [abs_of_nonneg hu] using abs_add_le (3 * u) v
      _ ≤ _ := by
        have k : 0 ≤ (u - |v|) ^ 2 * (2 * u + |v|) := by positivity
        linear_combination k
  change 3 * (u + |v|) ^ 2 ≤ _ at hq
  apply le_of_mul_le_mul_right _ (show 0 < |f.disc| ^ 2 * f.H r ^ 6 by positivity)
  linear_combination 27 * (pow_le_pow_left₀ (by positivity) he 2) +
    4 * (pow_le_pow_left₀ (by positivity) hq 3)

private theorem short_real {f : Cubic ℝ} (hf : f.Valid) (hz : f.disc ≠ 0) :
    ∃ p q : ℤ × ℤ, det p q = 1 ∧
      3 * f.H (p.1, p.2) ^ 2 ≤ 4 * |f.disc| ∧ 27 * f.F (p.1, p.2) ^ 4 ≤ 256 * |f.disc| := by
  obtain ⟨r, hr, hh⟩ := real_root hf hz
  let e (t : ℝ × ℝ) : ℂ := ⟨f.h r t, √|f.disc| * det r t⟩
  obtain ⟨p, q, hp, hq⟩ := hermite (v := e (1, 0)) (w := e (0, 1))
    (d := √|f.disc| * f.H r) (by dsimp [e, H, h, det]; grobner) (by positivity)
  refine ⟨p, q, hp, short_bounds hf hz hr hh ?_⟩
  have he : p.1 * e (1, 0) + p.2 * e (0, 1) = e (p.1, p.2) := by
    apply Complex.ext <;> simp [e, h, det] <;> grobner
  rw [mul_pow, Real.sq_sqrt (abs_nonneg _), he, Complex.normSq_apply] at hq
  simpa [e, ← pow_two, mul_pow, Real.sq_sqrt (abs_nonneg _), mul_assoc] using hq

private theorem short {f : Cubic ℤ} (hf : f.Valid) (hz : f.disc ≠ 0) :
    ∃ p q, det p q ^ 2 = 1 ∧ 0 ≤ f.F p ∧ 0 ≤ det p q ^ 3 * f.G p ∧
      3 * f.H p ^ 2 ≤ 4 * |f.disc| ∧ 27 * f.F p ^ 4 ≤ 256 * |f.disc| := by
  let r : Cubic ℝ := ⟨f.a, f.b, f.c, f.d, f.B⟩
  have hv : r.Valid := by dsimp [r, Valid]; unfold Valid at hf; exact_mod_cast hf
  have hz' : r.disc = f.disc := by simp [r, disc, A, C]
  obtain ⟨p, q, hdet, hp⟩ := short_real hv (hz'.symm ▸ by exact_mod_cast hz)
  have hp' : 3 * f.H p ^ 2 ≤ 4 * |f.disc| ∧ 27 * f.F p ^ 4 ≤ 256 * |f.disc| := by
    rw [hz'] at hp
    dsimp [r, H, h, F, A, C] at hp ⊢
    exact_mod_cast hp
  have aux (x : ℤ) : ∃ k : ℤ, k ^ 2 = 1 ∧ 0 ≤ k * x := by
    rcases le_total 0 x with h|h
    · exact ⟨1, by decide, by simpa⟩
    · exact ⟨-1, by decide, by simpa⟩
  obtain ⟨i, hi, hiF⟩ := aux (f.F p)
  let u := (i * p.1, i * p.2)
  obtain ⟨j, hj, hjG⟩ := aux (f.G u)
  let v := (i * j * q.1, i * j * q.2)
  have hd : det u v = j := by
    unfold det at *
    dsimp only [u, v]
    grobner
  have huF : f.F u = i * f.F p := by dsimp [F, u]; grobner
  have huH : f.H u = f.H p := by dsimp [H, h, u]; grobner
  refine ⟨u, v, ?_⟩
  rw [hd, show j ^ 3 = j by grobner, huF, huH, mul_pow,
    show i ^ 4 = 1 by grobner, one_mul]
  exact ⟨hj, hiF, hjG, hp'⟩

private theorem pos_b {f : Cubic ℤ} (hf : f.Valid) (hz : f.disc ≠ 0)
    (ha : f.a = 0) (hg : 0 ≤ f.g) : 0 < f.b := by
  apply lt_of_le_of_ne
  · apply (show Odd 3 by decide).pow_nonneg_iff.mp
    rw [show f.b ^ 3 = f.g by unfold g A; grobner]
    exact hg
  · intro hb
    apply hz
    unfold Valid at hf
    rw [ha, ← hb, zero_mul, zero_mul] at hf
    simp [disc, A, ha, ← hb, show f.B = 0 by omega]

private theorem rem (x : ℤ) {y : ℤ} (hy : 0 < y) :
    ∃ k : ℤ, 0 ≤ x + k * y ∧ x + k * y < y := by
  refine ⟨-(x / y), ?_⟩
  rw [show x + -(x / y) * y = x % y by
        linear_combination -Int.emod_add_mul_ediv x y]
  exact ⟨Int.emod_nonneg _ hy.ne', Int.emod_lt_of_pos _ hy⟩

theorem Valid.reduce {f : Cubic ℤ} (hf : f.Valid) (hz : f.disc ≠ 0) :
    ∃ p q, det p q ^ 2 = 1 ∧ (f.trans p q).Normal := by
  obtain ⟨p, q, hd, hF, hG, h1, h2⟩ := short hf hz
  refine ⟨p, ?_⟩
  have mk (k : ℤ) (hshear :
      let f' := f.trans p (combo p q (k, 1))
      (0 ≤ f'.b ∧ f'.b < f'.a) ∨ (f'.a = 0 ∧ 0 ≤ f'.c ∧ f'.c < 2 * f'.b)) :
      ∃ q, det p q ^ 2 = 1 ∧ (f.trans p q).Normal := by
    have he : det p (combo p q (k, 1)) = det p q := by unfold det combo; grobner
    refine ⟨combo p q (k, 1), he.symm ▸ hd, ⟨?_, ?_, ?_, hshear⟩⟩
    · simpa only [hf.trans_g, he] using hG
    · simpa only [hf.trans_A, hf.trans_disc, he, hd, one_pow, one_mul] using h1
    · simpa only [trans_a, hf.trans_disc, he, hd, one_pow, one_mul] using h2
  change 0 ≤ (f.trans p q).a at hF
  rcases hF.eq_or_lt with ha|ha
  · have hb : 0 < (f.trans p q).b := pos_b (hf.trans_valid p q)
      (by simpa [hf.trans_disc, hd]) ha.symm (by simpa only [hf.trans_g])
    obtain ⟨k, hk⟩ := rem (f.trans p q).c (mul_pos (by decide : (0:ℤ) < 2) hb)
    refine mk k (.inr ⟨ha.symm, ?_⟩)
    simpa [trans_shear_b, trans_shear_c, ← ha] using hk
  · obtain ⟨k, hk⟩ := rem (f.trans p q).b ha
    exact mk k (.inl (by simpa only [trans_shear_b, trans_a] using hk))

end Cubic

open Direct.Mordell23.Cubic

private theorem lift {x y z T : ℤ} (hy : y ^ 2 = x ^ 3 + z * T ^ 2) (hcop : IsCoprime x (T ^ 2))
    (hT : T ≠ 0) :
    ∃ f : Cubic ℤ, f.Valid ∧ f.disc = z ∧ f.a = T ∧ f.A = x := by
  obtain ⟨s, u, hu⟩ := hcop
  let b := s * y
  let c' := s ^ 2 * z - u * x * (s * x + 1)
  let B' := -u * y
  let f : Cubic ℤ := ⟨T, b, c' * T, b * c' - 2 * B', B' * T⟩
  have hv : f.Valid := by dsimp [Valid, f]; grobner
  have hx : f.A = x := by dsimp [A, f, b, c']; grobner
  have hg : f.g = y := by rw [g, hx]; dsimp [f, b, B']; grobner
  refine ⟨f, hv, ?_, rfl, hx⟩
  have hs := hv.syzygy (1, 0)
  rw [F_one, H_one, G_one, hx, hg, hy] at hs
  exact mul_right_cancel₀ (pow_ne_zero 2 hT) (add_left_cancel hs.symm)

private theorem inverse {p q : ℤ × ℤ} (hd : det p q ^ 2 = 1) :
    ∃ t, IsCoprime t.1 t.2 ∧ combo p q t = (1, 0) := by
  refine ⟨(q.2 * det p q, -p.2 * det p q), ⟨p.1, q.1, ?_⟩, ?_⟩
  · unfold det at *
    grobner
  · unfold combo det at *
    apply Prod.ext <;> grobner

theorem reduce_signed {x y z : ℤ} {m : ℕ} (hz : 2 ≤ |z|) (hcop : IsCoprime x z)
    (hy : y^2 = x^3 + z^(2*m+1)) :
    ∃ (f : Cubic ℤ) (t : ℤ × ℤ), f.Valid ∧ f.Normal ∧ IsCoprime t.1 t.2 ∧
      f.disc = z ∧ f.H t = x ∧ f.F t = |z|^m := by
  have hz' : 0 < |z| := by omega
  have he : z ^ (2 * m) = (|z| ^ m) ^ 2 := by rw [← abs_pow, sq_abs, mul_comm, pow_mul]
  rw [pow_succ' z, he] at hy
  obtain ⟨f, hv, hdisc, ha, hx⟩ := lift hy (he ▸ hcop.pow_right) (pow_ne_zero _ hz'.ne')
  obtain ⟨p, q, hd, hn⟩ := hv.reduce (by rw [hdisc]; exact abs_pos.mp hz')
  obtain ⟨t, ht, hc⟩ := inverse hd
  have hz'' : (f.trans p q).disc = z := by rw [hv.trans_disc, hd, one_pow, one_mul, hdisc]
  have hx' : (f.trans p q).H t = x := by rw [hv.trans_H, hd, hc, H_one, one_mul, hx]
  refine ⟨f.trans p q,t,hv.trans_valid p q,hn,ht,hz'',hx',?_⟩
  rw [trans_F,hc,F_one,ha]

theorem descent (exclude : Exclusion) : Problem := by
  intro x y z m hz hm hzsmall hxsmall hcop hy
  obtain ⟨f,t,hv,hn,ht,hz'',hx',hF⟩ := reduce_signed hz hcop hy
  apply exclude (f := f) (m := m) (t := t)
  exact {
    valid := hv
    normal := hn
    two := hz''.symm ▸ hz
    fixed := hm
    small := hz''.symm ▸ hzsmall
    prim := ht
    value := by rw [hz'',hF]
    upper := hx'.symm ▸ hxsmall
    cop := by rw [hx',hz'']; exact hcop }

end Direct.Mordell23
end

/- Signed23 -/
section
namespace Direct

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

private theorem orient {x y z : ℤ} {n : ℕ} (he : x ^ 2 = y ^ 3 + z ^ n) :
    x.natAbs^2 + y.natAbs^3 = z.natAbs^n ∨ x.natAbs^2 + z.natAbs^n = y.natAbs^3 ∨
    y.natAbs^3 + z.natAbs^n = x.natAbs^2 := by
  have h {a b c : ℤ} (e : a = b + c) :
      a.natAbs + b.natAbs = c.natAbs ∨ a.natAbs + c.natAbs = b.natAbs ∨
      b.natAbs + c.natAbs = a.natAbs := by omega
  simpa only [Int.natAbs_pow] using h he

private theorem nonzero {x z : ℤ} (hxz : IsCoprime x z) (hz : 2 ≤ |z|) :
    0 < x.natAbs := by
  by_contra! hx
  have h : x = 0 := by omega
  rw [h, isCoprime_zero_left, Int.isUnit_iff] at hxz
  rcases hxz with rfl | rfl <;> norm_num at hz

theorem height23 {x y z : ℤ} {n : ℕ} (hn : 23 ≤ n) (hz : 2 ≤ |z|) (hyz : IsCoprime y z)
    (he : x ^ 2 = y ^ 3 + z ^ n) :
    |z|^n ≤ 2^444 ∧ |y| ≤ 2^166 := by
  have hxz : IsCoprime x z := by
    apply IsCoprime.of_isCoprime_of_dvd_left _ (dvd_pow_self x (by decide : 2 ≠ 0))
    obtain ⟨w,hw⟩ := dvd_pow_self z (by omega : n ≠ 0)
    rw [he,hw,mul_comm z w]
    exact hyz.pow_left.add_mul_right_left _
  have hxy : IsCoprime x y := by
    apply IsCoprime.of_isCoprime_of_dvd_left _ (dvd_pow_self x (by decide : 2 ≠ 0))
    rw [he, add_comm, pow_succ y 2]
    exact hyz.symm.pow_left.add_mul_right_left _
  have hz' : 0 < z.natAbs := by rw [← Int.natCast_natAbs] at hz; omega
  have hs := CubeprimeHeight.primitive (nonzero hxz hz) (nonzero hyz hz) hz'
    (Int.isCoprime_iff_nat_coprime.mp hxy)
    (Int.isCoprime_iff_nat_coprime.mp hxz)
    (Int.isCoprime_iff_nat_coprime.mp hyz) (orient he)
  obtain ⟨hy', hsmall⟩ := CubeprimeHeight.cheap_bound23
    (global_of_spectral @Spectral.inequality localBridge) hs ((Full.pow hz' _).mono hn)

  constructor
  · rw [← Int.natCast_natAbs]
    exact_mod_cast hsmall
  · rw [← Int.natCast_natAbs]
    exact_mod_cast hy'

theorem bounded23 {x y z : ℤ} (hz : 2 ≤ |z|) (hyz : IsCoprime y z)
    (he : x^2 = y^3 + z^23) : |z| ≤ 647422 ∧ |y| ≤ 2^166 := by
  obtain ⟨hu,hv⟩ := height23 le_rfl hz hyz he
  refine ⟨?_,hv⟩
  by_contra! hb
  have h := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 647423)
    (show 647423 ≤ |z| by omega) 23
  exact (by decide +kernel : ¬ (647423:ℤ)^23 ≤ 2^444) (h.trans hu)

theorem signed_of_exclusion23 (cert : Mordell23.Exclusion)
    {x y z : ℤ} (hz : 2 ≤ |z|) (hyz : IsCoprime y z) (he : x^2 = y^3 + z^23) : False := by
  obtain ⟨hu,hv⟩ := height23 le_rfl hz hyz he
  exact Mordell23.descent cert (m := 11) hz rfl hu ((le_abs_self y).trans hv) hyz he

end Direct
end
