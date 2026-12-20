import Mathlib

private lemma even_gaussian_prime (z : GaussianInt) (hp : Prime z)
    (he : (z.re + z.im) % 2 = 0) :
    (z.re = 1 ∨ z.re = -1) ∧ (z.im = 1 ∨ z.im = -1) := by
  let t : GaussianInt := ⟨(z.re + z.im)/2, (z.im - z.re)/2⟩
  have hz : z = (⟨1,1⟩ : GaussianInt) * t := by
    apply Zsqrtd.ext <;> simp [t] <;> omega
  have hn : ¬ IsUnit (⟨1,1⟩ : GaussianInt) := by
    rw [← Zsqrtd.norm_eq_one_iff]
    decide
  have hu := (hp.irreducible.isUnit_or_isUnit hz).resolve_left hn
  have h : z.re*z.re + z.im*z.im = 2 := by
    have heq : z.norm = 2 := by
      rw [hz,Zsqrtd.norm_mul,(Zsqrtd.norm_eq_one_iff' (by decide) _).mpr hu]
      decide
    rw [Zsqrtd.norm_def] at heq
    linarith
  obtain ⟨ha,hb⟩ : -1 ≤ z.re ∧ z.re ≤ 1 := by
    constructor <;> by_contra! ha <;> nlinarith [sq_nonneg z.im]
  obtain ⟨hc,hd⟩ : -1 ≤ z.im ∧ z.im ≤ 1 := by
    constructor <;> by_contra! ha <;> nlinarith [sq_nonneg z.re]
  interval_cases z.re <;> interval_cases z.im <;> norm_num at h <;> norm_num

private lemma composite_gaussian (z x y : GaussianInt) (hp : Prime z)
    (he : z = x*y) (hx : x.norm.natAbs ≠ 1) (hy : y.norm.natAbs ≠ 1) : False := by
  rcases hp.irreducible.isUnit_or_isUnit he with hu | hu
  · exact hx (Zsqrtd.norm_eq_one_iff.mpr hu)
  · exact hy (Zsqrtd.norm_eq_one_iff.mpr hu)

theorem Conjectures.Goldbach.AlgwAsymformGaussianDivisibilityPinAndNineteenMiss : (by
  classical
  exact
    (∀ c p q z : GaussianInt, Prime c → Prime p → c ∣ z → p + c * q = z → Associated p c) ∧
    (¬ ((⟨3, 0⟩ : GaussianInt) ∣ ⟨19, 0⟩)) ∧
    (¬ ∃ p q : GaussianInt, Prime p ∧ Prime q ∧ p + ⟨3, 0⟩ * q = ⟨19, 0⟩)) := by
  refine ⟨?_,?_,?_⟩
  · intro c p q z hc hp hz he
    have hd : c ∣ p := by
      rw [← he] at hz
      simpa using dvd_sub hz (dvd_mul_right c q)
    exact (hc.associated_of_dvd hp hd).symm
  · rintro ⟨x,hx⟩
    have hr := congrArg Zsqrtd.re hx
    simp at hr
    omega
  · rintro ⟨p,q,hp,hq,he⟩
    obtain ⟨hr,hi⟩ := Zsqrtd.ext_iff.mp he
    simp at hr hi
    by_cases h : (p.re + p.im) % 2 = 0
    · have hh := (even_gaussian_prime p hp h).2
      omega
    obtain ⟨h1,h2⟩ := even_gaussian_prime q hq (by omega)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact composite_gaussian p ⟨2,-1⟩ ⟨7,2⟩ hp
        (by apply Zsqrtd.ext <;> simp <;> omega) (by decide) (by decide)
    · exact composite_gaussian p ⟨2,1⟩ ⟨7,-2⟩ hp
        (by apply Zsqrtd.ext <;> simp <;> omega) (by decide) (by decide)
    · exact composite_gaussian p ⟨4,1⟩ ⟨5,-2⟩ hp
        (by apply Zsqrtd.ext <;> simp <;> omega) (by decide) (by decide)
    · exact composite_gaussian p ⟨4,-1⟩ ⟨5,2⟩ hp
        (by apply Zsqrtd.ext <;> simp <;> omega) (by decide) (by decide)
