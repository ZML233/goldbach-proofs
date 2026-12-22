import Conjectures.Kourovka.LaurentElementaryGeneration.FareyIntervals

noncomputable section
namespace LaurentSteps.Farey

def term (a b : ℤ) : F := a*t+b

theorem term_lin (a b : ℤ) : term a b = inc (lin a b) := by
  simp [term,lin,t]

theorem term_neg (a b : ℤ) : term (-a) (-b) = -term a b := by
  simp [term]; ring
theorem term_sub (a b c d : ℤ) : term (a-c) (b-d) = term a b - term c d := by
  simp [term]; ring
theorem term_value (z : ℚ) (a b : ℤ) :
    Value z (term a b) (a*z+b) := ((Value.int z a).mul (Value.variable_t z)).sum (Value.int z b)

def Either (S : Set F) (x : F) : Prop := x ∈ S ∨ -x ∈ S

def Fan (S : Set F) (s y : F) : Set F :=
  {u | Either S (u*y) ∧ ∃ (a : ℤ) (j : ℕ), 0 < j ∧ u = a*s + j}

def Covered (S : Set F) (s y : F) : Prop :=
  ∀ v ∈ S, ∃ a j : ℤ, j ≠ 0 ∧ v = ((a:F)*s + j)*y

variable {S : Set F} {s x y : F} {a b c d : ℤ} {z : ℚ}

theorem Either.neg (h : Either S x) : Either S (-x) := by
  simpa [Either,or_comm] using h
theorem Either.rod (h : Either S x) : Rod S x :=
  h.elim Rod.mem (fun a => (Rod.mem a).unsigned)

theorem fan_of_old (cover : Covered S s y) (hy : y ≠ 0) (v : F) (hv : v ∈ S) :
    Rod (Fan S s y) (v/y) := by
  obtain ⟨i,j,hj,e⟩ := cover v hv
  have ee : v/y = (i:F)*s + j := by rw [e, mul_div_cancel_right₀ _ hy]
  by_cases hp : 0 < j
  · apply Rod.mem
    exact ⟨Or.inl (by rwa [div_mul_cancel₀ _ hy]), i, j.toNat, by omega,
      by rw [ee, ← Int.cast_natCast,Int.toNat_of_nonneg hp.le]⟩
  · apply Rod.unsigned
    apply Rod.mem
    refine ⟨Or.inr (by rwa [neg_mul,neg_neg,div_mul_cancel₀ _ hy]),-i,(-j).toNat,
      by omega,?_⟩
    rw [ee,← Int.cast_natCast,Int.toNat_of_nonneg (by omega : 0 ≤ -j)]
    push_cast
    ring

theorem old_of_fan (hy : y ≠ 0) (hyS : Either S y)
    (v : F) (hv : v ∈ Fan S s y) : Rod S v := by
  have h := (Either.rod hv.1).div hyS.rod
  rwa [mul_div_cancel_right₀ _ hy] at h

theorem normalized_fan (s : F) (hy : y ≠ 0) (hs : s = -x / y)
    (h₁ : (1:F) ∈ S) (cover : Covered S s y)
    {A : R₂} (g : Gen (insert x S) A) : Gen (insert s (Fan S s y)) A := by
  have step : ∀ v ∈ S, Rod (insert s (Fan S s y)) (v/y) := by
    intro v hv
    obtain ⟨h,k⟩ := fan_of_old cover hy v hv
    exact ⟨gen_mono (Set.subset_insert _ _) h,gen_mono (Set.subset_insert _ _) k⟩
  have h := (step 1 h₁).inv
  rw [one_div,inv_inv] at h
  apply change_rods _ g
  intro v hv
  rcases hv with hv | hv
  · rw [hv]
    have e : s * y = -x := by rw [hs,div_mul_cancel₀ _ hy]
    have p := (Rod.mem (Set.mem_insert s (Fan S s y))).mul h
    rw [e] at p
    exact p.unsigned
  · simpa only [div_mul_cancel₀ _ hy] using (step _ hv).mul h

theorem fan_low (hs : s ≠ 0) (he : Value z s 0) (hx : Either S ((1+s)*y)) :
    Low (Fan S s y) s := by
  refine ⟨hs,?_,⟨hx,1,1,by decide,by simp [add_comm]⟩⟩
  rintro v ⟨_,i,j,hj,rfl⟩
  exact (value_form he i j).ne (by positivity)

theorem reg_remove_fan {M : R₂} (hm : Regular M)
    (hz : z ≠ 0) (hy : y ≠ 0) (hs : s = -x / y) (hn : s ≠ 0)
    (he : Value z s 0) (h₁ : (1 : F) ∈ S)
    (cover : Covered S s y) (hyS : Either S y) (hx : Either S ((1+s)*y))
    (hp : ∀ p : ℕ, p.Prime → ∃ i : ℤ, Either S (((i:F)*s+p)*y))
    (g : Gen (insert x S) M) : Gen S M := by
  have hl : Levels (Fan S s y) s := by
    rintro v ⟨_,i,j,hj,rfl⟩
    refine ⟨i,j,hj,rfl,?_⟩
    intro p hpr _
    obtain ⟨k,hk⟩ := hp p hpr
    exact ⟨k*s+p,k,⟨hk,k,p,hpr.pos,rfl⟩,rfl⟩
  obtain ⟨_,ev,d⟩ := hm z hz
  have h := remove_unit (fan_low hn he hx) he hl ev d (normalized_fan s hy hs h₁ cover g)
  exact change_rods (old_of_fan hy hyS) h

theorem term_expansion (h : a*d-b*c=1) (hs : s = -term a b / term c d)
    (hy : term c d ≠ 0) (r w : ℤ) :
    term r w = ((↑(c*w-d*r):F)*s+↑(a*w-b*r))*term c d := by
  have e : (a:F)*d-b*c=1 := by exact_mod_cast h
  rw [add_mul,mul_assoc,hs,div_mul_cancel₀ _ hy]
  unfold term
  push_cast
  linear_combination -(r*t+w) * e

theorem remove_primitive {M : R₂} (hm : Regular M)
    (ha : 1 < a) (hab : IsCoprime a b)
    (prev : ∀ r w : ℤ, r.natAbs < a.natAbs → IsCoprime r w → Either S (term r w))
    (old : ∀ v ∈ S, ∃ r w : ℤ, v = term r w ∧ a*w-b*r ≠ 0)
    (h₁ : (1:F) ∈ S)
    (g : Gen (insert (term a b) S) M) : Gen S M := by
  obtain ⟨c,d,hc,hca,h⟩ := minor_one ha hab
  have hb : b ≠ 0 := by
    intro e
    rw [e,zero_mul,sub_zero] at h
    have hu : IsUnit a := isUnit_iff_dvd_one.mpr ⟨d,h.symm⟩
    rcases Int.isUnit_iff.mp hu with hh|hh <;> omega
  have hqa : (a:ℚ) ≠ 0 := by norm_cast; omega
  have hqb : (b:ℚ) ≠ 0 := by exact_mod_cast hb
  let z := -(b:ℚ)/a
  have hz : z ≠ 0 := div_ne_zero (neg_ne_zero.mpr hqb) hqa
  have he : (a:ℚ)*d-b*c=1 := by exact_mod_cast h
  have hq : (c:ℚ)*z+d ≠ 0 := by
    dsimp [z]
    intro e
    field_simp at e
    nlinarith
  have hy := (term_value z c d).ne hq
  have hx : term a b ≠ 0 := (term_value 0 a b).ne (by simpa)
  let s := -term a b / term c d
  have hn : s ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx) hy
  have hv : Value z s 0 := by
    have h₀ : (a:ℚ)*z+b=0 := by dsimp [z]; field_simp; ring
    simpa [h₀] using (term_value z a b).neg.div (term_value z c d) hq
  have hyS := prev c d (by omega) ⟨-b,a,by linear_combination h⟩
  have hxS : Either S ((1+s)*term c d) := by
    have h₂ := (prev (a-c) (b-d) (by omega) ⟨b,-a,by linear_combination h⟩).neg
    rw [term_sub] at h₂
    have e : (1+s)*term c d = -(term a b-term c d) := by
      dsimp [s]
      rw [add_mul,div_mul_cancel₀ _ hy]
      ring
    rwa [e]
  apply reg_remove_fan hm hz hy (s:=s) rfl hn hv h₁ _ hyS hxS _ g
  · intro v hvs
    obtain ⟨r,w,rfl,hw⟩ := old v hvs
    exact ⟨c*w-d*r,a*w-b*r,hw,term_expansion h rfl hy r w⟩
  · intro p hp
    obtain ⟨r,w,hr,hw,e⟩ := prime_minor ha hab hp
    have hrw := prev r w hr hw
    have eq := term_expansion (s:=s) h rfl hy r w
    rw [e,Int.cast_natCast] at eq
    exact ⟨c*w-d*r, by rwa [← eq]⟩

end LaurentSteps.Farey
