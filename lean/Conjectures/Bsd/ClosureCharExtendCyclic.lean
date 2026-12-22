import Mathlib

/- Work with the actual cyclic image of the quotient map. A lift of
its generator has one power relation modulo the kernel. Extract a root
for that relation and use conjugacy invariance to multiply the lifts. -/
namespace CharacterLift
variable {H G Q K : Type*} [Group H] [Group G] [Group Q] [IsCyclic Q]
  [Field K] [IsAlgClosed K] {i : H →* G} {q : G →* Q}

lemma representative (q : G →* Q) :
    ∃ g : G, ∀ x : G, ∃ n : ℤ, q x = q g ^ n := by
  obtain ⟨a,ha⟩ := exists_zpow_surjective q.range
  obtain ⟨g,hg⟩ := a.prop
  refine ⟨g,fun x => ?_⟩
  obtain ⟨n,h⟩ := ha (q.rangeRestrict x)
  refine ⟨n,?_⟩
  rw [hg]
  exact (congrArg (fun z : q.range => (z : Q)) h).symm

lemma root (hi : Function.Injective i) (he : i.range = q.ker) (χ : H →* K) (g : G) :
    ∃ c : K, c ≠ 0 ∧ ∀ (y : H) (n : ℤ), i y = g^n → χ y = c^n := by
  let d := orderOf (q g)
  have u : g^d ∈ i.range := by
    rw [he,MonoidHom.mem_ker,map_pow]
    exact pow_orderOf_eq_one _
  obtain ⟨h,eh⟩ := u
  have ex : ∃ c : K, c ≠ 0 ∧ c^d = χ h := by
    by_cases hz : d = 0
    · have eq : h = 1 := hi (by rw [eh,hz,pow_zero,map_one])
      exact ⟨1,one_ne_zero,by simp [eq]⟩
    obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (χ h) (Nat.pos_of_ne_zero hz)
    refine ⟨c,?_,hc⟩
    rintro rfl
    rw [zero_pow hz] at hc
    exact ((Group.isUnit h).map χ).ne_zero hc.symm
  obtain ⟨c,ne,e⟩ := ex
  refine ⟨c,ne,fun y n eq => ?_⟩
  have vy : i y ∈ q.ker := he ▸ (show i y ∈ i.range from ⟨y,rfl⟩)
  have dv : (d:ℤ) ∣ n := orderOf_dvd_iff_zpow_eq_one.mpr (by
    rw [← map_zpow,← eq];exact MonoidHom.mem_ker.mp vy)
  obtain ⟨m,rfl⟩ := dv
  have hh : y = h^m := hi (by rw [eq,zpow_mul,zpow_natCast,map_zpow,eh])
  rw [hh,map_zpow,zpow_mul,zpow_natCast,e]

end CharacterLift

namespace CharacterLift

variable {H G Q K : Type*} [Group H] [Group G] [Group Q] [IsCyclic Q]
  [Field K] [IsAlgClosed K] {i : H →* G} {q : G →* Q}

theorem extend (hi : Function.Injective i) (he : i.range = q.ker) (χ : H →* K)
    (hv : ∀ g : G, ∀ x : H, ∃ y : H, i y = g * i x * g⁻¹ ∧ χ y = χ x) :
    ∃ η : G →* K, ∀ x, η (i x) = χ x := by
  obtain ⟨g,hg⟩ := representative q
  obtain ⟨c,ne,hc⟩ := root hi he χ g
  have decomp (x : G) : ∃ (h : H) (n : ℤ), x = i h * g^n := by
    obtain ⟨n,hn⟩ := hg x
    have mem : x * (g^n)⁻¹ ∈ i.range := by
      rw [he,MonoidHom.mem_ker,map_mul,map_inv,map_zpow,hn,mul_inv_cancel]
    obtain ⟨h,e⟩ := mem
    exact ⟨h,n,by rw [e,inv_mul_cancel_right]⟩
  choose h n e using decomp
  let f := fun x => χ (h x) * c ^ n x
  have well (x : G) (a : H) (z : ℤ) (eq : x = i a * g^z) : f x = χ a * c^z := by
    have w : i ((h x)⁻¹*a) = g^(n x-z) := by
      rw [map_mul,map_inv,zpow_sub]
      have t : i a * g^z = i (h x)*g^n x := eq.symm.trans (e x)
      rw [inv_mul_eq_iff_eq_mul,← mul_assoc,← t,mul_inv_cancel_right]
    have v := hc _ _ w
    rw [map_mul,map_inv,zpow_sub₀ ne,← div_eq_inv_mul] at v
    have nh := ((Group.isUnit (h x)).map χ).ne_zero
    have vc := (div_eq_div_iff nh (zpow_ne_zero _ ne)).mp v
    exact (mul_comm ..).trans vc.symm
  have unit (a) : f (i a) = χ a := by simpa using well (i a) a 0 (by simp)
  have one : f 1 = 1 := by simpa using unit 1
  have prod (x y : G) : f (x*y) = f x * f y := by
    obtain ⟨v,ev,cv⟩ := hv (g^n x) (h y)
    have eq : x*y = i (h x * v) * g^(n x+n y) := by
      conv_lhs => rw [e x,e y]
      rw [map_mul,ev,zpow_add]
      group
    rw [well _ _ _ eq,map_mul,cv,zpow_add₀ ne]
    dsimp [f]
    ring
  exact ⟨⟨⟨f,one⟩,prod⟩,unit⟩

end CharacterLift

theorem Conjectures.Bsd.ClosureCharExtendCyclic : (by classical exact ∀ {H G Q : Type} [Group H] [Group G] [Group Q] [IsCyclic Q] [TopologicalSpace H] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (i : H →* G) (q : G →* Q) (hi : Function.Injective i) (ho : IsOpenMap i) (he : i.range = q.ker) (χ : H →* algebraicClosure ℚ ℂ) (hχ : IsOpen (χ.ker : Set H)) (hv : ∀ g : G, ∀ x : H, ∃ y : H, i y = g * i x * g⁻¹ ∧ χ y = χ x), ∃ η : G →* algebraicClosure ℚ ℂ, IsOpen (η.ker : Set G) ∧ ∀ x : H, η (i x) = χ x) := by
  intro H G Q _ _ _ _ _ _ _ _ i q hi ho he χ hχ hv
  have : IsAlgClosed (algebraicClosure ℚ ℂ) := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨η,h⟩ := CharacterLift.extend hi he χ hv
  refine ⟨η,?_,h⟩
  refine Subgroup.isOpen_mono (H₁:=χ.ker.map i) ?_ (ho _ hχ)
  rintro _ ⟨x,hx,rfl⟩
  rw [MonoidHom.mem_ker,h]
  exact hx
