import Conjectures.Goldbach.DswCubicCartierWideRows.Part04
import Mathlib.Analysis.Complex.ExponentialBounds

section
/- PairedFamily -/
namespace CubicRows
noncomputable section
open Finset Polynomial AdjoinRoot
open scoped Classical
variable {K S ι τ : Type*} [Field K] [Fintype K] [CharP K 3] [CommGroup S] [Fintype S]
  [Fintype ι] [Fintype τ] {I F : K[X]} {c : K} {d : ι → ℕ} {p : τ → ℕ}
  {s ℓ m h y n u v k a r j t w b l e J g β N u₁ : ℕ} {ψ : AddChar K ℂ} {μ : ℝ}

theorem paired_family (U : Upper K S j) (hi : I ≠ 0) (hI : derivative I = 0) (hc : c ≠ 0)
    (R : Finset (K[X] × K[X])) (A C₀ : K[X] × K[X] → K[X]) (T : K[X] → Finset K[X])
    (hr : ∀ z ∈ R, RowData c F m u v y z.1 z.2 (A z) (C₀ z))
    (hei : ∀ E ∈ R.image Prod.fst, IsCoprime E I)
    (ht : ∀ E ∈ R.image Prod.fst, 0 < (T E).card)
    (ht' : ∀ E ∈ R.image Prod.fst, T E ⊆ primes K s)
    (hdP : ∀ i, p i < s) (hdQ : ∀ i, d i < s)
    (hrP : ∑ i, p i = r) (hrQ : ∑ t, d t = ℓ)
    (hcP : ∀ E ∈ R.image Prod.fst, ∏ i, price E I j (p i) ≤ Fintype.card K ^ a)
    (hcQ : ∀ E ∈ R.image Prod.fst, ∏ i, price E I j (d i) ≤ Fintype.card K ^ a)
    (hpi : ∀ E ∈ R.image Prod.fst, ∀ i, PrimeInput U E I (p i))
    (hqi : ∀ E ∈ R.image Prod.fst, ∀ i, PrimeInput U E I (d i))
    (hdist : Function.Injective p) (hsep : ∀ i t, p i ≠ d t)
    (hl : 0 < ℓ) (hlr : ℓ < r) (hm : 2*r+s < h) (hm' : 3*ℓ < h)
    (hk : k+3*ℓ = h+r) (hroom : I.natDegree+h+j = m)
    (ha : 1 ≤ a) (hg : v+100*a ≤ u+(r+ℓ)) (hgap : 3*ℓ+s ≤ h)
    (hmin : ∀ i, t ≤ p i) (hbudget : 4*Fintype.card τ*Fintype.card K^a ≤ Fintype.card K^t)
    (hcost : 1 ≤ (Fintype.card K:ℝ)^a * μ)
    (hbox : ∀ E ∈ R.image Prod.fst, ∀ D ∈ T E, ∀ w,
      μ * (Fintype.card K:ℝ)^(v+k) ≤ boxMass U (E*D) I (v+I.natDegree+k+j) w (smoothUnit E D a))
    (hord : u ≤ v) (hclass : I.natDegree ≤ a) (hsize : Fintype.card S ≤ Fintype.card K ^ (a-I.natDegree))
    (hψ : ψ.IsPrimitive) (hn : m+u+v = n)
    (χ : K[X] × K[X] → K[X] → ℂ) (hχ : ∀ z ∈ R, Wave m (χ z))
    (b₁ : K[X] → K[X] → ℂ) (hb : ∀ X Y, ‖b₁ X Y‖ ≤ 1)
    (hμ' : 0 < μ) (hy : ∀ i, y < d i) (hlm : 3*ℓ+l ≤ m)
    (W : K[X] → ℝ) {η : ℝ} (hη : 0 ≤ η) (hw : ScreenBound y l F W η)
    (hT : ∀ E ∈ R.image Prod.fst, T E = eligible E I s)
    (hs : ∀ E ∈ R.image Prod.fst, enough E I s)
    (hminQ : ∀ i, 6*d i*((Fintype.card ι+1)*Fintype.card K^b) ≤ Fintype.card K^(d i))
    (hN : 6*s*((Fintype.card ι+1)*Fintype.card K^b) ≤ Fintype.card K^s)
    (hprice : ∏ i, 6*p i ≤ Fintype.card K^e)
    (hslots : ∀ i, 6*d i ≤ 2*N+s) (hsN : s ≤ 2*N) (hrN : r = 3*ℓ+N)
    (hdiv : divCap K (2*N) (Fintype.card K^u₁)) (hnN : 4*b+1 ≤ N)
    (hwN : s+2*r+3*w ≤ m+2)
    (heβ : e+2*β ≤ b) (hβ : β ≤ w) (hβ' : ∀ i, β ≤ d i)
    (hgr : 2*(2^Fintype.card ι*(2*(4*b+u₁+2))) ≤ g)
    (hgw : g ≤ w) (hgq : ∀ i, 3*g ≤ d i) (hgm : 3*g+3*ℓ ≤ m)
    (hU : ∀ Z : K[X], Z ≠ 0 → Z.natDegree < 3*(J+1) → Z ∣ I)
    (hJ : J < w) (hj : j = 3*(J+1))
    (hdeg : I.natDegree+3*(J+1) ≤ 2*r+s) (hlen : m ≤ 2*r+s+3*w)
    (hcut : I.natDegree+3*(J+1) < 2^Fintype.card ι*(2*(4*b+u₁+2)))
    (ρ C₁ H B θ ε : ℝ) (hρ : 0 ≤ ρ) (hC : 0 ≤ C₁)
    (hH : 0 ≤ H) (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hε : 0 ≤ ε)
    (hcard : ∀ z ∈ R,
      ((sieveSet m y F (z.2*C₀ z) (z.2*(C c*z.1))).card:ℝ) ≤ (Fintype.card K:ℝ)^m*ρ*C₁)
    (hsieve : ∀ z ∈ R, ∀ t ∈ Ioc J w, ∀ V₀ ⊆ modeSet K m,
      (∀ f ∈ V₀, probe (dualScan w f) 1 (s+2*r) ≤ t) →
      ∀ q : Test K → ℂ, ∑ x ∈ sieveSet m y F (z.2*C₀ z) (z.2*(C c*z.1)),
        ‖synth V₀ (tone ψ) q x‖^2 ≤
        ((Fintype.card K:ℝ)^m*∑ f ∈ V₀, ‖q f‖^2)*(ρ*(2*(t:ℝ)+1)^2*H))
    (hdir : ∀ f : Test K, ((fullLive s w p f).card:ℝ) ≤
      (B*θ^(probe (dualScan w f) 1 (s+2*r)))^2*(primes K s ×ˢ allSlots K p).card)
    (htail : ∑ t ∈ Ioc J w, Real.sqrt (C₁*((2*(t:ℝ)+1)^2*H))*
      ((Real.sqrt (2^(Fintype.card τ+1))*B)*θ^t) ≤ ε)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hpairs : ∀ ξ : IndexPair K → K[X] → ℂ, (∀ z ∈ R, Wave m (ξ z)) →
      (∑ i ∈ primes K s ×ˢ M K r, pairCost R m w c A C₀ I T a p d W ξ i) ≤
        (Fintype.card K:ℝ)^(m+2*v+w-(s+r))*σ^2) :
    (∑ z ∈ R, ‖frozenRow m y c z.1 z.2 (A z) (C₀ z) b₁ (χ z)‖) / (Fintype.card K:ℝ)^n ≤
      (8/μ*((2*Fintype.card ι+2:ℝ)/(Fintype.card K:ℝ)^β+ρ*ε+η))*R.card/(Fintype.card K:ℝ)^(u+v) +
       (2/(Fintype.card K:ℝ)^(88*a) + (8/μ*(Fintype.card K:ℝ)^(m-h))*σ) := by
  obtain ⟨ξ,hξ,hz⟩ := wide_family U hi hI hc R A C₀ T hr hei ht ht' hdP hdQ hrP hrQ hcP hcQ
    hpi hqi hdist hsep hl hlr hm hm' hk hroom ha hg hgap hmin hbudget hcost hbox hord
    hclass hsize hψ hn χ hχ b₁ hb hμ' hy hlm W hη hw hT hs hminQ hN hprice hslots hsN hrN
    hdiv hnN hwN heβ hβ hβ' hgr hgw hgq hgm hU hJ hj hdeg hlen hcut ρ C₁ H B θ ε hρ hC
    hH hB hθ hε hcard hsieve hdir htail
  have hq : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hpair := pair_bound R A C₀ hr I T a p d W ξ hb
    (fun z hz => ht' _ (mem_image_of_mem _ hz)) hrP hwN
  have hmain := pair_scale hq hσ hn (by omega : s+r ≤ m+2*v+w) hpair (hpairs ξ hξ)
  exact hz.trans (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmain
    (by positivity))))
end
end CubicRows
end

section
/- TwinShift -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] {E E' F J B B' A : K[X]} {c : K} {u v : ℕ}

theorem twin_shift (hc : c ≠ 0) (hj : J ∈ M K u) (he : E ∈ M K v)
    (he' : E' ∈ M K v) (hu : u ≤ v) (hf : IsCoprime J F)
    (h : J*B = C c*E*A+F) (h' : J*B' = C c*E'*A+F) :
    ∃ t ∈ V K (v-u), E+J*t = E' ∧ B+C c*A*t = B' := by
  obtain ⟨hm,hd⟩ := memM.mp hj
  have ha : IsCoprime J A := by
    have hh := hf.add_mul_right_right (-B)
    have hh' : F + -B*J = A*(-(C c*E)) := by rw [show F = J*B-C c*E*A by rw [h];ring];ring
    rw [hh'] at hh
    exact hh.of_mul_right_left
  have hz := ((isCoprime_mul_unit_left_left (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)) A J).mpr
    ha.symm).symm
  have eq : J*(B'-B) = C c*A*(E'-E) := by rw [mul_sub,h',h];ring
  have hdiv : J ∣ E'-E := hz.dvd_of_dvd_mul_left ⟨B'-B,eq.symm⟩
  have hs : E' ∈ targets J E (v-u) := by
    refine (targets_iff hm.ne_zero).mpr ⟨hdiv,?_⟩
    rw [hd,Nat.add_sub_of_le hu]
    obtain ⟨e,he₁,rfl⟩ := mem_image.mp he
    obtain ⟨f,hf₁,rfl⟩ := mem_image.mp he'
    rw [add_sub_add_left_eq_sub]
    exact (degree_sub_le _ _).trans_lt (max_lt (V_small hf₁) (V_small he₁))
  obtain ⟨t,ht,ht'⟩ := mem_image.mp hs
  refine ⟨t,ht,ht',?_⟩
  change E+J*t = E' at ht'
  apply mul_left_cancel₀ hm.ne_zero
  rw [mul_add,h,h',←ht']
  ring
end
end CubicRows
end

section
/- TwinClass -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] {F : K[X]} {c : K} {m u v y : ℕ}
  {R : Finset (IndexPair K)} {A C₀ : IndexPair K → K[X]}

def near (R : Finset (IndexPair K)) (m : ℕ) (A : IndexPair K → K[X]) (z : Point K) :=
  (R ×ˢ V K m).filter fun z' => pointKey A z = pointKey A z'

def mark (c : K) (C₀ : IndexPair K → K[X]) (i : IndexPair K) (z : Point K) :=
  critical c (C₀ z.1) z.1.1 i.1 i.2 z.2

def partner (c : K) (A C₀ : IndexPair K → K[X]) (i : IndexPair K) (z : Point K) :=
  second z.1.1 z.1.2 i.1 (C₀ z.1+C c*z.1.1*z.2) (C c*(A z.1+z.1.2*z.2)) i.2

theorem twin_class (hc : c ≠ 0) (hu : u ≤ v)
    (hr : ∀ r ∈ R, RowData c F m u v y r.1 r.2 (A r) (C₀ r))
    {z : Point K} (hz : z ∈ R ×ˢ V K m) :
    ∃ f : Point K → K[X], Set.InjOn f ↑(near R m A z) ∧
      ∀ b ∈ near R m A z, f b ∈ V K (v-u) ∧ z.1.1+z.1.2*f b = b.1.1 ∧
      ∀ i, partner c A C₀ i z (f b) = mark c C₀ i b := by
  have h := hr _ (mem_product.mp hz).1
  have hj := (memM.mp h.second).1.ne_zero
  have aux : ∀ b ∈ near R m A z, ∃ t ∈ V K (v-u), z.1.1+z.1.2*t = b.1.1 ∧
      ∀ i, partner c A C₀ i z t = mark c C₀ i b := by
    intro b hb
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hb
    have h' := hr _ (mem_product.mp h₁).1
    obtain ⟨ha,hj'⟩ := Prod.mk.inj h₂
    have eq := value_eq h'.solve b.2
    rw [←ha,←hj'] at eq
    obtain ⟨t,ht,he,hb'⟩ := twin_shift hc h.second h.first h'.first hu
      h.unit.of_mul_left_right (value_eq h.solve z.2) eq
    exact ⟨t,ht,he,fun i => by unfold partner second mark critical;rw [he,hb']⟩
  choose! f hf hg using aux
  refine ⟨f,?_,fun b hb => ⟨hf b hb,hg b hb⟩⟩
  intro b hb t ht he
  have hb' := (mem_filter.mp hb).2
  have ht' := (mem_filter.mp ht).2
  have hbt := Prod.mk.inj (hb'.symm.trans ht')
  have er : b.1 = t.1 := Prod.ext (by rw [←(hg b hb).1,←(hg t ht).1,he]) hbt.2
  have eq := hbt.1
  change A b.1+b.1.2*b.2 = A t.1+t.1.2*t.2 at eq
  rw [←er] at eq
  exact Prod.ext er (mul_left_cancel₀ (by rw [←(Prod.mk.inj hb').2];exact hj) (add_left_cancel eq))
end
end CubicRows
end

section
/- TwinCount -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] {F Q : K[X]} {c : K} {m u v y a : ℕ}
  {R : Finset (IndexPair K)} {A C₀ : IndexPair K → K[X]}

def hits (R : Finset (IndexPair K)) (m : ℕ) (A C₀ : IndexPair K → K[X]) (c : K)
    (i : IndexPair K) (z : Point K) (L : K[X]) :=
  (near R m A z).filter fun b => L ∣ mark c C₀ i b

theorem near_card (hc : c ≠ 0) (hu : u ≤ v)
    (hr : ∀ r ∈ R, RowData c F m u v y r.1 r.2 (A r) (C₀ r))
    {z : Point K} (hz : z ∈ R ×ˢ V K m) :
    (near R m A z).card ≤ Fintype.card K ^ (v-u) := by
  obtain ⟨f,hf,ht⟩ := twin_class hc hu hr hz
  rw [←V_card]
  exact card_le_card_of_injOn f (fun b hb => (ht b hb).1) hf

theorem hit_bound (hc : c ≠ 0) (hu : u ≤ v)
    (hr : ∀ r ∈ R, RowData c F m u v y r.1 r.2 (A r) (C₀ r))
    {i : IndexPair K} {z : Point K} (hz : z ∈ R ×ˢ V K m)
    (hp : protectedRow c (C₀ z.1) (A z.1) z.1.1 z.1.2 i.1 i.2 Q (v-u) a z.2) :
    ∃ L : K[X], L ∣ mark c C₀ i z ∧ IsCoprime (derivative (mark c C₀ i z)) L ∧
      L.Monic ∧ 2*L.natDegree < v-u ∧ 2*Q.natDegree+100*a ≤ L.natDegree ∧
      (hits R m A C₀ c i z L).card * Fintype.card K ^ (2*Q.natDegree+100*a) ≤
        Fintype.card K ^ (v-u) := by
  obtain ⟨f,hf,ht⟩ := twin_class hc hu hr hz
  obtain ⟨L,hl,hd,hm,hs,hl',hb⟩ := hp
  refine ⟨L,hl,hd,hm,hs,hl',?_⟩
  have hh := hb 0 (fun _ => Fintype.card K ^ (2*Q.natDegree)) (fun _ => le_rfl)
  simp only [zero_add,←sum_filter,sum_const,smul_eq_mul] at hh
  have hlc : (hits R m A C₀ c i z L).card ≤
      ((V K (v-u)).filter fun t => L ∣ partner c A C₀ i z t).card := by
    refine card_le_card_of_injOn f ?_ (hf.mono (filter_subset _ _))
    intro b h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(ht b h₁).1,by rw [(ht b h₁).2.2];exact h₂⟩
  rw [pow_add,←mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlc)).trans hh
end
end CubicRows
end

section
/- CrossFlat -/
namespace CubicRows
noncomputable section
open Polynomial AdjoinRoot
variable {K : Type*} [Field K] [CharP K 3] {E J A B D P F Q t : K[X]}

theorem flat_exists (h : Q.Monic) (hq : 0 < Q.natDegree)
    (hb : IsCoprime B Q) (hy : Q^3 ∣ wr B A) :
    ∃ x : Flat h, mk (Q^3) A = mk (Q^3) B * x.val := by
  let x := (unit_mk hb).unit.mulLeft.symm (mk (Q^3) A)
  have hh : mk (Q^3) A = mk (Q^3) B * x :=
    ((unit_mk hb).unit.mulLeft.apply_symm_apply _).symm
  have hd : Q^3 ∣ A-B*rep (h.pow 3) x := by
    rw [←mk_eq_mk,map_mul,mk_leftInverse (h.pow 3),hh]
  exact ⟨⟨x,(flat_test h hq x).mp ((wr_flat hb _ _ hd).mp hy)⟩,hh⟩

omit [CharP K 3] in
theorem cross_unique (hr : J*B = E*A+F) (hc : IsCoprime (D*P*F) Q)
    {x y : K[X]} {z : AdjoinRoot (Q^3)}
    (hx : mk (Q^3) ((B+A*x)*P) = mk (Q^3) ((E+J*x)*D) * z)
    (hy : mk (Q^3) ((B+A*y)*P) = mk (Q^3) ((E+J*y)*D) * z) :
    mk (Q^3) x = mk (Q^3) y := by
  have eq : (B+A*y)*P*((E+J*x)*D) - (B+A*x)*P*((E+J*y)*D) = D*P*F*(x-y) := by
    rw [show F = J*B-E*A by rw [hr];ring]
    ring
  apply mk_eq_mk.mpr
  apply (hc.symm.pow_left (m := 3)).dvd_of_dvd_mul_left
  rw [←eq,←mk_eq_zero,map_sub,map_mul,hy,map_mul _ ((B+A*x)*P),hx]
  ring
end
end CubicRows
end

section
/- CrossCount -/
namespace CubicRows
noncomputable section
open Polynomial AdjoinRoot Finset
open scoped Classical
variable {K : Type*} [Field K] [CharP K 3] {E J A B D P F Q : K[X]} {m : ℕ}

theorem cross_count [Finite K] (hr : J*B = E*A+F) (hc : IsCoprime (D*P*F) Q)
    (h : Q.Monic) (hq : 0 < Q.natDegree) (hm : 3*Q.natDegree < m) :
    Nat.card {x : degreeLT K m // IsCoprime ((E+J*x.val)*D) Q ∧
      Q^3 ∣ second E J D B A P x.val} ≤ Nat.card K ^ (m-2*Q.natDegree) := by
  let S := {x : degreeLT K m // IsCoprime ((E+J*x.val)*D) Q ∧ Q^3 ∣ second E J D B A P x.val}
  let T := Flat h × degreeLT K (m-(Q^3).natDegree)
  have hh : (Q^3).natDegree < m := by rw [natDegree_pow];omega
  have aux (x : S) : ∃ z : Flat h,
      mk (Q^3) ((B+A*x.val.val)*P) = mk (Q^3) ((E+J*x.val.val)*D) * z.val :=
    flat_exists h hq x.property.1 x.property.2
  choose z hz using aux
  let f : S → T := fun x => (z x,(parts (h.pow 3) hh x.val).2)
  have hi : Function.Injective f := by
    intro x y he
    have heq : z x = z y := congrArg Prod.fst he
    have hx := hz x
    rw [heq] at hx
    apply Subtype.ext
    apply parts_inj (h.pow 3) hh
    exact Prod.ext (cross_unique hr hc hx (hz y)) (congrArg (fun w : T => w.2) he)
  let : Finite (AdjoinRoot Q) := Finite.of_equiv _ (powerBasisAux' h).equivFun.symm.toEquiv
  let : Finite (Flat h) := Finite.of_equiv _ (flatEquiv h hq)
  let : Finite (degreeLT K (m-(Q^3).natDegree)) :=
    Finite.of_equiv _ (degreeLTEquiv K _).symm.toEquiv
  refine (Nat.card_le_card_of_injective f hi).trans_eq ?_
  unfold T
  rw [Nat.card_prod,card_flat h hq,card_V,←pow_add,natDegree_pow]
  congr 1
  omega

theorem cross_card [Fintype K] (hr : J*B = E*A+F) (hc : IsCoprime (D*P*F) Q)
    (h : Q.Monic) (hq : 0 < Q.natDegree) (hm : 3*Q.natDegree < m) :
    ((V K m).filter fun x => IsCoprime ((E+J*x)*D) Q ∧
      Q^3 ∣ second E J D B A P x).card ≤ Fintype.card K ^ (m-2*Q.natDegree) := by
  let : Fintype (degreeLT K m) := Fintype.ofEquiv _ (degreeLTEquiv K m).symm.toEquiv
  let p := fun x : K[X] => IsCoprime ((E+J*x)*D) Q ∧ Q^3 ∣ second E J D B A P x
  have hh := cross_count hr hc h hq hm
  have he : ((V K m).filter p).card = (univ.filter fun x : degreeLT K m => p x.val).card := by
    simpa only [←sum_filter,sum_const,smul_eq_mul,mul_one] using
      V_sum (m := m) (fun x => if p x then (1:ℕ) else 0)
  change ((V K m).filter p).card ≤ _
  rw [he,←Fintype.card_subtype,←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card]
  exact hh
end
end CubicRows
end

section
/- CrossWindow -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 3] {F Q : K[X]} {c : K} {m u v y a : ℕ}
  {R : Finset (IndexPair K)} {A C₀ : IndexPair K → K[X]}

theorem cross_window (hc : c ≠ 0) (hu : u ≤ v)
    (hr : ∀ r ∈ R, RowData c F m u v y r.1 r.2 (A r) (C₀ r))
    {i : IndexPair K} {z : Point K} (hz : z ∈ R ×ˢ V K m)
    (hcop : IsCoprime (i.1*i.2*F) Q) (h : Q.Monic) (hq : 0 < Q.natDegree)
    (hm : 3*Q.natDegree < v-u) :
    ((near R m A z).filter fun b => IsCoprime (b.1.1*i.1) Q ∧ Q^3 ∣ mark c C₀ i b).card ≤
      Fintype.card K ^ (v-u-2*Q.natDegree) := by
  obtain ⟨f,hf,ht⟩ := twin_class hc hu hr hz
  have eq := value_eq (hr _ (mem_product.mp hz).1).solve z.2
  rw [show C c*z.1.1*(A z.1+z.1.2*z.2) = z.1.1*(C c*(A z.1+z.1.2*z.2)) by ring] at eq
  refine le_trans ?_ (cross_card eq hcop h hq hm)
  refine card_le_card_of_injOn f ?_ (hf.mono (filter_subset _ _))
  intro b hb
  obtain ⟨hb',ha,hb''⟩ := mem_filter.mp hb
  obtain ⟨h₁,h₂,h₃⟩ := ht b hb'
  refine mem_filter.mpr ⟨h₁,by rw [h₂];exact ha,?_⟩
  change Q^3 ∣ partner c A C₀ i z (f b)
  rwa [h₃]

theorem cross_mass (hc : c ≠ 0) (hu : u ≤ v)
    (hr : ∀ r ∈ R, RowData c F m u v y r.1 r.2 (A r) (C₀ r))
    {i : IndexPair K} {z : Point K} (hz : z ∈ R ×ˢ V K m)
    (hcop : IsCoprime (i.1*i.2*F) Q) (h : Q.Monic) (hq : 0 < Q.natDegree)
    (hm : 3*Q.natDegree < v-u) (a : ℕ) :
    (∑ b ∈ near R m A z, if IsCoprime (b.1.1*i.1) Q then
      sample c (C₀ b.1) b.1.1 i.1 Q i.2 a b.2 else 0) ≤ Fintype.card K ^ (v-u) := by
  let p := fun b : Point K => IsCoprime (b.1.1*i.1) Q ∧ Q^3 ∣ mark c C₀ i b
  refine le_trans (b := ∑ b ∈ near R m A z, if p b then Fintype.card K ^ (2*Q.natDegree) else 0) ?_ ?_
  · refine sum_le_sum fun b _ => ?_
    simp only [sample,weight,p,mark,Nat.card_eq_fintype_card]
    split
    · next hb =>
      simp only [hb,true_and];split <;> first | exact le_rfl | exact Nat.zero_le _
    · exact Nat.zero_le _
  rw [←sum_filter,sum_const,smul_eq_mul]
  refine (Nat.mul_le_mul_right _ (cross_window hc hu hr hz hcop h hq hm)).trans_eq ?_
  rw [←pow_add,Nat.sub_add_cancel (by omega)]
end
end CubicRows
end

section
/- SlotDiscard -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K ι : Type*} [Field K] [Fintype K] [Fintype ι] {F E I : K[X]} {d : ι → ℕ}

theorem bad_primes (hf : F ≠ 0) {s : ℕ} (hs : 0 < s) :
    ((primes K s).filter fun P => ¬ IsCoprime P F).card ≤ F.natDegree := by
  have h := prune hf one_ne_zero s
  rw [mul_one,eligible,mul_one] at h
  have h' := card_filter_add_card_filter_not (s := primes K s) (fun P => IsCoprime P F)
  rw [←h',mul_add] at h
  exact (Nat.le_mul_of_pos_left _ hs).trans (by omega)

theorem slot_discard (hf : F ≠ 0) (i : ι) (hi : 0 < d i) :
    ((draws E I d).filter fun v => ¬ IsCoprime (v i) F).card * (eligible E I (d i)).card ≤
      F.natDegree * (draws E I d).card := by
  let U := fun t => eligible E I (d t)
  let S := (primes K (d i)).filter fun P => ¬ IsCoprime P F
  let B := fun P => (draws E I d).filter fun v => v i = P
  have hb (P) : (B P).card * (U i).card ≤ (draws E I d).card :=
    overwrite_bound U i (B P) (filter_subset _ _)
      (fun _ hx _ hy _ => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have h : ((draws E I d).filter fun v => ¬ IsCoprime (v i) F) ⊆ S.biUnion B := by
    intro v hv
    obtain ⟨hv,hn⟩ := mem_filter.mp hv
    exact mem_biUnion.mpr ⟨v i,mem_filter.mpr ⟨(mem_filter.mp (Fintype.mem_piFinset.mp hv i)).1,hn⟩,
      mem_filter.mpr ⟨hv,rfl⟩⟩
  refine (Nat.mul_le_mul_right _ ((card_le_card h).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum (s := S) (fun P _ => hb P)).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (bad_primes hf hi)

theorem discard_count (hf : F ≠ 0) {N : ℕ} (hd : ∀ i, 0 < d i)
    (h : ∀ i, (F.natDegree+1)*N ≤ (eligible E I (d i)).card) :
    ((draws E I d).filter fun v => ¬ IsCoprime F (∏ i, v i)).card * N ≤
      Fintype.card ι * (draws E I d).card := by
  let B := fun i => (draws E I d).filter fun v => ¬ IsCoprime (v i) F
  have hb (i) : (B i).card*N ≤ (draws E I d).card := by
    apply (Nat.mul_le_mul_left_iff (Nat.succ_pos F.natDegree)).mp
    rw [mul_left_comm]
    exact ((Nat.mul_le_mul_left _ (h i)).trans (slot_discard hf i (hd i))).trans
      (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hs : ((draws E I d).filter fun v => ¬ IsCoprime F (∏ i, v i)) ⊆ univ.biUnion B := by
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    by_contra hn
    exact hv' (IsCoprime.prod_right fun i _ => IsCoprime.symm (by
      by_contra he
      exact hn (mem_biUnion.mpr ⟨i,mem_univ i,mem_filter.mpr ⟨hv,he⟩⟩)))
  refine (Nat.mul_le_mul_right _ ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  simpa only [sum_const,smul_eq_mul,card_univ] using sum_le_sum (s := univ) (fun i _ => hb i)
end
end CubicRows
end

section
/- DiscardMass -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K ι : Type*} [Field K] [Fintype K] [CharP K 3] [Fintype ι]
  {F E I C₀ D P Q : K[X]} {d : ι → ℕ} {m ℓ : ℕ} {c : K}

theorem sample_mass (hc : c ≠ 0) (hq : Q.Monic) (hl : 0 < Q.natDegree)
    (hm : 3*Q.natDegree < m) (hu : IsCoprime (E*D*P) Q) (C₀ : K[X]) (a : ℕ) :
    ∑ x ∈ V K m, sample c C₀ E D Q P a x ≤ Fintype.card K ^ m := by
  let : Fintype (degreeLT K m) := Fintype.ofEquiv _ (degreeLTEquiv K m).symm.toEquiv
  refine le_trans (b := ∑ x ∈ V K m, weight c C₀ E D P Q x) ?_ ?_
  · exact sum_le_sum fun x _ => by unfold sample;split <;> first | exact le_rfl | exact Nat.zero_le _
  rw [V_sum,weight_sum hq hl hm hu.of_mul_left_left.of_mul_left_left
    hu.of_mul_left_left.of_mul_left_right hu.of_mul_left_right hc,Nat.card_eq_fintype_card]

theorem discard_mass (hf : F ≠ 0) {N : ℕ} (hd : ∀ i, 0 < d i)
    (h : ∀ i, (F.natDegree+1)*N ≤ (eligible E I (d i)).card)
    (hc : c ≠ 0) (hD : D.Monic) (hD' : Irreducible D) (hd' : ∀ i, d i < D.natDegree)
    (hℓ : ∑ i, d i = ℓ) (hl : 0 < ℓ) (hm : 3*ℓ < m)
    {τ : Type*} [Fintype τ] {p : τ → ℕ} (hsep : ∀ i t, p i ≠ d t)
    (hp : P ∈ products E I p) (C₀ : K[X]) (a : ℕ) :
    (∑ v ∈ draws E I d, ∑ x ∈ V K m, if ¬IsCoprime F (∏ i, v i) then
      sample c C₀ E D (∏ i, v i) P a x else 0) * N ≤
        Fintype.card ι * (draws E I d).card * Fintype.card K ^ m := by
  let S := (draws E I d).filter fun v => ¬IsCoprime F (∏ i, v i)
  have he (v : ι → K[X]) :
      (∑ x ∈ V K m, if ¬IsCoprime F (∏ i, v i) then sample c C₀ E D (∏ i, v i) P a x else 0) =
      if ¬IsCoprime F (∏ i, v i) then ∑ x ∈ V K m, sample c C₀ E D (∏ i, v i) P a x else 0 := by
    by_cases hs : IsCoprime F (∏ i, v i) <;> simp [hs]
  simp_rw [he]
  rw [←sum_filter]
  refine le_trans (b := (∑ _v ∈ S, Fintype.card K ^ m) * N) (Nat.mul_le_mul_right N (sum_le_sum ?_)) ?_
  swap
  · rw [sum_const,smul_eq_mul,mul_right_comm]
    exact Nat.mul_le_mul_right _ (discard_count hf hd h)
  intro v hv
  have hv' := (mem_filter.mp hv).1
  obtain ⟨hq,hdeg,_⟩ := draw_spec hD hD' hd' hv'
  have := hdeg.trans hℓ
  exact sample_mass hc hq (by omega) (by omega) (products_coprime hsep hD hD' hd' hv' hp) C₀ a
end
end CubicRows
end

section
/- LargeDivisors -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 3] {Q F M₀ Y Z H : K[X]}
  {N Δ a r t m : ℕ}

def fewSmall (Y : K[X]) (t a : ℕ) : Prop :=
  ∀ S : Finset K[X], (∀ p ∈ S, p.Monic ∧ Irreducible p ∧ p ∣ Y ∧ p.natDegree ≤ t) →
    (∑ p ∈ S, p.natDegree) ≤ a

theorem large_divisors (hc : Slots m Δ a r)
    (hs : 3*(Δ-r+100*a)+13000*a ≤ r) (hq : Q.Monic) (hl : Q.natDegree = Δ-r+100*a)
    (hf : F ≠ 0) (hn : F.natDegree ≤ N) (hm : M₀ ≠ 0) (hd : M₀.natDegree ≤ a)
    (heq : Z = Q^3*Y) (hy : Regular Y (100*a) a) (hsm : fewSmall Y t a)
    (hH : IsCoprime H Y) (ht : N+Δ+r ≤ Z.natDegree + a) :
    ∃ T : Finset K[X], (∀ p ∈ T, p.Monic ∧ Irreducible p ∧ t < p.natDegree ∧
      p.natDegree ≤ 100*a ∧ ¬ p ∣ M₀) ∧
      (∏ p ∈ T, p) ∣ Z ∧ IsCoprime (derivative Z) (∏ p ∈ T, p) ∧
      IsCoprime (H*F) (∏ p ∈ T, p) ∧
      2*(Δ-r+100*a)+100*a ≤ ∑ p ∈ T, p.natDegree := by
  obtain ⟨S,hS,hSY,hdY,hdeg⟩ := simple_factors hy
  have hb := hsm (S.filter (fun p => p.natDegree ≤ t)) (fun p hp =>
    ⟨(hS p (mem_filter.mp hp).1).1,(hS p (mem_filter.mp hp).1).2.1,
     (dvd_prod_of_mem id (mem_filter.mp hp).1).trans hSY,(mem_filter.mp hp).2⟩)
  rw [←sum_filter_add_sum_filter_not S (fun p => p.natDegree ≤ t) natDegree] at hdeg
  obtain ⟨T,hts,hu,hu'⟩ := avoid (S.filter (fun p => ¬p.natDegree ≤ t))
    (fun p hp => ⟨(hS p (mem_filter.mp hp).1).1,(hS p (mem_filter.mp hp).1).2.1⟩)
    (mul_ne_zero (mul_ne_zero hq.ne_zero hf) hm)
  have hts' : T ⊆ S := hts.trans (filter_subset _ _)
  have hdiv := prod_dvd_prod_of_subset T S id hts'
  have hty := hdiv.trans hSY
  rw [heq,natDegree_mul (pow_ne_zero 3 hq.ne_zero) hy.nz,natDegree_pow] at ht
  rw [natDegree_mul (mul_ne_zero hq.ne_zero hf) hm,natDegree_mul hq.ne_zero hf] at hu'
  refine ⟨T,?_,heq.symm ▸ dvd_mul_of_dvd_right hty _,?_,
    (hH.of_isCoprime_of_dvd_right hty).mul_left hu.of_mul_left_left.of_mul_left_right,?_⟩
  · intro p hp
    obtain ⟨h₁,h₂,h₃⟩ := hS p (hts' hp)
    have hm' := hu.of_mul_left_right.of_isCoprime_of_dvd_right (dvd_prod_of_mem id hp)
    exact ⟨h₁,h₂,lt_of_not_ge (mem_filter.mp (hts hp)).2,h₃,h₂.coprime_iff_not_dvd.mp hm'.symm⟩
  · rw [heq,derivative_mul,deriv_cube,zero_mul,zero_add]
    exact (hu.of_mul_left_left.of_mul_left_left.pow_left).mul_left
      (hdY.of_isCoprime_of_dvd_right hdiv)
  have := hc.cap
  omega
end
end CubicRows
end

section
/- EscapePrime -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K] {Z Z' M₀ : K[X]} {t a : ℕ}

def escape (Z Z' M₀ : K[X]) (t : ℕ) : Prop :=
  ∃ p : K[X], p.Monic ∧ Irreducible p ∧ t < p.natDegree ∧
    p ∣ Z ∧ ¬p^2 ∣ Z ∧ ¬p ∣ M₀ ∧ ¬p ∣ Z'

theorem escape_prime {S : Finset K[X]}
    (hs : ∀ p ∈ S, p.Monic ∧ Irreducible p ∧ t < p.natDegree ∧
      p.natDegree ≤ 100*a ∧ ¬ p ∣ M₀)
    (hd : (∏ p ∈ S, p) ∣ Z) (hu : IsCoprime (derivative Z) (∏ p ∈ S, p))
    (hn : ¬(∏ p ∈ S, p) ∣ Z') : escape Z Z' M₀ t := by
  by_contra he
  apply hn
  refine Finset.prod_dvd_of_coprime (s := id) ?_ ?_
  · intro p hp q hq hpq
    obtain ⟨h₁,h₂,_⟩ := hs p hp
    obtain ⟨h₃,h₄,_⟩ := hs q hq
    exact h₂.coprime_iff_not_dvd.mpr fun h => hpq
      (eq_of_monic_of_associated h₁ h₃ (h₂.associated_of_dvd h₄ h))
  intro p hp
  by_contra hn'
  obtain ⟨hm,hi,ht,_,hdm⟩ := hs p hp
  have hdiv : p ∣ ∏ p ∈ S, p := dvd_prod_of_mem id hp
  apply he
  refine ⟨p,hm,hi,ht,hdiv.trans hd,?_,hdm,hn'⟩
  intro h
  apply hi.coprime_iff_not_dvd.mp (hu.of_isCoprime_of_dvd_right hdiv).symm
  obtain ⟨U,hU⟩ := h
  rw [hU,pow_two,derivative_mul,derivative_mul]
  exact ⟨derivative p*U+derivative p*U+p*derivative U,by ring⟩
end
end CubicRows
end

section
/- EscapeCount -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 3] {Q F M₀ Y Z B E J D P A : K[X]}
  {N Δ a r t m : ℕ}

theorem escape_count (ha : 1 ≤ a) (hc : Slots m Δ a r)
    (hs : 3*(Δ-r+100*a)+13000*a ≤ r) (hq : Q.Monic) (hl : Q.natDegree = Δ-r+100*a)
    (hf : F ≠ 0) (hn : F.natDegree ≤ N) (hm : M₀ ≠ 0) (hd : M₀.natDegree ≤ a)
    (heq : Z = Q^3*Y) (hy : Regular Y (100*a) a) (hsm : fewSmall Y t a)
    (hH : IsCoprime (D*P) Y) (ht : N+Δ+r ≤ Z.natDegree + a)
    (hr : J*B = E*A+F) :
    ((V K Δ).filter fun x => ¬escape Z (second E J D B A P x) M₀ t).card *
      Fintype.card K ^ (2*Q.natDegree+100*a) ≤ Fintype.card K ^ Δ := by
  obtain ⟨T,hT,hdv,hder,hu,hsize⟩ := large_divisors hc hs hq hl hf hn hm hd heq hy hsm hH ht
  have hder' : IsCoprime (derivative (∏ p ∈ T, p)) (∏ p ∈ T, p) := by
    obtain ⟨R,hr⟩ := hdv
    rw [hr,derivative_mul] at hder
    exact hder.of_add_mul_left_left.of_mul_left_left
  obtain ⟨L,hl',_,_,_,hW⟩ := packed_hit hr ha hc hs T
    (fun p hp => ⟨(hT p hp).1,(hT p hp).2.2.2.1⟩) (dvd_refl _) hu hder' hsize
  have hh := hW 0 (fun _ => Fintype.card K ^ (2*(Δ-r+100*a))) (fun _ => le_rfl)
  simp only [zero_add,←sum_filter,sum_const,smul_eq_mul] at hh
  have hc' : ((V K Δ).filter fun x => ¬escape Z (second E J D B A P x) M₀ t) ⊆
      (V K Δ).filter fun x => L ∣ second E J D B A P x := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx,hl'.trans ?_⟩
    exact by_contra fun he => hx' (escape_prime hT hdv hder he)
  rw [hl,pow_add,←mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_le_card hc'))).trans hh
end
end CubicRows
end

section
/- PairEscape -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 3] {Q F Y : K[X]}
  {N a r t m u v y : ℕ} {c : K} {R : Finset (IndexPair K)} {A C₀ : IndexPair K → K[X]}

def clear (Z Z' : K[X]) (t a : ℕ) : Prop :=
  ∀ M₀ : K[X], M₀ ≠ 0 → M₀.natDegree ≤ a → escape Z Z' M₀ t

theorem pair_escape (hc : c ≠ 0) (hu : u ≤ v)
    (hr : ∀ r ∈ R, RowData c F m u v y r.1 r.2 (A r) (C₀ r))
    {i : IndexPair K} {z : Point K} (hz : z ∈ R ×ˢ V K m)
    (ha : 1 ≤ a) (hslot : Slots m (v-u) a r)
    (hs : 3*(v-u-r+100*a)+13000*a ≤ r) (hq : Q.Monic) (hl : Q.natDegree = v-u-r+100*a)
    (hf : F ≠ 0) (hn : F.natDegree ≤ N)
    (heq : mark c C₀ i z = Q^3*Y) (hy : Regular Y (100*a) a) (hsm : fewSmall Y t a)
    (hH : IsCoprime (i.1*i.2) Y) (ht : N+(v-u)+r ≤ (mark c C₀ i z).natDegree + a) :
    ((near R m A z).filter fun b => ¬clear (mark c C₀ i z) (mark c C₀ i b) t a).card *
      Fintype.card K ^ (2*Q.natDegree+98*a) ≤ Fintype.card K ^ (v-u) := by
  obtain ⟨f,hf',ht'⟩ := twin_class hc hu hr hz
  have eq := value_eq (hr _ (mem_product.mp hz).1).solve z.2
  rw [show C c*z.1.1*(A z.1+z.1.2*z.2) = z.1.1*(C c*(A z.1+z.1.2*z.2)) by ring] at eq
  let U := (V K (a+1)).erase 0
  let S := fun L => (near R m A z).filter fun b => ¬escape (mark c C₀ i z) (mark c C₀ i b) L t
  have hb (L) (hL : L ∈ U) : (S L).card * Fintype.card K ^ (2*Q.natDegree+100*a) ≤
      Fintype.card K ^ (v-u) := by
    obtain ⟨hne,hL'⟩ := mem_erase.mp hL
    have hd := (natDegree_lt_iff_degree_lt hne).mpr (V_small hL')
    have h := escape_count ha hslot hs hq hl hf hn hne (Nat.le_of_lt_succ hd) heq hy hsm hH ht eq
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card_of_injOn f ?_
      (hf'.mono (filter_subset _ _)))) h
    intro b h
    obtain ⟨hb,hb'⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨(ht' b hb).1,?_⟩
    change ¬escape (mark c C₀ i z) (partner c A C₀ i z (f b)) L t
    rwa [(ht' b hb).2.2]
  have hsub : ((near R m A z).filter fun b => ¬clear (mark c C₀ i z) (mark c C₀ i b) t a) ⊆
      U.biUnion S := by
    intro b h
    obtain ⟨hb,hb'⟩ := mem_filter.mp h
    by_contra hh
    apply hb'
    intro L hn hd
    by_contra hL
    exact hh (mem_biUnion.mpr ⟨L,mem_erase.mpr ⟨hn,memV.mpr ((natDegree_lt_iff_degree_lt hn).mp
      (Nat.lt_succ_of_le hd))⟩,mem_filter.mpr ⟨hb,hL⟩⟩)
  have hu' : U.card ≤ Fintype.card K ^ (2*a) := by
    refine (card_le_card (erase_subset _ _)).trans ?_
    rw [V_card]
    exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
  apply (Nat.mul_le_mul_right_iff (pow_pos (show 0 < Fintype.card K from Fintype.card_pos) (2*a))).mp
  rw [mul_assoc,←pow_add,show 2*Q.natDegree+98*a+2*a = 2*Q.natDegree+100*a by omega]
  refine (Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum hb).trans ?_
  rw [sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ hu'
end
end CubicRows
end

section
/- SimpleJet -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 3]
  {Q D P E L : K[X]} {m : ℕ} {c : K}

theorem simple_unique (hc : c ≠ 0) (hq : Q ≠ 0) (hs : Squarefree L)
    (hu : IsCoprime (E*D*P) L) (C₀ x : K[X]) (z w : degreeLT K L.natDegree)
    (hz : Q^3*L ∣ critical c C₀ E D P (x+Q^3*L*z.val))
    (hw : Q^3*L ∣ critical c C₀ E D P (x+Q^3*L*w.val)) : z = w := by
  have hd := dvd_sub hz hw
  rw [critical_diff,add_sub_add_left_eq_sub,←mul_sub,
    show C c*E*(Q^3*L*(z.val-w.val))*P = Q^3*(L*(C c*E*P*(z.val-w.val))) by ring] at hd
  let U := C c*E*P*(z.val-w.val)
  have eq : wr (E*D) (Q^3*(L*U)) = Q^3*((E*D*(C c*E*P)*derivative L)*(z.val-w.val)+
      L*wr (E*D) U) := by
    rw [wr,wr,derivative_mul,deriv_cube,zero_mul,zero_add,derivative_mul]
    unfold U
    ring
  rw [eq,mul_dvd_mul_iff_left (pow_ne_zero 3 hq),dvd_add_left (dvd_mul_right _ _)] at hd
  have h₁ : IsCoprime L (derivative L) := PerfectField.separable_iff_squarefree.mpr hs
  have h₂ : IsCoprime (C c*E) L :=
    (isCoprime_mul_unit_left_left (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)) E L).mpr
      hu.of_mul_left_left.of_mul_left_left
  have h₃ := (hu.of_mul_left_left.mul_left (h₂.mul_left hu.of_mul_left_right)).mul_left h₁.symm
  have h₄ := h₃.symm.dvd_of_dvd_mul_left hd
  apply Subtype.ext
  by_contra hn
  have h := (natDegree_lt_iff_degree_lt (sub_ne_zero.mpr hn)).mpr
    ((degree_sub_le _ _).trans_lt (max_lt (mem_degreeLT.mp z.property) (mem_degreeLT.mp w.property)))
  exact h.not_ge (natDegree_le_of_dvd h₄ (sub_ne_zero.mpr hn))
end
end CubicRows
end

section
/- SimpleMass -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 3]
  {Q D P E L : K[X]} {m : ℕ} {c : K}

theorem simple_mass (hc : c ≠ 0) (hq : Q.Monic) (hl : 0 < Q.natDegree)
    (hm : 3*Q.natDegree+2*L.natDegree < m)
    (hs : Squarefree L) (hu : IsCoprime (E*D*P) L) (hcop : IsCoprime (E*D*P) Q) (C₀ : K[X]) :
    (∑ x ∈ V K m, if Q^3*L ∣ critical c C₀ E D P x then weight c C₀ E D P Q x else 0) *
      Fintype.card K^L.natDegree ≤ Fintype.card K^m := by
  let : Fintype (degreeLT K m) := Fintype.ofEquiv _ (degreeLTEquiv K m).symm.toEquiv
  let : Fintype (degreeLT K L.natDegree) :=
    Fintype.ofEquiv _ (degreeLTEquiv K _).symm.toEquiv
  have hdeg : (Q^3*L).natDegree+L.natDegree ≤ m := by
    rw [natDegree_mul (pow_ne_zero 3 hq.ne_zero) hs.ne_zero,natDegree_pow];omega
  let J : degreeLT K L.natDegree → degreeLT K m := fun z =>
    ⟨Q^3*L*z.val,mem_degreeLT.mpr (V_small (plane_inside hdeg (memV.mpr (mem_degreeLT.mp z.property))))⟩
  have h := translates J (fun x => weight c C₀ E D P Q x.val)
    (fun x => Q^3*L ∣ critical c C₀ E D P x.val)
    (fun x z => weight_period c C₀ E D P Q x.val (Q^3*L*z.val)
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
    (fun x => simple_unique hc hq.ne_zero hs hu C₀ x.val)
  have hcard : Fintype.card (degreeLT K L.natDegree) = Fintype.card K ^ L.natDegree := by
    rw [←Nat.card_eq_fintype_card,card_V,Nat.card_eq_fintype_card]
  rw [hcard,weight_sum hq hl (by omega) hcop.of_mul_left_left.of_mul_left_left
    hcop.of_mul_left_left.of_mul_left_right hcop.of_mul_left_right hc C₀,Nat.card_eq_fintype_card] at h
  rw [V_sum]
  exact h
end
end CubicRows
end

section
/- PrimeCharge -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] {t : ℕ}

def smallPrimes (K : Type*) [Field K] [Fintype K] (t : ℕ) :=
  (upTo K t).filter Irreducible

theorem small_mem {p : K[X]} :
    p ∈ smallPrimes K t ↔ p.Monic ∧ Irreducible p ∧ p.natDegree ≤ t := by
  rw [smallPrimes,mem_filter,upTo,mem_biUnion]
  constructor
  · rintro ⟨⟨d,hd,hp⟩,hi⟩
    obtain ⟨hm,he⟩ := memM.mp hp
    exact ⟨hm,hi,he.symm ▸ Nat.le_of_lt_succ (mem_range.mp hd)⟩
  rintro ⟨hm,hi,hd⟩
  exact ⟨⟨_,mem_range.mpr (Nat.lt_succ_of_le hd),memM.mpr ⟨hm,rfl⟩⟩,hi⟩

def charge (p : K[X]) := (Fintype.card K:ℝ) / (Fintype.card K:ℝ)^p.natDegree

theorem charge_sum (K : Type*) [Field K] [Fintype K] (t : ℕ) :
    ∑ p ∈ smallPrimes K t, charge p ≤ ((t:ℝ)+1)*Fintype.card K := by
  have hm : ∀ p ∈ smallPrimes K t, p.natDegree ∈ range (t+1) :=
    fun _ hp => mem_range.mpr (Nat.lt_succ_of_le (small_mem.mp hp).2.2)
  rw [←sum_fiberwise_of_maps_to (g := natDegree) hm]
  refine le_trans (b := ∑ _ ∈ range (t+1), (Fintype.card K:ℝ)) (sum_le_sum ?_) ?_
  · intro d _
    let S := (smallPrimes K t).filter fun p => p.natDegree = d
    have h (p) (hp : p ∈ S) : charge p = (Fintype.card K:ℝ)/(Fintype.card K:ℝ)^d :=
      by rw [charge,(mem_filter.mp hp).2]
    have hn := monic_cap (d := d) S
      (fun _ hp => ⟨(small_mem.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩)
    have hq : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul,←mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hq.le
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,le_refl]

theorem charge_tree (K : Type*) [Field K] [Fintype K] (t : ℕ) :
    ∑ S ∈ (smallPrimes K t).powerset, ∏ p ∈ S, charge p ≤
      Real.exp (((t:ℝ)+1)*Fintype.card K) := by
  rw [←prod_add_one]
  refine le_trans ?_ (Real.exp_le_exp.mpr (charge_sum K t))
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun p _ => by unfold charge;positivity) (fun p _ => Real.add_one_le_exp _)
end
end CubicRows
end

section
/- SmallSet -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] {t a b : ℕ}
  {Y H : K[X]} {S : Finset K[X]}

theorem tree_cap (K : Type*) [Field K] [Fintype K] (t : ℕ) :
    ∑ S ∈ (smallPrimes K t).powerset, ∏ p ∈ S, charge p ≤
      (Fintype.card K:ℝ)^(2*((t+1)*Fintype.card K)) := by
  refine (charge_tree K t).trans ?_
  have h : (2:ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.one_lt_card (α := K)
  have hb : Real.exp 1 ≤ (Fintype.card K:ℝ)^2 :=
    Real.exp_one_lt_d9.le.trans ((show (2.7182818286 : ℝ) ≤ 2^2 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) h 2))
  rw [pow_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos 1).le hb _)
  rw [←Real.exp_nat_mul,mul_one,Nat.cast_mul,Nat.cast_add,Nat.cast_one]

theorem small_prod (hs : S ⊆ smallPrimes K t) :
    Squarefree (∏ p ∈ S, p) ∧
    (∏ p ∈ S, p).natDegree ≤ S.card*t ∧
    (∏ p ∈ S, charge p) = (Fintype.card K:ℝ)^S.card /
      (Fintype.card K:ℝ)^(∏ p ∈ S, p).natDegree ∧
    ∀ Z : K[X], (∀ p ∈ S, p ∣ Z) → (∏ p ∈ S, p) ∣ Z := by
  have h (p) (hp : p ∈ S) := small_mem.mp (hs hp)
  have hu (p) (hp : p ∈ S) (q) (hq : q ∈ S) (hne : p ≠ q) : IsCoprime p q := by
    apply (h p hp).2.1.coprime_iff_not_dvd.mpr
    intro hd
    exact hne (eq_of_monic_of_associated (h p hp).1 (h q hq).1
      ((h p hp).2.1.associated_of_dvd (h q hq).2.1 hd))
  have hd := natDegree_prod S id (fun p hp => (h p hp).1.ne_zero)
  simp only [id_eq] at hd
  refine ⟨squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hne => (hu p hp q hq hne).isRelPrime)
    (fun p hp => (h p hp).2.1.squarefree),?_,?_,
    fun _ hz => Finset.prod_dvd_of_coprime (s := id) hu hz⟩
  · rw [hd]
    simpa only [sum_const,smul_eq_mul] using sum_le_sum (s := S) (fun p hp => (h p hp).2.2)
  simp only [charge,prod_div_distrib,prod_const,prod_pow_eq_pow_sum,hd]

def tests (H : K[X]) (t b : ℕ) :=
  (smallPrimes K t).powerset.filter fun S => S.card = b ∧ IsCoprime H (∏ p ∈ S, p)

theorem small_extract (hu : IsCoprime H Y) (h : ¬fewSmall Y t a) (hb : b*t ≤ a) :
    ∃ S ∈ tests H t b, (∏ p ∈ S, p) ∣ Y := by
  unfold fewSmall at h
  push Not at h
  obtain ⟨T,ht,hd⟩ := h
  have hn : (∑ p ∈ T, p.natDegree) ≤ T.card*t := by
    simpa only [sum_const,smul_eq_mul] using sum_le_sum (s := T) (fun p hp => (ht p hp).2.2.2)
  have hbt : b ≤ T.card := by
    by_contra! hh
    exact hd.not_ge (hn.trans ((Nat.mul_le_mul_right _ hh.le).trans hb))
  obtain ⟨S,hs,hcard⟩ := exists_subset_card_eq hbt
  have hsub : S ⊆ smallPrimes K t := fun p hp =>
    let hp' := ht p (hs hp)
    small_mem.mpr ⟨hp'.1,hp'.2.1,hp'.2.2.2⟩
  have hdiv := (small_prod hsub).2.2.2 Y (fun p hp => (ht p (hs hp)).2.2.1)
  exact ⟨S,mem_filter.mpr ⟨mem_powerset.mpr hsub,hcard,hu.of_isCoprime_of_dvd_right hdiv⟩,hdiv⟩
end
end CubicRows
end

section
/- SmallUnion -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] {H : K[X]} {m t b g : ℕ}

theorem small_union (W : Finset K[X] → ℕ) (hg : g+2*((t+1)*Fintype.card K) ≤ b)
    (h : ∀ S ∈ tests H t b,
      W S * Fintype.card K ^ (∏ p ∈ S, p).natDegree ≤ Fintype.card K ^ m) :
    (∑ S ∈ tests H t b, W S) * Fintype.card K^g ≤ Fintype.card K^m := by
  let q : ℝ := Fintype.card K
  have hq : 0 < q := by unfold q;exact_mod_cast Fintype.card_pos
  have hq' : 1 ≤ q := by unfold q;exact_mod_cast Fintype.card_pos (α := K)
  have hh (S) (hs : S ∈ tests H t b) :
      (W S:ℝ)*q^b ≤ q^m * (∏ p ∈ S, charge p) := by
    obtain ⟨hu,hc,_⟩ := mem_filter.mp hs
    rw [(small_prod (mem_powerset.mp hu)).2.2.1,hc]
    change _ ≤ q^m * (q^b/q^(∏ p ∈ S, p).natDegree)
    rw [←mul_div_assoc,le_div_iff₀ (by positivity),mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by unfold q;exact_mod_cast h S hs) (by positivity)
  have hk : ∑ S ∈ tests H t b, ∏ p ∈ S, charge p ≤ q^(2*((t+1)*Fintype.card K)) := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_) (tree_cap K t)
    exact fun _ _ _ => prod_nonneg fun _ _ => by unfold charge;positivity
  have hn := (sum_le_sum hh)
  rw [←sum_mul,←mul_sum] at hn
  have hx : (∑ S ∈ tests H t b, (W S:ℝ))*q^g ≤ q^m := by
    apply (mul_le_mul_iff_left₀ (pow_pos hq (2*((t+1)*Fintype.card K)))).mp
    rw [mul_assoc,←pow_add]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq' hg) (by positivity)) ?_
    exact hn.trans (mul_le_mul_of_nonneg_left hk (by positivity))
  unfold q at hx
  exact_mod_cast hx

variable [CharP K 3] {E D P Q : K[X]} {a : ℕ} {c : K}

def crowded (c : K) (C₀ E D P Q : K[X]) (t a : ℕ) (x : K[X]) :=
  ∃ Y, critical c C₀ E D P x = Q^3*Y ∧ IsCoprime (E*D*P) Y ∧ ¬fewSmall Y t a

theorem small_tail (hc : c ≠ 0) (hq : Q.Monic) (hl : 0 < Q.natDegree)
    (hm : 3*Q.natDegree+2*a < m) (hu : IsCoprime (E*D*P) Q)
    (hg : g+2*((t+1)*Fintype.card K) ≤ b) (hb : b*t ≤ a) (C₀ : K[X]) :
    (∑ x ∈ V K m, if crowded c C₀ E D P Q t a x then weight c C₀ E D P Q x else 0) *
      Fintype.card K^g ≤ Fintype.card K^m := by
  let U := tests (E*D*P) t b
  let W := fun S : Finset K[X] => fun x => if Q^3*(∏ p ∈ S,p) ∣ critical c C₀ E D P x
    then weight c C₀ E D P Q x else 0
  have h (S) (hs : S ∈ U) : (∑ x ∈ V K m, W S x) * Fintype.card K ^ (∏ p ∈ S,p).natDegree ≤
      Fintype.card K ^ m := by
    obtain ⟨hs,hb',hu'⟩ := mem_filter.mp hs
    obtain ⟨hsq,hd,_⟩ := small_prod (mem_powerset.mp hs)
    rw [hb'] at hd
    exact simple_mass hc hq hl (by omega) hsq hu' hu C₀
  refine le_trans (b := (∑ x ∈ V K m, ∑ S ∈ U, W S x)*Fintype.card K^g)
    (Nat.mul_le_mul_right _ (sum_le_sum ?_)) ?_
  · intro x _
    split
    · next hbad =>
      obtain ⟨Y,he,hy,hn⟩ := hbad
      obtain ⟨S,hs,hd⟩ := small_extract hy hn hb
      have hh : W S x = weight c C₀ E D P Q x :=
        ite_eq_left (by rw [he];exact mul_dvd_mul_left _ hd)
      exact hh.symm.le.trans (single_le_sum (f := fun S => W S x) (fun _ _ => Nat.zero_le _) hs)
    exact Nat.zero_le _
  rw [sum_comm]
  exact small_union (fun S => ∑ x ∈ V K m, W S x) hg h
end
end CubicRows
end

section
/- RegularMask -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 3] {Q E D P F : K[X]}
  {m a A t b g k : ℕ} {c : K}

def ready (H Q Z : K[X]) (t A k : ℕ) :=
  k ≤ Z.natDegree+A ∧ ∃ Y, Z = Q^3*Y ∧ IsCoprime H Y ∧ Regular Y (100*A) A ∧ fewSmall Y t A

def trimmed (F : K[X]) (t A k : ℕ) (c : K) (C₀ E D Q P : K[X]) (a : ℕ) (x : K[X]) : ℕ :=
  if IsCoprime F Q ∧ ready (E*D*P) Q (critical c C₀ E D P x) t A k
    then sample c C₀ E D Q P a x else 0

omit [CharP K 3] [Fintype K] in
theorem trimmed_le (F : K[X]) (t A k : ℕ) (c : K) (C₀ E D Q P : K[X]) (a : ℕ) (x : K[X]) :
    trimmed F t A k c C₀ E D Q P a x ≤ sample c C₀ E D Q P a x := by
  unfold trimmed;split <;> first | exact le_rfl | exact Nat.zero_le _

omit [Fintype K] in
theorem trimmed_shift (F : K[X]) (t A k : ℕ) (c : K) (C₀ E D Q P : K[X]) (a : ℕ) (x z : K[X]) :
    trimmed F t A k c C₀ E D Q P a (x+D*P^2*z^3) = trimmed F t A k c C₀ E D Q P a x := by
  simp only [trimmed,sample,selected,critical_shift,weight_shift]
  rfl

theorem regular_loss (hc : c ≠ 0) (hq : Q.Monic) (hl : 0 < Q.natDegree)
    (hu : IsCoprime (E*D*P) Q) (he : E ≠ 0) (hd : D ≠ 0) (hp : P ≠ 0)
    (hg : g+2*((t+1)*Fintype.card K) ≤ b) (hb : b*t ≤ A) (hg' : 3*g+1 ≤ A)
    (ha : a ≤ A) (hm : 3*(Q.natDegree+101*A) < m)
    (hk : k ≤ 2*E.natDegree+D.natDegree+P.natDegree+m) (C₀ : K[X]) :
    (∑ x ∈ V K m, if selected c C₀ E D P Q (100*a) x ∧
        ¬ready (E*D*P) Q (critical c C₀ E D P x) t A k then weight c C₀ E D P Q x else 0)
      * Fintype.card K ^ g ≤ 4 * Fintype.card K ^ m := by
  have h₁ := large_square_bound (b := g) (m := m) (s := 100*a) hq hl (by omega) hu hc C₀
  have h₂ := low_mass (b := g) (m := m) hq hl (by omega) hu he hd hp hc C₀
  have h₃ := small_tail (m := m) hc hq hl (by omega) hu hg hb C₀
  rw [show 4 * Fintype.card K ^ m = 2 * Fintype.card K ^ m + Fintype.card K ^ m +
    Fintype.card K ^ m by omega]
  refine le_trans ?_ (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃)
  rw [←add_mul,←add_mul,←sum_add_distrib,←sum_add_distrib]
  refine Nat.mul_le_mul_right _ (sum_le_sum fun x _ => ?_)
  split
  · next h =>
    obtain ⟨⟨Y,hy,hn,hu',hs⟩,hbad⟩ := h
    split
    · omega
    · next hs' =>
      split
      · omega
      · next hlow =>
        split
        · omega
        · next hsm =>
          exfalso
          apply hbad
          refine ⟨by omega,Y,hy,hu',⟨hn,fun p h₁ h₂ h₃ => (hs p h₁ h₂ h₃).trans (by omega),?_⟩,?_⟩
          · intro R hR
            by_contra! h
            exact hs' ⟨Y,hy,hn,hu',hs,R,hR,by omega⟩
          · exact by_contra fun h => hsm ⟨Y,hy,hu',h⟩
  exact Nat.zero_le _
end
end CubicRows
end

section
/- DrawLoss -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K ι τ : Type*} [Field K] [Fintype K] [CharP K 3] [Fintype ι] [Fintype τ]
  {E D P F I : K[X]} {m a A t b g k ℓ r : ℕ} {c : K} {p : τ → ℕ} {d : ι → ℕ}

def removed (F : K[X]) (t A k : ℕ) (c : K) (C₀ E D Q P : K[X]) (a : ℕ) (x : K[X]) : ℕ :=
  sample c C₀ E D Q P a x - trimmed F t A k c C₀ E D Q P a x

omit [CharP K 3] [Fintype K] in
theorem removed_le (F : K[X]) (t A k : ℕ) (c : K) (C₀ E D Q P : K[X]) (a : ℕ) (x : K[X]) :
    removed F t A k c C₀ E D Q P a x ≤
      (if ¬IsCoprime F Q then sample c C₀ E D Q P a x else 0) +
      (if selected c C₀ E D P Q (100*a) x ∧
        ¬ready (E*D*P) Q (critical c C₀ E D P x) t A k then weight c C₀ E D P Q x else 0) := by
  by_cases h : IsCoprime F Q
  · by_cases hr : ready (E*D*P) Q (critical c C₀ E D P x) t A k
    · simp [removed,trimmed,h,hr]
    simp [removed,trimmed,sample,h,hr]
  exact (Nat.sub_le _ _).trans ((ite_eq_left h).symm.le.trans (Nat.le_add_right _ _))

theorem draw_loss (hf : F ≠ 0) (he : E ≠ 0) (hc : c ≠ 0)
    (hd : ∀ i, 0 < d i) (h : ∀ i, (F.natDegree+1)*Fintype.card K^g ≤ (eligible E I (d i)).card)
    (hD : D.Monic) (hD' : Irreducible D) (hd' : ∀ i, d i < D.natDegree)
    (hℓ : ∑ i, d i = ℓ) (hl : 0 < ℓ) (hm : 3*(ℓ+101*A) < m)
    (hsep : ∀ i j, p i ≠ d j) (hp : P ∈ products E I p) (hr : ∑ i, p i = r)
    (hg : g+2*((t+1)*Fintype.card K) ≤ b) (hb : b*t ≤ A) (hg' : 3*g+1 ≤ A)
    (ha : a ≤ A) (hk : k ≤ 2*E.natDegree+r+m) (C₀ : K[X]) :
    (∑ v ∈ draws E I d, ∑ x ∈ V K m, removed F t A k c C₀ E D (∏ i, v i) P a x)
        * Fintype.card K^g ≤ (Fintype.card ι+4)*(draws E I d).card*Fintype.card K^m := by
  have h₁ := discard_mass hf hd h hc hD hD' hd' hℓ hl (by omega : 3*ℓ < m) hsep hp C₀ a
  obtain ⟨hp₁,hp₂⟩ := memM.mp (products_monic _ _ _ hp)
  have h₂ := sum_le_sum (s := draws E I d) (fun v hv =>
    let hq := draw_spec hD hD' hd' hv
    regular_loss (m := m) hc hq.1 (by rw [hq.2.1,hℓ];exact hl) (products_coprime hsep hD hD' hd' hv hp)
      he hD.ne_zero hp₁.ne_zero hg hb hg' ha (by rw [hq.2.1,hℓ];exact hm)
      (by omega : k ≤ 2*E.natDegree+D.natDegree+P.natDegree+m) C₀)
  rw [←sum_mul,sum_const,smul_eq_mul] at h₂
  refine le_trans ?_ ((Nat.add_le_add h₁ h₂).trans_eq (by ring))
  rw [←add_mul,←sum_add_distrib]
  refine Nat.mul_le_mul_right _ (sum_le_sum (fun v _ => ?_))
  rw [←sum_add_distrib]
  exact sum_le_sum fun x _ => removed_le _ _ _ _ _ _ _ _ _ _ _ _
end
end CubicRows
end

section
/- TrimPool -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ]
  {E D P F I : K[X]} {m a A t b g k ℓ r s : ℕ} {c : K} {p : τ → ℕ} {d : ι → ℕ}

def trimTotal (F : K[X]) (t A k : ℕ) (c : K) (C₀ E : K[X]) (a : ℕ) :=
  pool (ι := ι) (fun D Q P => trimmed F t A k c C₀ E D Q P a)

def trimMean (F : K[X]) (t A k : ℕ) (c : K) (C₀ E I : K[X]) (T : Finset K[X]) (a : ℕ)
    (p : τ → ℕ) (d : ι → ℕ) :=
  let Z := draws E I d ×ˢ T
  let S := products E I p
  meanPool Z.card S.card (trimTotal F t A k c C₀ E a Z S)

omit [Fintype K] in
theorem trim_total_le (F : K[X]) (t A k : ℕ) (c : K) (C₀ E : K[X]) (a : ℕ)
    (Z : Finset ((ι → K[X]) × K[X])) (S : Finset K[X]) (x : K[X]) :
    trimTotal F t A k c C₀ E a Z S x ≤ total c C₀ E a Z S x :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => trimmed_le _ _ _ _ _ _ _ _ _ _ _ _

theorem trim_mean_le (F : K[X]) (t A k : ℕ) (c : K) (C₀ E I : K[X]) (T : Finset K[X]) (a : ℕ)
    (p : τ → ℕ) (d : ι → ℕ) (x : K[X]) :
    ‖trimMean F t A k c C₀ E I T a p d x‖ ≤ ‖rowMean c C₀ E I T a p d x‖ := by
  simp only [trimMean,rowMean,meanPool,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (trim_total_le _ _ _ _ _ _ _ _ _ _ _))
    (norm_nonneg _)

theorem trim_total_loss [CharP K 3] (hf : F ≠ 0) (he : E ≠ 0) (hc : c ≠ 0)
    (hd : ∀ i, 0 < d i) (h : ∀ i, (F.natDegree+1)*Fintype.card K^g ≤ (eligible E I (d i)).card)
    (T : Finset K[X]) (ht : T ⊆ primes K s) (hd' : ∀ i, d i < s)
    (hℓ : ∑ i, d i = ℓ) (hl : 0 < ℓ) (hm : 3*(ℓ+101*A) < m)
    (hsep : ∀ i j, p i ≠ d j) (hr : ∑ i, p i = r)
    (hg : g+2*((t+1)*Fintype.card K) ≤ b) (hb : b*t ≤ A) (hg' : 3*g+1 ≤ A)
    (ha : a ≤ A) (hk : k ≤ 2*E.natDegree+r+m) (C₀ : K[X]) :
    let Z := draws E I d ×ˢ T
    let S := products E I p
    (∑ x ∈ V K m, (total c C₀ E a Z S x - trimTotal F t A k c C₀ E a Z S x)) *
      Fintype.card K^g ≤ (Fintype.card ι+4)*Fintype.card K^m*(Z.card*S.card) := by
  intro Z S
  let f := fun D P (v : ι → K[X]) x => removed F t A k c C₀ E D (∏ i, v i) P a x
  have hdiff (x) : total c C₀ E a Z S x - trimTotal F t A k c C₀ E a Z S x =
      ∑ D ∈ T, ∑ P ∈ S, ∑ v ∈ draws E I d, f D P v x := by
    have he : total c C₀ E a Z S x = trimTotal F t A k c C₀ E a Z S x +
        ∑ D ∈ T, ∑ P ∈ S, ∑ v ∈ draws E I d, f D P v x := by
      rw [sum_comm (s := T) (t := S)]
      simp only [total,trimTotal,pool,Z,sum_product]
      rw [sum_comm (s := S) (t := T)]
      simp_rw [sum_comm (s := S) (t := draws E I d)]
      rw [sum_comm (s := T) (t := draws E I d),←sum_add_distrib]
      exact sum_congr rfl fun v _ => by
        rw [←sum_add_distrib]
        exact sum_congr rfl fun D _ => by
          rw [←sum_add_distrib]
          exact sum_congr rfl fun P _ => (Nat.add_sub_of_le (trimmed_le _ _ _ _ _ _ _ _ _ _ _ _)).symm
    rw [he,Nat.add_sub_cancel_left]
  simp_rw [hdiff]
  rw [sum_comm]
  simp_rw [sum_comm (s := V K m) (t := S),sum_comm (s := V K m) (t := draws E I d),sum_mul (s := T),sum_mul (s := S)]
  have hbound (D) (hD : D ∈ T) (P) (hP : P ∈ S) := by
    obtain ⟨hm',hi,hdD⟩ := prime_mem.mp (ht hD)
    exact draw_loss hf he hc hd h hm' hi (by rwa [hdD]) hℓ hl hm hsep hP hr hg hb hg' ha hk C₀
  refine (sum_le_sum (fun D hD => sum_le_sum (hbound D hD))).trans_eq ?_
  rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul,show Z.card = (draws E I d).card*T.card from card_product _ _]
  ring
end
end CubicRows
end

section
/- TrimError -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ]
  {E D P F I : K[X]} {m a A t b g k ℓ r s : ℕ} {c : K} {p : τ → ℕ} {d : ι → ℕ}

theorem normalize_loss {α : Type*} (V : Finset α) (f h : α → ℕ) (hf : ∀ x, h x ≤ f x)
    {q m g M N B : ℕ} (hq : 0 < q) (hM : 0 < M) (hN : 0 < N)
    (hx : (∑ x ∈ V, (f x - h x))*q^g ≤ B*q^m*(M*N)) :
    ∑ x ∈ V, ‖meanPool M N f x - meanPool M N h x‖ ≤ (q:ℝ)^m*(B/(q:ℝ)^g) := by
  have he (x) : ‖meanPool M N f x - meanPool M N h x‖ =
      ((f x - h x : ℕ):ℝ)/((M:ℝ)*N) := by
    rw [meanPool,meanPool,←sub_div,←Nat.cast_sub (hf x),norm_div,norm_mul,
      Complex.norm_natCast,Complex.norm_natCast,Complex.norm_natCast]
  simp_rw [he]
  rw [←sum_div,div_le_iff₀ (by positivity),←mul_div_assoc,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity),mul_comm ((q:ℝ)^m)]
  exact_mod_cast hx

def trimCost (q n g : ℕ) := ((n:ℝ)+4)/(q:ℝ)^g

theorem trim_error [CharP K 3] (hf : F ≠ 0) (he : E ≠ 0) (hi : I ≠ 0) (hc : c ≠ 0)
    (hP : ∀ i, enough E I (p i)) (hQ : ∀ i, enough E I (d i)) (hp : Function.Injective p)
    (h : ∀ i, (F.natDegree+1)*Fintype.card K^g ≤ (eligible E I (d i)).card)
    (T : Finset K[X]) (ht : T ⊆ primes K s) (ht' : 0 < T.card) (hd' : ∀ i, d i < s)
    (hℓ : ∑ i, d i = ℓ) (hl : 0 < ℓ) (hm : 3*(ℓ+101*A) < m)
    (hsep : ∀ i j, p i ≠ d j) (hr : ∑ i, p i = r)
    (hg : g+2*((t+1)*Fintype.card K) ≤ b) (hb : b*t ≤ A) (hg' : 3*g+1 ≤ A)
    (ha : a ≤ A) (hk : k ≤ 2*E.natDegree+r+m) (C₀ : K[X]) :
    (∑ x ∈ V K m, ‖rowMean c C₀ E I T a p d x - trimMean F t A k c C₀ E I T a p d x‖) ≤
      (Fintype.card K:ℝ)^m * trimCost (Fintype.card K) (Fintype.card ι) g := by
  have hn : 0 < (products E I p).card := by rw [products_size _ _ hp];exact enough_draws he hi hP
  have hZ : 0 < (draws E I d ×ˢ T).card := by
    rw [card_product];exact Nat.mul_pos (enough_draws he hi hQ) ht'
  have hh := trim_total_loss hf he hc (fun i => (hQ i).1) h T ht hd' hℓ hl hm hsep hr hg hb hg' ha hk C₀
  simpa only [rowMean,trimMean,trimCost,Nat.cast_add,Nat.cast_ofNat] using
    normalize_loss (V K m) _ _ (trim_total_le F t A k c C₀ E a (draws E I d ×ˢ T) (products E I p))
      (q := Fintype.card K) (B := Fintype.card ι+4) (m := m) (g := g) Fintype.card_pos hZ hn hh
end
end CubicRows
end

section
/- MaskedScreen -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ]
  {E I F A B : K[X]} {c : K} {d : ι → ℕ} {p : τ → ℕ} {s ℓ m h y : ℕ}

theorem mask_point (g f G : K[X] → ℂ) (W : K[X] → ℝ)
    {x : K[X]} (hx : x ∈ V K m) (hG : ‖G x‖ ≤ 1) (hf : ‖f x‖ ≤ ‖g x‖)
    (y : ℕ) (F A B : K[X]) :
    ‖(if x ∈ sieveSet m y F A B then g x * G x else 0) -
      (W (A+B*x):ℂ)*(f x * G x)‖ ≤
      ‖g x-f x‖+‖g x‖*|W (A+B*x) - direct y F (A+B*x)| := by
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (if x ∈ sieveSet m y F A B then f x * G x else 0) _).trans (add_le_add ?_ ?_)
  · split
    · rw [←sub_mul,norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hG
    simp
  exact (screen_point f G W hx hG y F A B).trans (mul_le_mul_of_nonneg_right hf (abs_nonneg _))

theorem mask_screen [CharP K 3] (he : E ≠ 0) (hi : I ≠ 0) (hc : c ≠ 0)
    (hP : ∀ i, enough E I (p i)) (hQ : ∀ i, enough E I (d i))
    (hp : Function.Injective p) (hsep : ∀ i t, p i ≠ d t) (hqs : ∀ i, d i < s)
    (hℓ : ∑ i, d i = ℓ) (hl : 0 < ℓ)
    (T : Finset K[X]) (ht : 0 < T.card) (ht' : T ⊆ primes K s)
    (hm : 3*ℓ < m) (hh : 3*ℓ+h ≤ m)
    (C₀ : K[X]) (a : ℕ) (G : K[X] → ℂ) (hG : ∀ x ∈ V K m, ‖G x‖ ≤ 1)
    (A : K[X]) (hb : sift y B) (hd : ∀ i, y < d i)
    {W : K[X] → ℝ} {η ζ : ℝ} (hw : ScreenBound y h F W η)
    (f : K[X] → ℂ) (hf : ∀ x, ‖f x‖ ≤ ‖rowMean c C₀ E I T a p d x‖)
    (hloss : ∑ x ∈ V K m, ‖rowMean c C₀ E I T a p d x - f x‖ ≤ (Fintype.card K:ℝ)^m*ζ) :
    let g := rowMean c C₀ E I T a p d
    ∑ x ∈ V K m, ‖(if x ∈ sieveSet m y F A B then g x * G x else 0) -
      (W (A+B*x):ℂ)*(f x * G x)‖ ≤ (Fintype.card K:ℝ)^m*(ζ+η) := by
  intro g
  refine (sum_le_sum fun x hx => mask_point g f G W hx (hG x hx) (hf x) y F A B).trans ?_
  rw [sum_add_distrib,mul_add]
  exact add_le_add hloss (pool_error he hi hc hP hQ hp hsep hqs hℓ hl T ht ht' hm hh C₀ a
    (fun x => |W (A+B*x) - direct y F (A+B*x)|) (fun _ _ => abs_nonneg _)
    (fun v hv x _ => screen_line hb hd hw v hv x))
end
end CubicRows
end

section
/- MaskTransfer -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ] [CharP K 3]
  {E J I F A₀ C₀ : K[X]} {c : K} {d : ι → ℕ} {p : τ → ℕ} {s ℓ m h y l : ℕ}
  {b : K[X] → K[X] → ℂ} {χ : K[X] → ℂ} {ψ : AddChar K ℂ}

theorem mask_transfer (hψ : ψ.IsPrimitive) (he : E ≠ 0) (hi : I ≠ 0) (hc : c ≠ 0)
    (hP : ∀ i, enough E I (p i)) (hQ : ∀ i, enough E I (d i))
    (hp : Function.Injective p) (hsep : ∀ i t, p i ≠ d t) (hqs : ∀ i, d i < s)
    (hℓ : ∑ i, d i = ℓ) (hl : 0 < ℓ)
    (T : Finset K[X]) (ht : 0 < T.card) (ht' : T ⊆ primes K s)
    (hm : 3*ℓ < m) (hh : 3*ℓ+l ≤ m) (hsize : I.natDegree+h ≤ m)
    (heq : J*C₀ = C c*E*A₀+F) (hs : sift y (E*J)) (hJ : IsCoprime J F)
    (hb : ∀ A J, ‖b A J‖ ≤ 1) (hχ : Wave m χ)
    (hd : ∀ i, y < d i) {W : K[X] → ℝ} {η : ℝ} (hw : ScreenBound y l F W η)
    (a : ℕ) {ζ : ℝ} (f₁ : K[X] → ℂ)
    (hdom : ∀ x, ‖f₁ x‖ ≤ ‖rowMean c C₀ E I T a p d x‖)
    (hloss : ∑ x ∈ V K m, ‖rowMean c C₀ E I T a p d x - f₁ x‖ ≤ (Fintype.card K:ℝ)^m*ζ)
    {μ δ : ℝ} (hu : 0 < μ)
    (hfloor : ∀ x ∈ V K m, μ/8 ≤ (localAvg I h (rowMean c C₀ E I T a p d) x).re)
    (hdiff : (∑ x ∈ sieveSet m y F (J*C₀) (J*(C c*E)),
      ‖rowMean c C₀ E I T a p d x - localAvg I h (rowMean c C₀ E I T a p d) x‖) ≤ δ) :
    ∃ ξ, Wave m ξ ∧ ‖frozenRow m y c E J A₀ C₀ b χ‖ ≤
      8/μ*(δ+(Fintype.card K:ℝ)^m*(ζ+η)+(Fintype.card K:ℝ)^(m-h)*
        ‖weightedSign m c E J A₀ C₀ F b W f₁ ξ‖) := by
  let g := f₁
  let G := summand c E J A₀ C₀ F b χ
  let L := fun x => (W (J*C₀+J*(C c*E)*x):ℂ)*(g x*G x)
  let Z := weightedSign m c E J A₀ C₀ F b W g
  have hG := summand_bound hb hχ c E J A₀ C₀ F
  obtain ⟨ξ,hξ,hpeak⟩ := mode_peak hχ ψ (retained I m h) Z
  refine ⟨ξ,hξ,?_⟩
  have hf : sift y (J*(C c*E)) :=
    sift_mul.mpr ⟨(sift_mul.mp hs).2,sift_mul.mpr ⟨sift_unit
      (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)),(sift_mul.mp hs).1⟩⟩
  have hτ := mask_screen he hi hc hP hQ hp hsep hqs hℓ hl T ht ht' hm hh C₀ a G hG
    (J*C₀) hf hd hw f₁ hdom hloss
  rw [frozenRow,sift_exact heq hc hs hJ]
  refine reduce_row hψ hi hsize hu hfloor _ (filter_subset _ _) G
    (fun x hx => hG x (mem_filter.mp hx).1) L (norm_nonneg (Z ξ)) hdiff hτ ?_
  intro f hf
  refine le_trans (le_of_eq (congrArg norm ?_)) (hpeak f hf)
  unfold Z weightedSign
  refine sum_congr rfl fun x _ => ?_
  unfold L G summand twisted
  ring
end
end CubicRows
end

section
/- MaskFamily -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ] [CharP K 3]
  {I F : K[X]} {c : K} {d : ι → ℕ} {p : τ → ℕ} {s ℓ m h y l n u v k : ℕ}
  {b : K[X] → K[X] → ℂ} {ψ : AddChar K ℂ}
  {W : K[X] → ℝ} {η μ δ : ℝ}

theorem mask_family (hψ : ψ.IsPrimitive) (hi : I ≠ 0) (hc : c ≠ 0)
    (hn : m+u+v = n) (R B : Finset (K[X] × K[X]))
    (hB : B ⊆ R) (hcard : B.card*Fintype.card K^k ≤ 2*Fintype.card K^(u+v))
    (A C₀ : K[X] × K[X] → K[X]) (T : K[X] → Finset K[X])
    (χ : K[X] × K[X] → K[X] → ℂ)
    (hr : ∀ r ∈ R, RowData c F m u v y r.1 r.2 (A r) (C₀ r))
    (hP : ∀ r ∈ R, ∀ i, enough r.1 I (p i))
    (hQ : ∀ r ∈ R, ∀ i, enough r.1 I (d i))
    (hp : Function.Injective p) (hsep : ∀ i t, p i ≠ d t) (hqs : ∀ i, d i < s)
    (hℓ : ∑ i, d i = ℓ) (hl : 0 < ℓ)
    (ht : ∀ r ∈ R, 0 < (T r.1).card) (ht' : ∀ r ∈ R, T r.1 ⊆ primes K s)
    (hm : 3*ℓ < m) (hh : 3*ℓ+l ≤ m) (hsize : I.natDegree+h ≤ m)
    (hb : ∀ A J, ‖b A J‖ ≤ 1) (hχ : ∀ r ∈ R, Wave m (χ r))
    (hd : ∀ i, y < d i) (hw : ScreenBound y l F W η)
    (a : ℕ) {ζ : ℝ} (hζ : 0 ≤ ζ) (f : IndexPair K → K[X] → ℂ)
    (hdom : ∀ r ∈ R, ∀ x, ‖f r x‖ ≤ ‖rowMean c (C₀ r) r.1 I (T r.1) a p d x‖)
    (hloss : ∀ r ∈ R, ∑ x ∈ V K m, ‖rowMean c (C₀ r) r.1 I (T r.1) a p d x - f r x‖ ≤
      (Fintype.card K:ℝ)^m*ζ)
    (hu : 0 < μ) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hfloor : ∀ r ∈ R, r ∉ B → ∀ x ∈ V K m,
      μ/8 ≤ (localAvg I h (rowMean c (C₀ r) r.1 I (T r.1) a p d) x).re)
    (hdiff : ∀ r ∈ R, r ∉ B →
      let g := rowMean c (C₀ r) r.1 I (T r.1) a p d
      (∑ x ∈ sieveSet m y F (r.2*C₀ r) (r.2*(C c*r.1)),
        ‖g x - localAvg I h g x‖) ≤ (Fintype.card K:ℝ)^m*δ) :
    ∃ ξ : K[X] × K[X] → K[X] → ℂ, (∀ r ∈ R, Wave m (ξ r)) ∧
      (∑ r ∈ R, ‖frozenRow m y c r.1 r.2 (A r) (C₀ r) b (χ r)‖) / (Fintype.card K:ℝ)^n ≤
      (8/μ*(δ+(ζ+η)))*R.card/(Fintype.card K:ℝ)^(u+v) +
       (2/(Fintype.card K:ℝ)^k + (8/μ*(Fintype.card K:ℝ)^(m-h))*
         ((∑ r ∈ R, ‖weightedSign m c r.1 r.2 (A r) (C₀ r) F b W
           (f r) (ξ r)‖) / (Fintype.card K:ℝ)^n)) := by
  let Y := fun r : K[X] × K[X] => frozenRow m y c r.1 r.2 (A r) (C₀ r) b (χ r)
  let Z := fun r : K[X] × K[X] => weightedSign m c r.1 r.2 (A r) (C₀ r) F b W
    (f r)
  let q : ℝ := Fintype.card K
  have hq : 0 < q := by unfold q;exact_mod_cast (Fintype.card_pos (α := K))
  have step (r) (hR : r ∈ R) (hbad : r ∉ B) :
      ∃ ξ, Wave m ξ ∧ ‖Y r‖ ≤ q^m*(8/μ*(δ+(ζ+η)))+(8/μ*q^(m-h))*‖Z r ξ‖ := by
    have data := hr r hR
    obtain ⟨ξ,hξ,hx⟩ := mask_transfer hψ (memM.mp data.first).1.ne_zero hi hc
      (hP r hR) (hQ r hR) hp hsep hqs hℓ hl (T r.1) (ht r hR) (ht' r hR) hm hh hsize
      data.solve data.small.2 data.unit.of_mul_left_right hb (hχ r hR) hd hw a (f r) (hdom r hR) (hloss r hR) hu
      (hfloor r hR hbad) (hdiff r hR hbad)
    refine ⟨ξ,hξ,hx.trans_eq ?_⟩
    unfold q Z
    ring
  obtain ⟨ξ,hξ,hs⟩ := collect_rows R B hB Y Z (by positivity) (by positivity)
    (fun r hR => row_cap (hr r hR) hc hb (hχ r hR)) step
  exact ⟨ξ,hξ,normalize_rows hn _ Fintype.card_pos _ _ _ _ _ _ hcard hs⟩
end
end CubicRows
end

section
/- TrimFamily -/
namespace CubicRows
noncomputable section
open Finset Polynomial AdjoinRoot
open scoped Classical
variable {K S ι τ : Type*} [Field K] [Fintype K] [CharP K 3] [CommGroup S] [Fintype S]
  [Fintype ι] [Fintype τ] {I F : K[X]} {c : K} {d : ι → ℕ} {p : τ → ℕ}
  {s ℓ m h y n u v k a r j t w b l e J g β N u₁ : ℕ} {ψ : AddChar K ℂ} {μ : ℝ}

theorem trim_family (U : Upper K S j) (hi : I ≠ 0) (hI : derivative I = 0) (hc : c ≠ 0)
    (R : Finset (K[X] × K[X])) (A C₀ : K[X] × K[X] → K[X]) (T : K[X] → Finset K[X])
    (hr : ∀ z ∈ R, RowData c F m u v y z.1 z.2 (A z) (C₀ z))
    (hei : ∀ E ∈ R.image Prod.fst, IsCoprime E I)
    (ht : ∀ E ∈ R.image Prod.fst, 0 < (T E).card)
    (ht' : ∀ E ∈ R.image Prod.fst, T E ⊆ primes K s)
    (hdP : ∀ i, p i < s) (hdQ : ∀ i, d i < s)
    (hrP : ∑ i, p i = r) (hrQ : ∑ t, d t = ℓ)
    (hcP : ∀ E ∈ R.image Prod.fst, ∏ i, price E I j (p i) ≤ Fintype.card K ^ a)
    (hcQ : ∀ E ∈ R.image Prod.fst, ∏ i, price E I j (d i) ≤ Fintype.card K ^ a)
    (hpi : ∀ E ∈ R.image Prod.fst, ∀ i, PrimeInput U E I (p i))
    (hqi : ∀ E ∈ R.image Prod.fst, ∀ i, PrimeInput U E I (d i))
    (hdist : Function.Injective p) (hsep : ∀ i t, p i ≠ d t)
    (hl : 0 < ℓ) (hlr : ℓ < r) (hm : 2*r+s < h) (hm' : 3*ℓ < h)
    (hk : k+3*ℓ = h+r) (hroom : I.natDegree+h+j = m)
    (ha : 1 ≤ a) (hg : v+100*a ≤ u+(r+ℓ)) (hgap : 3*ℓ+s ≤ h)
    (hmin : ∀ i, t ≤ p i) (hbudget : 4*Fintype.card τ*Fintype.card K^a ≤ Fintype.card K^t)
    (hcost : 1 ≤ (Fintype.card K:ℝ)^a * μ)
    (hbox : ∀ E ∈ R.image Prod.fst, ∀ D ∈ T E, ∀ w,
      μ * (Fintype.card K:ℝ)^(v+k) ≤ boxMass U (E*D) I (v+I.natDegree+k+j) w (smoothUnit E D a))
    (hord : u ≤ v) (hclass : I.natDegree ≤ a) (hsize : Fintype.card S ≤ Fintype.card K ^ (a-I.natDegree))
    (hψ : ψ.IsPrimitive) (hn : m+u+v = n)
    (χ : K[X] × K[X] → K[X] → ℂ) (hχ : ∀ z ∈ R, Wave m (χ z))
    (b₁ : K[X] → K[X] → ℂ) (hb : ∀ X Y, ‖b₁ X Y‖ ≤ 1)
    (hμ' : 0 < μ) (hy : ∀ i, y < d i) (hlm : 3*ℓ+l ≤ m)
    (W : K[X] → ℝ) {η : ℝ} (hη : 0 ≤ η) (hw : ScreenBound y l F W η)
    (hT : ∀ E ∈ R.image Prod.fst, T E = eligible E I s)
    (hs : ∀ E ∈ R.image Prod.fst, enough E I s)
    (hminQ : ∀ i, 6*d i*((Fintype.card ι+1)*Fintype.card K^b) ≤ Fintype.card K^(d i))
    (hN : 6*s*((Fintype.card ι+1)*Fintype.card K^b) ≤ Fintype.card K^s)
    (hprice : ∏ i, 6*p i ≤ Fintype.card K^e)
    (hslots : ∀ i, 6*d i ≤ 2*N+s) (hsN : s ≤ 2*N) (hrN : r = 3*ℓ+N)
    (hdiv : divCap K (2*N) (Fintype.card K^u₁)) (hnN : 4*b+1 ≤ N)
    (hwN : s+2*r+3*w ≤ m+2)
    (heβ : e+2*β ≤ b) (hβ : β ≤ w) (hβ' : ∀ i, β ≤ d i)
    (hgr : 2*(2^Fintype.card ι*(2*(4*b+u₁+2))) ≤ g)
    (hgw : g ≤ w) (hgq : ∀ i, 3*g ≤ d i) (hgm : 3*g+3*ℓ ≤ m)
    (hU : ∀ Z : K[X], Z ≠ 0 → Z.natDegree < 3*(J+1) → Z ∣ I)
    (hJ : J < w) (hj : j = 3*(J+1))
    (hdeg : I.natDegree+3*(J+1) ≤ 2*r+s) (hlen : m ≤ 2*r+s+3*w)
    (hcut : I.natDegree+3*(J+1) < 2^Fintype.card ι*(2*(4*b+u₁+2)))
    (ρ C₁ H B θ ε : ℝ) (hρ : 0 ≤ ρ) (hC : 0 ≤ C₁)
    (hH : 0 ≤ H) (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hε : 0 ≤ ε)
    (hcard : ∀ z ∈ R,
      ((sieveSet m y F (z.2*C₀ z) (z.2*(C c*z.1))).card:ℝ) ≤ (Fintype.card K:ℝ)^m*ρ*C₁)
    (hsieve : ∀ z ∈ R, ∀ t ∈ Ioc J w, ∀ V₀ ⊆ modeSet K m,
      (∀ f ∈ V₀, probe (dualScan w f) 1 (s+2*r) ≤ t) →
      ∀ q : Test K → ℂ, ∑ x ∈ sieveSet m y F (z.2*C₀ z) (z.2*(C c*z.1)),
        ‖synth V₀ (tone ψ) q x‖^2 ≤
        ((Fintype.card K:ℝ)^m*∑ f ∈ V₀, ‖q f‖^2)*(ρ*(2*(t:ℝ)+1)^2*H))
    (hdir : ∀ f : Test K, ((fullLive s w p f).card:ℝ) ≤
      (B*θ^(probe (dualScan w f) 1 (s+2*r)))^2*(primes K s ×ˢ allSlots K p).card)
    {A₁ t₁ b₂ g₁ k₁ : ℕ} (hf : F ≠ 0)
    (hdraw : ∀ z ∈ R, ∀ i, (F.natDegree+1)*Fintype.card K^g₁ ≤ (eligible z.1 I (d i)).card)
    (hwide : 3*(ℓ+101*A₁) < m)
    (hgain : g₁+2*((t₁+1)*Fintype.card K) ≤ b₂) (hroom₁ : b₂*t₁ ≤ A₁)
    (hmargin : 3*g₁+1 ≤ A₁) (hsm : a ≤ A₁) (hdeg₁ : k₁ ≤ 2*v+r+m)
    (htail : ∑ t ∈ Ioc J w, Real.sqrt (C₁*((2*(t:ℝ)+1)^2*H))*
      ((Real.sqrt (2^(Fintype.card τ+1))*B)*θ^t) ≤ ε) :
    ∃ ξ : K[X] × K[X] → K[X] → ℂ, (∀ z ∈ R, Wave m (ξ z)) ∧
      (∑ z ∈ R, ‖frozenRow m y c z.1 z.2 (A z) (C₀ z) b₁ (χ z)‖) / (Fintype.card K:ℝ)^n ≤
      (8/μ*((2*Fintype.card ι+2:ℝ)/(Fintype.card K:ℝ)^β+ρ*ε+(trimCost (Fintype.card K) (Fintype.card ι) g₁+η)))*R.card/(Fintype.card K:ℝ)^(u+v) +
       (2/(Fintype.card K:ℝ)^(88*a) + (8/μ*(Fintype.card K:ℝ)^(m-h))*
         ((∑ z ∈ R, ‖weightedSign m c z.1 z.2 (A z) (C₀ z) F b₁ W
           (trimMean F t₁ A₁ k₁ c (C₀ z) z.1 I (T z.1) a p d) (ξ z)‖) / (Fintype.card K:ℝ)^n)) := by
  obtain ⟨X,hX,hnum,hfloor⟩ := family_floor U hi hI hc R A C₀ T hr hei ht ht'
    hdP hdQ hrP hrQ hcP hcQ hpi hqi hdist hsep hl hlr hm hm' hk hroom ha hg hgap hmin
    hbudget hμ'.le hcost hbox hord hclass hsize
  have hiP (z) (hz : z ∈ R) (i) : enough z.1 I (p i) := by
    have hp := hpi z.1 (mem_image_of_mem _ hz) i
    exact ⟨hp.positive,hp.primes,hp.large⟩
  have hiQ (z) (hz : z ∈ R) (i) : enough z.1 I (d i) := by
    have hq := hqi z.1 (mem_image_of_mem _ hz) i
    exact ⟨hq.positive,hq.primes,hq.large⟩
  have hℓm : 3*ℓ < m := by omega
  have hj' : I.natDegree+h+3*(J+1) = m := by omega
  refine mask_family hψ hi hc hn R X hX hnum A C₀ T χ hr hiP hiQ hdist hsep hdQ hrQ hl
    (fun z hz => ht _ (mem_image_of_mem _ hz)) (fun z hz => ht' _ (mem_image_of_mem _ hz))
    hℓm hlm (by omega) hb hχ hy hw a
    (show 0 ≤ trimCost (Fintype.card K) (Fintype.card ι) g₁ by unfold trimCost;positivity)
    (fun z => trimMean F t₁ A₁ k₁ c (C₀ z) z.1 I (T z.1) a p d)
    (fun z _ => trim_mean_le _ _ _ _ _ _ _ _ _ _ _ _) ?_ hμ' 
    (by positivity : 0 ≤ (2*Fintype.card ι+2:ℝ)/(Fintype.card K:ℝ)^β+ρ*ε) hη hfloor ?_
  · intro z hz
    obtain ⟨he,he'⟩ := memM.mp (hr z hz).first
    exact trim_error hf he.ne_zero hi hc (hiP z hz) (hiQ z hz) hdist (hdraw z hz) _
      (ht' _ (mem_image_of_mem _ hz)) (ht _ (mem_image_of_mem _ hz)) hdQ hrQ hl hwide hsep hrP
      hgain hroom₁ hmargin hsm (by rwa [he']) (C₀ z)
  intro z hz _
  rw [hT z.1 (mem_image_of_mem _ hz)]
  exact chosen_mean hψ (memM.mp (hr z hz).first).1.ne_zero hi (hs _ (mem_image_of_mem _ hz))
    (hiP _ hz) (hiQ _ hz) hdist hsep hdQ hrP hminQ hN hprice hslots hrQ hl hsN hrN
    hdiv hnN hwN hℓm hc (C₀ z) a heβ hβ hβ' hgr hgw hgq hgm _ (filter_subset _ _) hU
    hJ hj' hdeg hlen hcut ρ C₁ H B θ ε hρ hC hH hB hθ (hcard z hz) (hsieve z hz) hdir htail
end
end CubicRows
end

section
/- PartWeight -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ]
  {E I : K[X]} {s r : ℕ} {p : τ → ℕ} {d : ι → ℕ}

def partWeight (F : K[X]) (t₀ A₁ k : ℕ) (c : K) (C₀ E I : K[X]) (T : Finset K[X]) (a : ℕ) (p : τ → ℕ)
    (d : ι → ℕ) (i : K[X] × K[X]) (x : K[X]) : ℂ :=
  if i ∈ T ×ˢ products E I p then
    (∑ v ∈ draws E I d, (trimmed F t₀ A₁ k c C₀ E i.1 (∏ j, v j) i.2 a x:ℂ)) /
      ((draws E I d ×ˢ T).card*(products E I p).card:ℂ) else 0

theorem part_sum (F : K[X]) (t₀ A₁ k : ℕ) (c : K) (C₀ E I : K[X]) (T : Finset K[X]) (a : ℕ) (p : τ → ℕ)
    (d : ι → ℕ) (U : Finset (K[X] × K[X])) (hu : T ×ˢ products E I p ⊆ U) (x : K[X]) :
    trimMean F t₀ A₁ k c C₀ E I T a p d x = ∑ i ∈ U, partWeight F t₀ A₁ k c C₀ E I T a p d i x := by
  simp only [partWeight,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hu,←sum_div,
    trimMean,meanPool,trimTotal,pool,Nat.cast_sum,sum_product]
  congr 1
  rw [sum_comm (s := draws E I d) (t := T)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem part_shift [CharP K 3] (F : K[X]) (t₀ A₁ k : ℕ) (c : K) (C₀ E I : K[X]) (T : Finset K[X]) (a : ℕ)
    (p : τ → ℕ) (d : ι → ℕ) (i : K[X] × K[X]) (x z : K[X]) :
    partWeight F t₀ A₁ k c C₀ E I T a p d i (x + i.1*i.2^2*z^3) = partWeight F t₀ A₁ k c C₀ E I T a p d i x := by
  simp only [partWeight,trimmed_shift]

end
end CubicRows
end

section
/- PartColumn -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical ComplexConjugate
variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ]
  {E I F : K[X]} {c : K} {s r m u v y : ℕ} {p : τ → ℕ} {d : ι → ℕ}

def partColumn (F : K[X]) (t₀ A₁ k : ℕ) (c : K) (C₀ : IndexPair K → K[X]) (I : K[X]) (T : K[X] → Finset K[X])
    (a : ℕ) (p : τ → ℕ) (d : ι → ℕ) (W : K[X] → ℝ)
    (χ : IndexPair K → K[X] → ℂ) (i r : IndexPair K) (x : K[X]) :=
  partWeight F t₀ A₁ k c (C₀ r) r.1 I (T r.1) a p d i x * cellSign c C₀ W χ r x

theorem split_part (t₀ A₁ k : ℕ) (m : ℕ) (c : K) (A C₀ : IndexPair K → K[X]) (I F : K[X])
    (T : K[X] → Finset K[X]) (a : ℕ) (p : τ → ℕ) (d : ι → ℕ)
    (W : K[X] → ℝ) (b : K[X] → K[X] → ℂ) (χ : IndexPair K → K[X] → ℂ)
    (r : IndexPair K) (U : Finset (IndexPair K)) (hu : T r.1 ×ˢ products r.1 I p ⊆ U) :
    weightedSign m c r.1 r.2 (A r) (C₀ r) F b W (trimMean F t₀ A₁ k c (C₀ r) r.1 I (T r.1) a p d) (χ r) =
      ∑ i ∈ U, ∑ x ∈ V K m, adjusted F b (leftKey A r x).1 (leftKey A r x).2 *
        partColumn F t₀ A₁ k c C₀ I T a p d W χ i r x := by
  rw [sum_comm,weightedSign]
  refine sum_congr rfl fun x _ => ?_
  rw [part_sum F t₀ A₁ k _ _ _ _ _ _ _ _ U hu x,sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold partColumn cellSign summand leftKey
  dsimp only
  rw [mul_add r.2,←mul_assoc r.2]
  ac_rfl

end
end CubicRows
end

section
/- PartOrbit -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical ComplexConjugate
variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ] [CharP K 3]
  {E I F : K[X]} {c : K} {s r m u v y w : ℕ} {p : τ → ℕ} {d : ι → ℕ}

def partCost (F : K[X]) (t₀ A₁ k : ℕ) (R : Finset (IndexPair K)) (m w : ℕ) (c : K)
    (A C₀ : IndexPair K → K[X]) (I : K[X]) (T : K[X] → Finset K[X])
    (a : ℕ) (p : τ → ℕ) (d : ι → ℕ) (W : K[X] → ℝ)
    (χ : IndexPair K → K[X] → ℂ) (i : IndexPair K) :=
  let H := fun z : Point K => partWeight F t₀ A₁ k c (C₀ z.1) z.1.1 I (T z.1.1) a p d i z.2
  let G := fun z : Point K => cellSign c C₀ W χ z.1 z.2
  ∑ z ∈ twins (R ×ˢ V K m) (pointKey A), ‖H z.1‖*‖H z.2‖*
    ‖∑ b ∈ V K w, G (across i b z.1)*conj (G (across i b z.2))‖

theorem part_orbit (t₀ A₁ k : ℕ) (R : Finset (IndexPair K)) (A C₀ : IndexPair K → K[X])
    (hr : ∀ z ∈ R, RowData c F m u v y z.1 z.2 (A z) (C₀ z))
    (I : K[X]) (T : K[X] → Finset K[X]) (a : ℕ) (p : τ → ℕ) (d : ι → ℕ)
    (W : K[X] → ℝ) (χ : IndexPair K → K[X] → ℂ)
    (t : IndexPair K → ℂ) (ht : ∀ z, ‖t z‖ ≤ 1) {i : IndexPair K}
    (hi : i ∈ primes K s ×ˢ M K r) (hw : s+2*r+3*w ≤ m+2) :
    (Fintype.card K:ℝ)^w * (∑ b ∈ M K (u+m) ×ˢ M K u,
      ‖sectionSum R (V K m) (leftKey A) (partColumn F t₀ A₁ k c C₀ I T a p d W χ) t i b‖^2) ≤
    partCost F t₀ A₁ k R m w c A C₀ I T a p d W χ i := by
  let H := fun z : Point K => partWeight F t₀ A₁ k c (C₀ z.1) z.1.1 I (T z.1.1) a p d i z.2
  let G := fun z : Point K => cellSign c C₀ W χ z.1 z.2
  let U := fun z : Point K => t z.1 * H z
  have he : ∀ b ∈ V K w, ∀ x, U (across i b x) = U x := by
    intro b _ x
    simp only [U,across,H,part_shift]
  have hl (z) (hz : z ∈ R ×ˢ V K m) : pointKey A z ∈ M K (u+m) ×ˢ M K u :=
    key_inside (hr _ (mem_product.mp hz).1) (mem_product.mp hz).2
  have hm := orbit_moment _ _ (V K w) (pointKey A) (across i) hl
    (across_mem R hi hw) (fun b _ => across_inj i b) (fun b _ => across_key A i b) U G he
  rw [V_card,Nat.cast_pow] at hm
  have hu (z : Point K) : ‖U z‖ ≤ ‖H z‖ := by
    unfold U
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ht _)
  refine le_trans (le_of_eq ?_) (hm.trans ?_)
  · simp only [sectionSum,partColumn,U,H,G,pointKey,mul_assoc]
    rfl
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
    (mul_le_mul (hu _) (hu _) (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
end
end CubicRows
end
