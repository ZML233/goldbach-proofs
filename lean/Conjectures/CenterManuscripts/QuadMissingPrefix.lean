import Mathlib

import Conjectures.CenterManuscripts.QuadCanonicalClassification
import Conjectures.CenterManuscripts.QuadCompletion

/- Taoyu Zhu, Linear Diophantine quadruples for an arithmetic progression,
   cb90d9b7bb, Appendix on the first missing root.
   The base-pair and congruence arguments below are adapted from
   ustc-major's QuadCanonicalClassification in goldbach-proofs (34755fb6c,
   Apache-2.0).  Here we keep the common row factor and do not impose
   coprimality of the offset and step. -/
namespace SquareWindow
def modulus (m : ℤ) : ℤ := if 2 ∣ m then 16*m else m
def dataOK (m h g : ℤ) : Prop :=
  (m % 2 = 1 ∨ 8 ∣ m) ∧ 2 ∣ h-g ∧ (2 ∣ m → 8 ∣ h-g) ∧
    (modulus m ∣ (h-g)*(h-9*g) ∨ modulus m ∣ (9*h-g)*(h-g))
def necessary (m b : ℤ) : Prop :=
  ∃ g n h : ℤ, 0 < g ∧ 0 < n ∧ m=g*n ∧ b=g*h ∧ dataOK n h g

theorem dvd_common_of_coprime {d m a b : ℤ} (h : IsCoprime a b)
    (ha : d ∣ m*a) (hb : d ∣ m*b) : d ∣ m := by
  obtain ⟨x,y,he⟩ := h
  have hh := dvd_add (ha.mul_left x) (hb.mul_left y)
  convert hh using 1
  linear_combination -m * he

private theorem coprime_sub_sq (u v : ℤ) (h : IsCoprime u v) :
    IsCoprime (u-v) (u^2) := by
  obtain ⟨a,b,hab⟩ := h
  refine IsCoprime.pow_right (n := 2) ⟨-b,a+b,?_⟩
  linear_combination hab

private theorem coprime_add_sq (u v : ℤ) (h : IsCoprime u v) :
    IsCoprime (u+v) (u^2) := by
  obtain ⟨a,b,hab⟩ := h
  refine IsCoprime.pow_right (n := 2) ⟨b,a-b,?_⟩
  linear_combination hab

private theorem int_square_mod_two (a : ℤ) : a^2 % 2 = a % 2 := by
  have he : a % 2 ≡ a [ZMOD 2] := Int.emod_emod ..
  have he' := he.pow 2
  change ((a % 2)^2) % 2 = a^2 % 2 at he'
  have h : a % 2=0 ∨ a % 2=1 := by omega
  rcases h with ha | ha <;> rw [ha] at he' ⊢ <;> norm_num at he' ⊢ <;> omega

private theorem odd_square_mod_eight (a : ℤ) (h : a % 2=1) : a^2 % 8 = 1 := by
  have he : a % 8 ≡ a [ZMOD 8] := Int.emod_emod ..
  have he' := he.pow 2
  change ((a % 8)^2) % 8 = a^2 % 8 at he'
  have hh : a % 8=1 ∨ a % 8=3 ∨ a % 8=5 ∨ a % 8=7 := by omega
  rcases hh with ha | ha | ha | ha <;> rw [ha] at he' <;> norm_num at he' <;> omega

private theorem eight_dvd_of_two_dvd (u v : ℤ) (huv : IsCoprime u v)
    (h : 2 ∣ u^2-v^2) : 8 ∣ u^2-v^2 := by
  have he : v^2 ≡ u^2 [ZMOD 2] := Int.modEq_iff_dvd.mpr h
  change v^2 % 2=u^2 % 2 at he
  rw [int_square_mod_two, int_square_mod_two] at he
  have ho : u % 2=1 := by
    by_contra hh
    have hu : (2:ℤ) ∣ u := by omega
    have hv : (2:ℤ) ∣ v := by omega
    have h1 := dvd_common_of_coprime (m := 1) huv (by simpa using hu) (by simpa using hv)
    norm_num at h1
  have hv : v % 2=1 := he.trans ho
  apply Int.modEq_iff_dvd.mp
  change v^2 % 8=u^2 % 8
  rw [odd_square_mod_eight v hv,odd_square_mod_eight u ho]

private theorem coprime_eight_three : IsCoprime (8:ℤ) 3 := ⟨-1,3,by decide⟩

private theorem coprime_two_of_odd (u : ℤ) (h : u % 2=1) : IsCoprime (2:ℤ) u :=
  ⟨(1-u)/2,1,by omega⟩

private theorem odd_pair_of_even_difference (u v : ℤ) (huv : IsCoprime u v)
    (h : 2 ∣ u^2-v^2) : u % 2=1 ∧ v % 2=1 := by
  have he : v^2 ≡ u^2 [ZMOD 2] := Int.modEq_iff_dvd.mpr h
  change v^2 % 2=u^2 % 2 at he
  rw [int_square_mod_two,int_square_mod_two] at he
  have ho : u % 2=1 := by
    by_contra hh
    have hu : (2:ℤ)∣u := by omega
    have hv : (2:ℤ)∣v := by omega
    have h1 := dvd_common_of_coprime (m:=1) huv (by simpa using hu) (by simpa using hv)
    norm_num at h1
  exact ⟨ho,he.trans ho⟩


lemma local_test (m h g u v B f : ℤ)
    (par : 2 ∣ h-g) (hc : IsCoprime u v)
    (hf : f=1 ∨ f=3) (hfm : u^2-v^2=f*m) (hfdiv : f∣u-2*v)
    (heq : f^2*(h*u^2-2*m*B)=g*(u-2*v)^2) : dataOK m h g := by
  have hdiff : u^2-v^2=(u-v)*(u+v) := by ring
  have hf0 : f≠0 := by rcases hf with rfl|rfl <;> decide
  have hfl : f∣3 := by rcases hf with rfl|rfl <;> decide
  have hup : f∣u+v := by convert dvd_add hfdiv (hfl.mul_right v) using 1; ring
  obtain ⟨t,ht⟩ := hup
  have hmt : m=(u-v)*t := by
    apply mul_left_cancel₀ hf0
    rw [hdiff,ht] at hfm
    linear_combination -hfm
  let E := 4-f
  let z := E*u-2*t
  have hfz : f*z=u-2*v := by
    dsimp [z,E]
    rcases hf with h | h
    · rw [h] at ht ⊢
      linear_combination 2*ht
    · rw [h] at ht ⊢
      linear_combination 2*ht
  have hZ : h*u^2-2*m*B=g*z^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hf0)
    rw [← hfz] at heq
    linear_combination heq
  let L : ℤ := if 2∣m then 4 else 1
  have hL4 : L∣4 := by dsimp [L]; split <;> decide
  have hA : IsCoprime (u-v) (u^2) := coprime_sub_sq u v hc
  have hB : IsCoprime t (u^2) := (coprime_add_sq u v hc).of_isCoprime_of_dvd_left ⟨f,by rw [ht,mul_comm]⟩
  have haux : (m % 2=1 ∨ 8∣m) ∧ IsCoprime L (u^2) ∧ L*(u-v)∣2*m ∧ L*t∣2*m := by
    by_cases hm2 : 2∣m
    · have delta2 : 2∣u^2-v^2 := by rw [hfm]; exact hm2.mul_left _
      obtain ⟨huo,hvo⟩ := odd_pair_of_even_difference u v hc delta2
      have ha2 : 2∣u-v := by omega
      have ht2 : 2∣t := by rcases hf with h|h <;> rw [h] at ht <;> omega
      have h8Δ := eight_dvd_of_two_dvd u v hc delta2
      have h8m : 8∣m := by
        rw [hfm] at h8Δ
        rcases hf with rfl|rfl
        · simpa using h8Δ
        · exact coprime_eight_three.dvd_of_dvd_mul_left h8Δ
      have heL : L=4 := ite_eq_left hm2
      refine ⟨Or.inr h8m,?_,?_,?_⟩
      · rw [heL]
        exact (coprime_two_of_odd u huo).pow (m:=2) (n:=2)
      · obtain ⟨t',ht'⟩ := ht2
        refine ⟨t',?_⟩
        rw [heL,hmt,ht']
        ring
      · obtain ⟨a,ha⟩ := ha2
        refine ⟨a,?_⟩
        rw [heL,hmt,ha]
        ring
    · have heL : L=1 := ite_eq_right hm2
      refine ⟨Or.inl (by omega),?_,?_,?_⟩
      · rw [heL]; exact isCoprime_one_left
      · exact ⟨2*t,by rw [heL,hmt]; ring⟩
      · exact ⟨2*(u-v),by rw [heL,hmt]; ring⟩
  obtain ⟨hpar,hL,ha2m,ht2m⟩ := haux
  have ha : L*(u-v)∣f^2*h-g := by
    apply (hL.mul_left hA).dvd_of_dvd_mul_right
    have hh₁ := ha2m.mul_right (f^2*B)
    have hh₂ := (mul_dvd_mul_right hL4 (u-v)).mul_right (g*v)
    convert dvd_sub hh₁ hh₂ using 1
    linear_combination heq
  have ht' : L*t∣h-E^2*g := by
    apply (hL.mul_left hB).dvd_of_dvd_mul_right
    have hh₁ := ht2m.mul_right B
    have hh₂ := (mul_dvd_mul_right hL4 t).mul_right (g*(E*u-t))
    convert dvd_sub hh₁ hh₂ using 1
    dsimp [z] at hZ
    linear_combination hZ
  have hprod := mul_dvd_mul ha ht'
  have hel : (L*(u-v))*(L*t) = (if 2∣m then 16*m else m) := by
    by_cases h2 : 2∣m <;> simp only [L,h2,ite_true,ite_false] <;> rw [hmt] <;> ring
  rw [hel] at hprod

  refine ⟨hpar,par,?_,?_⟩
  · intro h2
    have hL' : L = 4 := ite_eq_left h2
    have hv' : 2 ∣ u-v := by
      have hh := odd_pair_of_even_difference u v hc (by rw [hfm]; exact h2.mul_left _)
      omega
    have h8 : (8:ℤ) ∣ h-E^2*g := by
      have he : 2 ∣ t := by rcases hf with rfl|rfl <;> omega
      apply dvd_trans _ ht'
      rw [hL']
      omega
    dsimp [E] at h8
    rcases hf with rfl|rfl <;> norm_num at h8 <;> omega
  rcases hf with rfl|rfl
  · left
    simpa [modulus,E] using hprod
  · right
    simpa [modulus,E] using hprod

end SquareWindow
namespace SquareWindow

lemma row (m b u v B D : ℤ) (hm : 0 < m)
    (hΔ : 0 < u^2-v^2) (hc : IsCoprime u v)
    (hT : (u^2-v^2)^2*(b*u^2-2*m*B)=(m*(u-2*v))^2)
    (hU : (u^2-v^2)^2*(b*v^2-2*m*D)=(m*(2*u-v))^2) :
    necessary m b := by
  let Δ := u^2-v^2
  change 0 < Δ at hΔ
  change Δ^2*(b*u^2-2*m*B)=(m*(u-2*v))^2 at hT
  change Δ^2*(b*v^2-2*m*D)=(m*(2*u-v))^2 at hU
  obtain ⟨N,f,g,hN,c,hfm,hgm⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left m hΔ.ne')
  let n : ℤ := N
  have hn : 0 < n := by unfold n; exact_mod_cast hN
  change Δ = f * n at hfm
  change m = g * n at hgm
  have hf : 0 < f := pos_of_mul_pos_left (by rwa [← hfm]) hn.le
  have hg : 0 < g := pos_of_mul_pos_left (by rwa [← hgm]) hn.le
  have hfg : IsCoprime f g := Int.isCoprime_iff_nat_coprime.mpr c
  have aux (s t : ℤ) (e : Δ^2*t=(m*s)^2) :
      f ∣ s ∧ f^2*t = g^2*s^2 := by
    rw [hfm,hgm] at e
    have h : f^2*t = g^2*s^2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hn.ne')
      linear_combination e
    have d : f^2 ∣ g^2*s^2 := ⟨_,h.symm⟩
    exact ⟨(Int.pow_dvd_pow_iff two_ne_zero).mp ((hfg.pow (m:=2) (n:=2)).dvd_of_dvd_mul_left d),h⟩
  obtain ⟨hL,eL⟩ := aux _ _ hT
  obtain ⟨hR,eR⟩ := aux _ _ hU
  have fu : f ∣ 3*u := by convert dvd_sub (hR.mul_left (2:ℤ)) hL using 1; ring
  have fv : f ∣ 3*v := by convert dvd_sub hR (hL.mul_left (2:ℤ)) using 1; ring
  have hf3 := dvd_common_of_coprime hc fu fv
  have hfc : f=1 ∨ f=3 := by
    have hh := Int.le_of_dvd (by decide : (0:ℤ)<3) hf3
    interval_cases f <;> first | decide | exact False.elim ((by decide : ¬ (2:ℤ) ∣ 3) hf3)
  have div (i w s : ℤ) (e : f^2*(b*i^2-2*m*w)=g^2*s^2) : g ∣ b*i^2 := by
    apply (hfg.symm.pow_right (n:=2)).dvd_of_dvd_mul_left
    refine ⟨g*s^2+f^2*2*n*w,?_⟩
    rw [hgm] at e
    linear_combination e
  obtain ⟨h,hb⟩ := dvd_common_of_coprime (hc.pow (m:=2) (n:=2)) (div u B _ eL) (div v D _ eR)
  have eq (i w s : ℤ) (e : f^2*(b*i^2-2*m*w)=g^2*s^2) :
      f^2*(h*i^2-2*n*w)=g*s^2 := by
    apply mul_left_cancel₀ hg.ne'
    rw [hb,hgm] at e
    linear_combination e
  have e1 := eq u B _ eL
  have e2 := eq v D _ eR
  have par (i j w : ℤ) (e : f^2*(h*i^2-2*n*w)=g*(i-2*j)^2) :
      (2:ℤ) ∣ (f^2*h-g)*i^2 := by
    refine ⟨f^2*n*w + 2*g*j*(j-i),?_⟩
    linear_combination e
  have he2 : f^2*(h*v^2-2*n*D)=g*(v-2*u)^2 := by linear_combination e2
  have hpar := dvd_common_of_coprime (hc.pow (m:=2) (n:=2)) (par u v B e1) (par v u D he2)
  have h2 : 2 ∣ h-g := by rcases hfc with rfl|rfl <;> norm_num at hpar <;> omega
  exact ⟨g,n,h,hg,hn,hgm,hb,local_test n h g u v B f h2 hc hfc hfm hL e1⟩
end SquareWindow
namespace SquareWindow
open OrdinaryQuadruple CanonicalQuadruple
private theorem positive_square (A C r : ℤ) (ha : 0<A) (hcop : IsCoprime A C) (h : A*C=r^2) :
    ∃ u : ℤ, 0<u ∧ A=u^2 := by
  obtain ⟨z,hz | hz⟩ := Int.sq_of_isCoprime hcop h
  · by_cases ep : 0<z
    · exact ⟨z,ep,hz⟩
    · refine ⟨-z, ?_, by simpa using hz⟩
      have hn : z≠0 := by
        intro e
        simp [e] at hz
        omega
      omega
  · nlinarith [sq_nonneg z]

private theorem base_to_criterion (m b A B C D r : ℤ) (hm : 0 < m)
    (hC : 0 < C) (hAC : C < A) (hcop : IsCoprime A C)
    (h₂ : A*C=r^2)
    (hT : (A-C)^2*(b*A-2*m*B)=m^2*(A+4*C-4*r))
    (hU : (A-C)^2*(b*C-2*m*D)=m^2*(4*A+C-4*r)) :
    necessary m b := by
  obtain ⟨u,hu,hAu⟩ := positive_square A C r (hC.trans hAC) hcop h₂
  obtain ⟨v0,hv0,hCv0⟩ := positive_square C A r hC hcop.symm (mul_comm C A ▸ h₂)
  have hsq : (u*v0)^2=r^2 := by rw [mul_pow,← hAu,← hCv0,h₂]
  obtain ⟨v,hCv,hrv,hv⟩ : ∃ v : ℤ, C=v^2 ∧ r=u*v ∧ v≠0 := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with e | e
    · exact ⟨v0,hCv0,e.symm,hv0.ne'⟩
    · exact ⟨-v0,by simpa using hCv0,by simpa using (congrArg Neg.neg e).symm,neg_ne_zero.mpr hv0.ne'⟩
  have huv : IsCoprime u v := by
    obtain ⟨x,y,e⟩ := hcop
    rw [hAu,hCv] at e
    exact ⟨x*u,y*v,by linear_combination e⟩
  have hvu : v^2<u^2 := by rwa [hAu,hCv] at hAC
  rw [hAu,hCv,hrv] at hT hU
  exact row m b u v B D hm (by omega) huv (by linear_combination hT) (by linear_combination hU)

theorem row_of_solution (m b : ℤ) (hm : 0 < m) (h : Solution (2*m) b) :
    necessary m b := by
  obtain ⟨A,B,hA,hAB,hG,hR⟩ := h
  have hc : CoefficientQuadruple (2*m) b A B := by
    refine ⟨hA,hAB,?_⟩
    intro i j hij
    obtain ⟨R,hR'⟩ := hR i j hij
    exact edge_coefficients (hA i) (hA j) R hR'
  obtain ⟨A',B',hAp,habs,hc'⟩ := normalize_signs hc
  obtain ⟨i,j,r,l,a,c,rfl,rfl,hn,h₂,h₁,_,_,hα,hβ,hspan⟩ :=
    select_integer_pair m b hm.ne' A' B' hAp hc'
  let g : ℕ := Int.gcd (A' a) (A' c)
  have hga : (g:ℤ)∣A' a := Int.gcd_dvd_left ..
  have hgc : (g:ℤ)∣A' c := Int.gcd_dvd_right ..
  have hgr : (g:ℤ)∣r := (Int.pow_dvd_pow_iff two_ne_zero).mp (by
    rw [pow_two,← h₂]; exact mul_dvd_mul hga hgc)
  have hgm : (g:ℤ)∣2*m := by
    have hh := dvd_sub (hgr.mul_left (2*l))
      (dvd_add (hga.mul_right (B' c)) (hgc.mul_right (B' a)))
    convert hh using 1
    linear_combination h₁
  have hg1 : g=1 := hG g hgm (fun t => by
    rw [← habs t]
    exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (hspan g hga hgc hgr t)))
  have hcop : IsCoprime (A' a) (A' c) := Int.isCoprime_iff_gcd_eq_one.mpr hg1
  rcases lt_or_gt_of_ne hn with hh | hh
  · apply base_to_criterion m b (A' c) (B' c) (A' a) (B' a) r hm (hAp a) hh hcop.symm
      (by rwa [mul_comm])
    · linear_combination hβ
    · linear_combination hα
  · exact base_to_criterion m b (A' a) (B' a) (A' c) (B' c) r hm (hAp c) hh hcop h₂ hα hβ


def Q (m : ℕ) (b : ℤ) := Solution (2*(m:ℤ)) b
def good (m t : ℕ) := ∀ z : ℕ, 1 ≤ z → z ≤ t → Q m ((z:ℤ)^2)
lemma rowNat {m z : ℕ} (hm : 0 < m) (h : Q m ((z:ℤ)^2)) :
    ∃ g n : ℕ, ∃ b : ℤ, 0 < g ∧ 0 < n ∧ m=g*n ∧ (z:ℤ)^2=g*b ∧
      dataOK n b g := by
  obtain ⟨g,n,b,hg,hn,e,eq,t⟩ := row_of_solution m _ (by exact_mod_cast hm) h
  refine ⟨g.toNat, n.toNat, b, by omega, by omega, ?_, ?_, ?_⟩
  · apply Int.ofNat_inj.mp
    rw [Nat.cast_mul,Int.toNat_of_nonneg hg.le,Int.toNat_of_nonneg hn.le,e]
  · rwa [Int.toNat_of_nonneg hg.le]
  · rwa [Int.toNat_of_nonneg hg.le,Int.toNat_of_nonneg hn.le]
end SquareWindow
namespace SquareWindow
open CanonicalQuadruple Polynomial
noncomputable section

def lin (a b : ℤ) : ℤ[X] := C a * X + C b
def arr (u v r : ℤ) : Fin 4 → ℤ := ![u,v,u+v-2*r,u+v+2*r]

lemma six {R : Type} [CommRing R] (p : Fin 4 → R) (U : R)
    (h01 : ∃ w, p 0 * p 1 + U = w^2)
    (h02 : ∃ w, p 0 * p 2 + U = w^2)
    (h03 : ∃ w, p 0 * p 3 + U = w^2)
    (h12 : ∃ w, p 1 * p 2 + U = w^2)
    (h13 : ∃ w, p 1 * p 3 + U = w^2)
    (h23 : ∃ w, p 2 * p 3 + U = w^2) :
    ∀ i j, i < j → ∃ w, p i * p j + U = w^2 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num at h <;> assumption

set_option maxHeartbeats 850000 in
lemma build (d b u v r x y s k : ℤ)
    (hn : ∀ i, arr u v r i ≠ 0)
    (hi : Function.Injective (arr u v r))
    (hc : IsCoprime u v)
    (ha : u*v=r^2) (hb : u*y+v*x+d=2*r*s) (he : x*y+b=s^2)
    (hk : 2*(u-v)*(x-y)-3*d=2*(u-v)*k) (hl : (x-y)^2-3*b=k^2) :
    Solution d b := by
  let F := lin u x
  let G := lin v y
  let T := lin r s
  let U := lin d b
  have base : F*G+U=T^2 := by
    calc
      _ = C (u*v)*X^2+C (u*y+v*x+d)*X+C (x*y+b) := by
        simp only [F,G,U,lin,map_add,map_mul]; ring
      _ = _ := by rw [ha,hb,he]; simp only [T,lin,map_pow,map_mul,map_ofNat]; ring
  obtain ⟨h1,h2,h3,h4,h5⟩ :=
    Conjectures.CenterManuscripts.QuadCompletion ℤ[X] F G U T base.symm
  have last : (F+G-2*T)*(F+G+2*T)+U=(lin (u-v) k)^2 := by
    rw [mul_comm, h5]
    calc
      _ = C (u-v)^2*X^2+C (2*(u-v)*(x-y)-3*d)*X+C ((x-y)^2-3*b) := by
        simp only [F,G,U,lin,map_sub,map_mul,map_pow,map_ofNat]; ring
      _ = _ := by rw [hk,hl]; simp only [lin,map_mul,map_ofNat,map_pow]; ring
  let p : Fin 4 → ℤ[X] := ![F,G,F+G-2*T,F+G+2*T]
  have pe (i : Fin 4) : lin (arr u v r i) (arr x y s i) = p i := by
    fin_cases i <;> simp [p,arr,F,G,T,lin] <;> ring
  have pairs (i j : Fin 4) (h : i < j) : ∃ R, p i * p j + U = R^2 := by
    refine six p U ?_ ?_ ?_ ?_ ?_ ?_ i j h
    all_goals simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact ⟨T,base⟩
    · exact ⟨F-T,h2⟩
    · exact ⟨F+T,h1⟩
    · exact ⟨G-T,h4⟩
    · exact ⟨G+T,h3⟩
    · exact ⟨lin (u-v) k,last⟩
  refine ⟨arr u v r,arr x y s,hn,fun _ _ e => hi (congrArg Prod.fst e),?_,?_⟩
  · intro g _ h
    have hv : g ∣ v.natAbs := h 1
    have hu : g ∣ u.natAbs := h 0
    exact Nat.eq_one_of_dvd_coprimes (Int.isCoprime_iff_nat_coprime.mp hc) hu hv
  intro i j hij
  change ∃ R, lin (arr u v r i) (arr x y s i) * lin (arr u v r j) (arr x y s j) + U = R^2
  rw [pe,pe]
  rcases lt_or_gt_of_ne hij with h|h
  · exact pairs i j h
  · rw [mul_comm]
    exact pairs j i h

lemma slopes (v : ℤ) (hv : 0 < v) :
    let u := (2*v+1)^2
    let w := (2*v-1)^2
    let r := 1-4*v^2
    (∀ i, arr u w r i ≠ 0) ∧ Function.Injective (arr u w r) ∧ IsCoprime u w := by
  dsimp
  have cp : IsCoprime (2*v+1) (2*v-1) := ⟨1-v,v,by ring⟩
  have h1 : 0 < (2*v-1)^2 := by exact sq_pos_of_ne_zero (by omega)
  have h2 : (2*v-1)^2 < (2*v+1)^2 := by nlinarith
  have h3 : (2*v+1)^2 < 16*v^2 := by nlinarith
  have h4 : 4 < (2*v+1)^2 := by nlinarith
  have h5 : (2*v-1)^2 ≠ 4 := by
    by_cases h : v=1
    · subst v; decide
    nlinarith [show 2 ≤ v by omega]
  have eq : arr ((2*v+1)^2) ((2*v-1)^2) (1-4*v^2) =
      ![(2*v+1)^2,(2*v-1)^2,16*v^2,4] := by
    funext i; fin_cases i <;> simp [arr] <;> ring
  rw [eq]
  refine ⟨?_,?_,cp.pow⟩
  · intro i;fin_cases i <;> norm_num <;> omega
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num <;> omega

lemma uniform (g v : ℤ) (hv : 0 < v) :
    Solution (16*g*v) (g^2) ∧ Solution (16*g*v) ((3*g)^2) := by
  obtain ⟨ha,hi,hc⟩ := slopes v hv
  constructor
  · exact build _ _ _ _ _ (g*(1-2*v)) (g*(-1-2*v)) (2*v*g) (-g) ha hi hc
      (by ring) (by ring) (by ring) (by ring) (by ring)
  · exact build _ _ _ _ _ (g*(2*v+3)) (g*(2*v-3)) (-2*v*g) (3*g) ha hi hc
      (by ring) (by ring) (by ring) (by ring) (by ring)

lemma special : Q 1120 ((8:ℤ)^2) ∧ Q 3360 ((8:ℤ)^2) := by
  constructor
  · exact build _ _ 121 16 44 3 (-16) 4 (-13)
      (by decide) (by decide) (by rw [Int.isCoprime_iff_gcd_eq_one]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact build _ _ 676 361 494 4 (-15) (-2) (-13)
      (by decide) (by decide) (by rw [Int.isCoprime_iff_gcd_eq_one]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)

lemma sufficient {m z : ℕ} (hm : 0 < m) (h : 8*z ∣ 3*m) : Q m ((z:ℤ)^2) := by
  by_cases h3 : 3 ∣ z
  · obtain ⟨g,rfl⟩ := h3
    rw [show 8*(3*g)=3*(8*g) by ring] at h
    obtain ⟨v,e⟩ := (mul_dvd_mul_iff_left (by decide : (3:ℕ)≠0)).mp h
    have hv : 0 < (v:ℤ) := by exact_mod_cast Nat.pos_of_mul_pos_left (e ▸ hm : 0 < 8*g*v)
    unfold Q
    rw [e]
    push_cast
    convert (uniform g v hv).2 using 1
    ring
  have hc : Nat.Coprime 3 (8*z) := Nat.Coprime.mul_right (by decide)
    ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3)
  obtain ⟨v,e⟩ := hc.symm.dvd_of_dvd_mul_left h
  have hv : 0 < (v:ℤ) := by exact_mod_cast Nat.pos_of_mul_pos_left (e ▸ hm : 0 < 8*z*v)
  unfold Q
  rw [e]
  push_cast
  convert (uniform z v hv).1 using 1
  ring
end
end SquareWindow
namespace SquareWindow
open CanonicalQuadruple

lemma first {m : ℕ} (hm : 0 < m) (h : Q m 1) :
    1 < m ∧ (m % 2 = 1 ∨ 8 ∣ m) := by
  obtain ⟨ha,hb,_⟩ := canonical_for_offset m 1 (by exact_mod_cast hm) isCoprime_one_right h
  omega

lemma first_two {m t : ℕ} (hm : 0 < m) (ht : 2 ≤ t) (h : good m t) : 16 ∣ m := by
  have hh := first hm (by simpa using h 1 le_rfl (by omega))
  obtain ⟨g,n,b,hg,_,he,eb,hn,hp,_⟩ := rowNat hm (h 2 (by decide) ht)
  have gd : g ∣ 4 := Int.natCast_dvd_natCast.mp ⟨b,by norm_num at eb ⊢;exact eb⟩
  have h4 : g ≤ 4 := Nat.le_of_dvd (by decide) gd
  have e : g=2 := by
    interval_cases g <;> norm_num at eb hp <;> omega
  subst g
  omega

lemma reject_first : ¬ Q 1120 ((9:ℤ)^2) := by
  intro h
  have h0 := canonical_for_offset 1120 (9^2) (by decide)
    (by rw [Int.isCoprime_iff_gcd_eq_one]; decide) h
  have e := h0.2.2
  revert e
  decide

lemma reject_second : ¬ Q 3360 ((11:ℤ)^2) := by
  intro h
  have h0 := canonical_for_offset 3360 (11^2) (by decide)
    (by rw [Int.isCoprime_iff_gcd_eq_one]; decide) h
  have e := h0.2.2
  revert e
  decide

def below (m q : ℕ) := ∀ z, 1 ≤ z → z < q → 8*z ∣ 3*m
def gap (m q : ℕ) := 3 ≤ q ∧ below m q ∧ ¬ 8*q ∣ 3*m
def allDiv (m t : ℕ) := ∀ z, 1 ≤ z → z ≤ t → 8*z ∣ 3*m

lemma least_gap {m t : ℕ} (hm : 16 ∣ m) (h : ¬ allDiv m t) :
    ∃ q, q ≤ t ∧ gap m q := by
  classical
  unfold allDiv at h
  push Not at h
  let q := Nat.find h
  obtain ⟨hq,hqt,hn⟩ := Nat.find_spec h
  change 1 ≤ q at hq
  change q ≤ t at hqt
  change ¬8*q ∣ 3*m at hn
  refine ⟨q,hqt,?_,?_,hn⟩
  · by_contra! e
    interval_cases q <;> norm_num at hn <;> omega
  intro z hz hzq
  by_contra e
  exact Nat.find_min h hzq ⟨hz,by omega,e⟩

lemma prime_power {m q : ℕ} (hm : 16 ∣ m) (h : gap m q) :
    ∃ p k : ℕ, p.Prime ∧ q = p^k := by
  obtain ⟨a,ha⟩ : 8 ∣ 3*m := by omega
  obtain ⟨hq,hb,hn⟩ := h
  have en : ¬ q ∣ a := fun hd => hn (by rw [ha];exact mul_dvd_mul_left _ hd)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at en
  push Not at en
  obtain ⟨p,k,hp,hd,hnd⟩ := en
  refine ⟨p,k,hp,?_⟩
  have hle := Nat.le_of_dvd (show 0 < q by omega) hd
  by_contra e
  have he := hb (p^k) (pow_pos hp.pos k) (by omega)
  rw [ha] at he
  exact hnd (Nat.dvd_of_mul_dvd_mul_left (by decide) he)

lemma even_power {m q : ℕ} (hm : 16 ∣ m) (h : gap m q) (he : 2 ∣ q) :
    ∃ k : ℕ, q = 2^k := by
  obtain ⟨p,k,hp,eq⟩ := prime_power hm h
  rw [eq] at he
  have ep : 2 = p := (Nat.dvd_prime hp).mp (Nat.prime_two.dvd_of_dvd_pow he) |>.resolve_left (by decide)
  exact ⟨k,ep ▸ eq⟩

lemma gdiv {m q g : ℕ} (hm : 16 ∣ m) (h : gap m q)
    (hd : g ∣ q^2) (hn : ¬q ∣ g) : g ∣ q := by
  obtain ⟨p,k,hp,rfl⟩ := prime_power hm h
  rw [← pow_mul] at hd
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  exact Nat.pow_dvd_pow p (le_of_not_ge fun he => hn (Nat.pow_dvd_pow p he))

end SquareWindow
namespace SquareWindow

lemma pow_cancel {z x : ℤ} (k : ℕ) (hz : ¬ 2 ∣ z) (h : (2:ℤ)^k ∣ z*x) : (2:ℤ)^k ∣ x := by
  have c : IsCoprime (2:ℤ) z := ⟨(1-z)/2,1,by omega⟩
  exact (c.pow_left (m:=k)).dvd_of_dvd_mul_left h

lemma distribute {s x y : ℤ} (k : ℕ) (hs : s ≠ 0) (hx : s ∣ x) (hy : s ∣ y)
    (h : ¬ (2*s ∣ x ∧ 2*s ∣ y)) (hd : s*s*2^k ∣ x*y) :
    s*2^k ∣ x ∨ s*2^k ∣ y := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  rw [mul_mul_mul_comm s a s b] at hd
  have ht := (mul_dvd_mul_iff_left (mul_ne_zero hs hs)).mp hd
  by_cases ha : 2 ∣ a
  · have hb : ¬ 2 ∣ b := fun e => h (by rw [mul_comm 2 s];exact ⟨mul_dvd_mul_left _ ha,mul_dvd_mul_left _ e⟩)
    exact Or.inl (mul_dvd_mul_left _ (pow_cancel k hb (mul_comm a b ▸ ht)))
  exact Or.inr (mul_dvd_mul_left _ (pow_cancel k ha ht))

lemma big_sq {x y : ℤ} {k : ℕ} (hy : 0 < y) (hx : y < x)
    (ox : ¬2 ∣ x) (oy : ¬2 ∣ y) (hd : 16 * 2^k ∣ x^2-y^2) :
    8 * 2^k ≤ x+y := by
  have e : (2:ℤ)*2*2^(k+2) ∣ (x-y)*(x+y) := by
    rw [show (x-y)*(x+y)=x^2-y^2 by ring, pow_add,show (2:ℤ)*2*(2^k*2^2)=16*2^k by ring]
    exact hd
  have h := distribute (k+2) (by decide : (2:ℤ) ≠ 0)
    (show 2 ∣ x-y by omega) (show 2 ∣ x+y by omega) (by omega) e
  rw [pow_add] at h
  rcases h with h|h
  · have := Int.le_of_dvd (show 0 < x-y by omega) h
    omega
  · have := Int.le_of_dvd (show 0 < x+y by omega) h
    omega

def F (d : ℤ) (b : Bool) :=
  if b then (d^2-1)*(d^2-9) else (9*d^2-1)*(d^2-1)

lemma no_odd (k : ℕ) (d : ℤ) (hd : 3 < d) (hle : d ≤ 2*2^k) (ho : ¬ 2 ∣ d) :
    ∀ b, ¬ 128*2^k ∣ F d b := by
  have hd8 : 8 ∣ d^2-1 := by
    obtain ⟨a,e⟩ : ∃ a : ℤ, d=2*a+1 := ⟨d/2,by omega⟩
    obtain ⟨w,hw⟩ : (2:ℤ) ∣ a*(a+1) := by
      by_cases ha : 2 ∣ a
      · exact ha.mul_right _
      exact (show 2 ∣ a+1 by omega).mul_left _
    exact ⟨w,by rw [e];linear_combination 4*hw⟩
  have hy : ¬ 16*2^k ∣ d^2-1 := by
    intro h
    have := big_sq (k:=k) (x:=d) (y:=1) (by decide) (by omega) ho (by decide) (by simpa using h)
    omega
  intro b h
  cases b with
  | true =>
    have e : (8:ℤ)*8*2^(k+1) ∣ (d^2-1)*(d^2-9) := by
      rw [show (8:ℤ)*8*2^(k+1) = 128*2^k by ring];exact h
    have t := distribute _ (by decide : (8:ℤ) ≠ 0) hd8
      (show 8 ∣ d^2-9 by omega) (by omega) e
    rw [show (8:ℤ)*2^(k+1)=16*2^k by ring] at t
    have := big_sq (k:=k) (x:=d) (y:=3) (by decide) hd ho (by decide)
      (by norm_num;exact t.resolve_left hy)
    omega
  | false =>
    have e : (8:ℤ)*8*2^(k+1) ∣ (9*d^2-1)*(d^2-1) := by
      rw [show (8:ℤ)*8*2^(k+1) = 128*2^k by ring];exact h
    have t := distribute _ (by decide : (8:ℤ) ≠ 0)
      (show 8 ∣ 9*d^2-1 by omega) hd8 (by omega) e
    rw [show (8:ℤ)*2^(k+1)=16*2^k by ring] at t
    have := big_sq (k:=k) (x:=3*d) (y:=1) (by decide) (by omega) (by omega) (by decide)
      (by rw [mul_pow];norm_num;exact t.resolve_right hy)
    omega

lemma reduce_product {n g b d : ℤ} (h : dataOK n b g) (e : b=g*d^2) :
    ∃ i, modulus n ∣ g^2*F d i := by
  rcases h.2.2.2 with t|t
  · refine ⟨true,?_⟩
    rw [e] at t
    convert t using 1
    simp only [F,ite_true]
    ring
  · refine ⟨false,?_⟩
    rw [e] at t
    convert t using 1
    simp [F]
    ring

lemma cast_square {g d q : ℕ} {b : ℤ} (hg : 0 < g) (e : q = g*d)
    (hb : (q:ℤ)^2=g*b) : b=(g:ℤ)*(d:ℤ)^2 := by
  apply mul_left_cancel₀ (by exact_mod_cast hg.ne' : (g:ℤ)≠0)
  rw [← hb,e,Nat.cast_mul]
  ring

lemma odd_gap {m q : ℕ} (hm : 16 ∣ m) (h : gap m q)
    (sol : Q m ((q:ℤ)^2)) (hmp : 0 < m) (ho : ¬ 2 ∣ q) : False := by
  obtain ⟨g,n,b,hg,hn,em,eb,hdata⟩ := rowNat hmp sol
  have gd : g ∣ q^2 := by
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_pow]
    exact ⟨b,eb⟩
  have go : ¬ 2 ∣ g := fun e => ho (Nat.prime_two.dvd_of_dvd_pow (e.trans gd))
  have gcp := Nat.prime_two.coprime_iff_not_dvd.mpr go
  have hd : 8 ∣ n := (gcp.pow_left 3).dvd_of_dvd_mul_left (by rw [← em]; omega)
  have nq : ¬q ∣ 3*g := by
    intro e
    exact h.2.2 (by rw [em,show 3*(g*n)=n*(3*g) by ring]; exact mul_dvd_mul hd e)
  obtain ⟨d,ed⟩ := gdiv hm h gd (fun eq => nq (eq.mul_left _))
  have do' : ¬ 2 ∣ d := fun hd' => ho (ed ▸ hd'.mul_left g)
  have hd3 : ¬ d ∣ 3 := fun h3 => nq (by rw [ed,mul_comm 3 g]; exact mul_dvd_mul_left g h3)
  have hq := h.1
  have dp : 0 < d := Nat.pos_of_mul_pos_left (ed ▸ (by omega : 0 < q))
  have d3 : 3 < d := by
    by_contra! e
    interval_cases d <;> omega
  let k := Nat.log 2 (q-1)
  have hk : 2^k ≤ q-1 := Nat.pow_log_le_self _ (by omega)
  have hle : d ≤ 2*2^k := by
    have eq : q-1 < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
    have dd : d ≤ q := Nat.le_of_dvd (by omega) ⟨g,ed.trans (mul_comm _ _)⟩
    rw [pow_succ] at eq
    omega
  have ht := h.2.1 (2^k) (by exact pow_pos (by decide : (0:ℕ)<2) k) (by omega)
  have divn : 8*2^k ∣ n := by
    have c := (Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬ 2 ∣ 3*g by omega)).pow_left (3+k)
    rw [pow_add] at c
    exact c.dvd_of_dvd_mul_left (by rwa [mul_assoc 3 g n,←em])
  obtain ⟨i,hi⟩ := reduce_product hdata (cast_square hg ed eb)
  rw [modulus,ite_eq_left (by omega : (2:ℤ) ∣ n)] at hi
  have tt : (2:ℤ)^(7+k) ∣ (g:ℤ)^2*F d i := by
    apply dvd_trans _ hi
    rw [pow_add,show (2:ℤ)^7 * 2^k = 16*(8*2^k) by ring]
    exact mul_dvd_mul_left _ (by exact_mod_cast divn)
  have go2 : ¬ (2:ℤ) ∣ (g:ℤ)^2 := by
    exact_mod_cast (fun he => go (Nat.prime_two.dvd_of_dvd_pow he) : ¬ 2 ∣ g^2)
  have out := pow_cancel (7+k) go2 tt
  rw [pow_add] at out
  exact no_odd k d (by exact_mod_cast d3) (by exact_mod_cast hle) (by exact_mod_cast do') i out
end SquareWindow
namespace SquareWindow
def oddTests (q u : ℕ) := ∀ z, 0 < z → z < q → ¬2 ∣ z → z ∣ 3*u

lemma even_shape {m q k : ℕ} (h : gap m q) (he : 2 ∣ q) (eq : q = 2^k) :
    ∃ u, m=4*q*u ∧ ¬2 ∣ u ∧ oddTests q u := by
  obtain ⟨a,ea⟩ := he
  have hq := h.1
  have t := h.2.1 a (by omega) (by omega)
  rw [show 8*a=4*q by omega] at t
  have hc : Nat.Coprime (4*q) 3 := by
    rw [eq]
    exact Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left k (by decide))
  obtain ⟨u,eu⟩ := hc.dvd_of_dvd_mul_left t
  refine ⟨u,eu,?_,?_⟩
  · rintro ⟨r,er⟩
    exact h.2.2 ⟨3*r,by rw [eu,er];ring⟩
  intro z hz hzq ho
  have hz' := h.2.1 z hz hzq
  have d : z ∣ 4*q*(3*u) := by
    rw [eu,show 3*(4*q*u)=4*q*(3*u) by ring] at hz'
    exact dvd_trans (dvd_mul_left z 8) hz'
  have cz := (Nat.prime_two.coprime_iff_not_dvd.mpr ho).symm
  have c : Nat.Coprime z (4*q) := by
    rw [eq]
    exact Nat.Coprime.mul_right (cz.pow_right 2) (cz.pow_right k)
  exact c.dvd_of_dvd_mul_left d

lemma intcp {m n : ℕ} (h : Nat.Coprime m n) : IsCoprime (m:ℤ) (n:ℤ) :=
  Int.isCoprime_iff_nat_coprime.mpr (by simpa)

lemma small_options {u : ℕ} (hu : 35 ∣ u) (hd : u ∣ 105) : u=35 ∨ u=105 := by
  obtain ⟨a,rfl⟩ := hu
  have h : 35*a ∣ 35*3 := hd
  have h3 := Nat.dvd_of_mul_dvd_mul_left (by decide) h
  have h' := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp h3
  omega

lemma odd_part {q k u : ℕ} {b : ℤ} (hq : 3 ≤ q) (eq : q = 2^k)
    (ou : ¬2 ∣ u) (tests : oddTests q u) (eb : (q:ℤ)^2=(↑(4*q):ℤ)*b)
    (dt : dataOK u b (4*q)) : q=8 ∧ (u=35 ∨ u=105) := by
  have hq0 : (q:ℤ) ≠ 0 := by omega
  have h4 : (q:ℤ)=4*b := by
    apply mul_left_cancel₀ hq0
    push_cast at eb
    linear_combination eb
  have h8 : 8 ∣ q := by
    have := dt.2.1
    omega
  have h5 : 5 ∣ u := by have := tests 5 (by decide) (by omega) (by decide);omega
  have h7 : 7 ∣ u := by have := tests 7 (by decide) (by omega) (by decide);omega
  have h35 : 35 ∣ u := by omega
  have cp : IsCoprime (u:ℤ) (q:ℤ) := intcp (by
    rw [eq];exact (Nat.prime_two.coprime_iff_not_dvd.mpr ou).symm.pow_right k)
  have cb : IsCoprime (u:ℤ) (b^2) :=
    (cp.of_isCoprime_of_dvd_right ⟨4,by rw [h4,mul_comm]⟩).pow_right
  have c16 : (4:ℤ)*q = 16*b := by omega
  have hc := dt.2.2.2
  rw [modulus,ite_eq_right (by omega : ¬(2:ℤ) ∣ u), c16] at hc
  have hopt : u=35 ∨ u=105 := by
    rcases hc with hh|hh
    · rw [show (b-16*b)*(b-9*(16*b))=2145*b^2 by ring] at hh
      have bad : u ∣ 2145 := by exact_mod_cast cb.dvd_of_dvd_mul_right hh
      exact False.elim ((by decide : ¬(35:ℕ) ∣ 2145) (h35.trans bad))
    · rw [show (9*b-16*b)*(b-16*b)=105*b^2 by ring] at hh
      exact small_options h35 (by exact_mod_cast cb.dvd_of_dvd_mul_right hh)
  have hle : q ≤ 11 := by
    by_contra! h
    have := tests 11 (by decide) h (by decide)
    omega
  exact ⟨by omega,hopt⟩

lemma test_false {d u : ℕ} (hd : 2 ≤ d) (h : 6*d+1 ∣ 3*u)
    (hdv : (u:ℤ) ∣ F d false) : False := by
  let z := 6*d+1
  have hc : Nat.Coprime z 3 := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
    (show ¬3 ∣ z by dsimp [z];omega) |>.symm
  have hzu := hc.dvd_of_dvd_mul_left h
  have t := (Int.natCast_dvd_natCast.mpr hzu).trans hdv
  let x := (d:ℤ)
  have h105 : (z:ℤ) ∣ 105 := by
    have h1 := t.mul_left (144:ℤ)
    have h2 : (z:ℤ) ∣ (z:ℤ)*(216*x^3-36*x^2-234*x+39) := dvd_mul_right ..
    convert dvd_sub h1 h2 using 1
    simp [F,x,z]
    ring
  have h35 : z ∣ 35 := hc.dvd_of_dvd_mul_left
    (show z ∣ 3*35 by exact_mod_cast h105)
  have hle : z ≤ 35 := Nat.le_of_dvd (by decide) h35
  dsimp [z] at hle h35
  have : d ≤ 5 := by omega
  interval_cases d <;> exact (by decide : ¬ _ ∣ (35:ℕ)) h35

lemma test_true {d u : ℕ} (hd : 2 ≤ d) (h3 : ¬3 ∣ d) (h : 2*d+3 ∣ 3*u)
    (hdv : (u:ℤ) ∣ F d true) : False := by
  let z := 2*d+3
  have hc : Nat.Coprime z 3 := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
    (show ¬3 ∣ z by dsimp [z];omega) |>.symm
  have hzu := hc.dvd_of_dvd_mul_left h
  have t := (Int.natCast_dvd_natCast.mpr hzu).trans hdv
  let x := (d:ℤ)
  have h135 : (z:ℤ) ∣ 135 := by
    have h1 := t.mul_left (16:ℤ)
    have h2 : (z:ℤ) ∣ (z:ℤ)*(8*x^3-12*x^2-62*x+93) := dvd_mul_right ..
    convert dvd_sub h2 h1 using 1
    simp [F,x,z]
    ring
  have h5 : z ∣ 5 := (hc.pow_right 3).dvd_of_dvd_mul_left
    (show z ∣ 3^3*5 by exact_mod_cast h135)
  have hle : z ≤ 5 := Nat.le_of_dvd (by decide) h5
  dsimp [z] at hle
  omega
end SquareWindow
namespace SquareWindow

lemma even_part {q k u g n : ℕ} {b : ℤ}
    (hq : 3 ≤ q) (eq : q = 2^k) (ou : ¬2 ∣ u)
    (tests : oddTests q u) (hg : 0 < g) (em : g*n=4*q*u)
    (cg : Nat.Coprime g u) (en : 2 ∣ n)
    (eb : (q:ℤ)^2=g*b) (dt : dataOK n b g) : False := by
  have hd : 8 ∣ n := by have := dt.1;omega
  obtain ⟨r,er⟩ := hd
  have e : (g*2)*r=q*u := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < (4:ℕ))
    calc
      _ = g*n := by rw [er];ring
      _ = _ := by rw [em];ring
  have cpu := Nat.prime_two.coprime_iff_not_dvd.mpr ou
  obtain ⟨a,ea⟩ := (cg.mul_left cpu).dvd_of_dvd_mul_right
    (show g * 2 ∣ q*u from ⟨r,e.symm⟩)
  let d := 2*a
  have ed : q = g*d := by rw [ea,mul_assoc]
  have de : 2 ∣ d := ⟨a,rfl⟩
  have dh : 2 ≤ d := Nat.le_of_dvd (Nat.pos_of_mul_pos_left (ed ▸ (by omega : 0<q))) de
  have hb := cast_square hg ed eb
  have c8 : 8 ∣ g := by
    have t := dt.2.2.1 (by omega)
    rw [hb] at t
    have t' : (2:ℤ)^3 ∣ ((d:ℤ)^2-1)*g := by
      convert t using 1 <;> ring
    have ho : ¬(2:ℤ) ∣ (d:ℤ)^2-1 := by
      have : (2:ℤ) ∣ (d:ℤ)^2 := dvd_pow (by exact_mod_cast de) (by decide)
      omega
    exact_mod_cast pow_cancel 3 ho t'
  have dl : 8*d ≤ q := by
    rw [ed]
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd hg c8)
  obtain ⟨i,h⟩ := reduce_product dt hb
  have un : u ∣ n := by
    have hn : n = 4*d*u := by
      apply Nat.eq_of_mul_eq_mul_left hg
      rw [em,ed];ring
    exact ⟨4*d,hn.trans (mul_comm _ _)⟩
  have tu : (u:ℤ) ∣ modulus n := by
    have tu := Int.natCast_dvd_natCast.mpr un
    unfold modulus
    split
    · exact tu.mul_left _
    exact tu
  have uf : (u:ℤ) ∣ F d i := ((intcp cg.symm).pow_right).dvd_of_dvd_mul_left (tu.trans h)
  cases i with
  | false => exact test_false dh (tests _ (by omega) (by omega) (by omega)) uf
  | true =>
    have h3 : ¬3 ∣ d := by
      intro hc
      have t : 3 ∣ 2^k := by rw [← eq,ed];exact hc.mul_left _
      exact (by decide : ¬(3:ℕ) ∣ 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow t)
    exact test_true dh h3 (tests _ (by omega) (by omega) (by omega)) uf

lemma exceptional {m q : ℕ} (hmp : 0 < m) (hm : 16 ∣ m) (h : gap m q)
    (sol : Q m ((q:ℤ)^2)) : q=8 ∧ (m=1120 ∨ m=3360) := by
  have ev : 2 ∣ q := by by_contra t;exact odd_gap hm h sol hmp t
  obtain ⟨k,eq⟩ := even_power hm h ev
  obtain ⟨u,eu,ou,tests⟩ := even_shape h ev eq
  obtain ⟨g,n,b,hg,hn,em,eb,dt⟩ := rowNat hmp sol
  have e : g*n=4*q*u := em.symm.trans eu
  have gd : g ∣ q^2 := Int.natCast_dvd_natCast.mp ⟨b,by rw [Nat.cast_pow,eb]⟩
  have cpu := Nat.prime_two.coprime_iff_not_dvd.mpr ou
  have cg : Nat.Coprime g u := Nat.Coprime.of_dvd_left gd (by
    rw [eq];exact (cpu.pow_left k).pow_left 2)
  by_cases en : 2 ∣ n
  · exact (even_part h.1 eq ou tests hg e cg en eb dt).elim
  have cpn := Nat.prime_two.coprime_iff_not_dvd.mpr en
  have cn : Nat.Coprime (4*q) n := by
    rw [eq];exact Nat.Coprime.mul_left (cpn.pow_left 2) (cpn.pow_left k)
  have eg : g=4*q := Nat.dvd_antisymm
    (cg.dvd_of_dvd_mul_right ⟨n,e.symm⟩) (cn.dvd_of_dvd_mul_right ⟨u,e⟩)
  have et : n = u := Nat.eq_of_mul_eq_mul_left hg (by rw [e,eg])
  subst n
  subst g
  rw [Nat.cast_mul,Nat.cast_ofNat] at dt
  obtain ⟨he,hu⟩ := odd_part h.1 eq ou tests eb dt
  refine ⟨he,?_⟩
  rcases hu with rfl|rfl <;> rw [eu,he] <;> decide

lemma prefix_iff (m t : ℕ) (hm : 0 < m) (ht : 2 ≤ t) :
    good m t ↔ allDiv m t ∨ (m=1120 ∧ t=8) ∨ (m=3360 ∧ 8 ≤ t ∧ t ≤ 10) := by
  constructor
  · intro h
    by_cases a : allDiv m t
    · exact Or.inl a
    have hd := first_two hm ht h
    obtain ⟨q,hq,g⟩ := least_gap hd a
    have h3 := g.1
    obtain ⟨rfl,e⟩ := exceptional hm hd g (h q (by omega) hq)
    right
    rcases e with rfl|rfl
    · left
      exact ⟨rfl, by by_contra! h8;exact reject_first (h 9 (by decide) (by omega))⟩
    · right
      exact ⟨rfl,hq, by by_contra! h10;exact reject_second (h 11 (by decide) (by omega))⟩
  rintro (h|⟨rfl,rfl⟩|⟨rfl,_,ht'⟩) z hz hzt
  · exact sufficient hm (h z hz hzt)
  · interval_cases z <;> first | exact sufficient hm (by decide) | exact special.1
  · have : z ≤ 10 := by omega
    interval_cases z <;> first | exact sufficient hm (by decide) | exact special.2
end SquareWindow

theorem Conjectures.CenterManuscripts.QuadMissingPrefix : (by
  classical
  exact let Q := fun (m : ℕ) (b : ℤ) => ∃ A B : Fin 4 → ℤ, (∀ i, A i ≠ 0) ∧ Function.Injective (fun i => (A i,B i)) ∧ (∀ g : ℕ, g ∣ 2*m → (∀ i, g ∣ (A i).natAbs) → g = 1) ∧ (∀ i j, i ≠ j → ∃ R : Polynomial ℤ, (Polynomial.C (A i)*Polynomial.X + Polynomial.C (B i)) * (Polynomial.C (A j)*Polynomial.X + Polynomial.C (B j)) + (Polynomial.C (2*(m:ℤ))*Polynomial.X + Polynomial.C b) = R^2); let good := fun (m t : ℕ) => ∀ z : ℕ, 1 ≤ z → z ≤ t → Q m ((z:ℤ)^2); ∀ m t : ℕ, 0 < m → 2 ≤ t → (good m t ↔ (∀ z : ℕ, 1 ≤ z → z ≤ t → 8*z ∣ 3*m) ∨ (m = 1120 ∧ t = 8) ∨ (m = 3360 ∧ 8 ≤ t ∧ t ≤ 10))) := by
  intro Q good m t hm ht
  have qe (n : ℕ) (b : ℤ) : Q n b ↔ SquareWindow.Q n b := by
    constructor
    · rintro ⟨A,B,hA,hi,hg,hr⟩
      exact ⟨A,B,hA,hi,fun g hd h => hg g (by exact_mod_cast hd) h,hr⟩
    · rintro ⟨A,B,hA,hi,hg,hr⟩
      exact ⟨A,B,hA,hi,fun g hd h => hg g (by exact_mod_cast hd) h,hr⟩
  have e : good m t ↔ SquareWindow.good m t := by
    constructor
    · exact fun h z hz hzt => (qe _ _).mp (h z hz hzt)
    · exact fun h z hz hzt => (qe _ _).mpr (h z hz hzt)
  exact e.trans (SquareWindow.prefix_iff m t hm ht)
