import Conjectures.TwinPrimes.F3bgcTwoSidedCofactorDeletion.Ramanujan

/-
SPDX-License-Identifier: Apache-2.0
Fourth moment expansion and the local conditions on common primes.
-/
noncomputable section
open Polynomial Finset
open scoped Classical ComplexConjugate

namespace Cofactor
open FlatThree

abbrev Ix := Fin 4
abbrev Label := Option Ix
abbrev Slot := R × R
abbrev Pack := Ix → Slot
abbrev Vec := Ix → R
abbrev Wt := Ix → R → ℂ
abbrev Labeling := Label → ℕ

variable {n s m a b v H k j : ℕ} {P Q A B D S T g h f z p : R}
variable {x : Pack} {G t : Vec} {y : R → R} {α : R → ℂ} {β : Wt} {i l : Ix}

def other (G : Vec) (i : Ix) := ∏ j ∈ univ.erase i, G j
def blocks (a H : ℕ) := Fintype.piFinset (fun _ : Ix => slots a H)
def base (x : Pack) (i : Ix) := (x i).1
def den (x : Pack) := ∏ i, base x i
def num (x : Pack) := ∑ i, other (base x) i * (x i).2

theorem other_mul (G : Vec) (i : Ix) : G i * other G i = ∏ j, G j :=
  mul_prod_erase _ _ (mem_univ _)
theorem other_dvd (G : Vec) (i : Ix) : other G i ∣ ∏ j, G j :=
  (other_mul G i) ▸ dvd_mul_left _ _
theorem pos_dvd (G : Vec) (i : Ix) : G i ∣ ∏ j, G j := dvd_prod_of_mem _ (mem_univ _)
theorem dvd_other (G : Vec) (h : i ≠ l) : G i ∣ other G l :=
  dvd_prod_of_mem _ (mem_erase.mpr ⟨h,mem_univ _⟩)

theorem other_mon (hg : ∀ i, (G i).Monic) (i : Ix) : (other G i).Monic :=
  monic_prod_of_monic _ _ fun j _ => hg j

theorem all_mon (hg : ∀ i, (G i).Monic) : (∏ i, G i).Monic :=
  monic_prod_of_monic _ _ fun j _ => hg j

theorem other_mul_map (G t : Vec) (i : Ix) :
    other (fun i => G i * t i) i = other G i * other t i := prod_mul_distrib

theorem other_as_div (hg : ∀ i, (G i).Monic) (i : Ix) :
    (∏ j, G j) / G i = other G i := by
  rw [← other_mul G i,div_mul_cancel (hg i)]

theorem bl : x ∈ blocks a H ↔ ∀ i, x i ∈ slots a H := Fintype.mem_piFinset

theorem bx (hx : x ∈ blocks a H) (i : Ix) : base x i ∈ M a :=
  (sl.mp (bl.mp hx i)).1
theorem bm (hx : x ∈ blocks a H) (i : Ix) : (base x i).Monic := (mMem.mp (bx hx i)).1
theorem bt (hx : x ∈ blocks a H) (i : Ix) : (x i).2 ∈ V H :=
  (sl.mp (bl.mp hx i)).2.2
theorem bn (hx : x ∈ blocks a H) (i : Ix) : (x i).2 ≠ 0 :=
  (sl.mp (bl.mp hx i)).2.1

theorem den_mem (hx : x ∈ blocks a H) : den x ∈ M (4*a) := by
  refine mMem.mpr ⟨all_mon (bm hx),?_⟩
  rw [den,natDegree_prod_of_monic _ _ (fun i _ => bm hx i)]
  simp [fun i => (mMem.mp (bx hx i)).2,Ix]

theorem den_mon (hx : x ∈ blocks a H) : (den x).Monic := all_mon (bm hx)

theorem other_deg (hx : x ∈ blocks a H) (i : Ix) : (other (base x) i).natDegree = 3*a := by
  have h := (mMem.mp (den_mem hx)).2
  rw [den,← other_mul _ i,(bm hx i).natDegree_mul (other_mon (bm hx) i),
    (mMem.mp (bx hx i)).2] at h
  omega

theorem num_mem (hx : x ∈ blocks a H) : num x ∈ V (3*a+H) := by
  have h (i : Ix) : other (base x) i * (x i).2 ∈ V (3*a+H) :=
    vMul (other_deg hx i).le (bt hx i) le_rfl
  rw [num,Fin.sum_univ_four]
  exact vAdd (vAdd (vAdd (h _) (h _)) (h _)) (h _)

theorem block_card (a H : ℕ) : ((blocks a H).card:ℝ) ≤ q (4*(a:ℤ)+4*H) := by
  rw [blocks,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,Nat.cast_pow]
  refine (pow_le_pow_left₀ (by positivity) (slotsCard a H) 4).trans ?_
  rw [qpow,qiff]
  omega

def negslot (u : Slot) : Slot := (u.1,-u.2)

theorem negslot_mem {u : Slot} (hu : u ∈ slots a H) : negslot u ∈ slots a H := by
  obtain ⟨h₁,h₂,h₃⟩ := sl.mp hu
  exact sl.mpr ⟨h₁,neg_ne_zero.mpr h₂,vNeg' h₃⟩

theorem negslot_twice (u : Slot) : negslot (negslot u) = u := by simp [negslot]

theorem ss_mem {u : Slot} (hu : u ∈ slots a H) : u ∈ EEFR.MS a ×ˢ EEFR.NZ H := by
  obtain ⟨h₁,h₂,h₃⟩ := sl.mp hu
  exact mem_product.mpr ⟨EEFR.mem_MS.mpr (mMem.mp h₁),mem_filter.mpr
    ⟨EEFR.mem_VS_of_natDegree_lt (vLt h₃ h₂),h₂⟩⟩

def fold4 (x : Pack) := ((x 0,x 1),(negslot (x 2),negslot (x 3)))

theorem fold4_inj : Function.Injective fold4 := by
  intro x t h
  have e : x 0 = t 0 ∧ x 1 = t 1 ∧ x 2 = t 2 ∧ x 3 = t 3 := by
    simp only [fold4,Prod.mk.injEq] at h
    exact ⟨h.1.1,h.1.2,Function.LeftInverse.injective negslot_twice h.2.1,
      Function.LeftInverse.injective negslot_twice h.2.2⟩
  funext i
  fin_cases i
  · exact e.1
  · exact e.2.1
  · exact e.2.2.1
  exact e.2.2.2

theorem num_four (x : Pack) :
    num x = EEFR.UU (fold4 x).1 * EEFR.PP (fold4 x).2 -
      EEFR.UU (fold4 x).2 * EEFR.PP (fold4 x).1 := by
  have he (i : Ix) : other (base x) i = ∏ j, if j = i then 1 else base x j := by
    rw [← prod_erase_mul _ _ (mem_univ i),ite_eq_left rfl,mul_one]
    exact prod_congr rfl fun j hj => (ite_eq_right (mem_erase.mp hj).1).symm
  simp only [num,he,Fin.sum_univ_four,Fin.prod_univ_four,fold4,EEFR.UU,EEFR.PP,negslot,base]
  norm_num
  ring

theorem blocks_diag (hs : Budget n s) (ha : a ≤ n) (hh : H ≤ a) :
    (((blocks a H).filter (fun x => num x = 0)).card:ℝ) ≤ q (2*(a:ℤ)+2*H+10*s) := by
  refine le_trans ?_ (hs.diag ha hh)
  norm_cast
  refine card_le_card_of_injOn fold4 ?_ fold4_inj.injOn
  intro x hx
  obtain ⟨h,hx⟩ := mem_filter.mp hx
  have he (i : Ix) := bl.mp h i
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨ss_mem (he _),ss_mem (he _)⟩,
    mem_product.mpr ⟨ss_mem (negslot_mem (he _)),ss_mem (negslot_mem (he _))⟩⟩,?_⟩
  exact sub_eq_zero.mp ((num_four x).symm.trans hx)

def freq (P z : R) (u : Slot) := ψ P (z*u.2*iv P u.1)
def weight (H : ℕ) (D : R) (y : R → R) (β : Wt) (x : Pack) :=
  ∏ i, amp H D y (β i) (x i)

def spin (α : R → ℂ) (i : Ix) (A : R) :=
  if i.val < 2 then α A else conj (α A)

def point (H : ℕ) (D : R) (y : R → R) (α : R → ℂ) (P z : R) (u : Slot) :=
  if IsCoprime u.1 P then amp H D y α u * freq P z u else (0:ℂ)

theorem omega_neg (H : ℕ) (f : R) : ω H (-f) = conj (ω H f) := by
  simp only [ω,coeff_neg]
  exact AddChar.map_neg_eq_conj _ _

theorem point_conj (H : ℕ) (D : R) (y : R → R) (α : R → ℂ) (P z : R) (u : Slot) :
    point H D y (fun A => conj (α A)) P z (negslot u) = conj (point H D y α P z u) := by
  unfold point negslot
  dsimp
  split
  · simp only [amp,freq,omega_neg,mul_neg,neg_mul,ψ_neg,map_mul]
  exact (map_zero _).symm

theorem wave_conj (a H : ℕ) (D : R) (y : R → R) (α : R → ℂ) (P z : R) :
    wave a H D y (fun A => conj (α A)) P z = conj (wave a H D y α P z) := by
  change ∑ u ∈ slots a H, point H D y (fun A => conj (α A)) P z u =
    conj (∑ u ∈ slots a H, point H D y α P z u)
  rw [map_sum]
  symm
  exact sum_bij' (fun u _ => negslot u) (fun u _ => negslot u)
    (fun _ h => negslot_mem h) (fun _ h => negslot_mem h) (fun u _ => negslot_twice u)
    (fun u _ => negslot_twice u) (fun u _ => (point_conj _ _ _ _ _ _ u).symm)

theorem four_waves (a H : ℕ) (D : R) (y : R → R) (α : R → ℂ) (P z : R) :
    (↑(‖wave a H D y α P z‖^4):ℂ) = ∏ i, wave a H D y (spin α i) P z := by
  rw [Complex.ofReal_pow,Fin.prod_univ_four]
  change _ = wave a H D y α P z * wave a H D y α P z *
    wave a H D y (fun A => conj (α A)) P z * wave a H D y (fun A => conj (α A)) P z
  rw [wave_conj,show (4:ℕ) = 2*2 by rfl,pow_mul,← Complex.mul_conj']
  ring

theorem prod_guard {pr : Ix → Prop} [DecidablePred pr] (w : Ix → ℂ) :
    (∏ i, if pr i then w i else 0) = if ∀ i, pr i then ∏ i, w i else 0 := by
  split
  next h => exact prod_ite_of_true (fun i _ => h i) _ _
  next h =>
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem den_cop : IsCoprime (den x) P ↔ ∀ i, IsCoprime (x i).1 P := by
  simp only [den,base,IsCoprime.prod_left_iff,mem_univ,true_implies]

theorem point_prod (x : Pack) (H : ℕ) (D : R) (y : R → R) (β : Wt) (P z : R) :
    (∏ i, point H D y (β i) P z (x i)) = weight H D y β x *
      (if IsCoprime (den x) P then ∏ i, freq P z (x i) else 0) := by
  simp only [point,weight,prod_guard,den_cop,prod_mul_distrib,mul_ite,mul_zero]

theorem wave_expand (a H : ℕ) (D : R) (y : R → R) (α : R → ℂ) (P z : R) :
    (↑(‖wave a H D y α P z‖^4):ℂ) =
      ∑ x ∈ blocks a H, weight H D y (spin α) x *
        (if IsCoprime (den x) P then ∏ i, freq P z (x i) else 0) := by
  rw [four_waves]
  change (∏ i, ∑ u ∈ slots a H, point H D y (spin α i) P z u) = _
  rw [prod_univ_sum (fun _ : Ix => slots a H) (fun i u => point H D y (spin α i) P z u)]
  exact sum_congr rfl fun _ _ => point_prod _ _ _ _ _ _ _

theorem psi_sum (P : R) (t : Vec) : ψ P (∑ i, t i) = ∏ i, ψ P (t i) := by
  rw [Fin.sum_univ_four,Fin.prod_univ_four,ψ_add,ψ_add,ψ_add]

theorem prod_iv (hc : IsCoprime (∏ i, G i) P) (i : Ix) :
    red P (iv P (G i)) = red P (iv P (∏ i, G i)) * red P (other G i) := by
  rw [← map_mul]
  symm
  apply riv (hc.of_isCoprime_of_dvd_left (pos_dvd G i))
  rw [← map_mul,mul_assoc,mul_comm (other G i),other_mul,map_mul,ri hc]

theorem freq_prod (hc : IsCoprime (den x) P) (z : R) :
    (∏ i, freq P z (x i)) = ψ P (num x * (z*iv P (den x))) := by
  rw [num,sum_mul,psi_sum]
  refine prod_congr rfl fun i _ => ?_
  apply ψ_r
  simp only [map_mul,den]
  have hi := prod_iv (G := base x) hc i
  rw [show red P (iv P (x i).1) = _ from hi]
  ring

theorem freq_sum (hp : P.Monic) (x : Pack) :
    (∑ z ∈ U P, if IsCoprime (den x) P then ∏ i, freq P z (x i) else 0) =
      if IsCoprime (den x) P then ∑ z ∈ U P, ψ P (num x*z) else 0 := by
  by_cases h : IsCoprime (den x) P
  · simp only [h,ite_true,freq_prod h]
    exact mul_perm hp (iv_cop h) (fun z => ψ P (num x*z))
      (fun u v huv => ψ_r (by rw [map_mul,map_mul,huv]))
  simp [h]

theorem wave_formula (a H v : ℕ) (D : R) (y : R → R) (α : R → ℂ) :
    (q (-(v:ℤ)):ℂ) * ↑(∑ P ∈ M v, ∑ z ∈ U P, ‖wave a H D y α P z‖^4) =
      ∑ x ∈ blocks a H, weight H D y (spin α) x * RC (den x) (num x) v := by
  simp only [Complex.ofReal_sum,wave_expand]
  have he (P : R) (hp : P ∈ M v) :
      (∑ z ∈ U P, ∑ x ∈ blocks a H, weight H D y (spin α) x *
        (if IsCoprime (den x) P then ∏ i, freq P z (x i) else 0)) =
      ∑ x ∈ blocks a H, weight H D y (spin α) x *
        (if IsCoprime (den x) P then ∑ z ∈ U P, ψ P (num x*z) else 0) := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => by rw [← mul_sum,freq_sum (mMem.mp hp).1]
  rw [sum_congr rfl he,sum_comm,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [RC_eq,gr_nat,← mul_sum,mul_left_comm]

/- If a prime occurs in two denominators it divides every term of the
numerator. All the other badP primes must divide a single numerator slot. -/
theorem num_one (ha : A ∣ base x i) :
    A ∣ num x ↔ A ∣ other (base x) i * (x i).2 := by
  rw [num,← add_sum_erase _ _ (mem_univ i)]
  have h : A ∣ ∑ j ∈ univ.erase i, other (base x) j * (x j).2 :=
    dvd_sum fun j hj => dvd_mul_of_dvd_left (ha.trans
      (dvd_other _ (Ne.symm (mem_erase.mp hj).1))) _
  exact dvd_add_left h

theorem num_two (hi : A ∣ base x i) (hj : A ∣ base x l) (hil : i ≠ l) :
    A ∣ num x :=
  (num_one hi).mpr (dvd_mul_of_dvd_left (hj.trans (dvd_other _ hil.symm)) _)

def fac (S : R) (x : Pack) : Label → R
  | none => S
  | some i => tailP S (base x i)

theorem fac_mon (hs : S.Monic) (hx : x ∈ blocks a H) (i : Label) : (fac S x i).Monic := by
  cases i with
  | none => exact hs
  | some i => exact (splitP hs (bm hx i)).mb

theorem fac_sup (hs : S.Monic) (hx : x ∈ blocks a H) (hd : S ∣ den x) :
    supported (den x) (∏ i, fac S x i) := by
  refine sup_fin fun i _ => sup_one ?_
  cases i with
  | none => exact hd
  | some i => exact (splitP hs (bm hx i)).dvd'.trans (pos_dvd _ _)

theorem fac_rev (hs : S.Monic) (hx : x ∈ blocks a H) :
    supported (∏ i, fac S x i) (den x) := by
  have hd₀ := dvd_prod_of_mem (fac S x) (mem_univ (none : Label))
  rw [fac] at hd₀
  have hd : S ∣ ∏ i, fac S x i := hd₀
  refine sup_fin fun i _ => ?_
  have h := splitP hs (bm hx i)
  have h' := dvd_prod_of_mem (fac S x) (mem_univ (some i))
  rw [fac] at h'
  rw [h.eq,sm_mul]
  exact ⟨sup_prod h.sup hd,sup_one h'⟩

def badP (x : Pack) := common (den x) (num x)
theorem bad_mon (x : Pack) : (badP x).Monic := common_mon _ _

theorem fac_cop (hx : x ∈ blocks a H) (i j : Label) (hij : i ≠ j) :
    IsCoprime (fac (badP x) x i) (fac (badP x) x j) := by
  have h (k : Ix) := splitP (bad_mon x) (bm hx k)
  cases i with
  | none =>
    cases j with
    | none => contradiction
    | some j => exact (h j).cop
  | some i =>
    cases j with
    | none => exact (h i).cop.symm
    | some j =>
      apply isCoprime_of_prime_dvd (fun h₀ => (h i).mb.ne_zero h₀.1)
      intro p hp hi hj
      have h₁ := hi.trans (h i).dvd'
      have h₂ := hj.trans (h j).dvd'
      have hp' : p ∣ badP x := (common_iff (den_mon hx)).mpr
        ⟨hp.squarefree,h₁.trans (pos_dvd _ _),
          num_two h₁ h₂ (fun e => hij (congrArg some e))⟩
      exact hp.irreducible.coprime_iff_not_dvd.mp
        ((h i).cop.of_isCoprime_of_dvd_left hp') hi

def cof (S : R) (e f : Labeling) (x : Pack) :=
  ∏ i, corr (fac S x i) (e i) (f i)

def reflDeg (v : ℕ) (S : R) (e f : Labeling) (x : Pack) : ℤ :=
  (num x).natDegree + 1 - (len S (num x):ℤ) - v + delta e f

def reflected (n v : ℕ) (x : Pack) (S : R) :=
  ∑ e ∈ dgrid Label n, ∑ f ∈ dgrid Label (10*n),
    (q (-debit e f):ℂ) * cof S e f x * RC (den x) (num x) (reflDeg v S e f x)

theorem rc_bad (hx : x ∈ blocks a H) (hn : num x ≠ 0) (ha : a ≤ n) (hH : H ≤ a)
    (hv : v ≤ n) :
    RC (den x) (num x) v = -reflected n v x (badP x) := by
  have hdeg := vLt (num_mem hx) hn
  rw [rc_reflect (fac_mon (bad_mon x) hx) (fac_cop hx)
    (fac_sup (bad_mon x) hx (common_left (den_mon hx) _)) (fac_rev (bad_mon x) hx)
    (den_mon hx) hn (by omega) hv,common_len (den_mon hx) hn]
  rfl

def heads (S : R) (x : Pack) (i : Ix) := headP S (base x i)
def tails (S : R) (x : Pack) (i : Ix) := tailP S (base x i)
def uniqueP (S : R) (G : Vec) (i : Ix) := tailP (other G i) S

theorem heads_mem (hs : S.Monic) (hx : x ∈ blocks a H) :
    heads S x ∈ array (fun _ => S) a := by
  refine array_mem.mpr fun i => smooth_mem.mpr ?_
  have h := splitP hs (bm hx i)
  have hd := (mMem.mp (bx hx i)).2
  exact ⟨h.ma,(natDegree_le_of_dvd h.dvd (bm hx i).ne_zero).trans hd.le,h.sup⟩

theorem heads_mon (hs : S.Monic) (hx : x ∈ blocks a H) (i : Ix) :
    (heads S x i).Monic := (splitP hs (bm hx i)).ma

theorem den_split (hs : S.Monic) (hx : x ∈ blocks a H) :
    den x = (∏ i, heads S x i) * ∏ i, tails S x i := by
  rw [den,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => (splitP hs (bm hx i)).eq

theorem other_split (hs : S.Monic) (hx : x ∈ blocks a H) (i : Ix) :
    other (base x) i = other (heads S x) i * other (tails S x) i := by
  rw [← other_mul_map]
  exact prod_congr rfl fun j _ => (splitP hs (bm hx j)).eq

theorem tails_cop (hs : S.Monic) (hx : x ∈ blocks a H) :
    IsCoprime S (∏ i, tails S x i) :=
  IsCoprime.prod_right fun i _ => (splitP hs (bm hx i)).cop

theorem heads_dvd (hs : S.Monic) (hx : x ∈ blocks a H) :
    S ∣ den x ↔ S ∣ ∏ i, heads S x i := by
  rw [den_split hs hx]
  exact ⟨(tails_cop hs hx).dvd_of_dvd_mul_right,fun h => dvd_mul_of_dvd_left h _⟩

theorem unique_mon (hs : S.Monic) (hg : ∀ i, (G i).Monic) (i : Ix) :
    (uniqueP S G i).Monic := (splitP (other_mon hg i) hs).mb
theorem unique_dvd (hs : S.Monic) (hg : ∀ i, (G i).Monic) (i : Ix) :
    uniqueP S G i ∣ S := (splitP (other_mon hg i) hs).dvd'

theorem unique_dvd_g (hs : S.Monic) (hg : ∀ i, (G i).Monic) (hd : S ∣ ∏ i, G i) (i : Ix) :
    uniqueP S G i ∣ G i := by
  have hh := (unique_dvd hs hg i).trans hd
  rw [← other_mul G i] at hh
  exact (splitP (other_mon hg i) hs).cop.symm.dvd_of_dvd_mul_right hh

theorem unique_cover (hs : S.Monic) (hg : ∀ i, (G i).Monic) (hsf : Squarefree S) (i : Ix) :
    S ∣ other G i * uniqueP S G i := by
  have hh := splitP (other_mon hg i) hs
  exact dvd_trans (dvd_of_eq hh.eq) (mul_dvd_mul
    (sf_sup (hsf.squarefree_of_dvd hh.dvd) hh.sup) (dvd_refl _))

theorem unique_square (hs : S.Monic) (hg : ∀ i, (G i).Monic) (hsf : Squarefree S)
    (hd : S ∣ ∏ i, G i) : S*S ∣ (∏ i, G i) * ∏ i, uniqueP S G i := by
  apply sf_sq hsf (dvd_mul_of_dvd_left hd _)
  intro p hp hps
  obtain ⟨i,_,hpi⟩ := prod_pick hp (hps.trans hd)
  rcases hp.dvd_or_dvd (hps.trans (unique_cover hs hg hsf i)) with h|h
  · apply dvd_mul_of_dvd_left
    rw [← other_mul G i]
    exact mul_dvd_mul hpi h
  exact mul_dvd_mul (hps.trans hd) (h.trans (pos_dvd _ i))

theorem unique_iff (hs : S.Monic) (hx : x ∈ blocks a H) (hsf : Squarefree S)
    (hd : S ∣ ∏ i, heads S x i) :
    S ∣ num x ↔ ∀ i, uniqueP S (heads S x) i ∣ (x i).2 := by
  have hg := heads_mon hs hx
  constructor
  · intro hn i
    have h₁ := (unique_dvd_g hs hg hd i).trans (splitP hs (bm hx i)).dvd
    have h₂ := (num_one h₁).mp ((unique_dvd hs hg i).trans hn)
    have h₃ : IsCoprime (uniqueP S (heads S x) i) (other (base x) i) := by
      rw [other_split hs hx]
      exact (splitP (other_mon hg i) hs).cop.symm.mul_right
        (((tails_cop hs hx).of_isCoprime_of_dvd_left (unique_dvd hs hg i)).of_isCoprime_of_dvd_right
          (other_dvd _ i))
    exact h₃.dvd_of_dvd_mul_left h₂
  intro ht
  apply dvd_sum
  intro i _
  exact (unique_cover hs hg hsf i).trans (mul_dvd_mul
    ⟨other (tails S x) i,other_split hs hx i⟩ (ht i))

theorem sieve_test (hs : S.Monic) (hx : x ∈ blocks a H) (hsf : Squarefree S) :
    (S ∣ den x ∧ S ∣ num x) ↔
    S ∣ (∏ i, heads S x i) ∧ ∀ i, uniqueP S (heads S x) i ∣ (x i).2 := by
  rw [heads_dvd hs hx]
  exact and_congr_right (unique_iff hs hx hsf)

/- One slot, and a collection of four slots indexed by fixed heads G. -/
def denomSet (a : ℕ) (U₀ g : R) := (M a).filter fun A => headP U₀ A = g
def numSet (H : ℕ) (l : R) := (Nz H).filter fun t => l ∣ t
def region (a H : ℕ) (U₀ g l : R) := denomSet a U₀ g ×ˢ numSet H l
def zones (a H : ℕ) (U₀ : R) (G : Vec) :=
  Fintype.piFinset (fun i => region a H U₀ (G i) (uniqueP U₀ G i))

def vol (a H : ℕ) (g l : R) : ℤ := a + (H:ℤ) - g.natDegree - l.natDegree
def degV (G : Vec) := (∏ i, G i).natDegree
def price (U₀ : R) (G : Vec) : ℤ :=
  (degV G:ℤ) + degV (uniqueP U₀ G) - U₀.natDegree

structure Layer (a H : ℕ) (U₀ g l : R) : Prop where
  mon : U₀.Monic
  mg : g.Monic
  ml : l.Monic
  sup : supported U₀ g
  lg : l ∣ g
  d : g.natDegree ≤ a
  e : l.natDegree < H

structure Cluster (a H : ℕ) (U₀ : R) (G : Vec) : Prop where
  mon : U₀.Monic
  sf : Squarefree U₀
  ar : G ∈ array (fun _ => U₀) a
  cov : U₀ ∣ ∏ i, G i
  small : ∀ i, (uniqueP U₀ G i).natDegree < H

variable {U₀ L : R} {u u' : Slot}
theorem Cluster.mg (c : Cluster a H U₀ G) (i : Ix) : (G i).Monic := array_monic c.ar i
theorem Cluster.ml (c : Cluster a H U₀ G) (i : Ix) : (uniqueP U₀ G i).Monic :=
  unique_mon c.mon c.mg i
theorem Cluster.layer (c : Cluster a H U₀ G) (i : Ix) :
    Layer a H U₀ (G i) (uniqueP U₀ G i) :=
  let hh := smooth_mem.mp (array_mem.mp c.ar i)
  ⟨c.mon,hh.1,c.ml i,hh.2.2,unique_dvd_g c.mon c.mg c.cov i,hh.2.1,c.small i⟩

theorem degV_eq (hg : ∀ i, (G i).Monic) : degV G = ∑ i, (G i).natDegree :=
  natDegree_prod_of_monic _ _ (fun i _ => hg i)

theorem Cluster.dg (c : Cluster a H U₀ G) : degV G ≤ 4*a := by
  rw [degV_eq c.mg]
  exact (sum_le_card_nsmul _ _ _ (fun i _ => (c.layer i).d)).trans
    (by rw [card_univ,Fintype.card_fin]; rfl)

theorem Cluster.de (c : Cluster a H U₀ G) : degV (uniqueP U₀ G) ≤ degV G := by
  rw [degV_eq c.ml,degV_eq c.mg]
  exact sum_le_sum fun i _ => natDegree_le_of_dvd (c.layer i).lg (c.mg i).ne_zero

theorem Cluster.dp (c : Cluster a H U₀ G) : U₀.natDegree ≤ degV G :=
  natDegree_le_of_dvd c.cov (all_mon c.mg).ne_zero

theorem Cluster.twice (c : Cluster a H U₀ G) :
    2*U₀.natDegree ≤ degV G + degV (uniqueP U₀ G) := by
  have hh := natDegree_le_of_dvd (unique_square c.mon c.mg c.sf c.cov)
    ((all_mon c.mg).mul (all_mon c.ml)).ne_zero
  rw [c.mon.natDegree_mul c.mon,(all_mon c.mg).natDegree_mul (all_mon c.ml)] at hh
  rw [two_mul]
  exact hh

theorem Cluster.charge (c : Cluster a H U₀ G) (i : Ix) :
    (G i).natDegree - ((uniqueP U₀ G i).natDegree:ℤ) ≤ price U₀ G := by
  have h := natDegree_le_of_dvd (unique_cover c.mon c.mg c.sf i)
    ((other_mon c.mg i).mul (c.ml i)).ne_zero
  rw [(other_mon c.mg i).natDegree_mul (c.ml i)] at h
  have hm : degV G = (G i).natDegree + (other G i).natDegree := by
    rw [degV,← other_mul G i,(c.mg i).natDegree_mul (other_mon c.mg i)]
  have hl : (uniqueP U₀ G i).natDegree ≤ degV (uniqueP U₀ G) :=
    natDegree_le_of_dvd (pos_dvd _ i) (all_mon c.ml).ne_zero
  unfold price
  omega

theorem Cluster.rates (c : Cluster a H U₀ G) :
    0 ≤ price U₀ G ∧ degV G + (degV (uniqueP U₀ G):ℤ) ≤ 2*price U₀ G ∧
    U₀.natDegree ≤ price U₀ G := by
  have := c.twice
  unfold price
  omega

theorem Cluster.volume (c : Cluster a H U₀ G) :
    (∑ i, vol a H (G i) (uniqueP U₀ G i)) = 4*(a:ℤ)+4*H-price U₀ G-U₀.natDegree := by
  unfold vol price
  rw [degV_eq c.mg,degV_eq c.ml]
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_sum]
  norm_num
  ring

theorem reg : u ∈ region a H U₀ g L ↔
    u ∈ slots a H ∧ headP U₀ u.1 = g ∧ L ∣ u.2 := by
  simp only [region,denomSet,numSet,slots,mem_product,mem_filter]
  tauto

theorem regs : x ∈ zones a H U₀ G ↔
    x ∈ blocks a H ∧ heads U₀ x = G ∧ ∀ i, uniqueP U₀ G i ∣ (x i).2 := by
  simp only [zones,Fintype.mem_piFinset,reg,bl,funext_iff,heads,base,forall_and]

theorem zon (hx : x ∈ zones a H U₀ G) (i : Ix) :
    x i ∈ region a H U₀ (G i) (uniqueP U₀ G i) := Fintype.mem_piFinset.mp hx i

theorem cluster_of (h₁ : U₀.Monic) (h₂ : Squarefree U₀) (hx : x ∈ zones a H U₀ G)
    (hd : U₀ ∣ ∏ i, G i) : Cluster a H U₀ G := by
  have hp := regs.mp hx
  refine ⟨h₁,h₂,?_,hd,fun i => ?_⟩
  · rw [← hp.2.1]
    exact heads_mem h₁ hp.1
  exact (natDegree_le_of_dvd (hp.2.2 i) (bn hp.1 i)).trans_lt
    (vLt (bt hp.1 i) (bn hp.1 i))

theorem Layer.split (r : Layer a H U₀ g L) (hA : A ∈ denomSet a U₀ g) :
    SplitP U₀ A g (A/g) := by
  obtain ⟨ha,he⟩ := mem_filter.mp hA
  subst g
  exact splitP r.mon (mMem.mp ha).1

theorem Layer.dom (r : Layer a H U₀ g L) (hA : A ∈ denomSet a U₀ g) :
    A/g ∈ M (a-g.natDegree) :=
  mDiv (mem_filter.mp hA).1 (mMem.mpr ⟨r.mg,rfl⟩) (r.split hA).dvd

theorem num_div (hl : L.Monic) (ht : f ∈ numSet H L) :
    f/L ∈ Nz (H-L.natDegree) := by
  obtain ⟨ht,hd⟩ := mem_filter.mp ht
  obtain ⟨hne,hv⟩ := nzMem.mp ht
  have he := EuclideanDomain.mul_div_cancel' hl.ne_zero hd
  have hn : f/L ≠ 0 := right_ne_zero_of_mul (he.symm ▸ hne : L*(f/L) ≠ 0)
  refine nzMem.mpr ⟨hn,vIff.mpr (.inr ?_)⟩
  have hh := vLt hv hne
  have he' := congrArg natDegree he
  rw [natDegree_mul hl.ne_zero hn] at he'
  omega

theorem Layer.dc (r : Layer a H U₀ g L) :
    ((denomSet a U₀ g).card:ℝ) ≤ q ((a:ℤ)-g.natDegree) := by
  rw [← Nat.cast_sub r.d,← qM]
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun A => A/g) (fun _ hA => r.dom hA) ?_
  intro A hA B hB he
  exact (r.split hA).eq.trans ((congrArg (g * ·) he).trans (r.split hB).eq.symm)

theorem num_card (hl : L.Monic) (he : L.natDegree ≤ H) :
    ((numSet H L).card:ℝ) ≤ q ((H:ℤ)-L.natDegree) := by
  rw [← Nat.cast_sub he]
  refine le_trans ?_ (nzCard _)
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun t => t/L) (fun _ ht => num_div hl ht) ?_
  intro t ht x hx h
  have he₁ := EuclideanDomain.mul_div_cancel' hl.ne_zero (mem_filter.mp ht).2
  have he₂ := EuclideanDomain.mul_div_cancel' hl.ne_zero (mem_filter.mp hx).2
  exact he₁.symm.trans ((congrArg (L * ·) h).trans he₂)

theorem Layer.rc (r : Layer a H U₀ g L) : ((region a H U₀ g L).card:ℝ) ≤ q (vol a H g L) := by
  refine (card_prod r.dc (num_card r.ml r.e.le)).trans (qle ?_)
  unfold vol
  omega

theorem Cluster.card (c : Cluster a H U₀ G) :
    ((zones a H U₀ G).card:ℝ) ≤ q (4*(a:ℤ)+4*H-price U₀ G-U₀.natDegree) := by
  rw [zones,Fintype.card_piFinset,Nat.cast_prod,← c.volume]
  exact prod_q (fun _ _ => by positivity) (fun i _ => (c.layer i).rc)

def shrink (g L : R) (u : Slot) : Slot := (u.1/g,u.2/L)
def grow (g L : R) (u : Slot) : Slot := (g*u.1,L*u.2)

theorem Layer.shr (r : Layer a H U₀ g L) (hu : u ∈ region a H U₀ g L) :
    shrink g L u ∈ slots (a-g.natDegree) (H-L.natDegree) :=
  mem_product.mpr ⟨r.dom (mem_product.mp hu).1,num_div r.ml (mem_product.mp hu).2⟩

theorem Layer.rebuild (r : Layer a H U₀ g L) (hu : u ∈ region a H U₀ g L) :
    grow g L (shrink g L u) = u :=
  Prod.ext (r.split (mem_product.mp hu).1).eq.symm
    (EuclideanDomain.mul_div_cancel' r.ml.ne_zero (reg.mp hu).2.2)

theorem grow_delta (u u' : Slot) (g L : R) :
    Δ (grow g L u) (grow g L u') = g*L*Δ u u' := by
  unfold Δ grow
  dsimp
  ring

theorem Layer.diag (r : Layer a H U₀ g L) (hs : Budget n s) (hb : a+H ≤ 100*n) :
    (((region a H U₀ g L ×ˢ region a H U₀ g L).filter (fun z => Δ z.1 z.2 = 0)).card:ℝ)
      ≤ q (vol a H g L + s) := by
  have hd := r.d
  have he := r.e
  have hv : vol a H g L = ((a-g.natDegree:ℕ):ℤ)+(H-L.natDegree:ℕ) := by unfold vol;omega
  rw [hv]
  refine le_trans ?_ (diag_slots hs (by omega : (a-g.natDegree)+(H-L.natDegree) ≤ 100*n))
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun z => (shrink g L z.1,shrink g L z.2)) ?_ ?_
  · intro z hz
    obtain ⟨hz,h⟩ := mem_filter.mp hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp hz
    refine mem_filter.mpr ⟨mem_product.mpr ⟨r.shr h₁,r.shr h₂⟩,?_⟩
    apply (mul_eq_zero.mp (show g*L*Δ (shrink g L z.1) (shrink g L z.2) = 0 by
      rw [← grow_delta,r.rebuild h₁,r.rebuild h₂,h])).resolve_left
    exact mul_ne_zero r.mg.ne_zero r.ml.ne_zero
  intro z hz w hw h
  obtain ⟨hz₁,hz₂⟩ := mem_product.mp (mem_filter.mp hz).1
  obtain ⟨hw₁,hw₂⟩ := mem_product.mp (mem_filter.mp hw).1
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  exact Prod.ext ((r.rebuild hz₁).symm.trans ((congrArg (grow g L) h₁).trans (r.rebuild hw₁)))
    ((r.rebuild hz₂).symm.trans ((congrArg (grow g L) h₂).trans (r.rebuild hw₂)))

theorem zones_mono (hx : x ∈ zones a H U₀ G) : x ∈ blocks a H := (regs.mp hx).1

theorem zones_eq (hx : x ∈ zones a H U₀ G) : heads U₀ x = G := (regs.mp hx).2.1

theorem zones_dvd (h : U₀.Monic) (hx : x ∈ zones a H U₀ G) : (∏ i, G i) ∣ den x := by
  rw [den_split h (zones_mono hx),zones_eq hx]
  exact dvd_mul_right _ _

/- Collect the sieved complete sum into Cartesian products of individual
layers, with the degree of U still explicit in the cardinality bound. -/
theorem array_budget (hs : Budget n s) (h : U₀.Monic)
    (hd : U₀.natDegree ≤ 100*n) (ha : a ≤ 100*n) :
    ((array (fun _ : Ix => U₀) a).card:ℝ) ≤ q (4*(s:ℤ)) := by
  rw [array,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,Nat.cast_pow]
  exact (pow_le_pow_left₀ (by positivity) (hs.sm h hd ha) 4).trans (by rw [qpow,qiff];omega)

theorem dgrid_budget (hs : Budget n s) (hm : m ≤ 100*n) :
    ((dgrid Label m).card:ℝ) ≤ q (5*(s:ℤ)) := by
  refine (card_sub (grid_bound hs hm) (fun e : Labeling => total e ≤ m)).trans (qle ?_)
  rw [show Fintype.card Label = 5 by simp [Label,Ix]]
  omega

theorem sieve_zones (a H : ℕ) (h : U₀.Monic) (hsf : Squarefree U₀) (w : Pack → ℂ) :
    (∑ x ∈ blocks a H, if U₀ ∣ den x ∧ U₀ ∣ num x then w x else 0) =
    ∑ G ∈ array (fun _ : Ix => U₀) a, if U₀ ∣ ∏ i, G i then
      ∑ x ∈ zones a H U₀ G, w x else 0 := by
  have he (x : Pack) (hx : x ∈ blocks a H) := heads_mem h hx
  rw [← sum_fiberwise_of_maps_to he]
  refine sum_congr rfl fun G _ => ?_
  have test (x : Pack) (hx : x ∈ (blocks a H).filter fun x => heads U₀ x = G) :
      (U₀ ∣ den x ∧ U₀ ∣ num x) ↔
        U₀ ∣ (∏ i, G i) ∧ ∀ i, uniqueP U₀ G i ∣ (x i).2 := by
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    rw [sieve_test h hx hsf,he]
  split
  next hd =>
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext x
    rw [mem_filter,regs]
    constructor
    · rintro ⟨hx,ht⟩
      exact ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2,((test _ hx).mp ht).2⟩
    rintro ⟨hx,he,ht⟩
    have hg : x ∈ (blocks a H).filter (fun x => heads U₀ x = G) := mem_filter.mpr ⟨hx,he⟩
    exact ⟨hg,(test _ hg).mpr ⟨hd,ht⟩⟩
  next hd =>
    refine sum_eq_zero fun x hx => ite_eq_right ?_
    exact fun hh => hd ((test _ hx).mp hh).1

def cutOff (v : ℕ) (w : Pack → ℂ) (x : Pack) :=
  if num x ≠ 0 then w x * RC (den x) (num x) v else 0

def ghost (n v : ℕ) (w : Pack → ℂ) (S : R) (x : Pack) :=
  if num x ≠ 0 then w x * reflected n v x S else 0

theorem sieve_pnt (hx : x ∈ blocks a H) (ha : a ≤ n) (hH : H ≤ a)
    (hv : v ≤ n) (w : Pack → ℂ) :
    cutOff v w x = - ∑ U₀ ∈ allM (4*a), if Squarefree U₀ ∧ U₀ ∣ den x ∧ U₀ ∣ num x then
      ∑ S ∈ divs U₀, mob (U₀/S) * ghost n v w S x else 0 := by
  have hh := sieve_common (den_mon hx) (mMem.mp (den_mem hx)).2.le (num x)
    (fun S => ghost n v w S x)
  rw [← hh,cutOff,ghost]
  split
  next hn => rw [rc_bad hx hn ha hH hv,mul_neg];rfl
  simp

theorem sum_sieve (ha : a ≤ n) (hH : H ≤ a) (hv : v ≤ n) (w : Pack → ℂ) :
    (∑ x ∈ blocks a H, cutOff v w x) =
      - ∑ U₀ ∈ allM (4*a), if Squarefree U₀ then
        ∑ S ∈ divs U₀, mob (U₀/S) *
          ∑ G ∈ array (fun _ : Ix => U₀) a, if U₀ ∣ ∏ i, G i then
            ∑ x ∈ zones a H U₀ G, ghost n v w S x else 0
        else 0 := by
  rw [sum_congr rfl (fun _ hx => sieve_pnt hx ha hH hv w),sum_neg_distrib,sum_comm]
  congr 1
  refine sum_congr rfl fun U₀ hu => ?_
  by_cases h : Squarefree U₀
  · simp only [h,true_and,ite_true]
    have he (S : R) := sieve_zones a H (all_mem.mp hu).1 h (ghost n v w S)
    simp_rw [← he,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    split <;> simp
  simp [h]

def dressed (S : R) (e f : Labeling) (β : Wt) (i : Ix) (A : R) :=
  β i A * corr (tailP S A) (e (some i)) (f (some i))

theorem weight_corr (H : ℕ) (D : R) (y : R → R) (β : Wt) (S : R)
    (e f : Labeling) (x : Pack) :
    weight H D y β x * cof S e f x =
      corr S (e none) (f none) * weight H D y (dressed S e f β) x := by
  rw [cof,Fintype.prod_option,fac,mul_left_comm,weight,weight,← prod_mul_distrib]
  apply congrArg (corr S (e none) (f none) * ·)
  refine prod_congr rfl fun i _ => ?_
  rw [amp,amp,dressed,fac,base]
  ring

def guided (v H : ℕ) (D : R) (y : R → R) (β : Wt) (S : R) (e f : Labeling) (x : Pack) :=
  if num x ≠ 0 then weight H D y β x * RC (den x) (num x) (reflDeg v S e f x) else 0

theorem ghost_zones (a H v n : ℕ) (D : R) (y : R → R) (β : Wt) (S U₀ : R) (G : Vec) :
    (∑ x ∈ zones a H U₀ G, ghost n v (weight H D y β) S x) =
      ∑ e ∈ dgrid Label n, ∑ f ∈ dgrid Label (10*n),
        (q (-debit e f):ℂ) * corr S (e none) (f none) *
        ∑ x ∈ zones a H U₀ G, guided v H D y (dressed S e f β) S e f x := by
  simp_rw [mul_sum]
  rw [sum_comm]
  have hi (f : Labeling) :
      (∑ e ∈ dgrid Label n, ∑ x ∈ zones a H U₀ G,
        (q (-debit e f):ℂ) * corr S (e none) (f none) *
          guided v H D y (dressed S e f β) S e f x) =
      ∑ x ∈ zones a H U₀ G, ∑ e ∈ dgrid Label n,
        (q (-debit e f):ℂ) * corr S (e none) (f none) *
          guided v H D y (dressed S e f β) S e f x := sum_comm
  simp_rw [hi]
  rw [sum_comm (s := dgrid Label (10*n))]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : num x ≠ 0
  · simp only [ghost,ite_eq_left h,reflected,mul_sum,guided]
    rw [sum_comm]
    refine sum_congr rfl fun f _ => ?_
    refine sum_congr rfl fun e _ => ?_
    have hh := weight_corr H D y β S e f x
    linear_combination (q (-debit e f):ℂ) * RC (den x) (num x) (reflDeg v S e f x) * hh
  simp only [ghost,guided,ite_eq_right h,mul_zero,sum_const_zero]

/- Fix the order of vanishing at infinity and the entire part of N
supported on the common primes. -/
def dropD (a H : ℕ) (x : Pack) := 3*a+H-1-(num x).natDegree
def supportN (S : R) (x : Pack) := headP S (normalize (num x))
def cell (a H r : ℕ) (U₀ S C₀ : R) (G : Vec) :=
  (zones a H U₀ G).filter (fun x =>
    num x ≠ 0 ∧ dropD a H x = r ∧ supportN S x = C₀)

def passage (a H v r : ℕ) (C₀ : R) (e f : Labeling) : ℤ :=
  shift a H v - r - C₀.natDegree + delta e f

variable {r w : ℕ} {C₀ : R} {e₁ f₁ : Labeling} {cost : ℤ}

theorem drop_lt (hx : x ∈ blocks a H) (hn : num x ≠ 0) : dropD a H x < 3*a+H := by
  have := vLt (num_mem hx) hn
  unfold dropD
  omega

theorem support_mem (hs : S.Monic) (hx : x ∈ blocks a H) (hn : num x ≠ 0) :
    supportN S x ∈ smoothSet S (3*a+H) := by
  have hh := splitP hs (monic_normalize hn)
  have h := natDegree_le_of_dvd hh.dvd (monic_normalize hn).ne_zero
  rw [natDegree_normalize] at h
  exact smooth_mem.mpr ⟨hh.ma,h.trans (vLe (num_mem hx)),hh.sup⟩

theorem refl_passage (hx : x ∈ cell a H r U₀ S C₀ G) (v : ℕ) (e f : Labeling) :
    reflDeg v S e f x = passage a H v r C₀ e f := by
  obtain ⟨hx,hn,hd,hc⟩ := mem_filter.mp hx
  have hh := vLt (num_mem (zones_mono hx)) hn
  rw [reflDeg,passage,← hd,← hc,show len S (num x) = (supportN S x).natDegree by rfl]
  unfold shift dropD
  omega

theorem sum_cell (hS : S.Monic) (a H : ℕ) (U₀ : R) (G : Vec) (W : Pack → ℂ) :
    (∑ x ∈ (zones a H U₀ G).filter (fun x => num x ≠ 0), W x) =
    ∑ r ∈ range (3*a+H), ∑ C₀ ∈ smoothSet S (3*a+H),
      ∑ x ∈ cell a H r U₀ S C₀ G, W x := by
  let T := (zones a H U₀ G).filter (fun x => num x ≠ 0)
  have hh (x : Pack) (hx : x ∈ T) : (dropD a H x, supportN S x) ∈
      range (3*a+H) ×ˢ smoothSet S (3*a+H) := by
    obtain ⟨hx,hn⟩ := mem_filter.mp hx
    exact mem_product.mpr ⟨mem_range.mpr (drop_lt (zones_mono hx) hn),
      support_mem hS (zones_mono hx) hn⟩
  rw [← sum_fiberwise_of_maps_to hh,sum_product]
  refine sum_congr rfl fun j _ => ?_
  refine sum_congr rfl fun c _ => ?_
  apply sum_congr _ (fun _ _ => rfl)
  ext x
  simp only [cell,T,mem_filter,Prod.mk.injEq,and_assoc]

theorem guided_cells (hS : S.Monic) (a H v : ℕ) (D : R) (y : R → R)
    (β : Wt) (U₀ : R) (G : Vec) (e f : Labeling) :
    (∑ x ∈ zones a H U₀ G, guided v H D y β S e f x) =
      ∑ r ∈ range (3*a+H), ∑ C₀ ∈ smoothSet S (3*a+H),
        ∑ x ∈ cell a H r U₀ S C₀ G,
          weight H D y β x * RC (den x) (num x) (passage a H v r C₀ e f) := by
  unfold guided
  rw [← sum_filter,sum_cell hS]
  refine sum_congr rfl fun j _ => ?_
  refine sum_congr rfl fun c _ => ?_
  exact sum_congr rfl fun x hx => by rw [refl_passage hx]

structure Turn (n a H v r w : ℕ) (C₀ : R) (cost : ℤ) : Prop where
  hi : w ≤ 5*n
  c : 0 ≤ cost
  rt : (w:ℤ) ≤ shift a H v - r - C₀.natDegree + cost
  lt : shift a H v - r - C₀.natDegree - cost ≤ w

theorem turn (ha : a ≤ n) (hH : H ≤ a) (hp : e₁ ∈ dgrid Label n)
    (he : passage a H v r C₀ e₁ f₁ = w) : Turn n a H v r w C₀ (debit e₁ f₁) := by
  obtain ⟨ht,hl,hr⟩ := debit_bounds e₁ f₁
  have h₁ : delta e₁ f₁ ≤ (n:ℤ) := by
    have h₂ := tot_degree hp
    unfold delta
    omega
  unfold passage at he
  refine ⟨?_,ht,by omega,by omega⟩
  unfold shift at he
  omega

def SmallWt (a s k : ℕ) (β : Wt) := ∀ i, ∀ A ∈ M a, ‖β i A‖ ≤ q (k*(s:ℤ))

structure Stage (n s a b H v : ℕ) (D : R) : Prop where
  hs : Budget n s
  band : CenterRange n s a b H v
  hh : 0 < H
  dm : D.Monic
  dd : D.natDegree ≤ s

theorem Stage.an (B : Stage n s a b H v D) : a ≤ n := by have := B.band.len; omega
theorem Stage.ha (B : Stage n s a b H v D) : H ≤ a := by have := B.band.marg; omega
theorem Stage.vn (B : Stage n s a b H v D) : v ≤ n := B.band.ext
theorem Stage.sn (B : Stage n s a b H v D) : s ≤ n := by
  have := B.band.marg
  have := B.an
  omega

theorem SmallWt.spin (h : ∀ A ∈ M a, ‖α A‖ ≤ q (10*(s:ℤ))) :
    SmallWt a s 10 (Cofactor.spin α) := by
  intro i A hA
  simp only [Cofactor.spin,Nat.cast_ofNat]
  split
  · exact h A hA
  rw [RCLike.norm_conj];exact h A hA

theorem SmallWt.dress (h : SmallWt a s 10 β) (hs : Budget n s)
    (ha : a ≤ n) (hS : S.Monic) (he : e₁ ∈ dgrid Label n) (hf : f₁ ∈ dgrid Label (10*n)) :
    SmallWt a s 12 (dressed S e₁ f₁ β) := by
  intro i A hA
  have h₁ := splitP hS (mMem.mp hA).1
  have h₂ : (tailP S A).natDegree ≤ 100*n := (natDegree_le_of_dvd h₁.dvd'
    (mMem.mp hA).1.ne_zero).trans ((mMem.mp hA).2.le.trans (by omega))
  have h₃ := corr_grid_bound hs h₁.mb h₂ ((dg_mem he (some i)).trans (by omega))
    ((dg_mem hf (some i)).trans (by omega))
  rw [dressed,norm_mul]
  exact (qmul (h i A hA) h₃ (norm_nonneg _)).trans (qle (by omega))

theorem amp_norm (H : ℕ) (D : R) (y : R → R) (α : R → ℂ) (u : Slot) :
    ‖amp H D y α u‖ = ‖α u.1‖ := by simp [amp,ω_norm]

theorem weight_bound (hb : SmallWt a s 12 β) (hx : x ∈ blocks a H) (D : R) (y : R → R) :
    ‖weight H D y β x‖ ≤ q (48*(s:ℤ)) := by
  simp only [weight,Fin.prod_univ_four,norm_mul,amp_norm]
  have hi (i : Ix) := hb i (base x i) (bx hx i)
  refine (qmul (qmul (qmul (hi 0) (hi 1) (norm_nonneg _)) (hi 2)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (hi 3) (by positivity)).trans (qle ?_)
  omega

theorem norm_qmul {c d : ℂ} {i j : ℤ} (hc : ‖c‖ ≤ q i) (hd : ‖d‖ ≤ q j) :
    ‖c*d‖ ≤ q (i+j) := by rw [norm_mul]; exact qmul hc hd (norm_nonneg _)

theorem cq_norm (z : ℤ) : ‖(q z:ℂ)‖ = q z := by rw [Complex.norm_real,Real.norm_of_nonneg (qn _)]

theorem mob_bound (p : R) : ‖mob p‖ ≤ q 0 := by rw [qzero];exact sfw_norm true p

def target (s a b H : ℕ) : ℤ := 4*(a:ℤ)+4*H-need s b H

def CellEstimate (n s : ℕ) : Prop :=
  ∀ {a b H v r w : ℕ} {D S C₀ U₀ : R} {G : Vec} {cost : ℤ} {y : R → R} {β : Wt},
    Stage n s a b H v D → Cluster a H U₀ G → price U₀ G < need s b H →
    SmallWt a s 12 β → S ∈ divs U₀ → C₀ ∈ smoothSet S (3*a+H) →
    r < 3*a+H → Turn n a H v r w C₀ cost →
    ‖∑ x ∈ cell a H r U₀ S C₀ G, weight H D y β x * RC (den x) (num x) w‖ ≤
      q (target s a b H + 1000*s - U₀.natDegree + cost)

theorem cell_heavy (B : Stage n s a b H v D) (c : Cluster a H U₀ G)
    (h : need s b H ≤ price U₀ G) (hβ : SmallWt a s 12 β) (hc : 0 ≤ cost)
    (y : R → R) (r : ℕ) (S C₀ : R) (j : ℤ) :
    ‖∑ x ∈ cell a H r U₀ S C₀ G, weight H D y β x * RC (den x) (num x) j‖ ≤
      q (target s a b H + 1000*s - U₀.natDegree + cost) := by
  refine norm_q' (card_sub c.card _) (y := 48*(s:ℤ)+s) ?_ ?_
  · intro x hx
    obtain ⟨hx,hn,_⟩ := mem_filter.mp hx
    have hbl := zones_mono hx
    apply norm_qmul (weight_bound hβ hbl _ _)
    have he := vLe (num_mem hbl)
    have := B.an
    have := B.ha
    exact (RC_bound _ hn j).trans (B.hs.dv hn (by omega))
  unfold target
  omega

theorem CellEstimate.apply (he : CellEstimate n s) (B : Stage n s a b H v D)
    (c : Cluster a H U₀ G) (hβ : SmallWt a s 12 β)
    (hS : S ∈ divs U₀) (hc : C₀ ∈ smoothSet S (3*a+H)) (hr : r < 3*a+H)
    (hp : e₁ ∈ dgrid Label n) (y : R → R) (f : Labeling) :
    ‖∑ x ∈ cell a H r U₀ S C₀ G,
      weight H D y β x * RC (den x) (num x) (passage a H v r C₀ e₁ f)‖ ≤
      q (target s a b H + 1000*s - U₀.natDegree + debit e₁ f) := by
  rcases le_or_gt (need s b H) (price U₀ G) with h|h
  · exact cell_heavy B c h hβ (debit_bounds _ _).1 _ _ _ _ _
  by_cases hneg : passage a H v r C₀ e₁ f < 0
  · simp only [RC_neg _ _ hneg,mul_zero,sum_const_zero,norm_zero]
    exact qn _
  have h₀ := (Int.toNat_of_nonneg (not_lt.mp hneg)).symm
  have ht := turn B.an B.ha hp h₀
  rw [h₀]
  exact he B c h hβ hS hc hr ht

theorem CellEstimate.guided_sum (he : CellEstimate n s) (B : Stage n s a b H v D)
    (c : Cluster a H U₀ G) (hβ : SmallWt a s 12 β)
    (hS : S ∈ divs U₀) (hp : e₁ ∈ dgrid Label n) (y : R → R) (f : Labeling) :
    ‖∑ x ∈ zones a H U₀ G, guided v H D y β S e₁ f x‖ ≤
      q (target s a b H + 1002*s - U₀.natDegree + debit e₁ f) := by
  obtain ⟨hm,hd⟩ := (div_mem c.mon.ne_zero).mp hS
  have hh := (natDegree_le_of_dvd hd c.mon.ne_zero).trans (c.dp.trans c.dg)
  have := B.an
  have := B.ha
  rw [guided_cells hm]
  refine (norm_q (B.hs.rg (by omega)) (fun r hr => norm_q (B.hs.sm hm (by omega) (by omega))
    (fun C₀ hc => he.apply B c hβ hS hc (mem_range.mp hr) hp y f))).trans (qle ?_)
  omega

theorem CellEstimate.ghost_sum (he : CellEstimate n s) (B : Stage n s a b H v D)
    (c : Cluster a H U₀ G) (hβ : SmallWt a s 10 β)
    (hS : S ∈ divs U₀) (y : R → R) :
    ‖∑ x ∈ zones a H U₀ G, ghost n v (weight H D y β) S x‖ ≤
      q (target s a b H + 1014*s - U₀.natDegree) := by
  obtain ⟨hm,hd⟩ := (div_mem c.mon.ne_zero).mp hS
  have hh := (natDegree_le_of_dvd hd c.mon.ne_zero).trans (c.dp.trans c.dg)
  have := B.an
  rw [ghost_zones]
  refine norm_q' (dgrid_budget B.hs (by omega))
    (y := target s a b H + 1009*s - U₀.natDegree) ?_ (by omega)
  intro e h₁
  refine norm_q' (dgrid_budget B.hs (by omega))
    (y := target s a b H + 1004*s - U₀.natDegree) ?_ (by omega)
  intro f h₂
  have h₃ := corr_grid_bound B.hs hm (by omega)
    ((dg_mem h₁ none).trans (by omega)) ((dg_mem h₂ none).trans (by omega))
  refine (norm_qmul (norm_qmul (cq_norm _).le h₃)
    (he.guided_sum B c (hβ.dress B.hs B.an hm h₁ h₂) hS h₁ y f)).trans (qle ?_)
  omega

theorem CellEstimate.heads_sum (he : CellEstimate n s) (B : Stage n s a b H v D)
    (hβ : SmallWt a s 10 β) (hu : U₀ ∈ allM (4*a)) (hsf : Squarefree U₀)
    (hS : S ∈ divs U₀) (y : R → R) :
    ‖∑ G ∈ array (fun _ : Ix => U₀) a, if U₀ ∣ ∏ i, G i then
      ∑ x ∈ zones a H U₀ G, ghost n v (weight H D y β) S x else 0‖ ≤
      q (target s a b H + 1018*s - U₀.natDegree) := by
  obtain ⟨hm,hd⟩ := all_mem.mp hu
  have := B.an
  refine norm_q' (array_budget B.hs hm (by omega) (by omega))
    (y := target s a b H + 1014*s - U₀.natDegree) ?_ (by omega)
  intro G _
  split
  next hc =>
    rcases (zones a H U₀ G).eq_empty_or_nonempty with hh|⟨x,hx⟩
    · rw [hh,sum_empty,norm_zero];exact qn _
    exact he.ghost_sum B (cluster_of hm hsf hx hc) hβ hS y
  rw [norm_zero]; exact qn _

theorem norm_all {K : ℤ} {F : R → ℂ} (hs : Budget n s) (hm : m ≤ 100*n)
    (hf : ∀ P ∈ allM m, ‖F P‖ ≤ q (K-P.natDegree)) :
    ‖∑ P ∈ allM m, F P‖ ≤ q (s+K) := by
  have hd (P : R) (hp : P ∈ allM m) : P.natDegree ∈ range (m+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (all_mem.mp hp).2)
  rw [← sum_fiberwise_of_maps_to hd]
  refine norm_q (hs.rg (by omega)) ?_
  intro j hj
  have he : (allM m).filter (fun P => P.natDegree = j) ⊆ M j :=
    fun P hp => mMem.mpr ⟨(all_mem.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
  have hc := (Nat.cast_le (α := ℝ) |>.mpr (card_le_card he)).trans (qM j).le
  refine norm_q' hc (y := K-j) ?_ (by omega)
  intro P hP
  obtain ⟨hP,hd⟩ := mem_filter.mp hP
  exact hd ▸ hf P hP

theorem CellEstimate.off_sum (he : CellEstimate n s) (B : Stage n s a b H v D)
    (hβ : SmallWt a s 10 β) (y : R → R) :
    ‖∑ x ∈ blocks a H, cutOff v (weight H D y β) x‖ ≤
      q (target s a b H + 1020*s) := by
  have := B.an
  rw [sum_sieve B.an B.ha B.vn,norm_neg]
  refine le_trans (norm_all (K := target s a b H + 1019*s) B.hs (by omega) ?_)
    (qle (by omega))
  intro U₀ hu
  split
  next hsf =>
    obtain ⟨hm,hd⟩ := all_mem.mp hu
    refine norm_q' (B.hs.dv hm.ne_zero (by omega)) (y := 0+
      (target s a b H + 1018*s - U₀.natDegree)) ?_ (by omega)
    intro S hS
    exact norm_qmul (mob_bound _) (he.heads_sum B hβ hu hsf hS y)
  rw [norm_zero]; exact qn _

theorem SmallWt.weaken (hβ : SmallWt a s 10 β) : SmallWt a s 12 β :=
  fun i A h => (hβ i A h).trans (qle (by omega))

theorem diag_sum (B : Stage n s a b H v D) (hβ : SmallWt a s 10 β) (y : R → R) :
    ‖∑ x ∈ (blocks a H).filter (fun x => num x = 0),
      weight H D y β x * RC (den x) (num x) v‖ ≤ q (target s a b H) := by
  refine norm_q' (blocks_diag B.hs B.an B.ha) (y := 48*(s:ℤ)+v) ?_ ?_
  · intro x hx
    exact norm_qmul (weight_bound hβ.weaken (mem_filter.mp hx).1 _ _) (RC_raw _ _ _)
  have hh := B.band.diag
  unfold target need
  omega

theorem CellEstimate.centered (he : CellEstimate n s) (hs : Budget n s) : Centered n s := by
  intro a b H v D y α hb hH hd hd' hα
  have B : Stage n s a b H v D := ⟨hs,hb,hH,hd,hd'⟩
  have hβ := SmallWt.spin hα
  let F (x : Pack) := weight H D y (spin α) x * RC (den x) (num x) v
  have ho : ‖∑ x ∈ (blocks a H).filter (fun x => ¬ num x = 0), F x‖ ≤
      q (target s a b H+1020*s) := by
    rw [sum_filter]
    exact he.off_sum B hβ y
  have hb' : ‖∑ x ∈ blocks a H, F x‖ ≤ q (4*(a:ℤ)+b-12000*s) := by
    rw [← sum_filter_add_sum_filter_not _ (fun x => num x = 0)]
    refine (norm_add_le _ _).trans (qsum (diag_sum B hβ y) ho ?_ ?_) <;>
      unfold target need <;> have := hs.big <;> omega
  unfold F at hb'
  rw [← wave_formula,norm_mul,cq_norm,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)] at hb'
  refine (mul_le_mul_iff_right₀ (qp (-(v:ℤ)))).mp (hb'.trans ?_)
  rw [qm,qiff]
  omega

/- Exact local conditions before Fourier inversion. -/
theorem cop_gcd (hS : S.Monic) (A : R) :
    IsCoprime S A ↔ GCDMonoid.gcd A S = 1 := by
  constructor
  · intro h
    exact monic_eq (EEFR.gcd_monic_right hS.ne_zero) monic_one
      (h.isRelPrime (gcd_dvd_right A S) (gcd_dvd_left A S)).dvd (one_dvd _)
  intro h
  apply isCoprime_of_prime_dvd (fun e => hS.ne_zero e.1)
  intro p hp hs ha
  have hh := dvd_gcd ha hs
  rw [h] at hh
  exact hp.not_isUnit (isUnit_of_dvd_one hh)

theorem cop_sieve (hS : S.Monic) (A : R) :
    (if IsCoprime S A then (1:ℂ) else 0) =
      ∑ J ∈ divs S, if J ∣ A then mob J else 0 := by
  have hm := EEFR.gcd_monic_right (a := A) hS.ne_zero
  have hh : (divs S).filter (fun J => J ∣ A) = divs (GCDMonoid.gcd A S) := by
    ext J
    rw [mem_filter,div_mem hS.ne_zero,div_mem hm.ne_zero]
    exact ⟨fun h => ⟨h.1.1,dvd_gcd h.2 h.1.2⟩,
      fun h => ⟨⟨h.1,h.2.trans (gcd_dvd_right _ _)⟩,h.2.trans (gcd_dvd_left _ _)⟩⟩
  rw [← sum_filter,hh]
  simp only [cop_gcd hS]
  simp only [mob,← Complex.ofReal_sum,mu_divs hm]
  split <;> simp

theorem head_sieve (hS : S.Monic) (hc : C₀.Monic) (hs : supported S C₀)
    (hA : A.Monic) :
    (if headP S A = C₀ then (1:ℂ) else 0) =
      ∑ J ∈ divs S, if C₀*J ∣ A then mob J else 0 := by
  by_cases hd : C₀ ∣ A
  · obtain ⟨hm,he,_⟩ := mon_div hA hc hd
    have hiff : headP S A = C₀ ↔ IsCoprime S (A/C₀) := by
      refine ⟨fun h => ?_,fun h => head_eq hS hA ⟨hc,hm,hs,h,he.symm⟩⟩
      rw [← h];exact (splitP hS hA).cop
    simp only [hiff,cop_sieve hS]
    exact sum_congr rfl fun J _ => if_congr
      (by rw [← mul_dvd_mul_iff_left hc.ne_zero,he]) rfl rfl
  have he : headP S A ≠ C₀ := fun h => hd (h ▸ (splitP hS hA).dvd)
  rw [ite_eq_right he]
  exact (sum_eq_zero fun J _ => ite_eq_right fun hh => hd ((dvd_mul_right _ _).trans hh)).symm

theorem support_sieve (hS : S.Monic) (hc : C₀.Monic) (hs : supported S C₀)
    (hN : num x ≠ 0) :
    (if supportN S x = C₀ then (1:ℂ) else 0) =
      ∑ J ∈ divs S, if C₀*J ∣ num x then mob J else 0 := by
  unfold supportN
  rw [head_sieve hS hc hs (monic_normalize hN)]
  exact sum_congr rfl fun J _ => if_congr dvd_normalize_iff rfl rfl

def level (a H r : ℕ) (x : Pack) := num x ∈ V (3*a+H-r)
def onMask (a H r : ℕ) (h : R) (x : Pack) := level a H r x ∧ h ∣ num x
def spot (a H r : ℕ) (U₀ h : R) (G : Vec) (W : Pack → ℂ) :=
  ∑ x ∈ (zones a H U₀ G).filter (onMask a H r h), W x

theorem level_spec (hx : x ∈ blocks a H) (hr : r < 3*a+H) :
    (num x ≠ 0 ∧ dropD a H x = r) ↔ level a H r x ∧ ¬level a H (r+1) x := by
  by_cases h : num x = 0
  · simp [h,level,vZero]
  have hh := vLt (num_mem hx) h
  simp only [level,vIff,h,false_or,ne_eq,not_false_eq_true,true_and,dropD]
  omega

theorem mask_sieve (hx : x ∈ blocks a H) (hr : r < 3*a+H)
    (hS : S.Monic) (hc : C₀.Monic) (hs : supported S C₀) (z : ℂ) :
    (if num x ≠ 0 ∧ dropD a H x = r ∧ supportN S x = C₀ then z else 0) =
      ∑ J ∈ divs S, mob J *
        ((if onMask a H r (C₀*J) x then z else 0) -
          (if onMask a H (r+1) (C₀*J) x then z else 0)) := by
  simp only [← and_assoc,level_spec hx hr]
  have hm : level a H (r+1) x → level a H r x := fun h => vMono h (by omega)
  by_cases h₁ : level a H (r+1) x
  · simp [onMask,h₁,hm h₁]
  by_cases h₀ : level a H r x
  · have hn : num x ≠ 0 := fun he => h₁ (by rw [level,he];exact vZero _)
    simp only [onMask,h₀,h₁,false_and,true_and,not_false_eq_true,ite_false,sub_zero]
    have hh := congrArg (· * z) (support_sieve hS hc hs hn)
    simp only [sum_mul,ite_mul,mul_ite,one_mul,zero_mul,mul_zero] at hh ⊢
    exact hh
  simp [onMask,h₀,h₁]

theorem sum_masks (a H : ℕ) (U₀ : R) (G : Vec) (hr : r < 3*a+H)
    (hS : S.Monic) (hc : C₀.Monic) (hs : supported S C₀) (W : Pack → ℂ) :
    (∑ x ∈ cell a H r U₀ S C₀ G, W x) = ∑ J ∈ divs S, mob J *
      (spot a H r U₀ (C₀*J) G W - spot a H (r+1) U₀ (C₀*J) G W) := by
  rw [cell,sum_filter,sum_congr rfl (fun x hx =>
    mask_sieve (zones_mono hx) hr hS hc hs (W x)),sum_comm]
  refine sum_congr rfl fun J _ => ?_
  rw [← mul_sum,sum_sub_distrib,spot,spot,sum_filter,sum_filter]

structure Window (n a H v r w : ℕ) (U₀ h : R) (cost : ℤ) : Prop where
  hi : w ≤ 5*n
  c : 0 ≤ cost
  rt : (w:ℤ) ≤ shift a H v + cost
  lt : shift a H v - r - h.natDegree - cost ≤ w
  top : r ≤ 3*a+H
  mon : h.Monic
  sup : supported U₀ h
  deg : h.natDegree ≤ 8*n

theorem make_window (B : Stage n s a b H v D) (c : Cluster a H U₀ G)
    (hS : S ∈ divs U₀) (hc : C₀ ∈ smoothSet S (3*a+H)) {J : R} (hJ : J ∈ divs S)
    (ht : Turn n a H v r w C₀ cost) (hj : r ≤ j) (hj' : j ≤ 3*a+H) :
    Window n a H v j w U₀ (C₀*J) cost := by
  obtain ⟨hsm,hsd⟩ := (div_mem c.mon.ne_zero).mp hS
  obtain ⟨hjm,hjd⟩ := (div_mem hsm.ne_zero).mp hJ
  obtain ⟨hcm,hcd,hcs⟩ := smooth_mem.mp hc
  have h₁ := (natDegree_le_of_dvd (hjd.trans hsd) c.mon.ne_zero).trans (c.dp.trans c.dg)
  have h₂ := B.ha
  have h₃ := B.an
  have h₄ := ht.rt
  have h₅ := ht.lt
  refine ⟨ht.hi,ht.c,by omega,?_,hj',hcm.mul hjm,
    (sm_mul _ _ _).mpr ⟨sup_prod hcs hsd,sup_one (hjd.trans hsd)⟩,?_⟩ <;>
    rw [hcm.natDegree_mul hjm] <;> omega

def MaskEstimate (n s : ℕ) : Prop :=
  ∀ {a b H v r w : ℕ} {D U₀ h : R} {G : Vec} {cost : ℤ} {y : R → R} {β : Wt},
    Stage n s a b H v D → Cluster a H U₀ G → price U₀ G < need s b H →
    SmallWt a s 12 β → Window n a H v r w U₀ h cost →
    ‖spot a H r U₀ h G (fun x => weight H D y β x * RC (den x) (num x) w)‖ ≤
      q (target s a b H + 990*s - U₀.natDegree + cost)

theorem MaskEstimate.cells (he : MaskEstimate n s) : CellEstimate n s := by
  intro a b H v r w D S C₀ U₀ G cost y β B c hp hb hS hc hr ht
  obtain ⟨hm,hd⟩ := (div_mem c.mon.ne_zero).mp hS
  have hh := (natDegree_le_of_dvd hd c.mon.ne_zero).trans (c.dp.trans c.dg)
  have := B.an
  have := B.hs.big
  obtain ⟨hcm,_,hcs⟩ := smooth_mem.mp hc
  rw [sum_masks a H U₀ G hr hm hcm hcs]
  refine norm_q' (B.hs.dv hm.ne_zero (by omega))
    (y := 0+(target s a b H + 991*s - U₀.natDegree + cost)) ?_ (by omega)
  intro J hJ
  refine norm_qmul (mob_bound _) ((norm_sub_le _ _).trans ?_)
  exact qsum (he B c hp hb (make_window B c hS hc hJ ht le_rfl hr.le))
    (he B c hp hb (make_window B c hS hc hJ ht (Nat.le_succ _) hr)) (by omega) (by omega)

/- Two exact Fourier projections. The modulus h is supported on the
collected primes, so the remaining denominator factors are units there. -/
def infTwist (a H : ℕ) (Y : R) (u : Slot) := ψ u.1 (X^(a-H)*Y*u.2)
def finTwist (h g b : R) (u : Slot) := ψ h (b*u.2*iv h (u.1/g))
def residue (h : R) (G : Vec) (B : R) (i : Ix) : R := (other G i * B) % h

theorem inf_factor (hx : x ∈ blocks a H) (Y : R) :
    (∏ i, infTwist a H Y (x i)) = ψ (den x) (num x * (X^(a-H)*Y)) := by
  rw [num,sum_mul,psi_sum]
  refine prod_congr rfl fun i _ => ?_
  let t := (X^(a-H):R)*Y
  change ψ (base x i) (t*(x i).2) = ψ (den x) (_ * t)
  rw [den,← other_mul _ i,← ψ_scale (bm hx i) (other_mon (bm hx) i)]
  congr 1
  ring

theorem inf_orth (hx : x ∈ blocks a H) (ha : H ≤ a) (hr : r ≤ 3*a+H) :
    (q (-(r:ℤ)):ℂ) * (∑ Y ∈ V r, ∏ i, infTwist a H Y (x i)) =
      if level a H r x then 1 else 0 := by
  have hd := (mMem.mp (den_mem hx)).2
  have ht : (den x).natDegree - (a-H) = 3*a+H := by omega
  have hm : num x ∈ V ((den x).natDegree-(a-H)) := ht.symm ▸ num_mem hx
  simp_rw [inf_factor hx]
  rw [orth_inf (den_mon hx) (by omega) hm,ht,← cqnat]
  unfold level
  split
  ·
    rw [← Complex.ofReal_mul,qm,neg_add_cancel,qzero,Complex.ofReal_one]
  · rw [mul_zero]

theorem tails_cop_h (c : Cluster a H U₀ G) (hx : x ∈ zones a H U₀ G)
    (hs : supported U₀ h) : IsCoprime (∏ i, tails U₀ x i) h :=
  (sup_cop hs (tails_cop c.mon (zones_mono hx))).symm

theorem fin_factor (c : Cluster a H U₀ G) (hx : x ∈ zones a H U₀ G)
    (hs : supported U₀ h) (B : R) :
    (∏ i, finTwist h (G i) (residue h G B i) (x i)) =
      ψ h (num x * iv h (∏ i, tails U₀ x i) * B) := by
  rw [num,sum_mul,sum_mul,psi_sum]
  have hh := tails_cop_h c hx hs
  refine prod_congr rfl fun i _ => ?_
  have he : (x i).1/G i = tails U₀ x i := by
    rw [← zones_eq hx]
    rfl
  rw [finTwist,residue,other_split c.mon (zones_mono hx),zones_eq hx,he]
  apply ψ_r
  simp only [map_mul,rmod,prod_iv hh i]
  ring

theorem fin_orth (c : Cluster a H U₀ G) (hx : x ∈ zones a H U₀ G)
    (hh : h.Monic) (hs : supported U₀ h) :
    (q (-(h.natDegree:ℤ)):ℂ) *
      (∑ B ∈ V h.natDegree, ∏ i, finTwist h (G i) (residue h G B i) (x i)) =
      if h ∣ num x then 1 else 0 := by
  have hc := (iv_cop (tails_cop_h c hx hs)).symm
  have he : h ∣ num x * iv h (∏ i, tails U₀ x i) ↔ h ∣ num x :=
    ⟨hc.dvd_of_dvd_mul_right,fun e => dvd_mul_of_dvd_left e _⟩
  simp_rw [fin_factor c hx hs]
  rw [orth_full hh,← cqnat]
  simp only [he]
  split
  · rw [← Complex.ofReal_mul,qm,neg_add_cancel,qzero,Complex.ofReal_one]
  exact mul_zero _

abbrev Arc := R × R

def arcs (w : ℕ) (Q : R) :=
  (M w ×ˢ V w).filter (fun z => IsCoprime Q z.1 ∧ IsCoprime z.2 z.1)

theorem arc_mem {u : Arc} : u ∈ arcs w Q ↔
    u.1 ∈ M w ∧ u.2 ∈ V w ∧ IsCoprime Q u.1 ∧ IsCoprime u.2 u.1 := by
  simp only [arcs,mem_filter,mem_product,and_assoc]

theorem un_arc {u : Arc} (hu : u ∈ arcs w Q) : u.2 ∈ U u.1 := by
  obtain ⟨hm,hv,_,hc⟩ := arc_mem.mp hu
  exact uMem.mpr ⟨by rw [(mMem.mp hm).2];exact hv,hc⟩

def arch (x : Pack) (t : Arc) :=
  if IsCoprime (den x) t.1 then ∏ i, freq t.1 t.2 (x i) else 0

theorem arc_orth (hd : Q ∣ den x) (w : ℕ) :
    (q (-(w:ℤ)):ℂ) * (∑ t ∈ arcs w Q, arch x t) = RC (den x) (num x) w := by
  rw [RC_eq,gr_nat,arcs,sum_filter,sum_product]
  congr 1
  refine sum_congr rfl fun P hP => ?_
  have hm := (mMem.mp hP).1
  rw [← freq_sum hm,U,(mMem.mp hP).2,sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases he : IsCoprime (den x) P
  · simp [arch,he,he.of_isCoprime_of_dvd_left hd]
  simp [arch,he]

abbrev Sample := (R × R) × Arc
def samples (r w : ℕ) (h Q : R) := (V r ×ˢ V h.natDegree) ×ˢ arcs w Q

def offset (r w : ℕ) (h : R) : ℤ := (r:ℤ)+h.natDegree+w

def tone (a H : ℕ) (D g h Y B : R) (y : R → R) (α : R → ℂ) (u : Slot) :=
  amp H D y α u * infTwist a H Y u * finTwist h g B u

def ray (a H : ℕ) (D g h Y B : R) (y : R → R) (α : R → ℂ) (t : Arc) (u : Slot) :=
  if IsCoprime u.1 t.1 then tone a H D g h Y B y α u * freq t.1 t.2 u else 0

def beam (a H : ℕ) (D U₀ g L h Y B : R) (y : R → R) (α : R → ℂ) (t : Arc) :=
  ∑ u ∈ region a H U₀ g L, ray a H D g h Y B y α t u

def signal (a H : ℕ) (D U₀ h : R) (G : Vec) (y : R → R) (β : Wt) (i : Ix) (t : Sample) :=
  beam a H D U₀ (G i) (uniqueP U₀ G i) h t.1.1 (residue h G t.1.2 i) y (β i) t.2

def piece (a H : ℕ) (D h : R) (G : Vec) (y : R → R) (β : Wt) (t : Sample) (x : Pack) :=
  ∏ i, ray a H D (G i) h t.1.1 (residue h G t.1.2 i) y (β i) t.2 (x i)

theorem signal_prod (a H : ℕ) (D U₀ h : R) (G : Vec) (y : R → R) (β : Wt) (t : Sample) :
    (∏ i, signal a H D U₀ h G y β i t) =
      ∑ x ∈ zones a H U₀ G, piece a H D h G y β t x :=
  prod_univ_sum (fun i => region a H U₀ (G i) (uniqueP U₀ G i))
    (fun i u => ray a H D (G i) h t.1.1 (residue h G t.1.2 i) y (β i) t.2 u)

theorem piece_prod (a H : ℕ) (D h : R) (G : Vec) (y : R → R) (β : Wt) (t : Sample)
    (x : Pack) :
    piece a H D h G y β t x =
      weight H D y β x * (∏ i, infTwist a H t.1.1 (x i)) *
        (∏ i, finTwist h (G i) (residue h G t.1.2 i) (x i)) * arch x t.2 := by
  simp only [piece,weight,arch,ray,tone,prod_guard,den_cop,prod_mul_distrib,mul_ite,mul_zero]

theorem piece_sum (a H r w : ℕ) (D h Q : R) (G : Vec) (y : R → R) (β : Wt) (x : Pack) :
    (∑ t ∈ samples r w h Q, piece a H D h G y β t x) =
      weight H D y β x * (∑ Y ∈ V r, ∏ i, infTwist a H Y (x i)) *
        (∑ B ∈ V h.natDegree, ∏ i, finTwist h (G i) (residue h G B i) (x i)) *
        ∑ t ∈ arcs w Q, arch x t := by
  simp only [samples,sum_product,piece_prod,← mul_sum,← sum_mul]

theorem piece_orth (c : Cluster a H U₀ G) (hx : x ∈ zones a H U₀ G)
    (ha : H ≤ a) (hr : r ≤ 3*a+H) (hh : h.Monic) (hs : supported U₀ h)
    (D : R) (y : R → R) (β : Wt) (w : ℕ) :
    (q (-offset r w h):ℂ) * (∑ t ∈ samples r w h (∏ i, G i), piece a H D h G y β t x) =
      if onMask a H r h x then weight H D y β x * RC (den x) (num x) w else 0 := by
  rw [piece_sum]
  have hsimpl (a b c d : ℂ) :
      (q (-offset r w h):ℂ)*(a*b*c*d) =
        a*((q (-(r:ℤ)):ℂ)*b)*((q (-(h.natDegree:ℤ)):ℂ)*c)*((q (-(w:ℤ)):ℂ)*d) := by
    simp only [offset,neg_add,← qm,Complex.ofReal_mul]
    ring
  rw [hsimpl,inf_orth (zones_mono hx) ha hr,fin_orth c hx hh hs,arc_orth (zones_dvd c.mon hx)]
  by_cases h₁ : level a H r x <;> by_cases h₂ : h ∣ num x <;> simp [onMask,h₁,h₂]

theorem spot_orth (c : Cluster a H U₀ G) (ha : H ≤ a) (hr : r ≤ 3*a+H)
    (hh : h.Monic) (hs : supported U₀ h) (D : R) (y : R → R) (β : Wt) (w : ℕ) :
    spot a H r U₀ h G (fun x => weight H D y β x * RC (den x) (num x) w) =
      (q (-offset r w h):ℂ) *
        ∑ t ∈ samples r w h (∏ i, G i), ∏ i, signal a H D U₀ h G y β i t := by
  simp_rw [signal_prod]
  rw [sum_comm,mul_sum,spot,sum_filter]
  exact sum_congr rfl fun x hx => (piece_orth c hx ha hr hh hs D y β w).symm

def SignalEstimate (n s : ℕ) : Prop :=
  ∀ {a b H v r w : ℕ} {D U₀ h : R} {G : Vec} {cost : ℤ} {y : R → R} {β : Wt},
    Stage n s a b H v D → Cluster a H U₀ G → price U₀ G < need s b H →
    SmallWt a s 12 β → Window n a H v r w U₀ h cost →
    (∑ t ∈ samples r w h (∏ i, G i), ∏ i, ‖signal a H D U₀ h G y β i t‖) ≤
      q (offset r w h + target s a b H + 990*s - U₀.natDegree + cost)

theorem SignalEstimate.masks (he : SignalEstimate n s) : MaskEstimate n s := by
  intro a b H v r w D U₀ h G cost y β B c hp hb hw
  rw [spot_orth c B.ha hw.top hw.mon hw.sup,norm_mul,cq_norm]
  have h₁ := he (y := y) B c hp hb hw
  refine (qmul (le_refl _) ((norm_sum_le _ _).trans (le_trans ?_ h₁)) (qn _)).trans
    (qle (by omega))
  exact sum_le_sum fun t _ => by simp [Fin.prod_univ_four]

/- Uniform second moment, by extending the primitive numerator to every
residue and counting the divisors of the cross product. -/
theorem tone_norm (a H : ℕ) (D g h Y B : R) (y : R → R) (α : R → ℂ) (u : Slot) :
    ‖tone a H D g h Y B y α u‖ = ‖α u.1‖ := by
  simp only [tone,norm_mul,infTwist,finTwist,ψ_norm,mul_one,amp_norm]

theorem freq_norm (P z : R) (u : Slot) : ‖freq P z u‖ = 1 := ψ_norm _ _

theorem ray_bound (a H : ℕ) (D g h Y B : R) (y : R → R) (α : R → ℂ) (t : Arc) (u : Slot) :
    ‖ray a H D g h Y B y α t u‖ ≤ ‖α u.1‖ := by
  rw [ray]
  split
  · rw [norm_mul,freq_norm,tone_norm,mul_one]
  rw [norm_zero]; exact norm_nonneg _

theorem Layer.beam_raw (c : Layer a H U₀ g L) (hα : ∀ A ∈ M a, ‖α A‖ ≤ q (12*(s:ℤ)))
    (D h Y B : R) (y : R → R) (t : Arc) :
    ‖beam a H D U₀ g L h Y B y α t‖ ≤ q (vol a H g L + 12*s) :=
  norm_q c.rc fun _ hu => (ray_bound _ _ _ _ _ _ _ _ _ _ _).trans
    (hα _ (sl.mp (reg.mp hu).1).1)

theorem freq_pair (hu : IsCoprime u.1 P) (hv : IsCoprime u'.1 P) (z : R) :
    freq P z u * conj (freq P z u') =
      ψ P (Δ u u' * iv P (u.1*u'.1) * z) := by
  rw [freq,freq,← ψ_sub]
  apply ψ_r
  simp only [Δ,map_mul,map_sub,iv_mul hu hv]
  have h₁ := ir hu
  have h₂ := ir hv
  linear_combination -red P z * red P u.2 * red P (iv P u.1) * h₂
    + red P z * red P u'.2 * red P (iv P u'.1) * h₁

theorem freq_orth (hm : P ∈ M w) (hu : IsCoprime u.1 P) (hv : IsCoprime u'.1 P) :
    ∑ z ∈ V w, freq P z u * conj (freq P z u') =
      if P ∣ Δ u u' then (q w:ℂ) else 0 := by
  obtain ⟨hm,hd⟩ := mMem.mp hm
  have hc := (iv_cop (hu.mul_left hv)).symm
  have he : P ∣ Δ u u' * iv P (u.1*u'.1) ↔ P ∣ Δ u u' :=
    ⟨hc.dvd_of_dvd_mul_right,fun h => dvd_mul_of_dvd_left h _⟩
  simp only [← hd,freq_pair hu hv,orth_full hm,he,cqnat]


theorem ray_pair (hm : P ∈ M w) (hu : u ∈ region a H U₀ g L)
    (hv : u' ∈ region a H U₀ g L) (hα : ∀ A ∈ M a, ‖α A‖ ≤ q (12*(s:ℤ)))
    (D h Y B : R) (y : R → R) :
    ‖∑ z ∈ V w, ray a H D g h Y B y α (P,z) u *
      conj (ray a H D g h Y B y α (P,z) u')‖ ≤
    if P ∣ Δ u u' then q (w+24*(s:ℤ)) else 0 := by
  by_cases h₁ : IsCoprime u.1 P
  · by_cases h₂ : IsCoprime u'.1 P
    · let A := tone a H D g h Y B y α u
      let C₀ := tone a H D g h Y B y α u'
      have he (z : R) :
          ray a H D g h Y B y α (P,z) u * conj (ray a H D g h Y B y α (P,z) u') =
            A * conj C₀ * (freq P z u * conj (freq P z u')) := by
        simp only [A,C₀,ray,h₁,h₂,ite_true,map_mul]
        ring
      simp_rw [he]
      rw [← mul_sum,freq_orth hm h₁ h₂]
      split
      · rw [norm_mul,cq_norm,norm_mul,RCLike.norm_conj,tone_norm,tone_norm]
        exact (qmul (qmul (hα _ (sl.mp (reg.mp hu).1).1) (hα _ (sl.mp (reg.mp hv).1).1)
          (norm_nonneg _)) (le_refl _) (by positivity)).trans (qle (by omega))
      rw [mul_zero,norm_zero]
    simp only [ray,ite_eq_right h₂,map_zero,mul_zero,sum_const_zero,norm_zero]
    split <;> first | exact qn _ | exact le_rfl
  simp only [ray,ite_eq_right h₁,zero_mul,sum_const_zero,norm_zero]
  split <;> first | exact qn _ | exact le_rfl

theorem beam_sq (hP : P ∈ M w) (hα : ∀ A ∈ M a, ‖α A‖ ≤ q (12*(s:ℤ)))
    (H : ℕ) (D U₀ g L h Y B : R) (y : R → R) :
    (∑ z ∈ V w, ‖beam a H D U₀ g L h Y B y α (P,z)‖^2) ≤
    ∑ z ∈ region a H U₀ g L ×ˢ region a H U₀ g L,
      if P ∣ Δ z.1 z.2 then q (w+24*(s:ℤ)) else 0 := by
  rw [sum_product]
  refine (norm_square_sum (V w) (region a H U₀ g L)
    (fun z u => ray a H D g h Y B y α (P,z) u)).trans ?_
  exact sum_le_sum fun u hu => sum_le_sum fun u' hv => ray_pair hP hu hv hα D h Y B y

theorem mod_sum (hs : Budget n s) (hd : a+H ≤ 100*n)
    (hu : u ∈ region a H U₀ g L) (hv : u' ∈ region a H U₀ g L)
    (hne : Δ u u' ≠ 0) (w : ℕ) :
    (∑ P ∈ M w, if P ∣ Δ u u' then q (w+24*(s:ℤ)) else 0) ≤ q (w+25*(s:ℤ)) := by
  have hsub : (M w).filter (fun P => P ∣ Δ u u') ⊆ divs (Δ u u') := by
    intro P hP
    obtain ⟨hm,hP⟩ := mem_filter.mp hP
    exact (div_mem hne).mpr ⟨(mMem.mp hm).1,hP⟩
  have hcard := (Nat.cast_le (α := ℝ) |>.mpr (card_le_card hsub)).trans
    (hs.dv hne ((Δdeg (reg.mp hu).1 (reg.mp hv).1).trans hd))
  rw [← sum_filter]
  exact sum_q' hcard (fun _ _ => le_refl _) (by omega)

def second (a H w : ℕ) (g L : R) := max (2*vol a H g L) ((w:ℤ)+vol a H g L)

theorem Layer.beam_second (c : Layer a H U₀ g L) (hs : Budget n s) (hd : a+H ≤ 100*n)
    (hα : ∀ A ∈ M a, ‖α A‖ ≤ q (12*(s:ℤ))) (w : ℕ) (D h Y B Q : R) (y : R → R) :
    (∑ t ∈ arcs w Q, ‖beam a H D U₀ g L h Y B y α t‖^2) ≤
      q (w+second a H w g L+26*(s:ℤ)) := by
  refine (sum_sub (filter_subset _ _) (fun _ _ => sq_nonneg _)).trans ?_
  rw [sum_product]
  refine (sum_le_sum fun P hP => beam_sq hP hα H D U₀ g L h Y B y).trans ?_
  rw [sum_comm,← sum_filter_add_sum_filter_not _ (fun z => Δ z.1 z.2 = 0)]
  let z := vol a H g L
  have hp := hs.big
  unfold second
  refine qsum (x := 2*(w:ℤ)+z+25*s) (y := (w:ℤ)+2*z+25*s) ?_ ?_
    (by unfold z;omega) (by unfold z;omega)
  · refine sum_q' (c.diag hs hd) (y := (w:ℤ)+(w+24*(s:ℤ))) ?_ (by unfold z;omega)
    intro u hu
    refine sum_q (qM w).le fun P _ => ?_
    rw [(mem_filter.mp hu).2,ite_eq_left (dvd_zero P)]
  refine sum_q' (card_sub (card_prod c.rc c.rc) _) (y := w+25*(s:ℤ)) ?_ (by unfold z;omega)
  intro u hu
  obtain ⟨hu,hne⟩ := mem_filter.mp hu
  exact mod_sum hs hd (mem_product.mp hu).1 (mem_product.mp hu).2 hne w

/- Hölder over four slots. Only the exact collisions in each independent
second moment use a diagonal estimate. -/
theorem holder4 {ι : Type} (T : Finset ι) (F : Ix → ι → ℝ) :
    (∑ t ∈ T, ∏ i, F i t)^4 ≤ ∏ i, ∑ t ∈ T, F i t ^ 4 := by
  have pair (i j : Ix) :
      (∑ t ∈ T, (F i t * F j t)^2)^2 ≤
        (∑ t ∈ T, F i t ^ 4) * ∑ t ∈ T, F j t ^ 4 := by
    simp only [mul_pow]
    simp only [show ∀ x : ℝ, x^4 = (x^2)^2 by intro; ring]
    exact sum_mul_sq_le_sq_mul_sq T
      (fun t => F i t ^ 2) (fun t => F j t ^ 2)
  have hh := sum_mul_sq_le_sq_mul_sq T
    (fun t => F 0 t * F 1 t) (fun t => F 2 t * F 3 t)
  have h₁ := pow_le_pow_left₀ (by positivity) hh 2
  rw [mul_pow,← pow_mul] at h₁
  simp only [Fin.prod_univ_four,mul_assoc]
  simp only [mul_assoc] at h₁
  refine h₁.trans ?_
  simpa only [mul_assoc] using mul_le_mul (pair 0 1) (pair 2 3) (by positivity) (by positivity)

theorem holder4_q {ι : Type} {T : Finset ι} {F : Ix → ι → ℝ} {Z : ℤ} {u : Ix → ℤ}
    (h : ∀ i, ∑ t ∈ T, F i t ^ 4 ≤ q (u i)) (he : (∑ i, u i) ≤ 4*Z) :
    (∑ t ∈ T, ∏ i, F i t) ≤ q Z := by
  have ht := (holder4 T F).trans (prod_q (fun i _ => by positivity) (fun i _ => h i))
  rw [show ∀ x : ℝ, x^4 = (x^2)^2 by intro; ring] at ht
  exact qsq (qsq ht (by omega : (∑ i, u i) ≤ 2*(2*Z))) le_rfl

def peak (s a : ℕ) (g : R) : ℤ := (a:ℤ)-g.natDegree+30*s

def mild (a H s : ℕ) (D U₀ h : R) (G : Vec) (y : R → R) (β : Wt) (t : Sample) :=
  ∀ i, ‖signal a H D U₀ h G y β i t‖ ≤ q (peak s a (G i))

theorem signal_sq (B : Stage n s a b H v D) (c : Cluster a H U₀ G)
    (hb : SmallWt a s 12 β) (r w : ℕ) (h : R) (y : R → R) (i : Ix) :
    (∑ t ∈ samples r w h (∏ i, G i), ‖signal a H D U₀ h G y β i t‖^2) ≤
      q (offset r w h + second a H w (G i) (uniqueP U₀ G i) + 26*s) := by
  have hd : a+H ≤ 100*n := by have := B.an; have := B.ha; omega
  rw [samples,sum_product]
  have hb' : ∀ A ∈ M a, ‖β i A‖ ≤ q (12*(s:ℤ)) := hb i
  refine (sum_q (card_prod (qv _).le (qv _).le) (fun t _ =>
    (c.layer i).beam_second B.hs hd hb' w D h t.1 (residue h G t.2 i) (∏ i, G i) y)).trans
    (qle ?_)
  unfold offset
  omega

def fourth (a H s r w : ℕ) (h g L : R) :=
  offset r w h + second a H w g L + 26*s + 2*peak s a g

theorem signal_fourth (B : Stage n s a b H v D) (c : Cluster a H U₀ G)
    (hb : SmallWt a s 12 β) (r w : ℕ) (h : R) (y : R → R) (i : Ix) :
    (∑ t ∈ (samples r w h (∏ i, G i)).filter (mild a H s D U₀ h G y β),
        ‖signal a H D U₀ h G y β i t‖^4) ≤
      q (fourth a H s r w h (G i) (uniqueP U₀ G i)) := by
  let T := samples r w h (∏ i, G i)
  let F := signal a H D U₀ h G y β i
  let T' := T.filter (mild a H s D U₀ h G y β)
  have h₂ : ∑ t ∈ T', ‖F t‖^2 ≤ ∑ t ∈ T, ‖F t‖^2 :=
    sum_sub (filter_subset _ _) fun _ _ => sq_nonneg _
  have h₁ (t : Sample) (ht : t ∈ T') : ‖F t‖^4 ≤ ‖F t‖^2*q (2*peak s a (G i)) := by
    rw [show (4:ℕ) = 2+2 by rfl,pow_add]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) ((mem_filter.mp ht).2 i) 2).trans ?_
    rw [qpow,qiff];omega
  refine (sum_le_sum h₁).trans ?_
  rw [← sum_mul]
  exact qmul (h₂.trans (signal_sq B c hb r w h y i)) (le_refl _) (by positivity)

theorem fourth_le (a H s r w : ℕ) (h g L : R) :
    fourth a H s r w h g L ≤
      (offset r w h + 4*a + 2*H + max 0 ((w:ℤ)-a-H) + 86*s)
       - 3*g.natDegree - L.natDegree := by
  unfold fourth second peak vol
  omega

theorem sum_fourth (B : Stage n s a b H v D) (c : Cluster a H U₀ G)
    (hw : Window n a H v r w U₀ h cost) :
    (∑ i, fourth a H s r w h (G i) (uniqueP U₀ G i)) ≤
      4*(offset r w h + target s a b H + 100*s - U₀.natDegree + cost) := by
  refine (sum_le_sum (fun i _ => fourth_le a H s r w h (G i) (uniqueP U₀ G i))).trans ?_
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← Nat.cast_sum,← Nat.cast_sum,
    ← degV_eq c.mg,← degV_eq c.ml,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h₁ := c.de
  have h₂ := c.twice
  have h₃ := B.band.gaps.2.1
  have h₄ := hw.rt
  have h₅ := hw.c
  unfold shift at h₄
  unfold target
  omega

theorem mild_sum (B : Stage n s a b H v D) (c : Cluster a H U₀ G)
    (hb : SmallWt a s 12 β) (hw : Window n a H v r w U₀ h cost) (y : R → R) :
    (∑ t ∈ (samples r w h (∏ i, G i)).filter (mild a H s D U₀ h G y β),
        ∏ i, ‖signal a H D U₀ h G y β i t‖) ≤
      q (offset r w h + target s a b H + 100*s - U₀.natDegree + cost) :=
  holder4_q (F := fun i t => ‖signal a H D U₀ h G y β i t‖)
    (signal_fourth B c hb r w h y) (sum_fourth B c hw)

def rare (a H s : ℕ) (D U₀ h : R) (G : Vec) (y : R → R) (β : Wt) (i : Ix) (t : Sample) :=
  q (peak s a (G i)) < ‖signal a H D U₀ h G y β i t‖

def RareEstimate (n s : ℕ) : Prop :=
  ∀ {a b H v r w : ℕ} {D U₀ h : R} {G : Vec} {cost : ℤ} {y : R → R} {β : Wt},
    Stage n s a b H v D → Cluster a H U₀ G → price U₀ G < need s b H →
    SmallWt a s 12 β → Window n a H v r w U₀ h cost → ∀ i,
    (((samples r w h (∏ i, G i)).filter (rare a H s D U₀ h G y β i)).card:ℝ)
      ≤ q (degV G + 3*(s:ℤ))

theorem signal_raw (c : Cluster a H U₀ G) (hb : SmallWt a s 12 β)
    (D h : R) (y : R → R) (t : Sample) :
    (∏ i, ‖signal a H D U₀ h G y β i t‖) ≤
      q (4*(a:ℤ)+4*H-price U₀ G-U₀.natDegree+48*s) := by
  have hh (i : Ix) : ‖signal a H D U₀ h G y β i t‖ ≤
      q (vol a H (G i) (uniqueP U₀ G i) + 12*s) :=
    (c.layer i).beam_raw (s := s) (hb i) _ _ _ _ _ _
  refine (prod_q (fun _ _ => norm_nonneg _) (fun i _ => hh i)).trans (qle ?_)
  rw [sum_add_distrib,c.volume,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  omega

theorem rare_card (he : RareEstimate n s) (B : Stage n s a b H v D)
    (c : Cluster a H U₀ G) (hp : price U₀ G < need s b H)
    (hb : SmallWt a s 12 β) (hw : Window n a H v r w U₀ h cost) (y : R → R) :
    (((samples r w h (∏ i, G i)).filter (fun t => ¬mild a H s D U₀ h G y β t)).card:ℝ)
      ≤ q (degV G + 4*(s:ℤ)) := by
  let T := samples r w h (∏ i, G i)
  let W (i : Ix) := T.filter (rare a H s D U₀ h G y β i)
  have hh : T.filter (fun t => ¬mild a H s D U₀ h G y β t) ⊆ univ.biUnion W := by
    intro t ht
    obtain ⟨ht,hh⟩ := mem_filter.mp ht
    obtain ⟨i,hi⟩ := not_forall.mp hh
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨ht,lt_of_not_ge hi⟩⟩
  have hc := (card_le_card hh).trans (card_biUnion_le)
  refine (Nat.cast_le (α := ℝ) |>.mpr hc).trans ?_
  rw [Nat.cast_sum]
  have hu : ((univ : Finset Ix).card:ℝ) ≤ q s := by
    rw [card_univ,Fintype.card_fin]
    exact B.hs.num (by have := B.hs.pos; omega)
  exact sum_q' hu (fun i _ => he (y := y) B c hp hb hw i) (by omega)

theorem RareEstimate.signals (he : RareEstimate n s) : SignalEstimate n s := by
  intro a b H v r w D U₀ h G cost y β B c hp hb hw
  rw [← sum_filter_add_sum_filter_not _ (mild a H s D U₀ h G y β)]
  have h₁ := B.hs.big
  refine qsum (mild_sum B c hb hw y)
    (sum_q (rare_card he B c hp hb hw y) (fun _ _ => signal_raw c hb D h y _)) (by omega) ?_
  have h₂ := B.band.gaps.2.2.1
  have h₃ := hw.lt
  have h₄ := c.rates.2.1
  unfold offset target
  omega

theorem RareEstimate.centered (he : RareEstimate n s) (hs : Budget n s) : Centered n s :=
  CellEstimate.centered (MaskEstimate.cells (SignalEstimate.masks (RareEstimate.signals he))) hs

end Cofactor
