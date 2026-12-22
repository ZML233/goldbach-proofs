import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part27Rank
import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part24Matching
-- SPDX-License-Identifier: Apache-2.0

-- Room
namespace ShiftFactor
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] {i j n : ℕ} {F G D : K[X]}

lemma ball_nat (hf : F ∈ ball K i) (h : F ≠ 0) : F.natDegree < i := by
  have ht := mem_ball.mp hf
  rw [degree_eq_natDegree h] at ht
  exact_mod_cast ht

lemma nat_ball (hf : F.natDegree < i) : F ∈ ball K i :=
  mem_ball.mpr (degree_le_natDegree.trans_lt (by exact_mod_cast hf))

lemma ball_dvd (hf : F ∈ ball K i) (hg : G ∣ F) (h : F ≠ 0) :
    G.natDegree < i := (natDegree_le_of_dvd hg h).trans_lt (ball_nat hf h)

lemma ball_small (hf : F ∈ ball K i) (hg : G ∣ F) (h : i ≤ G.natDegree) : F=0 :=
  by_contra fun hn => h.not_gt (ball_dvd hf hg hn)

lemma mul_ball (h : G ∈ ball K j) (hd : F.natDegree+j ≤ n) : F*G ∈ ball K n := by
  by_cases hf : F=0
  · rw [hf,zero_mul];exact zero_ball _ _
  exact mem_ball.mpr ((length_mul hf).mpr (mem_ball.mp (ball_mono h (by omega))))

lemma ball_mul (hf : F ∈ ball K i) (hg : G ∈ ball K j) (h : i+j ≤ n+1) :
    F*G ∈ ball K n := by
  by_cases he : F=0
  · rw [he,zero_mul];exact zero_ball _ _
  exact mul_ball hg (by have := ball_nat hf he;omega)

lemma unmul_ball (hf : F ≠ 0) (hh : F*G ∈ ball K i) (h : i ≤ F.natDegree+j) :
    G ∈ ball K j :=
  ball_mono (mem_ball.mpr ((length_mul hf).mp (mem_ball.mp hh))) (by omega)

lemma ball_mul_iff (hg : G ≠ 0) :
    F*G ∈ ball K n ↔ F ∈ ball K (n-G.natDegree) := by
  rw [mem_ball,mem_ball,mul_comm F,length_mul hg]

lemma ball_of_mul (hf : F ≠ 0) (hh : F*G ∈ ball K i) : G ∈ ball K i :=
  unmul_ball hf hh (Nat.le_add_left _ _)

lemma mod_ball (hd : D.Monic) (he : D.natDegree=i) (F : K[X]) :
    F %ₘ D ∈ ball K i := by
  rw [mem_ball,←he,←degree_eq_natDegree hd.ne_zero]
  exact degree_modByMonic_lt _ hd

lemma center_mod (hd : D.Monic) (he : D.natDegree=i) (F : K[X]) :
    ∃ A : K[X], F+A*D ∈ ball K i := by
  refine ⟨-(F /ₘ D),?_⟩
  rw [neg_mul,mul_comm,←sub_eq_add_neg,sub_eq_iff_eq_add.mpr (modByMonic_add_div F D).symm]
  exact mod_ball hd he F

variable [DecidableEq K]

lemma monic_ball (hf : F ∈ monics K n) (hg : G ∈ ball K n) :
    F+G ∈ monics K n := monic_perturb hf (mem_ball.mp hg)

lemma ball_diff (hf : F ∈ monics K n) (hg : G ∈ monics K n) : F-G ∈ ball K n :=
  mem_ball.mpr (degree_between hf hg)

lemma ball_iff_monic (hf : F ∈ monics K n) :
    G ∈ monics K n ↔ G-F ∈ ball K n :=
  ⟨fun h => ball_diff h hf,fun h => by simpa using monic_ball hf h⟩

lemma center_monic (hd : D.Monic) (he : D.natDegree=i) (F : K[X]) :
    ∃ A : K[X], F+A*D ∈ monics K i := by
  obtain ⟨A,hA⟩ := center_mod hd he F
  refine ⟨1+A,?_⟩
  rw [add_mul,one_mul,add_left_comm]
  exact monic_ball (mem_monics.mpr ⟨hd,he⟩) hA

end
end ShiftFactor

-- Frame
namespace ShiftFactor
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

structure Frame (K : Type) [Field K] where
  den : K[X]
  num : K[X]
  mon : den.Monic

namespace Frame
variable {K : Type} [Field K] (f : Frame K) {s U : ℕ} {u v z : Point K}

def height := f.den.natDegree
def form (z : Point K) := f.den*z.1 + f.num*z.2

lemma den_ne : f.den ≠ 0 := f.mon.ne_zero
lemma form_first : f.form (first K) = f.den := by simp [form,first]
lemma form_add (u v : Point K) : f.form (u+v)=f.form u + f.form v := by simp [form];ring
lemma form_sub (u v : Point K) : f.form (u-v)=f.form u - f.form v := by simp [form];ring
lemma form_mul (A : K[X]) (u : Point K) : f.form (A • u)=A*f.form u := by simp [form];ring
lemma det_eq (u v : Point K) : f.den*area u v=f.form u*v.2-f.form v*u.2 := by
  unfold area form;ring

variable [Fintype K]
def atZero (t : K[X]) : Point K := (-((f.num*t) /ₘ f.den),t)
def slab (s : ℕ) := @image _ _ (Classical.decEq _) f.atZero (ball K s)

lemma zero_small (t : K[X]) : f.form (f.atZero t) ∈ ball K f.height := by
  change f.den * -((f.num*t) /ₘ f.den) + f.num*t ∈ _
  rw [add_comm,mul_neg,←sub_eq_add_neg,sub_eq_iff_eq_add.mpr (modByMonic_add_div _ _).symm]
  exact mod_ball f.mon rfl _

lemma unique (hu : f.form u ∈ ball K f.height) (hv : f.form v ∈ ball K f.height)
    (he : u.2=v.2) : u=v := by
  have ht := ball_sub hu hv
  rw [form,form,he,add_sub_add_right_eq_sub,←mul_sub] at ht
  have hz := ball_small ht (dvd_mul_right ..) (le_refl f.height)
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left f.den_ne)) he

lemma mem_slab : z ∈ f.slab s ↔ z.2 ∈ ball K s ∧ f.form z ∈ ball K f.height := by
  let _ := Classical.decEq (Point K)
  rw [slab,mem_image]
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨ht,f.zero_small t⟩
  exact fun h => ⟨z.2,h.1,f.unique (f.zero_small _) h.2 rfl⟩

lemma slab_card (s : ℕ) : (f.slab s).card=Fintype.card K^s := by
  let _ := Classical.decEq (Point K)
  rw [slab,card_image_of_injective _ (show Function.Injective f.atZero from
    fun _ _ he => congrArg Prod.snd he),ball_card]

lemma slab_add (hu : u ∈ f.slab s) (hv : v ∈ f.slab s) : u+v ∈ f.slab s := by
  obtain ⟨hu,h1⟩ := f.mem_slab.mp hu
  obtain ⟨hv,h2⟩ := f.mem_slab.mp hv
  exact f.mem_slab.mpr ⟨ball_add hu hv,by rw [f.form_add];exact ball_add h1 h2⟩

lemma slab_sub (hu : u ∈ f.slab s) (hv : v ∈ f.slab s) : u-v ∈ f.slab s := by
  obtain ⟨hu,h1⟩ := f.mem_slab.mp hu
  obtain ⟨hv,h2⟩ := f.mem_slab.mp hv
  exact f.mem_slab.mpr ⟨ball_sub hu hv,by rw [f.form_sub];exact ball_sub h1 h2⟩

lemma slab_zero (s : ℕ) : (0 : Point K) ∈ f.slab s := by
  exact f.mem_slab.mpr ⟨zero_ball _ _,by rw [show f.form 0=0 by simp [form]];exact zero_ball _ _⟩

lemma vertical_ne (hu : u ∈ f.slab s) (hne : u ≠ 0) : u.2 ≠ 0 := fun he =>
  hne (f.unique (f.mem_slab.mp hu).2 (f.mem_slab.mp (f.slab_zero s)).2 he)

end Frame

end
end ShiftFactor

-- Deck
namespace ShiftFactor.Frame
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] (f : Frame K) {s j : ℕ} {u v z : Point K}

lemma area_bound {U : ℕ} (hu : u.2 ∈ ball K s) (hv : v.2 ∈ ball K s)
    (hu' : f.form u ∈ ball K (U+1)) (hv' : f.form v ∈ ball K (U+1)) (he : f.height=U) :
    area u v ∈ ball K s := by
  refine unmul_ball f.den_ne (i:=U+s) ?_ (by rw [←he];exact le_rfl)
  rw [f.det_eq]
  exact ball_sub (ball_mul hu' hv (by omega)) (ball_mul hv' hu (by omega))

lemma slab_area (hu : u ∈ f.slab s) (hv : v ∈ f.slab s) : area u v ∈ ball K s := by
  obtain ⟨h1,h2⟩ := f.mem_slab.mp hu
  obtain ⟨h3,h4⟩ := f.mem_slab.mp hv
  exact f.area_bound h1 h3 (ball_mono h2 (Nat.le_succ _)) (ball_mono h4 (Nat.le_succ _)) rfl

variable [DecidableEq K]

def deck (s : ℕ) := (f.slab s).image (first K + ·)

lemma shift_slab : z ∈ f.deck s ↔ z-first K ∈ f.slab s := by
  rw [deck,mem_image]
  exact ⟨by rintro ⟨x,hx,rfl⟩;simpa using hx,fun h => ⟨_,h,add_sub_cancel ..⟩⟩

lemma mem_deck : z ∈ f.deck s ↔ z.2 ∈ ball K s ∧ f.form z ∈ monics K f.height := by
  rw [f.shift_slab,f.mem_slab,f.form_sub,f.form_first,
    ←ball_iff_monic (n:=f.height) (mem_monics.mpr ⟨f.mon,(rfl : f.den.natDegree=f.height)⟩)]
  simp [first]

lemma deck_card (s : ℕ) : (f.deck s).card = Fintype.card K^s := by
  rw [deck,card_image_of_injective _ (add_right_injective _),f.slab_card]

lemma first_mem (s : ℕ) : first K ∈ f.deck s :=
  f.mem_deck.mpr ⟨zero_ball _ _,by rw [f.form_first];exact mem_monics.mpr ⟨f.mon,rfl⟩⟩

lemma moved (hu : u ∈ f.deck s) (hv : v ∈ f.slab s) : u+v ∈ f.deck s := by
  obtain ⟨h1,h2⟩ := f.mem_deck.mp hu
  obtain ⟨h3,h4⟩ := f.mem_slab.mp hv
  exact f.mem_deck.mpr ⟨ball_add h1 h3,by rw [f.form_add];exact monic_ball h2 h4⟩

lemma diff (hu : u ∈ f.deck s) (hv : v ∈ f.deck s) : u-v ∈ f.slab s := by
  rw [←sub_sub_sub_cancel_right _ _ (first K)]
  exact f.slab_sub (f.shift_slab.mp hu) (f.shift_slab.mp hv)

lemma ceiling (hu : u ∈ f.deck s) : f.form u ∈ ball K (f.height+1) :=
  nat_ball (by rw [(mem_monics.mp (f.mem_deck.mp hu).2).2];omega)

lemma deck_area (hu : u ∈ f.deck s) (hv : v ∈ f.deck s) : area u v ∈ ball K s :=
  f.area_bound (f.mem_deck.mp hu).1 (f.mem_deck.mp hv).1 (f.ceiling hu) (f.ceiling hv) rfl

lemma area_unique (hz : z ∈ f.deck s) (hp : indiv z) (hu : u ∈ f.deck s) (hv : v ∈ f.deck s)
    (he : area z u=area z v) : u=v := by
  obtain ⟨a,ha⟩ := area_zero hp (show area z (u-v)=0 by rw [area_sub,he,sub_self])
  have ht := (f.mem_slab.mp (f.diff hu hv)).2
  obtain ⟨hm,hd⟩ := mem_monics.mp (f.mem_deck.mp hz).2
  rw [ha,f.form_mul] at ht
  have hn := ball_small ht (dvd_mul_left ..) hd.symm.le
  rw [(mul_eq_zero.mp hn).resolve_right hm.ne_zero,zero_smul] at ha
  exact sub_eq_zero.mp ha

end
end ShiftFactor.Frame

-- Squeeze
namespace ShiftFactor
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] {n h s : ℕ} {F G : K[X]}

def leadSlice (n h : ℕ) (F : K[X]) (i : Fin h) := F.coeff (n-h+i.val)

lemma slice_eq (hf : F ∈ ball K n) (hg : G ∈ ball K n)
    (he : leadSlice n h F=leadSlice n h G) : F-G ∈ ball K (n-h) := by
  have hh := mem_ball.mp (ball_sub hf hg)
  rw [degree_lt_iff_coeff_zero] at hh
  rw [mem_ball,degree_lt_iff_coeff_zero]
  intro i hi
  by_cases hn : n ≤ i
  · exact hh i hn
  have hm := congrFun he ⟨i-(n-h),by omega⟩
  simp only [leadSlice,Nat.add_sub_of_le hi] at hm
  rw [coeff_sub,hm,sub_self]

namespace Frame
variable (f : Frame K) {z : Point K}

def short (s h : ℕ) (z : Point K) :=
  z.2 ∈ ball K (s-h) ∧ f.form z ∈ ball K (f.height-h)

lemma squeeze (ht : h+h<s) : ∃ z : Point K, z ≠ 0 ∧ f.short s h z := by
  let T : Finset ((Fin h → K) × (Fin h → K)) := univ
  have hc : T.card < (f.slab s).card := by
    simp only [T,card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,←pow_add,f.slab_card]
    exact pow_lt_pow_right₀ Fintype.one_lt_card ht
  let g := fun z : Point K => (leadSlice s h z.2,leadSlice f.height h (f.form z))
  obtain ⟨u,hu,v,hv,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f:=g) (fun _ _ => mem_univ _)
  obtain ⟨hu,hu'⟩ := f.mem_slab.mp hu
  obtain ⟨hv,hv'⟩ := f.mem_slab.mp hv
  exact ⟨u-v,sub_ne_zero.mpr hne,slice_eq hu hv (Prod.mk.inj he).1,
    by rw [f.form_sub];exact slice_eq hu' hv' (Prod.mk.inj he).2⟩

lemma short_mem (hz : f.short s h z) : z ∈ f.slab s :=
  f.mem_slab.mpr ⟨ball_mono hz.1 (Nat.sub_le ..),ball_mono hz.2 (Nat.sub_le ..)⟩

lemma short_unmul {P : K[X]} (hp : P ≠ 0) (hz : f.short s h (P • z)) : f.short s h z :=
  ⟨ball_of_mul hp hz.1,ball_of_mul hp (by rw [←f.form_mul];exact hz.2)⟩

variable [DecidableEq K]

lemma direction (ht : h+h<s) : ∃ z : Point K, indiv z ∧ z.2 ≠ 0 ∧ f.short s h z := by
  obtain ⟨⟨A,B⟩,hne,hv⟩ := f.squeeze ht
  have hb : B ≠ 0 := f.vertical_ne (f.short_mem hv) hne
  let g := GCDMonoid.gcd A B
  have hg : g ≠ 0 := gcd_ne_zero_of_right hb
  have h1 : g*(A/g)=A := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left A B)
  have h2 : g*(B/g)=B := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right A B)
  have he : g • (A/g,B/g) = (A,B) := Prod.ext h1 h2
  refine ⟨(A/g,B/g),isCoprime_div_gcd_div_gcd hb,?_,f.short_unmul hg (he.symm ▸ hv)⟩
  exact right_ne_zero_of_mul (show g*(B/g) ≠ 0 by rwa [h2])

end Frame

end
end ShiftFactor

-- Direction
namespace ShiftFactor.Frame
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] {f : Frame K} {w u : Point K} {s h r : ℕ}

structure Axis (f : Frame K) (s r : ℕ) (w : Point K) : Prop where
  pos : 0 < r
  fits : r ≤ s
  prim : indiv w
  vertical : w.2 ≠ 0
  along : ∀ a : K[X], a • w ∈ f.slab s ↔ a ∈ ball K r

def balanced (f : Frame K) (s h : ℕ) :=
  ∀ z, z.2 ≠ 0 → z.2 ∈ ball K h → f.form z ∉ ball K (f.height-(s-h))

lemma short_iff : f.short s h w ↔ (X:K[X])^h • w ∈ f.slab s := by
  rw [f.mem_slab,Prod.smul_snd,smul_eq_mul,f.form_mul,mem_ball,mem_ball,
    length_mul (pow_ne_zero h X_ne_zero),length_mul (pow_ne_zero h X_ne_zero),natDegree_X_pow]
  simp only [short,mem_ball]

lemma axis_of (hv : w.2 ≠ 0) (hp : indiv w) (hs : f.short s h w) :
    ∃ r, h<r ∧ Axis f s r w := by
  let r := if f.form w=0 then s-w.2.natDegree else
    min (s-w.2.natDegree) (f.height-(f.form w).natDegree)
  have h1 : w.2.natDegree < s-h := ball_nat hs.1 hv
  have h2 : h<r ∧ r ≤ s := by
    unfold r
    split
    · omega
    rename_i he
    have h3 := ball_nat hs.2 he
    omega
  refine ⟨r,h2.1,Nat.zero_lt_of_lt h2.1,h2.2,hp,hv,?_⟩
  intro a
  rw [f.mem_slab,Prod.smul_snd,smul_eq_mul,f.form_mul,ball_mul_iff hv]
  by_cases he : f.form w=0
  · simp [r,he,zero_ball]
  rw [ball_mul_iff he]
  unfold r
  rw [ite_eq_right he]
  generalize s-w.2.natDegree = i
  generalize f.height-(f.form w).natDegree = j
  rcases le_total i j with hj | hj
  · rw [min_eq_left hj,and_iff_left_of_imp (fun h => ball_mono h hj)]
  rw [min_eq_right hj,and_iff_right_of_imp (fun h => ball_mono h hj)]

lemma Axis.small (ha : Axis f s r w) (hh : h<r) : f.short s h w := by
  rw [short_iff,ha.along]
  exact nat_ball (by rw [natDegree_X_pow];exact hh)

lemma Axis.dual_size (ha : Axis f s r w) (hb : f.balanced s h) :
    h ≤ s-r := by
  by_contra! he
  have ht := ha.fits
  have hs := ha.small (show s-h < r by have := ha.pos;omega)
  exact hb w ha.vertical (ball_mono hs.1 (by omega)) hs.2

lemma Axis.area_bound (ha : Axis f s r w) (hu : u ∈ f.slab s) : area w u ∈ ball K (s-r) := by
  have ht := ha.fits
  have hr := ha.pos
  have hw := ha.small (show r-1 < r by omega)
  obtain ⟨hu,hv⟩ := f.mem_slab.mp hu
  refine unmul_ball f.den_ne (i:=f.height+(s-r)) ?_ (le_refl _)
  rw [f.det_eq]
  by_cases he : f.height < r-1
  · have hz : f.form w=0 := ball_small hw.2 (one_dvd _) (by omega)
    rw [hz,zero_mul,zero_sub]
    exact ball_neg (ball_mul hv hw.1 (by omega))
  exact ball_sub (ball_mul hw.2 hu (by omega)) (ball_mul hv hw.1 (by omega))

variable [DecidableEq K]

lemma balanced.axis (hb : f.balanced s h) (ht : h+h<s) :
    ∃ r w, Axis f s r w ∧ h ≤ r ∧ h ≤ s-r := by
  obtain ⟨w,hp,hv,hs⟩ := f.direction ht
  obtain ⟨r,hr,ha⟩ := axis_of hv hp hs
  exact ⟨r,w,ha,hr.le,ha.dual_size hb⟩

end
end ShiftFactor.Frame

-- AxisCount
namespace ShiftFactor.Frame
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] {f : Frame K} {w u : Point K}
  {s h r : ℕ} {S : Finset (Point K)} {T U : Finset K[X]}

omit [Fintype K] in
lemma line_count [DecidableEq K] (hp : indiv w)
    (ht : ∀ v ∈ S, area w v ∈ T)
    (hu : ∀ v ∈ S, ∀ u ∈ S, ∀ a : K[X], v-u=a • w → a ∈ U) :
    S.card ≤ T.card * U.card := by
  refine card_cover (T:=T) (fun t => S.filter fun v => area w v=t) ?_ ?_
  · exact fun v hv => ⟨_,ht v hv,mem_filter.mpr ⟨hv,rfl⟩⟩
  intro t _
  rcases eq_empty_or_nonempty (S.filter fun v => area w v=t) with he|⟨z,hz⟩
  · rw [he,card_empty];omega
  obtain ⟨hz,hzt⟩ := mem_filter.mp hz
  refine le_trans (card_le_card (t:=U.image fun a => a • w+z) ?_) card_image_le
  intro v hv
  obtain ⟨hv,hvt⟩ := mem_filter.mp hv
  obtain ⟨a,ha⟩ := area_zero hp (v:=v-z) (by rw [area_sub,hvt,hzt,sub_self])
  exact mem_image.mpr ⟨a,hu v hv z hz a ha,(eq_add_of_sub_eq ha).symm⟩

lemma Axis.all [DecidableEq K] (ha : Axis f s r w) :
    (f.slab s).image (area w) = ball K (s-r) := by
  refine eq_of_subset_of_card_le (image_subset_iff.mpr fun v hv => ha.area_bound hv) ?_
  have he := line_count (S:=f.slab s) (T:=(f.slab s).image (area w)) (U:=ball K r)
    ha.prim (fun v hv => mem_image_of_mem _ hv)
    (fun _ hv _ hu a h => (ha.along a).mp (h ▸ f.slab_sub hv hu))
  apply le_of_mul_le_mul_right _ (card_pos.mpr (show (ball K r).Nonempty from ⟨_,zero_ball _ _⟩))
  refine le_trans ?_ he
  rw [ball_card,ball_card,←pow_add,Nat.sub_add_cancel ha.fits,f.slab_card]

def radical (f : Frame K) (s : ℕ) (ω : Freq K s) :=
  (f.slab s).filter fun u => ∀ v ∈ f.slab s, wave ω (area u v) = 1

lemma mem_radical {ω : Freq K s} :
    u ∈ f.radical s ω ↔ u ∈ f.slab s ∧ ∀ v ∈ f.slab s, wave ω (area u v) = 1 := mem_filter

lemma radical_sub {ω : Freq K s} {v : Point K}
    (hu : u ∈ f.radical s ω) (hv : v ∈ f.radical s ω) : u-v ∈ f.radical s ω := by
  obtain ⟨hu,h1⟩ := mem_radical.mp hu
  obtain ⟨hv,h2⟩ := mem_radical.mp hv
  refine mem_radical.mpr ⟨f.slab_sub hu hv,fun z hz => ?_⟩
  rw [area_sub_left,wave_sub,h1 _ hz,h2 _ hz,map_one,one_mul]

lemma Axis.left_ann {ω : Freq K s} (ha : Axis f s r w) (hu : u ∈ f.radical s ω) :
    area w u ∈ nulls ω (s-r) r := by
  refine mem_nulls.mpr ⟨ha.area_bound (mem_radical.mp hu).1,fun a haz => ?_⟩
  have h := (mem_radical.mp hu).2 (a • w) ((ha.along a).mpr haz)
  rw [mul_comm,←area_mul_left,area_flip,wave_neg,h,map_one]

lemma Axis.right_ann [DecidableEq K] {ω : Freq K s} (ha : Axis f s r w)
    {a : K[X]} (hu : a • w ∈ f.radical s ω) : a ∈ nulls ω r (s-r) := by
  refine mem_nulls.mpr ⟨(ha.along a).mp (mem_radical.mp hu).1,fun t ht => ?_⟩
  rw [←ha.all] at ht
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
  rw [←area_mul_left]
  exact (mem_radical.mp hu).2 _ hv

theorem radical_count [DecidableEq K] {ω : Freq K s} {l : ℕ} (hb : f.balanced s h)
    (ht : h+h<s) (hl : l ≤ h) (hm : ω ∉ majors K s l) :
    (f.radical s ω).card ≤ Fintype.card K^(s-2*l) := by
  obtain ⟨r,w,ha,h1,h2⟩ := hb.axis ht
  have hu := ha.fits
  have he : s-r+r=s := Nat.sub_add_cancel hu
  refine (line_count ha.prim (fun _ hu => ha.left_ann hu)
    (fun _ hv _ hu _ he => ha.right_ann (he ▸ radical_sub hv hu))).trans ?_
  refine (Nat.mul_le_mul (minor_nulls hm (hl.trans h2) (hl.trans h1) he)
    (minor_nulls hm (hl.trans h1) (hl.trans h2) (by omega))).trans_eq ?_
  rw [←pow_add,show s-r-l+(r-l)=s-2*l by omega]

end
end ShiftFactor.Frame
