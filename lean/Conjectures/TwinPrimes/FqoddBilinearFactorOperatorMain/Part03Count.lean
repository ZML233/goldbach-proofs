import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part02Monic
-- SPDX-License-Identifier: Apache-2.0

-- Count
namespace ShiftFactor.Local
open Finset
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [Fintype E]

lemma row_count {t a : E} (ht : t ≠ 0) (ha : a ≠ 0) :
    ∑ b : E, (slice t a b).card = (Fintype.card E-2)^3 + 2*(Fintype.card E)^2 := by
  have h0 := mem_univ (0:E)
  have ha' : a ∈ univ.erase 0 := mem_erase.mpr ⟨ha,mem_univ _⟩
  have hh : ∑ b ∈ ((univ.erase 0).erase a), (slice t a b).card = (Fintype.card E-2)^3 := by
    calc
      _ = ∑ _b ∈ ((univ.erase (0:E)).erase a), (Fintype.card E-2)^2 := by
        refine sum_congr rfl fun b hb => ?_
        obtain ⟨hba,hb'⟩ := mem_erase.mp hb
        exact slice_good ht ha (mem_erase.mp hb').1 (Ne.symm hba)
      _ = _ := by
        rw [sum_const,smul_eq_mul,card_erase_of_mem ha',card_erase_of_mem h0,card_univ,
          Nat.sub_sub]
        ring
  rw [←sum_erase_add _ _ h0,←sum_erase_add _ _ ha',hh,
    slice_triv t a a (by simp),slice_triv t a 0 (by simp)]
  ring

lemma count_exact {t : E} (ht : t ≠ 0) :
    (survivors t).card =
      (Fintype.card E-1)*((Fintype.card E-2)^3+2*(Fintype.card E)^2) + (Fintype.card E)^3 := by
  rw [count,←sum_erase_add _ _ (mem_univ (0:E))]
  congr 1
  · calc
      _ = ∑ _a ∈ univ.erase (0:E), ((Fintype.card E-2)^3+2*(Fintype.card E)^2) :=
        sum_congr rfl fun a ha => row_count ht (mem_erase.mp ha).1
      _ = _ := by rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ]
  · simp_rw [fun b => slice_triv t 0 b (by simp)]
    rw [sum_const,smul_eq_mul,card_univ]
    ring

def dead (x : ℝ) := 4*(x-1)^2*(x-2)

lemma live_count {t : E} (ht : t ≠ 0) :
    ((survivors t).card : ℝ) = (Fintype.card E:ℝ)^4 - dead (Fintype.card E) := by
  have hq : 2 ≤ Fintype.card E := Fintype.one_lt_card
  rw [count_exact ht]
  push_cast [Nat.cast_sub hq,Nat.cast_sub (by omega : 1 ≤ Fintype.card E)]
  unfold dead
  ring

end
end ShiftFactor.Local

-- Density
namespace ShiftFactor.Local
open Finset
open scoped Classical
noncomputable section

def weight (x : ℝ) := x^4 / (x^4 - dead x) - 1

variable {x : ℝ}

lemma dead_nonneg (hx : 8 ≤ x) : 0 ≤ dead x := by
  have hd : 0 ≤ x-2 := by linarith
  unfold dead
  positivity

lemma dead_le (hx : 8 ≤ x) : dead x ≤ 4*x^3 := by
  unfold dead
  nlinarith [mul_nonneg (by linarith : 0 ≤ 4*x-5) (by linarith : 0 ≤ x)]

lemma dead_lower (hx : 8 ≤ x) : 4*x^3 - 16*x^2 ≤ dead x := by
  unfold dead
  linarith

lemma live_pos (hx : 8 ≤ x) : 0 < x^4 - dead x := by
  have h : 0 < x := by linarith
  linarith [dead_le hx,mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ x^3),
    show 0 < x^3 by positivity]

lemma weight_nonneg (hx : 8 ≤ x) : 0 ≤ weight x := by
  unfold weight
  rw [sub_nonneg,le_div_iff₀ (live_pos hx)]
  linarith [dead_nonneg hx]

lemma weight_le (hx : 8 ≤ x) : weight x ≤ 8 / x := by
  have h : 0 < x := by linarith
  unfold weight
  rw [sub_le_iff_le_add,div_le_iff₀ (live_pos hx)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (dead_le hx) h.le,
    mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ x^3),dead_le hx]

lemma weight_log (hx : 8 ≤ x) {ε : ℝ} (he : 16 ≤ ε*x) :
    (4-ε) / x ≤ Real.log (weight x+1) := by
  have h : 0 < x := by linarith
  have hp := live_pos hx
  have hb := Real.log_le_sub_one_of_pos (show 0 < (x^4 - dead x)/x^4 by positivity)
  unfold weight
  rw [sub_add_cancel,←inv_div (x^4-dead x) (x^4),Real.log_inv]
  have hl : (4-ε) / x ≤ 1 - (x^4 - dead x)/x^4 := by
    field_simp
    linarith only [dead_lower hx,mul_le_mul_of_nonneg_right he (sq_nonneg x)]
  linarith only [hb,hl]

theorem weight_eq {E : Type} [Field E] [Fintype E] {t : E} (ht : t ≠ 0)
    (h8 : (8:ℝ) ≤ Fintype.card E) :
    ((survivors t).card:ℝ)*(weight (Fintype.card E)+1) = Fintype.card (Quad E) := by
  unfold weight
  rw [live_count ht,sub_add_cancel,mul_div_cancel₀ _ (live_pos h8).ne']
  simp [Quad]
  ring

end
end ShiftFactor.Local

-- Residue
namespace ShiftFactor
open Finset Polynomial
open scoped Classical
noncomputable section

variable {K : Type} [Field K]

def primeP (P : K[X]) := P.Monic ∧ Irreducible P

lemma primeP.coprime {P Q : K[X]} (hp : primeP P) (hq : primeP Q) (hne : P ≠ Q) :
    IsCoprime P Q :=
  hp.2.coprime_iff_not_dvd.mpr fun hd =>
    hne (eq_of_monic_of_associated hp.1 hq.1 (hp.2.associated_of_dvd hq.2 hd))

lemma mk_mod_remainder (P g : K[X]) :
    AdjoinRoot.mk P (g %ₘ P) = AdjoinRoot.mk P g := by
  have h := congrArg (AdjoinRoot.mk P) (modByMonic_add_div g P)
  rwa [map_add,map_mul,AdjoinRoot.mk_eq_zero.mpr (dvd_refl P),zero_mul,add_zero] at h

lemma lift_one {D P : K[X]} (hp : primeP P) (hD : IsCoprime D P) (v : AdjoinRoot P) :
    ∃ g : K[X], g.natDegree < D.natDegree + P.natDegree ∧ D ∣ g ∧ AdjoinRoot.mk P g = v := by
  obtain ⟨v₀,rfl⟩ := AdjoinRoot.mk_surjective v
  obtain ⟨x,y,hxy⟩ := hD
  have hh : AdjoinRoot.mk P x * AdjoinRoot.mk P D = 1 := by
    have h := congrArg (AdjoinRoot.mk P) hxy
    rwa [map_add,map_mul,map_mul,AdjoinRoot.mk_eq_zero.mpr (dvd_refl P),
      mul_zero,add_zero,map_one] at h
  refine ⟨D*((x*v₀) %ₘ P),?_,dvd_mul_right _ _,?_⟩
  · exact natDegree_mul_le.trans_lt (Nat.add_lt_add_left
      (natDegree_modByMonic_lt _ hp.1 hp.2.ne_one) _)
  rw [map_mul,mk_mod_remainder,map_mul,←mul_assoc,mul_comm _ (AdjoinRoot.mk P x),hh,one_mul]

variable [Fintype K]

def normP (P : K[X]) : ℝ := (Fintype.card K : ℝ)^P.natDegree

lemma normP_eq {P : K[X]} (hp : primeP P) [Fintype (AdjoinRoot P)] :
    normP P = Fintype.card (AdjoinRoot P) := by
  rw [Module.card_eq_pow_finrank (K:=K), (AdjoinRoot.powerBasis hp.2.ne_zero).finrank,
    AdjoinRoot.powerBasis_dim,Nat.cast_pow]
  rfl

def quadProj (P : K[X]) (z : Quad (K[X])) : Quad (AdjoinRoot P) :=
  ((AdjoinRoot.mk P z.1.1,AdjoinRoot.mk P z.1.2),
    (AdjoinRoot.mk P z.2.1,AdjoinRoot.mk P z.2.2))

omit [Fintype K] in
lemma quadProj_add (P : K[X]) (x y : Quad (K[X])) :
    quadProj P (x+y) = quadProj P x + quadProj P y := by
  simp [quadProj,Prod.mk_add_mk]

end
end ShiftFactor

-- Palette
namespace ShiftFactor
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K]

structure Palette (K : Type) [Field K] [Fintype K] where
  m : ℕ
  I : Finset (Fin m)
  B : Fin m → Finset (K[X])
  low : ℕ
  high : ℕ
  bound : ℕ
  lo : Fin m → ℕ
  hi : Fin m → ℕ
  good : ∀ i, ∀ P ∈ B i, primeP P ∧ lo i ≤ P.natDegree ∧ P.natDegree ≤ hi i
  apart : ∀ i j, i ≠ j → Disjoint (B i) (B j)
  lower : ∀ i, low ≤ lo i
  upper : ∀ i, hi i ≤ high
  gap : ∀ i, 4*(∑ j ∈ I with j < i, hi j) ≤ lo i
  supply : ∀ i, 1 ≤ ∑ P ∈ B i, 1/normP P
  cap : ∀ i, (∑ P ∈ B i, 1/normP P) ≤ bound
  one : 1 ≤ bound

namespace Palette
variable (T : Palette K)

abbrev Color := Fin T.m
abbrev P := ↥(T.I.sigma (α:=fun _ => K[X]) T.B)

def color (p : T.P) : T.Color := p.val.fst
def val (p : T.P) : K[X] := p.val.snd

lemma eligible (p : T.P) : T.color p ∈ T.I := (mem_sigma.mp p.property).1
lemma contains (p : T.P) : T.val p ∈ T.B (T.color p) := (mem_sigma.mp p.property).2
lemma prime (p : T.P) : primeP (T.val p) := (T.good _ _ (T.contains p)).1
lemma rank (p : T.P) : T.lo (T.color p) ≤ (T.val p).natDegree ∧
    (T.val p).natDegree ≤ T.hi (T.color p) := (T.good _ _ (T.contains p)).2

lemma min_deg (p : T.P) : T.low ≤ (T.val p).natDegree := (T.lower _).trans (T.rank p).1
lemma max_deg (p : T.P) : (T.val p).natDegree ≤ T.high := (T.rank p).2.trans (T.upper _)

lemma val_inj : Function.Injective T.val := by
  intro p q he
  have hc : T.color p=T.color q := by
    by_contra hn
    exact disjoint_left.mp (T.apart _ _ hn) (T.contains p) (he.symm ▸ T.contains q)
  apply Subtype.ext
  exact Sigma.ext hc (heq_of_eq he)

lemma cop {p q : T.P} (h : p ≠ q) : IsCoprime (T.val p) (T.val q) :=
  (T.prime p).coprime (T.prime q) (fun he => h (T.val_inj he))

def value (S : Finset T.P) := ∏ p ∈ S, T.val p
def deg (S : Finset T.P) := (T.value S).natDegree
def fuel (S : Finset T.P) : ℝ := 1/normP (T.value S)
def rate (p : T.P) : ℝ := 1/normP (T.val p)
def u := T.I.card

lemma monic (S : Finset T.P) : (T.value S).Monic :=
  monic_prod_of_monic _ _ fun p _ => (T.prime p).1

lemma nz (S : Finset T.P) : T.value S ≠ 0 := (T.monic S).ne_zero

lemma deg_eq (S : Finset T.P) : T.deg S=∑ p ∈ S, (T.val p).natDegree :=
  natDegree_prod _ _ fun p _ => (T.prime p).2.ne_zero

lemma deg_le (S : Finset T.P) : T.deg S ≤ S.card*T.high := by
  rw [T.deg_eq]
  simpa only [sum_const,smul_eq_mul] using sum_le_sum (s:=S) fun p _ => T.max_deg p

lemma fuel_eq (S : Finset T.P) : T.fuel S=∏ p ∈ S, T.rate p := by
  unfold fuel rate normP
  rw [prod_div_distrib,prod_const_one,prod_pow_eq_pow_sum,←T.deg_eq]
  rfl

lemma rate_pos (p : T.P) : 0<T.rate p := by unfold rate normP;positivity
lemma fuel_pos (S : Finset T.P) : 0<T.fuel S := by unfold fuel normP;positivity

variable {T} {S G : Finset T.P} {p : T.P} {f : K[X]}

lemma dvd_value : T.val p ∣ T.value S ↔ p ∈ S := by
  refine ⟨fun hd => ?_,fun hp => dvd_prod_of_mem _ hp⟩
  by_contra hn
  have hc : IsCoprime (T.val p) (T.value S) :=
    IsCoprime.prod_right fun _ hq => T.cop fun he => hn (he.symm ▸ hq)
  exact (T.prime p).2.not_isUnit (hc.isUnit_of_dvd hd)

lemma value_dvd : T.value S ∣ f ↔ ∀ p ∈ S, T.val p ∣ f :=
  ⟨fun hd _ hp => (dvd_value.mpr hp).trans hd,
    fun h => prod_dvd_of_coprime (fun _ _ _ _ hn => T.cop hn) h⟩

lemma value_inj (T : Palette K) : Function.Injective T.value := by
  intro S G h
  ext p
  rw [←dvd_value,←dvd_value,h]

lemma cop_iff : IsCoprime (T.value S) (T.value G) ↔ Disjoint S G := by
  constructor
  · intro h
    refine disjoint_left.mpr fun p hp hq => (T.prime p).2.not_isUnit ?_
    exact h.isUnit_of_dvd' (dvd_value.mpr hp) (dvd_value.mpr hq)
  intro h
  exact IsCoprime.prod_left fun _ hp => IsCoprime.prod_right fun _ hq =>
    T.cop (fun he => disjoint_left.mp h hp (he.symm ▸ hq))

end Palette

end
end ShiftFactor

-- Quota
namespace ShiftFactor.Palette
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] {T : Palette K}
  {A B D E G : Finset T.P} {L M : Finset T.Color} {p q : T.P} {i j : T.Color} {k l : ℕ}

def part (T : Palette K) (A : Finset T.P) (i : T.Color) :=
  A.filter fun p => T.color p=i

def bandSet (T : Palette K) (i : T.Color) := T.part univ i

structure Filled (T : Palette K) (L : Finset T.Color) (k : ℕ) (A : Finset T.P) : Prop where
  there : ∀ p ∈ A, T.color p ∈ L
  count : ∀ i ∈ L, (T.part A i).card=k

abbrev full (T : Palette K) (k : ℕ) (A : Finset T.P) := T.Filled T.I k A
abbrev single (T : Palette K) (A : Finset T.P) := T.Filled T.I 1 A

@[simp] lemma mem_part : p ∈ T.part A i ↔ p ∈ A ∧ T.color p=i := mem_filter

@[simp] lemma mem_bandSet : p ∈ T.bandSet i ↔ T.color p=i := by simp [bandSet]

lemma band_value [DecidableEq K] (hi : i ∈ T.I) :
    (T.bandSet i).image T.val=T.B i := by
  ext F
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    rw [←mem_bandSet.mp hp]
    exact T.contains p
  intro h
  let p : T.P := ⟨⟨i,F⟩,mem_sigma.mpr ⟨hi,h⟩⟩
  exact mem_image.mpr ⟨p,mem_bandSet.mpr rfl,rfl⟩

lemma rate_sum (hi : i ∈ T.I) :
    ∑ p ∈ T.bandSet i, T.rate p = ∑ F ∈ T.B i, 1/normP F := by
  rw [←band_value hi,sum_image T.val_inj.injOn]
  rfl

lemma Filled.size (h : T.Filled L k A) : A.card=L.card*k := by
  have hm : (A : Set T.P).MapsTo T.color L := fun p hp => h.there p hp
  rw [card_eq_sum_card_fiberwise hm]
  exact (sum_congr rfl (fun i hi => h.count i hi)).trans (by simp)

lemma Filled.unique (h : T.Filled L 1 A) (hp : p ∈ A) (hq : q ∈ A)
    (he : T.color p=T.color q) : p=q := by
  obtain ⟨r,hr⟩ := card_eq_one.mp (h.count _ (h.there q hq))
  have h1 : p ∈ T.part A (T.color q) := mem_part.mpr ⟨hp,he⟩
  have h2 : q ∈ T.part A (T.color q) := mem_part.mpr ⟨hq,rfl⟩
  rw [hr,mem_singleton] at h1 h2
  exact h1.trans h2.symm

lemma Filled.take (h : T.Filled L 1 A) (hi : i ∈ L) :
    ∃ p ∈ A, T.color p=i := by
  obtain ⟨p,hp⟩ := card_eq_one.mp (h.count _ hi)
  exact ⟨p,mem_part.mp (show p ∈ T.part A i by rw [hp];simp)⟩

lemma Filled.empty_part (h : T.Filled L k A) (hi : i ∉ L) : T.part A i=∅ :=
  eq_empty_of_forall_notMem fun p hp => hi ((mem_part.mp hp).2 ▸ h.there p (mem_part.mp hp).1)

lemma Filled.disjoint (ha : T.Filled L k A) (hb : T.Filled M l B) (hd : Disjoint L M) :
    Disjoint A B := disjoint_left.mpr fun _ hp hq =>
  disjoint_left.mp hd (ha.there _ hp) (hb.there _ hq)

variable [DecidableEq K]

lemma value_join (hd : Disjoint A B) : T.value (A ∪ B)=T.value A*T.value B := prod_union hd

lemma deg_join (hd : Disjoint A B) : T.deg (A ∪ B)=T.deg A+T.deg B := by
  rw [T.deg_eq,T.deg_eq,T.deg_eq,sum_union hd]

lemma fuel_join (hd : Disjoint A B) : T.fuel (A ∪ B)=T.fuel A*T.fuel B := by
  rw [T.fuel_eq,T.fuel_eq,T.fuel_eq,prod_union hd]

lemma Filled.join (ha : T.Filled L k A) (hb : T.Filled L l B) (hd : Disjoint A B) :
    T.Filled L (k+l) (A ∪ B) := by
  refine ⟨fun p hp => (mem_union.mp hp).elim (ha.there p) (hb.there p),?_⟩
  intro i hi
  have ht : Disjoint (T.part A i) (T.part B i) := hd.mono (filter_subset _ _) (filter_subset _ _)
  have hh : T.part (A ∪ B) i=T.part A i ∪ T.part B i := filter_union _ _ _
  rw [hh,card_union_of_disjoint ht,ha.count _ hi,hb.count _ hi]

lemma Filled.remove (ha : T.Filled L k A) (hb : T.Filled L l B) (hs : B ⊆ A) :
    T.Filled L (k-l) (A \ B) := by
  refine ⟨fun p hp => ha.there p (mem_sdiff.mp hp).1,?_⟩
  intro i hi
  have he : T.part (A \ B) i=T.part A i \ T.part B i := by
    ext p;simp only [mem_part,mem_sdiff];tauto
  rw [he,card_sdiff_of_subset (show T.part B i ⊆ T.part A i from filter_subset_filter _ hs),ha.count i hi,hb.count i hi]

end
end ShiftFactor.Palette

-- SliceSet
namespace ShiftFactor.Palette
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] {T : Palette K}
  {A B D E G : Finset T.P} {L M : Finset T.Color} {p q : T.P} {i j : T.Color} {k l : ℕ}

def keep (T : Palette K) (L : Finset T.Color) (A : Finset T.P) :=
  A.filter (fun p => T.color p ∈ L)

@[simp] lemma mem_keep : p ∈ T.keep L A ↔ p ∈ A ∧ T.color p ∈ L := mem_filter

lemma keep_sub (T : Palette K) (L : Finset T.Color) (A : Finset T.P) :
    T.keep L A ⊆ A := filter_subset _ _

lemma Filled.keep (h : T.Filled L k A) (hm : M ⊆ L) : T.Filled M k (T.keep M A) := by
  refine ⟨fun _ hp => (mem_keep.mp hp).2,?_⟩
  intro i hi
  have he : T.part (T.keep M A) i=T.part A i := by
    ext p
    simp only [mem_part,mem_keep]
    exact ⟨fun hh => ⟨hh.1.1,hh.2⟩,fun hh => ⟨⟨hh.1,hh.2.symm ▸ hi⟩,hh.2⟩⟩
  rw [he,h.count i (hm hi)]

lemma Filled.keep_self (h : T.Filled L k A) : T.keep L A=A :=
  filter_true_of_mem fun p hp => h.there p hp

lemma Filled.keep_empty (h : T.Filled L k A) (hd : Disjoint L M) : T.keep M A=∅ :=
  eq_empty_of_forall_notMem fun _ hp =>
    disjoint_left.mp hd (h.there _ (mem_keep.mp hp).1) (mem_keep.mp hp).2

lemma Filled.deg_upper (h : T.Filled L 1 A) : T.deg A ≤ ∑ i ∈ L, T.hi i := by
  have hm : (A : Set T.P).MapsTo T.color L := fun p hp => h.there p hp
  rw [deg_eq,←sum_fiberwise_of_maps_to hm]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨p,hp⟩ := card_eq_one.mp (h.count _ hi)
  change ∑ p ∈ T.part A i, (T.val p).natDegree ≤ _
  have hh : T.color p=i := (mem_part.mp (show p ∈ T.part A i by rw [hp];simp)).2
  rw [hp,sum_singleton,←hh]
  exact (T.rank _).2

variable [DecidableEq K]

lemma part_union (T : Palette K) (A B : Finset T.P) (i : T.Color) :
    T.part (A ∪ B) i=T.part A i ∪ T.part B i := filter_union _ _ _

lemma keep_union (T : Palette K) (L : Finset T.Color) (A B : Finset T.P) :
    T.keep L (A ∪ B)=T.keep L A ∪ T.keep L B := filter_union _ _ _

lemma keep_colors (T : Palette K) (L M : Finset T.Color) (A : Finset T.P) :
    T.keep (L ∪ M) A=T.keep L A ∪ T.keep M A := by
  ext p
  simp only [mem_keep,mem_union,and_or_left]

lemma Filled.merge (ha : T.Filled L k A) (hb : T.Filled M k B) (hd : Disjoint L M) :
    T.Filled (L ∪ M) k (A ∪ B) := by
  refine ⟨fun p hp => (mem_union.mp hp).elim (fun hh => mem_union_left _ (ha.there p hh))
    (fun hh => mem_union_right _ (hb.there p hh)),?_⟩
  intro i hi
  rw [part_union]
  rcases mem_union.mp hi with h|h
  · rw [hb.empty_part (disjoint_left.mp hd h),union_empty,ha.count i h]
  rw [ha.empty_part (disjoint_left.mp hd.symm h),empty_union,hb.count i h]

omit [DecidableEq K] in
lemma of_one (hp : T.color p=i) : T.Filled {i} 1 {p} := by
  subst i
  refine ⟨?_,?_⟩
  · simp
  intro j hj
  rw [mem_singleton.mp hj,part,filter_true_of_mem (by simp),card_singleton]

def options (T : Palette K) (L : Finset T.Color) :=
  univ.filter (T.Filled L 1)

omit [DecidableEq K] in
@[simp] lemma mem_options : A ∈ T.options L ↔ T.Filled L 1 A := by simp [options]

lemma options_union (T : Palette K) (L M : Finset T.Color) (hd : Disjoint L M) :
    T.options (L ∪ M) = ((T.options L) ×ˢ (T.options M)).image (fun x => x.1 ∪ x.2) := by
  ext A
  constructor
  · intro h
    have ha := mem_options.mp h
    refine mem_image.mpr ⟨(T.keep L A,T.keep M A),mem_product.mpr ⟨
      mem_options.mpr (ha.keep subset_union_left),mem_options.mpr (ha.keep subset_union_right)⟩,?_⟩
    exact (T.keep_colors L M A).symm.trans ha.keep_self
  intro h
  obtain ⟨⟨B,C⟩,hm,rfl⟩ := mem_image.mp h
  obtain ⟨h1,h2⟩ := mem_product.mp hm
  exact mem_options.mpr ((mem_options.mp h1).merge (mem_options.mp h2) hd)

lemma keep_pair (ha : T.Filled L k A) (hb : T.Filled M k B) (hd : Disjoint L M) :
    T.keep L (A ∪ B)=A := by rw [keep_union,ha.keep_self,hb.keep_empty hd.symm,union_empty]

end
end ShiftFactor.Palette
