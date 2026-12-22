import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part03Count
import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part20Wave
-- SPDX-License-Identifier: Apache-2.0

-- Spectrum
namespace ShiftFactor.Palette
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] {T : Palette K}
  {A B D E G : Finset T.P} {L M : Finset T.Color} {p q : T.P} {i j : T.Color} {k l : ℕ}

lemma options_empty (T : Palette K) : T.options ∅={∅} := by
  ext A
  rw [mem_options,mem_singleton]
  constructor
  · intro h
    exact card_eq_zero.mp (by rw [h.size];simp)
  rintro rfl
  exact ⟨by simp,by simp⟩

lemma options_one (T : Palette K) (i : T.Color) :
    T.options {i}=(T.bandSet i).image fun p => {p} := by
  ext A
  rw [mem_options,mem_image]
  constructor
  · intro h
    obtain ⟨p,rfl⟩ := card_eq_one.mp (show A.card=1 by rw [h.size];simp)
    exact ⟨p,mem_bandSet.mpr (mem_singleton.mp (h.there p (mem_singleton_self _))),rfl⟩
  rintro ⟨p,hp,rfl⟩
  exact of_one (mem_bandSet.mp hp)

variable [DecidableEq K]

lemma option_pair_inj (hd : Disjoint L M) :
    Set.InjOn (fun x : Finset T.P × Finset T.P => x.1 ∪ x.2)
      ↑((T.options L) ×ˢ (T.options M)) := by
  intro x hx y hy he
  obtain ⟨h1,h2⟩ := mem_product.mp hx
  obtain ⟨h3,h4⟩ := mem_product.mp hy
  rw [mem_options] at h1 h2 h3 h4
  change x.1 ∪ x.2=y.1 ∪ y.2 at he
  apply Prod.ext
  · rw [←keep_pair h1 h2 hd,he,keep_pair h3 h4 hd]
  rw [←keep_pair h2 h1 hd.symm,union_comm,he,union_comm,keep_pair h4 h3 hd.symm]

lemma sum_options_union {R : Type} [AddCommMonoid R] (hd : Disjoint L M)
    (f : Finset T.P → R) :
    ∑ A ∈ T.options (L ∪ M), f A =
      ∑ B ∈ T.options L, ∑ D ∈ T.options M, f (B ∪ D) := by
  rw [T.options_union L M hd,sum_image (option_pair_inj hd),sum_product]

omit [DecidableEq K] in
lemma sum_options {R : Type} [CommSemiring R] (L : Finset T.Color) (w : T.P → R) :
    (∑ A ∈ T.options L, ∏ p ∈ A, w p) = ∏ i ∈ L, ∑ p ∈ T.bandSet i, w p := by
  let _ := Classical.decEq K
  induction L using Finset.induction_on with
  | empty => simp [T.options_empty]
  | @insert i L hi ih =>
    have hd : Disjoint {i} L := disjoint_singleton_left.mpr hi
    rw [prod_insert hi,←ih,←singleton_union,sum_options_union hd,T.options_one,
      sum_image (by intro p _ q _ he; simpa using he),sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [mul_sum]
    refine sum_congr rfl fun A ha => ?_
    rw [prod_union ((of_one (mem_bandSet.mp hp)).disjoint (mem_options.mp ha) hd),prod_singleton]

omit [DecidableEq K] in
lemma sum_rates (hs : L ⊆ T.I) :
    ∑ A ∈ T.options L, T.fuel A ≤ (T.bound:ℝ)^T.u := by
  simp only [T.fuel_eq,sum_options]
  have h1 : (1:ℝ) ≤ T.bound := by exact_mod_cast T.one
  refine le_trans ?_ (pow_le_pow_right₀ h1 (card_le_card hs))
  rw [←prod_const]
  exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => (T.rate_pos _).le)
    (fun i hi => (rate_sum (hs hi)).le.trans (T.cap i))

lemma weigh_subsets (L : Finset T.Color) (G : Finset T.P) (w : T.P → ℝ) :
    (∑ A ∈ T.options L with A ⊆ G, ∏ p ∈ A, w p) =
      ∏ i ∈ L, ∑ p ∈ T.part G i, w p := by
  rw [sum_filter]
  let w' (p : T.P) := if p ∈ G then w p else 0
  refine Eq.trans ?_ ((sum_options L w').trans ?_)
  · refine sum_congr rfl fun A _ => ?_
    by_cases h : A ⊆ G
    · rw [ite_eq_left h]
      exact prod_congr rfl fun _ hp => (ite_eq_left (h hp)).symm
    rw [ite_eq_right h]
    obtain ⟨p,hp,hn⟩ := not_subset.mp h
    exact (prod_eq_zero hp (ite_eq_right hn)).symm
  refine prod_congr rfl fun i _ => ?_
  unfold w'
  rw [←sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  simp [and_comm]

end
end ShiftFactor.Palette

-- Decks
namespace ShiftFactor.Palette
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] {T : Palette K}
  {A B D E G : Finset T.P} {L M : Finset T.Color} {p q : T.P} {i j : T.Color} {k l : ℕ}

variable [DecidableEq K]

def tower (T : Palette K) (k : ℕ) := univ.filter (T.full k)

def deletions (T : Palette K) (G : Finset T.P) :=
  (T.options T.I).filter fun A => A ⊆ G

def cuts (T : Palette K) (G : Finset T.P) :=
  (T.deletions G).image fun A => G \ A

def mult (T : Palette K) (k : ℕ) := (k+1)^T.u

omit [DecidableEq K] in
@[simp] lemma mem_tower : D ∈ T.tower k ↔ T.full k D := by simp [tower]

@[simp] lemma mem_deletions : A ∈ T.deletions G ↔ T.single A ∧ A ⊆ G := by
  simp only [deletions,mem_filter,mem_options,single]

lemma count_deletions (hg : T.full (k+1) G) : (T.deletions G).card=T.mult k := by
  have h := T.weigh_subsets T.I G (fun _ => 1)
  simp only [prod_const_one,sum_const,nsmul_eq_mul,mul_one] at h
  have ht : ((T.deletions G).card:ℝ)=∏ _i ∈ T.I, ((k+1:ℕ):ℝ) := by
    exact h.trans (prod_congr rfl fun i hi => by rw [hg.count _ hi])
  rw [prod_const] at ht
  unfold mult u
  exact_mod_cast ht

lemma mem_cuts : D ∈ T.cuts G ↔ D ⊆ G ∧ T.single (G \ D) := by
  constructor
  · intro h
    obtain ⟨A,ha,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hs⟩ := mem_deletions.mp ha
    exact ⟨sdiff_subset,by rw [Finset.sdiff_sdiff_eq_self hs];exact ha⟩
  rintro ⟨hs,ha⟩
  exact mem_image.mpr ⟨_,mem_deletions.mpr ⟨ha,sdiff_subset⟩,Finset.sdiff_sdiff_eq_self hs⟩

lemma cuts_card (hg : T.full (k+1) G) : (T.cuts G).card=T.mult k := by
  rw [cuts,card_image_of_injOn,count_deletions hg]
  intro A ha B hb he
  exact (Finset.sdiff_sdiff_eq_self (mem_deletions.mp ha).2).symm.trans
    ((congrArg (G \ ·) he).trans (Finset.sdiff_sdiff_eq_self (mem_deletions.mp hb).2))

lemma full_cut (hg : T.full (k+1) G) (hd : D ∈ T.cuts G) : T.full k D := by
  obtain ⟨hs,ha⟩ := mem_cuts.mp hd
  have h := hg.remove ha sdiff_subset
  rwa [Finset.sdiff_sdiff_eq_self hs,Nat.add_sub_cancel] at h

lemma cut_of_full (hg : T.full (k+1) G) (hd : T.full k D) (hs : D ⊆ G) : D ∈ T.cuts G := by
  have h := hg.remove hd hs
  rw [Nat.add_sub_cancel_left] at h
  exact mem_cuts.mpr ⟨hs,h⟩

lemma cut_insert (ha : T.single A) (he : Disjoint A D) : D ∈ T.cuts (D ∪ A) := by
  apply mem_cuts.mpr
  rw [union_sdiff_left,sdiff_eq_self_of_disjoint he]
  exact ⟨subset_union_left,ha⟩

lemma cut_deg (hs : D ⊆ G) : T.deg D+T.deg (G \ D)=T.deg G := by
  rw [←deg_join sdiff_disjoint.symm,union_sdiff_of_subset hs]

lemma cut_value (hs : D ⊆ G) : T.value D*T.value (G \ D)=T.value G := by
  rw [←value_join sdiff_disjoint.symm,union_sdiff_of_subset hs]

lemma cut_fuel (hs : D ⊆ G) : T.fuel D*T.fuel (G \ D)=T.fuel G := by
  rw [←fuel_join sdiff_disjoint.symm,union_sdiff_of_subset hs]

end
end ShiftFactor.Palette

-- Swap
namespace ShiftFactor.Palette
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] {T : Palette K}
  {A B D E G : Finset T.P} {L M : Finset T.Color} {p q : T.P} {i j : T.Color} {k l : ℕ}

def reserve (T : Palette K) (k : ℕ) := ∑ D ∈ T.tower k, T.fuel D

def fresh (T : Palette K) (D : Finset T.P) :=
  (T.options T.I).filter (fun A => Disjoint A D)

@[simp] lemma mem_fresh : A ∈ T.fresh D ↔ T.single A ∧ Disjoint A D := by
  simp only [fresh,mem_filter,mem_options,single]

variable [DecidableEq K]

lemma add_full (hd : T.full k D) (ha : A ∈ T.fresh D) : T.full (k+1) (D ∪ A) :=
  hd.join (mem_fresh.mp ha).1 (mem_fresh.mp ha).2.symm

lemma fresh_back (hd : D ∈ T.cuts G) : G \ D ∈ T.fresh D :=
  mem_fresh.mpr ⟨(mem_cuts.mp hd).2,sdiff_disjoint⟩

lemma fresh_diff (ha : A ∈ T.fresh D) : (D ∪ A) \ D=A := by
  rw [union_sdiff_left,sdiff_eq_self_of_disjoint (mem_fresh.mp ha).2]

lemma fresh_cut (ha : A ∈ T.fresh D) : D ∈ T.cuts (D ∪ A) :=
  cut_insert (mem_fresh.mp ha).1 (mem_fresh.mp ha).2

lemma fresh_inj (D : Finset T.P) : Set.InjOn (fun A => D ∪ A) ↑(T.fresh D) :=
  fun _ ha _ hb he => (fresh_diff ha).symm.trans ((congrArg (· \ D) he).trans (fresh_diff hb))

lemma cut_swap (T : Palette K) (k : ℕ) {R : Type} [AddCommMonoid R]
    (f : Finset T.P → Finset T.P → R) :
    (∑ G ∈ T.tower (k+1), ∑ D ∈ T.cuts G, f G D) =
      ∑ D ∈ T.tower k, ∑ A ∈ T.fresh D, f (D ∪ A) D := by
  have hc (G) (hg : G ∈ T.tower (k+1)) :
      T.cuts G=(T.tower k).filter fun D => D ⊆ G := by
    ext D
    rw [mem_filter,mem_tower]
    exact ⟨fun hd => ⟨full_cut (mem_tower.mp hg) hd,(mem_cuts.mp hd).1⟩,
      fun h => cut_of_full (mem_tower.mp hg) h.1 h.2⟩
  calc
    _ = ∑ G ∈ T.tower (k+1), ∑ D ∈ T.tower k, if D ⊆ G then f G D else 0 := by
      exact sum_congr rfl fun G hg => by rw [hc G hg,sum_filter]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun D hd => ?_
      rw [←sum_filter]
      symm
      refine sum_bij (fun A _ => D ∪ A) ?_ (fun _ ha _ hb h => fresh_inj D ha hb h) ?_ (fun _ _ => rfl)
      · exact fun _ ha => mem_filter.mpr ⟨mem_tower.mpr (add_full (mem_tower.mp hd) ha),subset_union_left⟩
      intro G hg
      obtain ⟨hg,hs⟩ := mem_filter.mp hg
      exact ⟨G \ D,fresh_back (cut_of_full (mem_tower.mp hg) (mem_tower.mp hd) hs),
        union_sdiff_of_subset hs⟩

lemma reserve_succ (T : Palette K) (k : ℕ) :
    (T.mult k:ℝ)*T.reserve (k+1)=
      ∑ D ∈ T.tower k, T.fuel D*∑ A ∈ T.fresh D, T.fuel A := by
  have h := T.cut_swap k (fun G _ => T.fuel G)
  refine Eq.trans ?_ (h.trans ?_)
  · rw [reserve,mul_sum]
    exact sum_congr rfl fun G hg => by rw [sum_const,cuts_card (mem_tower.mp hg),nsmul_eq_mul]
  refine sum_congr rfl fun D _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ ha => fuel_join (mem_fresh.mp ha).2.symm

end
end ShiftFactor.Palette

-- Touch
namespace ShiftFactor.Palette
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] {T : Palette K}
  {A B D E G : Finset T.P} {L M : Finset T.Color} {p q : T.P} {i j : T.Color} {k l : ℕ}

def cost (T : Palette K) : ℝ := (T.bound:ℝ)^T.u/(Fintype.card K:ℝ)^T.low

lemma cost_pos (T : Palette K) : 0<T.cost := by
  have h := T.one
  unfold cost
  positivity

lemma rate_le (T : Palette K) (p : T.P) : T.rate p ≤ 1/(Fintype.card K:ℝ)^T.low := by
  unfold rate normP
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos (α:=K)) (T.min_deg p))

lemma sum_rate_lower (T : Palette K) :
    1 ≤ ∑ A ∈ T.options T.I, T.fuel A := by
  simp only [T.fuel_eq,sum_options]
  exact one_le_prod₀ fun i hi => (T.supply _).trans_eq (rate_sum hi).symm

variable [DecidableEq K]

lemma Filled.erase (ha : T.Filled L 1 A) (hp : p ∈ A) :
    T.Filled (L.erase (T.color p)) 1 (A.erase p) := by
  have he : A.erase p=T.keep (L.erase (T.color p)) A := by
    ext q
    rw [mem_erase,mem_keep,mem_erase]
    exact ⟨fun hh => ⟨hh.2,(fun h => hh.1 (ha.unique hh.2 hp h)),ha.there _ hh.2⟩,
      fun hh => ⟨fun h => hh.2.1 (congrArg _ h),hh.1⟩⟩
  rw [he]
  exact ha.keep (erase_subset _ _)

lemma sum_through (T : Palette K) (p : T.P) :
    ∑ A ∈ T.options T.I with p ∈ A, T.fuel A ≤ T.cost := by
  let S := (T.options T.I).filter fun A => p ∈ A
  have hi : Set.InjOn (fun A => A.erase p) (S : Set (Finset T.P)) := by
    intro A ha B hb he
    exact (insert_erase (mem_filter.mp ha).2).symm.trans
      ((congrArg (insert p) he).trans (insert_erase (mem_filter.mp hb).2))
  have hs : S.image (fun A => A.erase p) ⊆ T.options (T.I.erase (T.color p)) := by
    refine image_subset_iff.mpr fun A h => ?_
    obtain ⟨ha,hp⟩ := mem_filter.mp h
    exact mem_options.mpr ((mem_options.mp ha).erase hp)
  calc
    _ = T.rate p*∑ A ∈ S.image (fun A => A.erase p), T.fuel A := by
      rw [sum_image hi,mul_sum]
      refine sum_congr rfl fun A ha => ?_
      rw [fuel_eq,fuel_eq,mul_prod_erase A _ (mem_filter.mp ha).2]
    _ ≤ (1/(Fintype.card K:ℝ)^T.low)*(T.bound:ℝ)^T.u :=
      mul_le_mul (T.rate_le p)
        ((sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => (T.fuel_pos _).le).trans
          (sum_rates (erase_subset _ _)))
        (sum_nonneg fun _ _ => (T.fuel_pos _).le) (by positivity)
    _ = _ := by unfold cost;ring

lemma touch (T : Palette K) (D : Finset T.P) :
    ∑ A ∈ T.options T.I with ¬Disjoint A D, T.fuel A ≤ D.card*T.cost := by
  have h (A : Finset T.P) : (if ¬Disjoint A D then T.fuel A else 0) ≤
      ∑ p ∈ D, if p ∈ A then T.fuel A else 0 := by
    have hn (p : T.P) (_ : p ∈ D) : 0 ≤ if p ∈ A then T.fuel A else 0 :=
      ite_nonneg (T.fuel_pos _).le le_rfl
    split
    · rename_i hd
      obtain ⟨p,hp,hq⟩ := not_disjoint_iff.mp hd
      exact (ite_eq_left hp (t:=T.fuel A) (e:=0)).ge.trans (single_le_sum hn hq)
    exact sum_nonneg hn
  rw [sum_filter]
  refine (sum_le_sum (fun A _ => h A)).trans ?_
  rw [sum_comm]
  rw [←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun p _ => ?_
  rw [←sum_filter];exact T.sum_through p

lemma fresh_mass (hd : 2*D.card*T.cost ≤ 1) :
    1/2 ≤ ∑ A ∈ T.fresh D, T.fuel A := by
  have he := sum_filter_add_sum_filter_not (T.options T.I) (fun A => Disjoint A D) T.fuel
  calc
    (1:ℝ)/2 = 1-1/2 := by norm_num
    _ ≤ (∑ A ∈ T.options T.I, T.fuel A)-(∑ A ∈ T.options T.I with ¬Disjoint A D, T.fuel A) :=
      sub_le_sub T.sum_rate_lower ((T.touch D).trans (by linarith only [hd]))
    _ = _ := by
      rw [←he,add_sub_cancel_right]
      refine sum_congr ?_ fun _ _ => rfl
      ext A; rw [mem_filter,mem_fresh,mem_options]

end
end ShiftFactor.Palette

-- Reserve
namespace ShiftFactor.Palette
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] {T : Palette K}
  {A B D E G : Finset T.P} {L M : Finset T.Color} {p q : T.P} {i j : T.Color} {k l : ℕ}

variable [DecidableEq K]

omit [DecidableEq K] in
lemma select_sub (T : Palette K) (L : Finset T.Color) (G : Finset T.P)
    (h : ∀ i ∈ L, ∃ p ∈ G, T.color p=i) : ∃ B ⊆ G, T.Filled L 1 B := by
  induction L using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,⟨by simp,by simp⟩⟩
  | @insert i L hi ih =>
    obtain ⟨p,hp,hc⟩ := h i (mem_insert_self _ _)
    obtain ⟨B,hs,hb⟩ := ih fun _ hj => h _ (mem_insert_of_mem hj)
    refine ⟨{p} ∪ B,union_subset (singleton_subset_iff.mpr hp) hs,?_⟩
    rw [←singleton_union]
    exact (of_one hc).merge hb (disjoint_singleton_left.mpr hi)

lemma selected (hg : T.full (k+1) G) (hp : p ∈ G) :
    ∃ A ∈ T.deletions G, p ∈ A := by
  have ht (i) (hi : i ∈ T.I.erase (T.color p)) : ∃ q ∈ G, T.color q=i := by
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (T.part G i).card by rw [hg.count i (mem_erase.mp hi).2];omega)
    exact ⟨q,mem_part.mp hq⟩
  obtain ⟨B,hs,hb⟩ := T.select_sub _ _ ht
  have ha := (of_one (p:=p) rfl).merge hb (disjoint_singleton_left.mpr (notMem_erase _ _))
  rw [singleton_union,insert_erase (T.eligible p)] at ha
  exact ⟨{p} ∪ B,mem_deletions.mpr ⟨ha,union_subset (singleton_subset_iff.mpr hp) hs⟩,
    mem_union_left _ (mem_singleton_self _)⟩

lemma through_cut (hg : T.full (k+1) G) (hp : p ∈ G) :
    ∃ D ∈ T.cuts G, p ∈ G \ D := by
  obtain ⟨A,ha,hp⟩ := selected hg hp
  exact ⟨G \ A,mem_image.mpr ⟨_,ha,rfl⟩,by rw [Finset.sdiff_sdiff_eq_self (mem_deletions.mp ha).2];exact hp⟩

def ample (T : Palette K) (k : ℕ) := 2*((T.u*k:ℕ):ℝ)*T.cost ≤ 1

omit [DecidableEq K] in
lemma mult_pos (T : Palette K) (k : ℕ) : 0 < (T.mult k:ℝ) := by unfold mult;positivity

omit [DecidableEq K] in
lemma ample.sub (h : T.ample k) (hl : l ≤ k) : T.ample l := by
  unfold ample at *
  refine le_trans ?_ h
  have := T.cost_pos
  gcongr

lemma reserve_step (h : T.ample k) :
    T.reserve k ≤ 2*(T.mult k:ℝ)*T.reserve (k+1) := by
  rw [mul_assoc,reserve_succ,mul_sum,reserve]
  refine sum_le_sum fun D hd => ?_
  have hs : D.card=T.u*k := (mem_tower.mp hd).size
  have hm := fresh_mass (D:=D) (by rw [hs];exact h)
  rw [mul_left_comm]
  exact le_mul_of_one_le_right (T.fuel_pos _).le (by linarith only [hm])

lemma ample.pos (h : T.ample k) : 0<T.reserve k := by
  induction k with
  | zero =>
    have he : ∅ ∈ T.tower 0 := mem_tower.mpr ⟨by simp,by simp [part]⟩
    exact (T.fuel_pos ∅).trans_le (single_le_sum (f:=T.fuel) (fun _ _ => (T.fuel_pos _).le) he)
  | succ k ih =>
    have hh := h.sub (Nat.le_succ k)
    exact pos_of_mul_pos_right ((ih hh).trans_le (reserve_step hh))
      (mul_nonneg (by norm_num) (T.mult_pos _).le)

end
end ShiftFactor.Palette

-- Avoid
namespace ShiftFactor.Palette
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] {T : Palette K}
  {A B D E G : Finset T.P} {L M : Finset T.Color} {p q : T.P} {i j : T.Color} {k l : ℕ}

variable [DecidableEq K]

lemma through_bad (hg : T.full (k+1) G) (he : ¬Disjoint G E) :
    T.fuel G ≤ ∑ D ∈ T.cuts G, if ¬Disjoint (G \ D) E then T.fuel G else 0 := by
  obtain ⟨p,hp,hq⟩ := not_disjoint_iff.mp he
  obtain ⟨D,hd,ht⟩ := through_cut hg hp
  have hh : ¬Disjoint (G \ D) E := not_disjoint_iff.mpr ⟨p,ht,hq⟩
  refine le_trans ?_ (single_le_sum (f:=fun D => if ¬Disjoint (G \ D) E then T.fuel G else 0)
    (fun _ _ => ite_nonneg (T.fuel_pos _).le le_rfl) hd)
  rw [ite_eq_left hh]

lemma fresh_bad (D E : Finset T.P) :
    (∑ A ∈ T.fresh D, if ¬Disjoint ((D ∪ A) \ D) E then T.fuel (D ∪ A) else 0) ≤
    T.fuel D*(E.card*T.cost) := by
  calc
    _ = T.fuel D*∑ A ∈ T.fresh D with ¬Disjoint A E, T.fuel A := by
      rw [sum_filter,mul_sum]
      exact sum_congr rfl fun A ha => by
        rw [fresh_diff ha,fuel_join (mem_fresh.mp ha).2.symm,mul_ite,mul_zero]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (T.touch E)) (T.fuel_pos _).le
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (T.fuel_pos _).le)
      intro A ha
      obtain ⟨hm,he⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_options.mpr (mem_fresh.mp hm).1,he⟩

lemma avoid_cost (E : Finset T.P) (h : T.ample k) :
    ∑ G ∈ T.tower (k+1) with ¬Disjoint G E, T.fuel G ≤
      2*T.mult k*T.reserve (k+1)*(E.card*T.cost) := by
  rw [sum_filter]
  have h1 := T.cut_swap k (fun G D => if ¬Disjoint (G \ D) E then T.fuel G else 0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (reserve_step h)
    (mul_nonneg (Nat.cast_nonneg E.card) T.cost_pos.le))
  rw [reserve,sum_mul]
  refine le_trans ?_ (h1.le.trans (sum_le_sum fun D _ => fresh_bad D E))
  refine sum_le_sum fun G hg => ?_
  split
  · exact through_bad (mem_tower.mp hg) (by assumption)
  exact sum_nonneg fun _ _ => ite_nonneg (T.fuel_pos _).le le_rfl

lemma inverse_cost (h : T.ample k) :
    1 ≤ T.reserve k * (Fintype.card K:ℝ)^(T.u*k*T.high) := by
  have he : (T.tower k).Nonempty := by
    by_contra hn
    have hz := not_nonempty_iff_eq_empty.mp hn
    have := h.pos
    simp [reserve,hz] at this
  obtain ⟨D,hd⟩ := he
  have h1 : T.fuel D ≤ T.reserve k := single_le_sum (fun _ _ => (T.fuel_pos _).le) hd
  have h2 : T.deg D ≤ T.u*k*T.high := by
    have h2 := T.deg_le D
    rw [(mem_tower.mp hd).size] at h2
    exact h2
  have hg : (1:ℝ) = T.fuel D*(Fintype.card K:ℝ)^T.deg D := by
    unfold fuel normP deg
    rw [one_div,inv_mul_cancel₀ (by positivity)]
  exact hg.le.trans (mul_le_mul h1
    (pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos (α:=K)) h2) (by positivity) h.pos.le)

end
end ShiftFactor.Palette

-- Hankel
namespace ShiftFactor
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] {y i j l : ℕ} {ω : Freq K y} {P Q : K[X]}

lemma ballC (h : P ∈ ball K i) (c : K) : C c * P ∈ ball K i := by
  by_cases hc : c=0
  · rw [hc,map_zero,zero_mul];exact zero_ball _ _
  exact mem_ball.mpr ((length_mul (C_ne_zero.mpr hc)).mpr (by simpa using mem_ball.mp h))

lemma ballX (h : P ∈ ball K i) : X*P ∈ ball K (i+1) :=
  mem_ball.mpr ((length_mul X_ne_zero).mpr (by simpa using mem_ball.mp h))

lemma kills.mono (h : kills ω P j) (hi : i ≤ j) : kills ω P i :=
  fun _ hx => h _ (ball_mono hx hi)

lemma kills.add (h : kills ω P i) (k : kills ω Q i) : kills ω (P+Q) i := by
  intro F hf
  rw [add_mul,wave_add,h _ hf,k _ hf,one_mul]

lemma kills.scale (h : kills ω P i) (c : K) : kills ω (C c*P) i := by
  intro F hf
  rw [mul_comm (C c),mul_assoc]
  exact h _ (ballC hf c)

lemma kills.shift (h : kills ω P (i+1)) : kills ω (X*P) i := by
  intro F hf
  rw [mul_comm X,mul_assoc]
  exact h _ (ballX hf)

def nulls (ω : Freq K y) (i j : ℕ) :=
  (ball K i).filter fun P => kills ω P j

lemma mem_nulls : P ∈ nulls ω i j ↔ P ∈ ball K i ∧ kills ω P j := mem_filter

lemma null_sum (ω : Freq K y) (i j : ℕ) :
    ∑ P ∈ ball K i, ∑ Q ∈ ball K j, wave ω (P*Q) =
      (nulls ω i j).card * (Fintype.card K:ℂ)^j := by
  simp_rw [wave_sum]
  rw [←sum_filter,sum_const,nsmul_eq_mul];rfl

lemma null_flip (ω : Freq K y) (i j : ℕ) :
    (nulls ω i j).card * Fintype.card K^j = (nulls ω j i).card * Fintype.card K^i := by
  have he : (nulls ω i j).card * (Fintype.card K:ℂ)^j =
      (nulls ω j i).card * (Fintype.card K:ℂ)^i := by
    rw [←null_sum,←null_sum,sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm]
  exact_mod_cast he

lemma null_nonzero (h : 1 < (nulls ω i j).card) :
    ∃ P ∈ nulls ω i j, P ≠ 0 := by
  classical
  by_contra! hn
  have hs : nulls ω i j ⊆ {0} := fun P hp => mem_singleton.mpr (hn P hp)
  exact h.not_ge ((card_le_card hs).trans_eq (card_singleton _))

lemma small_null_major [DecidableEq K] (h : 1 < (nulls ω l (y-l)).card) :
    ω ∈ majors K y l := by
  obtain ⟨P,hp,hn⟩ := null_nonzero h
  obtain ⟨h1,h2⟩ := mem_nulls.mp hp
  have hd := mem_ball.mp h1
  rw [degree_eq_natDegree hn] at hd
  norm_cast at hd
  refine mem_majors.mpr ⟨normalize P,mem_upto.mpr
    ⟨monic_normalize hn,by rw [natDegree_normalize];exact hd.le⟩,?_⟩
  rw [normalize_apply,Polynomial.coe_normUnit,mul_comm]
  exact (h2.scale _).mono (Nat.sub_le _ _)

end
end ShiftFactor
