import Conjectures.TwinPrimes.F3bgcFlatSliceTypeOneAndPnt.Basic

/-
SPDX-License-Identifier: Apache-2.0
Short directions, packing, and congruence fibres. The packing argument
uses just one shortest vector and the area pairing on two coordinates.
-/

open Polynomial Finset
open scoped Classical
noncomputable section
namespace FlatThree

variable {A B C : Type} {i j k m n D : ℕ}

theorem nPow {i j : ℕ} (h : i ≤ j) : (3:ℕ)^i ≤ 3^j :=
  Nat.pow_le_pow_right (by decide) h

theorem pack [DecidableEq B] {s : Finset A} {t : Finset B}
    (f : A → B) (hm : ∀ a ∈ s, f a ∈ t)
    (ht : t.card ≤ 3^i) (hf : ∀ b ∈ t, (s.filter fun a => f a = b).card ≤ 3^j)
    (h : i+j ≤ k) : s.card ≤ 3^k := by
  apply (card_le_mul_card_image_of_maps_to hm _ hf).trans
  rw [mul_comm]
  exact (Nat.mul_le_mul_right _ ht).trans ((pow_add _ _ _).symm.le.trans (nPow h))

theorem packImg [DecidableEq B] {s : Finset A} (f : A → B)
    (ht : (s.image f).card ≤ 3^i) (hf : ∀ b, (s.filter fun a => f a = b).card ≤ 3^j)
    (h : i+j ≤ k) : s.card ≤ 3^k :=
  pack f (fun _ ha => mem_image_of_mem _ ha) ht (fun b _ => hf b) h

theorem packRange [DecidableEq B] {s : Finset A} {t : Finset B}
    (f : A → B) (hm : ∀ a ∈ s, f a ∈ t) (ht : t.card ≤ 3^i)
    (hi : ∀ a ∈ s, ∀ b ∈ s, f a = f b → a = b) : s.card ≤ 3^i :=
  (card_le_card_of_injOn f (fun _ ha => hm _ ha) (fun _ ha _ hb => hi _ ha _ hb)).trans ht

theorem packStep [DecidableEq B] {s : Finset A} {t : Finset B}
    (f : A → B) (hm : ∀ a ∈ s, f a ∈ t)
    (ht : t.card ≤ 3^i)
    (hf : ∀ b ∈ t, ∀ u : Finset A, (∀ a ∈ u, a ∈ s ∧ f a = b) → u.card ≤ 3^j)
    (h : i+j ≤ k) : s.card ≤ 3^k :=
  pack f hm ht (fun b hb => hf b hb _ fun _ ha => mem_filter.mp ha) h

theorem packTrans {A : Type} [AddCommGroup A] [DecidableEq A]
    {s t u : Finset A} (ht : t.card = 3^j) (hu : u.card = 3^k)
    (hm : ∀ x ∈ s, ∀ y ∈ t, x+y ∈ u)
    (hi : ∀ x ∈ s, ∀ y ∈ s, ∀ v ∈ t, ∀ w ∈ t, x-y = v-w → x = y) :
    s.card ≤ 3^(k-j) := by
  have h : (s ×ˢ t).card ≤ u.card := by
    apply card_le_card_of_injOn (fun p => p.1+p.2)
    · rintro ⟨x,y⟩ hxy
      exact hm _ (mem_product.mp hxy).1 _ (mem_product.mp hxy).2
    · rintro ⟨x,v⟩ h₁ ⟨y,w⟩ h₂ he
      obtain ⟨hx,hv⟩ := mem_product.mp h₁
      obtain ⟨hy,hw⟩ := mem_product.mp h₂
      change x+v = y+w at he
      have e : x = y := hi _ hx _ hy _ hw _ hv (by rw [sub_eq_sub_iff_add_eq_add, he, add_comm y])
      subst y
      exact Prod.ext rfl (add_left_cancel he)
  rw [card_product, ht, hu] at h
  exact Nat.le_of_mul_le_mul_right (h.trans (by rw [← pow_add]; exact nPow (by omega)))
    (by positivity : 0 < (3:ℕ)^j)

theorem packV {s : Finset R} (hs : s ⊆ V n)
    (hi : ∀ x ∈ s, ∀ y ∈ s, x-y ∈ V m → x = y) : s.card ≤ 3^(n-m) := by
  have h := packTrans (s := s) (vCard (min m n)) (vCard n)
    (fun _ hx _ hy => vAdd (hs hx) (vMono hy (min_le_right _ _)))
    (fun x hx y hy _ hv _ hw he => hi x hx y hy (he.symm ▸ vMono (vSub hv hw) (min_le_left _ _)))
  rwa [show n - min m n = n-m by omega] at h

theorem uniform_count [DecidableEq B] {s : Finset A} {t : Finset B}
    (f : A → B) (hm : ∀ a ∈ s, f a ∈ t) (hs : s.card = t.card*k)
    (hf : ∀ b ∈ t, (s.filter fun a => f a = b).card ≤ k) :
    ∀ b ∈ t, (s.filter fun a => f a = b).card = k := by
  apply (sum_eq_sum_iff_of_le hf).mp
  rw [← card_eq_sum_card_fiberwise (s := s) (t := t) (f := f) (fun _ ha => hm _ ha),
    hs, sum_const, smul_eq_mul]

theorem sum_translate {A N : Type} [AddCommGroup A] [DecidableEq A] [AddCommMonoid N]
    (s : Finset A) (f : A → N) (a : A) (h : ∀ x ∈ s, x+a ∈ s) :
    ∑ x ∈ s, f (x+a) = ∑ x ∈ s, f x := by
  have hi : Function.Injective (fun x : A => x+a) := fun _ _ => add_right_cancel
  have he : s.image (fun x => x+a) = s :=
    eq_of_subset_of_card_le (image_subset_iff.mpr h) (card_image_of_injective _ hi).symm.le
  exact (sum_image (s := s) (f := f) hi.injOn).symm.trans (by rw [he])

def sol (n : ℕ) (d b : R) : Finset Pt :=
  (box n).filter fun p => d ∣ G p - b

theorem sol_mem {p : Pt} {d b : R} : p ∈ sol n d b ↔ p ∈ box n ∧ d ∣ G p - b :=
  mem_filter

theorem sol_image (hok : ok n) (d b : R) :
    @Finset.filter R (fun F => d ∣ F - b) (Classical.decPred _) (flat n) =
      (sol n d b).image G := by
  rw [flat_eq hok, filter_image, sol]

def Clump (d : R) (s : Finset Pt) : Prop :=
  ∀ p ∈ s, ∀ q ∈ s, d ∣ G (p-q)

theorem sol_clump (n : ℕ) (d b : R) : Clump d (sol n d b) := by
  intro p hp q hq
  rw [G_sub, ← sub_sub_sub_cancel_right (G p) (G q) b]
  exact dvd_sub (sol_mem.mp hp).2 (sol_mem.mp hq).2

theorem sol_shift {p r : Pt} {d b : R} (hp : p ∈ sol n d b) (hr : d ∣ G r)
    (ht : r ∈ sq (n/3)) : p+r ∈ sol n d b := by
  obtain ⟨h,h'⟩ := sol_mem.mp hp
  refine sol_mem.mpr ⟨box_add h ht,?_⟩
  rw [G_add, add_sub_right_comm]
  exact dvd_add h' hr

theorem small_vector {d : R} (hd : d.Monic) :
    ∃ p : Pt, p ≠ 0 ∧ d ∣ G p ∧ height p ≤ d.natDegree / 2 := by
  let l := d.natDegree / 2 + 1
  have hc : (V d.natDegree).card < (sq l).card := by
    rw [vCard, sq_card]
    apply Nat.pow_lt_pow_right (by decide)
    unfold l
    omega
  obtain ⟨p,hp,q,hq,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := fun p => G p % d) (fun p _ => vMod hd (G p))
  refine ⟨p-q,sub_ne_zero.mpr hne,by rw [G_sub]; exact eq_mod_iff.mp he,?_⟩
  exact Nat.le_of_lt_succ ((sq_iff.mp (sq_sub hp hq)).resolve_left (sub_ne_zero.mpr hne))

structure Frame where
  u : Pt
  t : Pt
  g : R
  unit : area u t = 1
  mon : g.Monic

namespace Frame

def w (f : Frame) : Pt := scale f.g f.u
def α (f : Frame) : ℕ := height f.w
def γ (f : Frame) : ℕ := f.g.natDegree
def x (f : Frame) (p : Pt) : R := area p f.t
def y (f : Frame) (p : Pt) : R := area f.u p

theorem un (f : Frame) : f.u ≠ 0 := basis_ne f.unit
theorem gn (f : Frame) : f.g ≠ 0 := f.mon.ne_zero
theorem wn (f : Frame) : f.w ≠ 0 := by
  intro h
  have hx := congrArg (area · f.t) h
  rw [w, area_sc, f.unit, mul_one] at hx
  exact f.gn (hx.trans (by simp [area]))

theorem ag (f : Frame) : f.α = f.γ + height f.u := height_scale f.gn f.un

theorem expand (f : Frame) (p : Pt) : scale (f.x p) f.u + scale (f.y p) f.t = p :=
  area_expand f.unit p

theorem x_shift (f : Frame) (p : Pt) (a : R) :
    f.x (p + scale a f.w) = f.x p + f.g*a := by
  rw [x,w,scale_mul,coord_shift f.unit, mul_comm a]
  rfl

theorem y_shift (f : Frame) (p : Pt) (a : R) : f.y (p + scale a f.w) = f.y p := by
  rw [y,area_add,w,scale_mul,area_scale,area_self,mul_zero,add_zero]
  rfl

def Short (f : Frame) (d : R) : Prop :=
  d ∣ G f.w ∧ f.α ≤ d.natDegree/2 ∧ ∀ p : Pt, p ≠ 0 → d ∣ G p → f.α ≤ height p

theorem shortest {d : R} (hd : d.Monic) : ∃ f : Frame, f.Short d := by
  obtain ⟨p,hp,hpd,hpa⟩ := small_vector hd
  let s := (sq (d.natDegree/2+1)).filter fun q => q ≠ 0 ∧ d ∣ G q
  have hs : p ∈ s := mem_filter.mpr ⟨sq_iff.mpr (.inr (Nat.lt_succ_of_le hpa)),hp,hpd⟩
  obtain ⟨q,hq,hmin⟩ := exists_min_image s height ⟨p,hs⟩
  obtain ⟨_,hn,hdiv⟩ := mem_filter.mp hq
  obtain ⟨u,t,ht,he⟩ := primitive hn
  let f : Frame := ⟨u,t,common q,ht,common_mon hn⟩
  have hw : f.w = q := he.symm
  refine ⟨f,?_⟩
  rw [Short,α,hw]
  have hl := (hmin p hs).trans hpa
  refine ⟨hdiv,hl,fun r hr hh => ?_⟩
  by_contra! h
  exact h.not_ge (hmin r (mem_filter.mpr ⟨sq_iff.mpr (.inr (by omega)),hr,hh⟩))

def pick (d : R) : Frame :=
  if hd : d.Monic then (shortest hd).choose else (shortest (d := 1) monic_one).choose

theorem pick_short {d : R} (hd : d.Monic) : (pick d).Short d := by
  rw [pick, dite_eq_left hd]
  exact (shortest hd).choose_spec

variable {f : Frame} {d b : R} {s : Finset Pt}

theorem Short.small (h : f.Short d) (hm : d ∈ M D) : 2*f.α ≤ D := by
  have := h.2.1
  have := (mMem.mp hm).2
  omega

theorem Short.separate (h : f.Short d) (hc : Clump d s)
    {p q : Pt} (hp : p ∈ s) (hq : q ∈ s) (ht : p-q ∈ sq f.α) : p = q := by
  by_contra he
  have hne := sub_ne_zero.mpr he
  exact ((sq_iff.mp ht).resolve_left hne).not_ge (h.2.2 _ hne (hc p hp q hq))

theorem Short.packing (h : f.Short d) (hc : Clump d s) (hs : s ⊆ sq m) (ha : f.α ≤ m) :
    s.card ≤ 3^(2*(m-f.α)) := by
  rw [show 2*(m-f.α) = 2*m-2*f.α by omega]
  apply packTrans (sq_card f.α) (sq_card m)
  · exact fun _ hp _ hq => sq_add (hs hp) (sq_mono hq ha)
  · intro p hp q hq v hv w hw e
    exact h.separate hc hp hq (e.symm ▸ sq_sub hv hw)

theorem Short.divisor (h : f.Short d) :
    ∃ c : R, Squarefree c ∧ d.natDegree ≤ c.natDegree + 3*f.γ ∧
      ∀ p : Pt, d ∣ G p → c ∣ f.y p := by
  have hh := h.1
  rw [w,G_scale] at hh
  obtain ⟨b,c,hb,hc,he⟩ := exists_dvd_and_dvd_of_dvd_mul hh
  have hs := Squarefree.squarefree_of_dvd hc ((G_sf _).mpr (isprim f.unit))
  refine ⟨c,hs,?_,fun p hp => hs.isRadical 3 _ (area_dvd_cube hc ?_)⟩
  · have hdeg := natDegree_le_of_dvd hb (pow_ne_zero 3 f.gn)
    rw [natDegree_pow] at hdeg
    rw [he]
    unfold γ
    exact natDegree_mul_le.trans (by omega)
  · rw [he] at hp
    exact (dvd_mul_left _ _).trans hp


/-- A single area level is a translate of a line. In that line the
minimality condition gives separation by the degree of the content. -/
theorem Short.line (h : f.Short d) (hc : Clump d s) (hs : s ⊆ sq m)
    (hj : ∀ p ∈ s, ∀ q ∈ s, f.y p = f.y q) :
    s.card ≤ 3^(m-f.α) := by
  rcases s.eq_empty_or_nonempty with h₀|⟨p,hp⟩
  · simp [h₀]
  let F := fun q => f.x (q-p)
  have hF (q : Pt) (hq : q ∈ s) : scale (F q) f.u = q-p := by
    have he := f.expand (q-p)
    have hv : f.y (q-p) = 0 := (area_sub _ _ _).trans (sub_eq_zero.mpr (hj q hq p hp))
    rw [hv,scale_zero,add_zero] at he
    exact he
  have hin : Set.InjOn F (s : Set Pt) := by
    intro q hq q' hq' he
    suffices q - p = q' - p from sub_left_injective this
    rw [← hF q hq, ← hF q' hq', he]
  have hsub : s.image F ⊆ V (m-height f.u) := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    by_cases he : F q = 0
    · exact vIff.mpr (.inl he)
    have hg := sq_sub (hs hq) (hs hp)
    rw [← hF q hq] at hg
    have hq0 : scale (F q) f.u ≠ 0 := by
      intro e
      have e' := congrArg (area · f.t) e
      rw [area_sc,f.unit,mul_one] at e'
      exact he (e'.trans (by simp [area]))
    have hh := (sq_iff.mp hg).resolve_left hq0
    rw [height_scale he f.un] at hh
    exact vIff.mpr (.inr (by omega))
  rw [f.ag, Nat.add_comm f.γ, ← Nat.sub_sub, ← card_image_iff.mpr hin]
  apply packV hsub
  intro x hx y hy hxy
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hy
  have he : q-r ∈ sq f.α := by
    have hscale := sq_scale (p := f.u) hxy (n := f.α) (by rw [f.ag]; omega)
    rwa [scale_sub, hF q hq, hF r hr, sub_sub_sub_cancel_right] at hscale
  rw [h.separate hc hq hr he]

theorem Short.second (h : f.Short d) (hm : d ∈ M D)
    (hi : f.α ≤ m) (hs : D < m + f.α) :
    ∃ z : Pt, z ∈ sq m ∧ d ∣ G z ∧ f.y z ≠ 0 := by
  obtain ⟨hd,hd'⟩ := mMem.mp hm
  have hh : (V d.natDegree).card * 3^(m-f.α) < (sq m).card := by
    rw [vCard,sq_card,← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨b,_,hb⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := fun p => G p % d) (fun p _ => vMod hd (G p)) hh
  let S := (sq m).filter fun p => G p % d = b
  have hc : Clump d S := by
    intro p hp q hq
    rw [G_sub, ← eq_mod_iff, (mem_filter.mp hp).2, (mem_filter.mp hq).2]
  by_contra! he
  apply hb.not_ge
  apply h.line hc (filter_subset _ _)
  intro p hp q hq
  exact sub_eq_zero.mp ((area_sub _ _ _).symm.trans
    (he (p-q) (sq_sub (mem_filter.mp hp).1 (mem_filter.mp hq).1) (hc p hp q hq)))

theorem Short.slice (h : f.Short d) (hc : Clump d s) (hs : s ⊆ sq m)
    (ht : ∀ p : Pt, d ∣ G p → f.y p ∈ V k → f.y p = 0) :
    s.card ≤ 3^((height f.u + m - k) + (m-f.α)) := by
  apply packImg (i := height f.u + m - k) (j := m - f.α) f.y _ _ le_rfl
  · apply packV (n := height f.u + m) (m := k)
    · intro y hy
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
      obtain ⟨hx,hy⟩ := mem_product.mp (hs hp)
      exact vSub (vMul (htL _) hy le_rfl) (vMul (htR _) hx le_rfl)
    intro x hx y hy hxy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    apply sub_eq_zero.mp
    have he : f.y (p-q) = f.y p - f.y q := area_sub _ _ _
    rw [← he]
    exact ht _ (hc _ hp _ hq) (he.symm ▸ hxy)
  · intro b
    apply h.line _ ((filter_subset _ _).trans hs)
    · exact fun _ hp _ hq => (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    · exact fun p hp q hq => hc p (mem_filter.mp hp).1 q (mem_filter.mp hq).1

theorem Short.upper (h : f.Short d) (hm : d ∈ M D) (hc : Clump d s)
    (hs : s ⊆ sq m) (ha : f.α ≤ m) :
    s.card ≤ 3^(max (m-f.α) (2*m + 3*f.γ - D)) := by
  obtain ⟨c,hsf,hcd,hc'⟩ := h.divisor
  have hd := (mMem.mp hm).2
  refine (h.slice (k := c.natDegree) hc hs (fun p hp hy => ?_)).trans (nPow ?_)
  · by_contra he
    exact (vLt hy he).not_ge (natDegree_le_of_dvd (hc' p hp) he)
  · have := f.ag
    omega

theorem Short.squarefree_upper (h : f.Short d) (hm : d ∈ M D) (hc : Clump d s)
    (hs : s ⊆ sq m) (ha : f.α ≤ m) (hl : D ≤ m+f.α) (hd : Squarefree d) :
    s.card ≤ 3^(2*m - D) := by
  refine (h.slice (k := D-f.γ) hc hs (fun p hp hy => ?_)).trans (nPow ?_)
  · have hdiv := hd.isRadical 3 _ (area_dvd_cube h.1 hp)
    rw [w,area_sc] at hdiv
    by_contra he
    change area f.u p ≠ 0 at he
    have hx := natDegree_le_of_dvd hdiv (mul_ne_zero f.gn he)
    rw [(mMem.mp hm).2, natDegree_mul f.gn he] at hx
    have he' : (area f.u p).natDegree < D - f.g.natDegree := vLt hy he
    omega
  · have := f.ag
    omega

theorem Short.squarefree_exact (h : f.Short d) (hm : d ∈ M D)
    (ha : f.α ≤ m) (hl : D ≤ m+f.α) (hd : Squarefree d) (b : R) :
    ((sq m).filter fun p => d ∣ G p - b).card = 3^(2*m-D) := by
  obtain ⟨hmon,he⟩ := mMem.mp hm
  have ht : (sq m).card = (V d.natDegree).card * 3^(2*m-D) := by
    rw [sq_card,vCard,← pow_add,he, Nat.add_sub_of_le (by omega : D ≤ 2*m)]
  conv_lhs => arg 1; arg 1; ext p; rw [← eq_mod_iff]
  refine uniform_count (fun p => G p % d) (fun p _ => vMod hmon _) ht ?_ _ (vMod hmon b)
  intro z _
  apply h.squarefree_upper hm _ (filter_subset _ _) ha hl hd
  intro p hp q hq
  rw [G_sub, ← eq_mod_iff, (mem_filter.mp hp).2, (mem_filter.mp hq).2]


theorem Short.sol_exact (h : f.Short d) (hm : d ∈ M D)
    (ha : f.α ≤ n/3) (hl : D ≤ n/3+f.α) (hd : Squarefree d) (b : R) :
    (sol n d b).card = 3^(size n-D) := by
  let χ := fun p : Pt => if d ∣ G p - b then (1:ℕ) else 0
  have htotal (r : Pt) (hr : r ∈ sq (n/3)) :
      ∑ p ∈ box n, χ (p+r) = (sol n d b).card := by
    rw [sum_translate _ χ r (fun _ hp => box_add hp hr)]
    unfold χ sol
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have hshift (p : Pt) : ∑ r ∈ sq (n/3), χ (p+r) = 3^(2*(n/3)-D) := by
    rw [← h.squarefree_exact hm ha hl hd (b - G p)]
    unfold χ
    simp only [G_add, show ∀ a c : R, a+c-b = c-(b-a) from by intros; abel]
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have he : (∑ r ∈ sq (n/3), (sol n d b).card) =
      ∑ p ∈ box n, 3^(2*(n/3)-D) := by
    calc
      _ = ∑ r ∈ sq (n/3), ∑ p ∈ box n, χ (p+r) := sum_congr rfl fun r hr => (htotal r hr).symm
      _ = _ := by rw [sum_comm]; exact sum_congr rfl fun p _ => hshift p
  rw [sum_const, sum_const, smul_eq_mul, smul_eq_mul, sq_card, box_card] at he
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (3:ℕ)^(2*(n/3)))
  rw [he, ← pow_add, ← pow_add]
  congr 1
  have := size_low n
  omega

end Frame
end FlatThree
