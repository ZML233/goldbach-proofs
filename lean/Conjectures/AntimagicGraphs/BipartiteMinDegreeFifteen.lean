import Mathlib

/- Antimagic labellings at minimum degree fifteen.

The three pools of labels and final offset trick are based on
K. Deng and X. Yu, Weighted antimagic labelings of graphs of minimum
degree at least seven (arXiv:2612.08507). We exploit the extra room
in this problem to give a different residue construction. A second
application of Hall keeps three edges per vertex. On the remaining
edges an incidence-space argument moves the prescribed discrepancies
to ordinary centres, leaving at most one exceptional leaf. This
avoids any need to round subgraph degrees or order stars jointly.

The permutation-sum construction follows the displacement
idea of M. Hall Jr, A combinatorial problem on abelian groups (1952).
All arguments below are formalized directly using Mathlib. -/
namespace Magic15
noncomputable section
open Finset Function SimpleGraph
open scoped Classical
variable {ι E V α β W : Type} {n m d k : ℕ}

section
variable {s r : Finset ι} {i j : ι}

/- A version for shorter lists of M. Hall Jr's difference construction
   (A combinatorial problem on abelian groups, 1952). Keeping both
   available sets explicit allows induction by deletion. -/
lemma inj_insert {s : Finset ι} {f : ι → α} {a : ι}
    (ha : a ∉ s) (hi : Set.InjOn f ↑s) {x : α} (hx : ∀ i ∈ s, f i ≠ x) :
    Set.InjOn (update f a x) ↑(insert a s) := by
  rw [coe_insert,Set.injOn_insert (show a ∉ (s : Set ι) from ha),update_self]
  have he : Set.EqOn (update f a x) f ↑s :=
    fun i hi => update_of_ne (ne_of_mem_of_not_mem hi ha) _ _
  exact ⟨hi.congr he.symm,by rintro ⟨i,hi,h⟩;exact hx i hi ((he hi).symm.trans h)⟩

variable [AddCommGroup W]

structure Filling (d : ι → W) (P R : Set W) (s : Finset ι) (p q : ι → W) : Prop where
  pinj : Set.InjOn p ↑s
  qinj : Set.InjOn q ↑s
  inside : ∀ i ∈ s, p i ∈ P ∧ q i ∈ R ∧ p i + q i = d i

lemma put {s : Finset ι} {d p q : ι → W} {a : ι} {P R : Set W} {x y : W}
    (h : Filling d (P \ {x}) (R \ {y}) s p q)
    (ha : a ∉ s) (hx : x ∈ P) (hy : y ∈ R) (he : x+y = d a) :
    ∃ p q, Filling d P R (insert a s) p q := by
  refine ⟨update p a x,update q a y,
    inj_insert ha h.pinj (fun i hi => (h.inside i hi).1.2),
    inj_insert ha h.qinj (fun i hi => (h.inside i hi).2.1.2),?_⟩
  intro i hi
  rcases mem_insert.mp hi with rfl|hi
  · simp [hx,hy,he]
  have ne := ne_of_mem_of_not_mem hi ha
  rw [update_of_ne ne,update_of_ne ne]
  obtain ⟨⟨h₁,_⟩,⟨h₂,_⟩,h₃⟩ := h.inside i hi
  exact ⟨h₁,h₂,h₃⟩

set_option maxHeartbeats 1400000 in
lemma augment (d : ι → W) (s : Finset ι) {p q : ι → W} (c : W)
    {P R : Set W} {u v : W} {a : ι} (ha : a ∉ s) (hx : d a = u + v + c)
    (h : Filling d P R s p q)
    (hp : v+c ∈ P) (hh : ∀ i ∈ s, q i + c ∈ P)
    (hu : u ∈ R) (hv : v ∈ R) (hne : u ≠ v)
    (hu' : ∀ i ∈ s, q i ≠ u) (hv' : ∀ i ∈ s, q i ≠ v) :
    ∃ p q, Filling d P R (insert a s) p q := by
  induction s using Finset.strongInductionOn generalizing a u v P R with
  | _ s ih =>
    by_cases hb : ∃ i ∈ s, p i = v+c
    · obtain ⟨i,hi,he⟩ := hb
      have hi' := h.inside i hi
      have hi₁ := hv' i hi
      have hi₂ := hu' i hi
      have hn := erase_ssubset hi
      have h' : Filling d (P \ {v+c}) (R \ {u}) (s.erase i) p q := by
        refine ⟨h.pinj.mono (by simp),h.qinj.mono (by simp),?_⟩
        intro j hj
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        obtain ⟨h₁,h₂,h₃⟩ := h.inside j hj
        exact ⟨⟨h₁,fun he' => hne (h.pinj hj hi ((show p j = v+c from he').trans he.symm))⟩,
          ⟨h₂,hu' j hj⟩,h₃⟩
      obtain ⟨p',q',hnew⟩ := ih _ hn (a := i) (u := v) (v := q i) (notMem_erase _ _)
        (by rw [← hi'.2.2,he];abel) h' ⟨hh i hi,fun h0 => hi₁ (add_right_cancel h0)⟩
        (fun j hj => ⟨hh j (mem_of_mem_erase hj),
          fun h0 => hv' j (mem_of_mem_erase hj) (add_right_cancel h0)⟩)
        ⟨hv,hne.symm⟩ ⟨hi'.2.1,hi₂⟩ hi₁.symm (fun j hj => hv' j (mem_of_mem_erase hj))
        (fun j hj he => (mem_erase.mp hj).1 (h.qinj (mem_of_mem_erase hj) hi he))
      rw [insert_erase hi] at hnew
      exact put hnew ha hp hu (by rw [hx];abel)
    push Not at hb
    refine put (p := p) (q := q) ⟨h.pinj,h.qinj,?_⟩ ha hp hu (by rw [hx];abel)
    intro i hi
    obtain ⟨h₁,h₂,h₃⟩ := h.inside i hi
    exact ⟨⟨h₁,hb i hi⟩,⟨h₂,hu' i hi⟩,h₃⟩

end

section
variable {s r : Finset ι} {i j : ι}

variable [AddCommGroup W] [Fintype W]

lemma holes {s : Finset ι} {q : ι → W} (h : s.card < Fintype.card W) :
    ∃ u, ∀ i ∈ s, q i ≠ u := by
  obtain ⟨u,_,hu⟩ := exists_mem_notMem_of_card_lt_card (s := s.image q) (t := univ)
    (card_image_le.trans_lt (h.trans_eq card_univ.symm))
  exact ⟨u,fun i hi he => hu (mem_image.mpr ⟨i,hi,he⟩)⟩

set_option maxHeartbeats 1400000 in
lemma hall_partial (d : ι → W) (s : Finset ι) (h : s.card < Fintype.card W) :
    ∃ p q, Filling d Set.univ Set.univ s p q := by
  induction s using Finset.induction_on with
  | empty => exact ⟨d,d,by simp [Set.InjOn],by simp [Set.InjOn],by simp⟩
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha] at h
    obtain ⟨p,q,hpq⟩ := ih (by omega)
    have hu : 1 < (univ \ s.image q).card := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ]
      have := card_image_le (f := q) (s := s)
      omega
    obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp hu
    exact augment d s (d a-u-v) ha (by abel) hpq (Set.mem_univ _) (fun _ _ => Set.mem_univ _)
      (Set.mem_univ _) (Set.mem_univ _) hne
      (fun i hi he => (mem_sdiff.mp hu).2 (mem_image.mpr ⟨i,hi,he⟩))
      (fun i hi he => (mem_sdiff.mp hv).2 (mem_image.mpr ⟨i,hi,he⟩))

structure Orders (s : Finset ι) (f : ι → ℕ) : Prop where
  inj : Set.InjOn f ↑s
  valid : ∀ i ∈ s, f i ∈ Icc 1 s.card

lemma Orders.bound {s : Finset ι} {f : ι → ℕ} (h : Orders s f) {i : ι} (hi : i ∈ s) :
    1 ≤ f i ∧ f i ≤ s.card := mem_Icc.mp (h.valid _ hi)

lemma shift_order {s : Finset ι} {p : ι → ZMod (s.card+1)} (hp : Set.InjOn p ↑s)
    {b : ZMod (s.card+1)} (hb : ∀ i ∈ s, p i ≠ b) :
    Orders s (fun i => (p i-b).val) := by
  refine ⟨fun i hi j hj he => hp hi hj (sub_left_inj.mp
    (ZMod.val_injective _ he)),?_⟩
  intro i hi
  have h₁ : (p i-b).val ≠ 0 := fun he => hb i hi (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp he))
  have h₂ := ZMod.val_lt (p i-b)
  exact mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h₁,Nat.le_of_lt_succ h₂⟩

theorem hall_orders (s : Finset ι) (a : ι → ℕ) :
    ∃ i j, Orders s i ∧ Orders s j ∧
      ∀ x ∈ s, ∀ y ∈ s,
        ((a x:ZMod (s.card+1)) + i x + j x) = (a y:ZMod (s.card+1)) + i y + j y := by
  have h : s.card < Fintype.card (ZMod (s.card+1)) := by rw [ZMod.card];omega
  obtain ⟨p,q,hpq⟩ := hall_partial (fun x => -(a x : ZMod (s.card+1))) s h
  obtain ⟨u,hu⟩ := holes (q:=p) h
  obtain ⟨v,hv⟩ := holes (q:=q) h
  refine ⟨_,_,shift_order hpq.pinj hu,shift_order hpq.qinj hv,?_⟩
  intro x hx y hy
  have hh (z : ι) (hz : z ∈ s) := (hpq.inside z hz).2.2
  simp only [ZMod.natCast_zmod_val]
  linear_combination (hh x hx) - (hh y hy)

end

section
variable {s r : Finset ι} {i j : ι}

/- An interval permutation principle for the field with three elements.
   The difference argument is motivated by Lemma 2.1 of Deng and Yu,
   arXiv:2612.08507. We work directly with the feasible assignments and
   use a budget that counts only the nonmultiples of three. -/
abbrev R := ZMod 3

lemma orders_image {p : ι → ℕ} (h : Orders s p) : s.image p = Icc 1 s.card := by
  apply eq_of_subset_of_card_le (image_subset_iff.mpr h.valid)
  rw [card_image_of_injOn h.inj,Nat.card_Icc]
  omega

lemma orders_exist (s : Finset ι) : ∃ p, Orders s p := by
  let p := fun i => if hi : i ∈ s then (s.equivFin ⟨i,hi⟩).val+1 else 0
  refine ⟨p,?_,?_⟩
  · intro i hi j hj he
    simp only [p,dite_eq_left (show i ∈ s from hi),dite_eq_left (show j ∈ s from hj),Nat.add_right_cancel_iff] at he
    exact congrArg Subtype.val (s.equivFin.injective (Fin.ext he))
  intro i hi
  simp only [p,dite_eq_left hi,mem_Icc]
  exact ⟨Nat.succ_pos _,(s.equivFin ⟨i,hi⟩).isLt⟩

set_option maxHeartbeats 1400000 in
lemma extend_inj {s : Finset ι} {p : ι → ℕ} (hq : Set.InjOn p ↑s)
    (hp : ∀ i ∈ s, p i ∈ Icc 1 n) (h : s ⊆ r) (hn : r.card = n) :
    ∃ q, Orders r q ∧ Set.EqOn q p ↑s := by
  by_cases hss : r ⊆ s
  · have hrs := Subset.antisymm hss h
    subst r
    exact ⟨p,⟨hq,by rwa [hn]⟩,Set.eqOn_refl _ _⟩
  · obtain ⟨a,ha,hn'⟩ := exists_of_ssubset (show s ⊂ r from ⟨h,hss⟩)
    have hs := insert_subset ha h
    have hlt : (s.image p).card < (Icc 1 n).card := by
      rw [card_image_of_injOn hq,Nat.card_Icc]
      have ht := card_le_card hs
      rw [card_insert_of_notMem hn'] at ht
      omega
    obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card hlt
    have h₁ := inj_insert hn' hq (x:=x) (fun i hi h => hx' (mem_image.mpr ⟨i,hi,h⟩))
    have h₂ : ∀ i ∈ insert a s, update p a x i ∈ Icc 1 n := by
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · simpa using hx
      rw [update_of_ne (ne_of_mem_of_not_mem hi hn')]
      exact hp i hi
    obtain ⟨q,hq,hq'⟩ := extend_inj h₁ h₂ hs hn
    exact ⟨q,hq,fun i hi => (hq' (mem_insert_of_mem hi)).trans
      (update_of_ne (ne_of_mem_of_not_mem hi hn') _ _)⟩
termination_by r.card - s.card
decreasing_by
  rw [card_insert_of_notMem hn']
  have ht := card_le_card hs
  rw [card_insert_of_notMem hn'] at ht
  omega

lemma fit_residues (c : ι → R) (hs : s ⊆ r) (hn : 3*s.card ≤ r.card) :
    ∃ p, Orders r p ∧ ∀ i ∈ s, (p i : R) = c i := by
  obtain ⟨f,hf⟩ := orders_exist s

  let p : ι → ℕ := fun i => 3*f i - (-c i).val
  have hp (i : ι) : (-c i).val < 3 := ZMod.val_lt _
  have pp : Set.InjOn p ↑s := by
    intro i hi j hj he
    apply hf.inj hi hj
    have := hf.bound hi
    have := hf.bound hj
    unfold p at he
    have := hp i
    have := hp j
    omega
  have pb : ∀ i ∈ s, p i ∈ Icc 1 r.card := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := hf.bound hi
    have := hp i
    rw [mem_Icc]
    unfold p
    omega
  obtain ⟨q,hq,he⟩ := extend_inj pp pb hs rfl
  refine ⟨q,hq,fun i hi => ?_⟩
  have := hf.bound hi
  have := hp i
  rw [he hi]
  unfold p
  rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_zmod_val,
    show (3:R)=0 by decide,zero_mul,zero_sub,neg_neg]

end

section
variable {s r : Finset ι} {i j : ι}
variable [Fintype V]

def diff (a : W) [AddCommGroup W] (f : W → R) := fun x => f (x+a) - f x

section
variable [AddCommGroup W]

def Degree : ℕ → (W → R) → Prop
  | 0, f => ∀ x y, f x = f y
  | n+1, f => ∀ a, Degree n (diff a f)

lemma deg_const (k : ℕ) (c : R) : Degree k (fun _ : W => c) := by
  induction k generalizing c with
  | zero => exact fun _ _ => rfl
  | succ k ih => exact fun _ => ih _

lemma degree_add {f g : W → R} (hf : Degree k f) (hg : Degree k g) :
    Degree k (fun x => f x+g x) := by
  induction k generalizing f g with
  | zero => exact fun x y => congrArg₂ (· + ·) (hf x y) (hg x y)
  | succ k ih =>
    intro a
    rw [show diff a (fun x => f x + g x) = fun x => diff a f x + diff a g x by
      funext x;unfold diff;ring]
    exact ih (hf a) (hg a)

lemma degree_shift {f : W → R} (hf : Degree k f) (b : W) :
    Degree k (fun x => f (x+b)) := by
  induction k generalizing f with
  | zero => exact fun x y => hf _ _
  | succ k ih =>
    intro a
    rw [show diff a (fun x => f (x+b)) = fun x => diff a f (x+b) by
      funext x;unfold diff;rw [add_right_comm x b a]]
    exact ih (hf a)

lemma degree_scale {f : W → R} (hf : Degree k f) (c : R) :
    Degree k (fun x => c * f x) := by
  induction k generalizing f with
  | zero => exact fun x y => congrArg (c * ·) (hf x y)
  | succ k ih =>
    intro a
    rw [show diff a (fun x => c * f x) = fun x => c * diff a f x by
      funext x;unfold diff;rw [mul_sub]]
    exact ih (hf a)

set_option maxHeartbeats 1400000 in
lemma degree_mul {m n : ℕ} {f g : W → R} (hf : Degree m f) (hg : Degree n g) :
    Degree (m+n) (fun x => f x * g x) := by
  cases m with
  | zero =>
    rw [zero_add,show (fun x => f x * g x) = fun x => f 0 * g x by
      funext x; rw [hf x 0]]
    exact degree_scale hg _
  | succ m =>
    cases n with
    | zero =>
      rw [add_zero,show (fun x => f x * g x) = fun x => g 0 * f x by
        funext x;rw [hg x 0,mul_comm]]
      exact degree_scale hf _
    | succ n =>
      intro a
      rw [show diff a (fun x => f x * g x) =
          fun x => diff a f x * g (x+a) + f x * diff a g x by
        funext x; unfold diff; ring]
      have h₁ := degree_mul (hf a) (degree_shift hg a)
      have h₂ := degree_mul hf (hg a)
      rw [show m+(n+1) = m+1+n by omega] at h₁
      exact degree_add h₁ h₂
termination_by m+n

end

def detector (t : V → R) (s : Finset V) (x : V → R) :=
  ∏ v ∈ s, (1-(x v-t v)^2)

lemma detector_degree (t : V → R) (u : Finset V) :
    Degree (2*u.card) (detector t u) := by
  induction u using Finset.induction_on with
  | empty => unfold detector;simpa using (deg_const (W:=V → R) 0 1)
  | @insert v u hv ih =>
    have h : Degree 1 (fun x : V → R => x v - t v) := by
      intro a x y
      simp only [diff,Pi.add_apply]
      abel
    rw [card_insert_of_notMem hv,show 2*(u.card+1) = 1+1+2*u.card by omega]
    have H := degree_mul (degree_add (deg_const (1+1) 1) (degree_scale (degree_mul h h) (-1))) ih
    unfold detector
    simpa only [detector,prod_insert hv,pow_two,neg_one_mul,sub_eq_add_neg] using H

lemma detector_ne (t x : V → R) : detector t univ x ≠ 0 ↔ x = t := by
  constructor
  · intro h
    ext v
    have hv : 1-(x v-t v)^2 ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp (show (∏ v, (1-(x v-t v)^2)) ≠ 0 from h)) v (mem_univ v)
    exact (show ∀ a b : R, 1-(a-b)^2 ≠ 0 → a=b by decide) _ _ hv
  rintro rfl
  simp [detector]

end

section
variable {s r : Finset ι} {i j : ι}
variable [Fintype V]
variable {a : ι → V → R} {x y z : V → R}

def combo (s : Finset ι) (a : ι → V → R) (c : ι → R) := ∑ i ∈ s, c i • a i
def mass (n : ℕ) : R := ∑ j ∈ Icc 1 n, (j : R)
def feasible (s : Finset ι) (a : ι → V → R) (x : V → R) :=
  ∃ c, combo s a c = x ∧ ∑ i ∈ s, c i = mass s.card
def value (s : Finset ι) (a : ι → V → R) (p : ι → ℕ) := combo s a fun i => (p i : R)
def core (s : Finset ι) (a : ι → V → R) :=
  s.filter (fun i => ∀ c, combo s a c = 0 → c i = 0)

lemma combo_sub (c d : ι → R) :
    combo s a (fun i => c i - d i) = combo s a c - combo s a d := by
  simp [combo,sub_smul,sum_sub_distrib]

lemma combo_scale (u : R) (c : ι → R) :
    combo s a (fun i => u * c i) = u • combo s a c := by
  simp only [combo,smul_sum,mul_smul]

lemma core_bound (s : Finset ι) (a : ι → V → R) :
    (core s a).card ≤ Fintype.card V := by
  let t := core s a
  let F := fun (c : t → R) (i : ι) => if h : i ∈ t then c ⟨i,h⟩ else 0
  have h : Injective (fun c : t → R => combo s a (F c)) := by
    intro c d he
    have hh : combo s a (fun i => F c i-F d i) = 0 := (combo_sub _ _).trans (sub_eq_zero.mpr he)
    funext i
    have hz := ((mem_filter.mp (show i.val ∈ core s a from i.property)).2 _ hh)
    simpa [F,i.property] using sub_eq_zero.mp hz
  have hi := Fintype.card_le_of_injective _ h
  simp only [Fintype.card_fun,Fintype.card_coe,R,ZMod.card] at hi
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hi

lemma mass_succ (n : ℕ) : mass (n+1) = mass n + ((n+1:ℕ):R) := by
  unfold mass
  rw [show Icc 1 (n+1) = insert (n+1) (Icc 1 n) by ext; simp; omega,
    sum_insert (by simp),add_comm]

lemma order_mass {p : ι → ℕ} (hp : Orders s p) : ∑ i ∈ s, (p i:R) = mass s.card := by
  rw [mass,← orders_image hp,sum_image hp.inj]

lemma combo_total (f : (V → R) →ₗ[R] R) (hf : ∀ i ∈ s, f (a i) = 1) (c : ι → R) :
    f (combo s a c) = ∑ i ∈ s, c i := by
  rw [combo,map_sum]
  exact sum_congr rfl fun i hi => by rw [map_smul,hf _ hi,smul_eq_mul,mul_one]

set_option maxHeartbeats 1400000 in
lemma erase_free (f : (V → R) →ₗ[R] R) (hf : ∀ i ∈ s, f (a i) = 1)
    (hi : i ∈ s) (hc : i ∉ core s a) (hx : feasible s a x) :
    feasible (s.erase i) a (x - (s.card:R) • a i) := by
  simp only [core,mem_filter,hi,true_and,not_forall] at hc
  obtain ⟨b,hb,hb'⟩ := hc
  obtain ⟨c,hc,ht⟩ := hx
  have h₀ : ∑ j ∈ s, b j = 0 := by rw [← combo_total f hf,hb,map_zero]
  let u := (c i-(s.card:R))/b i
  let d := fun j => c j - u * b j
  have hd : d i = (s.card:R) := by
    simp only [d,u,div_mul_cancel₀ _ hb']
    ring
  refine ⟨d,?_,?_⟩
  · change (∑ j ∈ s.erase i, d j • a j) = _
    rw [sum_erase_eq_sub hi,hd]
    change combo s a d - _ = _
    rw [show combo s a d = x by unfold d;rw [combo_sub,combo_scale,hb,smul_zero,sub_zero,hc]]
  rw [sum_erase_eq_sub hi,hd]
  have hs : s.card = (s.erase i).card+1 := (card_erase_add_one hi).symm
  have hsum : ∑ j ∈ s, d j = mass s.card := by
    simp only [d,sum_sub_distrib,← mul_sum,h₀,mul_zero,sub_zero,ht]
  rw [hsum,hs,mass_succ,add_sub_cancel_right]

end

section
variable {s r : Finset ι} {i j : ι}
variable [Fintype V]
variable {a : ι → V → R} {x y z : V → R}

def offset (s : Finset ι) (a : ι → V → R) (i : ι) :=
  (∑ j ∈ s, a j) - (s.card:R) • a i

lemma admissible_shift (hi : i ∈ s) (hx : feasible s a x) :
    feasible s a (x + offset s a i) := by
  obtain ⟨c,hc,ht⟩ := hx
  let b := fun j => if j = i then (s.card:R) else 0
  have hb : combo s a b = (s.card:R) • a i := by simp [combo,b,ite_smul,hi]
  refine ⟨fun j => c j + 1 - b j,?_,?_⟩
  · rw [combo_sub,hb,offset,← hc]
    simp only [combo,add_smul,sum_add_distrib,one_smul,add_sub_assoc]
  simp [sum_sub_distrib,sum_add_distrib,ht,b,hi]

def high (s : Finset ι) (i : ι) (p : ι → ℕ) := update p i s.card
def low (i : ι) (p : ι → ℕ) := update (fun j => p j+1) i 1

set_option maxHeartbeats 1400000 in
lemma extend_high (hi : i ∈ s) {p : ι → ℕ} (hp : Orders (s.erase i) p) :
    Orders s (high s i p) := by
  have hc := card_erase_add_one hi
  constructor
  · have hh := inj_insert (notMem_erase i s) hp.inj (x := s.card)
      (fun j hj => by have := hp.bound hj; omega)
    rwa [insert_erase hi] at hh
  intro j hj
  rw [mem_Icc,high]
  by_cases he : j = i
  · rw [he,update_self]
    omega
  rw [update_of_ne he]
  have := hp.bound (mem_erase.mpr ⟨he,hj⟩)
  omega

set_option maxHeartbeats 1400000 in
lemma extend_low (hi : i ∈ s) {p : ι → ℕ} (hp : Orders (s.erase i) p) :
    Orders s (low i p) := by
  have hc := card_erase_add_one hi
  constructor
  · have hj : Set.InjOn (fun j => p j+1) ↑(s.erase i) :=
      fun _ hh _ hh' h => hp.inj hh hh' (Nat.add_right_cancel h)
    have hh := inj_insert (notMem_erase i s) hj (x := 1)
      (fun j hj => by have := hp.bound hj; omega)
    rwa [insert_erase hi] at hh
  intro j hj
  rw [mem_Icc,low]
  by_cases he : j = i
  · rw [he,update_self]
    omega
  rw [update_of_ne he]
  have := hp.bound (mem_erase.mpr ⟨he,hj⟩)
  omega

lemma high_value (a : ι → V → R) (hi : i ∈ s) (p : ι → ℕ) :
    value s a (high s i p) = value (s.erase i) a p + (s.card:R) • a i := by
  simp only [value,combo,high]
  rw [← sum_erase_add _ _ hi,update_self]
  congr 1
  exact sum_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]

lemma low_value (a : ι → V → R) (hi : i ∈ s) (p : ι → ℕ) :
    value s a (low i p) = value (s.erase i) a p + ∑ j ∈ s, a j := by
  simp only [value,combo,low]
  rw [← sum_erase_add s (fun j => (update (fun j => p j+1) i 1 j:R) • a j) hi,
    update_self,Nat.cast_one,one_smul,← sum_erase_add s a hi,← add_assoc,
    ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun j hj => by
    rw [update_of_ne (mem_erase.mp hj).1,Nat.cast_add_one,add_smul,one_smul]

end

section
variable {s r : Finset ι} {i j : ι}
variable [Fintype V]
variable {a : ι → V → R} {x y z : V → R}

def Step (s : Finset ι) (a : ι → V → R) (P : (V → R) → R) (b : V → R) :=
  ∀ x, feasible s a x → feasible s a (x+b) ∧ P (x+b) = P x

variable {P : (V → R) → R}

lemma step_zero : Step s a P 0 := fun x hx => by simp [hx]

lemma Step.add (hx : Step s a P x) (hy : Step s a P y) : Step s a P (x+y) := by
  intro z hz
  obtain ⟨hu,hv⟩ := hx z hz
  obtain ⟨hw,ht⟩ := hy _ hu
  rw [← add_assoc]
  exact ⟨hw,ht.trans hv⟩

lemma Step.mul (hx : Step s a P x) (c : R) : Step s a P (c • x) := by
  rcases (show ∀ a : R, a=0 ∨ a=1 ∨ a=1+1 by decide) c with rfl|rfl|rfl
  · rw [zero_smul];exact step_zero
  · rwa [one_smul]
  rw [add_smul,one_smul]
  exact hx.add hx

lemma step_sum (r : Finset ι) {g : ι → V → R} (hh : ∀ i ∈ r, Step s a P (g i)) :
    Step s a P (∑ i ∈ r, g i) := by
  induction r using Finset.induction_on with
  | empty => rw [sum_empty];exact step_zero
  | @insert i r hi ih =>
    rw [sum_insert hi]
    exact (hh _ (mem_insert_self _ _)).add (ih (fun _ h => hh _ (mem_insert_of_mem h)))

set_option maxHeartbeats 1400000 in
lemma period_end (hcap : 3*Fintype.card V ≤ s.card) (hn : (s.card:R) ≠ 0)
    (hper : ∀ i ∈ s, i ∉ core s a → Step s a P (offset s a i))
    (hv : ∀ p, Orders s p → P (value s a p) = 0)
    (hx : feasible s a x) : P x = 0 := by
  obtain ⟨c,hc,ht⟩ := hx
  obtain ⟨p,hp,hf⟩ := fit_residues c (show core s a ⊆ s from filter_subset _ _)
    ((Nat.mul_le_mul_left _ (core_bound s a)).trans hcap)
  let b := fun i => c i - (p i:R)
  have hb : ∑ i ∈ s, b i = 0 := by simp [b,sum_sub_distrib,ht,order_mass hp]
  have hh : Step s a P (∑ i ∈ s, b i • offset s a i) := by
    refine step_sum _ (fun i hi => ?_)
    by_cases he : i ∈ core s a
    · rw [show b i = 0 by simp [b,hf _ he],zero_smul]
      exact step_zero
    exact (hper i hi he).mul _
  have eq : (∑ i ∈ s, b i • offset s a i) = (s.card:R) • (value s a p - x) := by
    unfold offset
    simp_rw [smul_sub,smul_comm (b _) (s.card:R)]
    rw [sum_sub_distrib,← sum_smul,hb,zero_smul,← smul_sum]
    change 0 - (s.card:R) • combo s a b = _
    have he : combo s a b = x - value s a p := (combo_sub _ _).trans (by rw [hc];rfl)
    rw [he,zero_sub,← smul_neg,neg_sub,smul_sub]
  rw [eq] at hh
  have he := (hh.mul (s.card:R)⁻¹) x ⟨c,hc,ht⟩
  rw [inv_smul_smul₀ hn,add_sub_cancel] at he
  exact he.2.symm.trans (hv p hp)

end

section
variable {s r : Finset ι} {i j : ι}
variable [Fintype V]
variable {a : ι → V → R} {x y z : V → R}

set_option maxHeartbeats 1400000 in
lemma vanish (f : (V → R) →ₗ[R] R) (hf : ∀ i ∈ s, f (a i) = 1)
    {P : (V → R) → R} (hd : Degree k P)
    (hcap : 2*Fintype.card V+k ≤ s.card - s.card/3)
    (hv : ∀ p, Orders s p → P (value s a p) = 0)
    (hx : feasible s a x) : P x = 0 := by
  induction s using Finset.strongInductionOn generalizing P x k with
  | _ s ih =>
    cases k with
    | zero =>
      obtain ⟨p,hp⟩ := orders_exist s
      exact (hd x _).trans (hv _ hp)
    | succ k =>
      have hbig : 3*Fintype.card V < s.card := by omega
      have hf' (i : ι) : ∀ j ∈ s.erase i, f (a j) = 1 := fun _ hj => hf _ (mem_of_mem_erase hj)
      by_cases hN : (s.card:R) = 0
      · obtain ⟨i,hi,hc⟩ := exists_mem_notMem_of_card_lt_card ((core_bound s a).trans_lt
          (show Fintype.card V < s.card by omega))
        have hy := erase_free f hf hi hc hx
        have hk : 2*Fintype.card V+(k+1) ≤ (s.erase i).card - (s.erase i).card/3 := by
          have ha := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 3).mp hN)
          rw [card_erase_of_mem hi]
          omega
        have H := ih _ (erase_ssubset hi) (hf' i) (degree_shift hd ((s.card:R) • a i)) hk
          (fun p hp => by rw [← high_value _ hi];exact hv _ (extend_high hi hp)) hy
        rwa [sub_add_cancel] at H
      refine period_end hbig.le hN ?_ hv hx
      intro i hi hc y hy
      refine ⟨admissible_shift hi hy,?_⟩
      have hz := erase_free f hf hi hc hy
      have hk : 2*Fintype.card V+k ≤ (s.erase i).card - (s.erase i).card/3 := by
        rw [card_erase_of_mem hi]
        omega
      let d := (s.card:R) • a i
      let b := offset s a i
      have he (z : V → R) : diff b (fun u => P (u+d)) z =
          P (z + ∑ j ∈ s, a j) - P (z+d) := by
        unfold diff b offset d
        dsimp only
        rw [add_assoc,sub_add_cancel]
      have H := ih _ (erase_ssubset hi) (hf' i) (P := diff b (fun u => P (u+d)))
        (degree_shift hd d b) hk (by
          intro p hp
          rw [he,← low_value _ hi,hv _ (extend_low hi hp)]
          unfold d
          rw [← high_value _ hi,hv _ (extend_high hi hp),sub_zero]) hz
      rw [he] at H
      unfold d at H
      rw [sub_add_cancel] at H
      rw [offset,← add_sub_assoc,← sub_add_eq_add_sub]
      exact sub_eq_zero.mp H

theorem permute_interval (f : (V → R) →ₗ[R] R) (hf : ∀ i ∈ s, f (a i) = 1)
    (hcap : 6*Fintype.card V ≤ s.card) (c : ι → R) (hc : ∑ i ∈ s, c i = mass s.card) :
    ∃ p, Orders s p ∧ value s a p = combo s a c := by
  by_contra! h
  have hd := detector_degree (combo s a c) univ
  rw [card_univ] at hd
  have H := vanish f hf hd (by omega)
    (fun p hp => by_contra fun hn => h p hp ((detector_ne _ _).mp hn))
    (show feasible s a (combo s a c) from ⟨c,rfl,hc⟩)
  exact ((detector_ne _ _).mpr rfl) H

end

section
variable {s : Finset ι} {i j : ι}
variable [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {X Y U : Finset V} {u v w : V}
variable {b : V → V} {r : V → Fin 3 → Sym2 V} {e : Sym2 V}
variable {H : Finset (Sym2 V)} {c : V → Bool} {S : Finset V} {p : V}
variable {l : V} {F A : V → R}
variable {q : Sym2 V → ℕ} {I J K : V → ℕ}
variable {B : V → ℕ}

/- At a maximum independent set Y a matching saturates the complement.
   Apply Hall on the two colour classes. -/
set_option maxHeartbeats 1400000 in
lemma hall_on {T : ι → Finset α} [DecidableEq α] [Nonempty α]
    (h : ∀ r ⊆ s, r.card ≤ (r.biUnion T).card) :
    ∃ f : ι → α, Set.InjOn f ↑s ∧ ∀ i ∈ s, f i ∈ T i := by
  have hh (r : Finset s) : r.card ≤ (r.biUnion fun i => T i.val).card := by
    have hs : r.image Subtype.val ⊆ s := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact j.property
    simpa only [card_image_of_injective _ Subtype.val_injective,image_biUnion] using h _ hs
  obtain ⟨f,hf,hg⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp hh
  let g := fun i => if hi : i ∈ s then f ⟨i,hi⟩ else Classical.ofNonempty
  refine ⟨g,?_,?_⟩
  · intro i hi j hj he
    simp only [g,dite_eq_left (show i ∈ s from hi),dite_eq_left (show j ∈ s from hj)] at he
    exact congrArg Subtype.val (hf he)
  intro i hi
  simpa only [g,dite_eq_left hi] using hg ⟨i,hi⟩

def Indy (G : SimpleGraph V) (Y : Finset V) := ∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v

structure TopIndy (G : SimpleGraph V) (Y : Finset V) : Prop where
  safe : Indy G Y
  best : ∀ U, Indy G U → U.card ≤ Y.card

lemma max_indy (G : SimpleGraph V) : ∃ Y, TopIndy G Y := by
  let a := univ.filter (Indy G)
  have he : (∅:Finset V) ∈ a := mem_filter.mpr ⟨mem_univ _,by simp [Indy]⟩
  obtain ⟨Y,hy,hh⟩ := exists_max_image a card ⟨_,he⟩
  exact ⟨Y,(mem_filter.mp hy).2,fun U hu => hh _ (mem_filter.mpr ⟨mem_univ _,hu⟩)⟩

def target (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) (x : V) :=
  Y.filter (G.Adj x)

set_option maxHeartbeats 1400000 in
lemma TopIndy.expand (hy : TopIndy G Y) (hu : U ⊆ Yᶜ) (hi : Indy G U) :
    U.card ≤ (U.biUnion (target G Y)).card := by
  let S := U.biUnion (target G Y)
  have hs : S ⊆ Y := biUnion_subset_iff_forall_subset.mpr fun _ _ => filter_subset _ _
  have hdis : Disjoint U (Y \ S) := disjoint_left.mpr
    fun x hx hz => mem_compl.mp (hu hx) (mem_sdiff.mp hz).1
  have ht (x y : V) (hx : x ∈ U) (hyr : y ∈ Y \ S) : ¬ G.Adj x y := by
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hyr
    exact fun hadj => hn (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hy,hadj⟩⟩)
  have H : Indy G (U ∪ (Y \ S)) := by
    intro x hx y h'
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp h' with hh|hh
    · exact hi _ hx _ hh
    · exact ht _ _ hx hh
    · exact fun h => ht _ _ hh hx h.symm
    exact hy.safe _ (mem_sdiff.mp hx).1 _ (mem_sdiff.mp hh).1
  have h := hy.best _ H
  rw [card_union_of_disjoint hdis,card_sdiff_of_subset hs] at h
  change U.card ≤ S.card
  omega

def Proper (G : SimpleGraph V) (c : V → Bool) :=
  ∀ ⦃x y : V⦄, G.Adj x y → c x ≠ c y

lemma has_colors (hb : G.IsBipartite) : ∃ c, Proper G c := by
  obtain ⟨b⟩ := hb
  refine ⟨fun x => decide (b x = 0),?_⟩
  intro x y h he
  have hn := b.valid h
  have hv : ∀ i j : Fin 2, decide (i=0) = decide (j=0) → i=j := by decide
  exact hn (hv _ _ he)

end

section
variable {s : Finset ι} {i j : ι}
variable [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {X Y U : Finset V} {u v w : V}
variable {b : V → V} {r : V → Fin 3 → Sym2 V} {e : Sym2 V}
variable {H : Finset (Sym2 V)} {c : V → Bool} {S : Finset V} {p : V}
variable {l : V} {F A : V → R}
variable {q : Sym2 V → ℕ} {I J K : V → ℕ}
variable {B : V → ℕ}

structure Match (G : SimpleGraph V) (Y : Finset V) (b : V → V) : Prop where
  safe : Indy G Y
  inject : Set.InjOn b ↑(Yᶜ)
  right : ∀ x ∉ Y, b x ∈ Y
  adj : ∀ x ∉ Y, G.Adj x (b x)

lemma same_expand (h : TopIndy G Y) {c : V → Bool} (hc : Proper G c)
    (hu : U ⊆ Yᶜ) (t : Bool) :
    (U.filter fun x => c x = t).card ≤
      ((U.biUnion (target G Y)).filter fun y => c y ≠ t).card := by
  refine le_trans (h.expand ((filter_subset _ _).trans hu) ?_) (card_le_card ?_)
  · intro x hx y hy h'
    exact hc h' (((mem_filter.mp hx).2).trans (mem_filter.mp hy).2.symm)
  intro y hy
  obtain ⟨x,hx,he⟩ := mem_biUnion.mp hy
  obtain ⟨hu,ht⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,hu,he⟩,ht ▸ (hc (mem_filter.mp he).2).symm⟩

lemma bip_match [Nonempty V] (h : TopIndy G Y) {c : V → Bool} (hc : Proper G c) :
    ∃ b, Match G Y b := by
  have H (s : Finset V) (hs : s ⊆ Yᶜ) : s.card ≤ (s.biUnion (target G Y)).card := by
    have h' := add_le_add (same_expand h hc hs true) (same_expand h hc hs false)
    have h₁ := card_filter_add_card_filter_not (s:=s) (fun x => c x = true)
    have h₂ := card_filter_add_card_filter_not (s:=s.biUnion (target G Y)) (fun x => c x ≠ true)
    simp only [ne_eq,Bool.not_eq_true,Bool.not_eq_false] at h₁ h₂ h'
    exact h₁.symm.le.trans (h'.trans h₂.le)
  obtain ⟨b,hi,he⟩ := hall_on H
  exact ⟨b,h.safe,hi,fun x hx => (mem_filter.mp (he _ (mem_compl.mpr hx))).1,
    fun x hx => (mem_filter.mp (he _ (mem_compl.mpr hx))).2⟩

variable {b : V → V}

def matched (Y : Finset V) (b : V → V) := (Yᶜ).image (fun x => s(x,b x))

lemma incident {e : Sym2 V} : e ∈ G.incidenceFinset u ↔ e ∈ G.edgeFinset ∧ u ∈ e := by
  rw [incidenceFinset_eq_filter,mem_filter]

lemma Match.unique (hb : Match G Y b) {e f : Sym2 V}
    (he : e ∈ matched Y b) (hf : f ∈ matched Y b) (hu : u ∈ e) (hv : u ∈ f) : e = f := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hf
  have hx' := mem_compl.mp hx
  have hy' := mem_compl.mp hy
  rcases Sym2.mem_iff.mp hu with rfl|rfl <;> rcases Sym2.mem_iff.mp hv with h|h
  · rw [h]
  · exact False.elim (hx' (h.symm ▸ hb.right _ hy'))
  · exact False.elim (hy' (h ▸ hb.right _ hx'))
  rw [hb.inject hx hy h]

def spare (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) (b : V → V) (v : V) :=
  G.incidenceFinset v \ matched Y b

lemma spare_large (h : 15 ≤ G.minDegree) (hb : Match G Y b) (v : V) :
    14 ≤ (spare G Y b v).card := by
  have he := h.trans (G.minDegree_le_degree v)
  rw [← G.card_incidenceFinset_eq_degree v] at he
  have hi : (G.incidenceFinset v ∩ matched Y b).card ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    exact hb.unique (mem_inter.mp he).2 (mem_inter.mp hf).2
      (incident.mp (mem_inter.mp he).1).2 (incident.mp (mem_inter.mp hf).1).2
  have heq := card_sdiff_add_card_inter (G.incidenceFinset v) (matched Y b)
  unfold spare
  omega

end

section
variable {s : Finset ι} {i j : ι}
variable [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {X Y U : Finset V} {u v w : V}
variable {b : V → V} {r : V → Fin 3 → Sym2 V} {e : Sym2 V}
variable {H : Finset (Sym2 V)} {c : V → Bool} {S : Finset V} {p : V}
variable {l : V} {F A : V → R}
variable {q : Sym2 V → ℕ} {I J K : V → ℕ}
variable {B : V → ℕ}

def slots (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) (b : V → V)
    (p : V × Fin 3) := spare G Y b p.1

set_option maxHeartbeats 1400000 in
lemma few_slots (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) (b : V → V)
    (S : Finset (V × Fin 3)) (e : Sym2 V) :
    (S.filter (fun p => e ∈ slots G Y b p)).card ≤ 6 := by
  induction e with
  | _ u v =>
    have hu : S.filter (fun p => s(u,v) ∈ slots G Y b p) ⊆
        ({u,v} : Finset V) ×ˢ (univ : Finset (Fin 3)) := by
      intro p hp
      have he := (incident.mp (mem_sdiff.mp (mem_filter.mp hp).2).1).2
      exact mem_product.mpr ⟨by simpa [Sym2.mem_iff] using he,mem_univ _⟩
    apply (card_le_card hu).trans
    rw [card_product,card_univ,Fintype.card_fin]
    have : ({u,v} : Finset V).card ≤ 2 := by
      simpa using card_insert_le u ({v} : Finset V)
    omega

set_option maxHeartbeats 1400000 in
lemma slot_count {b : V → V} (h : 15 ≤ G.minDegree) (hb : Match G Y b)
    (S : Finset (V × Fin 3)) : S.card ≤ (S.biUnion (slots G Y b)).card := by
  let T := S.biUnion (slots G Y b)
  have H (p : V × Fin 3) (hp : p ∈ S) :
      6 ≤ ∑ e ∈ T, if e ∈ slots G Y b p then (1:ℕ) else 0 := by
    rw [sum_boole,Nat.cast_id]
    apply (show 6 ≤ (slots G Y b p).card by exact le_trans (by decide) (spare_large h hb p.1)).trans
    exact card_le_card fun e he => mem_filter.mpr ⟨mem_biUnion.mpr ⟨p,hp,he⟩,he⟩
  have hh := sum_le_sum H
  rw [sum_comm (s:=S) (t:=T)] at hh
  have hf : (∑ _ ∈ S, (6:ℕ)) ≤ (∑ _ ∈ T, (6:ℕ)) := hh.trans (sum_le_sum fun e _ => by
    rw [sum_boole,Nat.cast_id]
    exact few_slots G Y b S e)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at hf
  change S.card ≤ T.card
  omega

lemma slot_choice {b : V → V} (h : 15 ≤ G.minDegree) (hb : Match G Y b) :
    ∃ f : V × Fin 3 → Sym2 V, Injective f ∧
      ∀ p, f p ∈ G.incidenceFinset p.1 ∧ f p ∉ matched Y b := by
  obtain ⟨f,hf,hs⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp (slot_count h hb)
  exact ⟨f,hf,fun p => mem_sdiff.mp (hs p)⟩

structure Plan (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) (b : V → V)
    (r : V → Fin 3 → Sym2 V)  : Prop extends Match G Y b where
  inc : ∀ y ∈ Y, ∀ i, r y i ∈ G.incidenceFinset y
  anchor : ∀ x ∉ Y, r (b x) 0 = s(x,b x)
  sep : ∀ y ∈ Y, ∀ z ∈ Y, ∀ i j, r y i = r z j → y = z ∧ i = j
  keep : ∀ x ∉ Y, ∃ f : Fin 3 → Sym2 V, Injective f ∧
    ∀ i, f i ∈ G.incidenceFinset x ∧ ∀ y ∈ Y, ∀ j, f i ≠ r y j

end

section
variable {s : Finset ι} {i j : ι}
variable [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {X Y U : Finset V} {u v w : V}
variable {b : V → V} {r : V → Fin 3 → Sym2 V} {e : Sym2 V}
variable {H : Finset (Sym2 V)} {c : V → Bool} {S : Finset V} {p : V}
variable {l : V} {F A : V → R}
variable {q : Sym2 V → ℕ} {I J K : V → ℕ}
variable {B : V → ℕ}

lemma Indy.meet (h : Indy G Y) (hu : u ∈ Y) (hv : v ∈ Y)
    (he : e ∈ G.incidenceFinset u) (he' : e ∈ G.incidenceFinset v) : u=v := by
  obtain ⟨he,ha⟩ := incident.mp he
  have hb := (incident.mp he').2
  rw [mem_edgeFinset] at he
  induction e with
  | _ x y =>
    have had := (G.mem_edgeSet).mp he
    rcases Sym2.mem_iff.mp ha with rfl|rfl <;> rcases Sym2.mem_iff.mp hb with rfl|rfl
    · rfl
    · exact (h _ hu _ hv had).elim
    · exact (h _ hu _ hv had.symm).elim
    · rfl

set_option maxHeartbeats 1400000 in
lemma plan_of_match (h : 15 ≤ G.minDegree) (hb : Match G Y b) :
    ∃ r, Plan G Y b r := by
  obtain ⟨f,hf,he⟩ := slot_choice h hb
  let r (y : V) (i : Fin 3) := if ha : i = 0 ∧ ∃ x ∉ Y, b x = y
    then s(ha.2.choose,y) else f (y,i)
  have anchor (x : V) (hx : x ∉ Y) : r (b x) 0 = s(x,b x) := by
    have hg : (0:Fin 3)=0 ∧ ∃ z ∉ Y, b z = b x := ⟨rfl,x,hx,rfl⟩
    simp only [r,dite_eq_left hg]
    rw [hb.inject (mem_compl.mpr hg.2.choose_spec.1) (mem_compl.mpr hx) hg.2.choose_spec.2]
  have cases' (y : V) (i : Fin 3) :
      r y i = f (y,i) ∨ (i=0 ∧ ∃ x ∉ Y, b x = y ∧ r y i = s(x,b x)) := by
    by_cases ha : i=0 ∧ ∃ x ∉ Y, b x = y
    · obtain ⟨rfl,x,hx,rfl⟩ := ha
      exact Or.inr ⟨rfl,x,hx,rfl,anchor _ hx⟩
    exact Or.inl (dite_eq_right ha)
  have inc (y : V) (i : Fin 3) : r y i ∈ G.incidenceFinset y := by
    rcases cases' y i with h|⟨_,x,hx,rfl,hf⟩
    · rw [h];exact (he _).1
    rw [hf,incident,mem_edgeFinset,G.mem_edgeSet]
    exact ⟨hb.adj x hx,by simp⟩
  have avoid (z : V × Fin 3) (y : V) (i : Fin 3)
      (eq : f z = r y i) : z = (y,i) := by
    rcases cases' y i with h|⟨_,x,hx,_,hq⟩
    · exact hf (eq.trans h)
    exact ((he z).2 (mem_image.mpr ⟨x,mem_compl.mpr hx,(eq.trans hq).symm⟩)).elim
  refine ⟨r,hb,fun _ _ _ => inc _ _,anchor,?_,?_⟩
  · intro y hy z hz i j h
    have hzy := hb.safe.meet hy hz (inc _ i) (h.symm ▸ inc z j)
    refine ⟨hzy,?_⟩
    rcases cases' y i with he|⟨he,_⟩
    · exact congrArg Prod.snd (avoid _ _ _ (he.symm.trans h))
    rcases cases' z j with he'|⟨he',_⟩
    · exact congrArg Prod.snd (avoid _ _ _ (he'.symm.trans h.symm)).symm
    exact he.trans he'.symm
  intro x hx
  refine ⟨fun i => f (x,i),fun _ _ he => congrArg Prod.snd (hf he),fun i => ⟨(he _).1,?_⟩⟩
  intro y hy j eq
  have ex : x = y := congrArg Prod.fst (avoid _ _ _ eq)
  exact hx (ex.symm ▸ hy)

theorem get_plan [Nonempty V] (h : 15 ≤ G.minDegree) {c : V → Bool} (hc : Proper G c) :
    ∃ Y b r, Plan G Y b r := by
  obtain ⟨Y,hY⟩ := max_indy G
  obtain ⟨b,hb⟩ := bip_match hY hc
  obtain ⟨r,hr⟩ := plan_of_match h hb
  exact ⟨Y,b,r,hr⟩

end

section
variable {s : Finset ι} {i j : ι}
variable [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {X Y U : Finset V} {u v w : V}
variable {b : V → V} {r : V → Fin 3 → Sym2 V} {e : Sym2 V}
variable {H : Finset (Sym2 V)} {c : V → Bool} {S : Finset V} {p : V}
variable {l : V} {F A : V → R}
variable {q : Sym2 V → ℕ} {I J K : V → ℕ}
variable {B : V → ℕ}

def chosen (Y : Finset V) (r : V → Fin 3 → Sym2 V) :=
  (Y ×ˢ (univ : Finset (Fin 3))).image (fun p => r p.1 p.2)
def rest (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) (r : V → Fin 3 → Sym2 V) :=
  G.edgeFinset \ chosen Y r

lemma in_chosen : e ∈ chosen Y r ↔ ∃ y ∈ Y, ∃ i, r y i = e := by
  simp [chosen,mem_image]

lemma Plan.subset (h : Plan G Y b r) : chosen Y r ⊆ G.edgeFinset := by
  intro e he
  obtain ⟨y,hy,i,rfl⟩ := in_chosen.mp he
  exact (incident.mp (h.inc y hy i)).1

lemma Plan.rcard (h : Plan G Y b r) : (chosen Y r).card = 3*Y.card := by
  rw [chosen,card_image_of_injOn,card_product,card_univ,Fintype.card_fin,mul_comm]
  intro p hp q hq he
  exact Prod.ext (h.sep _ (mem_product.mp hp).1 _ (mem_product.mp hq).1 _ _ he).1
    (h.sep _ (mem_product.mp hp).1 _ (mem_product.mp hq).1 _ _ he).2

lemma Plan.rest_card (h : Plan G Y b r) :
    (rest G Y r).card + 3*Y.card = G.edgeFinset.card := by
  rw [rest,← h.rcard,card_sdiff_add_card_eq_card h.subset]

lemma Plan.degree_sum (h : Plan G Y b r) :
    (∑ v ∈ Y, G.degree v) ≤ G.edgeFinset.card := by
  have hd : (Y : Set V).PairwiseDisjoint (fun x => G.incidenceFinset x) := by
    intro x hx y hy hne
    exact disjoint_left.mpr fun _ e f => hne (h.safe.meet hx hy e f)
  have hi : Y.biUnion (fun x => G.incidenceFinset x) ⊆ G.edgeFinset :=
    biUnion_subset_iff_forall_subset.mpr fun x _ => G.incidenceFinset_subset x
  have hh := card_le_card hi
  rw [card_biUnion hd] at hh
  simpa only [card_incidenceFinset_eq_degree] using hh

lemma Plan.room (h : Plan G Y b r) (hg : 15 ≤ G.minDegree) :
    6*Fintype.card V ≤ (rest G Y r).card := by
  have hp (s : Finset V) : 15*s.card ≤ ∑ v ∈ s, G.degree v := by
    rw [mul_comm,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun v _ => hg.trans (G.minDegree_le_degree v)
  have ha := hp univ
  rw [G.sum_degrees_eq_twice_card_edges,card_univ] at ha
  have hb := (hp Y).trans h.degree_sum
  have := h.rest_card
  omega

def atV (H : Finset (Sym2 V)) (x : V) := H.filter (fun e => x ∈ e)

set_option maxHeartbeats 1400000 in
lemma Plan.atV_ge (h : Plan G Y b r) (hg : 15 ≤ G.minDegree) (x : V) :
    3 ≤ (atV (rest G Y r) x).card := by
  by_cases hx : x ∈ Y
  · have hsub : G.incidenceFinset x \ univ.image (r x) ⊆ atV (rest G Y r) x := by
      intro e he
      obtain ⟨hi,hni⟩ := mem_sdiff.mp he
      obtain ⟨he',hx'⟩ := incident.mp hi
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨he',?_⟩,hx'⟩
      intro he
      obtain ⟨y,hy,i,rfl⟩ := in_chosen.mp he
      have hey := h.safe.meet hx hy hi (h.inc _ hy i)
      subst y
      exact hni (mem_image_of_mem _ (mem_univ i))
    have h₁ := hg.trans (G.minDegree_le_degree x)
    have h₂ : (univ.image (r x)).card ≤ 3 := card_image_le.trans (by simp)
    have h₃ := card_sdiff_add_card_inter (G.incidenceFinset x) (univ.image (r x))
    rw [G.card_incidenceFinset_eq_degree x] at h₃
    have h₄ := (card_le_card (show G.incidenceFinset x ∩ univ.image (r x) ⊆ univ.image (r x) from inter_subset_right)).trans h₂
    exact (show 3 ≤ (G.incidenceFinset x \ univ.image (r x)).card by omega).trans (card_le_card hsub)
  obtain ⟨f,hf,hh⟩ := h.keep x hx
  have hsub : univ.image f ⊆ atV (rest G Y r) x := by
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨he,hx⟩ := incident.mp (hh i).1
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,?_⟩,hx⟩
    intro ha
    obtain ⟨y,hy,j,hj⟩ := in_chosen.mp ha
    exact (hh i).2 y hy j hj.symm
  simpa [card_image_of_injective _ hf] using card_le_card hsub

end

section
variable {s : Finset ι} {i j : ι}
variable [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {X Y U : Finset V} {u v w : V}
variable {b : V → V} {r : V → Fin 3 → Sym2 V} {e : Sym2 V}
variable {H : Finset (Sym2 V)} {c : V → Bool} {S : Finset V} {p : V}
variable {l : V} {F A : V → R}
variable {q : Sym2 V → ℕ} {I J K : V → ℕ}
variable {B : V → ℕ}

/- The columns of the unoriented incidence matrix. The equivalence
   relation below records which signed unit vectors are interchangeable
   by linear combinations of the columns. -/
def column (e : Sym2 V) (v : V) : R := if v ∈ e then 1 else 0
def single (u v : V) : R := if u=v then 1 else 0
def signed (c : V → Bool) (x : V) := if c x then single x else -single x

def spanH (H : Finset (Sym2 V)) (x : V → R) := ∃ k, combo H column k = x
def link (H : Finset (Sym2 V)) (c : V → Bool) (u v : V) := spanH H (signed c u - signed c v)

lemma span_zero (H : Finset (Sym2 V)) : spanH H 0 :=
  ⟨fun _ => 0, by simp [combo]⟩

lemma spanH.add {x y : V → R} (hx : spanH H x) (hy : spanH H y) : spanH H (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨fun i => a i+b i,by simp only [combo,add_smul,sum_add_distrib]⟩

lemma spanH.sub {x y : V → R} (hx : spanH H x) (hy : spanH H y) : spanH H (x-y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨_,combo_sub a b⟩

lemma spanH.neg {x : V → R} (hx : spanH H x) : spanH H (-x) := by
  simpa only [zero_sub] using (span_zero H).sub hx

lemma spanH.scale {x : V → R} (hx : spanH H x) (t : R) : spanH H (t • x) := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨_,combo_scale t a⟩

lemma span_col (he : e ∈ H) : spanH H (column e) :=
  ⟨fun f => if f=e then 1 else 0,by simp [combo,ite_smul,he]⟩

lemma col_eq (h : u ≠ v) : column s(u,v) = single u + single v := by
  funext w
  by_cases he : w=u
  · subst w; simp [column,single,h,h.symm]
  by_cases hf : w=v
  · subst w; simp [column,single,h]
  simp [column,single,Sym2.mem_iff,he,hf,Ne.symm he,Ne.symm hf]

lemma refl_link (H : Finset (Sym2 V)) (c : V → Bool) (x : V) : link H c x x := by
  rw [link,sub_self];exact span_zero _

lemma link.symm (h : link H c u v) : link H c v u := by
  simpa only [link,neg_sub] using (spanH.neg h)

lemma link.trans (h : link H c u v) (h' : link H c v w) : link H c u w := by
  simpa only [link,sub_add_sub_cancel] using (spanH.add h h')

lemma link.delta (h : link H c u v) (he : c u = c v) : spanH H (single u - single v) := by
  unfold link signed at h
  rw [he] at h
  cases hx : c v
  · simp only [hx,Bool.false_eq_true,↓reduceIte] at h
    rw [show single u - single v = -(-single u - -single v) by abel]
    exact h.neg
  simpa only [hx,↓reduceIte] using h

lemma adj_link (he : s(u,v) ∈ H) (hc : c u ≠ c v) : link H c u v := by
  have h := span_col he
  rw [col_eq (fun e => hc (congrArg c e))] at h
  unfold link signed
  cases h₁ : c u <;> cases h₂ : c v <;> simp_all only [ne_eq,not_true_eq_false,
    Bool.false_eq_true,↓reduceIte,sub_neg_eq_add]
  exact (show -single u - single v = -(single u + single v) by abel) ▸ h.neg

end

section
variable {s : Finset ι} {i j : ι}
variable [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {X Y U : Finset V} {u v w : V}
variable {b : V → V} {r : V → Fin 3 → Sym2 V} {e : Sym2 V}
variable {H : Finset (Sym2 V)} {c : V → Bool} {S : Finset V} {p : V}
variable {l : V} {F A : V → R}
variable {q : Sym2 V → ℕ} {I J K : V → ℕ}
variable {B : V → ℕ}

lemma three_from (hh : 3 ≤ (atV H u).card) :
    ∃ g : Fin 3 → V, Injective g ∧ ∀ i, s(u,g i) ∈ H := by
  let F := atV H u
  let f := fun i : Fin 3 => F.equivFin.symm (Fin.castLE hh i)
  have hf (i : Fin 3) : u ∈ (f i).val := (mem_filter.mp (f i).property).2
  refine ⟨fun i => (hf i).other,?_,fun i => ?_⟩
  · intro i j he
    have hq := congrArg (fun w => s(u,w)) he
    dsimp only at hq
    rw [Sym2.other_spec,Sym2.other_spec] at hq
    have := F.equivFin.symm.injective (Subtype.ext hq)
    exact Fin.ext (congrArg (fun z : Fin F.card => z.val) this)
  rw [Sym2.other_spec]
  exact (mem_filter.mp (f i).property).1

lemma third {g : Fin 3 → V} (h : Injective g) (x y : V) :
    ∃ i, g i ≠ x ∧ g i ≠ y := by
  by_contra! hn
  have ht : (univ : Finset (Fin 3)).image g ⊆ {x,y} := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem_insert.mpr (or_iff_not_imp_left.mpr fun hh => mem_singleton.mpr (hn i hh))
  have ha := (card_le_card ht).trans (card_insert_le x {y})
  simp [card_image_of_injective _ h] at ha

def tag (H : Finset (Sym2 V)) (c : V → Bool) (Y : Finset V) (l v : V) :=
  ∃ y ∈ Y, link H c v y ∧ c y = c l

def side (H : Finset (Sym2 V)) (c : V → Bool) (Y : Finset V) (l : V) :=
  univ.filter (fun v => (c v = c l ↔ tag H c Y l v))

lemma in_side (l : V) : u ∈ side H c Y l ↔ (c u = c l ↔ tag H c Y l u) := by simp [side]

lemma tag_same {l : V} (h : link H c u v) : tag H c Y l u ↔ tag H c Y l v := by
  constructor
  · rintro ⟨y,hy,h',hc⟩
    exact ⟨y,hy,h.symm.trans h',hc⟩
  rintro ⟨y,hy,h',hc⟩
  exact ⟨y,hy,h.trans h',hc⟩

lemma side_cross {l : V} (h : link H c u v) (hc : c u ≠ c v) :
    u ∈ side H c Y l ↔ v ∉ side H c Y l := by
  rw [in_side,in_side,tag_same h]
  have he : c u = c l ↔ c v ≠ c l := by
    revert hc; generalize c u = a; generalize c v = b; generalize c l = d
    decide +revert
  tauto

lemma side_same {l : V} (h : link H c u v) (hu : u ∉ side H c Y l)
    (hv : v ∉ side H c Y l) : c u = c v := by
  by_contra hn
  exact hu ((side_cross h hn).mpr hv)

set_option maxHeartbeats 1400000 in
lemma choose_side_neighbor (hh : ∀ x, 3 ≤ (atV H x).card)
    (hc : ∀ ⦃x y⦄, s(x,y) ∈ H → c x ≠ c y)
    (hs : ∀ ⦃x y⦄, s(x,y) ∈ H → x ∈ Y → y ∉ Y)
    {l : V} (hu : u ∉ side H c Y l) :
    ∃ w, link H c u w ∧ w ∈ side H c Y l ∧ (∀ v, s(w,v) ∈ H → v ∉ Y) := by
  by_cases ht : tag H c Y l u
  · obtain ⟨y,hy,he,hl⟩ := ht
    refine ⟨y,he,(in_side _).mpr ?_,fun _ h => hs h hy⟩
    exact iff_of_true hl ⟨y,hy,refl_link _ _ _,hl⟩
  by_cases h : ∃ y ∈ Y, link H c u y
  · obtain ⟨y,hy,he⟩ := h
    exact ⟨y,he,(in_side _).mpr (iff_of_false (fun hl => ht ⟨y,hy,he,hl⟩)
      (fun h => ht ((tag_same he).mpr h))),fun _ h => hs h hy⟩
  obtain ⟨g,_,hg⟩ := three_from (hh u)
  have he := adj_link (hg 0) (hc (hg 0))
  exact ⟨_,he,(side_cross he.symm (hc (hg 0)).symm).mpr hu,
    fun v hv hv' => h ⟨v,hv',he.trans (adj_link hv (hc hv))⟩⟩

end

section
variable {s : Finset ι} {i j : ι}
variable [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {X Y U : Finset V} {u v w : V}
variable {b : V → V} {r : V → Fin 3 → Sym2 V} {e : Sym2 V}
variable {H : Finset (Sym2 V)} {c : V → Bool} {S : Finset V} {p : V}
variable {l : V} {F A : V → R}
variable {q : Sym2 V → ℕ} {I J K : V → ℕ}
variable {B : V → ℕ}

structure Split (H : Finset (Sym2 V)) (Y S : Finset V) (p l : V) : Prop where
  center : p ∉ Y
  anchor : l ∈ Y
  left : l ∈ S
  right : p ∉ S
  crosses : ∀ ⦃x y⦄, s(x,y) ∈ H → (x ∈ S ↔ y ∉ S)
  has : ∀ x : V, ∃ y, s(x,y) ∈ H
  shift : ∀ x ∉ S, ∃ z, z ∉ S ∧ z ∉ Y ∧ z ≠ p ∧ z ≠ x ∧ spanH H (single x - single z)

set_option maxHeartbeats 1400000 in
lemma Plan.split [Nonempty V] (h : Plan G Y b r) (hg : 15 ≤ G.minDegree)
    (hc : Proper G c) : ∃ S p, Split (rest G Y r) Y S p (b p) := by
  let H := rest G Y r
  have hh : ∀ x, 3 ≤ (atV H x).card := h.atV_ge hg
  have hge : ∀ ⦃x y⦄, s(x,y) ∈ H → G.Adj x y :=
    fun _ _ he => (G.mem_edgeSet).mp (mem_edgeFinset.mp (mem_sdiff.mp he).1)
  have hcol : ∀ ⦃x y⦄, s(x,y) ∈ H → c x ≠ c y := fun _ _ he => hc (hge he)
  have hs : ∀ ⦃x y⦄, s(x,y) ∈ H → x ∈ Y → y ∉ Y :=
    fun _ _ he hx hy => h.safe _ hx _ hy (hge he)
  have hn (x : V) : ∃ y, s(x,y) ∈ H := by
    obtain ⟨g,_,hg⟩ := three_from (hh x)
    exact ⟨_,hg 0⟩
  have hy₀ : Y.Nonempty := by
    let x : V := Classical.ofNonempty
    exact if hx : x ∈ Y then ⟨x,hx⟩ else ⟨b x,h.right _ hx⟩
  obtain ⟨y,hy⟩ := hy₀
  obtain ⟨p,hp⟩ := hn y
  have hpY := hs hp hy
  have hl := h.right p hpY
  have hpl := hc (h.adj _ hpY)
  have he : c y = c (b p) := by
    have := hcol hp
    exact (show ∀ x y z : Bool, x ≠ y → y ≠ z → x=z by decide) _ _ _ this hpl
  let S := side H c Y (b p)
  have cross : ∀ ⦃x y⦄, s(x,y) ∈ H → (x ∈ S ↔ y ∉ S) :=
    fun _ _ he => side_cross (adj_link he (hcol he)) (hcol he)
  refine ⟨S,p,hpY,hl,(in_side _).mpr (iff_of_true rfl
    ⟨_,hl,refl_link _ _ _,rfl⟩),?_,cross,hn,?_⟩
  · exact (cross hp).mp ((in_side _).mpr (iff_of_true he ⟨_,hy,refl_link _ _ _,he⟩))
  intro x hx
  obtain ⟨w,hw,hwS,hN⟩ := choose_side_neighbor hh hcol hs hx
  obtain ⟨g,hg,hgH⟩ := three_from (hh w)
  obtain ⟨i,hi,hi'⟩ := third hg p x
  have h' := hw.trans (adj_link (hgH i) (hcol (hgH i)))
  have hz := (cross (hgH i)).mp hwS
  exact ⟨_,hz,hN _ (hgH i),hi,hi',h'.delta (side_same h' hx hz)⟩

def leftSum (S : Finset V) : (V → R) →ₗ[R] R :=
  ∑ x ∈ S, LinearMap.proj x

lemma left_eval (S : Finset V) (z : V → R) : leftSum S z = ∑ x ∈ S, z x := by
  simp [leftSum,LinearMap.sum_apply]

lemma Split.one {l : V} (h : Split H Y S p l) (e : Sym2 V) (he : e ∈ H) :
    leftSum S (column e) = 1 := by
  induction e with
  | _ x y =>
    have hc := h.crosses he
    have hne : x ≠ y := fun e => by subst y;tauto
    rw [col_eq hne,map_add,left_eval,left_eval]
    by_cases hx : x ∈ S
    · simp [single,hx,hc.mp hx]
    have hy : y ∈ S := by_contra fun hn => hx (hc.mpr hn)
    simp [single,hx,hy]

end

section
variable {s : Finset ι} {i j : ι}
variable [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {X Y U : Finset V} {u v w : V}
variable {b : V → V} {r : V → Fin 3 → Sym2 V} {e : Sym2 V}
variable {H : Finset (Sym2 V)} {c : V → Bool} {S : Finset V} {p : V}
variable {l : V} {F A : V → R}
variable {q : Sym2 V → ℕ} {I J K : V → ℕ}
variable {B : V → ℕ}

set_option maxHeartbeats 1400000 in
lemma Split.on_left (h : Split H Y S p l) (F : V → R) (U : Finset V) (hu : U ⊆ S) :
    ∃ A, spanH H A ∧ ∀ x ∈ U, A x = F x := by
  induction U using Finset.induction_on with
  | empty => exact ⟨0,span_zero H,by simp⟩
  | @insert x U hx ih =>
    obtain ⟨A,ha,he⟩ := ih ((subset_insert _ _).trans hu)
    obtain ⟨y,hy⟩ := h.has x
    have hs := hu (mem_insert_self x U)
    have hn := (h.crosses hy).mp hs
    refine ⟨_,ha.add ((span_col hy).scale (F x-A x)),?_⟩
    intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · simp [column]
    have hwx : w ≠ x := ne_of_mem_of_not_mem hw hx
    have hwy : w ≠ y := ne_of_mem_of_not_mem (hu (mem_insert_of_mem hw)) hn
    simp [column,Sym2.mem_iff,hwx,hwy,he _ hw]

lemma avoid_two (x y : R) : ∃ t : R, x+t ≠ 0 ∧ y-t ≠ 0 := by
  exact (show ∀ x y : R, ∃ t : R, x+t ≠ 0 ∧ y-t ≠ 0 by decide) x y

def Accept (Y : Finset V) (p : V) (d : R) (x : V) (a : R) :=
  (x ∈ Y → a = 0) ∧ (x ∉ Y → a ≠ 0) ∧ (x = p → a ≠ d)

lemma all_cases (hp : p ∉ Y) (x : V) (d : R) : ∃ a, Accept Y p d x a := by
  by_cases hx : x ∈ Y
  · exact ⟨0,fun _ => rfl,fun hn => (hn hx).elim,
      fun e => (hp (e ▸ hx)).elim⟩
  obtain ⟨a,ha,hd⟩ := (show ∀ d : R, ∃ a, a ≠ 0 ∧ a ≠ d by decide) d
  exact ⟨a,fun h => (hx h).elim,fun _ => ha,fun _ => hd⟩

lemma Split.change (h : Split H Y S p l) (F : V → R) (d : R)
    (ha : spanH H A) (hx : u ∉ S) (z : V)
    (hz : z ∉ S) (hne : z ≠ u) (hd : spanH H (single u - single z)) :
    ∃ A', spanH H A' ∧ (∀ w, w ≠ u → w ≠ z → A' w = A w) ∧
      A' u + F u = (A u + F u)+d ∧ A' z + F z = (A z + F z)-d := by
  refine ⟨_,ha.add (hd.scale d),?_,?_,?_⟩
  · intro w hw hw'
    simp [single,hw.symm,hw'.symm]
  · simp [single,hne]; ring
  simp [single,hne.symm]; ring

set_option maxHeartbeats 1400000 in
lemma Split.special (h : Split H Y S p l) (F : V → R) (d : R)
    (ha : spanH H A) (U : Finset V) (hu : ∀ x ∈ U, x ∉ S ∧ (x ∈ Y ∨ x=p)) :
    ∃ B, spanH H B ∧ Set.EqOn B A ↑S ∧ ∀ x ∈ U, Accept Y p d x (B x+F x) := by
  induction U using Finset.induction_on with
  | empty => exact ⟨_,ha,Set.eqOn_refl _ _,by simp⟩
  | @insert x U hx ih =>
    have hs := (hu x (mem_insert_self _ _)).1
    obtain ⟨B,hB,hBS,hgood⟩ := ih fun v hv => hu _ (mem_insert_of_mem hv)
    obtain ⟨z,hz,hzy,hp,hne,hd⟩ := h.shift x hs
    obtain ⟨a,ha⟩ := all_cases h.center x d
    obtain ⟨B',hb,he,hx',_⟩ := h.change F (a-(B x+F x)) hB hs z hz hne hd
    refine ⟨_,hb,fun w hw => (he w (ne_of_mem_of_not_mem hw hs)
      (ne_of_mem_of_not_mem hw hz)).trans (hBS hw),?_⟩
    intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · rw [hx',add_sub_cancel];exact ha
    have hn : w ≠ z := by
      intro h'
      subst w
      exact (hu _ (mem_insert_of_mem hw)).2.elim hzy hp
    rw [he w (ne_of_mem_of_not_mem hw hx) hn]
    exact hgood w hw

end

section
variable {s : Finset ι} {i j : ι}
variable [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {X Y U : Finset V} {u v w : V}
variable {b : V → V} {r : V → Fin 3 → Sym2 V} {e : Sym2 V}
variable {H : Finset (Sym2 V)} {c : V → Bool} {S : Finset V} {p : V}
variable {l : V} {F A : V → R}
variable {q : Sym2 V → ℕ} {I J K : V → ℕ}
variable {B : V → ℕ}

set_option maxHeartbeats 1400000 in
lemma Split.ordinary (h : Split H Y S p l) (F : V → R) (d : R)
    (ha : spanH H A) (U : Finset V) (hu : ∀ x ∈ U, x ∉ S ∧ x ∉ Y ∧ x ≠ p) :
    ∃ B, spanH H B ∧ Set.EqOn B A ↑S ∧
      ∀ x, x ∈ U ∨ Accept Y p d x (A x+F x) → Accept Y p d x (B x+F x) := by
  induction U using Finset.induction_on with
  | empty => exact ⟨_,ha,Set.eqOn_refl _ _,by simp⟩
  | @insert x U hx ih =>
    obtain ⟨hs,hy,hxp⟩ := hu x (mem_insert_self _ _)
    obtain ⟨B,hB,hBS,hgood⟩ := ih fun v hv => hu _ (mem_insert_of_mem hv)
    obtain ⟨z,hz,hzy,hp,hne,hd⟩ := h.shift x hs
    obtain ⟨a,h₁,h₂⟩ := avoid_two (B x+F x) (B z+F z)
    obtain ⟨B',hb,he,hx',hz'⟩ := h.change F a hB hs z hz hne hd
    refine ⟨_,hb,fun w hw => (he w (ne_of_mem_of_not_mem hw hs)
      (ne_of_mem_of_not_mem hw hz)).trans (hBS hw),?_⟩
    intro w hw
    by_cases heq : w=x
    · subst w
      rw [hx']
      simp [Accept,hy,hxp,h₁]
    by_cases hze : w=z
    · subst w
      rw [hz']
      simp [Accept,hzy,hp,h₂]
    rw [he w heq hze]
    exact hgood w (by simpa [heq] using hw)

structure Separated (Y : Finset V) (p l : V) (A : V → R) : Prop where
  leaves : ∀ y ∈ Y, y ≠ l → A y = 0
  centers : ∀ x ∉ Y, A x ≠ 0
  anchor : A p ≠ A l

set_option maxHeartbeats 1400000 in
lemma Split.feas (h : Split H Y S p l) (F : V → R) :
    ∃ A, feasible H column A ∧ Separated Y p l (fun v => A v + F v) := by
  let L := fun x => (if x ∈ Y then (0:R) else 1)-F x
  let g := update L l (mass H.card - ∑ x ∈ S.erase l, L x)
  have hm : (∑ x ∈ S, g x) = mass H.card := by
    have he : (∑ x ∈ S.erase l, g x) = ∑ x ∈ S.erase l, L x :=
      sum_congr rfl (fun _ hx => update_of_ne (mem_erase.mp hx).1 _ _)
    rw [← sum_erase_add _ _ h.left,he]
    simp [g]
  let d := g l + F l
  obtain ⟨A,hA,hg⟩ := h.on_left g S Subset.rfl
  let U := univ.filter fun x => x ∉ S ∧ (x ∈ Y ∨ x=p)
  let W := univ.filter fun x => x ∉ S ∧ x ∉ Y ∧ x≠p
  obtain ⟨B,hB,hb,h₁⟩ := h.special F d hA U (fun _ hx => (mem_filter.mp hx).2)
  obtain ⟨C,hC,hc,h₂⟩ := h.ordinary F d hB W (fun _ hx => (mem_filter.mp hx).2)
  have he (x : V) (hx : x ∈ S) : C x = g x := (hc hx).trans ((hb hx).trans (hg x hx))
  have hl : C l + F l = d := congrArg (· + F l) (he _ h.left)
  have hp (x : V) (hx : x ≠ l) : Accept Y p d x (C x + F x) := by
    by_cases hs : x ∈ S
    · have hn : x ≠ p := ne_of_mem_of_not_mem hs h.right
      rw [he _ hs,show g x = L x from update_of_ne hx _ _]
      by_cases hy : x ∈ Y <;> simp [L,Accept,hy,hn]
    apply h₂
    by_cases hr : x ∈ Y ∨ x=p
    · exact Or.inr (h₁ x (mem_filter.mpr ⟨mem_univ _,hs,hr⟩))
    exact Or.inl (mem_filter.mpr ⟨mem_univ _,hs,not_or.mp hr⟩)
  refine ⟨C,?_,fun y hy hn => (hp y hn).1 hy,fun x hx =>
    (hp x (ne_of_mem_of_not_mem h.anchor hx).symm).2.1 hx,?_⟩
  · obtain ⟨c,hc⟩ := hC
    exact ⟨c,hc,by rw [← combo_total (leftSum S) h.one,hc,left_eval];exact
      (sum_congr rfl he).trans hm⟩
  rw [hl]
  exact (hp p (ne_of_mem_of_not_mem h.anchor h.center).symm).2.2 rfl

lemma Split.orders (h : Split H Y S p l) (hcap : 6*Fintype.card V ≤ H.card)
    (F : V → R) :
    ∃ q, Orders H q ∧ Separated Y p l (fun v => value H column q v + F v) := by
  obtain ⟨A,⟨c,hc,hm⟩,hs⟩ := h.feas F
  obtain ⟨q,hq,he⟩ := permute_interval (leftSum S) h.one hcap c hm
  refine ⟨q,hq,?_⟩
  rw [he,hc]
  exact hs

end

section
variable {s : Finset ι} {i j : ι}
variable [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {X Y U : Finset V} {u v w : V}
variable {b : V → V} {r : V → Fin 3 → Sym2 V} {e : Sym2 V}
variable {H : Finset (Sym2 V)} {c : V → Bool} {S : Finset V} {p : V}
variable {l : V} {F A : V → R}
variable {q : Sym2 V → ℕ} {I J K : V → ℕ}
variable {B : V → ℕ}

/- Deng--Yu three pools. Labels at the anchors and all other
   terminal edges are multiples of three. -/
def starts (H : Finset (Sym2 V)) (q : Sym2 V → ℕ) (t : ℕ) (x : V) :=
  ∑ e ∈ H, if x ∈ e then 3*t+q e else 0

def controls (Y : Finset V) (r : V → Fin 3 → Sym2 V) (I J : V → ℕ) (x : V) :=
  ∑ y ∈ Y, ((if x ∈ r y 1 then 3*I y - 2 else 0) + (if x ∈ r y 2 then 3*J y - 1 else 0))

def tips (U : Finset V) (r : V → Fin 3 → Sym2 V) (K : V → ℕ) (x : V) :=
  ∑ y ∈ U, if x ∈ r y 0 then 3*K y else 0

def residues (Y : Finset V) (r : V → Fin 3 → Sym2 V) (x : V) :=
  ∑ y ∈ Y, (column (r y 1) x + 2*column (r y 2) x)

lemma starts_mod (H : Finset (Sym2 V)) (q : Sym2 V → ℕ) (t : ℕ) (x : V) :
    (starts H q t x : R) = value H column q x := by
  rw [starts,value,combo,Nat.cast_sum,Finset.sum_apply]
  refine sum_congr rfl fun e he => ?_
  by_cases hx : x ∈ e <;>
    simp [Pi.smul_apply,column,hx,show (3:R)=0 by decide]

lemma controls_mod (r : V → Fin 3 → Sym2 V) (hi : Orders Y I) (hj : Orders Y J) (x : V) :
    (controls Y r I J x : R) = residues Y r x := by
  rw [controls,residues,Nat.cast_sum]
  refine sum_congr rfl fun y hy => ?_
  have ha := (hi.bound hy).1
  have hb := (hj.bound hy).1
  have he : ((3*I y - 2:ℕ):R) = 1 := by
    rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,show (3:R)=0 by decide,zero_mul]
    decide
  have hf : ((3*J y - 1:ℕ):R) = 2 := by
    rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,show (3:R)=0 by decide,zero_mul]
    decide
  by_cases h₁ : x ∈ r y 1 <;> by_cases h₂ : x ∈ r y 2 <;> simp [column,h₁,h₂,he,hf]

lemma tips_mod (U : Finset V) (r : V → Fin 3 → Sym2 V) (K : V → ℕ) (x : V) :
    (tips U r K x : R) = 0 := by
  rw [tips,Nat.cast_sum]
  exact sum_eq_zero fun y _ => by split <;> simp [show (3:R)=0 by decide]

lemma Plan.only (h : Plan G Y b r) (hx : u ∈ Y) (hy : v ∈ Y) (i : Fin 3) :
    u ∈ r v i ↔ u=v := by
  have he := h.inc v hy i
  exact ⟨fun ha => h.safe.meet hx hy (incident.mpr ⟨(incident.mp he).1,ha⟩) he,
    fun e => e.symm ▸ (incident.mp he).2⟩

lemma Plan.controls_leaf (h : Plan G Y b r) (hx : u ∈ Y) (I J : V → ℕ) :
    controls Y r I J u = (3*I u - 2) + (3*J u - 1) := by
  rw [controls,sum_eq_single_of_mem u hx]
  · simp [h.only hx hx]
  intro y hy hn
  simp [h.only hx hy,hn.symm]

lemma Plan.tips_leaf (h : Plan G Y b r) (hx : u ∈ Y) (K : V → ℕ) :
    tips Y r K u = 3*K u := by
  rw [tips,sum_eq_single_of_mem u hx]
  · simp [h.only hx hx]
  intro y hy hn
  simp [h.only hx hy,hn.symm]

end

section
variable {s : Finset ι} {i j : ι}
variable [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {X Y U : Finset V} {u v w : V}
variable {b : V → V} {r : V → Fin 3 → Sym2 V} {e : Sym2 V}
variable {H : Finset (Sym2 V)} {c : V → Bool} {S : Finset V} {p : V}
variable {l : V} {F A : V → R}
variable {q : Sym2 V → ℕ} {I J K : V → ℕ}
variable {B : V → ℕ}

def sumAt (Y : Finset V) (r : V → Fin 3 → Sym2 V) (B K : V → ℕ) (x : V) :=
  B x + tips Y r K x

set_option maxHeartbeats 1400000 in
lemma leaf_order (h : Plan G Y b r) (B : V → ℕ) :
    ∃ I J, Orders Y I ∧ Orders Y J ∧
      ∀ K, Orders Y K →
        Set.InjOn (sumAt Y r (fun v => B v + controls Y r I J v) K) ↑Y := by
  obtain ⟨I,J,hi,hj,he⟩ := hall_orders Y (fun y => B y / 3)
  refine ⟨I,J,hi,hj,?_⟩
  intro K hk x hx y hy hs
  have hh (w : V) (hw : w ∈ Y) :
      sumAt Y r (fun v => B v + controls Y r I J v) K w / 3 + 1 =
        B w / 3 + I w + J w + K w := by
    rw [sumAt,h.controls_leaf hw,h.tips_leaf hw]
    have := (hi.bound hw).1
    have := (hj.bound hw).1
    omega
  have ha := hh x hx
  rw [hs,hh y hy] at ha
  have hq := congrArg (fun i : ℕ => (i:ZMod (Y.card+1))) ha.symm
  simp only [Nat.cast_add] at hq
  rw [he x hx y hy] at hq
  have hv := congrArg ZMod.val (add_left_cancel hq)
  rw [ZMod.val_natCast_of_lt (Nat.lt_succ_of_le (hk.bound hx).2),
      ZMod.val_natCast_of_lt (Nat.lt_succ_of_le (hk.bound hy).2)] at hv
  exact hk.inj hx hy hv

def bare (H : Finset (Sym2 V)) (q : Sym2 V → ℕ) (Y : Finset V)
    (r : V → Fin 3 → Sym2 V) (I J : V → ℕ) (x : V) :=
  starts H q Y.card x + controls Y r I J x

lemma prelabel (h : Plan G Y b r) (hg : 15 ≤ G.minDegree)
    (hs : Split (rest G Y r) Y S p (b p)) :
    ∃ q I J, Orders (rest G Y r) q ∧ Orders Y I ∧ Orders Y J ∧
      Separated Y p (b p) (fun v => (bare (rest G Y r) q Y r I J v : R)) ∧
      ∀ K, Orders Y K → Set.InjOn (sumAt Y r (bare (rest G Y r) q Y r I J) K) ↑Y := by
  obtain ⟨q,hq,he⟩ := hs.orders (h.room hg) (residues Y r)
  obtain ⟨I,J,hi,hj,hl⟩ := leaf_order h (starts (rest G Y r) q Y.card)
  refine ⟨q,I,J,hq,hi,hj,?_,hl⟩
  simp only [bare,Nat.cast_add,starts_mod,controls_mod r hi hj]
  exact he

end

section
variable {s : Finset ι} {i j : ι}
variable [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {X Y U : Finset V} {u v w : V}
variable {b : V → V} {r : V → Fin 3 → Sym2 V} {e : Sym2 V}
variable {H : Finset (Sym2 V)} {c : V → Bool} {S : Finset V} {p : V}
variable {l : V} {F A : V → R}
variable {q : Sym2 V → ℕ} {I J K : V → ℕ}
variable {B : V → ℕ}

set_option maxHeartbeats 1400000 in
lemma rank_centers (X : Finset V) (a : V → ℤ) (m : ℕ) :
    ∃ f, Orders X f ∧ Set.InjOn (fun x => a x + 3 * ((m:ℤ)+f x)) ↑X := by
  letI : DecidableEq V := fun a b => Classical.propDecidable (a=b)
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with he|hne
    · subst X
      obtain ⟨f,hf⟩ := orders_exist (∅ : Finset V)
      exact ⟨f,hf,by simp⟩
    obtain ⟨x,hx,hmax⟩ := exists_max_image X a hne
    obtain ⟨f,hf,hg⟩ := ih _ (erase_ssubset hx)
    refine ⟨high X x f,extend_high hx hf,?_⟩
    have h₁ (y : V) (hy : y ∈ X) (hn : y ≠ x) :
        a y + 3 * ((m:ℤ) + high X x f y) < a x + 3 * ((m:ℤ) + high X x f x) := by
      have ha := hmax _ hy
      have hb := (hf.bound (mem_erase.mpr ⟨hn,hy⟩)).2
      have hc := card_erase_add_one hx
      rw [high,update_of_ne hn,update_self]
      omega
    intro y hy z hz he
    by_cases hxy : y=x
    · subst y
      by_contra h
      exact (h₁ z hz (Ne.symm h)).ne he.symm
    by_cases hxz : z=x
    · subst z
      exact ((h₁ y hy hxy).ne he).elim
    apply hg (mem_erase.mpr ⟨hxy,hy⟩) (mem_erase.mpr ⟨hxz,hz⟩)
    simpa only [high,update_of_ne hxy,update_of_ne hxz] using he

def extras (Y : Finset V) (b : V → V) := Y \ (Yᶜ).image b

set_option maxHeartbeats 1400000 in
lemma Plan.attach (h : Plan G Y b r) (hg : Orders (extras Y b) I)
    (hf : Orders (Yᶜ) J) :
    ∃ K, Orders Y K ∧ Set.EqOn K I ↑(extras Y b) ∧
      ∀ x ∉ Y, K (b x) = (extras Y b).card + J x := by
  let U := extras Y b
  let T := Yᶜ.image b
  have ht : T ⊆ Y := image_subset_iff.mpr fun x hx => h.right _ (mem_compl.mp hx)
  have he : U.card + Yᶜ.card = Y.card := by
    have he' : U.card + T.card = Y.card := card_sdiff_add_card_eq_card ht
    rwa [show T.card = Yᶜ.card from card_image_of_injOn h.inject] at he'
  let K := fun v => if hv : v ∈ T then
    U.card + J (mem_image.mp hv).choose else I v
  have kX (x : V) (hx : x ∉ Y) : K (b x) = U.card + J x := by
    have hT : b x ∈ T := mem_image.mpr ⟨x,mem_compl.mpr hx,rfl⟩
    simp only [K,dite_eq_left hT]
    rw [h.inject (mem_image.mp hT).choose_spec.1 (mem_compl.mpr hx) (mem_image.mp hT).choose_spec.2]
  have kY : Set.EqOn K I ↑U := fun v hv => dite_eq_right (mem_sdiff.mp hv).2
  have splitY (x : V) (hx : x ∈ Y) : x ∈ U ∨ ∃ z ∈ Yᶜ, b z=x :=
    or_iff_not_imp_right.mpr (fun hn => mem_sdiff.mpr ⟨hx,fun hh => hn (mem_image.mp hh)⟩)
  refine ⟨K,⟨?_,?_⟩,kY,kX⟩
  · intro x hx y hy hk
    rcases splitY _ hx with h₁|⟨v,hv,rfl⟩ <;> rcases splitY _ hy with h₂|⟨w,hw,rfl⟩
    · exact hg.inj h₁ h₂ ((kY h₁).symm.trans (hk.trans (kY h₂)))
    · rw [kY h₁,kX _ (mem_compl.mp hw)] at hk
      have hi : I x ≤ U.card := (hg.bound h₁).2
      have := (hf.bound hw).1
      omega
    · rw [kY h₂,kX _ (mem_compl.mp hv)] at hk
      have hi : I y ≤ U.card := (hg.bound h₂).2
      have := (hf.bound hv).1
      omega
    rw [kX _ (mem_compl.mp hv),kX _ (mem_compl.mp hw)] at hk
    exact congrArg b (hf.inj hv hw (Nat.add_left_cancel hk))
  intro x hx
  rw [mem_Icc]
  rcases splitY _ hx with hh|⟨w,hw,rfl⟩
  · rw [kY hh]
    have hi : 1 ≤ I x ∧ I x ≤ U.card := hg.bound hh
    omega
  rw [kX _ (mem_compl.mp hw)]
  have := hf.bound hw
  omega

end

section
variable {s : Finset ι} {i j : ι}
variable [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {X Y U : Finset V} {u v w : V}
variable {b : V → V} {r : V → Fin 3 → Sym2 V} {e : Sym2 V}
variable {H : Finset (Sym2 V)} {c : V → Bool} {S : Finset V} {p : V}
variable {l : V} {F A : V → R}
variable {q : Sym2 V → ℕ} {I J K : V → ℕ}
variable {B : V → ℕ}

set_option maxHeartbeats 1400000 in
lemma Plan.tips_center (h : Plan G Y b r) (hx : u ∉ Y)
    (he : Set.EqOn K I ↑(extras Y b)) :
    tips Y r K u = tips (extras Y b) r I u + 3*K (b u) := by
  have ht : Yᶜ.image b ⊆ Y := image_subset_iff.mpr fun _ hw => h.right _ (mem_compl.mp hw)
  unfold tips
  rw [← sum_sdiff ht]
  congr 1
  · exact sum_congr rfl fun _ hy => by rw [he hy]
  rw [sum_image h.inject,sum_eq_single_of_mem u (mem_compl.mpr hx)]
  · rw [h.anchor u hx]
    simp
  intro v hv hvu
  have hv' := mem_compl.mp hv
  have hn := (ne_of_mem_of_not_mem (h.right _ hv') hx).symm
  simp [h.anchor v hv',Sym2.mem_iff,hvu.symm,hn]

def corrected (Y : Finset V) (r : V → Fin 3 → Sym2 V) (b : V → V) (p : V)
    (B I : V → ℕ) (x : V) : ℤ :=
  ((B x : ℤ) + tips (extras Y b) r I x) -
    (if (B x:R) = (B (b p):R) then (B (b p):ℤ) - (B p + (tips (extras Y b) r I p : ℤ))
      else 0)

lemma final_res (Y : Finset V) (r : V → Fin 3 → Sym2 V) (B K : V → ℕ) (x : V) :
    (sumAt Y r B K x : R) = (B x : R) := by
  rw [sumAt,Nat.cast_add,tips_mod,add_zero]

set_option maxHeartbeats 1400000 in
lemma finish_tips (h : Plan G Y b r) (hp : p ∉ Y)
    (hs : Separated Y p (b p) (fun v => (B v:R)))
    (hl : ∀ K, Orders Y K → Set.InjOn (sumAt Y r B K) ↑Y) :
    ∃ K, Orders Y K ∧ Injective (sumAt Y r B K) := by
  obtain ⟨I,hi⟩ := orders_exist (extras Y b)
  let m := (extras Y b).card
  let C := corrected Y r b p B I
  obtain ⟨J,hj,hord⟩ := rank_centers Yᶜ C m
  obtain ⟨K,hk,he,hK⟩ := h.attach hi hj
  refine ⟨K,hk,?_⟩
  let U := sumAt Y r B K
  let Δ : ℤ := (B (b p):ℤ) - (B p + (tips (extras Y b) r I p:ℤ))
  let z := fun x => if (B x:R) = (B (b p):R) then Δ else 0
  have ord (x : V) (hx : x ∉ Y) :
      C x + 3*((m:ℤ)+J x) = (U x:ℤ) - z x := by
    unfold U sumAt
    rw [h.tips_center hx he,hK x hx]
    unfold C corrected z Δ m
    push_cast
    ring
  have eqR {x y : V} (he : U x = U y) : (B x:R) = (B y:R) :=
    (final_res Y r B K x).symm.trans ((congrArg (fun a : ℕ => (a:R)) he).trans
      (final_res Y r B K y))
  have hm {x y : V} (hx : x ∉ Y) (hy : y ∈ Y) (heq : U x = U y) : False := by
    have he' := eqR heq
    have hxy : y = b p := by_contra fun hn => hs.centers x hx (he'.trans (hs.leaves y hy hn))
    subst y
    have hp' : (B p:R) ≠ (B (b p):R) := hs.anchor
    have hzp : z p = 0 := ite_eq_right hp'
    have hzx : z x = Δ := if_pos he'
    have he₁ : (U (b p):ℤ) - Δ = U p := by
      unfold U sumAt Δ
      rw [h.tips_leaf (h.right p hp),h.tips_center hp he]
      push_cast
      ring
    have hx' : x = p := hord (mem_compl.mpr hx) (mem_compl.mpr hp) (by
      dsimp only
      rw [ord _ hx,ord _ hp,hzp,hzx,heq,he₁,sub_zero])
    exact hp' (hx' ▸ he')
  intro x y hxy
  change U x = U y at hxy
  by_cases hx : x ∈ Y
  · by_cases hy : y ∈ Y
    · exact hl _ hk hx hy hxy
    exact (hm hy hx hxy.symm).elim
  by_cases hy : y ∈ Y
  · exact (hm hx hy hxy).elim
  apply hord (mem_compl.mpr hx) (mem_compl.mpr hy)
  have hz : z x = z y := by unfold z; rw [eqR hxy]
  dsimp only
  rw [ord _ hx,ord _ hy,hz,hxy]

end

section
variable {s : Finset ι} {i j : ι}
variable [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {X Y U : Finset V} {u v w : V}
variable {b : V → V} {r : V → Fin 3 → Sym2 V} {e : Sym2 V}
variable {H : Finset (Sym2 V)} {c : V → Bool} {S : Finset V} {p : V}
variable {l : V} {F A : V → R}
variable {q : Sym2 V → ℕ} {I J K : V → ℕ}
variable {B : V → ℕ}

def pack (I J K : V → ℕ) (y : V) (j : Fin 3) :=
  if j = 0 then 3*K y else if j = 1 then 3*I y - 2 else 3*J y - 1

lemma pack_bound (hi : Orders Y I) (hj : Orders Y J) (hk : Orders Y K)
    (hy : u ∈ Y) (i : Fin 3) : 1 ≤ pack I J K u i ∧ pack I J K u i ≤ 3*Y.card := by
  have := hi.bound hy
  have := hj.bound hy
  have := hk.bound hy
  unfold pack
  split <;> [omega;split <;> omega]

set_option maxHeartbeats 1400000 in
lemma pack_inj (hi : Orders Y I) (hj : Orders Y J) (hk : Orders Y K)
    (hx : u ∈ Y) (hy : v ∈ Y) {i j : Fin 3}
    (he : pack I J K u i = pack I J K v j) : u = v ∧ i = j := by
  have := hi.bound hx
  have := hj.bound hx
  have := hk.bound hx
  have := hi.bound hy
  have := hj.bound hy
  have := hk.bound hy
  have hn : i = j := by
    unfold pack at he
    split_ifs at he <;> omega
  subst j
  refine ⟨?_,rfl⟩
  unfold pack at he
  split at he
  · exact hk.inj hx hy (by omega)
  split at he
  · exact hi.inj hx hy (by omega)
  exact hj.inj hx hy (by omega)

def writeLabels (Y : Finset V) (r : V → Fin 3 → Sym2 V)
    (q : Sym2 V → ℕ) (I J K : V → ℕ) (e : Sym2 V) :=
  if hh : ∃ z : V × Fin 3, z.1 ∈ Y ∧ r z.1 z.2 = e
  then pack I J K hh.choose.1 hh.choose.2 else 3*Y.card + q e

lemma Plan.mark (h : Plan G Y b r) (q : Sym2 V → ℕ) (I J K : V → ℕ)
    (hy : u ∈ Y) (j : Fin 3) :
    writeLabels Y r q I J K (r u j) = pack I J K u j := by
  have hh : ∃ z : V × Fin 3, z.1 ∈ Y ∧ r z.1 z.2 = r u j := ⟨(u,j),hy,rfl⟩
  obtain ⟨h₁,h₂⟩ := h.sep _ hh.choose_spec.1 _ hy _ _ hh.choose_spec.2
  simp only [writeLabels,dite_eq_left hh,h₁,h₂]

lemma plain (he : e ∈ rest G Y r) (q : Sym2 V → ℕ) (I J K : V → ℕ) :
    writeLabels Y r q I J K e = 3*Y.card + q e := by
  refine dite_eq_right ?_
  rintro ⟨z,hy,hz⟩
  exact (mem_sdiff.mp he).2 (in_chosen.mpr ⟨_,hy,_,hz⟩)

set_option maxHeartbeats 1400000 in
lemma Plan.labels (h : Plan G Y b r) (hq : Orders (rest G Y r) q)
    (hi : Orders Y I) (hj : Orders Y J) (hk : Orders Y K) :
    Orders G.edgeFinset (writeLabels Y r q I J K) := by
  have hc := h.rest_card
  have cases' {e : Sym2 V} (he : e ∈ G.edgeFinset) :
      e ∈ rest G Y r ∨ ∃ y ∈ Y, ∃ i, r y i = e := by
    rw [← in_chosen]
    exact or_iff_not_imp_right.mpr fun hn => mem_sdiff.mpr ⟨he,hn⟩
  constructor
  · intro e he f hf heq
    rcases cases' he with hl|⟨x,hx,i,rfl⟩ <;> rcases cases' hf with hr|⟨y,hy,j,rfl⟩
    · rw [plain hl,plain hr] at heq
      exact hq.inj hl hr (Nat.add_left_cancel heq)
    · rw [plain hl,h.mark _ _ _ _ hy] at heq
      have := hq.bound hl
      have := pack_bound hi hj hk hy j
      omega
    · rw [h.mark _ _ _ _ hx,plain hr] at heq
      have := hq.bound hr
      have := pack_bound hi hj hk hx i
      omega
    rw [h.mark _ _ _ _ hx,h.mark _ _ _ _ hy] at heq
    obtain ⟨rfl,rfl⟩ := pack_inj hi hj hk hx hy heq
    rfl
  intro e he
  rw [mem_Icc]
  rcases cases' he with hl|⟨x,hx,i,rfl⟩
  · rw [plain hl]
    have := hq.bound hl
    omega
  rw [h.mark _ _ _ _ hx]
  have := pack_bound hi hj hk hx i
  omega

end

section
variable {s : Finset ι} {i j : ι}
variable [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {X Y U : Finset V} {u v w : V}
variable {b : V → V} {r : V → Fin 3 → Sym2 V} {e : Sym2 V}
variable {H : Finset (Sym2 V)} {c : V → Bool} {S : Finset V} {p : V}
variable {l : V} {F A : V → R}
variable {q : Sym2 V → ℕ} {I J K : V → ℕ}
variable {B : V → ℕ}

set_option maxHeartbeats 1400000 in
lemma Plan.invoice (h : Plan G Y b r) (q : Sym2 V → ℕ) (I J K : V → ℕ) (x : V) :
    (∑ e ∈ G.incidenceFinset x, writeLabels Y r q I J K e) =
      sumAt Y r (bare (rest G Y r) q Y r I J) K x := by
  let f := writeLabels Y r q I J K
  let g := fun e => if x ∈ e then f e else 0
  have highSum : (∑ e ∈ rest G Y r, g e) = starts (rest G Y r) q Y.card x := by
    refine sum_congr rfl fun e he => ?_
    simp only [g,f,plain he]
  have lowSum : (∑ e ∈ chosen Y r, g e) = controls Y r I J x + tips Y r K x := by
    have hin : Set.InjOn (fun z : V × Fin 3 => r z.1 z.2) ↑(Y ×ˢ (univ : Finset (Fin 3))) := by
      intro z hz w hw he
      obtain ⟨h₁,h₂⟩ := h.sep _ (mem_product.mp hz).1 _ (mem_product.mp hw).1 _ _ he
      exact Prod.ext h₁ h₂
    rw [chosen,sum_image hin,sum_product,controls,tips,← sum_add_distrib]
    refine sum_congr rfl fun y hy => ?_
    rw [Fin.sum_univ_three]
    simp only [g,f,h.mark _ _ _ _ hy,pack]
    norm_num
    omega
  rw [incidenceFinset_eq_filter,sum_filter]
  change (∑ e ∈ G.edgeFinset, g e) = _
  rw [← sum_sdiff h.subset,lowSum]
  change (∑ e ∈ rest G Y r, g e) + _ = _
  rw [highSum,sumAt,bare,add_assoc]

set_option maxHeartbeats 1400000 in
theorem antimagic (G : SimpleGraph V) [DecidableRel G.Adj]
    (hb : G.IsBipartite) (hg : 15 ≤ G.minDegree) :
    ∃ f : Sym2 V → ℕ, Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
      Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e) := by
  cases isEmpty_or_nonempty V with
  | inl hem =>
    refine ⟨fun _ => 0,?_,fun x => isEmptyElim x⟩
    have he : G.edgeSet = ∅ := Set.eq_empty_of_forall_notMem (fun e => isEmptyElim e)
    have hc : G.edgeFinset = ∅ := by ext; simp [he]
    simp [he,hc]
  | inr hn =>
    obtain ⟨c,hc⟩ := has_colors hb
    obtain ⟨Y,b,r,h⟩ := get_plan hg hc
    obtain ⟨S,p,hs⟩ := h.split hg hc
    obtain ⟨q,I,J,hq,hi,hj,hsep,hl⟩ := prelabel h hg hs
    obtain ⟨K,hk,hf⟩ := finish_tips h hs.center hsep hl
    let f := writeLabels Y r q I J K
    have ho := h.labels hq hi hj hk
    refine ⟨f,?_,?_⟩
    · refine ⟨fun e he => mem_Icc.mp (ho.valid e (mem_edgeFinset.mpr he)),
        fun _ he _ he' ht => ho.inj (mem_edgeFinset.mpr he) (mem_edgeFinset.mpr he') ht,?_⟩
      intro n hn
      have he : n ∈ G.edgeFinset.image f := by rw [orders_image ho];exact mem_Icc.mpr hn
      obtain ⟨e,he,hf⟩ := mem_image.mp he
      exact ⟨e,mem_edgeFinset.mp he,hf⟩
    intro x y he
    exact hf ((h.invoice q I J K x).symm.trans (he.trans (h.invoice q I J K y)))

end

end
end Magic15

theorem Conjectures.AntimagicGraphs.BipartiteMinDegreeFifteen : (by
  let IsAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ f : (Sym2 V → ℕ),
        Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
        Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBipartite → 15 ≤ G.minDegree → IsAntimagic G) := by
  intro IsAntimagic V _ _ G _ hb hd
  exact Magic15.antimagic G hb hd
