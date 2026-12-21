import Conjectures.ArxivProblems.PointwiseLinear.LawTools

noncomputable section
open Filter
open scoped Classical
namespace Multi

open Finset


private lemma cr_fiber {I J : Type} [DecidableEq J] {A : Finset I} {D : Finset J}
    (hA : A.Nonempty) (u : I → J) (hu : ∀ i ∈ A, u i ∈ D) :
    ∃ S ⊆ A, S.Nonempty ∧ A.card ≤ D.card*S.card ∧ ∀ i ∈ S, ∀ j ∈ S, u i = u j := by
  have hd : D.Nonempty := by
    obtain ⟨i,hi⟩ := hA
    exact ⟨_,hu i hi⟩
  let F (j : J) := A.filter fun i => u i = j
  obtain ⟨j,_,hj⟩ := D.exists_max_image (fun j => (F j).card) hd
  have h : A.card ≤ D.card * (F j).card := by
    rw [card_eq_sum_card_fiberwise (show Set.MapsTo u (↑A) (↑D) from fun _ h => hu _ h)]
    exact (sum_le_sum hj).trans (by rw [sum_const,smul_eq_mul])
  have he : (F j).Nonempty := by
    apply card_pos.mp
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,mul_zero] at h
    exact (not_lt.mpr h) hA.card_pos
  exact ⟨F j,filter_subset _ _,he,h,fun _ h _ k =>
    (mem_filter.mp h).2.trans (mem_filter.mp k).2.symm⟩

private lemma cr_inj {p m L : ℕ} (hL : L < p) :
    Set.InjOn (fun x : ℕ => (x : ZMod p)) (↑(Ico m (m+L))) := by
  intro x hx y hy he
  change (x:ZMod p) = y at he
  obtain ⟨h₀,h₁⟩ := mem_Ico.mp hx
  obtain ⟨h₂,h₃⟩ := mem_Ico.mp hy
  have h : (↑(x-m) : ZMod p) = ↑(y-m) := by rw [Nat.cast_sub h₀,Nat.cast_sub h₂,he]
  have hh := ((ZMod.natCast_eq_natCast_iff ..).mp h).eq_of_lt_of_lt
    (by omega) (by omega)
  omega

private lemma cr_ext {p : ℕ} [Fact p.Prime] {L : ℕ} (hL : L < p)
    (m : ℕ) (v : ℕ → ℝ) (hv : ∀ x, |v x| ≤ 1) :
    ∃ V : ZMod p → ℝ, UnitFn V ∧ (∀ x ∈ Ico m (m+L), V x = v x) ∧
      ∀ y ∉ (Ico m (m+L)).image (fun x : ℕ => (x:ZMod p)), V y = 0 := by
  let V (y : ZMod p) := if (y-m).val < L then v (m+(y-m).val) else 0
  refine ⟨V,?_,?_,?_⟩
  · intro y
    unfold V
    split
    · apply hv
    · simp
  · intro x hx
    obtain ⟨h,h'⟩ := mem_Ico.mp hx
    have hv' : ((x:ZMod p) - m).val = x-m := by
      rw [← Nat.cast_sub h, ZMod.val_natCast_of_lt (by omega)]
    simp only [V,hv',ite_eq_left (by omega : x-m<L),Nat.add_sub_of_le h]
  · intro y hy
    unfold V
    apply ite_eq_right
    intro hr
    apply hy
    refine mem_image.mpr ⟨m+(y-m).val,?_,?_⟩
    · exact mem_Ico.mpr ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hr _⟩
    rw [Nat.cast_add,ZMod.natCast_zmod_val,add_sub_cancel]

private lemma cr_transfer {p : ℕ} [Fact p.Prime] {L m : ℕ} (hL : L < p)
    (F D : ZMod p → ℝ) (v : ℕ → ℝ)
    (he : ∀ x ∈ Ico m (m+L), F x = v x / 2)
    (h0 : ∀ y ∉ (Ico m (m+L)).image (fun x : ℕ => (x:ZMod p)), F y = 0) :
    2*p*(U p).expect (fun y => F y * D y) =
      ∑ x ∈ Ico m (m+L), v x * D x := by
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have h : (∑ y, F y * D y) = ∑ x ∈ Ico m (m+L), F x * D x := by
    rw [← sum_image (f := fun y => F y * D y) (cr_inj (m:=m) hL)]
    exact (sum_subset (subset_univ _) fun y _ hn => by rw [h0 y hn,zero_mul]).symm
  rw [U,Law.expect_uniform, card_univ,ZMod.card,h,← mul_assoc,mul_inv_cancel_right₀ hp,Finset.mul_sum]
  exact sum_congr rfl fun x hx => by rw [he x hx];ring

private lemma cr_shift (f : ℕ → ℝ) (hf : ∀ k, |f k| ≤ 1) (k N : ℕ) :
    (∑ t ∈ Icc 1 N, f t) - 2*k ≤ ∑ t ∈ Icc 1 N, f (t+k) := by
  have he : Icc 1 N = Ico 1 (N+1) := by ext; simp
  have h (g : ℕ → ℝ) : ∑ t ∈ Icc 1 N, g t = ∑ t ∈ range N, g (1+t) := by
    rw [he,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  rw [h,h]
  induction k with
  | zero => simp
  | succ k ih =>
    have H := (Finset.sum_range_succ (fun t => f (1+t+k)) N).symm.trans
      (Finset.sum_range_succ' (fun t => f (1+t+k)) N)
    simp only [Nat.add_zero, show ∀ t, 1 + (t+1) + k = 1+t+k.succ by intro t;omega] at H
    have h₁ := (abs_le.mp (hf (1+N+k))).1
    have h₂ := (abs_le.mp (hf (1+k))).2
    push_cast
    linarith only [H,ih,h₁,h₂]

private lemma cr_budget {N Q M d p : ℕ} {R τ : ℝ}
    (hN : Q ≤ N) (hd : d ≤ M) (hp : p ≤ 128*M*Q)
    (hR : 2 ≤ R) (hM : (M:ℝ) ≤ R) (hrt : 1 ≤ R*τ)
    (K : ℕ) (hb : Real.exp (-R) * (64*M*Q) ≤
      ((64*M*Q/(⌊τ*N/8⌋₊+1)+1)* (d*2)*K : ℕ)) :
    Real.exp (-(R^32)) * p ≤ (K:ℝ) := by
  let w := ⌊τ*N/8⌋₊+1
  let J := 64*M*Q/w
  have h0 : 0 < R := by linarith
  have ht : (N:ℝ) ≤ R * (8*w) := by
    have hu : τ*N/8 < (w:ℝ) := by unfold w; push_cast; exact Nat.lt_floor_add_one _
    have v := mul_le_mul_of_nonneg_right hrt (Nat.cast_nonneg N)
    nlinarith only [v,mul_le_mul_of_nonneg_left hu.le h0.le]
  have hJ : (J:ℝ) ≤ 512 * R^2 := by
    have hw : (0:ℝ) < w := by unfold w; positivity
    apply le_of_mul_le_mul_right _ hw
    calc
      _ ≤ 64*(M:ℝ)*Q := by exact_mod_cast Nat.div_mul_le_self (64*M*Q) w
      _ ≤ 64*R*(R*(8*w)) := by
        have hq : (Q:ℝ) ≤ N := by exact_mod_cast hN
        gcongr
        exact hq.trans ht
      _ = _ := by ring
  have hb' : Real.exp (-R) * (64*M*Q) ≤ 2048*R^3*K := by
    refine hb.trans ?_
    change (((J+1)*(d*2)*K : ℕ) : ℝ) ≤ _
    push_cast
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    have hd' : (d:ℝ) ≤ R := (Nat.cast_le.mpr hd).trans hM
    calc
      _ ≤ (1024*R^2)*(R*2) := by
        have hl : (J:ℝ) + 1 ≤ 1024*R^2 := by nlinarith only [hJ,hR]
        gcongr
      _ = _ := by ring
  have hs : (4096:ℝ)*R^3 ≤ Real.exp (R^32 - R) := by
    apply le_trans _ (Real.add_one_le_exp _)
    have hx : (2:ℝ)^29 ≤ R^29 := pow_le_pow_left₀ (by norm_num) hR _
    have hl := mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ R^3)
    rw [← pow_add,show (29:ℕ)+3=32 by decide] at hl
    have hv : R ≤ R^3 := le_self_pow₀ (by linarith) (by decide)
    linarith only [hv,hl,hR]
  have hmain : Real.exp (-R)*p ≤ Real.exp (R^32-R)*K := by
    calc
      _ ≤ Real.exp (-R)*(128*M*Q) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hp) (Real.exp_pos _).le
      _ ≤ 4096*R^3*K := by linarith only [hb']
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_left _ (Real.exp_pos (R^32-R))
  rw [← mul_assoc,← Real.exp_add,show R^32-R + -(R^32) = -R by ring]
  exact hmain

private lemma cr_lag {x m d w base : ℕ} (hxm : x ≤ m) (hb : base ≤ x)
    (hd : 0 < d) (hw : 0 < w) (hm : x % d = m % d)
    (eq : (x-base)/w = (m-base)/w) :
    ∃ k : ℕ, m = x+d*k ∧ k < w := by
  obtain ⟨k,hk⟩ := Nat.ModEq.dvd' (a:=x) (b:=m) (n:=d) hm
  have l := Nat.div_mul_le_self (x-base) w
  have r := Nat.lt_div_mul_add (a := m-base) hw
  rw [← eq] at r
  have := Nat.le_mul_of_pos_left k hd
  exact ⟨k,by omega, by omega⟩

private lemma cr_idxs {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ∃ e : Fin (n-1) → Fin n, (∀ j, e j ≠ i) ∧
      ∀ f : Fin n → ℝ, (∏ j, f j) = f i * ∏ j, f (e j) := by
  cases n with
  | zero => omega
  | succ n => exact ⟨i.succAbove,fun j => Fin.succAbove_ne _ _,fun f => Fin.prod_univ_succAbove f i⟩

private lemma cr_select {M Q N base p : ℕ} {R τ : ℝ}
    (hQ : 0 < Q) (hN : Q ≤ N) (a : ℤ) (ha : a ≠ 0) (hd' : a.natAbs ≤ M)
    (hp : p ≤ 128*M*Q) (hR : 2 ≤ R) (hM : (M:ℝ) ≤ R) (hrt : 1 ≤ R*τ)
    (v : ℕ → ℝ)
    (hb : Real.exp (-R) * ((Ico base (base+64*M*Q)).card : ℝ) ≤
      (((Ico base (base+64*M*Q)).filter fun x =>
        base+3*M*Q ≤ x ∧ x < base+61*M*Q ∧ τ < |v x|).card : ℝ)) :
    ∃ S : Finset ℕ, S ⊆ Ico base (base+64*M*Q) ∧ S.Nonempty ∧
      Real.exp (-(R^32))*p ≤ (S.card:ℝ) ∧
      ∃ m : ℕ, ∃ σ : ℝ, |σ| = 1 ∧ ∀ x ∈ S, base+3*M*Q ≤ x ∧ x < base+61*M*Q ∧
        τ ≤ σ*v x ∧ ∃ k : ℕ, (m:ℤ) = x+a*k ∧ (k:ℝ) ≤ τ*N/8 := by
  let d := a.natAbs
  have hd : 0 < d := Int.natAbs_pos.mpr ha
  have hmp : 0 < M := hd.trans_le hd'
  let w := ⌊τ*N/8⌋₊+1
  let E := Ico base (base+64*M*Q)
  let A := E.filter fun x => base+3*M*Q ≤ x ∧ x < base+61*M*Q ∧ τ < |v x|
  let D := range (64*M*Q/w+1) ×ˢ (range d ×ˢ (univ : Finset Bool))
  let u (x : ℕ) := ((x-base)/w,x % d,decide (0 ≤ v x))
  have hw : 0 < w := Nat.succ_pos _
  have hE : E.card = 64*M*Q := by simp [E]
  have hu (x : ℕ) (hx : x ∈ A) : u x ∈ D := by
    have h := (mem_Ico.mp (mem_filter.mp hx).1).2
    have l : (x-base)/w ≤ 64*M*Q/w := Nat.div_le_div_right (by omega)
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le l), mem_product.mpr
      ⟨mem_range.mpr (Nat.mod_lt x hd),mem_univ _⟩⟩
  have hba : Real.exp (-R)*(64*M*Q) ≤ (A.card:ℝ) := by
    change Real.exp (-R)*(E.card : ℝ) ≤ (A.card:ℝ) at hb
    simpa only [hE,Nat.cast_mul,Nat.cast_ofNat] using hb
  have hA : A.Nonempty := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
    (lt_of_lt_of_le (by positivity) hba))
  obtain ⟨S,hS,hne,hsize,hs⟩ := cr_fiber hA u hu
  have hn : Real.exp (-(R^32))*p ≤ (S.card:ℝ) := by
    apply cr_budget hN hd' hp hR hM hrt S.card
    have he : D.card = (64*M*Q/w+1)*(d*2) := by simp [D]
    rw [he] at hsize
    exact hba.trans (Nat.cast_le.mpr hsize)
  let m := if 0 < a then S.max' hne else S.min' hne
  have hm : m ∈ S := by unfold m;split; exact max'_mem _ _;exact min'_mem _ _
  refine ⟨S,hS.trans (filter_subset _ _),hne,hn,m,
    if 0 ≤ v m then 1 else -1,by split <;> simp,?_⟩
  intro x hx
  obtain ⟨hex,h₁,h₂,h₃⟩ := mem_filter.mp (hS hx)
  have hmx := hs x hx m hm
  have hsign : 0 ≤ v x ↔ 0 ≤ v m := by
    have h := congrArg (fun z => z.2.2) hmx
    simpa [u] using h
  refine ⟨h₁,h₂,?_,?_⟩
  · split
    next h =>
      rw [one_mul,← abs_of_nonneg (hsign.mpr h)]; exact h₃.le
    next h =>
      rw [neg_one_mul,← abs_of_neg (lt_of_not_ge (mt hsign.mp h))]
      exact h₃.le
  · have hmod : x % d = m % d := congrArg (fun z : ℕ × ℕ × Bool => z.2.1) hmx
    have eq : (x-base)/w = (m-base)/w := congrArg Prod.fst hmx
    have step : ∃ k : ℕ, (m:ℤ) = x+a*k ∧ k < w := by
      by_cases h : 0 < a
      · have hxm : x ≤ m := by simp only [m,ite_eq_left h]; exact le_max' _ x hx
        obtain ⟨k,hk,hsz⟩ := cr_lag hxm (mem_Ico.mp hex).1 hd hw hmod eq
        have hh : (d:ℤ) = a := by unfold d;omega
        exact ⟨k,by rw [hk,Nat.cast_add,Nat.cast_mul,hh],hsz⟩
      · have hxm : m ≤ x := by simp only [m,ite_eq_right h]; exact min'_le _ x hx
        have hb' := (mem_Ico.mp (mem_filter.mp (hS hm)).1).1
        obtain ⟨k,hk,hsz⟩ := cr_lag hxm hb' hd hw hmod.symm eq.symm
        have hh : (d:ℤ) = -a := by unfold d;omega
        refine ⟨k,?_,hsz⟩
        rw [hk,Nat.cast_add,Nat.cast_mul,hh]
        ring
    obtain ⟨k,hk,hsz⟩ := step
    have hk' : k ≤ ⌊τ*N/8⌋₊ := Nat.le_of_lt_succ hsz
    have ht : 0 ≤ τ := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ R*τ) (by linarith : 0 < R)
    exact ⟨k,hk,(Nat.cast_le.mpr hk').trans (Nat.floor_le (by positivity))⟩

variable {p r : ℕ} [Fact p.Prime]

private def cr_mask (G : Fin r → ZMod p → ℝ) (c : ZMod p) (d : Fin r → ZMod p)
    (l : Fin r) (m N : ℕ) (σ : ℝ) (j : Fin r) (z : ZMod p) : ℝ :=
  (if j = l then
    if d j/c*z ∈ (Icc 1 N).image (fun s : ℕ => (m:ZMod p) + d j*s)
    then σ else 0
  else 1) * G j (d j/c*z)

private lemma cr_mask_unit {G : Fin r → ZMod p → ℝ} (hg : ∀ j, UnitFn (G j))
    (c : ZMod p) (d : Fin r → ZMod p) (l : Fin r) (m N : ℕ) {σ : ℝ} (hσ : |σ| = 1) :
    ∀ j, UnitFn (cr_mask G c d l m N σ j) := by
  intro j z
  unfold cr_mask
  rw [abs_mul]
  split
  · split
    · rw [hσ,one_mul]; apply hg
    · simp
  · rw [abs_one,one_mul];apply hg

private def cr_seq (F : ZMod p → ℝ) (G : Fin r → ZMod p → ℝ) (x c : ZMod p)
    (d : Fin r → ZMod p) (σ : ℝ) (n : ℕ) :=
  σ * F (x + c*n) * ∏ j, G j (x + d j*n)

private lemma cr_seq_unit {F : ZMod p → ℝ} {G : Fin r → ZMod p → ℝ}
    (hf : UnitFn F) (hg : ∀ j, UnitFn (G j))
    (x c : ZMod p) (d : Fin r → ZMod p) {σ : ℝ} (hσ : |σ| = 1) :
    UnitFn (cr_seq F G x c d σ) := by
  intro n
  simp only [cr_seq,abs_mul,hσ,one_mul,Finset.abs_prod]
  apply le_trans (mul_le_mul_of_nonneg_right (hf _) (Finset.prod_nonneg fun _ _ => abs_nonneg _))
  rw [one_mul]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => hg j _)

private lemma cr_align (F : ZMod p → ℝ) (G : Fin r → ZMod p → ℝ)
    (c x : ZMod p) (d : Fin r → ZMod p) (l : Fin r)
    (hc : c ≠ 0) (hd : ∀ j, d j ≠ 0)
    {N m k : ℕ} (hN : N < p) (hm : (m : ZMod p) = x+d l*k) (σ : ℝ) :
    (∑ y : ZMod p, F y * ∏ j, cr_mask G c d l m N σ j (y+(c/d j-1)*x)) =
      ∑ n ∈ Icc 1 N, cr_seq F G x c d σ (n+k) := by
  let B := Icc 1 N
  let Y (n : ℕ) := x+c*(↑(n+k) : ZMod p)
  let Z (j : Fin r) (y : ZMod p) := d j/c*(y+(c/d j-1)*x)
  have eqd (j : Fin r) (n : ℕ) : Z j (Y n) = x+d j*(↑(n+k):ZMod p) := by
    unfold Y Z
    have hdj := hd j
    field_simp
    ring
  have eq (n : ℕ) : Z l (Y n) = m+d l*(n:ZMod p) := by
    rw [eqd,hm,Nat.cast_add];ring
  have hy : Set.InjOn Y (↑B) := by
    intro n hn t ht h
    have en := mem_Icc.mp hn
    have et := mem_Icc.mp ht
    have h₁ := congrArg (Z l) h
    rw [eq,eq] at h₁
    have h₂ := mul_left_cancel₀ (hd l) (add_left_cancel h₁)
    exact ((ZMod.natCast_eq_natCast_iff ..).mp h₂).eq_of_lt_of_lt
      (en.2.trans_lt hN) (et.2.trans_lt hN)
  let V (y : ZMod p) := F y * ∏ j, cr_mask G c d l m N σ j (y+(c/d j-1)*x)
  have hz : ∀ y ∈ (univ : Finset (ZMod p)), y ∉ B.image Y → V y = 0 := by
    intro y _ hn
    have h : Z l y ∉ B.image (fun t : ℕ => (m:ZMod p)+d l*t) := by
      intro hmem
      obtain ⟨t,ht,ht'⟩ := mem_image.mp hmem
      have hy' : Z l (Y t) = Z l y := (eq t).trans ht'
      have hin : Y t = y := add_right_cancel (mul_left_cancel₀ (div_ne_zero (hd l) hc) hy')
      exact hn (mem_image.mpr ⟨t,ht,hin⟩)
    unfold V
    apply mul_eq_zero_of_right
    apply prod_eq_zero (mem_univ l)
    unfold cr_mask
    rw [ite_eq_left (rfl : l = l),ite_eq_right h,zero_mul]
  change ∑ y, V y = _
  rw [← sum_subset (subset_univ (B.image Y)) hz,sum_image hy]
  refine sum_congr rfl fun n hn => ?_
  have hmem : Z l (Y n) ∈ B.image (fun t : ℕ => (m:ZMod p)+d l*t) :=
    mem_image.mpr ⟨n,hn,(eq n).symm⟩
  have hh (j : Fin r) :
      cr_mask G c d l m N σ j (Y n+(c/d j-1)*x) =
        (if j = l then σ else 1) * G j (x+d j*(↑(n+k):ZMod p)) := by
    unfold cr_mask
    rw [← eqd]
    by_cases h : j = l
    · subst j
      rw [ite_eq_left rfl,ite_eq_left hmem,ite_eq_left rfl]
    · rw [ite_eq_right h,ite_eq_right h]
  unfold V
  simp only [hh,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true]
  unfold cr_seq Y
  ring

private lemma cr_positive (N k M : ℕ) (hM : 1 ≤ M)
    (t : ℕ → ℝ) (ht : UnitFn t) {τ : ℝ} (hτ : 0 ≤ τ)
    (hb : τ*N/2 ≤ ∑ i ∈ Icc 1 N, t i)
    (hk : (k:ℝ) ≤ τ*N/8) (hp : p ≤ 128*M*N) :
    τ/(4096*M) ≤ (p:ℝ)⁻¹ * ∑ i ∈ Icc 1 N, t (i+k) := by
  have hp' : (0:ℝ)<p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have hm : (0:ℝ)<M := by exact_mod_cast hM
  have hl := cr_shift t ht k N
  have hu : (p:ℝ) ≤ 128*M*N := by exact_mod_cast hp
  rw [inv_mul_eq_div,div_le_div_iff₀ (by positivity) hp']
  have hs : τ*N/4 ≤ ∑ i ∈ Icc 1 N, t (i+k) := by linarith only [hb,hk,hl]
  nlinarith only [mul_le_mul_of_nonneg_left hu hτ,
    mul_le_mul_of_nonneg_left hs hm.le, show 0 ≤ τ*(M:ℝ)*N by positivity]

private lemma cr_nonzero {a : ℤ} (ha : a ≠ 0) (hle : a.natAbs < p) :
    (a : ZMod p) ≠ 0 := by
  rw [Ne,CharP.intCast_eq_zero_iff (ZMod p) p,Int.natCast_dvd]
  exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr ha) hle

private lemma cr_ne {i l : ℤ} (h : i ≠ l) (hi : i.natAbs + l.natAbs < p) :
    (i : ZMod p) ≠ l := by
  have h₁ : (i-l).natAbs < p := by omega
  simpa only [Int.cast_sub,Ne,sub_eq_zero] using cr_nonzero (p:=p) (sub_ne_zero.mpr h) h₁

private lemma cr_on {M Q base x n : ℕ}
    (hx : base+3*M*Q ≤ x) (hx' : x < base+61*M*Q) (hn : n < 2*Q)
    (a : ℤ) (ha : a.natAbs ≤ M) (v : ℤ → ℝ) (F : ZMod p → ℝ)
    (hF : ∀ y ∈ Ico base (base+64*M*Q), F y = v y) :
    F ((x:ZMod p) + (a:ZMod p) * n) = v (x+a*n) := by
  let z : ℤ := x + a*n
  have hm : (a*(n:ℤ)).natAbs ≤ 2*M*Q := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    calc
      _ ≤ M*(2*Q) := Nat.mul_le_mul ha hn.le
      _ = _ := by ring
  have hu : 3*M*Q = 3*(M*Q) := by ring
  have hv : 61*M*Q = 61*(M*Q) := by ring
  have hw : 2*M*Q = 2*(M*Q) := by ring
  have hk : 64*M*Q = 64*(M*Q) := by ring
  have he : z.toNat ∈ Ico base (base+64*M*Q) := by
    apply mem_Ico.mpr;unfold z;omega
  have hc : (z.toNat:ℤ) = z := by unfold z; omega
  have eq : (z.toNat : ZMod p) = x+(a:ZMod p)*n := by
    have h := congrArg (fun y : ℤ => (y:ZMod p)) hc
    simpa only [z,Int.cast_natCast,Int.cast_add,Int.cast_mul] using h
  rw [← eq,hF z.toNat he,hc]

private lemma cr_nat (P : Profile) {Q base N x : ℕ} (hN : 0 < N)
    (hn : N < 2*Q) (hx : base+3*P.M*Q ≤ x) (hx' : x < base+61*P.M*Q)
    (i : Fin P.k) (e : Fin (P.k-1) → Fin P.k) (f : Tuple P)
    (hprod : ∀ g : Fin P.k → ℝ, (∏ j, g j) = g i * ∏ j, g (e j))
    (F : ZMod p → ℝ) (G : Fin (P.k-1) → ZMod p → ℝ)
    (hF : ∀ y ∈ Ico base (base+64*P.M*Q), F y = f i y / 2)
    (hG : ∀ j, ∀ y ∈ Ico base (base+64*P.M*Q), G j y = f (e j) y)
    {τ σ : ℝ} (ht : τ ≤ σ * avg P f x N) :
    τ*N/2 ≤ ∑ n ∈ Icc 1 N,
      cr_seq F G x (P.a i) (fun j => P.a (e j)) σ n := by
  have h0 : (0:ℝ) < N := by exact_mod_cast hN
  have hb : ∀ n ∈ Icc 1 N, cr_seq F G x (P.a i) (fun j => P.a (e j)) σ n =
      σ/2 * ∏ j, f j (x + P.a j * (n:ℤ)) := by
    intro n hm
    have hs := (mem_Icc.mp hm).2.trans_lt hn
    have hf := cr_on hx hx' hs (P.a i) (P.le i) (fun z => f i z / 2) F hF
    have hg (j : Fin (P.k-1)) :=
      cr_on hx hx' hs (P.a (e j)) (P.le _) (f (e j)) (G j) (hG j)
    unfold cr_seq
    rw [hprod (fun j => f j (x + P.a j * (n:ℤ))),hf,
      prod_congr (s₁:=univ) rfl (fun j _ => hg j)]
    ring
  rw [sum_congr rfl hb, ← mul_sum]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  have h := mul_le_mul_of_nonneg_right ht h0.le
  unfold avg at h
  refine h.trans (le_of_eq ?_)
  field_simp

theorem crop (P : Profile) {R τ : ℝ}
    (hR : 2 ≤ R) (hM : (P.M:ℝ) ≤ R) (hrt : 1 ≤ R * τ) (ht : τ ≤ 1)
    (j base N : ℕ) (hN : 2^j ≤ N) (hN' : N < 2^(j+1))
    (f : Tuple P) (i : Fin P.k) (hi : ∀ x, |f i x| ≤ 2)
    (hk : ∀ k, k ≠ i → ∀ x, |f k x| ≤ 1)
    (hbad : Real.exp (-R) * (Finset.Ico base (base+64*P.M*2^j)).card ≤
      (((Finset.Ico base (base+64*P.M*2^j)).filter fun x =>
        base+3*P.M*2^j ≤ x ∧ x < base+61*P.M*2^j ∧ τ < |avg P f x N|).card : ℝ)) :
    ∃ (p : ℕ) (hp : Fact p.Prime),
      letI := hp
      ∃ (A : Finset (ZMod p)) (a : Fin (P.k-1) → ZMod p)
        (F : ZMod p → ℝ) (G : Fin (P.k-1) → ZMod p → ℝ),
        A.Nonempty ∧ Real.exp (-(R^32)) * p ≤ (A.card : ℝ) ∧
        ((Finset.Ico base (base+64*P.M*2^j)).card : ℝ) ≤ 2*p ∧
        (∀ j, a j ≠ 0) ∧ UnitFn F ∧ (∀ j, UnitFn (G j)) ∧
        (∀ u ∈ A, τ/(4096*P.M) ≤ (U p).expect (fun y =>
          F y * ∏ j, G j (y+a j*u))) ∧
        (∀ D : ZMod p → ℝ, 2*p * (U p).expect (fun y => F y * D y) =
          ∑ x ∈ Finset.Ico base (base+64*P.M*2^j), f i x * D x) := by
  have _ := ht
  let Q := 2^j
  let L := 64*P.M*Q
  have hk₀ := P.hk
  have hm₀ := P.hM
  have hQ : 0 < Q := by unfold Q; positivity
  have hN₂ : N < 2*Q := by simpa only [Q,pow_succ',mul_comm] using hN'
  have hN₀ : 0 < N := hQ.trans_le hN
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul L (by unfold L;positivity)
  have : Fact p.Prime := ⟨hp⟩
  have hpq : p ≤ 128*P.M*Q := by unfold L at hu; nlinarith only [hu]
  have hmp : 2*P.M < p := by
    unfold L at hl
    nlinarith only [hl,Nat.le_mul_of_pos_right P.M hQ]
  have hnp : N < p := by
    unfold L at hl
    nlinarith only [hl,Nat.le_mul_of_pos_left Q hm₀,hN₂]
  obtain ⟨e,he,hprod⟩ := cr_idxs P.hk i
  let l : Fin (P.k-1) := ⟨0,by omega⟩
  let c : ZMod p := P.a i
  let d (j : Fin (P.k-1)) : ZMod p := P.a (e j)
  let a (j : Fin (P.k-1)) := c/d j-1
  have cn (j : Fin P.k) : (P.a j:ZMod p) ≠ 0 :=
    cr_nonzero (P.nz j) ((P.le j).trans_lt (by omega))
  have hc : c ≠ 0 := cn i
  have hd (s) : d s ≠ 0 := cn (e s)
  have ha (s) : a s ≠ 0 := by
    have hne : P.a i ≠ P.a (e s) := fun h => he s (P.inj h).symm
    have neq : c ≠ d s := cr_ne hne (by have := P.le i;have := P.le (e s);omega)
    exact sub_ne_zero.mpr fun h => neq (by simpa using (div_eq_iff (hd s)).mp h)
  obtain ⟨F,hf,hF,h0⟩ := cr_ext hl base (fun y => f i y / 2)
    (fun y => by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith [hi y])
  choose G hg hG _ using (fun s => cr_ext hl base (fun y => f (e s) y)
    (fun y => hk (e s) (he s) y))
  obtain ⟨S,hs,hs',hsize,m,σ,hσ,hS⟩ := cr_select hQ hN
    (P.a (e l)) (P.nz _) (P.le _) hpq hR hM hrt (fun x : ℕ => avg P f x N) hbad
  let Z (x : ℕ) := (x:ZMod p)
  have hz : Set.InjOn Z (↑S) := (cr_inj hl).mono (show (S:Set ℕ) ⊆ ↑(Ico base (base+L)) from hs)
  refine ⟨p,‹Fact p.Prime›,S.image Z,a,F,cr_mask G c d l m N σ,
    hs'.image _,by rwa [card_image_of_injOn hz],?_,ha,hf,cr_mask_unit hg c d l m N hσ,
    ?_,fun D => cr_transfer hl F D (fun y => f i y) hF h0⟩
  · rw [Nat.card_Ico,Nat.add_sub_cancel_left]
    have hb : 64*P.M*2^j ≤ p := hl.le
    exact (Nat.cast_le.mpr hb).trans (by linarith [(Nat.cast_nonneg (α:=ℝ) p)])
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨hxi,hxi',hτ,t,htm,hts⟩ := hS x hx
    have hm : (m:ZMod p) = x+d l*t := by
      have h := congrArg (fun z : ℤ => (z:ZMod p)) htm
      simpa only [Int.cast_natCast,Int.cast_add,Int.cast_mul,d] using h
    rw [U,Law.expect_uniform,card_univ,ZMod.card,cr_align F G c x d l hc hd hnp hm]
    have ht0 : 0 ≤ τ := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ R*τ) (by linarith : 0 < R)
    exact cr_positive N t P.M P.hM _ (cr_seq_unit hf hg x c d hσ) ht0
      (cr_nat P hN₀ hN₂ hxi hxi' i e f hprod F G hF hG hτ)
      hts (hpq.trans (Nat.mul_le_mul_left _ hN))

end Multi
