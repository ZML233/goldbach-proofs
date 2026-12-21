import Conjectures.ArxivProblems.PointwiseThree.Common
import Conjectures.ArxivProblems.PointwiseThree.Spectrum

noncomputable section
open Filter
open scoped Classical
namespace Triple

namespace Detect
variable {p : ℕ} [Fact p.Prime]

def U (p : ℕ) [Fact p.Prime] : Law (ZMod p) :=
  Law.uniform Finset.univ Finset.univ_nonempty

def UnitFn {α : Type} (f : α → ℝ) : Prop := ∀ x, |f x| ≤ 1

def Smooth (K : Box p) (f : ZMod p → ℝ) (ε : ℝ) : Prop :=
  ∀ v : ZMod p, K.near v → (U p).expect (fun x => |f (x+v) - f x|) ≤ ε

structure Dual (p : ℕ) [Fact p.Prime] (R : ℝ) where
  V : Box p
  T : Box p
  P : Box p
  hV : V.cost R
  hT : T.cost R
  hP : P.cost R
  b₁ : ZMod p → ZMod p → ZMod p → ℝ
  b₂ : ZMod p → ZMod p → ZMod p → ℝ
  b₃ : ZMod p → ZMod p → ZMod p → ℝ
  u₁ : ∀ x v w, |b₁ x v w| ≤ 1
  u₂ : ∀ x v w, |b₂ x v w| ≤ 1
  u₃ : ∀ x v w, |b₃ x v w| ≤ 1

def Dual.eval {R : ℝ} (D : Dual p R) (x : ZMod p) : ℝ :=
  D.V.ν.expect fun v => D.T.ν.expect fun t => D.P.ν.expect fun s =>
    D.b₁ (x+v) t s * D.b₂ (x+t) v s * D.b₃ (x+s) v t

def diffLaw {G : Type} [AddCommGroup G] (P : Law G) : Law G :=
  (P.prod P).map (fun a => a.1-a.2)

def twin (f : ZMod p → ℝ) (w x : ZMod p) : ℝ := f x * f (x+w)

def block (f : ZMod p → ℝ) (e : ZMod p → ZMod p → ℝ)
    (w u u' r s : ZMod p) : ℝ :=
  (U p).expect fun x => twin f w x * twin f w (x+r+s) *
    (e u x * e u (x+r) * e u' (x+r) * e u' (x+r+s))

def doubled (f : ZMod p → ℝ) (e : ZMod p → ZMod p → ℝ)
    (K : ZMod p → Box p) (B V : Box p) (c : ZMod p) : ℝ :=
  V.ν.expect fun v => B.ν.expect fun u => B.ν.expect fun u' =>
    (diffLaw (K (u+(v-c))).ν).expect fun r =>
      (diffLaw (K (u'+(v-c))).ν).expect fun s => block f e (v-c) u u' r s

def paired (f : ZMod p → ℝ) (e : ZMod p → ZMod p → ℝ)
    (B V : Box p) (c : ZMod p) : ℝ :=
  V.ν.expect fun v => B.ν.expect fun u => (U p).expect fun x =>
    twin f (v-c) x * e u x * e (u+(v-c)) (x+(v-c))

end Detect

namespace Detect
variable {p : ℕ} [Fact p.Prime]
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

private lemma cr_budget {N Q d p : ℕ} {R τ : ℝ}
    (hQ : 0 < Q) (hN : Q ≤ N) (hd : d ≤ 3) (hp : p ≤ 128*Q)
    (hR : 2 ≤ R) (hrt : 1 ≤ R*τ)
    (K : ℕ) (hb : Real.exp (-R) * (64*Q) ≤
      ((64*Q/(⌊τ*N/8⌋₊+1)+1)* (d*2)*K : ℕ)) :
    Real.exp (-(R^32)) * p ≤ (K:ℝ) := by
  let w := ⌊τ*N/8⌋₊+1
  let M := 64*Q/w
  have h0 : 0 < R := by linarith
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  have ht : (N:ℝ) ≤ R * (8*w) := by
    have hu : τ*N/8 < (w:ℝ) := by unfold w; push_cast; exact Nat.lt_floor_add_one _
    have v := mul_le_mul_of_nonneg_right hrt (Nat.cast_nonneg N)
    nlinarith only [v,mul_le_mul_of_nonneg_left hu.le h0.le]
  have hM : (M:ℝ) ≤ 512 * R := by
    have hw : (0:ℝ) < w := by unfold w; positivity
    apply le_of_mul_le_mul_right _ hw
    have v : (M:ℝ)*w ≤ 64*Q := by exact_mod_cast Nat.div_mul_le_self (64*Q) w
    have hq' : (Q:ℝ) ≤ N := by exact_mod_cast hN
    linarith only [v,hq',ht]
  have hb' : Real.exp (-R) * (64*Q) ≤ 4096*R*K := by
    refine hb.trans ?_
    change (((M+1)*(d*2)*K : ℕ) : ℝ) ≤ _
    push_cast
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    have hd' : (d:ℝ) ≤ 3 := by exact_mod_cast hd
    have hm := mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ (M:ℝ)+1)
    nlinarith only [hM,hm,hR]
  have hs : (8192:ℝ)*R ≤ Real.exp (R^32 - R) := by
    apply le_trans _ (Real.add_one_le_exp _)
    have hx : (2:ℝ)^31 ≤ R^31 := pow_le_pow_left₀ (by norm_num) hR _
    have hl := mul_le_mul_of_nonneg_right hx h0.le
    rw [← pow_succ] at hl
    change (2:ℝ)^31 * R ≤ R^32 at hl
    linarith
  have hmain : Real.exp (-R)*p ≤ Real.exp (R^32-R)*K := by
    calc
      _ ≤ Real.exp (-R)*(128*Q) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hp) (Real.exp_pos _).le
      _ ≤ 8192*R*K := by linarith only [hb']
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_left _ (Real.exp_pos (R^32-R))
  rw [← mul_assoc,← Real.exp_add,show R^32-R + -(R^32) = -R by ring]
  exact hmain

private lemma cr_select {Q N base d p : ℕ} {R τ : ℝ}
    (hQ : 0 < Q) (hN : Q ≤ N) (hd : 0 < d) (hd' : d ≤ 3) (hp : p ≤ 128*Q)
    (hR : 2 ≤ R) (hrt : 1 ≤ R*τ)
    (v : ℕ → ℝ)
    (hb : Real.exp (-R) * ((Ico base (base+64*Q)).card : ℝ) ≤
      (((Ico base (base+64*Q)).filter fun x => x < base+58*Q ∧ τ < |v x|).card : ℝ)) :
    ∃ S : Finset ℕ, S ⊆ Ico base (base+64*Q) ∧ S.Nonempty ∧
      Real.exp (-(R^32))*p ≤ (S.card:ℝ) ∧
      ∃ m : ℕ, ∃ σ : ℝ, |σ| = 1 ∧ ∀ x ∈ S, x < base+58*Q ∧ τ ≤ σ*v x ∧
        ∃ k : ℕ, m = x+d*k ∧ (k:ℝ) ≤ τ*N/8 := by
  let w := ⌊τ*N/8⌋₊+1
  let E := Ico base (base+64*Q)
  let A := E.filter fun x => x < base+58*Q ∧ τ < |v x|
  let D := range (64*Q/w+1) ×ˢ (range d ×ˢ (univ : Finset Bool))
  let u (x : ℕ) := ((x-base)/w,x % d,decide (0 ≤ v x))
  have hw : 0 < w := Nat.succ_pos _
  have hE : E.card = 64*Q := by simp [E]
  have hu (x : ℕ) (hx : x ∈ A) : u x ∈ D := by
    have h := (mem_Ico.mp (mem_filter.mp hx).1).2
    have l : (x-base)/w ≤ 64*Q/w := Nat.div_le_div_right (by omega)
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le l), mem_product.mpr
      ⟨mem_range.mpr (Nat.mod_lt x hd),mem_univ _⟩⟩
  have hba : Real.exp (-R)*(64*Q) ≤ (A.card:ℝ) := by
    change Real.exp (-R)*(E.card : ℝ) ≤ (A.card:ℝ) at hb
    simpa only [hE,Nat.cast_mul,Nat.cast_ofNat] using hb
  have hA : A.Nonempty := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
    (lt_of_lt_of_le (by positivity) hba))
  obtain ⟨S,hS,hne,hsize,hs⟩ := cr_fiber hA u hu
  have hn : Real.exp (-(R^32))*p ≤ (S.card:ℝ) := by
    apply cr_budget hQ hN hd' hp hR hrt S.card
    have he : D.card = (64*Q/w+1)*(d*2) := by simp [D]
    rw [he] at hsize
    exact hba.trans (Nat.cast_le.mpr hsize)
  let m := S.max' hne
  have hm : m ∈ S := max'_mem _ _
  refine ⟨S,hS.trans (filter_subset _ _),hne,hn,m,
    if 0 ≤ v m then 1 else -1,by split <;> simp,?_⟩
  intro x hx
  obtain ⟨hex,h₁,h₂⟩ := mem_filter.mp (hS hx)
  have hmx := hs x hx m hm
  have hsign : 0 ≤ v x ↔ 0 ≤ v m := by
    have h := congrArg (fun z => z.2.2) hmx
    simpa [u] using h
  refine ⟨h₁,?_,?_⟩
  · split
    next h =>
      rw [one_mul,← abs_of_nonneg (hsign.mpr h)]; exact h₂.le
    next h =>
      rw [neg_one_mul,← abs_of_neg (lt_of_not_ge (mt hsign.mp h))]
      exact h₂.le
  · have hxm : x ≤ m := le_max' _ x hx
    have hmod : x ≡ m [MOD d] := by
      change x % d = m % d
      exact congrArg (fun z : ℕ × ℕ × Bool => z.2.1) hmx
    obtain ⟨k,hk⟩ := hmod.dvd'
    refine ⟨k, by omega, ?_⟩
    have eq : (x-base)/w = (m-base)/w := congrArg Prod.fst hmx
    have l := Nat.div_mul_le_self (x-base) w
    have r := Nat.lt_div_mul_add (a := m-base) hw
    rw [← eq] at r
    have l0 := (mem_Ico.mp hex).1
    have hkm : k < w := by have := Nat.le_mul_of_pos_left k hd;omega
    have hk' : k ≤ ⌊τ*N/8⌋₊ := Nat.le_of_lt_succ hkm
    have ht : 0 ≤ τ := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ R*τ) (by linarith : 0 < R)
    exact (Nat.cast_le.mpr hk').trans (Nat.floor_le (by positivity))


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

private def cr_mask (g : ZMod p → ℝ) (c d : ZMod p) (m N : ℕ) (σ : ℝ) (y : ZMod p) : ℝ :=
  if d/c*y ∈ (Icc 1 N).image (fun r : ℕ => (m:ZMod p) + d*r)
  then σ * g (d/c*y) else 0

private lemma cr_mask_unit {g : ZMod p → ℝ} (hg : UnitFn g) (c d : ZMod p)
    (m N : ℕ) {σ : ℝ} (hσ : |σ| = 1) : UnitFn (cr_mask g c d m N σ) := by
  intro x
  unfold cr_mask
  split
  · rw [abs_mul,hσ,one_mul];apply hg
  · simp

private def cr_seq (F G H : ZMod p → ℝ) (x c d e : ZMod p) (σ : ℝ) (n : ℕ) :=
  F (x + c*n) * (σ * G (x + d*n)) * H (x + e*n)

private lemma cr_seq_unit {F G H : ZMod p → ℝ}
    (hf : UnitFn F) (hg : UnitFn G) (hh : UnitFn H)
    (x c d e : ZMod p) {σ : ℝ} (hσ : |σ| = 1) :
    UnitFn (cr_seq F G H x c d e σ) := by
  intro n
  simp only [cr_seq,abs_mul,hσ,one_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (hh _) (by positivity))
  rw [mul_one]
  exact (mul_le_mul_of_nonneg_left (hg _) (abs_nonneg _)).trans (by rw [mul_one];apply hf)

private lemma cr_align (F G H : ZMod p → ℝ) (c d e x u a : ZMod p)
    (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hu : u = (c/e-1)*x) (ha : a*u = (c/d-1)*x)
    {N m k : ℕ} (hN : N < p) (hm : (m : ZMod p) = x+d*k) (σ : ℝ) :
    (∑ y : ZMod p, F y * cr_mask G c d m N σ (y+a*u) * H (e/c * (y+u))) =
      ∑ n ∈ Icc 1 N, cr_seq F G H x c d e σ (n+k) := by
  let B := Icc 1 N
  let Y (n : ℕ) := x+c*(↑(n+k) : ZMod p)
  let Z (y : ZMod p) := d/c*(y+a*u)
  have eqd (n : ℕ) : Z (Y n) = x+d*(↑(n+k):ZMod p) := by
    unfold Y Z
    rw [ha]
    field_simp
    ring
  have eqe (n : ℕ) : e/c*(Y n+u) = x+e*(↑(n+k):ZMod p) := by
    unfold Y
    rw [hu]
    field_simp
    ring
  have eq (n : ℕ) : Z (Y n) = m+d*(n:ZMod p) := by
    rw [eqd,hm,Nat.cast_add];ring
  have hy : Set.InjOn Y (↑B) := by
    intro n hn t ht h
    have en := mem_Icc.mp hn
    have et := mem_Icc.mp ht
    have h₁ := (congrArg Z h)
    rw [eq,eq] at h₁
    have h₂ := mul_left_cancel₀ hd (add_left_cancel h₁)
    exact ((ZMod.natCast_eq_natCast_iff ..).mp h₂).eq_of_lt_of_lt
      (en.2.trans_lt hN) (et.2.trans_lt hN)
  let V (y : ZMod p) := F y * cr_mask G c d m N σ (y+a*u) * H (e/c*(y+u))
  have hz : ∀ y ∈ (univ : Finset (ZMod p)), y ∉ B.image Y → V y = 0 := by
    intro y _ hn
    have h : Z y ∉ B.image (fun r : ℕ => (m:ZMod p)+d*r) := by
      intro hmem
      obtain ⟨r,hr,hr'⟩ := mem_image.mp hmem
      have hy' : Z (Y r) = Z y := (eq r).trans hr'
      have hin : Y r = y := add_right_cancel (mul_left_cancel₀ (div_ne_zero hd hc) hy')
      exact hn (mem_image.mpr ⟨r,hr,hin⟩)
    unfold V cr_mask
    rw [ite_eq_right h,mul_zero,zero_mul]
  change ∑ y, V y = _
  rw [← sum_subset (subset_univ (B.image Y)) hz,sum_image hy]
  refine sum_congr rfl fun n hn => ?_
  have hmem : Z (Y n) ∈ B.image (fun r : ℕ => (m:ZMod p)+d*r) :=
    mem_image.mpr ⟨n,hn,(eq n).symm⟩
  unfold V cr_mask
  rw [ite_eq_left hmem, eqe]
  change F (Y n) * (σ * G (Z (Y n))) * _ = _
  rw [eqd]
  rfl

private lemma cr_positive {p : ℕ} [Fact p.Prime] (N k : ℕ)
    (t : ℕ → ℝ) (ht : UnitFn t) {τ : ℝ} (hτ : 0 ≤ τ)
    (hb : τ*N/2 ≤ ∑ i ∈ Icc 1 N, t i)
    (hk : (k:ℝ) ≤ τ*N/8) (hp : p ≤ 128*N) :
    τ/4096 ≤ (p:ℝ)⁻¹ * ∑ i ∈ Icc 1 N, t (i+k) := by
  have hp' : (0:ℝ)<p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have hl := cr_shift t ht k N
  have hu : (p:ℝ) ≤ 128*N := by exact_mod_cast hp
  rw [inv_mul_eq_div]
  apply (le_div_iff₀ hp').mpr
  nlinarith only [hb,hk,hl,mul_le_mul_of_nonneg_left hu hτ,mul_nonneg hτ (Nat.cast_nonneg N)]

private def cr_slope (i : Fin 3) := i.val + 1

private lemma cr_dirs (i : Fin 3) (f : Tuple) :
    ∃ l k : Fin 3, l ≠ i ∧ k ≠ i ∧ l ≠ k ∧
      ∀ x n : ℕ,
      f i (↑(x+cr_slope i*n)) * f l (↑(x+cr_slope l*n)) * f k (↑(x+cr_slope k*n)) =
      f 0 (x+n) * f 1 (x+2*n) * f 2 (x+3*n) := by
  fin_cases i
  · refine ⟨1,2,by decide,by decide,by decide,?_⟩
    intro x n
    norm_num [cr_slope]
  · refine ⟨0,2,by decide,by decide,by decide,?_⟩
    intro x n
    norm_num [cr_slope]
    ring_nf
    simp
  · refine ⟨0,1,by decide,by decide,by decide,?_⟩
    intro x n
    norm_num [cr_slope]
    ring

private lemma cr_restr {Q base x n : ℕ} (hx : base ≤ x)
    (hx' : x < base+58*Q) (hn : n < 2*Q) (i : Fin 3) :
    x + cr_slope i*n ∈ Ico base (base+64*Q) := by
  have h3 : cr_slope i ≤ 3 := i.isLt
  have h := Nat.mul_le_mul_right n h3
  exact mem_Ico.mpr ⟨by omega,by omega⟩

private lemma cr_nat {Q base N x : ℕ} (hN : 0 < N) (hn : N < 2*Q) (hx : base ≤ x)
    (hx' : x < base+58*Q) (i l k : Fin 3) (f : Tuple)
    (hprod : ∀ x n : ℕ,
      f i (↑(x+cr_slope i*n)) * f l (↑(x+cr_slope l*n)) * f k (↑(x+cr_slope k*n)) =
      f 0 (x+n) * f 1 (x+2*n) * f 2 (x+3*n))
    (F G H : ZMod p → ℝ)
    (hF : ∀ y ∈ Ico base (base+64*Q), F y = f i y / 2)
    (hG : ∀ y ∈ Ico base (base+64*Q), G y = f l y)
    (hH : ∀ y ∈ Ico base (base+64*Q), H y = f k y)
    {τ σ : ℝ} (ht : τ ≤ σ * avg f x N) :
    τ*N/2 ≤ ∑ n ∈ Icc 1 N, cr_seq F G H x (cr_slope i) (cr_slope l) (cr_slope k) σ n := by
  have h0 : (0:ℝ) < N := by exact_mod_cast hN
  have hb : ∀ n ∈ Icc 1 N, cr_seq F G H x (cr_slope i) (cr_slope l) (cr_slope k) σ n =
      σ/2 * (f 0 (x+n) * f 1 (x+2*n) * f 2 (x+3*n)) := by
    intro n hm
    have hs := (mem_Icc.mp hm).2.trans_lt hn
    have ha (r : Fin 3) : (x:ZMod p) + cr_slope r * (n:ZMod p) = ↑(x+cr_slope r*n) := by
      push_cast; rfl
    unfold cr_seq
    rw [ha,ha,ha,hF _ (cr_restr hx hx' hs i),hG _ (cr_restr hx hx' hs l),
      hH _ (cr_restr hx hx' hs k),← hprod]
    ring
  rw [sum_congr rfl hb, ← mul_sum]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  have h := mul_le_mul_of_nonneg_right ht h0.le
  unfold avg at h
  refine h.trans (le_of_eq ?_)
  field_simp

private lemma cr_nonzero (hp : 3 < p) (i : Fin 3) :
    (↑(cr_slope i) : ZMod p) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (lt_of_le_of_lt i.isLt hp)

private lemma cr_distinct (hp : 3 < p) {i l : Fin 3} (h : i ≠ l) :
    (↑(cr_slope i) : ZMod p) ≠ cr_slope l := by
  intro he
  have H := ((ZMod.natCast_eq_natCast_iff ..).mp he).eq_of_lt_of_lt
    (lt_of_le_of_lt i.isLt hp) (lt_of_le_of_lt l.isLt hp)
  exact h (Fin.ext (Nat.succ.inj H))

private lemma cr_algebra {c d e : ZMod p} (hd : d ≠ 0) (he : e ≠ 0) (hc : c ≠ 0)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    let r := c/e-1
    let a := (c/d-1)/r
    r ≠ 0 ∧ a ≠ 0 ∧ a ≠ 1 ∧ ∀ x, a*(r*x) = (c/d-1)*x := by
  have h₁ : c/e-1 ≠ 0 := sub_ne_zero.mpr fun h =>
    hce (by simpa using (div_eq_iff he).mp h)
  have h₂ : c/d-1 ≠ 0 := sub_ne_zero.mpr fun h =>
    hcd (by simpa using (div_eq_iff hd).mp h)
  refine ⟨h₁,div_ne_zero h₂ h₁,?_,?_⟩
  · intro h
    have k := (div_eq_iff h₁).mp h
    rw [one_mul] at k
    have l : c/d = c/e := sub_left_inj.mp k
    have e₁ := (div_eq_div_iff hd he).mp l
    exact hde (mul_left_cancel₀ hc e₁.symm)
  · intro x
    rw [← mul_assoc,div_mul_cancel₀ _ h₁]

theorem crop {R τ : ℝ} (hR : 2 ≤ R) (hrt : 1 ≤ R * τ) (ht : τ ≤ 1)
    (j base N : ℕ) (hN : 2^j ≤ N) (hN' : N < 2^(j+1))
    (f : Tuple) (i : Fin 3) (hi : ∀ x, |f i x| ≤ 2)
    (hk : ∀ k, k ≠ i → ∀ x, |f k x| ≤ 1)
    (hbad : Real.exp (-R) * (Finset.Ico base (base+64*2^j)).card ≤
      (((Finset.Ico base (base+64*2^j)).filter fun x =>
        x < base+58*2^j ∧ τ < |avg f x N|).card : ℝ)) :
    ∃ (p : ℕ) (hp : Fact p.Prime),
      letI := hp
      ∃ (A : Finset (ZMod p)) (a : ZMod p) (F G H : ZMod p → ℝ),
        A.Nonempty ∧ Real.exp (-(R^32)) * p ≤ (A.card : ℝ) ∧
        ((Finset.Ico base (base+64*2^j)).card : ℝ) ≤ 2*p ∧
        a ≠ 0 ∧ a ≠ 1 ∧ UnitFn F ∧ UnitFn G ∧ UnitFn H ∧
        (∀ u ∈ A, τ/4096 ≤ (U p).expect (fun y => F y * G (y+a*u) * H (y+u))) ∧
        (∀ D : ZMod p → ℝ, 2*p * (U p).expect (fun y => F y * D y) =
          ∑ x ∈ Finset.Ico base (base+64*2^j), f i x * D x) := by
  have _ := ht
  let Q := 2^j
  let L := 64*Q
  have hQ : 0 < Q := by unfold Q; positivity
  have hN₂ : N < 2*Q := by simpa only [Q,pow_succ',mul_comm] using hN'
  have hN₀ : 0 < N := hQ.trans_le hN
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul L (by unfold L;positivity)
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 < p := by unfold L at hl;omega
  obtain ⟨l,k,hli,hki,hlk,hprod⟩ := cr_dirs i f
  let c : ZMod p := cr_slope i
  let d : ZMod p := cr_slope l
  let e : ZMod p := cr_slope k
  let r := c/e-1
  let a := (c/d-1)/r
  have hc : c ≠ 0 := cr_nonzero hp3 i
  have hd : d ≠ 0 := cr_nonzero hp3 l
  have he : e ≠ 0 := cr_nonzero hp3 k
  obtain ⟨hr,ha,ha',haeq⟩ := cr_algebra hd he hc (cr_distinct hp3 hli.symm)
    (cr_distinct hp3 hki.symm) (cr_distinct hp3 hlk)
  obtain ⟨F,hf,hF,h0⟩ := cr_ext hl base (fun y => f i y / 2)
    (fun y => by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith [hi y])
  obtain ⟨G,hg,hG,_⟩ := cr_ext hl base (fun y => f l y) (fun y => hk l hli y)
  obtain ⟨H,hh,hH,_⟩ := cr_ext hl base (fun y => f k y) (fun y => hk k hki y)
  have hpq : p ≤ 128*Q := by unfold L at hu;omega
  obtain ⟨S,hs,hs',hsize,m,σ,hσ,hS⟩ := cr_select hQ hN
    (show 0 < cr_slope l by unfold cr_slope;omega)
    (show cr_slope l ≤ 3 from l.isLt) hpq hR hrt
    (fun x : ℕ => avg f x N) hbad
  let Z (x : ℕ) := r*(x:ZMod p)
  have hz : Set.InjOn Z (↑S) := by
    intro x hx y hy eq
    exact cr_inj hl (hs hx) (hs hy) (mul_left_cancel₀ hr eq)
  refine ⟨p,‹Fact p.Prime›,S.image Z,a,F,cr_mask G c d m N σ,fun y => H (e/c*y),
    hs'.image _,by rwa [card_image_of_injOn hz],?_,ha,ha',hf,cr_mask_unit hg c d m N hσ,
    fun _ => hh _,?_,fun D => cr_transfer hl F D (fun y => f i y) hF h0⟩
  · rw [Nat.card_Ico,Nat.add_sub_cancel_left]
    have hb : 64*2^j ≤ p := hl.le
    push_cast
    have hb' : (64:ℝ)*↑(2^j:ℕ) ≤ p := by exact_mod_cast hb
    push_cast at hb'
    linarith
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨hxi,hτ,t,htm,hts⟩ := hS x hx
    have hm : (m:ZMod p) = x+d*t := by rw [htm,Nat.cast_add,Nat.cast_mul]
    have hnp : N < p := by unfold L at hl;omega
    rw [U,Law.expect_uniform,card_univ,ZMod.card, cr_align F G H c d e x (Z x) a
      hc hd he rfl (haeq x) hnp hm]
    have ht0 : 0 ≤ τ := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ R*τ) (by linarith : 0 < R)
    exact cr_positive N t _ (cr_seq_unit hf hg hh x c d e hσ) ht0
      (cr_nat hN₀ hN₂ (mem_Ico.mp (hs hx)).1 hxi i l k f hprod F G H hF hG hH hτ)
      hts (hpq.trans (Nat.mul_le_mul_left _ hN))

/- Three independent translations turn the finite cyclic dual into the integer
atom with one omitted direction per factor (Qiu, Hexagon 2612.03576v1, §3). -/
private def liftedChar (k : ZMod p) : AddChar ℤ Circle where
  toFun n := ZMod.toCircle (k * (n : ZMod p))
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by rw [Int.cast_add, mul_add, AddChar.map_add_eq_mul]

private theorem dual_bound {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |a*b*c| ≤ 1 := by
  rw [abs_mul, abs_mul]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg a) (abs_nonneg b)) hc).trans
    ((mul_le_of_le_one_right (abs_nonneg a) hb).trans ha)

private theorem dual_shift {R ρ : ℝ} (hR : 2 ≤ R)
    (F : Finset (ZMod p)) (K : Box p) (hk : K.cost R) (hs : K.Γ ⊆ F) (hr : 0 ≤ ρ)
    (s : ℤ) (h : SmallPhase (F.image liftedChar) s ρ) :
    (K.ν.shift s).Close K.ν (Real.exp (R^10) * ρ) := by
  apply (box_close K hR hk s).mono
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply Finset.sup'_le
  intro i hi
  rcases Finset.mem_insert.mp hi with h0 | hΓ
  · subst i
    simpa using hr
  · have he := h (liftedChar i) (Finset.mem_image_of_mem liftedChar (hs hΓ))
    have hc : (liftedChar i s : ℂ) = ZMod.stdAddChar (i*(s:ZMod p)) := rfl
    rw [hc] at he
    exact he

private theorem atom_costs {R : ℝ} (hR : 2 ≤ R) :
    R + R + R ≤ R^12 ∧ 3 * Real.exp (R^10) ≤ Real.exp (R^12) := by
  have hp : 1 ≤ R := by linarith
  have hb : R^3 ≤ R^12 := pow_le_pow_right₀ hp (by decide)
  constructor
  · have h3 : 0 ≤ R^2-3 := by nlinarith
    refine le_trans ?_ hb
    nlinarith [mul_nonneg (by linarith : 0 ≤ R) h3]
  have hl : 2 + R^10 ≤ R^12 := by
    rw [show R^12 = R^10 * R^2 by ring]
    have h1 : 1 ≤ R^10 := one_le_pow₀ hp
    have h2 : 4 ≤ R^2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  calc
    _ ≤ Real.exp 2 * Real.exp (R^10) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 2]) (Real.exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hl

theorem to_atom {R : ℝ} (hR : 2 ≤ R) (D : Dual p R) :
    Atom (R^12) (fun z : ℤ => D.eval (z : ZMod p)) := by
  let F := D.V.Γ ∪ D.T.Γ ∪ D.P.Γ
  have card : ((F.image liftedChar).card : ℝ) ≤ R^12 := by
    have h : (F.image liftedChar).card ≤ D.V.Γ.card + D.T.Γ.card + D.P.Γ.card :=
      Finset.card_image_le.trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    refine le_trans (Nat.cast_le.mpr h) ?_
    push_cast
    exact (add_le_add (add_le_add D.hV.1 D.hT.1) D.hP.1).trans (atom_costs hR).1
  let A := ZMod p × ZMod p × ZMod p
  let P : Law A := D.V.ν.prod (D.T.ν.prod D.P.ν)
  let a₁ (a : A) (z s₂ s₃ : ℤ) :=
    D.b₁ (↑z + ↑s₂ + ↑s₃ + a.1) (a.2.1 - s₂) (a.2.2 - s₃)
  let a₂ (a : A) (z s₁ s₃ : ℤ) :=
    D.b₂ (↑z + ↑s₁ + ↑s₃ + a.2.1) (a.1 - s₁) (a.2.2 - s₃)
  let a₃ (a : A) (z s₁ s₂ : ℤ) :=
    D.b₃ (↑z + ↑s₁ + ↑s₂ + a.2.2) (a.1 - s₁) (a.2.1 - s₂)
  refine ⟨?_, F.image liftedChar, card, A, P, a₁, a₂, a₃,
    fun _ _ _ _ => D.u₁ _ _ _, fun _ _ _ _ => D.u₂ _ _ _, fun _ _ _ _ => D.u₃ _ _ _, ?_⟩
  · intro z
    apply D.V.ν.abs_expect_le_of_bound
    intro v _
    apply D.T.ν.abs_expect_le_of_bound
    intro t _
    apply D.P.ν.abs_expect_le_of_bound
    intro s _
    exact dual_bound (D.u₁ _ _ _) (D.u₂ _ _ _) (D.u₃ _ _ _)
  intro ρ hr z s₁ s₂ s₃ h₁ h₂ h₃
  have hv := dual_shift hR F D.V D.hV
    ((Finset.subset_union_left).trans Finset.subset_union_left) hr s₁ h₁
  have ht := dual_shift hR F D.T D.hT
    ((Finset.subset_union_right).trans Finset.subset_union_left) hr s₂ h₂
  have hs := dual_shift hR F D.P D.hP Finset.subset_union_right hr s₃ h₃
  let g (a : A) := a₁ a z s₂ s₃ * a₂ a z s₁ s₃ * a₃ a z s₁ s₂
  have hg (a : A) : |g a| ≤ 1 := dual_bound (D.u₁ _ _ _) (D.u₂ _ _ _) (D.u₃ _ _ _)
  have hh := (hv.prod (ht.prod hs)) g hg
  have he : ((D.V.ν.shift s₁).prod
      ((D.T.ν.shift s₂).prod (D.P.ν.shift s₃))).expect g =
      D.eval ((z+s₁+s₂+s₃ : ℤ) : ZMod p) := by
    simp only [Law.expect_prod, Law.expect_shift, Dual.eval, g, a₁, a₂,
      a₃, add_sub_cancel_right, Int.cast_add]
    refine D.V.ν.expect_congr fun v _ => D.T.ν.expect_congr fun t _ =>
      D.P.ν.expect_congr fun s _ => ?_
    have aux₁ : (z:ZMod p) + s₂ + s₃ + (v+s₁) = z + s₁ + s₂ + s₃ + v := by abel
    have aux₂ : (z:ZMod p) + s₁ + s₃ + (t+s₂) = z + s₁ + s₂ + s₃ + t := by abel
    have aux₃ : (z:ZMod p) + s₁ + s₂ + (s+s₃) = z + s₁ + s₂ + s₃ + s := by abel
    rw [aux₁, aux₂, aux₃]
  rw [he] at hh
  refine hh.trans ?_
  linarith [mul_le_mul_of_nonneg_right (atom_costs hR).2 hr]

/- First differencing of the bounded real correlation, following the strategy
of Qiu, Hexagon 2612.03576v1, Section 3.  The shift is chosen so that the
inner average on a difference fiber can be fed directly to spectrum. -/

private theorem beg_translate (t : ZMod p) (f : ZMod p → ℝ) :
    (U p).expect (fun x => f (x+t)) = (U p).expect f := by
  unfold U
  rw [Law.expect_uniform, Law.expect_uniform]
  exact congrArg ((↑(Finset.univ : Finset (ZMod p)).card : ℝ)⁻¹ * ·)
    (Fintype.sum_equiv (Equiv.addRight t) _ _ fun _ => rfl)

private theorem beg_square {α β : Type} (P : Law α) (Q : Law β)
    (q : α → β → ℝ) (h : β → ℝ) (hh : UnitFn h) {δ : ℝ} (hd : 0 ≤ δ)
    (hc : ∀ x ∈ P.support, δ ≤ Q.expect (fun z => q x z * h z)) :
    δ^2 ≤ P.expect (fun u => P.expect (fun v =>
      Q.expect (fun z => q u z * q v z))) := by
  have hs := P.le_expect (f := fun x => Q.expect (fun z => q x z * h z)) hc
  rw [P.expect_swap Q (fun x z => q x z * h z)] at hs
  simp only [Law.expect_mul] at hs
  let v := fun z => P.expect (fun x => q x z)
  have hsq : Q.expect (fun z => h z ^ 2) ≤ 1 := by
    apply Q.expect_le
    intro z _
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hh z)
  have hpos : 0 ≤ Q.expect (fun z => v z ^ 2) :=
    Q.expect_nonneg fun _ _ => sq_nonneg _
  have hb : δ ^ 2 ≤ Q.expect (fun z => v z ^ 2) := by
    refine (pow_le_pow_left₀ hd hs 2).trans ?_
    exact (Q.cauchy v h).trans (mul_le_of_le_one_right hpos hsq)
  refine hb.trans_eq ?_
  calc
    _ = Q.expect (fun z => P.expect (fun u => P.expect (fun w => q u z * q w z))) := by
      simp only [v, Law.mul_expect, Law.expect_mul, sq]
    _ = _ := by
      rw [Q.expect_swap P (fun z u => P.expect (fun w => q u z * q w z))]
      exact P.expect_congr fun u _ => Q.expect_swap P (fun z w => q u z * q w z)

private def beg_kernel (a : ZMod p) (g : ZMod p → ℝ) (r y : ZMod p) : ℝ :=
  g (y-r) * g (y-a*r)

private def beg_corr (f : ZMod p → ℝ) (r : ZMod p) (d : ZMod p → ℝ) : ℝ :=
  (U p).expect fun x => f (x-r) * f x * d x

private def beg_pair (a : ZMod p) (f g : ZMod p → ℝ) (r u : ZMod p) : ℝ :=
  beg_corr f r (fun x => beg_kernel a g r (x + a*u))

private theorem beg_mul {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans ha

private theorem beg_kernel_bound (a : ZMod p) {g : ZMod p → ℝ} (hg : UnitFn g)
    (r : ZMod p) : UnitFn (beg_kernel a g r) :=
  fun _ => beg_mul (hg _) (hg _)

private theorem beg_pair_bound (a : ZMod p) {f g : ZMod p → ℝ} (hf : UnitFn f)
    (hg : UnitFn g) (r u : ZMod p) : beg_pair a f g r u ≤ 1 := by
  unfold beg_pair beg_corr
  apply (U p).expect_le
  intro x _
  exact (le_abs_self _).trans <| beg_mul (beg_mul (hf _) (hf _)) (beg_kernel_bound a hg r _)

private theorem beg_energy {δ : ℝ} (hd : 0 ≤ δ)
    (A : Finset (ZMod p)) (ha : A.Nonempty)
    (a : ZMod p) (f g h : ZMod p → ℝ) (hh : UnitFn h)
    (hc : ∀ u ∈ A, δ ≤ (U p).expect (fun y => f y * g (y+a*u) * h (y+u))) :
    δ^2 ≤ (Law.uniform A ha).expect (fun u => (Law.uniform A ha).expect (fun v =>
      beg_pair a f g (u-v) u)) := by
  let P := Law.uniform A ha
  let q := fun u z : ZMod p => f (z-u) * g (z-u+a*u)
  have he (u : ZMod p) (hu : u ∈ P.support) :
      δ ≤ (U p).expect (fun z => q u z * h z) := by
    rw [← beg_translate u]
    simpa only [q, add_sub_cancel_right] using hc u ((Law.mem_support_uniform A ha u).mp hu)
  refine (beg_square P (U p) q h hh hd he).trans_eq ?_
  refine P.expect_congr fun u _ => P.expect_congr fun v _ => ?_
  rw [← beg_translate v]
  unfold beg_pair beg_corr
  apply (U p).expect_congr
  intro x _
  simp only [q, beg_kernel, add_sub_cancel_right]
  rw [show x + v - u = x - (u-v) by ring,
    show x - (u-v) + a*u = x + a*u - (u-v) by ring,
    show x + a*u - a*(u-v) = x + a*v by ring]
  ring

private def beg_fiber (A : Finset (ZMod p)) (r : ZMod p) :=
  A.filter fun u => u-r ∈ A

private theorem beg_fibers (A : Finset (ZMod p)) (ha : A.Nonempty)
    (q : ZMod p → ZMod p → ℝ) :
    (Law.uniform A ha).expect (fun u => (Law.uniform A ha).expect (fun v =>
      q (u-v) u)) =
    ((A.card:ℝ)^2)⁻¹ * ∑ r, ∑ u ∈ beg_fiber A r, q r u := by
  have h (u : ZMod p) :
      (∑ v ∈ A, q (u-v) u) = ∑ r, if u-r ∈ A then q r u else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun v _ => u-v) (fun r _ => u-r)
      ?_ ?_ ?_ ?_ ?_
    · exact fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hv⟩
    · exact fun _ hr => (Finset.mem_filter.mp hr).2
    · exact fun _ _ => sub_sub_cancel _ _
    · exact fun _ _ => sub_sub_cancel _ _
    · exact fun _ _ => rfl
  simp only [Law.expect_uniform, h, beg_fiber, Finset.sum_filter]
  rw [← Finset.mul_sum, Finset.sum_comm (s := A), sq, mul_inv, mul_assoc]

private theorem beg_constants {R δ : ℝ} (hR : 2 ≤ R) (hδ : 1/R ≤ δ) :
    2 ≤ R^100 ∧ 1/(R^100) ≤ δ^2/4 ∧ Real.exp (-(R^100)) ≤
      δ^2/4 * Real.exp (-R)^2 := by
  have hr : 0 < R := by linarith
  have h2 : 1 ≤ R := by linarith
  have hw : 8*R^2 ≤ R^100 := by
    have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hR 3
    calc
      _ ≤ R^3 * R^2 := mul_le_mul_of_nonneg_right (by norm_num at h3; exact h3) (sq_nonneg R)
      _ = R^5 := by ring
      _ ≤ _ := pow_le_pow_right₀ h2 (by decide)
  have ht : 4*R^2 ≤ R^100 - 2*R := by nlinarith
  have hc : 1/(4*R^2) ≤ δ^2/4 := by
    have hh := pow_le_pow_left₀ (by positivity) hδ 2
    rw [one_div_pow] at hh
    rw [show 1/(4*R^2) = (1/R^2)/4 by ring]
    exact div_le_div_of_nonneg_right hh (by norm_num)
  refine ⟨by nlinarith, (one_div_le_one_div_of_le (by positivity)
    (show 4*R^2 ≤ R^100 by linarith)).trans hc, ?_⟩
  have he : 4*R^2 ≤ Real.exp (R^100 - 2*R) :=
    ht.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  rw [show -(R^100) = -(R^100 - 2*R) + (-R + -R) by ring,
      Real.exp_add, Real.exp_neg (R^100 - 2*R), Real.exp_add, ← sq]
  exact mul_le_mul_of_nonneg_right
    ((inv_le_inv₀ (by positivity) (by positivity)).mpr he |>.trans (by simpa using hc))
      (sq_nonneg _)

omit [Fact p.Prime] in
private theorem beg_dense_loss {R δ : ℝ} (hR : 2 ≤ R) (hδ : 1/R ≤ δ)
    (A : Finset (ZMod p)) (ha : A.Nonempty) (hd : Real.exp (-R) * p ≤ (A.card:ℝ)) :
    ((A.card:ℝ)^2)⁻¹ * ((p:ℝ) * (Real.exp (-(R^100))*p)) ≤ δ^2/4 := by
  have hc : 0 < (A.card:ℝ) := by exact_mod_cast ha.card_pos
  rw [← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  calc
    _ = Real.exp (-(R^100)) * (p:ℝ)^2 := by ring
    _ ≤ (δ^2/4 * Real.exp (-R)^2) * (p:ℝ)^2 :=
      mul_le_mul_of_nonneg_right (beg_constants hR hδ).2.2 (sq_nonneg _)
    _ = δ^2/4 * (Real.exp (-R) * (p:ℝ))^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 2) (by positivity)

private theorem beg_good {R δ : ℝ} (hR : 2 ≤ R) (hδ : 1/R ≤ δ)
    (A : Finset (ZMod p)) (ha : A.Nonempty) (hd : Real.exp (-R) * p ≤ (A.card:ℝ))
    (q : ZMod p → ZMod p → ℝ) (hq : ∀ r u, q r u ≤ 1)
    (he : δ^2 ≤ (Law.uniform A ha).expect (fun u => (Law.uniform A ha).expect
      (fun v => q (u-v) u))) :
    ∃ D : Finset (ZMod p),
      (∀ r ∈ D, Real.exp (-(R^100)) * p ≤ ((beg_fiber A r).card:ℝ) ∧
        δ^2/2 * (beg_fiber A r).card ≤ ∑ u ∈ beg_fiber A r, q r u) ∧
      δ^2/4 ≤ (Law.uniform A ha).expect (fun u => (Law.uniform A ha).expect
        (fun v => if u-v ∈ D then 1 else 0)) := by
  let b := Real.exp (-(R^100)) * p
  let D := Finset.univ.filter fun r => b ≤ ((beg_fiber A r).card:ℝ) ∧
    δ^2/2 * (beg_fiber A r).card ≤ ∑ u ∈ beg_fiber A r, q r u
  let test := fun r (_ : ZMod p) => (if r ∈ D then (1:ℝ) else 0)
  let ct := fun (_ _ : ZMod p) => δ^2/2
  have hbound (r : ZMod p) : ∑ u ∈ beg_fiber A r, q r u ≤
      b + (∑ u ∈ beg_fiber A r, ct r u) + ∑ u ∈ beg_fiber A r, test r u := by
    have hcard : ∑ u ∈ beg_fiber A r, q r u ≤ ((beg_fiber A r).card:ℝ) := by
      simpa using (Finset.sum_le_sum (s := beg_fiber A r) (fun u _ => hq r u))
    have hc : 0 ≤ (δ^2/2) * (beg_fiber A r).card := by positivity
    have hb : 0 ≤ b := by unfold b; positivity
    by_cases h : r ∈ D
    · simp only [test, h, ite_true, ct, Finset.sum_const, nsmul_eq_mul, mul_one]
      nlinarith
    · have hneg : ¬ (b ≤ ((beg_fiber A r).card:ℝ) ∧
          δ^2/2 * (beg_fiber A r).card ≤ ∑ u ∈ beg_fiber A r, q r u) := by
        simpa only [D, Finset.mem_filter, Finset.mem_univ, true_and] using h
      simp only [test, h, ite_false, ct, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul]
      by_cases hr : b ≤ ((beg_fiber A r).card:ℝ)
      · have hlt := lt_of_not_ge (fun e => hneg ⟨hr,e⟩)
        nlinarith
      · nlinarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun r _ => hbound r)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul] at hs
  have hle := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ ((A.card:ℝ)^2)⁻¹)
  rw [mul_add, mul_add, ← beg_fibers A ha q, ← beg_fibers A ha ct, ← beg_fibers A ha test] at hle
  simp only [ct, Law.expect_const] at hle
  have hl : ((A.card:ℝ)^2)⁻¹ * ((p:ℝ) * b) ≤ δ^2/4 := beg_dense_loss hR hδ A ha hd
  refine ⟨D, fun _ h => (Finset.mem_filter.mp h).2, ?_⟩
  change δ^2/4 ≤ (Law.uniform A ha).expect (fun u => (Law.uniform A ha).expect
    (fun v => test (u-v) u))
  linarith only [hl, hle, he]

private theorem beg_smooth {W δ : ℝ} (hW : 2 ≤ W) (a : ZMod p) (ha : a ≠ 0)
    (f g : ZMod p → ℝ) (hg : UnitFn g) (r : ZMod p) (A : Finset (ZMod p))
    (hd : Real.exp (-W)*p ≤ (A.card:ℝ))
    (hq : δ^2/2 * A.card ≤ ∑ u ∈ A, beg_pair a f g r u) :
    ∃ (K : Box p) (d : ZMod p → ℝ), K.cost (W^12) ∧ UnitFn d ∧
      Smooth K d (1/W) ∧ δ^2/2 ≤ beg_corr f r d := by
  let B := A.image (fun u => a*u)
  have hinj : Function.Injective (fun u => a*u) := fun _ _ h => mul_left_cancel₀ ha h
  have hb : B.card = A.card := Finset.card_image_of_injective _ hinj
  have hd' : Real.exp (-W)*p ≤ (B.card:ℝ) := hb.symm ▸ hd
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hbp : 0 < (B.card:ℝ) := lt_of_lt_of_le (by positivity) hd'
  have hB : B.Nonempty := Finset.card_pos.mp (by exact_mod_cast hbp)
  let k := beg_kernel a g r
  let d := fun x => (Law.uniform B hB).expect (fun b => k (x+b))
  have hk : UnitFn k := beg_kernel_bound a hg r
  obtain ⟨K, hc, hs⟩ := spectrum hW B hB hd' k hk
  refine ⟨K,d,hc,fun _ => Law.abs_expect_le_of_bound _ (fun _ _ => hk _),hs,?_⟩
  unfold beg_corr
  have he : (U p).expect (fun x => f (x-r) * f x * d x) =
      (Law.uniform B hB).expect (fun b => (U p).expect (fun x =>
        f (x-r) * f x * k (x+b))) := by
    rw [Law.expect_swap (Law.uniform B hB) (U p)
      (fun b x => f (x-r) * f x * k (x+b))]
    exact (U p).expect_congr fun x _ =>
      (Law.mul_expect _ _ (fun b => k (x+b))).symm
  rw [he, Law.expect_uniform, ← div_eq_inv_mul, le_div_iff₀ hbp, hb]
  unfold B
  rw [Finset.sum_image hinj.injOn]
  exact hq

private theorem beg_any {W δ : ℝ} (hW : 2 ≤ W) (a : ZMod p) (ha : a ≠ 0)
    (f g : ZMod p → ℝ) (hg : UnitFn g) (A D : Finset (ZMod p))
    (hD : ∀ r ∈ D, Real.exp (-W)*p ≤ ((beg_fiber A r).card:ℝ) ∧
          δ^2/2 * (beg_fiber A r).card ≤ ∑ u ∈ beg_fiber A r, beg_pair a f g r u)
    (r : ZMod p) :
    ∃ (K : Box p) (d : ZMod p → ℝ), K.cost (W^12) ∧ UnitFn d ∧ Smooth K d (1/W) ∧
      δ^2/2 * (if r ∈ D then 1 else 0) ≤ beg_corr f r d := by
  by_cases hh : r ∈ D
  · rw [ite_eq_left hh, mul_one]
    exact beg_smooth hW a ha f g hg r _ (hD r hh).1 (hD r hh).2
  · let K : Box p := ⟨∅,1,one_pos,le_rfl⟩
    refine ⟨K,fun _ => 0,?_,?_,?_,?_⟩
    · refine ⟨by simp [K]; positivity, ?_⟩
      change Real.exp (-(W ^ 12)) ≤ 1
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    · intro x
      simp
    · intro v _
      simp only [sub_zero, abs_zero, Law.expect_zero]
      have hw : 0 < W := by linarith
      positivity
    · simp only [hh, ite_false, beg_corr, mul_zero, Law.expect_zero, le_refl]

theorem first_step {R δ : ℝ} (hR : 2 ≤ R) (hδ : 1/R ≤ δ) (h1 : δ ≤ 1)
    (A : Finset (ZMod p)) (ha : A.Nonempty) (hd : Real.exp (-R) * p ≤ (A.card:ℝ))
    (a : ZMod p) (ha0 : a ≠ 0) (f g h : ZMod p → ℝ)
    (hf : UnitFn f) (hg : UnitFn g) (hh : UnitFn h)
    (hc : ∀ u ∈ A, δ ≤ (U p).expect (fun y => f y * g (y+a*u) * h (y+u))) :
    let W := R^100
    ∃ (h₀ : ZMod p) (B : Box p) (K : ZMod p → Box p) (e : ZMod p → ZMod p → ℝ),
      B.cost (W^80) ∧ (∀ u, (K u).cost (W^12)) ∧ (∀ u, UnitFn (e u)) ∧
      (∀ u, Smooth (K u) (e u) (1/W)) ∧
      δ^4/16 ≤ B.ν.expect (fun u => (U p).expect (fun x => f (x-h₀-u) * f x * e u x)) := by
  have hr : 0 < R := by linarith
  have hdp : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hw := beg_constants hR hδ
  have hδ' : δ^2/4 ≤ 1 := by nlinarith
  obtain ⟨D, hD, htest⟩ := beg_good hR hδ A ha hd (beg_pair a f g)
    (beg_pair_bound a hf hg) (beg_energy hdp.le A ha a f g h hh hc)
  have hR' : R ≤ R^100 := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ R by linarith) (show 1 ≤ 100 by decide)
  have hd' : Real.exp (-(R^100)) * p ≤ (A.card : ℝ) :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hR')) (by positivity)).trans hd
  obtain ⟨h₀, B, hB, hb⟩ := event_box hw.1 hw.2.1 hδ' A D ha hd' htest
  choose K d hk using beg_any hw.1 a ha0 f g hg A D hD
  refine ⟨h₀, B, (fun u => K (h₀+u)), (fun u => d (h₀+u)), hB,
    (fun u => (hk _).1), (fun u => (hk _).2.1), (fun u => (hk _).2.2.1), ?_⟩
  calc
    δ^4/16 = δ^2/2 * (δ^2/4/2) := by ring
    _ ≤ δ^2/2 * B.ν.expect (fun u => if h₀+u ∈ D then 1 else 0) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ _ := by
      rw [← Law.mul_expect]
      refine B.ν.expect_mono fun u _ => ?_
      refine (hk (h₀+u)).2.2.2.trans_eq ?_
      exact (U p).expect_congr fun x _ => by rw [sub_add_eq_sub_sub]

/- In the three-term case of the detection argument in Qiu, Hexagon
2612.03576v1 §3, a simultaneous shift of both arguments preserves the
first argument of f. After averaging, a single square produces two copies. -/

private theorem widen_box {W : ℝ} (hW : 2 ≤ W) (B : Box p) (hB : B.cost (W^80)) :
    ∃ V : Box p, V.cost (W^900) ∧
      ∀ v ∈ V.ν.support, (B.ν.shift v).Close B.ν (1/W) := by
  have hW₁ : 1 ≤ W := by linarith
  have hp : 0 < W := by linarith
  have hpow (n : ℕ) (hn : 1 ≤ n) : W ≤ W^n := by
    simpa only [pow_one] using pow_le_pow_right₀ hW₁ hn
  let V : Box p := ⟨B.Γ, Real.exp (-(W^900)), Real.exp_pos _,
    Real.exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity))⟩
  refine ⟨V, ⟨hB.1.trans (pow_le_pow_right₀ hW₁ (by norm_num)), le_rfl⟩, ?_⟩
  intro v hv
  apply (box_close B (hW.trans (hpow 80 (by norm_num))) hB v).mono
  have hv' : Box.phase B.Γ v ≤ Real.exp (-(W^900)) := box_support V hv
  refine (mul_le_mul_of_nonneg_left hv' (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← pow_mul]
  have hlarge : W^(80*10) + W ≤ W^900 := by
    have h₁ := hpow (80*10) (by norm_num)
    have h₂ : W^(80*10) * W ≤ W^900 := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ hW₁ (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ W^(80*10))]
  apply le_trans (Real.exp_le_exp.mpr (by linarith : W^(80*10) + -(W^900) ≤ -W))
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hp (by linarith [Real.add_one_le_exp W])

private theorem widen_diff (P : Law (ZMod p)) (v c : ZMod p) {W : ℝ}
    (hv : (P.shift v).Close P (1/W)) (hc : (P.shift c).Close P (1/W)) :
    (P.shift (v-c)).Close P (2/W) := by
  intro f hf
  have h := (hv.trans hc.symm) (fun y => f (y-c)) (fun _ => hf _)
  rw [Law.expect_shift, Law.expect_shift] at h
  rw [Law.expect_shift]
  simpa only [add_sub_assoc, sub_self, add_zero, ← add_div, one_add_one_eq_two] using h

private theorem widen_move {t : ZMod p} {B : Law (ZMod p)} {ε : ℝ}
    (ht : (B.shift t).Close B ε) (F : ZMod p × ZMod p → ℝ) (hF : UnitFn F) :
    |(B.prod (U p)).expect (fun z => F (z.1+t,z.2+t)) -
      (B.prod (U p)).expect F| ≤ ε := by
  have hu (g : ZMod p → ℝ) : (U p).expect (fun x => g (x+t)) = (U p).expect g := by
    rw [U, Law.expect_uniform, Law.expect_uniform]
    congr 1
    exact Fintype.sum_equiv (Equiv.addRight t) _ _ (fun _ => rfl)
  have he : (B.prod (U p)).expect (fun z => F (z.1+t,z.2+t)) =
      (B.shift t).expect (fun u => (U p).expect (fun x => F (u,x))) := by
    rw [Law.expect_prod, Law.expect_shift]
    exact B.expect_congr fun u _ => hu (fun x => F (u+t,x))
  rw [he, Law.expect_prod]
  exact ht _ fun u => (U p).abs_expect_le_of_bound fun x _ => hF (u,x)

private theorem widen_mul {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x*y| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hx

private theorem widen_square {α β : Type} (P : Law α) (Q : Law β)
    (f : α → ℝ) (hf : UnitFn f) (G : β → α → ℝ) :
    (P.expect (fun x => f x * Q.expect (fun y => G y x)))^2 ≤
      Q.expect (fun c => Q.expect (fun v => P.expect (fun x => G c x * G v x))) := by
  let g := fun x => Q.expect (fun y => G y x)
  have he (x : α) : (g x)^2 = Q.expect (fun c => Q.expect (fun v => G c x * G v x)) := by
    simp_rw [Q.mul_expect]
    rw [Q.expect_mul, sq]
  calc
    _ ≤ P.expect (fun x => (f x * g x)^2) := P.sq_expect_le _
    _ ≤ P.expect (fun x => (g x)^2) := by
      refine P.expect_mono fun x _ => ?_
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [abs_le.mp (hf x)])
    _ = _ := by
      simp_rw [he]
      rw [P.expect_swap Q (fun x c => Q.expect (fun v => G c x * G v x))]
      exact Q.expect_congr fun c _ => P.expect_swap Q (fun x v => G c x * G v x)

private def widenTau (v : ZMod p) (z : ZMod p × ZMod p) := (z.1+v,z.2+v)

private theorem widen_gain {W ρ : ℝ} (hW : 2 ≤ W) (hρ : 0 < ρ) (h1 : ρ ≤ 1)
    (ht : 16/W ≤ ρ^2) (B Q : Law (ZMod p))
    (hq : ∀ v ∈ Q.support, (B.shift v).Close B (1/W))
    (H G : ZMod p × ZMod p → ℝ) (hh : UnitFn H) (hg : UnitFn G)
    (hτ : ∀ v z, H (widenTau v z) = H z)
    (hc : ρ ≤ (B.prod (U p)).expect (fun z => H z * G z)) :
    ∃ c ∈ Q.support, ρ^2/4 + 1/W ≤
      Q.expect (fun v => (B.prod (U p)).expect (fun z => G z * G (widenTau (v-c) z))) := by
  let P := B.prod (U p)
  let A := fun v z => G (widenTau v z)
  have hu : ρ - 1/W ≤ P.expect (fun z => H z * Q.expect (fun v => A v z)) := by
    simp_rw [← Q.mul_expect]
    rw [P.expect_swap Q (fun z v => H z * A v z)]
    refine Q.le_expect fun v hv => ?_
    have h := widen_move (hq v hv) (fun z => H z * G z)
      (fun z => widen_mul (hh z) (hg z))
    change |P.expect (fun z => H (widenTau v z) * A v z) -
      P.expect (fun z => H z * G z)| ≤ 1/W at h
    simp_rw [hτ] at h
    change ρ ≤ P.expect (fun z => H z * G z) at hc
    linarith [(abs_le.mp h).1]
  have hp : 0 ≤ 1/W := div_nonneg zero_le_one (by linarith)
  have ht' : 16 * (1/W) ≤ ρ^2 := by rw [← mul_div_assoc, mul_one]; exact ht
  have hpos : 0 ≤ ρ - 1/W := by nlinarith
  have hcost : ρ^2/4 + 1/W + 1/W ≤ (ρ - 1/W)^2 := by
    nlinarith [mul_le_of_le_one_left hp h1, sq_nonneg (1/W)]
  have hl := hcost.trans ((pow_le_pow_left₀ hpos hu 2).trans (widen_square P Q H hh A))
  obtain ⟨c, hc', hmax⟩ := Q.exists_expect_le
    (fun c => Q.expect (fun v => P.expect (fun z => A c z * A v z)))
  refine ⟨c, hc', le_of_add_le_add_right ((hl.trans hmax).trans ?_)⟩
  rw [← Q.expect_const (1/W), ← Q.expect_add]
  refine Q.expect_mono fun v _ => ?_
  have h := widen_move (hq c hc') (fun z => G z * G (widenTau (v-c) z))
    (fun z => widen_mul (hg z) (hg _))
  change |P.expect (fun z => A c z * G (widenTau (v-c) (widenTau c z))) -
    P.expect (fun z => G z * G (widenTau (v-c) z))| ≤ 1/W at h
  have he (z : ZMod p × ZMod p) : widenTau (v-c) (widenTau c z) = widenTau v z := by
    ext <;> simp only [widenTau] <;> abel
  simp_rw [he] at h
  exact sub_le_iff_le_add'.mp (le_trans (le_abs_self _) h)

theorem widen {W ρ : ℝ} (hW : 2 ≤ W) (hρ : 0 < ρ) (h1 : ρ ≤ 1) (ht : 16/W ≤ ρ^2)
    (f : ZMod p → ℝ) (e : ZMod p → ZMod p → ℝ) (hf : UnitFn f) (he : ∀ i, UnitFn (e i))
    (a : ZMod p) (B : Box p) (hB : B.cost (W^80))
    (hc : ρ ≤ B.ν.expect (fun u => (U p).expect (fun x => f (x-a-u) * f x * e u x))) :
    ∃ (V : Box p) (c : ZMod p), V.cost (W^900) ∧
      (∀ v ∈ V.ν.support, (B.ν.shift (v-c)).Close B.ν (2/W)) ∧
      ρ^2/4 + 1/W ≤ paired f e B V c := by
  obtain ⟨V, hV, hq⟩ := widen_box hW B hB
  let H := fun z : ZMod p × ZMod p => f (z.2-a-z.1)
  let G := fun z : ZMod p × ZMod p => f z.2 * e z.1 z.2
  have hτ (v : ZMod p) (z : ZMod p × ZMod p) : H (widenTau v z) = H z := by
    show f (z.2+v-a-(z.1+v)) = f (z.2-a-z.1)
    congr 1
    abel
  have h₀ : ρ ≤ (B.ν.prod (U p)).expect (fun z => H z * G z) := by
    rw [Law.expect_prod]
    simpa only [H, G, mul_assoc] using hc
  obtain ⟨c, hc', Hc⟩ := widen_gain hW hρ h1 ht B.ν V.ν hq H G (fun z => hf _)
    (fun z => widen_mul (hf _) (he _ _)) hτ h₀
  refine ⟨V, c, hV, fun v hv => widen_diff B.ν v c (hq v hv) (hq c hc'), Hc.trans_eq ?_⟩
  unfold paired
  refine V.ν.expect_congr fun v _ => ?_
  rw [Law.expect_prod]
  refine B.ν.expect_congr fun u _ => (U p).expect_congr fun x _ => ?_
  change f x * e u x * (f (x+(v-c)) * e (u+(v-c)) (x+(v-c))) = _
  rw [twin]
  ring

/- Two applications of Cauchy--Schwarz for bounded real inputs.
This is the three-direction step of Qiu, Hexagon 2612.03576v1, §3. -/

private theorem sq_translate (f : ZMod p → ℝ) (a : ZMod p) :
    (U p).expect (fun x => f (x+a)) = (U p).expect f := by
  rw [U, Law.expect_uniform, Law.expect_uniform]
  exact congrArg (_ * ·) (Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ => rfl)

private theorem sq_diff_neg (P : Law (ZMod p)) (f : ZMod p → ℝ) :
    (diffLaw P).expect (fun r => f (-r)) = (diffLaw P).expect f := by
  simp only [diffLaw, Law.expect_map, Law.expect_prod, neg_sub]
  exact P.expect_swap P (fun a b => f (b-a))

private theorem sq_double {α : Type} (P : Law α) (a : α → ℝ) :
    (P.expect a)^2 = P.expect (fun x => P.expect (fun y => a x * a y)) := by
  simp only [sq, Law.mul_expect, Law.expect_mul]

private theorem sq_remove {α : Type} (P : Law α) (a b : α → ℝ) (hb : UnitFn b) :
    (P.expect (fun x => a x * b x))^2 ≤ P.expect (fun x => (a x)^2) := by
  apply (P.sq_expect_le _).trans
  apply P.expect_mono
  intro x _
  rw [mul_pow]
  have he : b x ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
  exact mul_le_of_le_one_right (sq_nonneg _) he

private theorem sq_smooth_shift {K : Box p} {ε : ℝ} {g : ZMod p → ℝ}
    (h : Smooth K g ε) (w : ZMod p) : Smooth K (fun x => g (x+w)) ε := by
  intro t ht
  have hz := h t ht
  rw [← sq_translate _ w] at hz
  simpa only [add_right_comm _ t w] using hz

private def sq_avg (P : Law (ZMod p)) (a : ZMod p → ℝ) (x : ZMod p) :=
  P.expect (fun t => a (x-t))

private theorem sq_smooth (K : Box p) (a b : ZMod p → ℝ) {ε : ℝ} (ha : UnitFn a)
    (hs : Smooth K b ε) :
    (U p).expect (fun x => a x * b x) ≤
      (U p).expect (fun x => sq_avg K.ν a x * b x) + ε := by
  have h (t : ZMod p) (ht : t ∈ K.ν.support) :
      (U p).expect (fun x => a x * b x) - ε ≤ (U p).expect (fun x => a (x-t)*b x) := by
    rw [← sq_translate (fun x => a (x-t) * b x) t]
    simp only [add_sub_cancel_right]
    rw [sub_le_comm, ← Law.expect_sub]
    refine le_trans ?_ (hs _ (box_support K ht))
    apply Law.expect_mono
    intro x _
    rw [← mul_sub, abs_sub_comm]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (ha x))
  have hh := K.ν.le_expect h
  rw [K.ν.expect_swap (U p)] at hh
  simp only [Law.expect_mul] at hh
  exact sub_le_iff_le_add.mp hh

private theorem sq_open (P : Law (ZMod p)) (a : ZMod p → ℝ) :
    (U p).expect (fun x => (sq_avg P a x)^2) =
      (U p).expect (fun x => (diffLaw P).expect (fun r => a x * a (x+r))) := by
  simp only [sq_avg, sq_double, diffLaw, Law.expect_map, Law.expect_prod]
  rw [(U p).expect_swap P, (U p).expect_swap P]
  apply P.expect_congr
  intro t _
  rw [(U p).expect_swap P, (U p).expect_swap P]
  apply P.expect_congr
  intro s _
  rw [← sq_translate (fun x => a (x-t) * a (x-s)) t]
  simp only [add_sub_cancel_right, add_sub_assoc]

private def sq_arm (f : ZMod p → ℝ) (e : ZMod p → ZMod p → ℝ)
    (w u x r : ZMod p) : ℝ :=
  e u x * e u (x+r) * twin f w (x+r)

private def sq_pair (f : ZMod p → ℝ) (e : ZMod p → ZMod p → ℝ)
    (K : ZMod p → Box p) (B : Box p) (w x : ZMod p) : ℝ :=
  B.ν.expect fun u => (diffLaw (K (u+w)).ν).expect (sq_arm f e w u x)

private def sq_mid (f : ZMod p → ℝ) (e : ZMod p → ZMod p → ℝ)
    (K : ZMod p → Box p) (w u : ZMod p) : ℝ :=
  (U p).expect fun x => sq_avg (K (u+w)).ν (fun y => twin f w y * e u y) x *
    e (u+w) (x+w)

private theorem sq_twin {f : ZMod p → ℝ} (hf : UnitFn f) (w : ZMod p) :
    UnitFn (twin f w) := by
  intro x
  rw [twin, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hf _)).trans (hf _)

private theorem sq_mid_bound (f : ZMod p → ℝ) (e : ZMod p → ZMod p → ℝ)
    (he : ∀ u, UnitFn (e u)) (K : ZMod p → Box p) (B : Box p) (w : ZMod p) :
    (B.ν.expect (sq_mid f e K w))^2 ≤
      (U p).expect (fun x => sq_pair f e K B w x * twin f w x) := by
  apply (B.ν.sq_expect_le _).trans
  simp only [sq_pair, ← Law.expect_mul]
  rw [(U p).expect_swap B.ν]
  apply B.ν.expect_mono
  intro u _
  refine le_trans (sq_remove (U p) (sq_avg (K (u+w)).ν (fun y => twin f w y * e u y))
    (fun x => e (u+w) (x+w)) (fun _ => he _ _)) ?_
  rw [sq_open]
  apply (U p).expect_mono
  intro x _
  apply (diffLaw (K (u+w)).ν).expect_mono
  intro r _
  unfold sq_arm
  exact le_of_eq (by ring)

private theorem sq_product {α β : Type} (P : Law α) (Q : Law β) (a : α → ℝ) (b : β → ℝ) :
    P.expect a * Q.expect b = P.expect (fun x => Q.expect (fun y => a x * b y)) := by
  simp only [Law.mul_expect, Law.expect_mul]

private theorem sq_swap_arms (f : ZMod p → ℝ) (e : ZMod p → ZMod p → ℝ)
    (w u u' r s : ZMod p) :
    (U p).expect (fun x => sq_arm f e w u x (-r) * sq_arm f e w u' x s) =
      block f e w u u' r s := by
  rw [← sq_translate _ r, block]
  apply (U p).expect_congr
  intro x _
  simp only [sq_arm, add_neg_cancel_right]
  ring

private theorem sq_blocks (f : ZMod p → ℝ) (e : ZMod p → ZMod p → ℝ)
    (K : ZMod p → Box p) (B : Box p) (w : ZMod p) :
    (U p).expect (fun x => (sq_pair f e K B w x)^2) =
      B.ν.expect (fun u => B.ν.expect (fun u' =>
        (diffLaw (K (u+w)).ν).expect (fun r =>
          (diffLaw (K (u'+w)).ν).expect (fun s => block f e w u u' r s)))) := by
  simp only [sq_pair, sq_double, sq_product]
  rw [(U p).expect_swap B.ν]
  apply B.ν.expect_congr
  intro u _
  rw [(U p).expect_swap B.ν]
  apply B.ν.expect_congr
  intro u' _
  rw [(U p).expect_swap (diffLaw (K (u+w)).ν), ← sq_diff_neg (K (u+w)).ν]
  apply (diffLaw (K (u+w)).ν).expect_congr
  intro r _
  rw [(U p).expect_swap (diffLaw (K (u'+w)).ν)]
  apply (diffLaw (K (u'+w)).ν).expect_congr
  intro s _
  exact sq_swap_arms _ _ _ _ _ _ _

private theorem sq_lower {W σ : ℝ}
    (f : ZMod p → ℝ) (e : ZMod p → ZMod p → ℝ) (hf : UnitFn f)
    (he : ∀ u, UnitFn (e u)) (K : ZMod p → Box p)
    (hs : ∀ u, Smooth (K u) (e u) (1/W)) (B V : Box p) (c : ZMod p)
    (h : σ + 1/W ≤ paired f e B V c) :
    σ ≤ V.ν.expect (fun v => B.ν.expect (sq_mid f e K (v-c))) := by
  apply le_of_add_le_add_right (a := 1/W)
  refine h.trans ?_
  rw [← V.ν.expect_const (1/W), ← Law.expect_add]
  apply V.ν.expect_mono
  intro v _
  rw [← B.ν.expect_const (1/W), ← Law.expect_add]
  apply B.ν.expect_mono
  intro u _
  refine sq_smooth (K (u+(v-c))) (fun x => twin f (v-c) x * e u x)
    (fun x => e (u+(v-c)) (x+(v-c))) ?_ (sq_smooth_shift (hs _) _)
  intro x
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (he _ _)).trans (sq_twin hf _ _)

theorem square_two {W σ : ℝ} (_hW : 2 ≤ W) (hσ : 0 ≤ σ)
    (f : ZMod p → ℝ) (e : ZMod p → ZMod p → ℝ) (hf : UnitFn f)
    (he : ∀ u, UnitFn (e u)) (K : ZMod p → Box p)
    (hs : ∀ u, Smooth (K u) (e u) (1/W)) (B V : Box p) (c : ZMod p)
    (h : σ + 1/W ≤ paired f e B V c) : σ^4 ≤ doubled f e K B V c := by
  have hlo := sq_lower f e hf he K hs B V c h
  have hm : σ^2 ≤ V.ν.expect (fun v =>
      (U p).expect (fun x => sq_pair f e K B (v-c) x * twin f (v-c) x)) :=
    (pow_le_pow_left₀ hσ hlo 2).trans ((V.ν.sq_expect_le _).trans
      (V.ν.expect_mono fun v _ => sq_mid_bound f e he K B (v-c)))
  rw [show σ^4 = (σ^2)^2 by ring]
  apply (pow_le_pow_left₀ (sq_nonneg σ) hm 2).trans
  refine (V.ν.sq_expect_le _).trans ?_
  apply V.ν.expect_mono
  intro v _
  exact (sq_remove (U p) _ _ (sq_twin hf _)).trans_eq (sq_blocks f e K B (v-c))

/- Three output directions suffice. For the last two Cauchy steps only
the sum r+s of the difference samples must have common almost periods.
Maximizing in r at fixed sum avoids using conditional distributions. -/
namespace Finish

private theorem abm {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a*b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans ha

private theorem all_shift (f : ZMod p → ℝ) (t : ZMod p) :
    (U p).expect (fun x => f (x+t)) = (U p).expect f := by
  unfold U
  rw [Law.expect_uniform, Law.expect_uniform]
  congr 1
  exact Equiv.sum_comp (Equiv.addRight t) f

private theorem law_shift_diff {G : Type} [AddCommGroup G] (P : Law G) (t : G)
    {ε : ℝ} (h : (P.shift t).Close P ε) :
    ((diffLaw P).shift t).Close (diffLaw P) ε := by
  intro f hf
  have h' := h (fun x => P.expect fun y => f (x-y))
    (fun x => P.abs_expect_le_of_bound fun _ _ => hf _)
  rw [Law.expect_shift] at h'
  rw [Law.expect_shift, diffLaw, Law.expect_map, Law.expect_map, Law.expect_prod, Law.expect_prod]
  simpa only [sub_add_eq_add_sub] using h'

private theorem recombine {G : Type} [AddCommGroup G] (P Q : Law G) (f : G → ℝ) :
    (diffLaw P).expect (fun x => (diffLaw Q).expect fun y => f (x+y)) =
    (diffLaw (P.conv Q)).expect f := by
  simp only [diffLaw,Law.expect_map,Law.expect_prod,Law.expect_conv]
  apply P.expect_congr
  intro x _
  rw [Law.expect_swap P Q]
  apply Q.expect_congr
  intro y _
  apply P.expect_congr
  intro z _
  apply Q.expect_congr
  intro t _
  congr 1
  abel

private theorem largest {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∃ x, ∀ y, f y ≤ f x := by
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨x,fun y => hx y (Finset.mem_univ _)⟩

private theorem diff_to_max {G : Type} [AddCommGroup G] (P Q T : Law G)
    {ε : ℝ}
    (hh : ∀ t ∈ T.support, ((P.conv Q).shift t).Close (P.conv Q) ε)
    (f : G → G → ℝ) (g : G → ℝ)
    (hg : UnitFn g) (hf : ∀ x y, f x y ≤ g (x+y))
    (M : ℝ) (hM : ∀ b, T.expect (fun t => g (b+t)) ≤ M) :
    (diffLaw P).expect (fun x => (diffLaw Q).expect fun y => f x y) ≤ M + ε := by
  let A := diffLaw (P.conv Q)
  have h1 (t) (ht : t ∈ T.support) :
      A.expect g ≤ A.expect (fun x => g (x+t)) + ε := by
    have a := law_shift_diff (P.conv Q) t (hh t ht) g hg
    rw [Law.expect_shift] at a
    change |A.expect (fun x => g (x+t)) - A.expect g| ≤ ε at a
    linarith [(abs_le.mp a).1]
  calc
    _ ≤ (diffLaw P).expect (fun x => (diffLaw Q).expect fun y => g (x+y)) :=
      (diffLaw P).expect_mono fun x _ => (diffLaw Q).expect_mono fun y _ => hf x y
    _ = A.expect g := recombine P Q g
    _ ≤ T.expect (fun t => A.expect (fun x => g (x+t)) + ε) := T.le_expect h1
    _ = A.expect (fun x => T.expect fun t => g (x+t)) + ε := by
      rw [Law.expect_add, Law.expect_const, Law.expect_swap T A (fun t x => g (x+t))]
    _ ≤ M + ε := add_le_add (A.expect_le fun b _ => hM b) le_rfl

private def row (e : ZMod p → ZMod p → ℝ) (u u' r b x : ZMod p) : ℝ :=
  e u x * e u (x+r) * e u' (x+r) * e u' (x+b)

private theorem row_one {e : ZMod p → ZMod p → ℝ} (he : ∀ u, UnitFn (e u))
    (u u' r b x : ZMod p) : |row e u u' r b x| ≤ 1 :=
  abm (abm (abm (he u x) (he u _)) (he u' _)) (he u' _)

private theorem twin_one {f : ZMod p → ℝ} (hf : UnitFn f)
    (w x : ZMod p) : |twin f w x| ≤ 1 := abm (hf x) (hf _)

private theorem block_one {f : ZMod p → ℝ} {e : ZMod p → ZMod p → ℝ}
    (hf : UnitFn f) (he : ∀ u, UnitFn (e u))
    (w u u' r s : ZMod p) : |block f e w u u' r s| ≤ 1 := by
  apply (U p).abs_expect_le_of_bound
  intro x _
  rw [add_assoc x r s]
  exact abm (abm (twin_one hf w x) (twin_one hf w _)) (row_one he u u' r (r+s) x)

private def best {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) : α :=
  (largest f).choose

private theorem le_best {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) (x : α) :
    f x ≤ f (best f) := (largest f).choose_spec x

private def pickR (f : ZMod p → ℝ) (e : ZMod p → ZMod p → ℝ) (w u u' b : ZMod p) :=
  best (fun r => block f e w u u' r (b-r))

private def atSum (f : ZMod p → ℝ) (e : ZMod p → ZMod p → ℝ) (w u u' b : ZMod p) :=
  block f e w u u' (pickR f e w u u' b) (b-pickR f e w u u' b)

private def pickB (f : ZMod p → ℝ) (e : ZMod p → ZMod p → ℝ) (w u u' : ZMod p)
    (T : Box p) :=
  best (fun b => T.ν.expect fun t => atSum f e w u u' (b+t))

private def score (f : ZMod p → ℝ) (e : ZMod p → ZMod p → ℝ) (w u u' : ZMod p)
    (T : Box p) :=
  T.ν.expect fun t => atSum f e w u u' (pickB f e w u u' T+t)

private theorem move_one (f : ZMod p → ℝ) (e : ZMod p → ZMod p → ℝ)
    (hf : UnitFn f) (he : ∀ u, UnitFn (e u))
    (w u u' : ZMod p) (P Q : Law (ZMod p)) (T : Box p)
    {ε : ℝ} (hc : ∀ t, T.near t → ((P.conv Q).shift t).Close (P.conv Q) ε) :
    (diffLaw P).expect (fun r => (diffLaw Q).expect fun s => block f e w u u' r s) ≤
      score f e w u u' T + ε := by
  refine diff_to_max P Q T.ν (fun t ht => hc t (box_support T ht)) _
    (atSum f e w u u') (fun _ => block_one hf he ..) ?_ _ ?_
  · intro r s
    have a := le_best (fun z => block f e w u u' z (r+s-z)) r
    rw [add_sub_cancel_left] at a
    exact a
  · intro b
    exact le_best (fun a => T.ν.expect fun t => atSum f e w u u' (a+t)) b

private theorem close_two {α : Type} (P Q : Law α) : P.Close Q 2 := by
  intro f hf
  have hP := P.abs_expect_le_of_bound (f:=f) (r:=1) (fun a _ => hf a)
  have hQ := Q.abs_expect_le_of_bound (f:=f) (r:=1) (fun a _ => hf a)
  exact (abs_sub _ _).trans (by linarith)

private theorem bad_pairs {G : Type} [AddCommGroup G] (P : Law G)
    (w : G) (bad : G → G → Prop) {ε η : ℝ}
    (hm : P.expect (fun i => P.expect (fun j => if bad i j then 1 else 0)) ≤ ε)
    (hc : (P.shift w).Close P η) :
    P.expect (fun i => P.expect (fun j => if bad (i+w) (j+w) then 1 else 0)) ≤
    ε+(η+η) := by
  have h := (hc.prod hc) (fun a => if bad a.1 a.2 then 1 else 0)
    (fun a => by split <;> norm_num)
  simp only [Law.expect_prod, Law.expect_shift] at h
  exact le_trans (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) h))
    (add_le_add hm le_rfl)

private def gross (f : ZMod p → ℝ) (e : ZMod p → ZMod p → ℝ)
    (K : ZMod p → Box p) (w u u' : ZMod p) :=
  (diffLaw (K (u+w)).ν).expect fun r =>
    (diffLaw (K (u'+w)).ν).expect fun s => block f e w u u' r s

private theorem fee {W : ℝ} (hW : 2 ≤ W) :
    1/W^12 + 2*(1/W^12+(2/W+2/W)) ≤ 9/W := by
  have hpos : 0 < W := by linarith
  have h0 : 3*W ≤ W^12 := by
    have h : (3:ℝ) ≤ W^11 := (by norm_num : (3:ℝ) ≤ 2^11).trans
      (pow_le_pow_left₀ (by norm_num) hW _)
    simpa [pow_succ] using mul_le_mul_of_nonneg_right h hpos.le
  have h1 : 3/W^12 ≤ 1/W := (div_le_div_iff₀ (by positivity) hpos).mpr (by simpa)
  simp only [div_eq_mul_inv] at h1 ⊢
  linarith

private theorem move_mean (f : ZMod p → ℝ) (e : ZMod p → ZMod p → ℝ)
    (hf : UnitFn f) (he : ∀ u, UnitFn (e u))
    (K : ZMod p → Box p) (B T : Box p) (bad : ZMod p → ZMod p → Prop)
    {W : ℝ} (hW : 2 ≤ W)
    (hm : B.ν.expect (fun i => B.ν.expect (fun j => if bad i j then 1 else 0)) ≤ 1/W^12)
    (hok : ∀ i j, ¬ bad i j → ∀ x, T.near x →
      (((K i).ν.conv (K j).ν).shift x).Close ((K i).ν.conv (K j).ν) (1/W^12))
    (w : ZMod p) (hc : (B.ν.shift w).Close B.ν (2/W)) :
    B.ν.expect (fun u => B.ν.expect fun u' => gross f e K w u u') ≤
    B.ν.expect (fun u => B.ν.expect fun u' => score f e w u u' T) + 9/W := by
  have hp : 0 < W := by linarith
  have hpair (u u' : ZMod p) :
      gross f e K w u u' ≤ score f e w u u' T +
        (1/W^12 + 2*(if bad (u+w) (u'+w) then 1 else 0)) := by
    unfold gross
    apply move_one f e hf he
    intro t ht
    split
    · exact (close_two _ _).mono (by linarith [show 0 < 1/W^12 by positivity])
    · simpa using hok _ _ (by assumption) t ht
  have hall := B.ν.expect_mono (f:=fun u => B.ν.expect fun u' => gross f e K w u u')
    (fun u _ => B.ν.expect_mono (fun u' _ => hpair u u'))
  simp only [Law.expect_add, Law.expect_const, Law.mul_expect] at hall
  have hbad := bad_pairs B.ν w bad hm hc
  linarith [fee hW]

private theorem fixed_pair {W : ℝ} (hW : 2 ≤ W)
    (f : ZMod p → ℝ) (e : ZMod p → ZMod p → ℝ)
    (hf : UnitFn f) (he : ∀ u, UnitFn (e u))
    (K : ZMod p → Box p) (hk : ∀ u, (K u).cost (W^12))
    (B V : Box p) (c : ZMod p)
    (hb : ∀ v ∈ V.ν.support, (B.ν.shift (v-c)).Close B.ν (2/W)) :
    ∃ (T : Box p) (u u' : ZMod p), T.cost (W^2400) ∧
      doubled f e K B V c - 9/W ≤ V.ν.expect (fun v => score f e (v-c) u u' T) := by
  have hW' : 2 ≤ W^12 := hW.trans (by
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ W) (by decide : 1 ≤ 12))
  obtain ⟨T,bad,hT,hm,hok⟩ := common_box hW' B.ν K hk
  have h0 := V.ν.expect_mono (fun v hv => move_mean f e hf he K B T bad hW hm hok (v-c) (hb v hv))
  rw [Law.expect_add, Law.expect_const, Law.expect_swap V.ν B.ν
      (fun v u => B.ν.expect fun u' => score f e (v-c) u u' T)] at h0
  obtain ⟨u,_,hu⟩ := B.ν.exists_expect_le
    (fun u => V.ν.expect fun v => B.ν.expect fun u' => score f e (v-c) u u' T)
  have h1 := (sub_le_iff_le_add.mpr h0).trans hu
  rw [Law.expect_swap V.ν B.ν (fun v u' => score f e (v-c) u u' T)] at h1
  obtain ⟨u',_,hu'⟩ := B.ν.exists_expect_le (fun u' => V.ν.expect fun v => score f e (v-c) u u' T)
  rw [← pow_mul] at hT
  exact ⟨T,u,u',hT,h1.trans hu'⟩

private theorem bd_product {a b c d : ℝ} (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |a*b-c*d| ≤ |a-c|+|b-d| := by
  calc
    _ = |(a-c)*b+c*(b-d)| := by congr 1; ring
    _ ≤ |(a-c)*b| + |c*(b-d)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb)
        (mul_le_of_le_one_left (abs_nonneg _) hc)

private theorem smooth_mul {P : Box p} {f g : ZMod p → ℝ} {ε η : ℝ}
    (hf : UnitFn f) (hg : UnitFn g) (sf : Smooth P f ε) (sg : Smooth P g η) :
    Smooth P (fun x => f x * g x) (ε+η) := by
  intro t ht
  apply le_trans _ (add_le_add (sf t ht) (sg t ht))
  rw [← Law.expect_add]
  exact (U p).expect_mono (fun x _ => bd_product (hg _) (hf _))

private theorem smooth_shift {P : Box p} {f : ZMod p → ℝ} {ε : ℝ}
    (hf : Smooth P f ε) (r : ZMod p) : Smooth P (fun x => f (x+r)) ε := by
  intro t ht
  have h := hf t ht
  rw [← all_shift _ r] at h
  simp only [add_right_comm _ t r]
  exact h

private theorem smooth_row {e : ZMod p → ZMod p → ℝ} {u u' : ZMod p}
    {P : Box p} {W : ℝ} (he : ∀ u, UnitFn (e u)) (hu : Smooth P (e u) (1/W))
    (hu' : Smooth P (e u') (1/W)) (r b : ZMod p) :
    Smooth P (row e u u' r b) (4/W) := by
  have a := smooth_mul (he u) (fun _ => he u _) hu (smooth_shift hu r)
  have b1 := smooth_mul (fun _ => abm (he u _) (he u _)) (fun _ => he u' _)
    a (smooth_shift hu' r)
  rw [show (4:ℝ)/W = 1/W+1/W+1/W+1/W by ring]
  exact smooth_mul (fun _ => abm (abm (he u _) (he u _)) (he u' _))
    (fun _ => he u' _) b1 (smooth_shift hu' b)

private theorem phase_sub {S T : Finset (ZMod p)} (h : S ⊆ T) (x : ZMod p) :
    Box.phase S x ≤ Box.phase T x := by
  apply Finset.sup'_le
  intro a ha
  exact Finset.le_sup' (s:=insert 0 T) (fun i => ‖ZMod.stdAddChar (i*x)-1‖)
    (Finset.insert_subset_insert (0 : ZMod p) h ha)

private theorem refine_box {W : ℝ} (hW : 2 ≤ W) (A B : Box p)
    (ha : A.cost (W^12)) (hb : B.cost (W^12)) :
    ∃ P : Box p, P.cost (W^2400) ∧ (∀ t, P.near t → A.near t) ∧ (∀ t, P.near t → B.near t) := by
  have hw : 0 < W := by linarith
  have hw1 : 1 ≤ W := by linarith
  let P : Box p := ⟨A.Γ ∪ B.Γ,Real.exp (-(W^12)),Real.exp_pos _,
    Real.exp_le_one_iff.mpr (by simp [le_of_lt hw])⟩
  refine ⟨P,⟨?_,?_⟩,?_,?_⟩
  · calc
      _ ≤ (A.Γ.card : ℝ)+B.Γ.card := by
        change ((A.Γ ∪ B.Γ).card : ℝ) ≤ _
        exact_mod_cast Finset.card_union_le A.Γ B.Γ
      _ ≤ W^12 + W^12 := add_le_add ha.1 hb.1
      _ ≤ W^13 := by rw [pow_succ W 12,← two_mul,mul_comm]; gcongr
      _ ≤ _ := pow_le_pow_right₀ hw1 (by decide)
  · exact Real.exp_le_exp.mpr (neg_le_neg (pow_le_pow_right₀ hw1 (by decide : 12 ≤ 2400)))
  · exact fun t ht => (phase_sub (Finset.subset_union_left (s₂:=B.Γ)) t).trans
      ((show Box.phase P.Γ t ≤ P.w from ht).trans ha.2)
  · exact fun t ht => (phase_sub (Finset.subset_union_right (s₁:=A.Γ)) t).trans
      ((show Box.phase P.Γ t ≤ P.w from ht).trans hb.2)

private theorem avg_row {W : ℝ} (f : ZMod p → ℝ) (e : ZMod p → ZMod p → ℝ)
    (hf : UnitFn f) (he : ∀ u, UnitFn (e u)) (w u u' : ZMod p) (P : Box p)
    (hu : Smooth P (e u) (1/W)) (hu' : Smooth P (e u') (1/W))
    (b : ZMod p) :
    atSum f e w u u' b ≤ P.ν.expect (fun z =>
      (U p).expect fun x => twin f w x * twin f w (x+b) *
        row e u u' (pickR f e w u u' b) b (x+z)) + 4/W := by
  let r := pickR f e w u u' b
  let g := row e u u' r b
  let a (x) := twin f w x * twin f w (x+b)
  have eq : atSum f e w u u' b = (U p).expect (fun x => a x * g x) := by
    unfold atSum block
    apply (U p).expect_congr
    intro x _
    change twin f w x * twin f w (x+r+(b-r)) * _ = _
    rw [show x+r+(b-r) = x+b by abel]
    rfl
  rw [eq,← P.ν.expect_const (4/W),← Law.expect_add]
  apply P.ν.le_expect
  intro z hz
  apply sub_le_iff_le_add'.mp
  rw [← Law.expect_sub]
  apply le_trans _ (smooth_row he hu hu' r b z (box_support P hz))
  apply (U p).expect_mono
  intro x _
  change a x * g x - a x * g (x+z) ≤ |g (x+z)-g x|
  rw [← mul_sub,abs_sub_comm]
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abm (twin_one hf w x) (twin_one hf w _))

private theorem swap4 {A : Type} (V T P U' : Law A) (m : A → A → A → A → ℝ) :
    V.expect (fun v => T.expect fun t => P.expect fun z => U'.expect (m v t z)) =
    U'.expect (fun x => V.expect fun v => T.expect fun t => P.expect fun z => m v t z x) := by
  rw [Law.expect_swap U' V (fun x v => T.expect fun t => P.expect fun z => m v t z x)]
  apply V.expect_congr
  intro v _
  rw [Law.expect_swap U' T (fun x t => P.expect fun z => m v t z x)]
  apply T.expect_congr
  intro t _
  exact Law.expect_swap P U' (m v t)

private theorem realize {W : ℝ} (f : ZMod p → ℝ) (e : ZMod p → ZMod p → ℝ)
    (hf : UnitFn f) (he : ∀ u, UnitFn (e u)) (u u' c : ZMod p)
    (V T P : Box p) (hV : V.cost (W^2400)) (hT : T.cost (W^2400)) (hP : P.cost (W^2400))
    (hu : Smooth P (e u) (1/W)) (hu' : Smooth P (e u') (1/W)) :
    ∃ D : Dual p (W^2400), V.ν.expect (fun v => score f e (v-c) u u' T) - 4/W ≤
      (U p).expect (fun x => f x * D.eval x) := by
  let b (v : ZMod p) := pickB f e (v-c) u u' T
  let r (v t : ZMod p) := pickR f e (v-c) u u' (b v+t)
  let m (v t z x : ZMod p) := twin f (v-c) x * twin f (v-c) (x+(b v+t)) *
    row e u u' (r v t) (b v+t) (x+z)
  let D : Dual p (W^2400) :=
    ⟨V,T,P,hV,hT,hP,fun x _ _ => f (x-c),
      fun x v _ => twin f (v-c) (x+b v),fun x v t => row e u u' (r v t) (b v+t) x,
      fun _ _ _ => hf _,fun _ _ _ => twin_one hf ..,fun _ _ _ => row_one he ..⟩
  have bound (v : ZMod p) : score f e (v-c) u u' T ≤
      T.ν.expect (fun t => P.ν.expect fun z => (U p).expect (m v t z)) + 4/W := by
    rw [← T.ν.expect_const (4/W), ← Law.expect_add]
    unfold score
    apply T.ν.expect_mono
    intro t _
    exact avg_row f e hf he (v-c) u u' P hu hu' (b v+t)
  have h := V.ν.expect_mono (fun v _ => bound v)
  rw [Law.expect_add, Law.expect_const, swap4 V.ν T.ν P.ν (U p) m] at h
  refine ⟨D, (sub_le_iff_le_add.mpr h).trans_eq ?_⟩
  apply (U p).expect_congr
  intro x _
  dsimp only [Dual.eval,D]
  rw [← Law.mul_expect]
  apply V.ν.expect_congr
  intro v _
  rw [← Law.mul_expect]
  apply T.ν.expect_congr
  intro t _
  rw [← Law.mul_expect]
  apply P.ν.expect_congr
  intro z _
  dsimp only [m]
  rw [show x+(b v+t) = x+t+b v by abel, show x+v-c=x+(v-c) by abel]
  unfold twin
  ring

end Finish

open Finish in
theorem extract {W : ℝ} (hW : 2 ≤ W)
    (f : ZMod p → ℝ) (e : ZMod p → ZMod p → ℝ)
    (hf : UnitFn f) (he : ∀ u, UnitFn (e u))
    (K : ZMod p → Box p) (hk : ∀ u, (K u).cost (W^12))
    (hs : ∀ u, Smooth (K u) (e u) (1/W))
    (B V : Box p) (c : ZMod p) (hV : V.cost (W^900))
    (hb : ∀ v ∈ V.ν.support, (B.ν.shift (v-c)).Close B.ν (2/W)) :
    ∃ D : Dual p (W^2400), doubled f e K B V c - 13/W ≤ (U p).expect (fun y => f y * D.eval y) := by
  obtain ⟨T,u,u',hT,hpair⟩ := fixed_pair hW f e hf he K hk B V c hb
  obtain ⟨P,hP,hu,hu'⟩ := refine_box hW (K u) (K u') (hk u) (hk u')
  have hV' : V.cost (W^2400) := by
    have hm := pow_le_pow_right₀ (show 1 ≤ W by linarith) (by decide : 900 ≤ 2400)
    exact ⟨hV.1.trans hm,(Real.exp_le_exp.mpr (neg_le_neg hm)).trans hV.2⟩
  obtain ⟨D,hD⟩ := realize f e hf he u u' c V T P hV' hT hP
    (fun z hz => hs u z (hu z hz)) (fun z hz => hs u' z (hu' z hz))
  refine ⟨D,?_⟩
  rw [show (13:ℝ)/W = 9/W+4/W by ring, ← sub_sub]
  exact (sub_le_sub hpair le_rfl).trans hD

private theorem det_bigpow {R : ℝ} (h : 2 ≤ R) (k : ℕ) (hk : 1 ≤ k) : 2 ≤ R^k := by
  apply le_trans h
  simpa using pow_le_pow_right₀ (by linarith : 1 ≤ R) hk

private theorem det_cut {R τ : ℝ} (hR : 2 ≤ R) (hrt : 1 ≤ R*τ) :
    1/R^32 ≤ τ/4096 := by
  have hp : 0 < R := by linarith
  have ht : 0 < τ := pos_of_mul_pos_right (by linarith : 0 < R*τ) hp.le
  have hpow : (4096 : ℝ) ≤ R^31 :=
    (by norm_num : (4096:ℝ) ≤ 2^31).trans (pow_le_pow_left₀ (by norm_num) hR _)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  calc
    _ ≤ (R*τ)*R^31 := mul_le_mul hrt hpow (by norm_num) (by positivity)
    _ = _ := by ring

private theorem det_gain {M δ : ℝ} (hM : 2 ≤ M) (hδ : 1/M ≤ δ) (h1 : δ ≤ 1) :
    16/M^100 ≤ (δ^4 /16)^2 ∧
    δ^32/2^41 ≤ ((δ^4 /16)^2/4)^4 - 13/M^100 := by
  have hp : 0 < M := by linarith
  have hδp : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hg : 1 ≤ δ*M := (div_le_iff₀ hp).mp hδ
  have h32 := one_le_pow₀ hg (n:=32)
  rw [mul_pow] at h32
  have h68 : 16 * 2^41 ≤ M^68 :=
    (by norm_num : (16:ℝ)*2^41 ≤ 2^68).trans (pow_le_pow_left₀ (by norm_num) hM _)
  have hfull : 16 * 2^41 ≤ δ^32*M^100 := by
    calc
      _ ≤ 1*M^68 := by simpa
      _ ≤ (δ^32*M^32)*M^68 := mul_le_mul_of_nonneg_right h32 (by positivity)
      _ = _ := by ring
  have small : 16/M^100 ≤ δ^32/2^41 := (div_le_div_iff₀ (by positivity) (by positivity)).mpr hfull
  constructor
  · have hm := pow_le_pow_of_le_one hδp.le h1 (by decide : 8 ≤ 32)
    calc
      _ ≤ δ^32/2^41 := small
      _ ≤ δ^8/2^41 := div_le_div_of_nonneg_right hm (by positivity)
      _ ≤ _ := by nlinarith [show 0 ≤ δ^8 by positivity]
  · have hh : 13/M^100 ≤ 16/M^100 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith [show ((δ^4 /16)^2/4)^4 = 2*(δ^32/2^41) by ring]

private theorem det_threshold {τ : ℝ} (ht : 0 < τ) (h1 : τ ≤ 1) :
    (τ/2)^(32*100*2400*12:ℕ) ≤ (τ/4096)^32/2^41 := by
  calc
    _ ≤ (τ/2)^425 := pow_le_pow_of_le_one (by positivity) (by linarith) (by decide)
    _ = τ^425 / 2^425 := div_pow .. 
    _ ≤ τ^32 / 2^425 := div_le_div_of_nonneg_right
      (pow_le_pow_of_le_one ht.le h1 (by decide : 32 ≤ 425)) (by positivity)
    _ = _ := by
      rw [show (425:ℕ) = 12 * 32 + 41 by decide, pow_add, pow_mul,
        show (2:ℝ)^12 = 4096 by norm_num, div_pow, div_div]

private theorem det_core {M δ : ℝ} (hM : 2 ≤ M) (hδ : 1/M ≤ δ) (h1 : δ ≤ 1)
    (A : Finset (ZMod p)) (ha : A.Nonempty) (hd : Real.exp (-M) * p ≤ (A.card : ℝ))
    (a : ZMod p) (ha0 : a ≠ 0) (f g h : ZMod p → ℝ)
    (hf : UnitFn f) (hg : UnitFn g) (hh : UnitFn h)
    (hc : ∀ u ∈ A, δ ≤ (U p).expect (fun y => f y * g (y+a*u) * h (y+u))) :
    ∃ D : Dual p ((M^100)^2400), δ^32/2^41 ≤ (U p).expect (fun y => f y * D.eval y) := by
  have hW := det_bigpow hM 100 (by decide)
  have hm : 0 < M := by linarith
  have hd' : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hr : δ^4/16 ≤ 1 := by linarith [pow_le_one₀ hd'.le h1 (n:=4)]
  obtain ⟨ht, ht'⟩ := det_gain hM hδ h1
  obtain ⟨h₀,B,K,e,hB,hK,he,hs,he'⟩ := first_step hM hδ h1 A ha hd a ha0 f g h hf hg hh hc
  obtain ⟨V,c,hV,hb,hpair⟩ := widen hW (by positivity) hr ht f e hf he h₀ B hB he'
  have hsq := square_two hW (by positivity) f e hf he K hs B V c hpair
  obtain ⟨D,hD⟩ := extract hW f e hf he K hK hs B V c hV hb
  exact ⟨D,ht'.trans ((sub_le_sub hsq le_rfl).trans hD)⟩

end Detect

open Detect in
theorem local_detect : LocalDetection := by
  refine ⟨32*100*2400*12, by decide, ?_⟩
  intro R τ hR hrt ht j base N hN hN' f i hi hk J hbad
  obtain ⟨p,hp,H⟩ := crop hR hrt ht j base N hN hN' f i hi hk hbad
  obtain ⟨A,a,F,G,H',ha,hd,hcnt,ha0,_,hf,hg,hh,hc⟩ := H
  obtain ⟨hc',hr⟩ := hc
  have hM := det_bigpow hR 32 (by decide)
  have ht0 : 0 < τ := pos_of_mul_pos_right (by linarith : 0 < R*τ) (by linarith)
  obtain ⟨D,hD⟩ := det_core hM (det_cut hR hrt) (by linarith) A ha hd a ha0 F G H' hf hg hh hc'
  have hcost := to_atom (det_bigpow (det_bigpow hM 100 (by decide)) 2400 (by decide)) D
  refine ⟨fun z : ℤ => D.eval (z : ZMod p), ?_, ?_⟩
  · simp only [pow_mul]
    exact hcost
  · dsimp only
    have ht' := (det_threshold ht0 ht).trans hD
    have hb := mul_le_mul ht' hcnt (by positivity) ((by positivity : 0 ≤ (τ/2)^(32*100*2400*12:ℕ)).trans ht')
    simp only [Int.cast_natCast]
    rw [← hr D.eval, mul_comm (2*(p:ℝ))]
    exact hb

namespace Detect

end Detect

end Triple
