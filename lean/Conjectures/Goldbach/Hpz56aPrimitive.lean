import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.ModEq
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma


private def scaleInt (L a : ℕ) : ℤ →+ ZMod L where
  toFun z := (z:ZMod L)*(a:ZMod L)
  map_zero' := by simp
  map_add' x y := by simp [add_mul]

private def scaleGrid (d L a : ℕ) (h : d*a=L) : ZMod d →+ ZMod L :=
  ZMod.lift d ⟨scaleInt L a,by
    change (((d:ℤ):ZMod L)*(a:ZMod L))=0
    rw [Int.cast_natCast]
    rw [← Nat.cast_mul,h,ZMod.natCast_self]⟩

private theorem scaleGrid_int (d L a : ℕ) (h : d*a=L) (z : ℤ) :
    scaleGrid d L a h (z:ZMod d) = (z:ZMod L)*(a:ZMod L) := by
  rw [scaleGrid,ZMod.lift_coe]
  rfl

private def diffGrid (d e D E L : ℕ) (hd : d*E=L) (he : e*D=L) :
    (ZMod d × ZMod e) →+ ZMod L where
  toFun p := scaleGrid d L E hd p.1 - scaleGrid e L D he p.2
  map_zero' := by simp
  map_add' p q := by simp [add_sub_add_comm]

private theorem diffGrid_int (d e D E L : ℕ) (hd : d*E=L) (he : e*D=L) (x y : ℤ) :
    diffGrid d e D E L hd he ((x:ZMod d),(y:ZMod e)) =
      (x:ZMod L)*(E:ZMod L)-(y:ZMod L)*(D:ZMod L) := by
  change scaleGrid _ _ _ _ (x:ZMod d)-scaleGrid _ _ _ _ (y:ZMod e)=_
  rw [scaleGrid_int,scaleGrid_int]

private theorem diffGrid_surjective (d e D E L : ℕ) (hd : d*E=L) (he : e*D=L)
    (hDE : Nat.Coprime D E) : Function.Surjective (diffGrid d e D E L hd he) := by
  intro z
  obtain ⟨c,rfl⟩ := ZMod.intCast_surjective z
  let x := Nat.gcdA E D
  let y := Nat.gcdB E D
  have hxy : (E:ℤ)*x+(D:ℤ)*y=1 := by
    rw [← Nat.gcd_eq_gcd_ab, hDE.symm.gcd_eq_one, Nat.cast_one]
  refine ⟨(((c*x:ℤ):ZMod d),((-c*y:ℤ):ZMod e)),?_⟩
  rw [diffGrid_int]
  have HI := congrArg (fun i : ℤ => (i:ZMod L)) hxy
  push_cast at HI ⊢
  calc
    _ = (c:ZMod L)*((E:ZMod L)*(x:ZMod L)+(D:ZMod L)*(y:ZMod L)) := by ring
    _ = _ := by rw [HI,mul_one]

private theorem count_diffGrid (d e D E L g : ℕ) [NeZero d] [NeZero e] [NeZero L]
    (hd : d*E=L) (he : e*D=L) (hDE : Nat.Coprime D E) (hprod : g*L=d*e) (z : ZMod L) :
    ((Finset.univ : Finset (ZMod d × ZMod e)).filter
      (fun p => diffGrid d e D E L hd he p=z)).card = g := by
  classical
  let f := diffGrid d e D E L hd he
  have hsurj := diffGrid_surjective d e D E L hd he hDE
  have hc := AddSubgroup.card_ker_mul_card_of_surjective hsurj
  simp only [Nat.card_prod, Nat.card_zmod] at hc
  have hker : Nat.card f.ker = g := Nat.eq_of_mul_eq_mul_right (NeZero.pos L) (hc.trans hprod.symm)
  change ((Finset.univ : Finset (ZMod d × ZMod e)).filter (fun p => f p=z)).card = _
  rw [AddMonoidHom.card_fiber_eq_of_mem_range f (hsurj z) (hsurj 0), ← hker]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

private theorem nat_count_diffGrid (d e D E L g h : ℕ) [NeZero d] [NeZero e] [NeZero L]
    (hd : d*E=L) (he : e*D=L) (hDE : Nat.Coprime D E) (hprod : g*L=d*e) :
    (((Finset.range d).product (Finset.range e)).filter
      (fun p : ℕ × ℕ => p.1*E ≡ p.2*D+h [MOD L])).card = g := by
  classical
  let f := diffGrid d e D E L hd he
  have hEq (p : ℕ × ℕ) : f ((p.1:ZMod d),(p.2:ZMod e))=(h:ZMod L) ↔
      p.1*E ≡ p.2*D+h [MOD L] := by
    have hh := diffGrid_int d e D E L hd he (p.1:ℤ) (p.2:ℤ)
    push_cast at hh
    change diffGrid d e D E L hd he ((p.1:ZMod d),(p.2:ZMod e))=(h:ZMod L) ↔ _
    rw [hh,sub_eq_iff_eq_add]
    rw [add_comm (h:ZMod L), ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff]
  rw [← count_diffGrid d e D E L g hd he hDE hprod (h:ZMod L)]
  change _ = ((Finset.univ : Finset (ZMod d × ZMod e)).filter (fun p => f p=(h:ZMod L))).card
  refine Finset.card_bij (fun p _ => ((p.1:ZMod d),(p.2:ZMod e))) ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hEq p).mpr (Finset.mem_filter.mp hp).2⟩
  · intro p hp q hq hE
    obtain ⟨hp₁,hp₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    obtain ⟨hq₁,hq₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
    apply Prod.ext
    · have hk := (ZMod.natCast_eq_natCast_iff _ _ d).mp (congrArg Prod.fst hE)
      exact hk.eq_of_lt_of_lt (Finset.mem_range.mp hp₁) (Finset.mem_range.mp hq₁)
    · have hk := (ZMod.natCast_eq_natCast_iff _ _ e).mp (congrArg Prod.snd hE)
      exact hk.eq_of_lt_of_lt (Finset.mem_range.mp hp₂) (Finset.mem_range.mp hq₂)
  · intro p hp
    let q : ℕ × ℕ := (p.1.val,p.2.val)
    have hpq : ((q.1:ZMod d),(q.2:ZMod e)) = p :=
      Prod.ext (ZMod.natCast_zmod_val _) (ZMod.natCast_zmod_val _)
    refine ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,(hEq q).mp ?_⟩,hpq⟩
    · exact Finset.mem_range.mpr (ZMod.val_lt p.1)
    · exact Finset.mem_range.mpr (ZMod.val_lt p.2)
    · rw [hpq]; exact (Finset.mem_filter.mp hp).2

private theorem uncut_grid_count (d e b w : ℕ) (hd : 0<d) (he : 0<e) (hb : 0<b)
    (hwb : Nat.Coprime w b) :
    (((Finset.range d).product (Finset.range e)).filter (fun p : ℕ × ℕ =>
      p.1*e*b ≡ p.2*d*b+w*d*e [MOD d*e*b])).card =
      if b ∣ Nat.lcm d e then Nat.gcd d e else 0 := by
  classical
  let g := Nat.gcd d e
  let L := Nat.lcm d e
  let D := d/g
  let E := e/g
  have hg : 0<g := Nat.gcd_pos_of_pos_right d he
  have hprod : g*L=d*e := Nat.gcd_mul_lcm d e
  have hD : g*D=d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)
  have hE : g*E=e := Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)
  have hdE : d*E=L := by
    apply Nat.eq_of_mul_eq_mul_left hg
    calc
      g*(d*E)=d*(g*E) := by ring
      _=g*L := by rw [hE,hprod]
  have heD : e*D=L := by
    apply Nat.eq_of_mul_eq_mul_left hg
    calc
      g*(e*D)=e*(g*D) := by ring
      _=g*L := by rw [hD,hprod,mul_comm]
  have hs : d*e*b=(g*b)*L := by rw [← hprod]; ring
  have hp1 (p : ℕ × ℕ) : p.1*e*b=(g*b)*(p.1*E) := calc
    _ = p.1*(g*E)*b := by rw [hE]
    _ = _ := by ring
  have hp2 (p : ℕ × ℕ) : p.2*d*b=(g*b)*(p.2*D) := calc
    _ = p.2*(g*D)*b := by rw [hD]
    _ = _ := by ring
  have hstep : w*d*e = g*(w*L) := by rw [mul_assoc w d e, ← hprod]; ring
  by_cases hL : b∣L
  · have hgB := Nat.mul_pos hg hb
    have hLpos : 0<L := Nat.lcm_pos hd he
    let _ : NeZero d := ⟨hd.ne'⟩
    let _ : NeZero e := ⟨he.ne'⟩
    let _ : NeZero L := ⟨hLpos.ne'⟩
    change _ = if b∣L then g else 0
    rw [ite_eq_left hL]
    obtain ⟨c,hc⟩ := hL
    have hc' : w*d*e=(g*b)*(w*c) := by rw [hstep,hc]; ring
    have hF : ((Finset.range d).product (Finset.range e)).filter (fun p : ℕ × ℕ =>
        p.1*e*b ≡ p.2*d*b+w*d*e [MOD d*e*b]) =
        ((Finset.range d).product (Finset.range e)).filter (fun p : ℕ × ℕ =>
          p.1*E ≡ p.2*D+w*c [MOD L]) := by
      ext p
      simp only [Finset.mem_filter,hp1 p,hp2 p,hc',hs,← mul_add]
      exact and_congr_right (fun _ => Nat.ModEq.mul_left_cancel_iff' hgB.ne')
    rw [hF]
    exact nat_count_diffGrid d e D E L g (w*c) hdE heD
      (Nat.coprime_div_gcd_div_gcd hg) hprod
  · change _ = if b∣L then g else 0
    rw [ite_eq_right hL]
    apply Finset.card_eq_zero.mpr
    ext p
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨_,hm⟩
      rw [hp1 p,hp2 p,hstep,hs] at hm
      have hmdiv : g*b ∣ (g*b)*(p.2*D)+g*(w*L) :=
        (hm.dvd_iff (dvd_mul_right (g*b) L)).mp (dvd_mul_right _ _)
      have hR : g*b ∣ g*(w*L) :=
        (Nat.dvd_add_iff_right (dvd_mul_right (g*b) (p.2*D))).mpr hmdiv
      have hR' := Nat.dvd_of_mul_dvd_mul_left hg hR
      exact (hL (hwb.symm.dvd_of_dvd_mul_left hR')).elim
    · simp


open scoped BigOperators

private theorem divisor_complement_mem {d a : ℕ} (ha : a ∈ d.divisors) : d/a ∈ d.divisors := by
  obtain ⟨h₁,h₂⟩ := Nat.mem_divisors.mp ha
  exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd h₁,h₂⟩

private theorem integer_coprime_indicator (d p : ℕ) (hd : 0 < d) (M : ℕ → ℤ)
    (hM : ∀ n : ℕ, 0<n → (∑ a ∈ n.divisors, M a) = if n=1 then 1 else 0) :
    (∑ a ∈ d.divisors, if (d/a) ∣ p then M (d/a) else 0) =
      if Nat.Coprime p d then 1 else 0 := by
  classical
  have he : (∑ a ∈ d.divisors, if (d/a) ∣ p then M (d/a) else 0) =
      ∑ a ∈ d.divisors, if a ∣ p then M a else 0 := by
    refine Finset.sum_bij (fun a _ => d/a) (fun _ ha => divisor_complement_mem ha) ?_ ?_ ?_
    · intro a ha c hc h
      have h₁ := Nat.div_div_self (Nat.dvd_of_mem_divisors ha) hd.ne'
      have h₂ := Nat.div_div_self (Nat.dvd_of_mem_divisors hc) hd.ne'
      rw [← h₁, h, h₂]
    · intro a ha
      exact ⟨d/a, divisor_complement_mem ha,
        Nat.div_div_self (Nat.dvd_of_mem_divisors ha) hd.ne'⟩
    · intro a ha
      rfl
  have hf : d.divisors.filter (fun a => a ∣ p) = (Nat.gcd p d).divisors := by
    ext a
    simp [Nat.mem_divisors, ne_of_gt hd, ne_of_gt (Nat.gcd_pos_of_pos_right p hd),
      Nat.dvd_gcd_iff, and_comm]
  rw [he,← Finset.sum_filter,hf,hM _ (Nat.gcd_pos_of_pos_right p hd)]

private def gridMatch (d e b w : ℕ) (p : ℕ × ℕ) : Prop :=
  p.1*e*b ≡ p.2*d*b+w*d*e [MOD d*e*b]

private instance gridMatchDecidable (d e b w : ℕ) (p : ℕ × ℕ) :
    Decidable (gridMatch d e b w p) := by
  unfold gridMatch
  infer_instance

private theorem match_scale (a c u v b w i j : ℕ) (hu : 0<u) (hv : 0<v) :
    gridMatch (a*u) (c*v) b w (i*u,j*v) ↔ gridMatch a c b w (i,j) := by
  unfold gridMatch
  rw [show a*u*(c*v)*b = (u*v)*(a*c*b) by ring,
      show i*u*(c*v)*b = (u*v)*(i*c*b) by ring,
      show j*v*(a*u)*b+w*(a*u)*(c*v) = (u*v)*(j*a*b+w*a*c) by ring]
  exact Nat.ModEq.mul_left_cancel_iff' (Nat.mul_pos hu hv).ne'

private theorem scale_card (a c u v b w : ℕ) (hu : 0<u) (hv : 0<v) :
    (((Finset.range (a*u)).product (Finset.range (c*v))).filter
      (fun p : ℕ × ℕ => u∣p.1 ∧ v∣p.2 ∧ gridMatch (a*u) (c*v) b w p)).card =
    (((Finset.range a).product (Finset.range c)).filter (gridMatch a c b w)).card := by
  classical
  symm
  refine Finset.card_bij (fun p _ => (p.1*u,p.2*v)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hr,hg⟩ := Finset.mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hr
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨?_,?_⟩,dvd_mul_left _ _,dvd_mul_left _ _,?_⟩
    · exact Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp h₁) hu)
    · exact Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp h₂) hv)
    · exact (match_scale a c u v b w _ _ hu hv).mpr hg
  · intro p _ q _ he
    apply Prod.ext
    · exact Nat.eq_of_mul_eq_mul_right hu (congrArg Prod.fst he)
    · exact Nat.eq_of_mul_eq_mul_right hv (congrArg Prod.snd he)
  · intro p hp
    obtain ⟨hr,h₁,h₂,hg⟩ := Finset.mem_filter.mp hp
    obtain ⟨hip,hjp⟩ := Finset.mem_product.mp hr
    obtain ⟨i,hi⟩ := h₁
    obtain ⟨j,hj⟩ := h₂
    have hp' : (i*u,j*v)=p := Prod.ext (by simpa [mul_comm] using hi.symm)
      (by simpa [mul_comm] using hj.symm)
    refine ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩,hp'⟩
    · apply Finset.mem_range.mpr
      have hh := Finset.mem_range.mp hip
      rw [hi,mul_comm u i] at hh
      exact Nat.lt_of_mul_lt_mul_right hh
    · apply Finset.mem_range.mpr
      have hh := Finset.mem_range.mp hjp
      rw [hj,mul_comm v j] at hh
      exact Nat.lt_of_mul_lt_mul_right hh
    · exact (match_scale a c u v b w i j hu hv).mp (by rw [hp']; exact hg)


private theorem weighted_fibre_commute
    {A B C : Type*} (I : Finset A) (J : Finset B) (K : Finset C) (W : A → B → C → ℤ) :
    (∑ a ∈ I, ∑ b ∈ J, ∑ c ∈ K, W a b c) =
      ∑ b ∈ J, ∑ c ∈ K, ∑ a ∈ I, W a b c := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  exact Finset.sum_comm

private theorem primitive_grid_sum (d e b w : ℕ) (hd : 0<d) (he : 0<e) (hb : 0<b)
    (hwb : Nat.Coprime w b) (M : ℕ → ℤ)
    (hM : ∀ n : ℕ, 0<n → (∑ a ∈ n.divisors, M a) = if n=1 then 1 else 0) :
    let P := (Finset.range d).product (Finset.range e)
    let S := P.filter (fun p => Nat.Coprime p.1 d ∧ Nat.Coprime p.2 e ∧ gridMatch d e b w p)
    (S.card:ℤ) = ∑ a ∈ d.divisors, ∑ c ∈ e.divisors,
      if b∣Nat.lcm a c then M (d/a)*M (e/c)*(Nat.gcd a c:ℤ) else 0 := by
  classical
  let P := (Finset.range d).product (Finset.range e)
  let J := P.filter (gridMatch d e b w)
  let S := P.filter (fun p => Nat.Coprime p.1 d ∧ Nat.Coprime p.2 e ∧ gridMatch d e b w p)
  let T : (ℕ × ℕ) → ℕ → ℕ → ℤ := fun p a c =>
    if d/a∣p.1 ∧ e/c∣p.2 then M (d/a)*M (e/c) else 0
  change (S.card:ℤ)=_
  have hS : S=J.filter (fun p => Nat.Coprime p.1 d ∧ Nat.Coprime p.2 e) := by
    ext p
    simp [S,J,and_comm,and_left_comm,and_assoc]
  have hPoint (p : ℕ × ℕ) :
      (if Nat.Coprime p.1 d ∧ Nat.Coprime p.2 e then (1:ℤ) else 0) =
        ∑ a ∈ d.divisors, ∑ c ∈ e.divisors, T p a c := by
    have hcd := integer_coprime_indicator d p.1 hd M hM
    have hce := integer_coprime_indicator e p.2 he M hM
    calc
      _ = (if Nat.Coprime p.1 d then (1:ℤ) else 0) *
          (if Nat.Coprime p.2 e then (1:ℤ) else 0) := by
        by_cases h₁ : Nat.Coprime p.1 d
        · by_cases h₂ : Nat.Coprime p.2 e
          · rw [ite_eq_left ⟨h₁,h₂⟩, ite_eq_left h₁, ite_eq_left h₂, mul_one]
          · rw [ite_eq_right (fun h => h₂ h.2), ite_eq_right h₂, mul_zero]
        · rw [ite_eq_right (fun h => h₁ h.1), ite_eq_right h₁, zero_mul]
      _ = _ := by
        rw [← hcd, ← hce, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        by_cases h₁ : d/a∣p.1 <;> by_cases h₂ : e/c∣p.2 <;> simp [T,h₁,h₂]
  calc
    (S.card:ℤ) = ∑ p ∈ J, if Nat.Coprime p.1 d ∧ Nat.Coprime p.2 e then (1:ℤ) else 0 := by
      rw [hS,← Finset.sum_filter]
      simp
    _ = ∑ p ∈ J, ∑ a ∈ d.divisors, ∑ c ∈ e.divisors, T p a c := by
      exact Finset.sum_congr rfl (fun p _ => hPoint p)
    _ = ∑ a ∈ d.divisors, ∑ c ∈ e.divisors, ∑ p ∈ J, T p a c :=
      weighted_fibre_commute J d.divisors e.divisors T
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro c hc
      have hdvd := Nat.dvd_of_mem_divisors ha
      have hevd := Nat.dvd_of_mem_divisors hc
      have ha0 := Nat.pos_of_mem_divisors ha
      have hc0 := Nat.pos_of_mem_divisors hc
      have hd' : a*(d/a)=d := Nat.mul_div_cancel' hdvd
      have he' : c*(e/c)=e := Nat.mul_div_cancel' hevd
      have hu : 0<d/a := Nat.div_pos (Nat.le_of_dvd hd hdvd) ha0
      have hv : 0<e/c := Nat.div_pos (Nat.le_of_dvd he hevd) hc0
      have hs := scale_card a c (d/a) (e/c) b w hu hv
      rw [hd',he'] at hs
      let K := J.filter (fun p : ℕ × ℕ => d/a∣p.1 ∧ e/c∣p.2)
      have hf : K=P.filter (fun p : ℕ × ℕ => d/a∣p.1 ∧ e/c∣p.2 ∧ gridMatch d e b w p) := by
        ext p
        simp [K,J,and_comm,and_left_comm,and_assoc]
      have hcount : K.card = if b∣Nat.lcm a c then Nat.gcd a c else 0 := by
        rw [hf]
        change _ = _
        rw [hs]
        exact uncut_grid_count a c b w ha0 hc0 hb hwb
      simp only [T,← Finset.sum_filter]
      change (∑ _ ∈ K, M (d/a)*M (e/c)) = _
      rw [Finset.sum_const, hcount]
      by_cases hbL : b∣Nat.lcm a c <;> simp [hbL,mul_comm,mul_assoc]

theorem Conjectures.Goldbach.Hpz56aPrimitive : (by
  classical
  exact
    ∀ (d e b w : ℕ), 0 < d → 0 < e → 0 < b → Nat.Coprime w b →
      let P := (Finset.range d).product (Finset.range e)
      let S := P.filter (fun p => Nat.Coprime p.1 d ∧ Nat.Coprime p.2 e ∧
        (p.1 * e * b) % (d*e*b) = (p.2 * d * b + w*d*e) % (d*e*b))
      ∀ M : ℕ → ℤ, (∀ n : ℕ, 0 < n → (∑ a ∈ n.divisors, M a) = if n = 1 then 1 else 0) →
        (S.card : ℤ) = ∑ a ∈ d.divisors, ∑ c ∈ e.divisors,
          if b ∣ Nat.lcm a c then M (d/a) * M (e/c) * (Nat.gcd a c : ℤ) else 0) := by
  classical
  intro d e b w hd he hb hwb
  intro P S M hM
  exact primitive_grid_sum d e b w hd he hb hwb M hM
