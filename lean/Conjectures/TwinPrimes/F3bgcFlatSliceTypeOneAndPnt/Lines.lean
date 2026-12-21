import Conjectures.TwinPrimes.F3bgcFlatSliceTypeOneAndPnt.Content

/-
SPDX-License-Identifier: Apache-2.0
Short-line estimates for both arithmetic weights. All line averages
are taken over full vector spaces, including after the content split.
-/

open Polynomial Finset EEJ
open scoped Classical
noncomputable section
namespace FlatThree

variable {n k H r D h : ℕ} {f : FlatThree.Frame} {p : Pt} {Q E l g c a b : R}

theorem vLift (hb : b ∈ V a.natDegree) (ha : a.natDegree ≤ H)
    (hc : c ∈ V (H-a.natDegree)) : b+a*c ∈ V H :=
  vAdd (vMono hb ha) (vMul le_rfl hc (by omega))

theorem sum_vLift (hn : a ≠ 0) (ha : a.natDegree ≤ H) (F : R → ℝ) :
    ∑ u ∈ V H, F u = ∑ b ∈ V a.natDegree, ∑ c ∈ V (H-a.natDegree), F (b+a*c) := by
  let U := V a.natDegree ×ˢ V (H-a.natDegree)
  let L := fun u : Pt => u.1 + a*u.2
  have hi : Set.InjOn L (U : Set Pt) := by
    intro u hu v hv he
    have hb : u.1 = v.1 := by
      apply sub_smol (d := a) _ (mem_product.mp hu).1 (mem_product.mp hv).1
      exact ⟨v.2-u.2,by unfold L at he; linear_combination he⟩
    unfold L at he
    rw [hb] at he
    exact Prod.ext hb (mul_left_cancel₀ hn (add_left_cancel he))
  have he : U.image L = V H := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_) ?_
    · exact fun u hu => vLift (mem_product.mp hu).1 ha (mem_product.mp hu).2
    · rw [card_image_of_injOn hi]
      unfold U
      rw [card_product,vCard,vCard,vCard,← pow_add,Nat.add_sub_of_le ha]
  rw [← he,sum_image hi]
  unfold U L
  rw [sum_product]

theorem jc_mod (hQ : Q ≠ 0) (h : Q ∣ a-b) : Jc a Q = Jc b Q := by
  obtain ⟨t,ht⟩ := h
  rw [show a = b+Q*t by linear_combination ht,J_add_mul hQ]

theorem residue_inverse (hm : Q.Monic) (hc : IsCoprime Q g) (a : R) :
    ∃ c ∈ V Q.natDegree, Q ∣ a-g*c := by
  obtain ⟨u,v,hu⟩ := hc
  refine ⟨v*a % Q,vMod hm _,?_⟩
  obtain ⟨t,ht⟩ := sub_mod_dvd (v*a) Q
  exact ⟨u*a+g*t,by linear_combination -a * hu + g * ht⟩

theorem Jc_line (hn : Q ≠ 0) (he : E ≠ 0) (hc : Q ∣ a-g*E*c) (v : R) :
    Jc (a+g*E*v) (Q*E) = (Jc (g*E) Q * Jc a E) * Jc (c+v) Q := by
  rw [J_mul_right hn he,jc_mod (b := g*E*(c+v)) hn
    (by rw [show a+g*E*v-g*E*(c+v) = a-g*E*c by ring]; exact hc),J_mul_left hn,
    show a+g*E*v = a+E*(g*v) by ring,J_add_mul he]
  ring

theorem Jc_small (a b : R) : |(Jc a b : ℝ)| ≤ 1 := by
  have hh : |Jc a b| ≤ 1 := chi_small _
  exact_mod_cast hh

theorem prod_small {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right ha (abs_nonneg b)).trans (by rw [one_mul]; exact hb)

def move (f : FlatThree.Frame) (p : Pt) (b : R) := p + scale b f.w
def red (f : FlatThree.Frame) (p : Pt) (l b : R) := part l (move f p b)
def lineTerm (f : FlatThree.Frame) (p : Pt) (l b : R) := branch f (move f p b) l

structure Line (n H : ℕ) (f : FlatThree.Frame) (p : Pt) : Prop where
  yn : f.y p ≠ 0
  stable : ¬ unstable H f p
  mon : ∀ b ∈ V H, G (move f p b) ∈ M n

theorem common_move (hl : l ∣ f.y p) (h : l ∣ f.x p + f.g*b) :
    l ∣ common (move f p b) := by
  rw [common_coord f,move,f.x_shift,f.y_shift]
  exact ⟨h,hl⟩

theorem Line.red_props (hp : Line n H f p) (hl : l.Monic) (hb : b ∈ V H)
    (hd : l ∣ common (move f p b)) :
    (G (red f p l b)).Monic ∧ f.y (red f p l b) ≠ 0 ∧ (red f p l b).2 ≠ 0 := by
  have he := (part_coords f hl.ne_zero hd).2
  rw [show f.y (move f p b) = f.y p from f.y_shift p b] at he
  have h₂ : l * (red f p l b).2 = (move f p b).2 := congrArg Prod.snd (part_eq hl.ne_zero hd)
  exact ⟨part_monic (mMem.mp (hp.mon b hb)).1 hl hd,
    right_ne_zero_of_mul (he.symm ▸ hp.yn : l*f.y (part l (move f p b)) ≠ 0),
    right_ne_zero_of_mul (by rw [h₂]; exact (stable_shift hp.stable hp.yn hb).1)⟩

theorem Line.same (hp : Line n H f p) (hl : l.Monic) (ha : a ∈ V H) (hb : b ∈ V H)
    (hda : l ∣ common (move f p a)) (hdb : l ∣ common (move f p b)) :
    coeffSign f (red f p l a) = coeffSign f (red f p l b) := by
  obtain ⟨hma,_,hYa⟩ := hp.red_props hl ha hda
  obtain ⟨hmb,_,hYb⟩ := hp.red_props hl hb hdb
  refine coeff_eq ?_ hYa hYb (mul_left_cancel₀ hl.ne_zero ?_) ?_
  · apply sameTop.cancel _ hl.ne_zero hYa hYb
    change sameTop (scale l (part l (move f p a))).2 (scale l (part l (move f p b))).2
    rw [part_eq hl.ne_zero hda,part_eq hl.ne_zero hdb]
    exact (stable_shift hp.stable hp.yn ha).2.trans (stable_shift hp.stable hp.yn hb).2.symm
  · unfold red
    rw [(part_coords f hl.ne_zero hda).2,(part_coords f hl.ne_zero hdb).2,move,move,
      f.y_shift,f.y_shift]
  · apply sameTop.cancel _ (pow_ne_zero 3 hl.ne_zero) hma.ne_zero hmb.ne_zero
    unfold red
    rw [part_G hl.ne_zero hda,part_G hl.ne_zero hdb]
    obtain ⟨hm₁,hd₁⟩ := mMem.mp (hp.mon a ha)
    obtain ⟨hm₂,hd₂⟩ := mMem.mp (hp.mon b hb)
    exact ⟨hd₁.trans hd₂.symm,hm₁.leadingCoeff.trans hm₂.leadingCoeff.symm⟩

theorem Line.term (hp : Line n H f p) (hl : l.Monic) (hb : b ∈ V H)
    (hd : l ∣ common (move f p b)) :
    lineTerm f p l b = coeffSign f (red f p l b) *
      (Jc (f.x (red f p l b)) (f.y (red f p l b)) : ℝ) := by
  obtain ⟨hm,hy,hY⟩ := hp.red_props hl hb hd
  rw [lineTerm,branch,ite_eq_left ((common_coord f _ _).mp hd).1]
  exact mu_sign f hm hy hY


theorem lift_dvd (f : FlatThree.Frame) (p : Pt) (b l E v : R) :
    l ∣ f.x p + f.g*(b+l*E*v) ↔ l ∣ f.x p + f.g*b := by
  rw [show f.x p + f.g*(b+l*E*v) = (f.x p + f.g*b) + l*(f.g*E*v) by ring]
  exact dvd_add_left (dvd_mul_right _ _)

theorem Line.formula (hp : Line n H f p) (hl : l.Monic) (hq : Q.Monic) (he : E ≠ 0)
    (hy : f.y p = l*(Q*E)) (hlen : (l*E).natDegree ≤ H)
    (hb : b ∈ V (l*E).natDegree) (hd : l ∣ f.x p + f.g*b)
    (hc : Q ∣ f.x (red f p l b) - f.g*E*c) :
    ∃ w : ℝ, |w| ≤ 1 ∧ ∀ v ∈ V (H-(l*E).natDegree),
      lineTerm f p l (b+l*E*v) = w * (Jc (c+v) Q : ℝ) := by
  have hly : l ∣ f.y p := ⟨_,hy⟩
  have hdb := common_move hly hd
  let A := red f p l b
  refine ⟨coeffSign f A * ((Jc (f.g*E) Q : ℝ) * (Jc (f.x A) E : ℝ)),
    prod_small (coeff_small _ _) (prod_small (Jc_small _ _) (Jc_small _ _)),?_⟩
  intro v hv
  let t := b + l*E*v
  have ht := vLift hb hlen hv
  have hdt := common_move hly ((lift_dvd f p b l E v).mpr hd)
  have hx : f.x (red f p l t) = f.x A + f.g*E*v := by
    apply mul_left_cancel₀ hl.ne_zero
    unfold A red
    rw [mul_add,(part_coords f hl.ne_zero hdt).1,(part_coords f hl.ne_zero hdb).1]
    unfold move
    rw [f.x_shift,f.x_shift]
    ring
  have hyt : f.y (red f p l t) = Q*E := by
    apply mul_left_cancel₀ hl.ne_zero
    rw [red,(part_coords f hl.ne_zero hdt).2,move,f.y_shift,hy]
  rw [hp.term hl ht hdt,hp.same hl ht (vMono hb hlen) hdt hdb,hx,hyt,
    Jc_line hq.ne_zero he hc]
  push_cast
  simp only [A,mul_assoc]

theorem coords_fit (hx : Q ∣ f.x p - a) (hy : Q ∣ f.y p) : fits Q a f p := by
  have he := f.expand p
  have h₁ : f.x p*f.u.1 + f.y p*f.t.1 = p.1 := congrArg Prod.fst he
  have h₂ : f.x p*f.u.2 + f.y p*f.t.2 = p.2 := congrArg Prod.snd he
  unfold fits
  rw [← h₁,← h₂,show f.x p*f.u.1 + f.y p*f.t.1 - a*f.u.1 =
    (f.x p-a)*f.u.1 + f.y p*f.t.1 by ring,show f.x p*f.u.2 + f.y p*f.t.2 - a*f.u.2 =
    (f.x p-a)*f.u.2 + f.y p*f.t.2 by ring]
  exact ⟨dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _),
    dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _)⟩

theorem line_fit (hl : l.Monic) (hy : f.y p = l*(Q*E)) (hd : l ∣ f.x p + f.g*b)
    (hc : Q ∣ f.x (red f p l b) - f.g*E*c) :
    fits Q (f.g*(l*E)*c + -(f.g*b)) f p := by
  have hh := (part_coords f hl.ne_zero (common_move (show l ∣ f.y p from ⟨_,hy⟩) hd)).1
  rw [move,f.x_shift] at hh
  refine coords_fit ?_ ⟨l*E,by rw [hy]; ring⟩
  rw [show f.x p - (f.g*(l*E)*c + -(f.g*b)) = l*(f.x (red f p l b) - f.g*E*c) by
    unfold red move; linear_combination -hh]
  exact dvd_mul_of_dvd_right hc _

theorem no_peak (hn : ¬spoiled n D H k f p) (hg : f.γ ≤ 16*k)
    (hq : Q.Monic) (hs : Squarefree Q) (hel : eligible n D H k Q.natDegree h)
    (hd : a.natDegree ≤ 956*k) (hb : b ∈ V a.natDegree) (hc : c ∈ V Q.natDegree)
    (ht : fits Q (f.g*a*c + -(f.g*b)) f p) :
    (3:ℝ)^(20*k) * |∑ v ∈ V h, (Jc (c+v) Q : ℝ)| ≤ 3^h := by
  have he : (3:ℝ)^(20*k) * amp h Q c ≤ 1 := by
    by_contra! hneg
    refine hn ⟨Q.natDegree,h,hel,(Q,c),mem_filter.mpr ⟨mem_product.mpr
      ⟨sfMem.mpr ⟨mMem.mpr ⟨hq,rfl⟩,hs⟩,hc⟩,hneg⟩,(f.g*a,-(f.g*b)),?_,ht⟩
    unfold Frame.γ at hg
    refine mem_product.mpr ⟨vOfLe (natDegree_mul_le.trans (by omega)),vOfLe ?_⟩
    rw [natDegree_neg]
    exact natDegree_mul_le.trans (by have := vLe hb; omega)
  unfold amp at he
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul] at he
  exact he

theorem Line.inner (hp : Line n H f p) (hn : ¬spoiled n D H k f p) (hg : f.γ ≤ 16*k)
    (hl : l.Monic) (hq : Q.Monic) (hs : Squarefree Q) (he : E ≠ 0)
    (hy : f.y p = l*(Q*E)) (hcop : IsCoprime Q (f.g*E)) (hd : (l*E).natDegree ≤ 956*k)
    (hlen : (l*E).natDegree ≤ H) (hel : eligible n D H k Q.natDegree (H-(l*E).natDegree))
    (hb : b ∈ V (l*E).natDegree) :
    (3:ℝ)^(20*k) * |∑ v ∈ V (H-(l*E).natDegree), lineTerm f p l (b+l*E*v)| ≤
      3^(H-(l*E).natDegree) := by
  by_cases hdiv : l ∣ f.x p + f.g*b
  · obtain ⟨c,hc,hc'⟩ := residue_inverse hq hcop (f.x (red f p l b))
    obtain ⟨w,hw,hw'⟩ := hp.formula hl hq he hy hlen hb hdiv hc'
    have h := no_peak hn hg hq hs hel hd hb hc (line_fit hl hy hdiv hc')
    rw [sum_congr rfl hw', ← mul_sum,abs_mul]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h
    exact (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans (by rw [one_mul])
  · rw [sum_eq_zero,abs_zero,mul_zero]
    · positivity
    intro v _
    rw [lineTerm,branch,move,f.x_shift,ite_eq_right (fun hd => hdiv ((lift_dvd _ _ _ _ _ _).mp hd))]

theorem abs_sum_card {A : Type} (s : Finset A) (F : A → ℝ)
    (hf : ∀ a ∈ s, |F a| ≤ 1) : |∑ a ∈ s, F a| ≤ (s.card : ℝ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_card_nsmul s (fun a => |F a|) 1 hf

theorem abs_sum_bound {A : Type} {s : Finset A} {F : A → ℝ} {i j t : ℕ}
    (hs : s.card ≤ 3^i) (hf : ∀ a ∈ s, |F a| ≤ 3^j) (ht : i+j ≤ t) :
    |∑ a ∈ s, F a| ≤ 3^t := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ hf).trans ?_)
  rw [nsmul_eq_mul]
  have hs' : (s.card : ℝ) ≤ 3^i := by exact_mod_cast hs
  refine (mul_le_mul_of_nonneg_right hs' (by positivity)).trans ?_
  rw [← pow_add]
  exact rPow ht

theorem abs_scaled {x : ℝ} {i j : ℕ} (h : (3:ℝ)^i * |x| ≤ 3^j) : |x| ≤ 3^(j-i) := by
  apply (mul_le_mul_iff_right₀ (show 0 < (3:ℝ)^i by positivity)).mp
  rw [← pow_add]
  exact h.trans (rPow (by omega))

theorem large_branch (hg : f.γ ≤ 16*k) (hl : 40*k ≤ l.natDegree) (p : Pt) (H : ℕ) :
    |∑ b ∈ V H, lineTerm f p l b| ≤ 3^(H-20*k) := by
  let s := (V H).filter fun b => l ∣ f.x p + f.g*b
  have hc : s.card ≤ 3^(H-20*k) := by
    refine packV (filter_subset _ _) ?_
    intro b hb a ha h
    by_contra hn
    have hd := dvd_sub (mem_filter.mp hb).2 (mem_filter.mp ha).2
    rw [add_sub_add_left_eq_sub,← mul_sub] at hd
    have hh := sub_ne_zero.mpr hn
    have hv := natDegree_le_of_dvd hd (mul_ne_zero f.gn hh)
    rw [natDegree_mul f.gn hh] at hv
    have := vLt h hh
    unfold Frame.γ at hg
    omega
  have he : ∑ b ∈ V H, lineTerm f p l b = ∑ b ∈ s, mu (G (red f p l b)) := by
    simp only [s,sum_filter,lineTerm,branch,move,Frame.x_shift,red]
  rw [he]
  exact (abs_sum_card _ _ (fun _ _ => mu_le _)).trans (by exact_mod_cast hc)

structure ClearLine (n D H k : ℕ) (f : FlatThree.Frame) (p : Pt) : Prop extends Line n H f p where
  short : f.γ ≤ 16*k
  lower : n/3 + D/2 ≤ (f.y p).natDegree+200*k
  upper : (f.y p).natDegree ≤ n/3 + D/2
  light : ¬heavy k (f.y p)
  clean : ¬spoiled n D H k f p

theorem ClearLine.bound (hp : ClearLine n D H k f p) (hh : 2000*k ≤ H)
    (hl : l ∈ divs (f.y p)) :
    |∑ b ∈ V H, lineTerm f p l b| ≤ 3^(H-20*k) := by
  by_cases hlarge : 40*k ≤ l.natDegree
  · exact large_branch hp.short hlarge p H
  obtain ⟨hm,hd⟩ := (div_mem hp.yn).mp hl
  obtain ⟨Q,E,hQ,hsq,hE,hcop,he,hy⟩ := clean_modulus hp.yn hd f.gn hp.short hp.light
  have ht : (l*E).natDegree ≤ 956*k := by rw [natDegree_mul hm.ne_zero hE]; omega
  have hh' : (l*E).natDegree ≤ H := by omega
  have hel : eligible n D H k Q.natDegree (H-(l*E).natDegree) := by
    have h := congrArg natDegree hy
    rw [natDegree_mul hm.ne_zero (mul_ne_zero hQ.ne_zero hE),natDegree_mul hQ.ne_zero hE] at h
    have := hp.lower
    have := hp.upper
    unfold eligible
    omega
  rw [sum_vLift (mul_ne_zero hm.ne_zero hE) hh']
  exact abs_sum_bound (vCard _).le
    (fun _ hb => abs_scaled (hp.inner hp.clean hp.short hm hQ hsq hE hy hcop ht hh' hel hb))
    (by omega)

theorem ClearLine.weights (hp : ClearLine n D H k f p) (hs : Small n k)
    (hh : 2000*k ≤ H) (hd : D ≤ 2*(n/3)) (t : Bool) :
    |∑ b ∈ V H, wt t (G (move f p b))| ≤ 3^(H-19*k) := by
  cases t
  · have he : ∀ b, wt false (G (move f p b)) = lineTerm f p 1 b :=
      fun b => (branch_one f (move f p b)).symm
    simp only [he]
    exact (hp.bound hh ((div_mem hp.yn).mpr ⟨monic_one,one_dvd _⟩)).trans (rPow (by omega))
  · have he (b : R) (hb : b ∈ V H) : wt true (G (move f p b)) =
        ∑ l ∈ divs (f.y p), lam l * lineTerm f p l b := by
      have hy : f.y (move f p b) = f.y p := f.y_shift p b
      have h := lam_sum f (mMem.mp (hp.mon b hb)).1 (hy ▸ hp.yn)
      rw [hy] at h
      exact h
    rw [sum_congr rfl he,sum_comm]
    refine abs_sum_bound (hs.div _ hp.yn (by have := hp.upper; omega))
      (j := H-20*k) ?_ (by omega)
    intro l hl
    rw [← mul_sum,abs_mul,lam_abs ((div_mem hp.yn).mp hl).1,one_mul]
    exact hp.bound hh hl

end FlatThree
