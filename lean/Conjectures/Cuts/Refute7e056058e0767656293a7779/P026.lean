import Conjectures.Cuts.Refute7e056058e0767656293a7779.P025

/-! Retained mass for a star of blocks, following §7 of Hexagon
2612.02598v2. First clip both log likelihoods using a single moment
estimate. Then transport the marginal error bounds to the joint law.
The centre may itself be conditioned when there are no neighbours. -/
noncomputable section
open scoped Classical
open Finset Filter Real
namespace R3.Transfer.Program
open Params

variable {I V J : Type} [Fintype I] [DecidableEq I] [Fintype V] [Fintype J]
  {p k : ℕ} {F : Program p k I V J} {χ : ℝ} {gate : (I → V) → Prop}

namespace Retain

private lemma neg_ref {P : Prob (I → V)} {S O : Finset I} {r : (I → V) → ℝ}
    (h : Ref p P S O r) : P.avg (fun x => max 0 (-r x)) ≤ 2 := by
  obtain ⟨P₀,K,_,hk,hp,hm,hr⟩ := h.factor
  apply le_trans _ (hm.trans (show _ ≤ (2:ℝ) by
    linarith only [inv_le_one_of_one_le₀ (sc_one p 162)]))
  apply sum_le_sum
  intro x _
  let z := P₀.w x * mulF K (visible S O) x
  have hz : 0 ≤ z :=
    mul_nonneg (P₀.nn _) (prod_nonneg fun e he => ((hk e he).2 _).1)
  rcases (P.nn x).eq_or_lt with he|he
  · rw [←he,zero_mul]
    exact hz
  have hz' : 0 < z := hp x he
  have h₀ : -r x = log (z / P.w x) := by
    rw [←hr x he]
    change -log (P.w x / z) = _
    rw [Real.log_div he.ne' hz'.ne',Real.log_div hz'.ne' he.ne']
    ring
  change P.w x * max 0 (-r x) ≤ z
  rw [h₀,mul_max_of_nonneg _ _ he.le,mul_zero]
  refine max_le hz ?_
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hz' he)
  exact (mul_le_mul_of_nonneg_left (h₁.trans (sub_le_self _ zero_le_one)) he.le).trans_eq
    (mul_div_cancel₀ _ he.ne')

private lemma penalty (u x : ℝ) (hu : 1 ≤ u) :
    |x| ≤ u * x + 2*u*max 0 (-x) := by
  apply (le_mul_of_one_le_left (abs_nonneg x) hu).trans
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx,max_eq_left (neg_nonpos.mpr hx)]
    simp
  rw [abs_of_neg (lt_of_not_ge hx),max_eq_right (neg_nonneg.mpr (le_of_not_ge hx))]
  exact le_of_eq (by ring)

private def clipped (F : Program p k I V J) (b : Option J) (x : I → V) : Prop :=
  |raw₀ (F.Z b) (F.y b) x| ≤ sc p 163 ∧ |raw₁ (F.Z b) (F.y b) x| ≤ sc p 163

private lemma raw_mass (F : Program p k I V J) (b : Option J)
    (h₀ : Ref p (F.localP b) (F.D.live b) ∅ (raw₀ (F.Z b) (F.y b)))
    (h₁ : Ref p (F.localP b) (F.D.live b) (univ.erase (F.y b)) (raw₁ (F.Z b) (F.y b))) :
    (F.localP b).mass (fun x => ¬ clipped F b x) ≤ (sc p 8 + 1 + 4*sc p 3) / sc p 163 := by
  let M := F.localP b
  let a := raw₀ (F.Z b) (F.y b)
  let d := raw₁ (F.Z b) (F.y b)
  let m := (((F.A b).future.card:ℝ) - 1)
  have hm : 1 ≤ m := by
    have h : (2:ℝ) ≤ (F.A b).future.card := by exact_mod_cast (F.Z b).good.futures
    unfold m
    linarith only [h]
  have hm' : 1 + m ≤ sc p 3 := by
    have ht := (F.Z b).good.size
    rw [(F.pre b).sz] at ht
    have hc := (card_le_univ (F.A b).future).trans (Nat.le_of_succ_le ht)
    unfold m
    rw [add_sub_cancel]
    rw [←t_cast]
    exact_mod_cast hc
  have hj : M.avg (R3.Transfer.J (F.Z b) (F.y b)) ≤ sc p 8 + 1 :=
    (avg_pad (F.P b) (F.A b).old (F.y b) F.v₀ (J_dep _ _)).le.trans (F.score b)
  have hpoint : M.avg (fun x => |a x| + |d x|) ≤ M.avg (fun x =>
      R3.Transfer.J (F.Z b) (F.y b) x + 2 * max 0 (-a x) + 2*m*max 0 (-d x)) := by
    apply M.avg_mono
    intro x
    have hk := mul_nonneg (F.Z b).good.gap.1.le (old_nonnegative (F.Z b) x)
    change |a x| + |d x| ≤ a x + m*d x + (F.A b).g * oldLogs (F.Z b) x + _ + _
    linarith only [penalty 1 (a x) le_rfl,penalty m (d x) hm,hk]
  rw [Prob.avg_add (g:=fun x => 2*m*max 0 (-d x)),Prob.avg_add (g:=fun x => 2*max 0 (-a x)),
    Prob.avg_const_mul,Prob.avg_const_mul] at hpoint
  have hx : M.avg (fun x => max 0 (-a x)) ≤ 2 := neg_ref h₀
  have hy : M.avg (fun x => max 0 (-d x)) ≤ 2 := neg_ref h₁
  have hcost : M.avg (fun x => |a x| + |d x|) ≤ sc p 8 + 1 + 4*sc p 3 := by
    linarith only [hpoint,hj,hx,mul_le_mul_of_nonneg_left hy
      (show 0 ≤ 2*m by linarith only [hm]),hm']
  rw [le_div_iff₀ (sc_pos _ _),mul_comm,Prob.mass,←Prob.avg_const_mul]
  apply le_trans _ hcost
  apply M.avg_mono
  intro x
  split
  next hh =>
    rw [mul_one]
    unfold clipped at hh
    push Not at hh
    by_cases hx' : |a x| ≤ sc p 163
    · exact (hh hx').le.trans (le_add_of_nonneg_left (abs_nonneg _))
    exact (le_of_not_ge hx').trans (le_add_of_nonneg_right (abs_nonneg _))
  rw [mul_zero]
  positivity

section
variable {X Y : Type} [Fintype X] [Fintype Y]

private def loss (P : Prob X) (U : X → Prop) := P.mass (fun x => ¬ U x)

private def miss (U : X → Prop) (x : X) : ℝ := if U x then 0 else 1

private lemma loss_eq (P : Prob X) (U : X → Prop) : loss P U = P.avg (miss U) := by
  apply congrArg P.avg
  funext x
  by_cases hx : U x <;> simp [hx,miss]

private lemma loss_and (P : Prob X) (U W : X → Prop) :
    loss P (fun x => U x ∧ W x) ≤ loss P U + loss P W := by
  unfold loss Prob.mass
  rw [←Prob.avg_add]
  apply P.avg_mono
  intro x
  by_cases hu : U x <;> by_cases hw : W x <;> simp [hu,hw]

omit [Fintype Y] in
private lemma loss_family (P : Prob X) {S : Finset Y} (U : Y → X → Prop) {c : ℝ}
    (h : ∀ y ∈ S, loss P (U y) ≤ c) :
    loss P (fun x => ∀ y ∈ S, U y x) ≤ S.card * c := by
  rw [←nsmul_eq_mul,←sum_const]
  apply le_trans _ (sum_le_sum h)
  simp only [loss_eq]
  rw [←Prob.avg_sum P S (fun y => miss (U y))]
  apply P.avg_mono
  intro x
  have hn (y : Y) (_ : y ∈ S) : 0 ≤ miss (U y) x := by unfold miss; split <;> simp
  by_cases hgood : ∀ y ∈ S, U y x
  · rw [miss,ite_eq_left hgood]
    exact sum_nonneg hn
  rw [miss,ite_eq_right hgood]
  push Not at hgood
  obtain ⟨y,hy,hx⟩ := hgood
  apply le_trans _ (single_le_sum hn hy)
  exact (ite_eq_right hx).symm.le

private lemma loss_all (P : Prob X) (U : Y → X → Prop) {c : ℝ}
    (h : ∀ y, loss P (U y) ≤ c) :
    loss P (fun x => ∀ y, U y x) ≤ Fintype.card Y * c := by
  simpa only [mem_univ,forall_const,card_univ] using
    loss_family P (S:=univ) U (c:=c) (fun y _ => h y)

private lemma loss_comp (P : Prob X) (f : X → Y) (U : Y → Prop) :
    loss P (fun x => U (f x)) = loss (P.map f) U := by
  rw [loss,loss,Prob.mass,Prob.mass,Prob.avg_map]

private lemma loss_pos (P : Prob X) : loss P (fun x => 0 < P.w x) ≤ 0 := by
  apply le_trans _ P.avg_zero.le
  apply P.avg_mono_w
  intro x hx
  simp [hx]

private lemma loss_finish (P : Prob X) (U : X → Prop) (h : loss P U ≤ χ) :
    1-χ ≤ P.mass U := by
  have h₁ : P.mass U + loss P U = 1 := by
    rw [loss,Prob.mass,Prob.mass,←Prob.avg_add,←P.avg_one]
    apply congrArg P.avg
    funext x
    by_cases hx : U x <;> simp [hx,Prob.avg_one]
  linarith only [h,h₁]

end

private lemma project (F : Program p k I V J) (R : Wire.Source F.D F.prior F.localP)
    (b : Option J) (U : (I → V) → Prop) :
    loss R.T (fun x => U (x ∘ F.D.σ b)) = loss (F.localP b) U := by
  rw [loss_comp R.T (fun x => x ∘ F.D.σ b) U,R.project b]

private lemma project_pad (F : Program p k I V J) (R : Wire.Source F.D F.prior F.localP)
    (b : Option J) {U : (I → V) → Prop} (hu : Depends (F.D.live b) U) :
    loss R.T (fun x => U (x ∘ F.D.σ b)) = loss (F.P b) U := by
  rw [project,loss_eq,loss_eq]
  exact avg_pad (F.P b) (F.A b).old (F.y b) F.v₀
    (f:=miss U) (by intro x z h; simp only [miss,hu x z h])

private lemma cap_dep {A : OptProblem I V} (Z : OptResult A) (p : ℕ) (y : I) :
    Depends (insert y A.old) (inpCaps p Z y) := by
  intro x z hxz
  have he : oldLogs Z x = oldLogs Z z :=
    old_dep Z _ _ fun i hi => hxz _ (mem_insert_of_mem hi)
  rw [inpCaps,inpCaps,he]
  apply congrArg (And _)
  apply propext
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  have hs : ({i,y}:Finset I) ⊆ insert y A.old :=
    insert_subset_iff.mpr ⟨mem_insert_of_mem hi,singleton_subset_iff.mpr (mem_insert_self ..)⟩
  rw [K_dep Z {i,y} x z (fun _ hj => hxz _ (hs hj))]

private lemma caps (F : Program p k I V J) (u : F.Prepared χ gate)
    (R : Wire.Source F.D F.prior F.localP) (b : Option J) :
    loss R.T (fun x => inpCaps p (F.Z b) (F.y b) (x ∘ F.D.σ b)) ≤ (sc p 164)⁻¹ := by
  rw [project_pad F R b (cap_dep (F.Z b) p (F.y b))]
  exact change_caps (F.ynew b) (u.est b) (F.tilt b)

private lemma small_ratio (Q P : Prob (I → V)) (O : Finset I) (u : ℝ) (hu : 0 < u) :
    loss P (fun x => Q.within O x ≤ u * P.within O x) ≤ u⁻¹ := by
  let B := fun a : ↥O → V => (Q.res O).w a ≤ u * (P.res O).w a
  have he : (fun x => Q.within O x ≤ u * P.within O x) = fun x => B (fun i => x i) := by
    funext x
    rw [Prob.within_res,Prob.within_res]
  rw [he,loss_comp P (fun x => fun i : ↥O => x i) B]
  change loss (P.res O) B ≤ _
  rw [loss,Prob.mass_eq_sum,←one_div,le_div_iff₀ hu,←(Q.res O).total,sum_mul]
  refine le_trans (b:=∑ a ∈ univ.filter (fun a => ¬ B a), (Q.res O).w a) ?_ ?_
  · exact sum_le_sum fun a ha =>
      (mul_comm _ _).le.trans (le_of_not_ge (show ¬ B a from (mem_filter.mp ha).2))
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ => (Q.res O).nn _

private lemma centre_ratio (F : Program p k I V J) (R : Wire.Source F.D F.prior F.localP) :
    loss R.T (fun x => (F.Z none).Q.within (F.A none).old (x ∘ F.D.σ none) ≤
      sc p 163 * (F.P none).within (F.A none).old (x ∘ F.D.σ none)) ≤ (sc p 163)⁻¹ := by
  let Q := (F.Z none).Q
  let P := F.P none
  let O := (F.A none).old
  let U := fun x => Q.within O x ≤ sc p 163 * P.within O x
  have hd : Depends (F.D.live none) U := by
    intro x z h
    have hh : ∀ i ∈ O, x i = z i := fun _ hi => h _ (mem_insert_of_mem hi)
    simp only [U,Opt.within_dep _ _ x z hh]
  exact (project_pad F R none hd).le.trans (small_ratio Q P O _ (sc_pos p 163))

private lemma omit_dep {A : OptProblem I V} (Z : OptResult A) (i y : I) :
    Depends (insert y A.old) (fun x => omitted Z y i x ≤ 2) := by
  intro x z h
  have he : omitted Z y i x = omitted Z y i z := by
    apply congrArg (Z.ν y).avg
    funext v
    apply prod_congr rfl
    intro e he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    apply K_dep
    intro l hl
    by_cases hly : l = y
    · subst l
      simp
    rw [Function.update_of_ne hly, Function.update_of_ne hly]
    have hlj := (mem_insert.mp hl).resolve_right (by simpa using hly)
    subst l
    exact h _ (mem_insert_of_mem (mem_erase.mp hj).2)
  simp only [he]

private lemma omitted_mass (F : Program p k I V J) (u : F.Prepared χ gate)
    (R : Wire.Source F.D F.prior F.localP) (i : I) (hi : i ∈ (F.A none).old) :
    loss R.T (fun x => omitted (F.Z none) (F.y none) i (x ∘ F.D.σ none) ≤ 2) ≤
      sc p 145 * (sc p 166)⁻¹ := by
  rw [project_pad F R none (omit_dep (F.Z none) i (F.y none))]
  apply le_trans _ (mul_le_mul_of_nonneg_left ((u.side none).drop i hi) (sc_pos p 145).le)
  rw [loss,Prob.mass_eq_sum,Prob.mass_eq_sum,mul_sum]
  simp only [not_le]
  refine sum_le_sum fun x _ => ?_
  rw [(F.tilt none).tilt]
  exact mul_le_mul_of_nonneg_right (u.bound x) ((F.Z none).Q.nn _)

private lemma cut_mass (s : OptScale.Space p) (F : Program p k I V J) (u : F.Prepared χ gate)
    (R : Wire.Source F.D F.prior F.localP) (j : J) :
    loss R.T (fun x => F.cut j (x (F.D.leaf j))) ≤ (sc p 174)⁻¹ := by
  let i := F.Y j
  let U := fun x : I → V => F.cut j (x i)
  let Z := F.Z none
  have hd : Depends (F.D.live none) U := fun x z hxz =>
    congrArg (F.cut j) (hxz i (mem_insert_of_mem (F.Yold j)))
  have he : F.P none = Z.Q := Opt.prob_ext (funext fun x => by
    rw [(F.tilt none).tilt,u.all ⟨j⟩,one_mul])
  have ht : loss Z.Q U = loss (Z.Q.marg i) (F.cut j) :=
    loss_comp Z.Q (fun x => x i) (F.cut j)
  refine le_trans (project_pad F R none hd).le ?_
  rw [he,ht]
  apply le_trans _ ((F.pre none).ref.le.trans s.ref_inv)
  let A := F.A none
  have hg := Z.good.refresh_rate.1
  rw [loss,Prob.mass_eq_sum]
  apply le_trans (b:=∑ v ∈ univ.filter (fun v => ¬F.cut j v), A.γ*(A.π i).w v)
  · apply sum_le_sum
    intro v hv
    have hbad : 2*(Z.Q.marg i).w v < (1-A.γ)*(Z.Q.marg i).w v + A.γ*(A.π i).w v :=
      lt_of_not_ge (mem_filter.mp hv).2
    linarith only [hbad,mul_nonneg (show 0 ≤ A.γ from hg.le) ((Z.Q.marg i).nn v)]
  rw [←mul_sum]
  exact mul_le_of_le_one_right hg.le ((sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) fun _ _ _ => (A.π i).nn _).trans (A.π i).total.le)

private lemma cost_bound (s : OptScale.Space p) {B O N : ℝ}

    (hb : B ≤ sc p 3) (ho : O ≤ sc p 3) (hn : N ≤ sc p 3)
    (hv : (sc p 162)⁻¹ ^ 2 ≤ χ) :
    0 + (χ/10 + (B*(sc p 164)⁻¹ + (B*((sc p 8 + 1 + 4*sc p 3) / sc p 163) +
      ((sc p 163)⁻¹ + (O*(sc p 145*(sc p 166)⁻¹) + N*(sc p 174)⁻¹))))) ≤ χ := by
  let X := sc p 162
  let d := (sc p 163)⁻¹
  have hX : 100 ≤ X := s.hi (by decide : 3 ≤ 162)
  have h₀ : 0 < X := by linarith only [hX]
  have h₁ : 1 ≤ X := by linarith only [hX]
  have hd : 0 ≤ d := inv_nonneg.mpr (sc_pos _ _).le
  have h₃ : sc p 3 ≤ X := sc_mono s.hp (by decide : 3 ≤ 162)
  have h₄ : sc p 8 ≤ X := sc_mono s.hp (by decide : 8 ≤ 162)
  have h₅ : sc p 145 ≤ X := sc_mono s.hp (by decide : 145 ≤ 162)
  have hA : B*(sc p 164)⁻¹ ≤ X*d :=
    mul_le_mul (hb.trans h₃) (s.le_inv (by decide : 163 ≤ 164))
      (inv_nonneg.mpr (sc_pos _ _).le) h₀.le
  have hC : B*((sc p 8 + 1 + 4*sc p 3) / sc p 163) ≤ X*(6*X*d) := by
    rw [div_eq_mul_inv]
    refine mul_le_mul (hb.trans h₃) (mul_le_mul_of_nonneg_right ?_ hd) ?_ h₀.le
    · linarith only [h₃,h₄,h₁]
    exact mul_nonneg (by linarith only [sc_pos p 8,sc_pos p 3]) hd
  have hD : O*(sc p 145*(sc p 166)⁻¹) ≤ X*(X*d) :=
    mul_le_mul (ho.trans h₃) (mul_le_mul h₅ (s.le_inv (by decide : 163 ≤ 166))
      (inv_nonneg.mpr (sc_pos _ _).le) h₀.le)
      (mul_nonneg (sc_pos _ _).le (inv_nonneg.mpr (sc_pos _ _).le)) h₀.le
  have hE : N*(sc p 174)⁻¹ ≤ X*d :=
    mul_le_mul (hn.trans h₃) (s.le_inv (by decide : 163 ≤ 174))
      (inv_nonneg.mpr (sc_pos _ _).le) h₀.le
  have hpay : 100*X^2*d ≤ χ := by
    apply le_trans _ hv
    have hbig : 5 ≤ p := by have := s.big; omega
    have hs : X^5 ≤ sc p 163 := sc_pow_le s.hp (by decide : 162 < 163) hbig
    have hl := sc_pos p 163
    change 100 * X^2 * (sc p 163)⁻¹ ≤ X⁻¹ ^ 2
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hX (pow_nonneg h₀.le 4),hs]
  have hm : d ≤ X*d := le_mul_of_one_le_left hd h₁
  have hm' : X*d ≤ X*(X*d) := mul_le_mul_of_nonneg_left hm h₀.le
  have hp : 0 ≤ X^2*d := mul_nonneg (sq_nonneg _) hd
  change 0 + (χ/10 + (B*(sc p 164)⁻¹ + (B*((sc p 8 + 1 + 4*sc p 3) / sc p 163) +
    (d + (O*(sc p 145*(sc p 166)⁻¹) + N*(sc p 174)⁻¹))))) ≤ χ
  linarith only [hA,hC,hD,hE,hm,hm',hpay,hp]

private lemma join {X : Type} [Fintype X] {P : Prob X} {U W : X → Prop} {a b : ℝ}
    (h : loss P U ≤ a) (g : loss P W ≤ b) :
    loss P (fun x => U x ∧ W x) ≤ a + b :=
  (loss_and _ _ _).trans (add_le_add h g)

private lemma all_cost (s : OptScale.Space p) (F : Program p k I V J) (u : F.Prepared χ gate)
    (R : Wire.Source F.D F.prior F.localP)
    (href : ∀ b, Ref p (F.localP b) (F.D.live b) ∅ (raw₀ (F.Z b) (F.y b)) ∧
      Ref p (F.localP b) (F.D.live b) (univ.erase (F.y b)) (raw₁ (F.Z b) (F.y b))) :
    1-χ ≤ R.T.mass (F.good R gate) := by
  have hgate : loss R.T (fun x => gate (x ∘ F.D.σ none)) ≤ χ/10 :=
    (project F R none gate).le.trans u.pass
  have hcaps := loss_all R.T (fun b x => inpCaps p (F.Z b) (F.y b) (x ∘ F.D.σ b))
    (caps F u R)
  have hrat := loss_all R.T (fun b x => clipped F b (x ∘ F.D.σ b))
    (fun b => (project F R b (clipped F b)).le.trans (raw_mass F b (href b).1 (href b).2))
  have homit := loss_family R.T (S:=(F.A none).old)
    (fun i x => omitted (F.Z none) (F.y none) i (x ∘ F.D.σ none) ≤ 2) (omitted_mass F u R)
  have hcut := loss_all R.T (fun j x => F.cut j (x (F.D.leaf j))) (cut_mass s F u R)
  have hall := join (loss_pos R.T) (join hgate (join hcaps
    (join hrat (join (centre_ratio F R) (join homit hcut)))))
  have hi : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨F.y none⟩
  have ht : Fintype.card (Option J) ≤ Params.t p :=
    (Nat.le_mul_of_pos_right _ hi).trans F.size
  have ho : (F.A none).old.card ≤ Params.t p := by
    have h := (F.Z none).good.size
    rw [(F.pre none).sz] at h
    exact (card_le_univ _).trans (Nat.le_of_succ_le h)
  have hj : Fintype.card J ≤ Params.t p :=
    (Fintype.card_le_of_injective some (Option.some_injective J)).trans ht
  have ht' : (Fintype.card (Option J):ℝ) ≤ sc p 3 := by rw [←t_cast]; exact_mod_cast ht
  have ho' : ((F.A none).old.card:ℝ) ≤ sc p 3 := by rw [←t_cast]; exact_mod_cast ho
  have hj' : (Fintype.card J:ℝ) ≤ sc p 3 := by rw [←t_cast]; exact_mod_cast hj
  apply loss_finish
  unfold good
  simpa only [clipped,forall_and,and_assoc] using
    hall.trans (cost_bound s ht' ho' hj' u.small.1)

end Retain

theorem good_mass :
  ∀ᶠ p : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → k < p →
  ∀ (I V J : Type) [DecidableEq I] [Fintype I] [Fintype J] [Fintype V] [Nonempty V]
    (F : Program p k I V J) (χ : ℝ) (gate : (I → V) → Prop),
    F.Prepared χ gate → ∀ R : Wire.Source F.D F.prior F.localP,
      1 - χ ≤ R.T.mass (F.good R gate) := by
  filter_upwards [OptScale.space_at,arm_references] with p s ref k hk hk' I V J _ _ _ _ _
    F χ gate h R
  apply Retain.all_cost s F h R
  intro b
  exact ref k hk hk' I V (F.A b) (F.Z b) (F.pre b) (h.est b) (F.y b) (F.ynew b) (h.side b)
    F.v₀ (F.P b) (F.h b) (F.tilt b)

end R3.Transfer.Program

end

/- Support of the padded laws and their shared two-coordinate projections. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer.Program
variable {I V J : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype V]
    {p k : ℕ} (F : Program p k I V J)

private lemma preimage {α β : Type} [Fintype α] [Fintype β] (M : Prob α)
    {f : α → β} {b : β} (hb : 0 < (M.map f).w b) :
    ∃ a, 0 < M.w a ∧ f a = b := by
  rw [Prob.map_w,Prob.mass_eq_sum] at hb
  by_contra! he
  exact hb.not_ge (sum_nonpos fun a ha =>
    not_lt.mp (fun h => he a h (mem_filter.mp ha).2))

private lemma original (b : Option J) (x : I → V) (hx : 0 < (F.localP b).w x) :
    ∃ z, 0 < (F.Z b).Q.w z ∧ ∀ i ∈ F.D.live b, z i = x i := by
  obtain ⟨z,hz,rfl⟩ := preimage (F.P b) hx
  refine ⟨z,?_,fun i hi => (pad_apply F.v₀ z hi).symm⟩
  rw [(F.tilt b).tilt] at hz
  exact ((F.Z b).Q.nn z).lt_of_ne fun he => hz.ne' (by rw [← he,mul_zero])

theorem recover (b : Option J) (x : I → V) (hx : 0 < (F.localP b).w x) :
    ∃ z, (F.A b).hard z ∧ ∀ i ∈ F.D.live b, z i = x i := by
  obtain ⟨z,hz,h⟩ := F.original b x hx
  exact ⟨z,(F.Z b).hard z hz,h⟩

private lemma local_positive (b : Option J) (x : I → V) (hx : 0 < (F.localP b).w x)
    (i : I) (hi : i ∈ F.D.live b) : 0 < ((F.Z b).ν i).w (x i) := by
  obtain ⟨z,hz,h⟩ := F.original b x hx
  rw [← h i hi]
  exact nu_pos _ hz _

private lemma pad_sep (b : Option J) (i j : I)
    (hi : i ∈ F.D.live b) (hj : j ∈ F.D.live b) :
    sep (F.localP b) i j = sep (F.P b) i j := by
  unfold sep localP
  rw [map_comp']
  apply congrArg (F.P b).map
  funext x
  exact Prod.ext (pad_apply F.v₀ x hi) (pad_apply F.v₀ x hj)

private lemma joint (z : J) : sep (F.localP none) (F.y none) (F.Y z) =
    sep (F.localP (some z)) (F.X z) (F.y (some z)) := by
  rw [F.pad_sep none (F.y none) (F.Y z) (mem_insert_self ..) (mem_insert_of_mem (F.Yold z)),
    F.pad_sep (some z) (F.X z) (F.y (some z)) (mem_insert_of_mem (F.Xold z)) (mem_insert_self ..)]
  exact F.share z

private lemma vacant (b : Option J) (i : I) (hi : i ∉ F.D.live b) :
    F.prior (F.D.σ b i) = Clone.atom F.v₀ := by
  cases b with
  | none => exact ite_eq_right hi
  | some j =>
    have hn : i ∉ (F.A (some j)).old := fun h => hi (mem_insert_of_mem h)
    have hx : i ≠ F.D.X j := fun h => hn (h.symm ▸ F.D.recv j)
    have hy : i ≠ F.D.y (some j) := fun h => hi (mem_insert.mpr (.inl h))
    rw [Wire.σ,ite_eq_right hx,ite_eq_right hy,prior,ite_eq_right (fun h => hn h.1)]

private lemma center_pos (x : I → V) (hx : 0 < (F.localP none).w x) (i : I)
    (hi : i ∈ F.D.live none) : 0 < (F.prior (F.D.σ none i)).w (x i) := by
  change 0 < (F.prior (none,i)).w _
  rw [prior,ite_eq_left hi]
  exact F.local_positive none x hx i hi

private lemma shared_pos (j : J) (x : I → V) (hx : 0 < (F.localP (some j)).w x) :
    0 < (F.prior F.D.hub).w (x (F.X j)) ∧
    0 < (F.prior (F.D.leaf j)).w (x (F.y (some j))) := by
  have h : 0 < (sep (F.localP (some j)) (F.X j) (F.y (some j))).w
      (x (F.X j),x (F.y (some j))) :=
    hx.trans_le ((F.localP _).map_ge (fun y => (y (F.X j),y (F.y (some j)))) x)
  rw [← F.joint j,sep] at h
  obtain ⟨y,hy,e⟩ := preimage (F.localP none) h
  have h₀ : y (F.y none) = x (F.X j) := congrArg Prod.fst e
  have h₁ : y (F.Y j) = x (F.y (some j)) := congrArg Prod.snd e
  rw [← h₀,← h₁]
  exact ⟨F.center_pos _ hy _ (mem_insert_self ..),
    F.center_pos _ hy _ (mem_insert_of_mem (F.Yold j))⟩

theorem inputs : Wire.Inputs F.D F.prior F.localP F.v₀ := by
  refine ⟨F.vacant,?_,F.joint⟩
  intro b
  apply Opt.ac_iff.mpr
  intro x hx
  apply prod_pos
  intro i _
  change 0 < (F.prior (F.D.σ b i)).w (x i)
  by_cases hi : i ∈ F.D.live b
  · cases b with
    | none => exact F.center_pos _ hx i hi
    | some j =>
      by_cases he : i = F.D.X j
      · rw [he,F.D.σ_X]
        exact (F.shared_pos _ _ hx).1
      by_cases hy : i = F.D.y (some j)
      · rw [hy,F.D.σ_y]
        exact (F.shared_pos _ _ hx).2
      have ho : i ∈ (F.A (some j)).old := (mem_insert.mp hi).resolve_left hy
      rw [Wire.σ,ite_eq_right he,ite_eq_right hy,prior,ite_eq_left ⟨ho,he⟩]
      exact F.local_positive _ _ hx _ hi
  · rw [F.vacant b i hi,(padded_pos hx).1 i hi]
    simp [Clone.atom]

end R3.Transfer.Program

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer

def soloLoss (p : ℕ) := (sc p 162)⁻¹ ^ 2
def soloError (p : ℕ) := (sc p 161)⁻¹
def jointError (p : ℕ) := (sc p 141)⁻¹

structure PaymentScale (p : ℕ) : Prop where
  solo : Affordable p (soloLoss p) (soloError p)
  joint : Affordable p (centreLoss p) (jointError p)
  small : (sc p 166)⁻¹ ≤ soloError p
  joint_le : (sc p 166)⁻¹ ≤ jointError p
  one : 2 * soloError p ≤ Params.epsOne p
  drop : soloError p ≤ Params.epsDrop p
  many : (Params.t p:ℝ) * jointError p + jointError p ≤ Params.decrease p
  joint_unit : jointError p ≤ 1
  small_chi : soloLoss p ≤ centreLoss p

namespace Program
variable {I V J : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype V]
    {p k : ℕ} (F : Program p k I V J)

def filtered : Option J → Fac I V
  | none => F.K none
  | some j => fun e x => if F.cut j (x (F.y (some j))) then F.K (some j) e x else 0

def H := F.D.lift F.D.oldEdges F.K
def U := F.D.lift F.D.mixEdges F.filtered

/-- Additional coefficient separation is needed only in a genuine star. -/
structure Shift : Prop where
  pri : Nonempty J → ∀ b i, i ∈ (F.A b).old → (F.A b).α i = Params.alphaPre p
  sel : Nonempty J → (F.A none).α (F.y none) = Params.alphaTwo p k
  neigh : ∀ j, (F.A (some j)).α (F.y (some j)) ≤ Params.alphaPre p
  special : Nonempty J → ∀ i ∈ (F.A none).future, F.α none i = Params.alphaOne p k
  plain : Nonempty J → ∀ i ∈ (F.A none).old, F.α none i = Params.alphaZero p
  rest : ∀ j i, i ≠ F.X j → F.α (some j) i = Params.alphaZero p
  incoming : ∀ j, ∃ R : ℝ, 0 ≤ R ∧
    ((F.Z none).Q.marg (F.Y j)).dom R ((F.Z (some j)).ν (F.y (some j))) ∧
    (F.A (some j)).α (F.y (some j)) * (R+10) ≤ (sc p 710)⁻¹

structure Legal (χ : ℝ) (gate : (I → V) → Prop) : Prop extends F.Prepared χ gate where
  shift : F.Shift
  post : ∀ x : Wire.Space I J → V, gate (x ∘ F.D.σ none) →
    (∀ b, 0 < (F.localP b).w (x ∘ F.D.σ b)) →
    ∀ b, ∃ z, F.hard b z ∧ ∀ i ∈ F.D.live b, z i = x (F.D.σ b i)

structure Bounded (R : Wire.Source F.D F.prior F.localP) (gate : (I → V) → Prop) : Prop where
  boundedH : BoundedFac F.H F.D.oldAll (sc p 400)
  boundedU : BoundedFac F.U F.D.mixAll (sc p 400)
  limits : ∀ e ∈ F.D.mixAll, 0 ≤ F.price e ∧ F.price e ≤ sc p 240
  coeff : ∀ i, Real.exp (-sc p 10) ≤ F.alloc i ∧ F.alloc i ≤ 1
  core : (Prob.pi F.prior).avg (kg F.H (F.D.old none)) ≤ 2
  ubound : ∀ e ∈ F.D.mixAll, ∀ x, F.good R gate x →
    F.U e x ≤ Real.exp (F.price e + sc p 165)
  reg : ∀ x, F.good R gate x →
    Real.log (mulF F.H F.D.oldAll x) + sc p 250 ≤ Params.oldCap p

def Power : Prop :=
  ∀ i ∈ F.D.old none, ∀ e ∈ F.D.mixAll, i ∈ e → ∀ e' ∈ F.D.mixAll, i ∈ e' → e' ≠ e →
    RectPower F.prior F.U e' (fun j => F.alloc j / sc p 680) 4

end Program
end R3.Transfer

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer
variable {p k : ℕ} {I V J : Type} [Fintype I] [DecidableEq I] [Fintype V] [Fintype J]

namespace Meeting
variable (M : Meeting p k I V J)

structure Seed where
  v₀ : V
  P : Option J → Prob (I → V)
  h : Option J → (I → V) → ℝ
  tilt : ∀ j, Change p (M.Z j) (M.S j).sel (P j) (h j)
  share : ∀ j, sep (P none) (M.S none).sel (M.Y j) =
    sep (P (some j)) (M.X j) (M.S (some j)).sel
  score : ∀ j, (P j).avg (R3.Transfer.J (M.Z j) (M.S j).sel) ≤ sc p 8 + 1

structure Fields : Prop where
  rate : ∀ j, Rates p k (M.A j).future (M.coeff j)
  eqX : ∀ j, M.coeff (some j) (M.X j) = M.coeff none (M.S none).sel
  eqY : ∀ j, M.coeff (some j) (M.S (some j)).sel = M.coeff none (M.Y j)
  swap : ∀ b x, (∀ y ∈ (M.A b).future, ∃ (z : I → V) (v : I), v ∈ (M.A b).future ∧
      M.support b z ∧ (∀ i ∈ (M.A b).old, z i = x i) ∧ z v = x y) → M.support b x

def build (s : M.Seed) (u : M.Fields) : Program p k I V J where
  A := M.A
  Z := M.Z
  pre := M.pre
  y j := (M.S j).sel
  ynew j := (M.S j).sel_mem
  X := M.X
  Y := M.Y
  inj := M.inj
  Yold := M.Yold
  Xold := M.Xold
  size := M.size
  α := M.coeff
  rate := u.rate
  eqX := u.eqX
  eqY := u.eqY
  hard := M.support
  swap := u.swap
  v₀ := s.v₀
  P := s.P
  h := s.h
  tilt := s.tilt
  share := s.share
  score := s.score

end Meeting

variable {A : OptProblem I V}

structure Solo (p k : ℕ) (Z : OptResult A) where
  v₀ : V
  pre : Pre p k Z
  y : I
  hy : y ∈ A.future
  α : I → ℝ
  rate : Rates p k A.future α
  P : Prob (I → V)
  h : (I → V) → ℝ
  tilt : Change p Z y P h
  score : P.avg (R3.Transfer.J Z y) ≤ sc p 8 + 1

namespace Solo
variable {Z : OptResult A} (s : Solo p k Z)

def build : Program p k I V Empty where
  A _ := A
  Z _ := Z
  pre _ := s.pre
  y _ := s.y
  ynew _ := s.hy
  X := Empty.elim
  Y := Empty.elim
  inj x := x.elim
  Yold j := j.elim
  Xold j := j.elim
  size := by
    have h := Z.good.size
    rw [s.pre.sz] at h
    simpa using Nat.le_of_succ_le h
  α _ := s.α
  rate _ := s.rate
  eqX j := j.elim
  eqY j := j.elim
  hard _ := A.hard
  swap _ := s.pre.swap
  v₀ := s.v₀
  P _ := s.P
  h _ := s.h
  tilt _ := s.tilt
  share j := j.elim
  score _ := s.score

end Solo
end R3.Transfer

end

/-! Bounds for the old, future, and private densities in the three
applications of the star source in §7 of Hexagon 2612.02598v2. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer.Program
open Params

variable {I V J : Type} [DecidableEq I] [Fintype I] [Fintype J] [Fintype V]
    {p k : ℕ} {A : OptProblem I V} {Z : OptResult A} {y : I}
    {F : Program p k I V J} {χ : ℝ} {gate : (I → V) → Prop}

private lemma padded_marg (Q : Prob (I → V)) (O : Finset I) (y : I) (v₀ : V)
    {S : Finset I} (hs : S ⊆ insert y O) (x : I → V) :
    (Q.map (pad O y v₀)).within S x = Q.within S x :=
  avg_pad Q O y v₀ (f:=Wire.port S x)
    (fun a b h => Wire.port_dep _ _ a b fun i hi => h i (hs hi))

private lemma old_upper (F : Program p k I V J) (h : F.Prepared χ gate) (x : I → V) :
    (F.P none).within (F.A none).old x ≤ sc p 145 * (F.Z none).Q.within (F.A none).old x := by
  simp only [Prob.within,Prob.mass_eq_sum,mul_sum]
  exact sum_le_sum fun z _ => by
    rw [(F.tilt none).tilt]
    exact mul_le_mul_of_nonneg_right (h.bound _) (Prob.nn ..)

private lemma pos_live {R : Wire.Source F.D F.prior F.localP} {x : Wire.Space I J → V}
    (hx : 0 < R.T.w x) (b : Option J) :
    0 < (F.P b).within (insert (F.y b) (F.A b).old) (x ∘ F.D.σ b) ∧
    (F.localP b).w (x ∘ F.D.σ b) =
      F.h b (x ∘ F.D.σ b) * (F.Z b).Q.within (insert (F.y b) (F.A b).old) (x ∘ F.D.σ b) := by
  have ht := hx.trans_le (R.T.map_ge (fun z => z ∘ F.D.σ b) x)
  rw [R.project] at ht
  obtain ⟨hpad,hp⟩ := padded_pos ht
  refine ⟨hp,?_⟩
  unfold localP
  unfold padded at hpad
  rw [pad_weight,ite_eq_left hpad,Arm.change_within (F.tilt b)
    (Arm.change_dep (F.ynew b) (F.tilt b))]

private lemma sameGamma (Z : OptResult A) (S : Finset I) :
    Depends S (Z.Γ S) := by
  intro x y he
  unfold OptResult.Γ
  exact congrArg₂ (· * ·) (prod_congr rfl fun i hi => congrArg _ (he i hi)) (kg_dep _ _ _ _ he)

private lemma local_control (Z : OptResult A) (hy : y ∈ A.future)
    {x : I → V} {v : ℝ} (hx : 0 < Z.Q.within (insert y A.old) x)
    (h₀ : |raw₀ Z y x| ≤ v) (h₁ : |raw₁ Z y x| ≤ v) :
    (∀ i ∈ insert y A.old, 0 < (Z.ν i).w (x i)) ∧
    Z.Q.within A.old x ≤ Real.exp (2*v) * Z.Γ A.old x ∧
    Z.Q.within (insert y A.old) x ≤ Real.exp v * (Z.Q.within A.old x *
      (Z.ν y).w (x y) * mulF Z.K (arms A.old y) x) ∧
    Z.Q.within (insert y A.old) x ≤ Real.exp v * Z.Γ (insert y A.old) x := by
  have hex : ∃ z, 0 < Z.Q.w z ∧ ∀ i ∈ insert y A.old, z i = x i := by
    by_contra hh
    rw [Prob.within,Prob.mass_eq_sum] at hx
    exact not_le.mpr hx (sum_nonpos fun z hm =>
      le_of_not_gt fun h' => hh ⟨z,h',(mem_filter.mp hm).2⟩)
  obtain ⟨z,hz,he⟩ := hex
  have ho : ∀ i ∈ A.old, z i = x i := fun i hi => he i (mem_insert_of_mem hi)
  have h₀' := (abs_le.mp h₀).2
  have h₁' := abs_le.mp h₁
  rw [← raw₀_dep Z y z x he] at h₀'
  rw [← raw₁_dep Z y z x he] at h₁'
  have hcost : Real.log (Z.Q.within A.old z / Z.Γ A.old z) ≤ 2*v := by
    linarith only [score_decompose Z hy hz, h₀', h₁'.1]
  have hu := Z.Q.within_pos (insert y A.old) hz
  have hv := Z.Q.within_pos A.old hz
  have hA := graph_pos Z hz A.old
  have hg := graph_pos Z hz (insert y A.old)
  have hw := mul_pos (mul_pos hv (nu_pos Z hz y)) (arm_pos Z hz y)
  refine ⟨fun i hi => by rw [← he i hi];exact nu_pos _ hz _,?_,?_,?_⟩
  · rw [← Opt.within_dep Z.Q _ z x ho,← sameGamma Z _ z x ho]
    exact (div_le_iff₀ hA).mp ((Real.log_le_iff_le_exp (div_pos hv hA)).mp hcost)
  · rw [← Opt.within_dep Z.Q _ z x he,← Opt.within_dep Z.Q _ z x ho,
      ← he y (mem_insert_self ..),← arm_dep Z y z x he]
    exact (div_le_iff₀ hw).mp ((Real.log_le_iff_le_exp (div_pos hu hw)).mp h₁'.2)
  · rw [← Opt.within_dep Z.Q _ z x he,← sameGamma Z _ z x he]
    exact (div_le_iff₀ hg).mp ((Real.log_le_iff_le_exp (div_pos hu hg)).mp h₀')

private lemma budgets (hp : 4 ≤ p) :
    sc p 145 * Real.exp (2*sc p 163) ≤ Real.exp (sc p 165) ∧
      sc p 145 * Real.exp (sc p 163) * sc p 163 ≤ Real.exp (sc p 165) ∧
      Real.exp (sc p 163) * 2 ≤ Real.exp (sc p 165) := by
  have hp' : 1 ≤ p := by omega
  have h4 : 4 * sc p 163 ≤ sc p 165 := by
    have h := sc_two hp' 163
    have h' : sc p 163 ^ 3 ≤ sc p 165 := sc_pow_le hp' (by decide) (by omega)
    nlinarith [mul_nonneg (sq_nonneg (sc p 163)) (show 0 ≤ sc p 163 - 2 by linarith)]
  have h₁ : sc p 145 ≤ Real.exp (sc p 163) :=
    (sc_mono (j:=163) hp' (by decide)).trans (by linarith [Real.add_one_le_exp (sc p 163)])
  have h₂ : sc p 163 ≤ Real.exp (sc p 163) := by linarith [Real.add_one_le_exp (sc p 163)]
  have hi := sc_pos p 145
  have hj := sc_two hp' 163
  constructor
  · refine (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  constructor
  · refine (mul_le_mul (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le) h₂
      (by linarith) (by positivity)).trans ?_
    rw [← Real.exp_add,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  · apply le_trans (b:=Real.exp (sc p 163)*Real.exp (sc p 163))
    · exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)

private lemma separated (Z : OptResult A) (hy : y ∈ A.future) {i : I} (hi : i ∈ A.old)
    (x : I → V) :
    Z.Γ (insert y A.old) x =
       Z.Qtilde.within {i,y} x *
         (∏ j ∈ A.old.erase i, (Z.ν j).w (x j)) *
         kg Z.K A.old x * mulF Z.K (arms (A.old.erase i) y) x := by
  have hn : i ≠ y := by rintro rfl;exact Clone.not_old hy hi
  have h1 : arms A.old y = insert {i,y} (arms (A.old.erase i) y) := by
    unfold arms
    conv_lhs => rw [← insert_erase hi]
    rw [image_insert]
  have h2 : ({i,y}:Finset I) ∉ arms (A.old.erase i) y := by
    intro h
    obtain ⟨j,hj,he⟩ := mem_image.mp h
    have h' : i ∈ ({j,y}:Finset I) := by rw [he];simp
    rcases mem_insert.mp h' with rfl|h'
    · exact (mem_erase.mp hj).1 rfl
    exact hn (mem_singleton.mp h')
  have he : (Z.ν i).w (x i) * (Z.ν y).w (x y) * Z.K {i,y} x = Z.Qtilde.within {i,y} x := by
    have hm : ({i,y}:Finset I) ∈ A.edges :=
      Clone.arm_edge hy (mem_image.mpr ⟨i,hi,rfl⟩)
    rw [OptResult.K,ite_eq_left hm]
    have h := sep_kernel Z.Qtilde i y hn x
    rw [Z.Qtilde_marg,Z.Qtilde_marg,sep_within] at h
    exact h
  have hw : mulF Z.K (arms A.old y) x =
      Z.K {i,y} x * mulF Z.K (arms (A.old.erase i) y) x := by
    rw [h1,mulF,prod_insert h2]
    rfl
  rw [arm_graph Z hy,OptResult.Γ,hw,← he,
    ← mul_prod_erase A.old (fun j => (Z.ν j).w (x j)) hi]
  ring

private lemma root_prior (i : I) (hi : i ∈ F.D.live none) :
    F.prior (F.D.σ none i) = (F.Z none).ν i := by
  simp only [Wire.σ,prior,hi,ite_true]

private lemma root_mass (x : Wire.Space I J → V) :
    F.D.localMass F.prior none (F.D.O none) x =
      ∏ i ∈ (F.A none).old, ((F.Z none).ν i).w ((x ∘ F.D.σ none) i) := by
  apply prod_congr rfl
  intro i hi
  rw [root_prior i (mem_insert_of_mem hi)]
  rfl

private lemma priv_mass (j : J) (x : Wire.Space I J → V) :
    F.D.localMass F.prior (some j) ((F.D.O (some j)).erase (F.D.X j)) x =
      ∏ i ∈ (F.A (some j)).old.erase (F.X j),
        ((F.Z (some j)).ν i).w ((x ∘ F.D.σ (some j)) i) := by
  apply prod_congr rfl
  intro i hi
  have ha : i ∈ (F.A (some j)).old ∧ i ≠ F.X j := (mem_erase.mp hi).symm
  have hσ := F.D.σ_private j hi
  rw [Function.comp_apply,hσ]
  rw [prior,ite_eq_left ha]

private lemma old_at (hp : 4 ≤ p) (h : F.Prepared χ gate)
    {R : Wire.Source F.D F.prior F.localP} {x : Wire.Space I J → V}
    (hx : 0 < R.T.w x) (z : I → V) (hz : z = x ∘ F.D.σ none)
    (hn : ∀ i ∈ insert (F.y none) (F.A none).old, 0 < ((F.Z none).ν i).w (z i))
    (ho : (F.Z none).Q.within (F.A none).old z ≤
      Real.exp (2*sc p 163) * (F.Z none).Γ (F.A none).old z) :
    R.tO x ≤ Real.exp (sc p 165) * kg (F.K none) (F.D.O none) z := by
  subst z
  rw [R.centre x hx,root_mass]
  let w := ∏ i ∈ (F.A none).old, ((F.Z none).ν i).w ((x ∘ F.D.σ none) i)
  have hw : 0 < w := prod_pos fun i hi => hn i (mem_insert_of_mem hi)
  have hk : 0 ≤ kg (F.K none) (F.D.O none) (x ∘ F.D.σ none) :=
    prod_nonneg fun e _ => K_nn _ _ _
  apply (div_le_iff₀ hw).mpr
  unfold localP
  rw [show F.D.O none = (F.A none).old from rfl,padded_marg _ _ _ _ (subset_insert ..)]
  apply (old_upper F h _).trans
  apply (mul_le_mul_of_nonneg_left ho (sc_pos ..).le).trans
  change sc p 145 * (Real.exp _ * (w * kg (F.K none) (F.D.O none) (x ∘ F.D.σ none))) ≤ _
  exact le_trans (le_of_eq (by ring_nf; rfl))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (budgets hp).1 hk) hw.le)

private lemma new_at (hp : 4 ≤ p) (h : F.Prepared χ gate)
    {R : Wire.Source F.D F.prior F.localP} {x : Wire.Space I J → V}
    (hx : 0 < R.T.w x) (z : I → V) (hz : z = x ∘ F.D.σ none)
    (hn : ∀ i ∈ insert (F.y none) (F.A none).old, 0 < ((F.Z none).ν i).w (z i))
    (h₁ : (F.Z none).Q.within (insert (F.y none) (F.A none).old) z ≤
      Real.exp (sc p 163) * ((F.Z none).Q.within (F.A none).old z *
      ((F.Z none).ν (F.y none)).w (z (F.y none)) *
      mulF (F.K none) (F.D.mixEdges none) z))
    (h₂ : (F.Z none).Q.within (F.A none).old z ≤ sc p 163 * (F.P none).within (F.A none).old z) :
    R.S.tX x ≤ Real.exp (sc p 165) * mulF (F.K none) (F.D.mixEdges none) z := by
  subst z
  let z := x ∘ F.D.σ none
  let q := (F.P none).within (F.A none).old z
  let w := ((F.Z none).ν (F.y none)).w (z (F.y none))
  let u := mulF (F.K none) (F.D.mixEdges none) z
  have hq : 0 < q := (pos_live hx none).1.trans_le (Wire.within_sub _ (subset_insert ..) _)
  have hw : 0 < w := hn _ (mem_insert_self ..)
  have hu : 0 ≤ u := prod_nonneg fun e _ => K_nn _ _ _
  have he : F.prior F.D.hub = (F.Z none).ν (F.y none) :=
    root_prior _ (mem_insert_self ..)
  rw [R.future x hx,(pos_live hx none).2,he]
  unfold localP
  rw [show F.D.O none = (F.A none).old from rfl,padded_marg _ _ _ _ (subset_insert ..)]
  apply (div_le_iff₀ (mul_pos hq hw)).mpr
  have ht := h₁.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hw.le) hu) (Real.exp_pos _).le)
  refine (mul_le_mul (h.bound z) ht (Prob.mass_nonneg ..) (sc_pos ..).le).trans ?_
  change sc p 145 * (Real.exp (sc p 163) * (sc p 163 * q * w * u)) ≤ _
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (budgets hp).2.1 hu)
      (mul_pos hq hw).le)

private lemma leaf_at (hp : 4 ≤ p) (h : F.Prepared χ gate)
    {R : Wire.Source F.D F.prior F.localP} {x : Wire.Space I J → V}
    (hx : 0 < R.T.w x) (j : J)
    (h₀ : |raw₀ (F.Z (some j)) (F.y (some j)) (x ∘ F.D.σ (some j))| ≤ sc p 163)
    (h₁ : |raw₁ (F.Z (some j)) (F.y (some j)) (x ∘ F.D.σ (some j))| ≤ sc p 163) :
    R.S.tB j x ≤ Real.exp (sc p 165) *
      kg (F.K (some j)) (F.D.O (some j)) (x ∘ F.D.σ (some j)) *
      mulF (F.K (some j)) (F.D.mixEdges (some j)) (x ∘ F.D.σ (some j)) := by
  let b := some j
  let z := x ∘ F.D.σ b
  let q := (F.Z b).Q.within {F.X j,F.y b} z
  let w := ∏ i ∈ (F.A b).old.erase (F.X j), ((F.Z b).ν i).w (z i)
  let H := kg (F.K b) (F.D.O b) z
  let U := mulF (F.K b) (F.D.mixEdges b) z
  have ht := pos_live hx b
  obtain ⟨hh,hq',_⟩ := Arm.pos_input (F.tilt b) (F.ynew b) ht.1
  obtain ⟨hv,_,_,hG⟩ := local_control (F.Z b) (F.ynew b) hq' h₀ h₁
  have hw : 0 < w := prod_pos fun i hi =>
    hv i (mem_insert_of_mem (mem_erase.mp hi).2)
  have hh' : 0 < F.h b z := hh
  have hq : 0 < q := (h.ready j z hh').1
  have hm : (F.Z b).Qtilde.within {F.X j,F.y b} z ≤ 2*q := (h.ready j z hh').2.2.2.1
  have hH : 0 ≤ H := prod_nonneg fun e _ => K_nn _ _ _
  have hU : 0 ≤ U := prod_nonneg fun e _ => K_nn _ _ _
  have ho : ({F.X j,F.y b}:Finset I) ⊆ insert (F.y b) (F.A b).old :=
    insert_subset_iff.mpr ⟨mem_insert_of_mem (F.Xold j),singleton_subset_iff.mpr
      (mem_insert_self ..)⟩
  have he : (F.localP b).within {F.X j,F.y b} z = F.h b z * q := by
    unfold localP
    rw [padded_marg _ _ _ _ ho,Arm.change_within (F.tilt b) (h.dep j)]
  rw [R.private_ratio j x hx,priv_mass]
  change (F.localP b).w z / ((F.localP b).within {F.X j,F.y b} z * w) ≤
    Real.exp (sc p 165) * H * U
  rw [he]
  apply (div_le_iff₀ (mul_pos (mul_pos hh' hq) hw)).mpr
  rw [separated (F.Z b) (F.ynew b) (F.Xold j)] at hG
  rw [ht.2]
  refine (mul_le_mul_of_nonneg_left hG hh'.le).trans ?_
  have hle := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hm hw.le) hH) hU) (Real.exp_pos (sc p 163)).le) hh'.le
  apply hle.trans
  have hpos : 0 ≤ F.h b z * q * w := (mul_pos (mul_pos hh' hq) hw).le
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (budgets hp).2.2 hH) hU) hpos)

theorem source_bounds :
  ∀ᶠ p : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → k < p →
  ∀ (I V J : Type) [DecidableEq I] [Fintype I] [Fintype J] [Fintype V] [Nonempty V]
    (F : Program p k I V J) (χ : ℝ) (gate : (I → V) → Prop),
    F.Prepared χ gate → ∀ (R : Wire.Source F.D F.prior F.localP) x,
      F.good R gate x →
      R.tO x ≤ Real.exp (sc p 165) * kg (F.K none) (F.D.O none) (x ∘ F.D.σ none) ∧
      R.S.tX x ≤ Real.exp (sc p 165) *
        mulF (F.K none) (F.D.mixEdges none) (x ∘ F.D.σ none) ∧
      ∀ j, R.S.tB j x ≤ Real.exp (sc p 165) *
        kg (F.K (some j)) (F.D.O (some j)) (x ∘ F.D.σ (some j)) *
        mulF (F.K (some j)) (F.D.mixEdges (some j)) (x ∘ F.D.σ (some j)) := by
  filter_upwards [eventually_ge_atTop 4] with p hp
  intro k _ _ I V J _ _ _ _ _ F χ gate h R x hx
  obtain ⟨hx,_,_,h₀,h₁,hq,_,_⟩ := hx
  have hu := pos_live hx none
  have hw := (Arm.pos_input (F.tilt none) (F.ynew none) hu.1).2.1
  obtain ⟨hn,ho,ht,_⟩ := local_control (F.Z none) (F.ynew none) hw (h₀ none) (h₁ none)
  exact ⟨old_at hp h hx _ rfl hn ho, new_at hp h hx _ rfl hn ht hq,
    fun j => leaf_at hp h hx j (h₀ _) (h₁ _)⟩

end R3.Transfer.Program

end

/-! The common law of the copied old positions, and the homogeneous
arm generating all the new positions. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Promotion
open Site Params

variable {p k q : ℕ} {V : Type} [Fintype V] [Nonempty V]
  {A : OptProblem (Idx p k q) V}
  {L : Finset (Label p q)} {rep : Label p q → Fin (2^k)}

def ground (Z : OptResult A) (L : Finset (Label p q)) (rep : Label p q → Fin (2^k)) :=
  Prob.pi (Z.ν ∘ useRep L rep)

def center (Z : OptResult A) (L : Finset (Label p q)) (rep : Label p q → Fin (2^k)) :=
  view (useRep L rep) (old (2^k) L) A.edges A.faces Z.K (Z.F (energy p k))

def strand (Z : OptResult A) (L : Finset (Label p q)) (rep : Label p q → Fin (2^k)) :=
  arm (useRep L rep) (old (2^k) L) (first p k q) A.edges A.faces Z.K (Z.F (energy p k))

def shifted (Z : OptResult A) (ξ : Prob V) :=
  Function.update Z.ν (first p k q) ξ

def sound (Z : OptResult A) (ξ : Prob V) :=
  PromoInput p (shifted Z ξ) Z.K (Z.F (energy p k)) A.edges A.faces

theorem fst_old (k : ℕ) (L : Finset (Label p q)) : first p k q ∉ old (2^k) L :=
  (mem_sdiff.mp (fstY_mem _ _)).2

theorem fst_update (k : ℕ) (L : Finset (Label p q)) (rep : Label p q → Fin (2^k)) :
    useRep L rep (first p k q) = first p k q := fresh_image _ (fstY_mem _ _)

omit [Nonempty V] in
theorem shifted_old (Z : OptResult A) (ξ : Prob V) (i : Idx p k q) (hi : i ∈ old (2^k) L) :
    (shifted Z ξ ∘ useRep L rep) i = (Z.ν ∘ useRep L rep) i := by
  have he : useRep L rep i ≠ first p k q :=
    fun h => fst_old k L (h ▸ old_image (rep:=rep) i hi)
  exact Function.update_of_ne he _ _

omit [Nonempty V] in
theorem shifted_fresh (Z : OptResult A) (ξ : Prob V) (i : Idx p k q)
    (hi : i ∈ future (2^k) L) :
    (shifted Z ξ ∘ useRep L rep) i = ξ := by
  simp only [Function.comp_apply,fresh_image _ hi,shifted,Function.update_self]

theorem pair_value (G : Input V p k q) (Z : OptResult A) (L : Finset (Label p q))
    (r : Label p q) (rep : Label p q → Fin (2^k)) (ξ : Prob V) (H : sound Z ξ) :
    weighted (Prob.pi (shifted Z ξ ∘ useRep L rep))
        (view (useRep L rep) (region k L) A.edges A.faces Z.K (Z.F (energy p k)))
        (wins G Z L r rep) =
    (ξ.prod ξ).avg (fun w => fiberMass (ground Z L rep) (center Z L rep)
      (strand Z L rep) (Both G Z L r rep) w.1 w.2) := by
  have hs : second p k q ∈ future (2^k) L := mem_future_inr _ _ _
  have hne : second p k q ≠ first p k q := by simp [second,first,fstY]
  have hm : useRep L rep (second p k q) = useRep L rep (first p k q) :=
    (fresh_image _ hs).trans (fst_update k L rep).symm
  exact pair_fibers (fst_old k L) (mem_sdiff.mp hs).2 hne hm (shifted_old Z ξ)
    (shifted_fresh Z ξ _ (fstY_mem _ _)) (shifted_fresh Z ξ _ hs)
    (fun _ h => (H.capK _ h).1) (fun _ h => (H.capF _ h).1)
    _ (both_dep G Z L r rep)

theorem source_limit (hp : 1000 ≤ p) (hi : Fintype.card (Idx p k q) ≤ t p)
    (Z : OptResult A) (L : Finset (Label p q)) (rep : Label p q → Fin (2^k))
    (ξ : Prob V) (H : sound Z ξ) (S : Finset (Idx p k q)) (hs : S ⊆ future (2^k) L) :
    (ground Z L rep).avg (fun z => center Z L rep z * (ξ.avg (strand Z L rep z))^S.card) ≤ 2 := by
  have hm : ∀ i ∈ S, useRep L rep i = useRep L rep (first p k q) :=
    fun i hv => (fresh_image _ (hs hv)).trans (fst_update k L rep).symm
  have hd : ∀ i ∈ S, i ∉ old (2^k) L := fun _ hh => (mem_sdiff.mp (hs hh)).2
  have hc : ((old (2^k) L ∪ S).card:ℝ) ≤ sc p 4 := by
    refine le_trans (Nat.cast_le.mpr ((card_le_univ _).trans hi)) ?_
    rw [t_cast]
    exact sc_mono (by omega) (by decide)
  have h := PromoInput.bound H (drop_ready hp) (drop_margin hp) (useRep L rep) _ hc
  have hsplit (x : Idx p k q → V) :
      view (useRep L rep) (old (2^k) L ∪ S) A.edges A.faces Z.K (Z.F (energy p k)) x =
        center Z L rep x * ∏ i ∈ S, strand Z L rep x (x i) :=
    split_view _ _ _ (fst_old _ _) hd hm (fun _ he => (H.capK _ he).1) (fun _ he => (H.capF _ he).1) x
  unfold ground
  rw [← copies_avg hd (shifted_old (rep:=rep) Z ξ) (fun _ hi => shifted_fresh Z ξ _ (hs hi))
    (center Z L rep) (strand Z L rep) (view_dep _ _ _ _ _ _) (arm_dep _ _ _ _ _ _ _)]
  refine le_trans (le_of_eq ?_) h
  congr 1
  exact funext fun x => (hsplit x).symm

theorem source_one (hp : 1000 ≤ p) (hi : Fintype.card (Idx p k q) ≤ t p)
    (Z : OptResult A) (L : Finset (Label p q)) (rep : Label p q → Fin (2^k))
    (ξ : Prob V) (H : sound Z ξ) :
    (ground Z L rep).avg (fun z => center Z L rep z * ξ.avg (strand Z L rep z)) ≤ 2 := by
  have h := source_limit hp hi Z L rep ξ H {first p k q} (singleton_subset_iff.mpr (fstY_mem _ _))
  simpa only [card_singleton,pow_one] using h

end R3.Promotion

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3

theorem finish_star :
    ∀ᶠ p : ℕ in atTop, ∀ (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
      (χ : ℝ) (S : StarInput p χ I V), ∃ B : PathBundle I V, StarOutput S B := by
  apply finish_star_of_experiment
  intro I V _ _ _ _
  unfold Star.Engine
  intro π P E S₀ S H W d t b c ρ τ δ K h
  exact pair_experiment h

end R3

end

/-! Bounds for the common star experiment in §7 of Hexagon 2612.02598v2.
The central graph uses precisely the original old priors. -/
noncomputable section
open scoped Classical
open Finset Filter Real
namespace R3.Transfer.Program
open Params

variable {I V J : Type} [Fintype I] [DecidableEq I] [Fintype V] [Fintype J]
  {p k : ℕ} {χ : ℝ} {gate : (I → V) → Prop}

namespace Limits

variable (F : Program p k I V J)

private lemma arms_subset (b : Option J) :
    F.D.mixEdges b ⊆ arms (F.A b).old (F.y b) := by
  cases b
  · exact Subset.refl _
  case some j =>
    exact image_mono (fun i => ({i,F.y (some j)}:Finset I)) (erase_subset _ _)

private lemma edge (b : Option J) {e : Finset I} (he : e ∈ F.D.mixEdges b) :
    e ∈ (F.A b).edges := Clone.arm_edge (F.ynew b) (arms_subset F b he)

private lemma old_bound (u : F.Prepared χ gate) : BoundedFac F.H F.D.oldAll (sc p 400) :=
  F.D.lift_bound (.inl rfl) fun b _ he => (u.est b).bounded _ (Clone.old_edge he)

private lemma arm_bound (u : F.Prepared χ gate) : BoundedFac F.U F.D.mixAll (sc p 400) := by
  apply F.D.lift_bound (.inr rfl)
  intro b e he
  have hx := (u.est b).bounded _ (edge F b he)
  cases b with
  | none => exact hx
  | some j =>
    constructor
    · intro x z hxz
      have hy := hxz _ (Clone.arm_pair (Clone.not_old (F.ynew (some j)))
        (arms_subset F _ he)).2.1
      have hK : F.K (some j) e x = F.K (some j) e z := hx.1 _ _ hxz
      simp only [filtered,hy,hK]
    intro x
    simp only [filtered]
    split
    · exact hx.2 x
    exact ⟨le_rfl,(exp_pos _).le⟩

private lemma prices (e : Finset (Wire.Space I J)) (he : e ∈ F.D.mixAll) :
    0 ≤ F.price e ∧ F.price e ≤ sc p 240 := by
  obtain ⟨⟨b,f⟩,hf,rfl⟩ := mem_image.mp he
  have hh := Wire.mem_entries.mp hf
  unfold price Wire.dye
  rw [F.D.lift_on (.inr rfl) _ b f hh]
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (arms_subset F b hh)
  exact ⟨(F.Z b).good.caps _ (edge F b hh),(F.pre b).arm i hi _ (F.ynew b)⟩

private lemma fee (s : OptScale.Space p) (hk : k ≤ p) (i : Wire.Space I J) :
    exp (-sc p 10) ≤ F.alloc i ∧ F.alloc i ≤ 1 := by
  have h₀ : 0 < (Params.t p:ℝ) := sc_pos p 3
  have h₁ : 1 ≤ (Params.t p:ℝ) := sc_one p 3
  rw [alloc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity),one_mul,mul_comm]
  refine ⟨(s.alpha k hk).two.1.trans ((F.rate i.1).lo i.2),?_⟩
  apply ((F.rate i.1).hi i.2).trans
  apply (s.alpha k hk).packet.2.le.trans
  exact le_trans (show beta p / 2 ≤ 1 by
    unfold beta
    linarith only [inv_le_one_of_one_le₀ (sc_one p 80)]) (one_le_pow₀ h₁)

private lemma mixed (R : Wire.Source F.D F.prior F.localP)
    (e : Finset (Wire.Space I J)) (he : e ∈ F.D.mixAll)
    (x : Wire.Space I J → V) (hx : F.good R gate x) :
    F.U e x ≤ exp (F.price e + sc p 165) := by
  obtain ⟨⟨b,f⟩,hf,rfl⟩ := mem_image.mp he
  have hm := Wire.mem_entries.mp hf
  unfold U price Wire.dye
  rw [F.D.lift_on (.inr rfl) _ b f hm,F.D.lift_on (.inr rfl) _ b f hm]
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (arms_subset F b hm)
  let z := x ∘ F.D.σ b
  have hh : F.filtered b {i,F.y b} z ≤ F.K b {i,F.y b} z := by
    cases b with
    | none => exact le_rfl
    | some j =>
      simp only [filtered]
      split
      · exact le_rfl
      exact K_nn _ _ _
  apply hh.trans
  rcases (K_nn (F.Z b) {i,F.y b} z).eq_or_lt with h₀|h₀
  · exact h₀.ge.trans (exp_pos _).le
  exact (Real.log_le_iff_le_exp h₀).mp ((hx.2.2.1 b).2 i hi)

private lemma graph_valid (s : OptScale.Space p) (u : F.Prepared χ gate) :
    Count.Valid (Count.budget p) (F.Z none).ν (F.K none) (fun _ _ => 1)
      (F.A none).old (pairs (F.A none).old) ∅ := by
  have h := u.est none
  refine ⟨⟨⟨fun _ he => (mem_powersetCard.mp he).2,by simp⟩,
    Subset.refl _, empty_subset _,fun _ he => h.bounded _ (Clone.old_edge he),
    by simp [BoundedFac],?_,by simp⟩,?_,by simp⟩
  · intro e he f hf
    apply (h.tests.ku _ (Clone.old_edge he) f hf).trans
    exact add_le_add le_rfl (exp_le_exp.mpr (neg_le_neg (sc_mono s.hp
      (by decide : 500 ≤ 710))))
  intro e he
  exact le_trans (sub_le_self (1:ℝ) (inv_nonneg.mpr (sc_pos p 40).le))
    (h.tests.pairMean _ (Clone.old_edge he)).symm.le

private lemma graph_bound [Nonempty V] (s : OptScale.Space p) (r : Count.Ready p)
    (u : F.Prepared χ gate) :
    (Prob.pi (F.Z none).ν).avg (kg (F.K none) (F.A none).old) ≤ 2 := by
  have ht := (F.Z none).good.size
  rw [(F.pre none).sz] at ht
  have hS : (F.A none).old.card ≤ scN p 4 :=
    ((card_le_univ _).trans (Nat.le_of_succ_le ht)).trans
      (scN_mono s.hp (by decide : 3 ≤ 4))
  have h := graph_valid F s u
  have hm := Count.mass_two r hS h
  rw [h.view_self] at hm
  unfold Count.vw at hm
  simp only [mulF,prod_empty,mul_one] at hm
  exact hm

private lemma old_core [Nonempty V] (s : OptScale.Space p) (r : Count.Ready p)
    (u : F.Prepared χ gate) :
    (Prob.pi F.prior).avg (kg F.H (F.D.old none)) ≤ 2 := by
  have hπ : ∀ i ∈ (F.A none).old, (F.prior ∘ F.D.σ none) i = (F.Z none).ν i := by
    intro i hi
    have hm : i ∈ F.D.live none := mem_insert_of_mem hi
    change F.prior (none,i) = _
    simp [prior,hm]
  have htest : Count.Probe (Prob.pi (F.prior ∘ F.D.σ none)) id (F.Z none).ν (F.A none).old := by
    intro g
    simp only [id_eq,Prob.avg_pi_prod]
    exact prod_congr rfl fun i hi => congrArg (fun P : Prob V => P.avg (g i)) (hπ i hi)
  have hx := htest.avg (kg_dep (F.Z none) (F.A none).old)
  unfold H
  have he : kg (F.D.lift F.D.oldEdges F.K) (F.D.old none) =
      fun x => kg (F.K none) (F.D.O none) (x ∘ F.D.σ none) := funext (F.D.old_hub F.K)
  rw [he,←Prob.avg_map _ (fun x => x ∘ F.D.σ none)
    (kg (F.K none) (F.D.O none)),project_pi _ _ (F.D.slot_inj none)]
  exact hx.le.trans (graph_bound F s r u)

private lemma regular (s : OptScale.Space p) (R : Wire.Source F.D F.prior F.localP)
    (x : Wire.Space I J → V) (hx : F.good R gate x) :
    log (mulF F.H F.D.oldAll x) + sc p 250 ≤ oldCap p := by
  have h (b : Option J) : oldLogs (F.Z b) (x ∘ F.D.σ b) ≤ sc p 165 * sc p 260 := by
    have hc := (hx.2.2.1 b).1
    rw [(F.pre b).gap,Params.gap,inv_mul_eq_div] at hc
    exact (div_le_iff₀ (sc_pos _ _)).mp hc
  have hcount : (Fintype.card (Option J):ℝ) ≤ sc p 3 := by
    have hi : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨F.y none⟩
    rw [←t_cast]
    exact_mod_cast (Nat.le_mul_of_pos_right _ hi).trans F.size
  have hh := F.D.lift_log F.K x
  have htotal : log (mulF F.H F.D.oldAll x) ≤ Fintype.card (Option J) * (sc p 165 * sc p 260) :=
    hh.trans (by
      rw [←nsmul_eq_mul,←card_univ,←sum_const]
      exact sum_le_sum fun b _ => h b)
  let T := sc p 260
  have hT : 100 ≤ T := s.hi (by decide : 3 ≤ 260)
  have h₀ : 0 < T := sc_pos p 260
  have h₁ : 1 ≤ T := sc_one p 260
  have ht : (Fintype.card (Option J):ℝ) ≤ T :=
    hcount.trans (sc_mono s.hp (by decide : 3 ≤ 260))
  have hh' : (Fintype.card (Option J):ℝ) * (sc p 165 * sc p 260) ≤ T * (T * T) :=
    mul_le_mul ht (mul_le_mul_of_nonneg_right (sc_mono s.hp (by decide : 165 ≤ 260)) h₀.le)
      (mul_nonneg (sc_pos _ _).le h₀.le) h₀.le
  have ha : sc p 250 ≤ T := sc_mono s.hp (by decide : 250 ≤ 260)
  have hb : T^4 ≤ oldCap p := sc_pow_le s.hp (by decide : 260 < 280)
    (by have := s.big;omega)
  have hd : T ≤ T^3 := by simpa using pow_le_pow_right₀ h₁ (by decide : 1 ≤ 3)
  have he := mul_le_mul_of_nonneg_right hT (pow_nonneg h₀.le 3)
  linarith only [htotal,hh',ha,hb,hd,he,hT]

end Limits

theorem bounds_all :
  ∀ᶠ p : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → k < p →
  ∀ (I V J : Type) [DecidableEq I] [Fintype I] [Fintype J] [Fintype V] [Nonempty V]
    (F : Program p k I V J) (χ : ℝ) (gate : (I → V) → Prop),
    F.Prepared χ gate → ∀ R : Wire.Source F.D F.prior F.localP, F.Bounded R gate := by
  filter_upwards [OptScale.space_at,Count.ready] with p s r k _ hk I V J _ _ _ _ _ F χ gate h R
  exact ⟨Limits.old_bound F h,Limits.arm_bound F h,Limits.prices F,Limits.fee F s hk.le,
    Limits.old_core F s r h,Limits.mixed F R,Limits.regular F s R⟩

end R3.Transfer.Program

end

/-! Installing the additional arm gates at every receiver future.
The selected future can be copied on the whole block because the
conditions have identical one-future restrictions. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer.Meeting

variable {I V J : Type} [Fintype I] [DecidableEq I] [Fintype V] [Fintype J]
variable {p k : ℕ}

def gatePass (M : Meeting p k I V J) (x : I → V) : Prop :=
  ∀ j, (M.S none).gate (M.Y j) (x (M.S none).sel) (x (M.Y j))

lemma gate_dep (M : Meeting p k I V J) :
    Depends (insert (M.S none).sel (M.A none).old)
      (fun x => @ite ℝ (¬ M.gatePass x) (Classical.propDecidable _) 1 0) := by
  intro x y hxy
  have eq : M.gatePass x = M.gatePass y := by
    unfold gatePass
    apply propext
    apply forall_congr'
    intro j
    rw [hxy _ (mem_insert_self _ _),hxy _ (mem_insert_of_mem (M.Yold j))]
  by_cases h : M.gatePass y <;> simp [eq,h]

lemma gate_mass (M : Meeting p k I V J) (s : M.Seed) (u : M.Fields)
    (hh : ∀ x, s.h none x = 1) :
    ((M.build s u).localP none).mass (fun x => ¬ M.gatePass x) ≤ centreLoss p / 10 := by
  have he : s.P none = (M.Z none).Q := by
    apply Opt.prob_ext
    funext x
    rw [(s.tilt none).tilt,hh,one_mul]
  change ((s.P none).map (pad (M.A none).old (M.S none).sel s.v₀)).mass _ ≤ _
  rw [he,Prob.mass]
  apply le_trans (avg_pad (M.Z none).Q _ _ s.v₀ M.gate_dep).le
  refine le_trans ?_ M.passed.2
  apply Prob.mass_mono
  intro x hn
  obtain ⟨j,hj⟩ := not_forall.mp hn
  exact ⟨_,mem_image_of_mem _ (mem_univ j),hj⟩

lemma setting (M : Meeting p k I V J) (s : M.Seed) (u : M.Fields) :
    (M.build s u).Shift := by
  refine ⟨fun _ => M.ordinary,fun _ => M.cent,M.neigh,?_,?_,?_,?_⟩
  · intro _ i hi
    change M.coeff none i = _
    change i ∈ (M.A none).future at hi
    rw [coeff,ite_eq_left hi]
  · intro _ i hi
    change M.coeff none i = _
    change i ∈ (M.A none).old at hi
    rw [coeff,ite_eq_right (mem_sdiff.mp hi).2]
  · intro j i hi
    change M.coeff (some j) i = _
    change i ≠ M.X j at hi
    rw [coeff,ite_eq_right hi]
  · intro j
    exact ⟨M.inc j,M.inc_nn j,M.prior_shift j,M.small j⟩

lemma repeat_receiver (M : Meeting p k I V J) (s : M.Seed) (u : M.Fields)
    (x : Wire.Space I J → V) (hx : M.gatePass (x ∘ (M.build s u).D.σ none))
    (j : J) (z : I → V) (hz : (M.A (some j)).hard z)
    (he : ∀ i ∈ (M.build s u).D.live (some j), z i = x ((M.build s u).D.σ (some j) i)) :
    ∃ y, M.support (some j) y ∧ ∀ i ∈ (M.build s u).D.live (some j),
      y i = x ((M.build s u).D.σ (some j) i) := by
  let F := M.build s u
  let a := (M.S (some j)).sel
  let y : I → V := fun i => if i ∈ (M.A (some j)).future then z a else z i
  have hyold : ∀ i ∈ (M.A (some j)).old, z i = y i :=
    fun i hi => (ite_eq_right (mem_sdiff.mp hi).2).symm
  have hynew : ∀ i ∈ (M.A (some j)).future, z a = y i :=
    fun i hi => (ite_eq_left hi).symm
  have hnew : a ∈ (M.A (some j)).future := (M.S _).sel_mem
  have hy : (M.A (some j)).hard y :=
    (M.pre _).swap y fun i hi => ⟨z,a,hnew,hz,hyold,hynew i hi⟩
  refine ⟨y,⟨hy,?_⟩,?_⟩
  · intro i hi
    have h₁ : z (M.X j) = x F.D.hub := by
      rw [he (M.X j) (mem_insert_of_mem (M.Xold j))]
      exact congrArg x (F.D.σ_X j)
    have h₂ : z a = x (F.D.leaf j) := by
      rw [he a (mem_insert_self _ _)]
      exact congrArg x (F.D.σ_y j)
    rw [← hyold _ (M.Xold j),← hynew i hi,h₁,h₂]
    exact hx j
  · intro i hi
    apply Eq.trans _ (he i hi)
    rcases mem_insert.mp hi with hi | hi
    · change i = a at hi
      subst i
      exact (hynew a hnew).symm
    exact (hyold i hi).symm

theorem meet_legal {I V J : Type} [Fintype I] [DecidableEq I] [Fintype V] [Fintype J]
    [Nonempty V] {p k : ℕ} (M : Meeting p k I V J) (s : M.Seed) (u : M.Fields)
    (he : ∀ b, OptEstimates p k (M.Z b))
    (hs : ∀ b, Side p (M.Z b) (M.S b).sel)
    (hh : ∀ x, s.h none x = 1)
    (hd : ∀ j, Depends {M.X j,(M.S (some j)).sel} (s.h (some j)))
    (hb : ∀ j z, 0 < s.h (some j) z →
      basic p (M.Z (some j)) (M.S (some j)).sel (M.X j) z)
    (hscale : soloLoss p ≤ centreLoss p) :
    ∃ gate : (I → V) → Prop, (M.build s u).Legal (centreLoss p) gate := by
  refine ⟨M.gatePass,⟨⟨⟨hscale,le_rfl⟩,he,hs,?_,fun _ => hh,
    M.gate_mass s u hh,hd,hb⟩,M.setting s u,?_⟩⟩
  · intro x
    change s.h none x ≤ _
    rw [hh]
    exact Params.sc_one p 145
  · intro x hx hpos b
    obtain ⟨z,hz,hz'⟩ := (M.build s u).recover b _ (hpos b)
    cases b with
    | none => exact ⟨z,hz,hz'⟩
    | some j => exact M.repeat_receiver s u x hx j z hz hz'

theorem solo_legal {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
    [Nonempty V] {p k : ℕ} {A : OptProblem I V} {Z : OptResult A}
    (s : Solo p k Z) (he : OptEstimates p k Z) (hs : Side p Z s.y)
    (hh : ∀ x, s.h x ≤ sc p 145) (hscale : soloLoss p ≤ centreLoss p) :
    ∃ gate : (I → V) → Prop, s.build.Legal (soloLoss p) gate := by
  have hem : ¬ Nonempty Empty := fun ⟨i⟩ => i.elim
  refine ⟨fun _ => True,⟨⟨⟨le_rfl,hscale⟩,fun _ => he,fun _ => hs,hh,
    fun h => (hem h).elim,?_,fun j => j.elim,fun j => j.elim⟩,
      ⟨fun h => (hem h).elim,fun h => (hem h).elim,fun j => j.elim,
       fun h => (hem h).elim,fun h => (hem h).elim,fun j => j.elim,fun j => j.elim⟩,?_⟩⟩
  · simp only [Prob.mass,not_true_eq_false,ite_false,Prob.avg_zero]
    unfold soloLoss
    positivity
  intro x _ hx b
  exact s.build.recover b _ (hx b)

end R3.Transfer.Meeting

end

/-! Compatibility of the two orientations of a shared arm.
Repeated futures are projected at the selected position of each block. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer.Program
open Params

variable {p k : ℕ} {I V J : Type} [Fintype I] [DecidableEq I] [Fintype V] [Fintype J]
  (F : Program p k I V J)

lemma prior_hub : F.prior F.D.hub = (F.Z none).ν (F.y none) := by
  have h : F.D.y none ∈ F.D.live none := Finset.mem_insert_self _ _
  rw [Wire.hub,prior,ite_eq_left h]
  rfl

lemma prior_centre {i : I} (hi : i ∈ (F.A none).old) :
    F.prior (none,i) = (F.Z none).ν i := by
  have hh : i ∈ F.D.live none := mem_insert_of_mem hi
  rw [prior,ite_eq_left hh]

lemma ref_centre : F.reference none = source (F.Z none) (F.y none) := by
  funext i
  rw [reference,source]
  split
  · exact F.prior_hub
  · rename_i hi
    exact F.prior_centre (mem_sdiff.mpr ⟨mem_univ _,hi⟩)

lemma ref_receiver (j : J) (i : I) :
    F.reference (some j) i =
      if i ∈ (F.A (some j)).future then (F.Z none).ν (F.Y j)
      else if i = F.X j then (F.Z none).ν (F.y none) else (F.Z (some j)).ν i := by
  rw [reference]
  split
  · change F.prior (F.D.σ (some j) (F.D.y (some j))) = _
    rw [F.D.σ_y]
    exact F.prior_centre (F.Yold j)
  · rename_i hi
    have h₀ : i ∈ (F.A (some j)).old := mem_sdiff.mpr ⟨mem_univ _,hi⟩
    split
    · rename_i h
      subst i
      change F.prior (F.D.σ (some j) (F.D.X j)) = _
      rw [F.D.σ_X]
      exact F.prior_hub
    · rename_i hn
      have h' : i ∈ (F.D.O (some j)).erase (F.D.X j) := mem_erase.mpr ⟨hn,h₀⟩
      rw [F.D.σ_private j h',prior,ite_eq_left ⟨h₀,hn⟩]

variable (Q : Prob (Wire.Space I J → V))

private lemma fresh_index (b : Option J) (i : I) :
    (Q.map (fun x => x ∘ F.D.σ b)).marg i =
      Q.map (fun x => x (F.D.σ b i)) := by
  rw [Prob.marg,map_comp']
  rfl

lemma fresh_X (j : J) {i : I} (hi : i ∈ (F.A none).future) :
    F.fresh Q none i = F.fresh Q (some j) (F.X j) := by
  have hx := (mem_sdiff.mp (F.Xold j)).2
  rw [fresh,fresh,ite_eq_left hi,ite_eq_right hx,fresh_index,fresh_index]
  change _ = Q.map (fun x => x (F.D.σ (some j) (F.D.X j)))
  rw [F.D.σ_X]
  rfl

lemma fresh_Y (j : J) {i : I} (hi : i ∈ (F.A (some j)).future) :
    F.fresh Q none (F.Y j) = F.fresh Q (some j) i := by
  have hy := (mem_sdiff.mp (F.Yold j)).2
  rw [fresh,fresh,ite_eq_right hy,ite_eq_left hi,fresh_index,fresh_index]
  change _ = Q.map (fun x => x (F.D.σ (some j) (F.D.y (some j))))
  rw [F.D.σ_y]
  rfl

private lemma sep_swap (P : Prob (I → V)) (i j : I) :
    (sep P i j).map Prod.swap = sep P j i := by
  rw [sep,sep,map_comp']
  rfl

lemma exact_pair (T : Option J → Prob (I → V))
    (h : ∀ b, ∀ y ∈ (F.A b).future, ∀ i ∈ (F.A b).old,
      sep (T b) y i = sep (Q.map (fun x => x ∘ F.D.σ b)) (F.y b) i)
    (j : J) {a b : I} (ha : a ∈ (F.A none).future) (hb : b ∈ (F.A (some j)).future) :
    sep (T none) a (F.Y j) = sep (T (some j)) (F.X j) b := by
  rw [h none a ha _ (F.Yold j), ← sep_swap _ b (F.X j),h _ b hb _ (F.Xold j),sep_swap]
  unfold sep
  rw [map_comp',map_comp']
  congr 1
  funext z
  change (z (F.D.σ none (F.y none)), z (F.D.σ none (F.Y j))) =
    (z (F.D.σ (some j) (F.D.X j)), z (F.D.σ (some j) (F.D.y (some j))))
  rw [F.D.σ_X,F.D.σ_y]
  rfl

end R3.Transfer.Program

end

/-! The likelihood of a receiver is a ratio on its separating pair.
Only the rebased product with the pair kernel needs a uniform bound. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer

section Reweight
variable {α β : Type} [Fintype α] [Fintype β]

lemma lift_positive (P : Prob α) (f : α → β) {b : β} (hb : 0 < (P.map f).w b) :
    ∃ x, 0 < P.w x ∧ f x = b := by
  by_contra! hh
  apply (not_le.mpr hb)
  change (∑ a, if f a = b then P.w a else 0) ≤ 0
  apply sum_nonpos
  intro a _
  split
  next h => exact not_lt.mp (fun hp => hh a hp h)
  exact le_rfl

def ratio (P : Prob α) (f : α → β) (M : Prob β) (x : α) : ℝ :=
  M.w (f x) / (P.map f).w (f x)

lemma ratio_avg (P : Prob α) (f : α → β) (M : Prob β) (hd : M.ac (P.map f))
    (u : β → ℝ) :
    P.avg (fun x => ratio P f M x * u (f x)) = M.avg u := by
  rw [← Opt.avg_ratio hd u,Prob.avg_map]
  rfl

def replaceLaw (P : Prob α) (f : α → β) (M : Prob β) (hd : M.ac (P.map f)) :
    Prob α where
  w x := ratio P f M x * P.w x
  nn x := mul_nonneg (div_nonneg (M.nn _) ((P.map f).nn _)) (P.nn _)
  total := by
    have h := ratio_avg P f M hd (fun _ => 1)
    simp only [mul_one, M.avg_one] at h
    rw [← h]
    exact sum_congr rfl fun x _ => mul_comm ..

lemma replaceLaw_map (P : Prob α) (f : α → β) (M : Prob β) (hd : M.ac (P.map f)) :
    (replaceLaw P f M hd).map f = M := by
  apply Opt.prob_ext
  funext b
  rw [Prob.map_w, Prob.mass]
  let u := fun y => if y = b then (1:ℝ) else 0
  change (replaceLaw P f M hd).avg (fun x => u (f x)) = _
  trans P.avg (fun x => ratio P f M x * u (f x))
  · apply sum_congr rfl
    intro x _
    change ratio P f M x * P.w x * _ = _
    ring
  rw [ratio_avg P f M hd]
  simp [Prob.avg,u]

end Reweight

namespace Meeting

variable {p k : ℕ} {I V J : Type} [Fintype I] [DecidableEq I]
  [Fintype V] [Fintype J] (M : Meeting p k I V J)

def target (j : J) : Prob (V × V) := sep (M.Z none).Q (M.S none).sel (M.Y j)
def args (j : J) (x : I → V) : V × V := (x (M.X j),x (M.S (some j)).sel)

lemma target_lift (j : J) {z : V × V} (hz : 0 < (M.target j).w z) :
    ∃ x, 0 < (M.Z none).Q.w x ∧ (x (M.S none).sel,x (M.Y j)) = z :=
  lift_positive (M.Z none).Q (fun x => (x (M.S none).sel,x (M.Y j))) hz

lemma target_gate (j : J) {z : V × V} (hz : 0 < (M.target j).w z) :
    (M.S (some j)).gate (M.X j) z.2 z.1 := by
  obtain ⟨x,hx,rfl⟩ := M.target_lift j hz
  exact M.accepted j _ hx

lemma target_ac (j : J) : (M.target j).ac ((M.Z (some j)).Q.map (M.args j)) := by
  apply Opt.ac_iff.mpr
  rintro ⟨v,w⟩ hz
  let y := (M.S (some j)).sel
  have hy : y ≠ M.X j := by
    intro h
    have hv : y ∈ (M.A (some j)).old := by rw [h]; exact M.Xold j
    exact Clone.not_old (M.S (some j)).sel_mem hv
  let x : I → V := fun i => if i = y then w else v
  have hx : x (M.X j) = v := ite_eq_right hy.symm
  have hx' : x y = w := ite_eq_left rfl
  have h : (M.S (some j)).gate (M.X j) (x y) (x (M.X j)) := by
    rw [hx',hx]
    exact M.target_gate j hz
  have hp := (M.S (some j)).closed (M.X j) (mem_sdiff.mp (M.Xold j)).2 x h
  change 0 < (M.Z (some j)).Q.within {y,M.X j} x at hp
  rw [pair_comm, ← sep_within,hx,hx'] at hp
  exact hp

def tiltWeight : Option J → (I → V) → ℝ
  | none => fun _ => 1
  | some j => ratio (M.Z (some j)).Q (M.args j) (M.target j)

def tilted : Option J → Prob (I → V)
  | none => (M.Z none).Q
  | some j => replaceLaw (M.Z (some j)).Q (M.args j) (M.target j) (M.target_ac j)

lemma tilt_nonneg (b : Option J) (x : I → V) : 0 ≤ M.tiltWeight b x := by
  cases b with
  | none => exact zero_le_one
  | some j => exact div_nonneg ((M.target j).nn _) (((M.Z (some j)).Q.map (M.args j)).nn _)

lemma tilt_eq (b : Option J) (x : I → V) :
    (M.tilted b).w x = M.tiltWeight b x * (M.Z b).Q.w x := by
  cases b <;> simp [tilted,tiltWeight,replaceLaw]

lemma tilt_match (j : J) : sep (M.tilted none) (M.S none).sel (M.Y j) =
    sep (M.tilted (some j)) (M.X j) (M.S (some j)).sel :=
  (replaceLaw_map _ _ _ (M.target_ac j)).symm

lemma tilt_dep (j : J) : Depends {M.X j,(M.S (some j)).sel} (M.tiltWeight (some j)) := by
  intro x z h
  have h₁ := h (M.X j) (by simp)
  have h₂ := h (M.S (some j)).sel (by simp)
  simp only [tiltWeight,ratio,args,h₁,h₂]

lemma tilt_pass (j : J) (x : I → V) (hx : 0 < M.tiltWeight (some j) x) :
    (M.S (some j)).gate (M.X j) (x (M.S (some j)).sel) (x (M.X j)) := by
  have ht : 0 < (M.target j).w (M.args j x) := by
    apply lt_of_le_of_ne ((M.target j).nn _)
    intro h
    rw [tiltWeight,ratio,← h,zero_div] at hx
    exact lt_irrefl _ hx
  exact M.target_gate j ht

lemma tilt_ready (j : J) (x : I → V) (hx : 0 < M.tiltWeight (some j) x) :
    basic p (M.Z (some j)) (M.S (some j)).sel (M.X j) x :=
  ((M.val (some j)).stamp _ (M.Xold j) x (M.tilt_pass j x hx)).1

lemma tilt_cost (j : J) :
    (M.tilted (some j)).avg (R3.Transfer.J (M.Z (some j)) (M.S (some j)).sel) ≤
      (M.Z (some j)).E + (sc p 141)⁻¹ := by
  apply tilted_cond_le (M.tilt_eq (some j)) (M.tilt_dep j) (M.tilt_nonneg _)
  exact fun x hx => ((M.val (some j)).stamp _ (M.Xold j) x (M.tilt_pass j x hx)).2

lemma transfer_cap (hp : 10 ≤ p) : 2 * (2 * Real.exp (sc p 400)) ≤ Real.exp (sc p 401) := by
  have hl : 1 ≤ p := by omega
  have ha := Params.sc_two hl 400
  have hb := Params.sc_pow_le hl (by decide : 400 < 401) (by omega : 3 ≤ p)
  have hle : 3 + sc p 400 ≤ sc p 401 := by
    have h : 4 ≤ sc p 400 ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h (Params.sc_pos p 400).le]
  calc
    _ = (3+1) * Real.exp (sc p 400) := by ring
    _ ≤ Real.exp 3 * Real.exp (sc p 400) :=
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hle

lemma sep_major {A : OptProblem I V} (Z : OptResult A) (he : OptEstimates p k Z)
    (y i : I) (hy : y ∈ A.future) (hi : i ∈ A.old) (a b : V) :
    (sep Z.Q y i).w (a,b) ≤ 2 * Real.exp (sc p 400) * (Z.ν y).w a * (Z.ν i).w b := by
  have hi' : i ≠ y := fun h => Clone.not_old hy (h ▸ hi)
  let z := fun j => if j = y then a else b
  have hyz : z y = a := ite_eq_left rfl
  have hiz : z i = b := ite_eq_right hi'
  have hedge : {y,i} ∈ A.edges := by
    rw [pair_comm]
    exact Clone.arm_edge hy (mem_image.mpr ⟨i,hi,rfl⟩)
  have ht := Z.smooth_le _ hedge z
  rw [← sep_within Z.Q y i, ← sep_within Z.Qtilde y i, ← Z.K_sep y i hi'.symm hedge,
    hyz,hiz] at ht
  refine ht.trans ?_
  have h := (he.bounded _ hedge).2 z
  have hmul := mul_le_mul_of_nonneg_left h.2
    (mul_nonneg ((Z.ν y).nn a) ((Z.ν i).nn b))
  unfold Params.cap at hmul
  linarith only [hmul]

lemma receiver_cap (j : J) (x : I → V) :
    let Z := M.Z (some j)
    let i := M.X j
    let y := (M.S (some j)).sel
    M.tiltWeight (some j) x * Z.K {i,y} x * (Z.ν i).w (x i) * (Z.ν y).w (x y) ≤
      2 * (M.target j).w (M.args j x) := by
  intro Z i y
  rcases (M.tilt_nonneg (some j) x).eq_or_lt with hz|hz
  · rw [← hz,zero_mul,zero_mul,zero_mul]
    exact mul_nonneg (by norm_num) ((M.target j).nn _)
  have hi : i ∈ (M.A (some j)).old := M.Xold j
  have hy : y ∈ (M.A (some j)).future := (M.S (some j)).sel_mem
  have hi' : i ≠ y := fun h => Clone.not_old hy (h ▸ hi)
  have hedge : {i,y} ∈ (M.A (some j)).edges :=
    Clone.arm_edge hy (mem_image.mpr ⟨i,hi,rfl⟩)
  have hc := M.tilt_ready j x hz
  have hq : 0 < (sep Z.Q i y).w (x i, x y) := by rw [sep_within]; exact hc.1
  have hd : (sep Z.Qtilde i y).w (x i,x y) ≤ 2 * (sep Z.Q i y).w (x i,x y) := by
    rw [sep_within,sep_within]
    exact hc.2.2.2.1
  calc
    _ = M.tiltWeight (some j) x * ((Z.ν i).w (x i) * (Z.ν y).w (x y) * Z.K {i,y} x) := by ring
    _ = M.tiltWeight (some j) x * (sep Z.Qtilde i y).w (x i,x y) :=
      congrArg _ (Z.K_sep i y hi' hedge x)
    _ ≤ M.tiltWeight (some j) x * (2 * (sep Z.Q i y).w (x i,x y)) :=
      mul_le_mul_of_nonneg_left hd hz.le
    _ = _ := by
      change (M.target j).w (M.args j x) / (sep Z.Q i y).w (x i,x y) * _ = _
      field_simp

lemma tilt_valid (hp : 10 ≤ p) (he : OptEstimates p k (M.Z none))
    (b : Option J) :
    Change p (M.Z b) (M.S b).sel (M.tilted b) (M.tiltWeight b) := by
  refine ⟨M.tilt_nonneg b,M.tilt_eq b,?_⟩
  cases b with
  | none => exact Or.inl fun _ => rfl
  | some j =>
    refine Or.inr ⟨M.X j,M.Xold j,M.tilt_dep j,M.tilt_ready j,
      (M.Z none).ν (M.S none).sel,(M.Z none).ν (M.Y j),?_⟩
    intro x
    apply (M.receiver_cap j x).trans
    have h := sep_major (M.Z none) he _ _ (M.S none).sel_mem (M.Yold j)
      (x (M.X j)) (x (M.S (some j)).sel)
    refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (transfer_cap hp)
      (Prob.nn _ _)) (Prob.nn _ _)

end Meeting
end R3.Transfer

end

/-! The complementary products needed at mixed cuts. We verify the
hypotheses of the conditional-density lemma before any change of priors. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer.Program
open Params

variable {I V J : Type} [DecidableEq I] [Fintype I] [Fintype J] [Fintype V]
    {p k : ℕ} {χ : ℝ} {gate : (I → V) → Prop}
    (F : Program p k I V J)

private def sideArm (i : Wire.Space I J) (x : Wire.Space I J → V) :=
  mulF (F.K none) (arms ((F.A none).old.erase i.2) (F.y none)) (x ∘ F.D.σ none)

private def sideOld (j : J) (x : Wire.Space I J → V) :=
  kg (F.K (some j)) (F.D.O (some j)) (x ∘ F.D.σ (some j))

private def atCut (i : Wire.Space I J) (x : Wire.Space I J → V) :=
  mulF F.U (F.D.mixAll.filter (fun e => i ∈ e)) x

private def allArms (b : Option J) (x : Wire.Space I J → V) :=
  mulF (F.K b) (F.D.mixEdges b) (x ∘ F.D.σ b)

private lemma arm_nn (i : Wire.Space I J) (x : Wire.Space I J → V) : 0 ≤ F.sideArm i x :=
  prod_nonneg fun _ _ => K_nn _ _ _

private lemma side_nn (j : J) (x : Wire.Space I J → V) : 0 ≤ F.sideOld j x :=
  prod_nonneg fun _ _ => K_nn _ _ _

private lemma all_nn (b : Option J) (x : Wire.Space I J → V) : 0 ≤ F.allArms b x :=
  prod_nonneg fun _ _ => K_nn _ _ _

private lemma arm_depends (i : Wire.Space I J) (hi : i ∈ F.D.old none) :
    Depends (insert F.D.hub ((F.D.old none).erase i)) (F.sideArm i) := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  intro x y he
  refine prod_congr rfl fun e hem => K_dep _ _ _ _ ?_
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hem
  intro j hj
  rcases mem_insert.mp hj with rfl|hj
  · have hh := mem_image_of_mem (F.D.σ none) (mem_erase.mp hb).2
    exact he _ (mem_insert_of_mem (mem_erase.mpr
      ⟨(F.D.slot_inj none).ne (mem_erase.mp hb).1,hh⟩))
  · rw [mem_singleton.mp hj]
    exact he _ (mem_insert_self ..)

private lemma old_depends (j : J) :
    Depends (insert F.D.hub (F.D.priv j)) (F.sideOld j) := by
  intro x y he
  refine kg_dep (F.Z (some j)) _ _ _ (fun i hi => he _ ?_)
  by_cases hh : i = F.D.X j
  · rw [hh,F.D.σ_X]
    exact mem_insert_self ..
  exact mem_insert_of_mem (mem_image_of_mem _ (mem_erase.mpr ⟨hh,hi⟩))

private lemma arm_mean (i : I) (x : Wire.Space I J → V) :
    fibreAvg F.prior {F.D.hub} (F.sideArm (none,i)) x =
      omitted (F.Z none) (F.y none) i (x ∘ F.D.σ none) := by
  let g := fun v => mulF (F.K none) (arms ((F.A none).old.erase i) (F.y none))
    (Function.update (x ∘ F.D.σ none) (F.y none) v)
  have hu : F.prior F.D.hub = (F.Z none).ν (F.y none) := by
    change F.prior (none,F.y none) = _
    rw [prior,ite_eq_left (show F.y none ∈ F.D.live none from mem_insert_self ..)]
  refine Eq.trans ?_ ((Prob.avg_pi_apply F.prior F.D.hub g).trans (by rw [hu];rfl))
  unfold fibreAvg
  apply congrArg (Prob.pi F.prior).avg
  funext y
  unfold sideArm g
  congr 1
  funext j
  by_cases hj : j = F.y none
  · subst j
    rw [Function.update_self]
    simp [Function.comp_apply,splice,Wire.hub,Program.D,Wire.σ]
  rw [Function.update_of_ne hj]
  simp [Function.comp_apply,splice,Wire.hub,Program.D,Wire.σ,hj]

private lemma same_prior [Nonempty V] {ν μ : I → Prob V} {S : Finset I}
    (hπ : ∀ i ∈ S, ν i = μ i) {f : (I → V) → ℝ} (hf : Depends S f) :
    (Prob.pi ν).avg f = (Prob.pi μ).avg f := by
  let σ := fun i : ↥S => i.val
  have hs : Function.Injective σ := Subtype.val_injective
  let g := fun z : ↥S → V => f (Function.extend σ z (fun _ => Classical.arbitrary V))
  have he (x : I → V) : g (x ∘ σ) = f x :=
    hf _ x fun i hi => hs.extend_apply (x ∘ σ) (fun _ => Classical.arbitrary V) ⟨i,hi⟩
  have hr (ξ : I → Prob V) : (Prob.pi ξ).avg f = (Prob.pi (ξ ∘ σ)).avg g := by
    rw [← project_pi ξ σ hs,Prob.avg_map]
    simp only [he]
  rw [hr ν,hr μ,show ν ∘ σ = μ ∘ σ from funext (fun i => hπ _ i.property)]

private lemma old_mean [Nonempty V] (j : J) (x : Wire.Space I J → V) :
    fibreAvg F.prior (F.D.priv j) (F.sideOld j) x =
      (Prob.pi (F.Z (some j)).ν).avg (fun z =>
        kg (F.K (some j)) (F.D.O (some j))
          (Function.update z (F.X j) (x F.D.hub))) := by
  let b := some j
  let S := (F.D.O b).erase (F.D.X j)
  let G := kg (F.K b) (F.D.O b)
  have hu : ∀ i ∈ S, (F.prior ∘ F.D.σ b) i = (F.Z b).ν i := by
    intro i hi
    have hi' : i ∈ (F.A b).old ∧ i ≠ F.X j := (mem_erase.mp hi).symm
    rw [Function.comp_apply, F.D.σ_private j hi,prior,ite_eq_left hi']
  have hdep := kg_dep (F.Z b) (F.D.O b)
  refine (Wire.fibre_project F.prior (F.D.σ b) (F.D.slot_inj b) S G x).trans ?_
  unfold fibreAvg
  refine (same_prior hu (f:=fun y => G (splice S y (x ∘ F.D.σ b))) ?_).trans ?_
  · intro y z h
    apply hdep
    intro i _
    by_cases hi : i ∈ S
    · simp only [splice,hi,ite_true,h i hi]
    · simp only [splice,hi,ite_false]
  · apply congrArg (Prob.pi (F.Z b).ν).avg
    funext y
    apply hdep
    intro i hi
    by_cases he : i = F.D.X j
    · subst i
      simp only [splice,S,notMem_erase,ite_false,Function.comp_apply]
      rw [F.D.σ_X]
      exact (Function.update_self (F.X j) (x F.D.hub) y).symm
    have he' : i ∈ S := mem_erase.mpr ⟨he,hi⟩
    rw [splice,ite_eq_left he', Function.update_of_ne (show i ≠ F.X j from he)]

private lemma root_decomp (i : I) (hi : i ∈ (F.A none).old) (x : Wire.Space I J → V) :
    F.allArms none x =
      F.K none {i,F.y none} (x ∘ F.D.σ none) * F.sideArm (none,i) x := by
  have hn : i ≠ F.y none := by rintro he;exact Clone.not_old (F.ynew none) (he ▸ hi)
  have h₁ : arms (F.A none).old (F.y none) =
      insert {i,F.y none} (arms ((F.A none).old.erase i) (F.y none)) := by
    unfold arms
    conv_lhs => rw [← insert_erase hi]
    rw [image_insert]
  have h₂ : ({i,F.y none}:Finset I) ∉ arms ((F.A none).old.erase i) (F.y none) := by
    intro h
    obtain ⟨j,hj,he⟩ := mem_image.mp h
    have h' : i ∈ ({j,F.y none}:Finset I) := by rw [he];simp
    rcases mem_insert.mp h' with rfl|h'
    · exact (mem_erase.mp hj).1 rfl
    exact hn (mem_singleton.mp h')
  change mulF _ (arms (F.A none).old (F.y none)) _ = _
  rw [h₁,mulF,prod_insert h₂]
  rfl

include F in
private lemma sizes : Fintype.card I ≤ scN p 3 ∧ Fintype.card J ≤ scN p 3 := by
  have hI : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨F.y none⟩
  have hJ : Fintype.card (Option J) = Fintype.card J + 1 := Fintype.card_option
  have h := F.size
  unfold Params.t at h
  rw [hJ] at h
  constructor <;> nlinarith

variable {F} {R : Wire.Source F.D F.prior F.localP} {x : Wire.Space I J → V}

private lemma filter_eq (hx : F.good R gate x) (b : Option J) (e : Finset I) :
    F.filtered b e (x ∘ F.D.σ b) = F.K b e (x ∘ F.D.σ b) := by
  cases b with
  | none => rfl
  | some j =>
    have h := hx.2.2.2.2.2.2.2 j
    have he : F.D.σ (some j) (F.y (some j)) = F.D.leaf j := F.D.σ_y j
    simp only [filtered,Function.comp_apply,he,h,ite_true]

private lemma arm_factor (hx : F.good R gate x) (b : Option J) :
    mulF (F.filtered b) (F.D.mixEdges b) (x ∘ F.D.σ b) = F.allArms b x :=
  prod_congr rfl fun e _ => filter_eq hx b e

private lemma at_single {i : Wire.Space I J} (hi : i ∈ F.D.old none)
    (hn : ∀ j, F.D.leaf j ≠ i) (x : Wire.Space I J → V) :
    F.atCut i x * F.sideArm i x = F.allArms none x := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  have hY (j : J) : F.D.Y j ≠ a := by
    intro h
    exact hn j (congrArg (fun i => (none,i)) h)
  change F.atCut (none,a) x * F.sideArm (none,a) x = _
  rw [atCut,U,F.D.incident_prod F.filtered a ha]
  have ht : (∏ j, if F.D.Y j = a then mulF (F.filtered (some j))
      (F.D.mixEdges (some j)) (x ∘ F.D.σ (some j)) else 1) = 1 :=
    prod_eq_one fun j _ => ite_eq_right (hY j)
  rw [ht,mul_one,F.root_decomp a ha]
  rfl

private lemma at_leaf (hx : F.good R gate x) (j : J) :
    F.atCut (F.D.leaf j) x * F.sideArm (F.D.leaf j) x =
      F.allArms none x * F.allArms (some j) x := by
  unfold atCut U Wire.leaf
  rw [F.D.incident_prod F.filtered _ (F.D.own j)]
  have ht : (∏ k, if F.D.Y k = F.D.Y j then mulF (F.filtered (some k))
      (F.D.mixEdges (some k)) (x ∘ F.D.σ (some k)) else 1) = F.allArms (some j) x := by
    rw [prod_eq_single_of_mem j (mem_univ j) (fun k _ hk => ite_eq_right (F.D.inj.ne hk)),
      ite_eq_left rfl,arm_factor hx]
  rw [ht,F.root_decomp _ (F.D.own j),filter_eq hx]
  rw [mul_right_comm]
  rfl

private lemma arm_limit (hp : 4 ≤ p) (hb : F.Bounded R gate) (hx : F.good R gate x)
    (b : Option J) :
    Real.exp (sc p 165) * F.allArms b x ≤ Real.exp (sc p 241) := by
  have hcard : (F.D.mixEdges b).card ≤ Fintype.card I := by
    cases b <;> exact card_image_le.trans (card_le_univ _)
  have hK (e : Finset I) (he : e ∈ F.D.mixEdges b) :
      F.K b e (x ∘ F.D.σ b) ≤ Real.exp (sc p 240 + sc p 165) := by
    have hm : e.image (F.D.σ b) ∈ F.D.mixAll := mem_image.mpr ⟨(b,e),Wire.mem_entries.mpr he,rfl⟩
    have h := hb.ubound _ hm x hx
    rw [U,F.D.lift_on (.inr rfl) _ _ _ he,filter_eq hx] at h
    exact h.trans (Real.exp_le_exp.mpr (add_le_add_left (hb.limits _ hm).2 _))
  have hc : (↑(F.D.mixEdges b).card:ℝ) ≤ sc p 3 := by
    unfold sc
    exact_mod_cast hcard.trans F.sizes.1
  have hp' : 1 ≤ p := by omega
  have hm := sc_mono (i:=165) (j:=240) hp' (by decide)
  have ht := hc.trans (sc_mono (j:=240) hp' (by decide))
  have hu : sc p 165 + (F.D.mixEdges b).card * (sc p 240 + sc p 165) ≤ sc p 241 := by
    have h1 := sc_two hp' 240
    have hs : 4 ≤ sc p 240 := (show (4:ℝ) ≤ p by exact_mod_cast hp).trans
      (le_sc hp' (by decide))
    have h2 : (sc p 240)^3 ≤ sc p 241 := sc_pow_le hp' (by decide) (by omega)
    have h3 := mul_le_mul ht (add_le_add_right hm (sc p 240))
      (add_nonneg (sc_pos ..).le (sc_pos ..).le) (sc_pos ..).le
    nlinarith only [h1,h2,h3,hm,mul_nonneg (sq_nonneg (sc p 240))
      (sub_nonneg.mpr hs)]
  refine (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (s:=F.D.mixEdges b) (fun e _ => K_nn (F.Z b) e (x ∘ F.D.σ b))
      hK) (Real.exp_pos (sc p 165)).le).trans ?_
  rw [← Real.exp_sum,sum_const,nsmul_eq_mul,← Real.exp_add]
  exact Real.exp_le_exp.mpr hu


private lemma branch_omit [Nonempty V] (h : F.Prepared χ gate) (hx : F.good R gate x)
    (j : J) : fibreAvg F.prior (F.D.priv j) (F.sideOld j) x ≤ 2 := by
  let b := some j
  have ht := hx.1.trans_le (R.T.map_ge (fun z => z ∘ F.D.σ b) x)
  rw [R.project] at ht
  have hh := (Arm.pos_input (F.tilt b) (F.ynew b) (padded_pos ht).2).1
  have he : (x ∘ F.D.σ b) (F.X j) = x F.D.hub := congrArg x (F.D.σ_X j)
  have h' := (h.ready j _ hh).2.2.2.2.2
  rw [he] at h'
  rw [F.old_mean]
  exact h'

private lemma cut_pos (hB : F.Bounded R gate) (i : Wire.Space I J) (x : Wire.Space I J → V) :
    0 ≤ F.atCut i x :=
  prod_nonneg fun e he => ((hB.boundedU e (mem_filter.mp he).1).2 x).1

private def Raw (F : Program p k I V J) (R : Wire.Source F.D F.prior F.localP)
    (gate : (I → V) → Prop) :=
  ∀ x, F.good R gate x →
    R.S.tX x ≤ Real.exp (sc p 165) * F.allArms none x ∧
    ∀ j, R.S.tB j x ≤ Real.exp (sc p 165) * F.sideOld j x * F.allArms (some j) x

private lemma covered [Nonempty V] (hp : 4 ≤ p) (h : F.Prepared χ gate)
    (hb : F.Bounded R gate) (hr : F.Raw R gate) :
    R.S.Covers p (F.good R gate) F.sideArm F.sideOld F.atCut := by
  refine ⟨F.arm_depends,fun i _ => F.arm_nn i,?_,F.old_depends,F.side_nn,
    fun j _ hx => branch_omit h hx j,fun i _ => cut_pos hb i,?_,?_⟩
  · intro i hi x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    change fibreAvg F.prior {F.D.hub} (F.sideArm (none,a)) x ≤ 2
    rw [F.arm_mean]
    exact hx.2.2.2.2.2.2.1 a ha
  · intro i hi hn x hx
    rw [mul_assoc,at_single hi hn x]
    exact (hr x hx).1.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (sc_mono (by omega) (by decide))) (F.all_nn _ _))
  intro j x hx
  have hu := R.S.nb j x
  have ha := F.all_nn none x
  have ho := F.side_nn j x
  have hb' := F.all_nn (some j) x
  have hi : sc p 165 + sc p 165 ≤ sc p 167 := by
    nlinarith [sc_pow_le (i:=165) (j:=167) (C:=2) (by omega : 1 ≤ p) (by decide) (by omega),
      sc_two (by omega : 1 ≤ p) 165]
  rw [mul_assoc (Real.exp (sc p 167)), at_leaf hx]
  refine (mul_le_mul (hr x hx).1 ((hr x hx).2 j) hu (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hi) (mul_nonneg ha hb')) ho)
  rw [Real.exp_add]
  exact le_of_eq (by ring)

private lemma total_limit (hp : 4 ≤ p) (hb : F.Bounded R gate) (hr : F.Raw R gate)
    (hx : F.good R gate x) :
    R.S.R x ≤ Real.exp (sc p 242) * mulF F.H (F.D.oldAll \ pairs (F.D.old none)) x := by
  rw [H, F.D.old_rest F.K]
  refine R.S.rbound hp F.sizes.2 F.side_nn
    (G:=F.good R gate) (fun _ ht => (hr _ ht).1.trans (arm_limit hp hb ht none)) ?_ x hx
  intro j z hz
  refine ((hr _ hz).2 j).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (arm_limit hp hb hz (some j)) (F.side_nn j z)

theorem isolate_all :
    ∀ᶠ p : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → k < p →
    ∀ (I V J : Type) [DecidableEq I] [Fintype I] [Fintype J] [Fintype V] [Nonempty V]
      (F : Program p k I V J) (χ : ℝ) (gate : (I → V) → Prop),
      F.Prepared χ gate → ∀ (R : Wire.Source F.D F.prior F.localP), F.Bounded R gate →
      (∀ x, F.good R gate x →
        R.S.R x ≤ Real.exp (sc p 242) * mulF F.H (F.D.oldAll \ pairs (F.D.old none)) x) ∧
      ∀ i ∈ F.D.old none, ∃ W : (Wire.Space I J → V) → ℝ,
        Depends (univ.erase i) W ∧ (∀ x, 0 ≤ W x) ∧
        (∀ g : (Wire.Space I J → V) → ℝ, Depends (F.D.old none) g →
          (∀ x, 0 ≤ g x) → (Prob.pi F.prior).avg (fun x => g x * W x) ≤
            4 * (Prob.pi F.prior).avg g) ∧
        ∀ x, F.good R gate x →
          R.S.R x ≤ Real.exp (sc p 167) * mulF F.U
            (F.D.mixAll.filter (fun e => i ∈ e)) x * W x := by
  filter_upwards [source_bounds,eventually_ge_atTop 4] with p hs hp
  intro k hk hk' I V J _ _ _ _ _ F χ gate h R hb
  have hr : F.Raw R gate := fun x hx => (hs k hk hk' I V J F χ gate h R x hx).2
  exact ⟨fun _ hx => total_limit hp hb hr hx, R.S.isolate (covered hp h hb hr)⟩

end R3.Transfer.Program

end

/-! The partition of the original future labels into one new role
and the still future labels. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Promotion
open Site Params Pressure

variable {p k q : ℕ} {V : Type} [Fintype V]
  {A B : OptProblem (Idx p k q) V} {L : Finset (Label p q)}
  {r : Label p q} {rep : Label p q → Fin (2^k)} {e : Finset (Idx p k q)}

def born (k : ℕ) (r : Label p q) : Finset (Idx p k q) :=
  (univ : Finset (Fin (2^k))).image fun j => Sum.inl (r,j)

def later (k : ℕ) (L : Finset (Label p q)) (r : Label p q) :=
  future (2^k) (insert r L)

theorem born_mem (r : Label p q) (i : Fin (2^k)) : Sum.inl (r,i) ∈ born k r :=
  mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem born_some (k : ℕ) (r : Label p q) : (born k r).Nonempty := ⟨_,born_mem _ 0⟩

theorem later_some (k : ℕ) (L : Finset (Label p q)) (r : Label p q) :
    (later k L r).Nonempty := ⟨_,fstY_mem _ _⟩

theorem born_fresh (k : ℕ) (hr : r ∉ L) : born k r ⊆ future (2^k) L := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact (mem_future_inl _ _).mpr hr

theorem new_old (k : ℕ) (L : Finset (Label p q)) (r : Label p q) :
    old (2^k) (insert r L) = old (2^k) L ∪ born k r := by
  ext i
  cases i with
  | inl t =>
    obtain ⟨s,j⟩ := t
    simp [born,or_comm,eq_comm]
  | inr j => simp [old,born]

theorem old_step (k : ℕ) (L : Finset (Label p q)) (r : Label p q) :
    old (2^k) L ⊆ old (2^k) (insert r L) := by
  rw [new_old]
  exact subset_union_left

theorem later_mem (i : Idx p k q) :
    i ∈ later k L r ↔ i ∉ old (2^k) L ∧ i ∉ born k r := by
  constructor
  · intro hi
    have h := (mem_sdiff.mp hi).2
    rw [new_old,mem_union,not_or] at h
    exact h
  · intro hi
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    rw [new_old,mem_union,not_or]
    exact hi

theorem later_fresh (k : ℕ) (L : Finset (Label p q)) (r : Label p q) :
    later k L r ⊆ future (2^k) L := by
  intro i hi
  exact mem_sdiff.mpr ⟨mem_univ _,((later_mem _).mp hi).1⟩

theorem born_disjoint (k : ℕ) (L : Finset (Label p q)) (r : Label p q) :
    Disjoint (born k r) (later k L r) := by
  exact disjoint_left.mpr fun i hi hj => ((later_mem _).mp hj).2 hi

theorem born_or_later {i : Idx p k q} (hi : i ∈ future (2^k) L) (r : Label p q) :
    i ∈ born k r ∨ i ∈ later k L r :=
  or_iff_not_imp_left.mpr fun hn => (later_mem _).mpr ⟨(mem_sdiff.mp hi).2,hn⟩

theorem partition_all (k : ℕ) (L : Finset (Label p q)) (r : Label p q) :
    old (2^k) L ∪ (born k r ∪ later k L r) = univ := by
  ext i
  rw [mem_union,mem_union]
  exact iff_true_intro (Or.imp_right (fun h => born_or_later h r) (old_or_fresh L i)) |>.trans
    (iff_true_intro (mem_univ _)).symm

theorem old_eq (hf : A.future = future (2^k) L) : A.old = old (2^k) L := by
  ext i
  constructor
  · intro hi
    by_contra h
    apply (mem_sdiff.mp hi).2
    rw [hf]
    exact mem_sdiff.mpr ⟨mem_univ _,h⟩
  · intro hi
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    rw [hf]
    exact fun h => (mem_sdiff.mp h).2 hi

theorem retained_source (hf : A.future = future (2^k) L)
    (h : e ∈ Copies.retained (useRep L rep) A.edges) : e ∈ A.edges := by
  obtain ⟨hm,hinj⟩ := Copies.retained_iff.mp h
  have hcard := (mem_powersetCard.mp (mem_filter.mp hm).1).2
  rw [card_image_of_injOn hinj] at hcard
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hcard⟩,?_⟩
  rw [OptProblem.allowed,hf]
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi,hi'⟩ := mem_inter.mp hi
  obtain ⟨hj,hj'⟩ := mem_inter.mp hj
  exact hinj hi hj ((fresh_image _ hi').trans (fresh_image _ hj').symm)

theorem retained_shape (hf : A.future = future (2^k) L)
    (h : e ∈ Copies.retained (useRep L rep) A.edges) :
    e ⊆ old (2^k) L ∨ ∃ i ∈ old (2^k) L, ∃ j ∈ future (2^k) L, e = {i,j} := by
  have he := Opt.edge_cases A (retained_source hf h)
  rw [old_eq hf,hf] at he
  exact he.imp_left fun h => (mem_powersetCard.mp h).1

theorem retained_target (hf : A.future = future (2^k) L) (hb : B.future = later k L r)
    (rep : Label p q → Fin (2^k)) : Copies.retained (useRep L rep) A.edges ⊆ B.edges := by
  intro e he
  obtain ⟨h₁,h₂⟩ := mem_filter.mp (retained_source hf he)
  refine mem_filter.mpr ⟨h₁,?_⟩
  unfold OptProblem.allowed at h₂ ⊢
  rw [hf] at h₂
  rw [hb]
  exact le_trans (card_le_card (inter_subset_inter (Subset.refl _) (later_fresh k L r))) h₂

theorem edge_arm {I : Type} [Fintype I] [DecidableEq I] {A : OptProblem I V}
    {i j : I} (hi : i ∈ A.old) (hj : j ∈ A.future) : ({i,j} : Finset I) ∈ A.edges := by
  have hne : i ≠ j := fun he => (mem_sdiff.mp hi).2 (he.symm ▸ hj)
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,card_pair hne⟩,?_⟩
  apply one_scope A hj
  intro x hx
  rw [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact mem_insert_of_mem hi
  · exact mem_insert_self _ _

theorem arm_preserved (hf : A.future = future (2^k) L)
    (rep : Label p q → Fin (2^k)) {i j : Idx p k q}
    (hi : i ∈ old (2^k) L) (hj : j ∈ future (2^k) L) :
    ({i,j} : Finset _) ∈ Copies.retained (useRep L rep) A.edges := by
  have hy : useRep L rep j ∈ A.future := by rw [hf,fresh_image _ hj]; exact fstY_mem _ _
  have hx : useRep L rep i ∈ A.old := by rw [old_eq hf]; exact old_image _ hi
  have hne : useRep L rep i ≠ useRep L rep j := fun he => (mem_sdiff.mp hx).2 (he.symm ▸ hy)
  refine Copies.retained_iff.mpr ⟨?_,?_⟩
  · rw [image_insert,image_singleton]
    exact edge_arm hx hy
  · intro a ha b hb he
    rw [mem_coe,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | contradiction | exact (hne he.symm).elim

theorem extra_shape (hf : A.future = future (2^k) L) (hb : B.future = later k L r)
    (h : e ∈ uncharged A B (useRep L rep)) :
    e ⊆ old (2^k) (insert r L) ∨ ∃ i ∈ born k r, ∃ j ∈ later k L r, e = {i,j} := by
  obtain ⟨he,hn⟩ := mem_sdiff.mp h
  have hu := Opt.edge_cases B he
  rw [old_eq (show B.future = future (2^k) (insert r L) from hb),hb] at hu
  rcases hu with ho|⟨i,hi,j,hj,rfl⟩
  · exact Or.inl (mem_powersetCard.mp ho).1
  rw [new_old,mem_union] at hi
  exact Or.inr ⟨i,hi.resolve_left (fun hx => hn (arm_preserved hf rep hx (later_fresh _ _ _ hj))),j,hj,rfl⟩

theorem cross_extra (_hf : A.future = future (2^k) L) (hb : B.future = later k L r)
    (rep : Label p q → Fin (2^k)) (hr : r ∉ L) {i j : Idx p k q}
    (hi : i ∈ born k r) (hj : j ∈ later k L r) :
    ({i,j} : Finset _) ∈ uncharged A B (useRep L rep) := by
  have hx : i ∈ B.old := by
    rw [old_eq (show B.future = future (2^k) (insert r L) from hb),new_old]
    exact mem_union_right _ hi
  have hy : j ∈ B.future := hb.symm ▸ hj
  refine mem_sdiff.mpr ⟨edge_arm hx hy,fun h => ?_⟩
  have hinj := (Copies.retained_iff.mp h).2
  have hxy := hinj (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
    ((fresh_image _ (born_fresh k hr hi)).trans (fresh_image _ (later_fresh _ _ _ hj)).symm)
  exact ((later_mem _).mp hj).2 (hxy ▸ hi)

end R3.Promotion

end

/-! Use a single accepted transcript for all the blocks of the system. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer

variable {I G V B : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype V] [Fintype B] {p : ℕ} {χ ε : ℝ} {S : StarInput p χ G V}
    {Z : PathBundle G V}

lemma Route.view [Nonempty V] (R : Route S I) (ho : R.outside)
    (hz : StarOutput S Z) (O : Finset I) :
    Seen (R.take S.T) (projected Z R.σ) R.live O := by
  obtain ⟨J, fj, ⟨L⟩⟩ := ho
  exact ⟨project_masks L Z hz.masks hz.dom O⟩

private lemma small_budget {t g b c : ℝ} (ht : 2 ≤ t) (_hg : 0 ≤ g) (hg' : g ≤ 1)
    (hb : 0 ≤ b) (hbc : b ≤ c) :
    t * c + g * b ≤ 4 * t^3 * c := by
  have h1 : 1 ≤ t := by linarith
  have ht3 : t ≤ t^3 := by
    exact le_self_pow₀ h1 (by decide)
  linarith only [mul_le_of_le_one_left hb hg', hbc,
    mul_le_mul_of_nonneg_right ht3 (hb.trans hbc),
    le_mul_of_one_le_left (hb.trans hbc) h1, hb]

namespace Batch
variable (L : Batch S I B)

lemma book_cost [Nonempty V] (hp : 1 ≤ p) (ha : Affordable p χ ε)
    (hz : StarOutput S Z)
    (Y : ∀ i z, OptTrial ((L.R i).trialProblem (Z.Q z)))
    (hcl : ∀ i z, ∃ h : CloneInput p ((L.R i).trialProblem (Z.Q z))
       (L.R i).y ((L.R i).take (Z.Q z)), Cloned h (Y i z)) (z : Z.Ω) :
    let W := L.logbook Z Y
    (∑ i, W.cost i z) ≤
      (∑ i, (W.r₀ i z + (W.mul i - 1:ℝ)*W.r₁ i z + Params.gap p * W.old i z)) +
      Params.gap p * sc p 250 + 4*(Params.t p:ℝ)^3 * (sc p 162)⁻¹ := by
  intro W
  have hbd : (Fintype.card B : ℝ) ≤ (Params.t p : ℝ) := by exact_mod_cast L.size
  have hgb : 0 ≤ Params.gap p := inv_nonneg.mpr (Params.sc_pos _ _).le
  have hgu : Params.gap p ≤ 1 := inv_le_one_of_one_le₀ (Params.sc_one _ _)
  have hsl : 0 ≤ (sc p 162)⁻¹ := inv_nonneg.mpr (Params.sc_pos _ _).le
  have hsl' : 1/sc p 175 ≤ (sc p 162)⁻¹ := by
    rw [one_div]
    exact (one_div_le_one_div_of_le (Params.sc_pos p 162)
      (Params.sc_mono hp (by decide : 162 ≤ 175))) |>.trans_eq (one_div _)
      |>.trans' (one_div _).symm.le
  have hbo := route_old hz L.R L.separate z
  have hm := L.book_major hz z
  have hsum : (∑ i, (L.R i).burden (Z.Q z)) ≤
      (∑ i, W.old i z) + sc p 250 + 1/sc p 175 :=
    hbo.trans (by gcongr; exact hm)
  have hh : ∀ i, W.cost i z ≤ W.r₀ i z + (W.mul i - 1:ℝ)*W.r₁ i z +
      Params.gap p * (L.R i).burden (Z.Q z) + (sc p 162)⁻¹ := by
    intro i
    obtain ⟨h,hh⟩ := hcl i z
    have hc := hh.cost
    change W.cost i z ≤ W.r₀ i z + (W.mul i - 1:ℝ)*W.r₁ i z +
      (L.R i).A.g * (L.R i).burden (Z.Q z) + (sc p 162)⁻¹ at hc
    rwa [(L.R i).gap] at hc
  refine (sum_le_sum (fun i _ => hh i)).trans ?_
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hsum hgb, mul_le_mul_of_nonneg_right hbd hsl,
    small_budget ha.t hgb hgu (div_nonneg zero_le_one (Params.sc_pos _ _).le) hsl']

lemma book_valid [Nonempty V] (hp : 1 ≤ p) (hpath : PathAt p)
    (ha : Affordable p χ ε) (hz : StarOutput S Z)
    (hpst : ∀ i, Posterior p χ (projected Z (L.R i).σ))
    (Y : ∀ i z, OptTrial ((L.R i).trialProblem (Z.Q z)))
    (hcl : ∀ i z, ∃ h : CloneInput p ((L.R i).trialProblem (Z.Q z))
       (L.R i).y ((L.R i).take (Z.Q z)), Cloned h (Y i z)) :
    (L.logbook Z Y).valid (Params.t p) (sc p 8) (Params.gap p) χ
      (sc p 162)⁻¹ (sc p 250) := by
  refine ⟨by exact_mod_cast L.size, L.book_mul Z Y, hz.lower,
    hz.dom.wsum_le hz.masks, ?_, ?_, ?_, L.book_old hz Y, L.book_cost hp ha hz Y hcl⟩
  · intro i
    rw [L.book_eq]
    exact (L.read i).bound
  · intro i
    have h := hpath I V _ _ _ ∅ _ _ (hpst i) (.inl rfl) (L.read i).ref₀
      ((L.R i).view (L.seen i) hz ∅)
    simp only [Route.live,empty_res] at h
    exact h
  · intro i
    have hy := Clone.not_old (L.R i).mem
    have h := hpath I V _ _ _ (univ.erase (L.R i).y) _ _ (hpst i)
      (.inr (by rw [sdiff_erase_self (mem_univ _), card_singleton])) (L.read i).ref₁
      ((L.R i).view (L.seen i) hz _)
    simp only [Route.live,fixed_res _ hy] at h
    exact h

end Batch

def PayAt (p : ℕ) : Prop :=
  ∀ (I G V B : Type) [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype V] [Nonempty V] [Fintype B] (χ ε : ℝ) (S : StarInput p χ G V)
    (L : Batch S I B), Affordable p χ ε → L.furnished ε

theorem pay_at : ∀ᶠ p : ℕ in atTop, PayAt p := by
  filter_upwards [eventually_ge_atTop 1, path_at, finish_star, route_transfer, clone_trial]
    with p hp hpath hfinish hroute hclone
  intro I G V B fi di fg dg fv nv fb χ ε S L ha
  obtain ⟨Z,hz⟩ := hfinish G V χ S
  have hr := hroute I G V χ S Z hz L.control
  choose Y hY using fun i z => hclone I V _ _ _ ((hr (L.R i)).2 z).1
  have hv := L.book_valid hp hpath ha hz (fun i => (hr (L.R i)).1) Y
    (fun i z => ⟨_,hY i z⟩)
  obtain ⟨z,hs⟩ := weighted_trial _ ha.t ha.d ⟨inv_nonneg.mpr (Params.sc_pos _ _).le,
    (Params.sc_pos _ _).le⟩ ha.chi ha.small (inv_nonneg.mpr (Params.sc_pos _ _).le)
    ha.eps ha.total hv
  refine ⟨Z.Q z, fun i => Y i z, fun i => ((hr (L.R i)).2 z).2,
    fun i => (hY i z).marg, ?_⟩
  change (∑ i, (L.logbook Z Y).cost i z) ≤ (∑ i, (L.logbook Z Y).orig (Params.gap p) i) + ε at hs
  simp only [L.book_eq] at hs
  exact hs

end R3.Transfer

end

/-! A paid experiment gives trials with matching marginals at the
chosen first futures. Reoptimization then gives either a decrease
or the required proximity, as in Section 7 of Hexagon 2612.02598v2. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer
variable {p k : ℕ} {I V J : Type} [Fintype I] [DecidableEq I] [Fintype V] [Fintype J]

theorem fields_eventually :
    ∀ᶠ p : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → k < p →
    ∀ (I V J : Type) [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V] [Fintype J]
      (M : Meeting p k I V J), M.Fields := by
  filter_upwards [eventually_ge_atTop 100] with p hp k _ _ I V J _ _ _ _ _ M
  exact ⟨M.after_rates hp,M.after_X,M.after_Y,M.after_swap⟩

namespace Meeting
variable (M : Meeting p k I V J) (s : M.Seed) (u : M.Fields)

lemma reference_eq (b : Option J) :
    (M.build s u).reference b = M.baseline b := by
  cases b with
  | none => exact (M.build s u).ref_centre
  | some j => exact funext ((M.build s u).ref_receiver j)

lemma aligned {Q : Prob (Wire.Space I J → V)}
    (h : ∀ b, Prior p (M.A b).future ((M.build s u).reference b)
      ((M.build s u).fresh Q b) (M.coeff b)) : M.compatible ((M.build s u).fresh Q) := by
  refine ⟨?_,fun j => ⟨(M.build s u).fresh_X Q j (M.first_in none),
    (M.build s u).fresh_Y Q j (M.first_in (some j))⟩⟩
  intro b
  rw [← M.reference_eq s u]
  exact h b

private lemma new_good (A : OptProblem I V) (h : A.Good)
    (D : Finset (Finset I)) (hd : D ⊆ A.edges) (p : ℕ) (T : Prob (I → V)) :
    ({A with ω := Params.omegaPrice p, targets := D, T := fun _ => T} :
      OptProblem I V).Good :=
  ⟨h.size,h.futures,h.beta,h.gap,h.small,h.eta,h.refresh_rate,
    inv_nonneg.mpr (Params.sc_pos _ _).le,h.caps,hd,h.feasible,h.paste⟩

lemma valid_trial (b : Option J) (π : I → Prob V)
    (Y : OptTrial ((M.build s u).target b π)) : (M.after b π Y.Q).Good := by
  have ht := (M.build s u).target_good b π Y
  have h := new_good _ ht (M.edges b) (M.edges_ok b) p Y.Q
  cases b <;> exact h

def test_trial (b : Option J) (π : I → Prob V)
    (Y : OptTrial ((M.build s u).target b π)) : OptTrial (M.after b π Y.Q) := by
  cases b with
  | none => exact ⟨Y.Q,Y.M,Y.ac,Y.hard,Y.price,Y.pos⟩
  | some j => exact ⟨Y.Q,Y.M,Y.ac,Y.hard,Y.price,Y.pos⟩

lemma paid_prepared {ε : ℝ} (h : (M.build s u).paid ε)
    (he : (∑ j, (s.P j).avg (R3.Transfer.J (M.Z j) (M.S j).sel)) + ε ≤
      (∑ j, (M.Z j).E) + Params.decrease p) : M.prepared := by
  obtain ⟨Q,Y,hπ,hsep,hcost⟩ := h
  let F := M.build s u
  let π := F.fresh Q
  let T (b : Option J) := (Y b).Q
  refine ⟨π,T,M.aligned s u hπ,?_,fun b => M.valid_trial s u b _ (Y b),
    fun b => M.test_trial s u b _ (Y b),?_,?_⟩
  · intro j
    exact F.exact_pair Q T hsep j (M.first_in none) (M.first_in (some j))
  · intro b
    cases b <;> rfl
  · apply le_trans _ (hcost.trans he)
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro b _
    cases b <;> rfl

end Meeting

theorem joint_success [Nonempty V] (M : Meeting p k I V J) (s : M.Seed) (u : M.Fields)
    {ε : ℝ} (h : (M.build s u).paid ε)
    (he : (∑ j, (s.P j).avg (R3.Transfer.J (M.Z j) (M.S j).sel)) + ε ≤
      (∑ j, (M.Z j).E) + Params.decrease p) : M.success := by
  exact M.successful R3.optimize (M.paid_prepared s u h he)

theorem single_success [Nonempty V] {A : OptProblem I V} {Z : OptResult A}
    (s : Solo p k Z) {ε cost : ℝ} (h : s.build.paid ε)
    (he : s.P.avg (R3.Transfer.J Z s.y) + ε ≤ cost) :
    Changed p Z s.y s.α cost := by
  obtain ⟨Q,Y,hπ,_,hcost⟩ := h
  let π := s.build.fresh Q none
  have h₀ := hπ none
  rw [s.build.ref_centre] at h₀
  have hsum : (univ : Finset (Option Empty)) = {none} := by
    ext x
    cases x with
    | none => simp only [Finset.mem_univ,Finset.mem_singleton]
    | some j => exact j.elim
  rw [hsum,sum_singleton,sum_singleton] at hcost
  have hgood := s.build.target_good none π (Y none)
  obtain ⟨U⟩ := R3.optimize _ hgood
  refine ⟨π,h₀,U,?_⟩
  have hh := U.optimal (Y none)
  have hl : U.E ≤ (s.build.target none π).energy (Y none).Q (Y none).M := by
    simpa only [OptResult.E,OptProblem.penalty,Program.target,zero_mul,add_zero] using hh
  exact hl.trans (hcost.trans he)

end R3.Transfer

end

/-! Error bounds and the clipped private arms in the transfer experiment. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer
open Params

private lemma money {t d a b c f g : ℝ}
    (ht : 2 ≤ t) (hd : 2 ≤ d) (h₁ : t ≤ a) (h₂ : d ≤ a)
    (h₃ : 1000*a^4 ≤ b) (h₄ : b ≤ c) (h₅ : a ≤ f) (h₆ : 100*f^2 ≤ g) :
    0 < b⁻¹ ^ 2 ∧ b⁻¹ ^ 2 < 1/100 ∧ 0 < a⁻¹ ∧
    10*t^2*Real.sqrt (b⁻¹ ^ 2) + 10*t^3*c⁻¹ + g⁻¹*f +
      4*(b⁻¹ ^ 2)*t*(d+1) ≤ (1-4*(b⁻¹ ^ 2))*a⁻¹ := by
  have ha : 1 ≤ a := by linarith
  have ha0 := zero_lt_one.trans_le ha
  have hb : 1000 ≤ b := by linarith only [h₃,one_le_pow₀ (n:=4) ha]
  have hb0 : 0 < b := by linarith
  have hf : 0 < f := ha0.trans_le h₅
  have hg : 0 < g := lt_of_lt_of_le (by positivity) h₆
  have hu : 0 < b⁻¹ := by positivity
  have hbi : b⁻¹ < 1/100 := by
    rw [← one_div]; exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hx : b⁻¹ ^ 2 ≤ b⁻¹ := by
    simpa using pow_le_pow_of_le_one hu.le (by linarith) (by decide : 1 ≤ 2)
  have hcost : 10*t^2 + 10*t^3 + 4*t*(d+1) ≤ 28*a^3 := by
    have hs := pow_le_pow_right₀ ha (by decide : 2 ≤ 3)
    have h7 := pow_le_pow_left₀ (by linarith : 0 ≤ t) h₁ 2
    have h8 := pow_le_pow_left₀ (by linarith : 0 ≤ t) h₁ 3
    have h9 := mul_le_mul h₁ (by linarith : d+1 ≤ 2*a) (by linarith) ha0.le
    linarith
  have h10 : (10*t^2 + 10*t^3 + 4*t*(d+1))*b⁻¹ ≤ a⁻¹/10 := by
    apply (mul_le_mul_of_nonneg_right hcost hu.le).trans
    field_simp
    linarith only [h₃,one_le_pow₀ (n:=4) ha]
  have h11 : g⁻¹*f ≤ a⁻¹/10 := by
    field_simp
    nlinarith only [h₆, mul_le_mul_of_nonneg_right h₅ hf.le, sq_nonneg f]
  have h12 := mul_le_mul_of_nonneg_left (inv_anti₀ hb0 h₄)
    (show 0 ≤ 10*t^3 by positivity)
  have h13 := mul_le_mul_of_nonneg_right hx (show 0 ≤ 4*t*(d+1) by positivity)
  have h14 := mul_le_mul_of_nonneg_right (hx.trans hbi.le) (inv_pos.mpr ha0).le
  refine ⟨by positivity, hx.trans_lt hbi, by positivity, ?_⟩
  rw [Real.sqrt_sq hu.le]
  linarith only [h10,h11,h12,h13,h14,(inv_pos.mpr ha0).le]

private lemma afford {p i : ℕ} (hp : 1 ≤ p) (hi : 8 ≤ i) (hj : i+1 ≤ 162)
    (h₁ : 1000 * sc p i^4 ≤ sc p (i+1)) (h₂ : 100*sc p 250^2 ≤ sc p 260) :
    Affordable p ((sc p (i+1))⁻¹ ^ 2) ((sc p i)⁻¹) := by
  have ht : 2 ≤ (t p:ℝ) := sc_two hp 3
  have hd := sc_two hp 8
  obtain ⟨a,b,c,d⟩ := money ht hd (sc_mono hp (show 3 ≤ i by omega))
    (sc_mono hp hi) h₁ (sc_mono hp hj) (sc_mono hp (show i ≤ 250 by omega)) h₂
  exact ⟨ht,hd,a,b,c,d⟩

theorem payment_scale : ∀ᶠ p : ℕ in atTop, PaymentScale p := by
  filter_upwards [eventually_ge_atTop 1, sc_absorb (by decide : 161 < 162) 1000 4,
    sc_absorb (by decide : 141 < 142) 1000 4, sc_absorb (by decide : 250 < 260) 100 2,
    sc_absorb_one (by decide : 160 < 161) 2,sc_absorb (by decide : 140 < 141) 2 2]
    with p hp h₁ h₂ h₃ h₄ h₅
  have small {i j : ℕ} (h : i ≤ j) : (sc p j)⁻¹ ≤ (sc p i)⁻¹ :=
    inv_anti₀ (sc_pos _ _) (sc_mono hp h)
  refine ⟨afford (i:=161) hp (by decide) (by decide) h₁ h₃,
    afford (i:=141) hp (by decide) (by decide) h₂ h₃,
    small (by decide : 161 ≤ 166),small (by decide : 141 ≤ 166),?_,
    small (by decide : 150 ≤ 161),?_,inv_le_one_of_one_le₀ (sc_one p 141),
    pow_le_pow_left₀ (inv_pos.mpr (sc_pos p 162)).le (small (by decide : 142 ≤ 162)) 2⟩
  · have hpos := sc_pos p 160
    have hpos' := sc_pos p 161
    unfold soloError epsOne
    field_simp
    linarith only [h₄]
  · have hpos := sc_pos p 140
    have hpos' := sc_pos p 141
    have ht : (t p:ℝ)+1 ≤ 2*sc p 140 := by
      rw [t_cast]
      linarith only [sc_mono hp (by decide : 3 ≤ 140),sc_one p 140]
    unfold jointError decrease
    field_simp
    linarith only [h₅,mul_le_mul_of_nonneg_right ht hpos.le]

namespace Program

private lemma diff_cost {d b t r a a' η : ℝ} (ha : 0 < a) (_hr : 0 < r)
    (ht : 0 < t) (hb : 0 < b) (hd : 0 < d)
    (hη : η ≤ a) (hsl : t^2*d ≤ r) (hs : 2*r/b ≤ a'/a) :
    (a+η)/b ≤ a'/t^2/d := by
  have h1 := (div_le_div_iff₀ hb ha).mp hs
  rw [div_div,div_le_div_iff₀ hb (by positivity)]
  calc
    _ ≤ 2*a*(t^2*d) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ 2*a*r := mul_le_mul_of_nonneg_left hsl (by positivity)
    _ ≤ _ := by linarith only [h1]

variable {p k : ℕ} {I V J : Type} [DecidableEq I] [Fintype I] [Fintype J]
    [Fintype V] [Nonempty V]
    (F : Program p k I V J)

omit [Nonempty V] in
lemma preScaled (j : Option J) : OptScaled p k (F.Z j) := by
  have h := F.pre j
  exact ⟨h.sz,h.be,h.gap,h.eta,h.ref,h.ord.trans_le
    (inv_nonneg.mpr (sc_pos _ _).le), h.rates.lo,h.rates.hi,h.old,h.arm,h.cost⟩

omit [Nonempty V] in
lemma step_rate
    (hb : (t p:ℝ)^2 * sc p 680 ≤ sc p 700)
    (b : Option J) (hbud : OptBudget p k (F.Z b)) (i : I) (z : Wire.Space I J)
    (hsep : 2*sc p 700/beta p ≤ F.α z.1 z.2 / (F.A b).α i) :
    0 ≤ (F.A b).deficit i ∧ (F.A b).deficit i ≤ 1/2 ∧
      (F.A b).deficit i ≤ F.alloc z / sc p 680 := by
  have hx := OptResult.ShiftCost.half (F.Z b) (F.preScaled b) hbud i
  refine ⟨hx.1,hx.2,?_⟩
  unfold OptProblem.deficit alloc
  rw [(F.pre b).be]
  exact diff_cost ((F.Z b).good.small i).1 (sc_pos _ _) (sc_pos p 3)
    (inv_pos.mpr (sc_pos _ _)) (sc_pos _ _) (hbud.eta_small i) hb hsep

omit [Nonempty V] in
private lemma cost_sep {A : OptProblem I V} (Z : OptResult A)
    (h : Pre p k Z) (bb : OptBudget p k Z)
    (hgap : 4*sc p 80 ≤ sc p 710) (i : I) (L : ℝ) (hL : 0 ≤ L)
    (hi : A.α i * (L+10) ≤ (sc p 710)⁻¹) :
    A.deficit i * (L+1) ≤ 1/2 := by
  have h1 := mul_le_mul_of_nonneg_right (bb.eta_small i) (show 0 ≤ L+1 by linarith)
  have h2 : 4 * (sc p 710)⁻¹ ≤ beta p := by
    have h0 := sc_pos p 80
    have h3 := sc_pos p 710
    unfold beta
    field_simp
    linarith only [hgap]
  rw [OptProblem.deficit,div_mul_eq_mul_div,div_le_iff₀ Z.good.beta.1,h.be]
  linarith only [h1,h2,hi,(Z.good.small i).1]

lemma power_centre (hs : AlphaScale p k)
    (hb : (t p:ℝ)^2 * sc p 680 ≤ sc p 700)
    (bud : ∀ b, OptBudget p k (F.Z b)) (est : ∀ b, OptEstimates p k (F.Z b))
    (sh : F.Shift) (j : J) :
    RectPower (F.prior ∘ F.D.σ none) (F.filtered none)
      {F.Y j,F.y none} ((fun z => F.alloc z / sc p 680) ∘ F.D.σ none) 4 := by
  have he := F.ynew none
  have hi := F.Yold j
  have hne : F.Y j ≠ F.y none := fun h => Clone.not_old he (h ▸ hi)
  have hm := Clone.arm_edge he (mem_image_of_mem _ hi)
  have hp := (bud none).prec_small
  have hk := ((est none).bounded _ hm).1
  refine clip_power (π:=F.prior ∘ F.D.σ none) (ν:=(F.Z none).ν) (K:=(F.Z none).K)
    (d:=(F.A none).deficit) (U:=F.filtered none)
    (c:=1+optPrec p (F.A none)) hne rfl hk hk (fun x => ((est none).bounded _ hm).2 x |>.1)
    (F.prior_centre hi) (fun _ => True) 0 le_rfl ?_ ?_ (by linarith [hp.1])
    (by linarith [hp.2]) ?_ (by simp) ((est none).kernelPower _ hm)
  · intro u _
    change (F.prior F.D.hub).w u ≤ _
    rw [F.prior_hub,Real.exp_zero,one_mul]
  · intro u
    simp only [ite_true]
    exact le_rfl
  · intro u hu
    apply F.step_rate hb none (bud none)
    change 2*sc p 700/beta p ≤ F.α none u / (F.A none).α u
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · rw [sh.plain ⟨j⟩ _ hi, sh.pri ⟨j⟩ none _ hi]
      exact hs.sepPre
    · rw [sh.special ⟨j⟩ _ he, sh.sel ⟨j⟩]
      exact hs.sepOne

lemma power_private (hs : AlphaScale p k)
    (hb : (t p:ℝ)^2 * sc p 680 ≤ sc p 700)
    (hgap : 4*sc p 80 ≤ sc p 710)
    (bud : ∀ b, OptBudget p k (F.Z b)) (est : ∀ b, OptEstimates p k (F.Z b))
    (sh : F.Shift) (j : J) (e : Finset I) (he : e ∈ F.D.mixEdges (some j)) :
    RectPower (F.prior ∘ F.D.σ (some j)) (F.filtered (some j)) e
      ((fun z => F.alloc z / sc p 680) ∘ F.D.σ (some j)) 4 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  have hi' : i ∈ (F.A (some j)).old := (mem_erase.mp hi).2
  have hn : i ≠ F.X j := (mem_erase.mp hi).1
  have hnew := F.ynew (some j)
  have hne : i ≠ F.y (some j) := fun h => Clone.not_old hnew (h ▸ hi')
  have hm := Clone.arm_edge hnew (mem_image_of_mem _ hi')
  have hbase : F.prior (F.D.σ (some j) i) = (F.Z (some j)).ν i := by
    rw [F.D.σ_private j hi,prior,ite_eq_left ⟨hi',hn⟩]
  obtain ⟨L,hL,hdom,hcost⟩ := sh.incoming j
  have hp := (bud (some j)).prec_small
  have hk := ((est (some j)).bounded _ hm).1
  refine clip_power (π:=F.prior ∘ F.D.σ (some j)) (ν:=(F.Z (some j)).ν)
    (K:=(F.Z (some j)).K) (U:=F.filtered (some j))
    (c:=1+optPrec p (F.A (some j))) (d:=(F.A (some j)).deficit)
    hne rfl hk ?_ (fun x => ((est (some j)).bounded _ hm).2 x |>.1) hbase
    (F.cut j) (L+1) (by positivity) ?_ ?_ (by linarith [hp.1]) (by linarith [hp.2])
    ?_ (cost_sep _ (F.pre _) (bud _) hgap _ L hL hcost) ((est (some j)).kernelPower _ hm)
  · intro x y hxy
    change (if F.cut j (x (F.y (some j))) then _ else (0:ℝ)) =
      (if F.cut j (y (F.y (some j))) then _ else (0:ℝ))
    rw [hxy _ (mem_insert_of_mem (mem_singleton_self _))]
    exact congrArg (fun a => if F.cut j (y (F.y (some j))) then a else (0:ℝ))
      (hk x y hxy)
  · intro u hu
    change (F.prior (F.D.σ (some j) (F.D.y (some j)))).w u ≤ _
    rw [F.D.σ_y, Wire.leaf]
    change (F.prior (none, F.Y j)).w u ≤ _
    rw [F.prior_centre (F.Yold j), Real.exp_add]
    apply le_trans hu
    have h₂ : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    apply le_trans (mul_le_mul h₂ (hdom u) ((F.Z none).Q.marg _ |>.nn _) (Real.exp_pos _).le)
    exact le_of_eq (by ring)
  · exact fun _ => le_rfl
  · intro z hz
    apply F.step_rate hb (some j) (bud (some j))
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · rw [F.D.σ_private j hi]
      dsimp only
      rw [sh.rest j _ hn,sh.pri ⟨j⟩ _ _ hi']
      exact hs.sepPre
    · have hsy : F.D.σ (some j) (F.y (some j)) = F.D.leaf j := F.D.σ_y j
      rw [hsy]
      change 2*sc p 700/beta p ≤ F.α none (F.Y j) / (F.A (some j)).α (F.y (some j))
      rw [sh.plain ⟨j⟩ _ (F.Yold j)]
      exact hs.sepPre.trans (div_le_div_of_nonneg_left
        (by have h₀ := sc_pos p 800; unfold alphaZero vbase; positivity)
        ((F.Z _).good.small _).1 (sh.neigh j))

end Program

theorem Program.power_all :
  ∀ᶠ p : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → k < p →
  ∀ (I V J : Type) [DecidableEq I] [Fintype I] [Fintype J] [Fintype V] [Nonempty V]
    (F : Program p k I V J),
    (∀ i, OptEstimates p k (F.Z i)) → F.Shift → F.Power := by
  filter_upwards [eventually_ge_atTop 3, opt_budget_at,alpha_scale,
    sc_absorb_one (by decide : 80 < 710) 4] with p hp hob ha hg k hk hs I V J _ _ _ _ _ F est sh
  have bud (b) := hob I V k hk hs.le _ (F.Z b) (F.preScaled b)
  have hcost : (t p:ℝ)^2 * sc p 680 ≤ sc p 700 := by
    apply le_trans _ (sc_pow_le (by omega : 1 ≤ p) (by decide : 680 < 700) hp)
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sc_pos p 3).le
      (sc_mono (by omega) (by decide : 3 ≤ 680)) 2) (sc_pos _ _).le
  exact F.D.lift_power F.prior _ F.filtered (F.power_centre (ha _ hs.le) hcost bud est sh)
    (F.power_private (ha _ hs.le) hcost hg bud est sh)

end R3.Transfer

end

/-! Explicit bounds for the changes of prices and the final trial energy. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Promotion
open Site Params Pressure

variable {p k q : ℕ}

theorem gap_charge (hp : 1000 ≤ p) : gap p * (mixedCap p + 2) ≤ 1 := by
  have h : 2 ≤ sc p 240 := sc_two (by omega) _
  have h₂ : (sc p 240)^2 ≤ sc p 260 := sc_pow_le (by omega) (by decide) (by omega)
  rw [gap,mixedCap,inv_mul_le_iff₀ (sc_pos ..),mul_one]
  nlinarith

theorem rate_shift (p k : ℕ) : alphaOne p k * shiftPost p k ≤ 1 := by
  have hr := r_pos p k
  have hv := v_pos p
  rw [alphaOne,shiftPost,one_div,inv_mul_le_iff₀ (by positivity),mul_one]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (v_one p) (by decide)) hr.le

theorem ref_charge {V : Type} [Fintype V] {A : OptProblem (Idx p k q) V}
    {Z : OptResult A} (h : Post p k Z) (s : OptScale.Space p)
    (i : Idx p k q) : A.α i * Real.log (1/A.γ) ≤ A.β := by
  rw [h.ref,h.be,one_div,Real.log_inv]
  exact s.ref_small ((h.rates i).2.trans (alpha_order s.hp s.vhigh k).2.2.2.2.1)

theorem edge_small (s : OptScale.Space p) {n : ℕ} (hn : (n:ℝ) ≤ (t p:ℝ)^2) :
    eta p * (n:ℝ) * cap p ≤ 1 := by
  have hv := v_pos p
  have ht := s.vt
  have hc : cap p ≤ vbase p := sc_mono s.hp (by decide)
  have he : 0 ≤ eta p := (Real.exp_pos _).le
  have h₁ : (n:ℝ) ≤ (vbase p)^2 := hn.trans (pow_le_pow_left₀ (by positivity) ht 2)
  have hc₀ : 0 ≤ cap p := (sc_pos _ _).le
  calc
    _ ≤ (1 / vbase p ^ 8) * (vbase p)^2 * vbase p :=
      mul_le_mul (mul_le_mul s.eta_v h₁ (by positivity) (by positivity)) hc hc₀ (by positivity)
    _ ≤ 1 := by
      rw [mul_assoc,one_div,inv_mul_le_iff₀ (by positivity),mul_one,← pow_succ]
      exact pow_le_pow_right₀ (v_one p) (by decide)

theorem promote_cost {T D Q P X h a b c : ℝ} (ht : 1000 ≤ T) (hd : 0 ≤ D)
    (hp : T^150 * (1+D) ≤ P/10) (hq : 0 ≤ Q) (hq' : Q ≤ T)
    (hh : h = 8*(1+Q)^3 * (T^132 * (1+D))) (_ha : 0 ≤ a) (ha' : a ≤ T)
    (hb : 0 ≤ b) (hb' : b ≤ T) (hc : c ≤ T^2) :
    X - D + h + a*b*(T^3+4) + 10*(T+1)^3 + c ≤ X + P/2 := by
  have ht' : 1 ≤ T := by linarith
  have hq₁ : (1+Q)^3 ≤ (2*T)^3 := by gcongr; linarith
  have ht₁ : (T+1)^3 ≤ (2*T)^3 := by gcongr; linarith
  have he : 8*(2*T)^3 * T^132 ≤ T^150 := by
    have ht₂ := pow_le_pow_right₀ ht' (by decide : 136 ≤ 150)
    have h₁ := mul_le_mul_of_nonneg_right (show (64:ℝ) ≤ T by linarith)
      (show 0 ≤ T^135 by positivity)
    linarith only [h₁,ht₂]
  have h₁ : h ≤ T^150*(1+D) := by
    rw [hh,← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ he) (by positivity)
    gcongr
  have h₂ : a*b*(T^3+4) ≤ T^150 := by
    have h₀ : a*b ≤ T^2 := by rw [sq]; gcongr
    have h₃ := one_le_pow₀ (n:=3) ht'
    have h₄ : T^2*(5*T^3) ≤ T^6 := by
      linarith only [mul_le_mul_of_nonneg_right (show (5:ℝ) ≤ T by linarith)
        (show 0 ≤ T^5 by positivity)]
    refine le_trans (mul_le_mul h₀ (show T^3+4 ≤ 5*T^3 by linarith) (by positivity)
      (by positivity)) (h₄.trans (pow_le_pow_right₀ ht' (by decide)))
  have h₃ : 10*(T+1)^3 ≤ T^150 := by
    have h₄ : 10*(2*T)^3 ≤ T^4 := by
      linarith only [mul_le_mul_of_nonneg_right (show (80:ℝ) ≤ T by linarith)
        (show 0 ≤ T^3 by positivity)]
    exact (mul_le_mul_of_nonneg_left ht₁ (by norm_num)).trans
      (h₄.trans (pow_le_pow_right₀ ht' (by decide)))
  have h₄ := hc.trans (pow_le_pow_right₀ ht' (by decide : 2 ≤ 150))
  have hn : 0 ≤ T^150 := by positivity
  linarith only [hd,hp,h₁,h₂,h₃,h₄,hn,mul_nonneg hn hd]

theorem promotion_energy (hp : 1000 ≤ p) (hsc : ScoreScale p k)
    (hi : Fintype.card (Idx p k q) ≤ t p) (r : Label p q) (L : Finset (Label p q))
    (X c : ℝ) (hc : c ≤ (t p:ℝ)^2) :
    X - clearCost p k + repBudget p k q +
      ((born k r).card:ℝ) * (later k L r).card * (priceA p + 4) +
      10*((t p:ℝ)+1)^3 + c ≤ X + prom p k/2 := by
  have hd : 0 ≤ clearCost p k := mul_nonneg (sq_nonneg _) (d_pos ..).le
  exact promote_cost (t_high hp) hd hsc.prom_le (Nat.cast_nonneg _) (Nat.cast_le.mpr hi)
    rfl (Nat.cast_nonneg _) (Nat.cast_le.mpr ((card_le_univ _).trans hi))
    (Nat.cast_nonneg _) (Nat.cast_le.mpr ((card_le_univ _).trans hi)) hc

end R3.Promotion

end
