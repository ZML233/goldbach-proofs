import Conjectures.Cuts.Refute7e056058e0767656293a7779.P010

/-!
A finite layer estimate for price templates. This proves the third
consequence of the rectangle power bound in Section 5 of the manuscript
submitted by Ryan Alweiss, Hexagon 2612.02598v2. Upper level sets and
a three-term arithmetic-geometric mean inequality suffice on finite laws.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3
namespace LayerPrice

variable {V : Type} [Fintype V]

def Upper (f : V → ℝ) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y, f x ≤ f y → y ∈ S

def tail (μ : Prob V) (f : V → ℝ) (x : V) : ℝ :=
  ∑ y ∈ univ.filter (fun y => f x ≤ f y), μ.w y

theorem tail_ge (μ : Prob V) (f : V → ℝ) (x : V) : μ.w x ≤ tail μ f x :=
  single_le_sum (fun y _ => μ.nn y) (mem_filter.mpr ⟨mem_univ _,le_rfl⟩)

theorem tail_le (μ : Prob V) {f : V → ℝ} {S : Finset V} (hS : Upper f S)
    {x : V} (hx : x ∈ S) : tail μ f x ≤ ∑ y ∈ S, μ.w y :=
  sum_le_sum_of_subset_of_nonneg
    (fun y hy => hS x hx y (mem_filter.mp hy).2) (fun y _ _ => μ.nn y)

theorem tail_eq (μ : Prob V) {f : V → ℝ} {S : Finset V} (hS : Upper f S)
    {x : V} (hx : x ∈ S) (hm : ∀ y ∈ S, f x ≤ f y) :
    tail μ f x = ∑ y ∈ S, μ.w y := by
  unfold tail
  have he : (univ.filter fun y => f x ≤ f y) = S := by
    ext y
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun h => hS x hx y h,hm y⟩
  rw [he]

theorem delta_sqrt {s t : ℝ} (h₀ : t ≤ s) (ht : 0 ≤ t) :
    (s-t) / Real.sqrt s ≤ 2 * (Real.sqrt s - Real.sqrt t) := by
  have hs := ht.trans h₀
  rcases hs.eq_or_lt with h|h
  · subst s
    have he : t = 0 := h₀.antisymm ht
    simp [he]
  · rw [div_le_iff₀ (Real.sqrt_pos.mpr h)]
    nlinarith [Real.sq_sqrt hs,Real.sq_sqrt ht,sq_nonneg (Real.sqrt s - Real.sqrt t)]

theorem tail_sqrt (μ : Prob V) (f : V → ℝ) (S : Finset V) (hS : Upper f S) :
    ∑ x ∈ S, μ.w x / Real.sqrt (tail μ f x) ≤ 2 * Real.sqrt (∑ x ∈ S, μ.w x) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hn
    · simp
    obtain ⟨i,hi,hm⟩ := S.exists_min_image f hn
    let T := S.filter fun x => f i < f x
    have hT : T ⊂ S := (ssubset_iff_of_subset (filter_subset _ _)).mpr
      ⟨i,hi,fun h => (lt_irrefl _) (mem_filter.mp h).2⟩
    have hU : Upper f T := by
      intro x hx y he
      obtain ⟨hx,h⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hS _ hx _ he,h.trans_le he⟩
    have ha (x) (hx : x ∈ S \ T) : tail μ f x = ∑ y ∈ S, μ.w y := by
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
      have hxi : f x ≤ f i := le_of_not_gt fun h => hn (mem_filter.mpr ⟨hx,h⟩)
      exact tail_eq μ hS hx (fun y hy => hxi.trans (hm _ hy))
    have he : (∑ x ∈ S \ T, μ.w x / Real.sqrt (tail μ f x)) =
        ((∑ x ∈ S, μ.w x) - ∑ x ∈ T, μ.w x) / Real.sqrt (∑ x ∈ S, μ.w x) := by
      rw [← sum_sdiff_eq_sub hT.1, sum_div]
      exact sum_congr rfl fun x hx => by rw [ha _ hx]
    rw [← sum_sdiff hT.1,he]
    have h₁ := sum_le_sum_of_subset_of_nonneg (f := μ.w) hT.1 (fun i _ _ => μ.nn i)
    have h₂ : 0 ≤ ∑ i ∈ T, μ.w i := sum_nonneg fun i _ => μ.nn i
    linarith only [ih T hT hU,delta_sqrt h₁ h₂]

omit [Fintype V] in
theorem compare (f w z : V → ℝ)
    (hs : ∀ S : Finset V, Upper f S → ∑ i ∈ S, w i ≤ ∑ i ∈ S, z i)
    (S : Finset V) (hS : Upper f S) (a : ℝ) (ha : ∀ i ∈ S, a ≤ f i) :
    ∑ i ∈ S, w i * (f i-a) ≤ ∑ i ∈ S, z i * (f i-a) := by
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hn
    · simp
    obtain ⟨i,hi,hm⟩ := S.exists_min_image f hn
    let T := S.filter fun x => f i < f x
    have hT : T ⊂ S := (ssubset_iff_of_subset (filter_subset _ _)).mpr
      ⟨i,hi,fun h => (lt_irrefl _) (mem_filter.mp h).2⟩
    have hU : Upper f T := by
      intro x hx y he
      obtain ⟨hx,h⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hS _ hx _ he,h.trans_le he⟩
    have eq (p : V → ℝ) : (∑ x ∈ S, p x * (f x-a)) =
        (∑ x ∈ S, p x) * (f i-a) + ∑ x ∈ T, p x * (f x-f i) := by
      rw [sum_mul, sum_subset hT.1, ← sum_add_distrib]
      · exact sum_congr rfl fun x _ => by ring
      · intro x hx h
        have he := (le_of_not_gt (fun he => h (mem_filter.mpr ⟨hx,he⟩)) : f x ≤ f i).antisymm
          (hm _ hx)
        rw [he,sub_self,mul_zero]
    rw [eq w,eq z]
    exact add_le_add (mul_le_mul_of_nonneg_right (hs S hS) (sub_nonneg.mpr (ha i hi)))
      (ih T hT hU (f i) (fun _ hx => (mem_filter.mp hx).2.le))

theorem mass_bound (μ : Prob V) {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1)
    {f : V → ℝ} {S : Finset V} (hS : Upper f S) :
    (∑ x ∈ S, μ.w x)^(1-d) ≤ ∑ x ∈ S, μ.w x / (tail μ f x)^d := by
  have hs : 0 ≤ ∑ x ∈ S, μ.w x := sum_nonneg fun x _ => μ.nn x
  rw [Real.rpow_one_sub' hs (by linarith : 1-d ≠ 0),sum_div]
  refine sum_le_sum fun x hx => ?_
  rcases (μ.nn x).eq_or_lt with h|h
  · rw [← h,zero_div,zero_div]
  have hp := h.trans_le (tail_ge μ f x)
  exact div_le_div_of_nonneg_left h.le (Real.rpow_pos_of_pos hp d)
    (Real.rpow_le_rpow hp.le (tail_le μ hS hx) hd)

theorem numerical {b d x u : ℝ} (hb : b < 1) (hd : 0 ≤ d) (hs : 2*d ≤ b)
    (hx : 0 ≤ x) (hu : 0 ≤ u) :
    x^(1-b) / u^d ≤ (1-b)*x + (b-2*d) + 2*d*(Real.sqrt u)⁻¹ := by
  have h := Real.geom_mean_le_arith_mean3_weighted
    (show 0 ≤ 1-b by linarith) (show 0 ≤ b-2*d by linarith) (show 0 ≤ 2*d by linarith)
    hx zero_le_one (inv_nonneg.mpr (Real.sqrt_nonneg u)) (by ring)
  rw [Real.one_rpow,mul_one,mul_one,Real.inv_rpow (Real.sqrt_nonneg u),
    Real.sqrt_eq_rpow, ← Real.rpow_mul hu, show (1/2:ℝ)*(2*d)=d by ring] at h
  rw [Real.sqrt_eq_rpow, div_eq_mul_inv]
  exact h

theorem layer_cost (μ : Prob V) {b d : ℝ} (hb : b < 1) (hd : 0 ≤ d) (hs : 2*d ≤ b)
    (f : V → ℝ) (hf : ∀ i, 0 ≤ f i) (he : μ.avg f = 1) (v : V → ℝ) :
    ∑ i, μ.w i / (tail μ v i)^d * (f i)^(1-b) ≤ 1+2*d := by
  have ht := tail_sqrt μ v univ (fun _ _ _ _ => mem_univ _)
  rw [μ.total,Real.sqrt_one,mul_one] at ht
  calc
    _ ≤ ∑ i, ((1-b)*(μ.w i*f i)+(b-2*d)*μ.w i+2*d*(μ.w i/Real.sqrt (tail μ v i))) := by
      apply sum_le_sum
      intro i _
      have hu := (μ.nn i).trans (tail_ge μ v i)
      have h := mul_le_mul_of_nonneg_left (numerical hb hd hs (hf i) hu) (μ.nn i)
      simp only [div_eq_mul_inv] at h ⊢
      linarith only [h]
    _ = (1-b)*μ.avg f + (b-2*d)*(∑ i, μ.w i) +
        2*d*(∑ i, μ.w i / Real.sqrt (tail μ v i)) := by
      simp only [sum_add_distrib,← mul_sum,Prob.avg]
    _ ≤ _ := by
      rw [he,μ.total]
      nlinarith

theorem one_side (μ : Prob V) (w : V → ℝ) {b d C : ℝ}
    (hb : b < 1) (hd : 0 ≤ d) (hs : 2*d ≤ b) (hc : 0 ≤ C)
    (hw : ∀ S : Finset V, ∑ i ∈ S, w i ≤ C*(∑ i ∈ S, μ.w i)^(1-d))
    (f : V → ℝ) (hf : ∀ i, 0 ≤ f i) (he : μ.avg f = 1) :
    ∑ i, w i * (f i)^(1-b) ≤ C * (1+2*d) := by
  let v i := (f i)^(1-b)
  let z i := C * (μ.w i / (tail μ v i)^d)
  have hS (S : Finset V) (hs' : Upper v S) : ∑ i ∈ S, w i ≤ ∑ i ∈ S, z i := by
    unfold z
    rw [← mul_sum]
    exact (hw S).trans (mul_le_mul_of_nonneg_left (mass_bound μ hd (by linarith) hs') hc)
  have h := compare v w z hS univ (fun _ _ _ _ => mem_univ _) 0
    (fun i _ => Real.rpow_nonneg (hf i) _)
  simp only [sub_zero] at h
  apply h.trans
  unfold z
  simp only [mul_assoc,← mul_sum]
  exact mul_le_mul_of_nonneg_left (layer_cost μ hb hd hs f hf he v) hc

theorem keep (S : Finset V) (f : V → ℝ) :
    ∑ x ∈ S, f x = ∑ x, if x ∈ S then f x else 0 := by
  rw [← sum_filter]
  simp

theorem mass_set (μ : Prob V) (S : Finset V) : μ.mass (· ∈ S) = ∑ x ∈ S, μ.w x := by
  unfold Prob.mass Prob.avg
  rw [keep S]
  apply sum_congr rfl
  intro x _
  by_cases h : x ∈ S <;> simp [h]

def measure (μ ν : Prob V) (K : V → V → ℝ) (x y : V) := μ.w x * ν.w y * K x y

theorem rect_sum (μ ν : Prob V) (K : V → V → ℝ) (S T : Finset V) :
    (μ.prod ν).avg (fun z => if z.1 ∈ S ∧ z.2 ∈ T then K z.1 z.2 else 0) =
      ∑ x ∈ S, ∑ y ∈ T, measure μ ν K x y := by
  unfold Prob.avg
  rw [Fintype.sum_prod_type,keep S]
  refine sum_congr rfl fun x _ => ?_
  rw [keep T]
  by_cases h : x ∈ S
  · simp only [h, true_and, ↓reduceIte, Prob.prod, measure, mul_ite, mul_zero]
  · simp [h]

theorem combine (μ ν : Prob V) (K : V → V → ℝ)
    {ρ d₁ d₂ b₁ b₂ : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ 1/10)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hu₁ : d₁ ≤ ρ/1000) (hu₂ : d₂ ≤ ρ/1000)
    (hs₁ : 2*d₁ ≤ b₁) (hs₂ : 2*d₂ ≤ b₂) (hb₁ : b₁ < 1) (hb₂ : b₂ < 1)
    (hrect : ∀ S T : Finset V,
      ∑ x ∈ S, ∑ y ∈ T, measure μ ν K x y ≤
        (1+ρ)*(∑ x ∈ S, μ.w x)^(1-d₁)*(∑ y ∈ T, ν.w y)^(1-d₂))
    (f g : V → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y)
    (hf' : μ.avg f = 1) (hg' : ν.avg g = 1) :
    (μ.prod ν).avg (fun z => K z.1 z.2 * (f z.1)^(1-b₁) * (g z.2)^(1-b₂)) ≤
      1+2*ρ := by
  let a (x : V) := (f x)^(1-b₁)
  let W (y : V) := ∑ x, measure μ ν K x y * a x
  have hW (T : Finset V) : ∑ y ∈ T, W y ≤
      (1+ρ)*(1+2*d₁)*(∑ y ∈ T, ν.w y)^(1-d₂) := by
    have ht : 0 ≤ ∑ y ∈ T, ν.w y := sum_nonneg fun y _ => ν.nn y
    have h' := one_side μ (fun x => ∑ y ∈ T, measure μ ν K x y)
      hb₁ hd₁ hs₁ (show 0 ≤ (1+ρ)*(∑ y ∈ T, ν.w y)^(1-d₂) by positivity)
      (fun S => (hrect S T).trans_eq (by ring)) f hf hf'
    unfold W
    rw [sum_comm]
    simp only [← sum_mul]
    exact h'.trans_eq (by ring)
  have h := one_side ν W hb₂ hd₂ hs₂ (by positivity) hW g hg hg'
  have he : (μ.prod ν).avg (fun z => K z.1 z.2 * (f z.1)^(1-b₁) * (g z.2)^(1-b₂)) =
      ∑ y, W y * (g y)^(1-b₂) := by
    unfold W Prob.avg
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun x _ => by simp only [a,measure,Prob.prod];ring
  rw [he]
  apply h.trans
  have hsmall : (1+2*d₁)*(1+2*d₂) ≤ 1+ρ/100 := by
    nlinarith [mul_nonneg (show 0 ≤ 1-d₁ by linarith) hd₂]
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 1+ρ by positivity)).trans
  nlinarith

end LayerPrice

theorem rect_price_norm {V : Type} [Fintype V]
    (μ ν : Prob V) (K : V → V → ℝ)
    (hK : ∀ x y, 0 ≤ K x y)
    {ρ d₁ d₂ b₁ b₂ : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ 1/10)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hu₁ : d₁ ≤ ρ/1000) (hu₂ : d₂ ≤ ρ/1000)
    (hs₁ : 2*d₁ ≤ b₁) (hs₂ : 2*d₂ ≤ b₂) (hb₁ : b₁ < 1) (hb₂ : b₂ < 1)
    (hrect : ∀ A B : V → Prop,
      (μ.prod ν).avg (fun z => if A z.1 ∧ B z.2 then K z.1 z.2 else 0) ≤
        (1+ρ) * (μ.mass A)^(1-d₁) * (ν.mass B)^(1-d₂))
    (f g : V → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y)
    (hf' : μ.avg f = 1) (hg' : ν.avg g = 1) :
    (μ.prod ν).avg (fun z => K z.1 z.2 * (f z.1)^(1-b₁) * (g z.2)^(1-b₂)) ≤
      1+2*ρ := by
  let W (x y : V) := max (K x y) 0
  have hW : K = W := funext fun x => funext fun y => (max_eq_left (hK x y)).symm
  rw [hW] at hrect ⊢
  apply LayerPrice.combine μ ν W hr hr' hd₁ hd₂ hu₁ hu₂ hs₁ hs₂ hb₁ hb₂ _ f g hf hg hf' hg'
  intro S T
  have h := hrect (· ∈ S) (· ∈ T)
  rw [LayerPrice.mass_set,LayerPrice.mass_set] at h
  rw [← LayerPrice.rect_sum]
  apply le_trans _ h
  apply le_of_eq
  congr 1
  funext z
  by_cases h₀ : z.1 ∈ S ∧ z.2 ∈ T <;> simp [h₀]

end R3

end

noncomputable section
open scoped Classical
open Finset Filter Real
namespace R3.Transfer

/-!
A trial predictor using all edge kernels, following the normalization step
in the manuscript submitted by Ryan Alweiss, Hexagon 2612.02598v2, §7.
Only positive trial atoms enter the logarithmic comparison.
-/
namespace Prediction
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

private def predictor (A : OptProblem I V) (S : Prob (I → V)) (L : ℝ) : Fac I V :=
  fun e x => if e ∈ A.edges then exp (-L) * kernel S e x else 1

private theorem sub_scopes (A : OptProblem I V) : A.edges ⊆ A.scopes :=
  Finset.subset_union_left

private theorem edge_card (A : OptProblem I V) (e : Finset I) (he : e ∈ A.edges) :
    e.card = 2 := (mem_powersetCard.mp (mem_filter.mp he).1).2

private theorem edge_count (A : OptProblem I V) (hs : Fintype.card I + 1 ≤ A.t) :
    (A.edges.card : ℝ) ≤ (A.t:ℝ)^2 := by
  have hk : A.edges.card ≤ (Fintype.card I)^2 := by
    refine (card_le_card (show A.edges ⊆ pairs univ from filter_subset _ _)).trans ?_
    rw [pairs,card_powersetCard,card_univ]
    exact Nat.choose_le_pow _ _
  have hs' := hk.trans (Nat.pow_le_pow_left (show Fintype.card I ≤ A.t by omega) 2)
  exact_mod_cast hs'

private theorem pred_field {A : OptProblem I V} {S : Prob (I → V)} {L : ℝ}
    (hK : BoundedFac (kernel S) A.edges L) : A.field (predictor A S L) := by
  intro e _
  by_cases he : e ∈ A.edges
  · obtain ⟨hd,hb⟩ := hK _ he
    constructor
    · intro x y h
      simp only [predictor,ite_eq_left he,hd x y h]
    · intro x
      rw [predictor,ite_eq_left he]
      refine ⟨mul_nonneg (exp_pos _).le (hb x).1,?_⟩
      exact (mul_le_mul_of_nonneg_left (hb x).2 (exp_pos _).le).trans_eq
        (by rw [← exp_add,neg_add_cancel,exp_zero])
  · rw [show predictor A S L e = fun _ => 1 from funext (fun _ => ite_eq_right he)]
    exact ⟨fun _ _ _ => rfl, fun _ => ⟨zero_le_one,le_rfl⟩⟩

private theorem pred_adm {A : OptProblem I V} {S : Prob (I → V)} {L : ℝ}
    (hc : S.ac A.prior) (hK : BoundedFac (kernel S) A.edges L) :
    A.admissible S (predictor A S L) := by
  have ht := pred_field hK
  have hp (x) (hx : 0 < S.w x) (e : Finset I) (_ : e ∈ A.scopes) :
      0 < predictor A S L e x := by
    unfold predictor
    split
    · exact mul_pos (exp_pos _) (Opt.kernel_pos _ _ hx)
    · exact zero_lt_one
  refine ⟨ht,?_,hp⟩
  have hs : ∃ x, 0 < S.w x := by
    by_contra! h
    have hn := sum_nonpos (s := univ) (fun x _ => h x)
    rw [S.total] at hn
    norm_num at hn
  obtain ⟨x,hx⟩ := hs
  exact sum_pos' (fun y _ => mul_nonneg (A.prior.nn y) (OptProblem.weight_mask ht y).1)
    ⟨x,mem_univ _,mul_pos (Opt.ac_iff.mp hc x hx) (prod_pos (hp x hx))⟩

private theorem pred_norm (A : OptProblem I V) (S : Prob (I → V)) (L : ℝ) :
    A.norm (predictor A S L) =
      exp ((A.edges.card:ℝ)*(-L)) * A.prior.avg (mulF (kernel S) A.edges) := by
  rw [OptProblem.norm, ← Prob.avg_const_mul]
  apply congrArg A.prior.avg
  funext x
  rw [mulF, ← Finset.prod_subset (sub_scopes A) (by
    intro e _ he; simp [predictor,he])]
  have h : (∏ e ∈ A.edges, predictor A S L e x) =
      ∏ e ∈ A.edges, exp (-L) * kernel S e x := by
    exact prod_congr rfl fun e he => ite_eq_left he
  rw [h, prod_mul_distrib,prod_const,Real.exp_nat_mul]
  rfl

private theorem pred_value (A : OptProblem I V) (S : Prob (I → V)) (L : ℝ) :
    S.avg (A.logH (predictor A S L)) =
      (∑ e ∈ A.edges, mutInfo S e) - A.edges.card * L := by
  calc
    _ = S.avg (fun x => ∑ e ∈ A.edges, (log (kernel S e x) - L)) := by
      apply Opt.avg_eq
      intro x hx
      rw [OptProblem.logH, ← Finset.sum_subset (sub_scopes A) (by
        intro e _ hn; simp [predictor,hn])]
      refine sum_congr rfl fun e he => ?_
      rw [predictor,ite_eq_left he,log_mul (exp_pos _).ne' (Opt.kernel_pos S e hx).ne',log_exp]
      ring
    _ = _ := by
      rw [S.avg_sum A.edges (fun e x => log (kernel S e x) - L)]
      simp only [Prob.avg_sub,Prob.avg_const,mutInfo,sum_sub_distrib,sum_const,nsmul_eq_mul]

private theorem fit_ge {A : OptProblem I V} {S : Prob (I → V)} (hc : S.ac A.prior)
    (hη : 0 ≤ A.η) {M : Fac I V} (hm : A.admissible S M) :
    A.score S M ≤ A.G₀ S := by
  refine le_csSup ?_ (show A.score S M ∈ {r | ∃ N, A.admissible S N ∧ r = A.score S N}
    from ⟨M,hm,rfl⟩)
  refine ⟨A.D₀ S,?_⟩
  rintro _ ⟨N,hN,rfl⟩
  have hn : A.norm N ≤ 1 := A.prior.avg_le fun x => (OptProblem.weight_mask hN.1 x).2
  exact (OptProblem.score_upper hc hN).trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos hη (Real.log_nonpos hN.2.1.le hn)))

private theorem graph_norm [Nonempty V] (A : OptProblem I V) (S : Prob (I → V))
    {L D Z : ℝ} (hL : 0 ≤ L) (hZ : 0 < Z)
    (hK : BoundedFac (kernel S) A.edges L)
    (hku : ∀ e ∈ A.edges, KU A.π (kernel S) e (1+1/Z) D) :
    A.prior.avg (mulF (kernel S) A.edges) ≤
    (1+1/Z)^A.edges.card * (1 + A.edges.card * exp (A.edges.card * L - D)) := by
  have h := graph_delete A.π (kernel S) A.edges ∅ (1+1/Z) L D
    (fun _ : Fin 0 => ∅) (fun _ _ => 1) (empty_subset _) (edge_card A) hK
    (le_add_of_nonneg_right (by positivity)) hL
    (fun e he => hku e (mem_sdiff.mp he).1) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
  have hempty (x : I → V) : mulF (kernel S) ∅ x = 1 := by simp [mulF]
  simpa only [OptProblem.prior, sdiff_empty, prod_const_one, mul_one, hempty, Prob.avg_one] using h

private theorem exp_neg_upper {z : ℝ} (hz : 0 < z) : exp (-z) ≤ 1/z := by
  rw [exp_neg,one_div]
  exact inv_anti₀ hz (by linarith [Real.add_one_le_exp z])

private theorem exp_budget {n : ℕ} {B Z L D : ℝ}
    (hn : (n:ℝ) ≤ B) (hb : 0 < B) (hz : 4*B^2 ≤ Z) (hzl : Z ≤ L)
    (hbl : B ≤ L) (hl : 1 ≤ L) (hd : 2*L^2 ≤ D) :
    (1+1/Z)^n * (1 + n * exp (n * L - D)) ≤ exp (B⁻¹/2) := by
  have hz' := (by positivity : 0 < 4*B^2).trans_le hz
  have hll : 0 ≤ L := by linarith
  have he : exp (n*L-D) ≤ 1/Z := by
    apply le_trans _ (exp_neg_upper hz')
    rw [Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right (hn.trans hbl) hll]
  calc
    _ ≤ exp (1/Z)^n * exp ((n:ℝ)*(1/Z)) := by
      have h1 : 1+1/Z ≤ exp (1/Z) := by linarith [Real.add_one_le_exp (1/Z)]
      have h2 : 1 + n*exp (n*L-D) ≤ exp ((n:ℝ)*(1/Z)) := by
        linarith [Real.add_one_le_exp ((n:ℝ)*(1/Z)), mul_le_mul_of_nonneg_left he
          (Nat.cast_nonneg n)]
      gcongr
    _ ≤ _ := by
      rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hn hb.le]

private theorem charge_budget {n : ℕ} {B L W : ℝ} (hn : (n:ℝ) ≤ B)
    (hb : 0 < B) (hbl : B ≤ L) (hw : 2*L^3 ≤ W) :
    exp (-W) * ((n:ℝ)*L) ≤ B⁻¹/2 := by
  have hl := hb.trans_le hbl
  have hw' := (by positivity : 0 < 2*L^3).trans_le hw
  apply (mul_le_mul_of_nonneg_right (exp_neg_upper hw') (by positivity : 0 ≤ (n:ℝ)*L)).trans
  field_simp
  calc
    _ ≤ 2*L^3 := by
      have h := mul_le_mul (hn.trans hbl) hbl hb.le hl.le
      nlinarith [mul_le_mul_of_nonneg_right h hl.le]
    _ ≤ _ := hw

private theorem predict [Nonempty V] {A : OptProblem I V} {S : Prob (I → V)}
    {B Z L D W : ℝ} (hη : A.η = exp (-W))
    (hn : (A.edges.card:ℝ) ≤ B) (hb : 0 < B) (hz : 4*B^2 ≤ Z) (hzl : Z ≤ L)
    (hbl : B ≤ L) (hl : 1 ≤ L) (hd : 2*L^2 ≤ D) (hw : 2*L^3 ≤ W)
    (hac : S.ac A.prior) (hK : BoundedFac (kernel S) A.edges L)
    (hku : ∀ e ∈ A.edges, KU A.π (kernel S) e (1+1/Z) D) :
    (∑ e ∈ A.edges, mutInfo S e) - B⁻¹ ≤ A.G₀ S := by
  have hz' := (by positivity : 0 < 4*B^2).trans_le hz
  have hpos : 0 ≤ A.η := hη ▸ (exp_pos _).le
  have hnorm := (graph_norm A S (hb.le.trans hbl) hz' hK hku).trans
    (exp_budget hn hb hz hzl hbl hl hd)
  have ha := pred_adm hac hK
  have hlog : log (A.norm (predictor A S L)) ≤ A.edges.card*(-L) + B⁻¹/2 := by
    have hle : A.norm (predictor A S L) ≤ exp (A.edges.card*(-L) + B⁻¹/2) := by
      rw [pred_norm,exp_add]
      exact mul_le_mul_of_nonneg_left hnorm (exp_pos _).le
    exact (log_le_log ha.2.1 hle).trans_eq (log_exp _)
  have hmax : A.η ≤ 1 := by
    rw [hη,Real.exp_le_one_iff]
    have hl' : 0 < L := by linarith
    exact neg_nonpos.mpr ((by positivity : 0 ≤ 2*L^3).trans hw)
  have hc : A.η * ((A.edges.card:ℝ)*L) ≤ B⁻¹/2 := by
    rw [hη]
    exact charge_budget hn hb hbl hw
  refine le_trans ?_ (fit_ge hac hpos ha)
  rw [OptProblem.score,pred_value]
  linarith only [hc,mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hmax),
    mul_nonneg hpos (by positivity : 0 ≤ B⁻¹)]

end Prediction
theorem clone_predict :
    ∀ᶠ p : ℕ in atTop, ∀ (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
      (A : OptProblem I V) (y : I) (Q : Prob (I → V)) (_ : CloneInput p A y Q)
      (S : Prob (I → V)), S.ac A.prior →
      BoundedFac (kernel S) A.edges (sc p 420) →
      (∀ e ∈ A.edges, KU A.π (kernel S) e (1+1/sc p 175) (sc p 600)) →
      (∑ e ∈ A.edges, mutInfo S e) - (sc p 168)⁻¹ ≤ A.G₀ S := by

  filter_upwards [eventually_ge_atTop 1,
    Params.sc_absorb (show 3 < 168 by decide) 1 2,
    Params.sc_absorb (show 168 < 175 by decide) 4 2,
    Params.sc_absorb (show 420 < 600 by decide) 2 2,
    Params.sc_absorb (show 420 < 740 by decide) 2 3] with
    p hp hcount hz hd hw I V _ _ _ _ A y Q h S hac hK hku
  have he : (A.edges.card:ℝ) ≤ sc p 168 := by
    apply (Prediction.edge_count A h.size).trans
    rw [h.t,Params.t_cast]
    simpa only [one_mul] using hcount
  exact Prediction.predict h.eta he (Params.sc_pos _ _) hz
    (Params.sc_mono hp (by decide)) (Params.sc_mono hp (by decide))
    (Params.sc_one _ _) hd hw hac hK hku

end R3.Transfer

end

noncomputable section
open scoped Classical
open Finset Filter Real
namespace R3.Transfer

/-! Conversion of posterior pair kernels into capped templates, following
the estimates for the joint trials in Section 7 of Hexagon 2612.02598v2. -/
namespace ClonePrice
open Params

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {S : Prob (I → V)} {e : Finset I} {d b : I → ℝ} {c ρ : ℝ}

lemma power (h : PairPower S e d c) : RectPower S.marg (kernel S) e d c := by
  intro i j hij he A B
  let f := fun x : I → V => if A (x i) ∧ B (x j) then (1:ℝ) else 0
  have hf : Depends e f := by
    intro x y H
    unfold f
    rw [H i (by simp [he]), H j (by simp [he])]
  have h₁ := Opt.disintegrate (Opt.ac_pi_marg S) e hf
  simp only [Prob.within_pi, f, mul_ite, mul_one, mul_zero] at h₁
  apply le_trans _ (h i j hij he A B)
  apply h₁.le.trans
  apply le_of_eq
  unfold Prob.mass
  apply Opt.avg_eq
  intro x _
  by_cases hA : A (x i) ∧ B (x j) <;> simp [hA]

lemma price_rect (he : e.card = 2) (h : RectPower S.marg (kernel S) e d (1+ρ))
    (hc : 0 < c) (hr : 0 < ρ) (hr' : ρ ≤ 1/10)
    (hd : ∀ i, 0 ≤ d i) (hu : ∀ i, d i ≤ ρ/1000)
    (hs : ∀ i, 2*d i ≤ b i/c) (hb : ∀ i, b i/c < 1) :
    Price S.marg e c b (fun x => kernel S e x / (1+2*ρ)) := by
  obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp he
  let K (a z : V) := kernel S {i,j} (fun l => if l = i then a else z)
  have hn (a z) : 0 ≤ K a z := Opt.kernel_nn _ _ _
  have hk (x : I → V) : K (x i) (x j) = kernel S {i,j} x := by
    apply Opt.kernel_dep
    intro l hl
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl|rfl <;> simp [hij.symm]
  have hrect (A B : V → Prop) :
      ((S.marg i).prod (S.marg j)).avg
        (fun z => if A z.1 ∧ B z.2 then K z.1 z.2 else 0) ≤
          (1+ρ)*((S.marg i).mass A)^(1-d i)*((S.marg j).mass B)^(1-d j) := by
    rw [← Opt.pair_avg S.marg hij (fun x y => if A x ∧ B y then K x y else 0)]
    simp only [hk]
    exact h i j hij rfl A B
  have hm : 0 < 1+2*ρ := by positivity
  have hh : Price S.marg {i,j} c b (fun x => K (x i) (x j)/(1+2*ρ)) := by
    apply price_of_pair_norm hij hc (fun a z => K a z/(1+2*ρ))
      (fun x y => div_nonneg (hn x y) hm.le)
    intro f g hf hg h₁ h₂
    have H := rect_price_norm (S.marg i) (S.marg j) K hn hr hr' (hd i) (hd j)
      (hu i) (hu j) (hs i) (hs j) (hb i) (hb j) hrect f g hf hg h₁ h₂
    simp only [div_mul_eq_mul_div]
    unfold Prob.avg
    simp only [← mul_div_assoc, ← Finset.sum_div]
    exact (div_le_one hm).mpr H
  simpa only [hk] using hh


lemma numbers {p : ℕ} (hp : 1 ≤ p) (hbig : 10000 * sc p 175 ≤ sc p 610)
    {α t β c : ℝ} (ha : 0 < α) (ht : 1 ≤ t) (hu : α < β/2)
    (hc : β/2 ≤ c) (hc' : c ≤ 1) :
    let d := (α/t^2)/sc p 610
    let ρ := 1/(10*sc p 175)
    0 ≤ d ∧ d ≤ ρ/1000 ∧ 2*d ≤ (α/t)/c ∧ (α/t)/c < 1 := by
  dsimp only
  have hx : 0 < c := ha.trans (hu.trans_le hc)
  have hs := sc_pos p 610
  have hv := sc_pos p 175
  have hα : α / t^2 ≤ 1 :=
    (div_le_self ha.le (one_le_pow₀ ht)).trans ((hu.le.trans hc).trans hc')
  have ht' : 0 < t := zero_lt_one.trans_le ht
  refine ⟨by positivity,?_,?_,?_⟩
  · rw [div_div (1:ℝ) (10*sc p 175) 1000, div_le_div_iff₀ hs (by positivity), one_mul]
    apply (mul_le_of_le_one_left (by positivity) hα).trans
    linarith only [hbig]
  · have h₂ : 2 ≤ t*sc p 610 := (sc_two hp 610).trans (le_mul_of_one_le_left hs.le ht)
    have h₃ := (mul_le_mul_of_nonneg_left hc' (by norm_num : (0:ℝ) ≤ 2)).trans
      (by simpa using h₂ : (2:ℝ)*1 ≤ t*sc p 610)
    field_simp
    nlinarith
  · exact (div_lt_one hx).mpr ((div_le_self ha.le ht).trans_lt (hu.trans_le hc))

def capped (A : OptProblem I V) (S : Prob (I → V)) (ρ : ℝ) : Fac I V :=
  fun e x => min (kernel S e x / (1+2*ρ)) (exp (A.L e))

lemma capped_charge (A : OptProblem I V) (S : Prob (I → V)) (he : 0 < ρ)
    (e : Finset I) (hc : 0 ≤ A.c e) (hc' : A.c e ≤ 1)
    {u : ℝ} (hu : 0 ≤ u)
    (htr : S.avg (fun x => max 0 (log (kernel S e x) - A.L e)) ≤ u) :
    A.c e * mutInfo S e - (2*ρ+u) ≤
      S.avg (fun x => A.c e * log (capped A S ρ e x)) := by
  have hd : 0 < 1 + 2*ρ := by positivity
  have hlog := Real.log_le_sub_one_of_pos hd
  have h : S.avg (fun x => log (kernel S e x) - (2*ρ + max 0 (log (kernel S e x) - A.L e))) ≤
      S.avg (fun x => log (capped A S ρ e x)) := by
    apply S.avg_mono_w
    intro x hx
    have hK := Opt.kernel_pos S e hx
    unfold capped
    have hmax := le_max_left (0:ℝ) (log (kernel S e x)-A.L e)
    have hmax' := le_max_right (0:ℝ) (log (kernel S e x)-A.L e)
    rcases min_choice (kernel S e x/(1+2*ρ)) (exp (A.L e)) with h|h
    · rw [h,Real.log_div hK.ne' hd.ne']
      linarith
    · rw [h, Real.log_exp]
      linarith
  rw [Prob.avg_sub, Prob.avg_add, Prob.avg_const] at h
  rw [Prob.avg_const_mul, mutInfo]
  have hb := mul_le_mul_of_nonneg_left h hc
  have htr' := mul_le_mul_of_nonneg_left htr hc
  have hcost := mul_le_of_le_one_left (show 0 ≤ 2*ρ+u by positivity) hc'
  linarith

lemma size {A : OptProblem I V} (ht : Fintype.card I + 1 ≤ A.t) :
    A.edges.card ≤ A.t^2 := by
  apply le_trans (Finset.card_filter_le _ _)
  rw [pairs, card_powersetCard, card_univ, Nat.choose_two_right]
  exact (Nat.div_le_self _ 2).trans
    ((Nat.mul_le_mul (show Fintype.card I ≤ A.t by omega) (show Fintype.card I - 1 ≤ A.t by omega)).trans
      (by rw [sq]))

end ClonePrice

open Params ClonePrice in
theorem clone_template :
    ∀ᶠ p : ℕ in atTop, ∀ (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
      (A : OptProblem I V) (y : I) (Q : Prob (I → V)) (_ : CloneInput p A y Q)
      (S : Prob (I → V)), S.marg = A.π →
      (∀ e ∈ A.edges, 0 ≤ A.L e) →
      (∀ e ∈ A.edges,
        PairPower S e (fun i => (A.α i / (A.t : ℝ)^2) / sc p 610) (1+1/(10*sc p 175))) →
      (∀ e ∈ A.edges,
        S.avg (fun x => max 0 (Real.log (kernel S e x) - A.L e)) ≤ 1/sc p 175) →
      ∃ M : Fac I V, A.template M ∧
        (∀ x, 0 < S.w x → ∀ e ∈ A.edges, 0 < M e x) ∧
        (∑ e ∈ A.edges, A.c e * mutInfo S e) - (sc p 168)⁻¹ ≤ S.avg (A.charge M) := by
  filter_upwards [eventually_ge_atTop 1, sc_absorb_one (by decide : 80 < 260) 2,
    sc_absorb_one (by decide : 175 < 610) 10000, sc_absorb (by decide : 168 < 175) 2 3]
    with p hp hgap hbig hsize I V _ _ _ _ A y Q hA S hπ _ hpower htr
  let ρ : ℝ := 1/(10*sc p 175)
  have hu := sc_pos p 175
  have hb := sc_pos p 80
  have ht : 1 ≤ (A.t:ℝ) := by
    rw [hA.t]
    exact sc_one p 3
  have hr : 0 < ρ := by unfold ρ; positivity
  have hr' : ρ ≤ 1/10 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith only [sc_one p 175]
  have hg : A.g ≤ A.β / 2 := by
    rw [hA.be,hA.gap,gap,beta,← one_div,← one_div,div_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [hgap])
  have hβ : A.β ≤ 1 := by
    rw [hA.be,beta]
    exact inv_le_one_of_one_le₀ (sc_one p 80)
  have hβ0 : 0 < A.β := by rw [hA.be,beta]; exact inv_pos.mpr hb
  have hge : 0 ≤ A.g := by rw [hA.gap,gap]; exact (inv_pos.mpr (sc_pos _ _)).le
  have Hc (e : Finset I) : A.β/2 ≤ A.c e ∧ A.c e ≤ 1 := by
    unfold OptProblem.c
    split <;> constructor <;> linarith only [hg,hβ,hβ0,hge]
  have Hcp (e : Finset I) : 0 < A.c e := by linarith only [hβ0,(Hc e).1]
  have hρ : 0 < 1+2*ρ := by positivity
  refine ⟨capped A S ρ, ?_, ?_, ?_⟩
  · intro e he
    have hsize' : e.card = 2 := (mem_powersetCard.mp (mem_filter.mp he).1).2
    refine ⟨?_,?_,?_⟩
    · intro x z hx
      unfold capped
      rw [Opt.kernel_dep S e x z hx]
    · intro x
      exact ⟨le_min (div_nonneg (Opt.kernel_nn _ _ _) hρ.le) (exp_pos _).le, min_le_right _ _⟩
    · have hnum (i : I) :=
        ClonePrice.numbers hp hbig (hA.rates i).1 ht (hA.rates i).2 (Hc e).1 (Hc e).2
      rw [← hπ]
      refine Price.lower
        (price_rect (b := A.b) hsize' (power (hpower e he)) (Hcp e) hr hr'
          (fun i => (hnum i).1) (fun i => (hnum i).2.1)
          (fun i => (hnum i).2.2.1) (fun i => (hnum i).2.2.2)) (Hcp e).le ?_
      exact fun _ => min_le_left _ _
  · intro x hx e _
    exact lt_min (div_pos (Opt.kernel_pos S e hx) hρ) (exp_pos _)
  · have H := sum_le_sum (s := A.edges) (fun e he =>
      capped_charge A S hr e (Hcp e).le (Hc e).2 (one_div_pos.mpr hu).le (htr e he))
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at H
    unfold OptProblem.charge
    rw [Prob.avg_sum]
    apply le_trans _ H
    apply sub_le_sub_left
    have h₁ : (A.edges.card:ℝ) ≤ sc p 168 ^ 2 := by
      have hh : (A.edges.card:ℝ) ≤ (A.t:ℝ)^2 := by exact_mod_cast ClonePrice.size (A:=A) hA.size
      rw [hA.t, t_cast] at hh
      exact hh.trans (pow_le_pow_left₀ (sc_pos _ _).le
        (sc_mono hp (by decide : 3 ≤ 168)) 2)
    calc
      _ ≤ sc p 168 ^ 2 * (2 / sc p 175) := mul_le_mul h₁ (by
        unfold ρ
        field_simp
        norm_num) (by positivity) (sq_nonneg _)
      _ ≤ _ := by
        have hpos := sc_pos p 168
        field_simp
        linarith only [hsize]

end R3.Transfer

end

/-! Divergence accounting for an arbitrary number of copies. -/
noncomputable section
open scoped Classical
open Finset Filter Real
namespace R3.Transfer.Clone
open Opt
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {p : ℕ} {A : OptProblem I V} {y j : I} {Q : Prob (I → V)}

lemma wlog (P : Prob (I → V)) {x : I → V} (hx : 0 < P.w x) (O : Finset I) :
    log (((fibre P O x).marg y).w (x y)) = log (P.within (insert y O) x) - log (P.within O x) := by
  have he : ((fibre P O x).marg y).w (x y) = P.within (insert y O) x / P.within O x := by
    rw [Prob.marg,Prob.map_w,Prob.mass_eq_sum]
    rw [show P.within (insert y O) x = ∑ z, P.w z * (if ∀ i ∈ insert y O, z i = x i then (1:ℝ) else 0)
      by unfold Prob.within Prob.mass Prob.avg; apply sum_congr rfl;intro z _;dsimp only;congr 2]
    rw [sum_div,sum_filter]
    apply sum_congr rfl
    intro z _
    rw [fw O hx]
    have ht : (∀ i ∈ insert y O, z i = x i) ↔ z y = x y ∧ same O z x := by
      simp only [same,forall_mem_insert]
    simp only [ht]
    by_cases h : z y = x y <;> by_cases h₁ : same O z x <;> simp [h,h₁]
  rw [he,log_div (P.within_pos _ hx).ne' (P.within_pos _ hx).ne']

lemma old_sdiff (A : OptProblem I V) : univ \ A.old = A.future := by
  simp [OptProblem.old]

lemma dummy_one (h : CloneInput p A y Q) (hj : j ∈ A.future) (hne : j ≠ y)
    {x : I → V} (hx : 0 < Q.w x) : (Q.marg j).w (x j) = 1 := by
  rw [Prob.marg,Prob.map_w]
  exact (Q.avg_congr_w (g:=fun _ => 1)
    (fun z hz => by simp [h.dummy j hj hne z x hz hx])).trans Q.avg_one

lemma dummy_old (h : CloneInput p A y Q) {x : I → V} (hx : 0 < Q.w x) :
    Q.within (univ.erase y) x = Q.within A.old x := by
  apply Q.avg_congr_w
  intro z hz
  have he : (∀ i ∈ univ.erase y, z i = x i) ↔ same A.old z x := by
    constructor
    · intro a i hi
      exact a i (mem_erase.mpr ⟨fun eq => not_old h.mem (eq ▸ hi),mem_univ i⟩)
    · intro a i hi
      by_cases ho : i ∈ A.old
      · exact a i ho
      · exact h.dummy i (is_new ho) (mem_erase.mp hi).1 z x hz hx
  unfold same at he
  simp only [he];congr 1

lemma dummy_w (h : CloneInput p A y Q) {x : I → V} (hx : 0 < Q.w x) :
    Q.within (insert y A.old) x = Q.w x := by
  unfold Prob.within
  rw [Prob.mass_eq_sum]
  apply sum_eq_single x
  · intro z hz hne
    by_contra hn
    apply hne
    have hz' : 0 < Q.w z := lt_of_le_of_ne (Q.nn z) (Ne.symm hn)
    funext i
    by_cases hi : i ∈ insert y A.old
    · exact (mem_filter.mp hz).2 i hi
    · have hn' := not_or.mp (mt mem_insert.mpr hi)
      exact h.dummy i (is_new hn'.2) hn'.1 z x hz' hx
  · exact fun hn => (hn (mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩)).elim

def baseLog (Q : Prob (I → V)) (O : Finset I) (x : I → V) :=
  log (Q.within O x) - ∑ i ∈ O, log ((Q.marg i).w (x i))

def condLog (Q : Prob (I → V)) (O : Finset I) (y j : I) (x : I → V) :=
  log (((fibre Q O x).marg y).w (x j)) - log ((Q.marg y).w (x j))

lemma cond_pos (_h : CloneInput p A y Q) (hj : j ∈ A.future) {x : I → V}
    (hx : 0 < (repeatLaw Q A.old y).w x) : 0 < ((fibre Q A.old x).marg y).w (x j) := by
  rw [repeat_w,old_sdiff A] at hx
  by_contra! hc
  have hz := hc.antisymm (((fibre Q A.old x).marg y).nn _)
  rw [prod_eq_zero hj hz,mul_zero] at hx
  exact (lt_irrefl _ hx)

lemma repeat_point (h : CloneInput p A y Q) {x : I → V}
    (hx : 0 < (repeatLaw Q A.old y).w x) :
    let S := repeatLaw Q A.old y
    log (S.w x / A.prior.w x) =
      baseLog Q A.old x + ∑ j ∈ A.future, condLog Q A.old y j x := by
  let S := repeatLaw Q A.old y
  have hv : ∀ i, 0 < (A.π i).w (x i) := by
    rw [← repeat_prior h]
    exact fun i => hx.trans_le (S.marg_ge i x)
  have hp : 0 < A.prior.w x := prod_pos fun i _ => hv i
  have hc : ∀ j ∈ A.future, 0 < ((fibre Q A.old x).marg y).w (x j) :=
    fun j hj => cond_pos h hj hx
  have ho : 0 < Q.within A.old x := by
    rw [repeat_w] at hx
    exact pos_of_mul_pos_left hx (prod_nonneg fun i _ => ((fibre Q A.old x).marg y).nn _)
  dsimp only
  rw [Real.log_div hx.ne' hp.ne',repeat_w,old_sdiff,Real.log_mul ho.ne' (prod_pos hc).ne',
    Real.log_prod (fun j hj => (hc j hj).ne')]
  have eq : log (A.prior.w x) =
      (∑ j ∈ A.future, log ((Q.marg y).w (x j))) + ∑ i ∈ A.old, log ((Q.marg i).w (x i)) := by
    change log (∏ i, (A.π i).w (x i)) = _
    rw [Real.log_prod (fun i _ => (hv i).ne'),← sum_sdiff (subset_univ A.old),old_sdiff]
    exact congrArg₂ (· + ·)
      (sum_congr rfl fun j hj => by rw [h.newPrior j hj])
      (sum_congr rfl fun i hi => by rw [h.oldPrior i hi])
  rw [eq]
  unfold baseLog condLog
  rw [sum_sub_distrib];ring

lemma clone_d (h : CloneInput p A y Q) :
    A.D₀ (repeatLaw Q A.old y) = Q.avg (baseLog Q A.old) +
      A.future.card * Q.avg (condLog Q A.old y y) := by
  let S := repeatLaw Q A.old y
  have h0 : S.avg (baseLog Q A.old) = Q.avg (baseLog Q A.old) := by
    unfold S
    rw [repeat_on Q A.old y y (not_old h.mem)]
    · apply Q.avg_congr_w
      intro x _
      have he (i) (hi : i ∈ A.old) : (x ∘ link A.old y) i = x i := by simp [link,hi]
      exact congrArg₂ (· - ·) (congrArg log (within_dep Q A.old _ _ he))
        (sum_congr rfl fun i hi => by rw [he i hi])
    · intro x z h'
      have he := fun i (hi : i ∈ A.old) => h' i (mem_insert_of_mem hi)
      exact congrArg₂ (· - ·) (congrArg log (within_dep Q A.old _ _ he))
        (sum_congr rfl fun i hi => by rw [he i hi])
  have h1 (j) (hj : j ∈ A.future) :
      S.avg (condLog Q A.old y j) = Q.avg (condLog Q A.old y y) := by
    have hdep : Depends (insert j A.old) (condLog Q A.old y j) := by
      intro x z hh
      unfold condLog
      rw [fibre_dep Q A.old x z (fun _ hi => hh _ (mem_insert_of_mem hi)),hh j (mem_insert_self ..)]
    refine (repeat_on Q A.old y j (not_old hj) hdep).trans ?_
    apply Q.avg_congr_w
    intro x _
    have he (i) (hi : i ∈ A.old) : (x ∘ link A.old y) i = x i := by simp [link,hi]
    unfold condLog
    rw [fibre_dep Q A.old _ _ he,Function.comp_apply,link_new hj]
  refine (S.avg_congr_w (fun x hx => repeat_point h hx)).trans ?_
  rw [Prob.avg_add,h0,Prob.avg_sum _ A.future (fun j => condLog Q A.old y j),
    sum_congr rfl h1,sum_const,nsmul_eq_mul]

lemma log_res (Q : Prob (I → V)) (O : Finset I) (E : Finset (Finset I)) :
    Q.avg (fun x => Real.log (Q.w x / Fitting.graph Q O E x)) =
      Q.avg (fun x => Real.log (Q.w x) - Real.log (Fitting.base Q O x)) -
        ∑ e ∈ E, mutInfo Q e := by
  unfold mutInfo
  rw [← Prob.avg_sum Q E (fun e x => log (kernel Q e x)),← Prob.avg_sub]
  apply Q.avg_congr_w
  intro x hx
  have hb : 0 < Fitting.base Q O x :=
    mul_pos (Q.within_pos O hx) (prod_pos fun i _ => hx.trans_le (Q.marg_ge i x))
  have hh : 0 < mulF (kernel Q) E x := prod_pos fun e _ => kernel_pos Q _ hx
  rw [Fitting.graph,log_div hx.ne' (mul_pos hb hh).ne',log_mul hb.ne' hh.ne',sub_add_eq_sub_sub,
    mulF,Real.log_prod (fun e _ => (kernel_pos Q e hx).ne')]

lemma res_one (h : CloneInput p A y Q) :
    res₁ A.old y Q = Q.avg (condLog Q A.old y y) - ∑ e ∈ arms A.old y, mutInfo Q e := by
  rw [res₁,log_res]
  congr 1
  apply Q.avg_congr_w
  intro x hx
  have hb : univ \ (univ.erase y) = ({y}:Finset I) := by ext; simp
  rw [Fitting.base,hb,prod_singleton,dummy_old h hx,
    Real.log_mul (Q.within_pos _ hx).ne' (hx.trans_le (Q.marg_ge y x)).ne',condLog,
    wlog Q hx,dummy_w h hx]
  ring

lemma res_zero (h : CloneInput p A y Q) :
    res₀ A.old y Q = Q.avg (baseLog Q A.old) + Q.avg (condLog Q A.old y y) -
      ((∑ e ∈ pairs A.old, mutInfo Q e) + ∑ e ∈ arms A.old y, mutInfo Q e) := by
  rw [res₀,log_res,insert_pairs (not_old h.mem),sum_union (disjoint_arm (not_old h.mem)),
    ← Prob.avg_add]
  congr 1
  apply Q.avg_congr_w
  intro x hx
  have hd : Q.within ∅ x = 1 := by simp [Prob.within,Prob.mass,Prob.avg_one]
  have hm (i : I) : 0 < (Q.marg i).w (x i) := hx.trans_le (Q.marg_ge _ _)
  have hs : (∑ i ∈ A.future, log ((Q.marg i).w (x i))) = log ((Q.marg y).w (x y)) := by
    refine sum_eq_single y ?_ (fun nh => (nh h.mem).elim)
    intro j hj hn
    rw [dummy_one h hj hn hx,log_one]
  rw [Fitting.base,hd,one_mul,sdiff_empty,Real.log_prod (fun i _ => (hm i).ne'),
    ← sum_sdiff (subset_univ A.old),old_sdiff,hs,baseLog,condLog,wlog Q hx,dummy_w h hx]
  ring

lemma residual_total (h : CloneInput p A y Q) :
    let S := repeatLaw Q A.old y
    A.D₀ S - (∑ e ∈ A.edges, mutInfo S e) =
      res₀ A.old y Q + (A.future.card-1:ℝ) * res₁ A.old y Q := by
  dsimp only
  rw [clone_d h,mutual_sum h,res_zero h,res_one h]
  ring


end R3.Transfer.Clone

end

/-! Combine the copied law with the posterior prices and field estimate. -/
noncomputable section
open scoped Classical
open Finset Filter Real
namespace R3.Transfer
open Clone

private lemma kl_same {V : Type} [Fintype V] (Q : Prob V) : KL Q Q = 0 := by
  unfold KL
  have h := Q.avg_congr_w (f:=fun x => log (Q.w x / Q.w x)) (g:=fun _ => 0)
    (fun x hx => by rw [div_self hx.ne',log_one])
  exact h.trans Q.avg_zero

private lemma en_stop (D B g J H C M L u v : ℝ)
    (hb : 0 ≤ B) (hb' : B ≤ 1)
    (hi : J - u ≤ H) (hc : B * J - g * M - u ≤ C)
    (hu : 0 ≤ u) (hv : 2*u ≤ v) (h : D-J=L) :
    D - (1-B)*H-C ≤ L + g*M + v := by
  linarith only [mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr hi),
    hc,hv,mul_nonneg hb hu,h]

theorem clone_fill :
    ∀ᶠ p : ℕ in atTop, ∀ (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
      (A : OptProblem I V) (y : I) (Q : Prob (I → V)) (h : CloneInput p A y Q),
      (∀ S : Prob (I → V), S.ac A.prior →
        BoundedFac (kernel S) A.edges (sc p 420) →
        (∀ e ∈ A.edges, KU A.π (kernel S) e (1+1/sc p 175) (sc p 600)) →
        (∑ e ∈ A.edges, mutInfo S e) - (sc p 168)⁻¹ ≤ A.G₀ S) →
      ∃ S : OptTrial A, Cloned h S := by

  filter_upwards [clone_template,Params.sc_absorb_one (by decide : 162<168) 2]
    with p ht he I V _ _ _ _ A y Q h hp
  let S := repeatLaw Q A.old y
  have ha : S.ac A.prior := by
    rw [OptProblem.prior,← repeat_prior h]
    exact Opt.ac_pi_marg _
  obtain ⟨M,hM,hpM,hc⟩ := ht I V A y Q h S (repeat_prior h)
    (fun _ he => (same_cap h he).2) (fun _ he => repeat_power h he)
    (fun _ he => repeat_trunc h he)
  have hβ : 0 ≤ A.β ∧ A.β ≤ 1 := by
    rw [h.be,Params.beta]
    exact ⟨inv_nonneg.mpr (Params.sc_pos _ _).le,
      inv_le_one_of_one_le₀ (Params.sc_one _ _)⟩
  have hb : 2*(sc p 168)⁻¹ ≤ (sc p 162)⁻¹ := by
    have h1 := Params.sc_pos p 168
    have h2 := Params.sc_pos p 162
    field_simp
    linarith
  have hz : (∑ i, (A.β-A.α i) * KL (S.marg i) (A.π i)) = 0 := by
    rw [show S.marg = A.π from repeat_prior h]
    simp only [kl_same,mul_zero,sum_const_zero]
  refine ⟨⟨S,M,ha,fun _ hx => repeat_hard h hx,hM,hpM⟩,?_,?_⟩
  · exact fun j hj i hi => repeat_sep _ _ _ _ _ (not_old hj) hi
  · change A.energy S M ≤ _
    change (∑ e ∈ A.edges, A.c e * mutInfo (repeatLaw Q A.old y) e) - _ ≤ _ at hc
    have hh := charged_sum h
    dsimp only at hh
    rw [hh] at hc
    rw [OptProblem.energy,OptProblem.valueAt,hz,sub_zero]
    exact en_stop _ _ _ _ _ _ _ _ _ _ hβ.1 hβ.2
      (hp S ha (repeat_cap h) (fun _ he => repeat_ku h he)) hc
      (inv_nonneg.mpr (Params.sc_pos _ _).le) hb (residual_total h)

theorem clone_trial :
    ∀ᶠ p : ℕ in atTop, ∀ (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
      (A : OptProblem I V) (y : I) (Q : Prob (I → V)) (h : CloneInput p A y Q),
      ∃ S : OptTrial A, Cloned h S := by
  filter_upwards [clone_predict,clone_fill] with p hp hf I V _ _ _ _ A y Q h
  exact hf I V A y Q h (hp I V A y Q h)

end R3.Transfer

end
