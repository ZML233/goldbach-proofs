import Conjectures.Cuts.Refute7e056058e0767656293a7779.P027

/-! A product of event weights is the event of simultaneous tests
times their joint weight. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Promotion

variable {I V Z : Type}

def together (J K : Finset I) (D : Z → V → V → Prop) (z : Z) (x y : I → V) :=
  ∀ i ∈ J, ∀ j ∈ K, D z (x i) (y j)

def payload (J K : Finset I) (G : Z → ℝ) (U : Z → V → ℝ)
    (D : Z → V → V → Prop) (W : V → V → ℝ) (z : Z) (x y : I → V) :=
  if together J K D z x y then
    G z * ((∏ i ∈ J, U z (x i)) * ∏ j ∈ K, U z (y j)) * ∏ j ∈ K, ∏ i ∈ J, W (x i) (y j)
  else 0

theorem payload_eq (J K : Finset I) (G : Z → ℝ) (U : Z → V → ℝ)
    (D : Z → V → V → Prop) (W : V → V → ℝ) (z : Z) (x y : I → V) :
    payload J K G U D W z x y =
    G z * ((∏ i ∈ J, U z (x i)) *
      ∏ j ∈ K, (U z (y j) * ∏ i ∈ J, eventWeight D W z (x i) (y j))) := by
  rw [prod_mul_distrib]
  by_cases h : together J K D z x y
  · have he : (∏ j ∈ K, ∏ i ∈ J, eventWeight D W z (x i) (y j)) =
        ∏ j ∈ K, ∏ i ∈ J, W (x i) (y j) := by
      refine prod_congr rfl fun j hj => prod_congr rfl fun i hi => ?_
      exact ite_eq_left (h i hi j hj)
    rw [payload,ite_eq_left h,he]
    ring
  · rw [payload,ite_eq_right h]
    unfold together at h
    push Not at h
    obtain ⟨i,hi,j,hj,he⟩ := h
    have h₀ : (∏ i ∈ J, eventWeight D W z (x i) (y j)) = 0 :=
      prod_eq_zero hi (ite_eq_right he)
    have h₁ : (∏ j ∈ K, ∏ i ∈ J, eventWeight D W z (x i) (y j)) = 0 :=
      prod_eq_zero hj h₀
    rw [h₁,mul_zero,mul_zero,mul_zero]

theorem expand_payload [Fintype I] [DecidableEq I] [Fintype V] [Fintype Z]
    (μ : Prob Z) (ν σ : Prob V) (G : Z → ℝ) (U : Z → V → ℝ)
    (D : Z → V → V → Prop) (W : V → V → ℝ) (J K : Finset I) :
    expanded μ ν σ G U (eventWeight D W) J K =
    μ.avg (fun z => (iid ν I).avg (fun x => (iid σ I).avg (payload J K G U D W z x))) := by
  have h (z : Z) (x : I → V) : payload J K G U D W z x = fun y =>
      G z * ((∏ i ∈ J, U z (x i)) *
        ∏ j ∈ K, (U z (y j) * ∏ i ∈ J, eventWeight D W z (x i) (y j))) :=
    funext (payload_eq _ _ _ _ _ _ _ _)
  simp only [expanded,h,Prob.avg_const_mul]

variable [Fintype I] [DecidableEq I] [Fintype V]

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem payload_dep (J K O : Finset I) (G : (I → V) → ℝ) (U : (I → V) → V → ℝ)
    (D : (I → V) → V → V → Prop) (W : V → V → ℝ)
    (hg : Depends O G) (hu : ∀ v, Depends O (fun z => U z v))
    (hd : ∀ u v, Depends O (fun z => D z u v))
    {z z' x y : I → V} (hz : ∀ i ∈ O, z i = z' i)
    (hx : ∀ i ∈ J, z i = x i) (hy : ∀ i ∈ K, z i = y i) :
    payload J K G U D W z z z = payload J K G U D W z' x y := by
  rw [payload_eq,payload_eq,hg _ _ hz]
  congr 1
  refine congrArg₂ (· * ·) (prod_congr rfl ?_) (prod_congr rfl ?_)
  · intro i hi
    rw [hx _ hi]
    exact hu _ _ _ hz
  · intro j hj
    rw [hy _ hj]
    refine congrArg₂ (· * ·) (hu _ _ _ hz) (prod_congr rfl ?_)
    intro i hi
    rw [hx _ hi]
    have he : D z (x i) (y j) = D z' (x i) (y j) := hd _ _ _ _ hz
    simp only [eventWeight,he]

theorem combine_joint [Nonempty V] (π : I → Prob V) (ν σ : Prob V) (O J : Finset I)
    (F : (I → V) → ℝ) :
    (Prob.pi (combine π (combine (fun _ => ν) (fun _ => σ) J) O)).avg F =
      (Prob.pi π).avg (fun z => (iid ν I).avg (fun x => (iid σ I).avg
        (fun y => F (splice O z (splice J x y))))) := by
  rw [splice_avg]
  congr 1
  funext z
  exact splice_avg _ _ _ (fun w => F (splice O z w))

end R3.Promotion

end

/-! Insert a bipartite weight on an unoriented edge set, using the
disjointness of its sides to recover the reading order. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Promotion
open Params

variable {I V : Type} [Fintype I] [DecidableEq I] {J K E : Finset I}

def link (w : I × I) : Finset I := {w.1,w.2}

def links (J K : Finset I) : Finset (Finset I) := (J ×ˢ K).image link

def capPair (J K : Finset I) (W : V → V → ℝ) : Fac I V :=
  fun e => if h : e ∈ links J K then
    let w := (mem_image.mp h).choose
    fun x => W (x w.1) (x w.2)
  else fun _ => 1

omit [Fintype I] in
theorem link_inj (hd : Disjoint J K) : Set.InjOn (link (I:=I)) (↑(J ×ˢ K) : Set (I × I)) := by
  intro u hu v hv h
  obtain ⟨hu₁,hu₂⟩ := mem_product.mp hu
  obtain ⟨hv₁,hv₂⟩ := mem_product.mp hv
  have h₁ : u.1 ∈ link v := h ▸ (show u.1 ∈ link u from mem_insert_self _ _)
  have h₂ : u.2 ∈ link v :=
    h ▸ (show u.2 ∈ link u from mem_insert_of_mem (mem_singleton_self _))
  simp only [link,mem_insert,mem_singleton] at h₁ h₂
  exact Prod.ext (h₁.resolve_right fun he => disjoint_left.mp hd hu₁ (he.symm ▸ hv₂))
    (h₂.resolve_left fun he => disjoint_left.mp hd hv₁ (he ▸ hu₂))

omit [Fintype I] in
theorem capPair_at (hd : Disjoint J K) {i j : I} (hi : i ∈ J) (hj : j ∈ K)
    (W : V → V → ℝ) :
    capPair J K W {i,j} = fun x => W (x i) (x j) := by
  have h : ({i,j} : Finset I) ∈ links J K := mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩
  rw [capPair,dite_eq_left h]
  have he : (mem_image.mp h).choose = (i,j) :=
    link_inj hd (mem_image.mp h).choose_spec.1 (mem_product.mpr ⟨hi,hj⟩)
      (mem_image.mp h).choose_spec.2
  simp only [he]

omit [Fintype I] in
theorem capPair_off (h : E ∉ links J K) (W : V → V → ℝ) :
    capPair J K W E = fun _ => 1 := dite_eq_right h

omit [Fintype I] in
theorem capPair_prod (hd : Disjoint J K) (W : V → V → ℝ)
    (A : Finset (Finset I)) (ha : links J K ⊆ A) (z : I → V) :
    mulF (capPair J K W) A z = ∏ j ∈ K, ∏ i ∈ J, W (z i) (z j) := by
  unfold mulF
  rw [← Finset.prod_subset ha (f:=fun e => capPair J K W e z)
    (fun e _ h => congrFun (capPair_off h W) z)]
  rw [links,prod_image (link_inj hd),prod_product_right]
  refine prod_congr rfl fun j hj => prod_congr rfl fun i hi => ?_
  exact congrFun (capPair_at hd hi hj W) z

variable [Fintype V] {ν : I → Prob V} {F F' : Fac I V} {a b : ℝ}

theorem ku_const (h : F E = fun _ => 1) (ha : 1 ≤ a) : KU ν F E a b := by
  intro u hu
  rw [h]
  simp only [one_mul,maskOne,Prob.avg_pi_prod]
  have hm := prod_nonneg (s:=E) (f:=fun i => (ν i).avg (u i))
    fun i hi => (ν i).avg_nonneg (fun x => (hu i hi x).1)
  exact (le_mul_of_one_le_left hm ha).trans (le_add_of_nonneg_right (Real.exp_pos _).le)

theorem ku_pair {i j : I} (hn : i ≠ j) (W : V → V → ℝ)
    (h : F {i,j} = fun z => W (z i) (z j))
    (hu : ∀ f g : V → ℝ, Mask f → Mask g →
      ((ν i).prod (ν j)).avg (fun z => W z.1 z.2 * (f z.1 * g z.2)) ≤
        a*((ν i).avg f * (ν j).avg g) + Real.exp (-b)) :
    KU ν F {i,j} a b := by
  intro u hm
  rw [h]
  simp only [maskOne,prod_insert (show i ∉ ({j} : Finset I) by simp [hn]),prod_singleton]
  rw [Opt.pair_avg ν hn (fun x y => W x y * (u i x * u j y))]
  exact hu _ _ (hm i (by simp)) (hm j (by simp))

theorem ku_change [Nonempty V] {π : I → Prob V} (hs : KU ν F E a b)
    (hf : Depends E (F E)) (he : F' E = F E) (h : ∀ i ∈ E, π i = ν i) :
    KU π F' E a b := by
  intro u hu
  have hd : Depends E (fun x => F E x * maskOne E u x) := by
    intro x y hx
    dsimp only
    rw [hf x y hx,maskOne,maskOne]
    congr 1
    exact prod_congr rfl fun i hi => by rw [hx i hi]
  rw [he,pi_depends h hd,prod_congr (s₁:=E) (s₂:=E) rfl (f:=fun i => (π i).avg (u i))
    (g:=fun i => (ν i).avg (u i)) (fun i hi => by rw [h _ hi])]
  exact hs u hu

end R3.Promotion

end

/-! The crossing template is half the accepted weight. All other
uncharged pairs have constant template. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Promotion.Step
open Params Pressure Site

variable {p k q : ℕ} {V : Type} [Fintype V]
  {A : OptProblem (Idx p k q) V} {Z : OptResult A} (P : Step Z)

def cross := capPair P.J P.K P.W
def template := capPair P.J P.K (fun x y => P.W x y / 2)

theorem link_subset : links P.J P.K ⊆ uncharged A P.B P.m := by
  intro e he
  obtain ⟨w,hw,rfl⟩ := mem_image.mp he
  obtain ⟨hi,hj⟩ := mem_product.mp hw
  exact P.middle hi hj

theorem link_off {e : Finset (Idx p k q)} (h : e ⊆ P.B.old) : e ∉ links P.J P.K := by
  intro he
  obtain ⟨w,hw,rfl⟩ := mem_image.mp he
  exact (mem_sdiff.mp (h (mem_insert_of_mem (mem_singleton_self _)))).2 (mem_product.mp hw).2

omit [Fintype V] in
theorem cross_dep {i j : Idx p k q} (W : V → V → ℝ) :
    Depends {i,j} (fun x => W (x i) (x j)) := by
  intro x y h
  simp only [h i (mem_insert_self _ _),h j (mem_insert_of_mem (mem_singleton_self _))]

theorem price_mid {i j : Idx p k q} (hi : i ∈ P.J) (hj : j ∈ P.K) :
    Price P.B.π {i,j} (P.B.c {i,j}) P.B.b (P.template {i,j}) := by
  have hn : i ≠ j := fun h => disjoint_left.mp P.part hi (h.symm ▸ hj)
  rw [template,capPair_at P.part hi hj]
  apply price_of_pair_norm hn (P.cost_pos _) (fun x y => P.W x y / 2)
    (fun x y => div_nonneg (P.ok.bound x y).1 (by norm_num))
  rw [P.tax_B,P.tax_B,P.middle_cost hj,P.left_law hi,P.right_law hj]
  exact P.ok.norm

theorem template_mid {i j : Idx p k q} (hi : i ∈ P.J) (hj : j ∈ P.K) :
    Depends {i,j} (P.template {i,j}) ∧
    (∀ x, 0 ≤ P.template {i,j} x ∧ P.template {i,j} x ≤ Real.exp (P.B.L {i,j})) ∧
    Price P.B.π {i,j} (P.B.c {i,j}) P.B.b (P.template {i,j}) := by
  refine ⟨?_,?_,P.price_mid hi hj⟩
  · rw [template,capPair_at P.part hi hj]
    exact cross_dep (i:=i) (j:=j) (fun x y => P.W x y / 2)
  · intro x
    rw [template,capPair_at P.part hi hj,P.middle_cap hi hj]
    obtain ⟨h₁,h₂⟩ := P.ok.bound (x i) (x j)
    exact ⟨div_nonneg h₁ (by norm_num),(half_le_self h₁).trans h₂⟩

theorem template_cost {i j : Idx p k q} (hi : i ∈ P.J) (hj : j ∈ P.K)
    (x : Idx p k q → V) (h : 0 < P.cross {i,j} x) :
    0 < P.template {i,j} x ∧
      P.B.β * Real.log (P.cross {i,j} x) - P.B.c {i,j} * Real.log (P.template {i,j} x) ≤ 1 := by
  rw [cross,capPair_at P.part hi hj] at h
  rw [cross,capPair_at P.part hi hj,template,capPair_at P.part hi hj,P.middle_cost hj,P.cost_B]
  refine ⟨half_pos h,?_⟩
  rw [Real.log_div h.ne' (by norm_num)]
  have hb : 0 < beta p ∧ beta p < 1/4 := P.post.be ▸ Z.good.beta
  have hl := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  nlinarith only [hb.2,mul_le_mul_of_nonneg_left hl hb.1.le]

theorem book : Extra A P.B P.m P.cross P.template (fun _ => 1) := by
  refine ⟨?_,?_⟩
  · intro e he
    rcases P.extra_cases he with ho|⟨i,hi,j,hj,rfl⟩
    · rw [template,capPair_off (P.link_off ho)]
      exact ⟨fun _ _ _ => rfl,fun _ => ⟨zero_le_one,Real.one_le_exp (P.caps _ (mem_sdiff.mp he).1)⟩,
        price_one _ _ (P.cost_pos e).le
          (fun i _ => div_nonneg (P.small i).1.le (Nat.cast_nonneg _))⟩
    · exact P.template_mid hi hj
  · intro e he x hx
    rcases P.extra_cases he with ho|⟨i,hi,j,hj,rfl⟩
    · rw [cross,template,capPair_off (P.link_off ho),capPair_off (P.link_off ho)]
      simp
    · exact P.template_cost hi hj x hx

end R3.Promotion.Step

end

/-! Every retained edge sees at most one shifted coordinate. This
allows the two arriving distributions to differ without changing
any of the old edge estimates. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Promotion.Step
open Params Pressure Site

variable {p k q : ℕ} {V : Type} [Fintype V]
  {A : OptProblem (Idx p k q) V} {Z : OptResult A} (P : Step Z)

variable [Nonempty V]

def edges := graph Z P.m P.cross

theorem as_old {e : Finset (Idx p k q)} (h : e ∈ Copies.retained P.m A.edges) :
    P.edges e = relabelFac P.m Z.K e :=
  ite_eq_left h

theorem as_extra {e : Finset (Idx p k q)} (h : e ∈ uncharged A P.B P.m) :
    P.edges e = P.cross e := ite_eq_right (mem_sdiff.mp h).2

theorem constant {e : Finset (Idx p k q)} (h : e ∈ uncharged A P.B P.m)
    (h' : e ⊆ P.B.old) : P.edges e = fun _ => 1 := by
  rw [P.as_extra h,cross,capPair_off (P.link_off h')]

theorem edge_link {i j : Idx p k q} (hi : i ∈ P.J) (hj : j ∈ P.K) :
    P.edges {i,j} = fun x => P.W (x i) (x j) := by
  rw [P.as_extra (P.middle hi hj),cross,capPair_at P.part hi hj]

omit [Nonempty V] in
theorem edge_law {e : Finset (Idx p k q)} (h : e ∈ Copies.retained P.m A.edges) :
    ∃ ξ, sound Z ξ ∧ ∀ i ∈ e, P.B.π i = (shifted Z ξ ∘ P.m) i := by
  have hold (ξ : Prob V) (i : Idx p k q) (hi : i ∈ old (2^k) P.L) :
      P.B.π i = (shifted Z ξ ∘ P.m) i := (P.old_law hi).trans (shifted_old Z ξ i hi).symm
  rcases retained_shape P.hf h with ho|⟨i,hi,j,hj,rfl⟩
  · exact ⟨P.ν,P.left,fun i he => hold _ _ (ho he)⟩
  have hx : ∃ ξ, sound Z ξ ∧ P.B.π j = ξ := by
    rcases born_or_later hj P.r with hh|hh
    · exact ⟨P.ν,P.left,P.left_law hh⟩
    · exact ⟨P.σ,P.right,P.right_law hh⟩
  obtain ⟨ξ,hξ,hjξ⟩ := hx
  refine ⟨ξ,hξ,?_⟩
  intro u hu
  rw [mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl
  · exact hold _ _ hi
  · exact hjξ.trans (shifted_fresh Z ξ _ hj).symm


theorem edge_bound : BoundedFac P.edges P.B.edges (cap p) := by
  intro e he
  by_cases hh : e ∈ Copies.retained P.m A.edges
  · rw [P.as_old hh]
    have hk := P.left.capK.relabel P.m (Copies.retained P.m A.edges)
      (fun _ h => (Copies.retained_iff.mp h).1)
    exact hk e hh
  have hu := mem_sdiff.mpr ⟨he,hh⟩
  rcases P.extra_cases hu with ho|⟨i,hi,j,hj,rfl⟩
  · rw [P.constant hu ho]
    exact ⟨fun _ _ _ => rfl,fun _ => ⟨zero_le_one,Real.one_le_exp (sc_pos _ _).le⟩⟩
  · rw [P.edge_link hi hj]
    exact ⟨cross_dep P.W, fun x => ⟨(P.ok.bound _ _).1,(P.ok.bound (x i) (x j)).2.trans
      (Real.exp_le_exp.mpr P.ok.hi)⟩⟩

theorem edge_upper (e : Finset (Idx p k q)) (he : e ∈ P.B.edges) :
    KU P.B.π P.edges e (1+delta p) (sc p 500) := by
  by_cases hh : e ∈ Copies.retained P.m A.edges
  · obtain ⟨ξ,hξ,hm⟩ := P.edge_law hh
    obtain ⟨ha,hinj⟩ := Copies.retained_iff.mp hh
    have hk := (hξ.ku _ ha).relabel hinj (hξ.capK _ ha).1
    have hd := (P.edge_bound _ he).1
    rw [P.as_old hh] at hd
    exact ku_change hk hd (P.as_old hh) hm
  have hu := mem_sdiff.mpr ⟨he,hh⟩
  rcases P.extra_cases hu with ho|⟨i,hi,j,hj,rfl⟩
  · exact ku_const (P.constant hu ho) (drop_ready P.hp).lam
  · have hn : i ≠ j := fun h => disjoint_left.mp P.part hi (h.symm ▸ hj)
    apply ku_pair hn P.W (P.edge_link hi hj)
    rw [P.left_law hi,P.right_law hj]
    exact P.ok.ku

theorem edge_norm : P.B.prior.avg (mulF P.edges P.B.edges) ≤ 2 :=
  norm_two P.B.π P.edges _ P.hp P.edge_card (simple P.B).1 P.edge_bound P.edge_upper

theorem graph_factor (z : Idx p k q → V) :
    mulF P.edges P.B.edges z =
      mulF (relabelFac P.m Z.K) (Copies.retained P.m A.edges) z *
      ∏ j ∈ P.K, ∏ i ∈ P.J, P.W (z i) (z j) := by
  rw [← capPair_prod P.part P.W _ P.link_subset]
  unfold mulF
  rw [← prod_sdiff P.pairs,mul_comm]
  congr 1
  · exact prod_congr rfl fun _ h => congrFun (P.as_old h) z
  · exact prod_congr rfl fun _ h => congrFun (P.as_extra h) z

end R3.Promotion.Step

end

/-! Identification of the trial weight with the complete bipartite
replication moment. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Promotion.Step
open Params Pressure Site

variable {p k q : ℕ} {V : Type} [Fintype V]
  {A : OptProblem (Idx p k q) V} {Z : OptResult A} (P : Step Z)

def eventD := retain (Both P.G Z P.L P.r P.rep) P.S

def event (z : Idx p k q → V) := together P.J P.K P.eventD z z z

theorem event_old (u v : V) :
    Depends (old (2^k) P.L) (fun z => P.eventD z u v) := by
  intro x y h
  have he := both_dep P.G Z P.L P.r P.rep u v x y h
  simp only [eventD,retain,he]

theorem event_cross {z : Idx p k q → V} (h : P.event z) :
    AllCross P.G Z P.L P.r P.rep P.S z := by
  intro j i hi
  exact (h _ (born_mem P.r j) i hi).symm

theorem fresh_set : P.J ∪ P.K ⊆ future (2^k) P.L :=
  union_subset (born_fresh k P.hr) (later_fresh k P.L P.r)

theorem prior_eq :
    P.B.π = combine (Z.ν ∘ P.m) (combine (fun _ => P.ν) (fun _ => P.σ) P.J) (old (2^k) P.L) := by
  funext i
  rcases old_or_fresh P.L i with hi|hi
  · rw [P.old_law hi,combine,ite_eq_left hi,Function.comp_apply]
  · have hx := (mem_sdiff.mp hi).2
    rw [combine,ite_eq_right hx,combine]
    rcases born_or_later hi P.r with hs|hs
    · rw [P.left_law hs,ite_eq_left (show i ∈ P.J from hs)]
    · have hn : i ∉ P.J := fun h => disjoint_left.mp P.part h hs
      rw [P.right_law hs,ite_eq_right hn]

variable [Nonempty V]

theorem scope_split (z : Idx p k q → V) :
    view P.m univ A.edges A.faces Z.K (Z.F (energy p k)) z =
    center Z P.L P.rep z * ((∏ i ∈ P.J, strand Z P.L P.rep z (z i)) *
      ∏ j ∈ P.K, strand Z P.L P.rep z (z j)) := by
  have hno (i : Idx p k q) (hi : i ∈ P.J ∪ P.K) := (mem_sdiff.mp (P.fresh_set hi)).2
  have hm (i : Idx p k q) (hi : i ∈ P.J ∪ P.K) : P.m i = P.m (first p k q) :=
    (fresh_image _ (P.fresh_set hi)).trans (fst_update k P.L P.rep).symm
  have hu : old (2^k) P.L ∪ (P.J ∪ P.K) = univ := partition_all k P.L P.r
  rw [← hu,split_view _ _ _ (fst_old k P.L) hno hm (fun _ h => (P.left.capK _ h).1)
    (fun _ h => (P.left.capF _ h).1),prod_union P.part]
  rfl

def value := weight Z (energy p k) P.B P.m P.cross P.event

theorem value_eq (z : Idx p k q → V) :
    P.value z = payload P.J P.K (center Z P.L P.rep) (strand Z P.L P.rep)
      P.eventD P.W z z z := by
  have he := P.scope_split z
  rw [view,slots_univ,slots_univ] at he
  unfold value weight payload
  change (if P.event z then mulF P.edges P.B.edges z * _ else _) =
    if P.event z then _ else _
  split
  · rw [P.graph_factor,← he]
    ring
  · rfl

theorem value_splice (z x y : Idx p k q → V) :
    P.value (splice (old (2^k) P.L) z (splice P.J x y)) =
    payload P.J P.K (center Z P.L P.rep) (strand Z P.L P.rep)
      P.eventD P.W z x y := by
  rw [P.value_eq]
  refine payload_dep _ _ (old (2^k) P.L) _ _ _ _ (view_dep _ _ _ _ _ _)
    (arm_dep _ _ _ _ _ _ _) P.event_old ?_ ?_ ?_
  · intro i hi
    simp [splice,hi]
  · intro i hi
    have hx := (mem_sdiff.mp (born_fresh k P.hr hi)).2
    simp [splice,hx,hi]
  · intro i hi
    have hx := ((later_mem _).mp hi).1
    have hn : i ∉ P.J := fun h => disjoint_left.mp P.part h hi
    simp [splice,hx,hn]

theorem moment :
    P.B.prior.avg P.value =
    expanded (ground Z P.L P.rep) P.ν P.σ (center Z P.L P.rep) (strand Z P.L P.rep)
      (eventWeight P.eventD P.W) P.J P.K := by
  rw [OptProblem.prior,P.prior_eq,combine_joint,expand_payload]
  unfold ground
  congr 1
  funext z
  congr 1
  funext x
  congr 1
  exact funext (P.value_splice z x)

end R3.Promotion.Step

end

/-! The trial energy follows from one single-pair mass estimate.
The threshold and the list of representatives are shared by all
future first arrivals at the promoted role. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Promotion.Step
open Params Pressure Site

variable {p k q : ℕ} {V : Type} [Fintype V] [Nonempty V]
  {A : OptProblem (Idx p k q) V} {Z : OptResult A} (P : Step Z)

def sufficient : Prop :=
  Real.exp (-(priceA p+3)) ≤
  mass (ground Z P.L P.rep) P.ν P.σ (center Z P.L P.rep) (strand Z P.L P.rep)
    (eventWeight P.eventD P.W)

def charge := (P.J.card:ℝ) * P.K.card * (priceA p + 4)

theorem lower (h : P.sufficient) :
    Real.exp (-P.charge) ≤ P.B.prior.avg P.value := by
  rw [P.moment]
  exact expanded_lower _ _ _ _ _ _ _ _ _ (born_some k P.r) (later_some k P.L P.r)
    (view_nn _ _ P.left.capK P.left.capF)
    (arm_nn _ _ _ P.left.capK P.left.capF) (fun x y => (P.ok.bound x y).1)
    (source_one P.hp P.size Z P.L P.rep P.σ P.right)
    (source_limit P.hp P.size Z P.L P.rep P.ν P.left P.J (born_fresh k P.hr))
    (priceA p) h

theorem ready (h : P.sufficient) :
    Ready Z (energy p k) P.B P.m P.cross P.event
      (Z.E - clearCost p k + repBudget p k q) P.charge (cap p) := by
  refine ⟨P.edge_bound,(sc_pos ..).le,P.edge_norm,?_,P.lower h,?_⟩
  · change A.η * (P.B.edges.card:ℝ) * cap p ≤ 1
    rw [P.post.eta]
    exact edge_small P.space P.edge_card
  · intro x _ hx
    have he : P.event x := by
      by_contra hn
      rw [weight,ite_eq_right hn] at hx
      exact lt_irrefl _ hx
    exact obligations P.hc P.hf P.hard P.hr (P.event_cross he)

theorem trial (h : P.sufficient) :
    Feasible P.G Z P.L P.gate P.r P.rep P.ν P.σ P.S P.l := by
  obtain ⟨Q,hQ⟩ := weightedtrial Z (energy p k) P.B P.m P.cross P.template
    (fun _ => 1) P.event _ _ (cap p) P.movement P.book (P.ready h)
  refine ⟨Q,hQ.trans ?_⟩
  have he : P.B.t = t p := P.post.sz
  rw [he]
  exact promotion_energy P.hp (P.space.score k P.G.small.le) P.size
    P.r P.L Z.E _ P.uncharged_cost

end R3.Promotion.Step

end

/-! Simultaneous promotion and first arrival. A single screen is selected
before the law and role. The representatives and birth relation are
then selected before either of the laws at the arriving port. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Promotion
open Params Site Pressure

section Mass
variable {V Z : Type} [Fintype V] [Fintype Z]

theorem outgoing (μ : Prob Z) (ξ : Prob V) (G : Z → ℝ) (U : Z → V → ℝ)
    (D : Z → V → V → Prop) (a : ℝ)
    (h : Real.exp (-a) ≤ (ξ.prod ξ).avg (fun w => fiberMass μ G U D w.1 w.2)) :
    Real.exp (-(a+3)) ≤
      mass μ ξ ξ G U (eventWeight (retain D (birthSupport μ ξ G U D a)) (fun _ _ => 1)) := by
  rw [disintegrate]
  simp only [one_mul]
  refine le_trans ?_ (save_birth μ ξ G U D a h)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  have h₃ : 2 ≤ Real.exp 3 := by linarith [Real.add_one_le_exp 3]
  apply le_trans (mul_le_mul_of_nonneg_left h₃ (Real.exp_pos _).le)
  rw [← Real.exp_add,show -(a+3)+3 = -a by ring]

theorem incoming (μ : Prob Z) (ξ ν σ : Prob V) (G : Z → ℝ) (U : Z → V → ℝ)
    (D : Z → V → V → Prop) (S : V → V → Prop) (W : V → V → ℝ) (a : ℝ)
    (hn : ∀ x y, 0 ≤ W x y)
    (hw : 4/5 ≤ (ν.prod σ).avg (fun w => W w.1 w.2))
    (hs : ∀ x y, 0 < W x y → S x y ∧ birthSupport μ ξ G U D a x y) :
    Real.exp (-(a+3)) ≤ mass μ ν σ G U (eventWeight (retain D S) W) := by
  apply enter_mass μ ν σ G U _ W a hn hw
  intro x y h
  rw [fiber_retain,ite_eq_left (hs x y h).1]
  exact (hs x y h).2.2.2

end Mass

variable {p k q : ℕ} {V : Type} [Fintype V] [Nonempty V]
  {A : OptProblem (Idx p k q) V}
  {gate : Gate q (2^p) (2^k) V} {L C : Finset (Label p q)} {r : Label p q}

theorem complete_record (hp : 1000 ≤ p) (space : OptScale.Space p) (arr : ArrivalAt p)
    (G : Input V p k q) (Z : OptResult A)
    (post : Post p k Z) (hc : C ⊆ L) (hf : A.future = future (2^k) L)
    (hh : A.hard = hard G.c G.E L C gate)
    (ha : ∀ i ∈ A.future, A.α i = alphaOne p k)
    (T : V → Prop) (hs : Switch p k Z (first p k q) T)
    (ξ : Prob V) (hξ : OnScreen (Z.ν (first p k q)) T (shiftPost p k) ξ)
    (hr : r ∉ L) (rep : Label p q → Fin (2^k))
    (hw : Real.exp (-priceA p) ≤ weighted (Prob.pi (shifted Z ξ ∘ useRep L rep))
      (view (useRep L rep) (region k L) A.edges A.faces Z.K (Z.F (energy p k)))
      (wins G Z L r rep)) :
    Nonempty (Record G Z L gate r T ξ) := by
  let μ := ground Z L rep
  let g := center Z L rep
  let U := strand Z L rep
  let d := Both G Z L r rep
  let D := birthSupport μ ξ g U d (priceA p)
  have h : sound Z ξ := hs ξ hξ
  have hd := hw.trans_eq (pair_value G Z L r rep ξ h)
  refine ⟨⟨rep,D,birth_symm μ ξ g U d (priceA p) (both_symm G Z L r rep),
    fun x y he => ⟨hξ.2 x he.1,hξ.2 y he.2.1⟩,?_,?_⟩⟩
  · let P : Step Z := ⟨G,L,C,gate,r,rep,ξ,ξ,D,0,(fun _ _ => 1),hp,space,post,hc,hf,hh,
      ha,hr,hξ.1,hξ.1,h,h,(arr V ξ ξ).1⟩
    exact P.trial (outgoing μ ξ g U d (priceA p) hd)
  · intro ν σ S l R hν hσ send
    obtain ⟨W,ok,hW,hw'⟩ := (arr V ν σ).2 S D l R send
    let P : Step Z := ⟨G,L,C,gate,r,rep,ν,σ,S,l+sc p 220,W,hp,space,post,hc,hf,hh,
      ha,hr,hν.1,hσ.1,hs _ hν,hs _ hσ,ok⟩
    exact P.trial (incoming μ ξ ν σ g U d S W (priceA p) (fun x y => (ok.bound x y).1) hW hw')

theorem promote (hp : 10000 ≤ p) (space : OptScale.Space p) (arr : ArrivalAt p)
    (prod : ProductEstimate p) : PromotionAt p := by
  intro V _ _ k q G A Z L C gate post hc hf hh ha bad T₀ h₀ sw
  have hp' : 1000 ≤ p := by omega
  obtain ⟨T,ht,hl,hs⟩ := common_screen Z hp' hf bad T₀ h₀
  refine ⟨T,ht,hl,?_⟩
  intro ξ hξ r hr hd
  have sw' : Switch p k Z (first p k q) T :=
    fun ν h => sw ν ⟨h.1,fun x hx => ht x (h.2 x hx)⟩
  have hξ' : OnScreen (Z.ν (first p k q)) T (shiftPost p k) ξ :=
    ⟨fun x => (hξ.1 x).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (first_shift hp'))
      ((Z.ν (first p k q)).nn x)),hξ.2⟩
  obtain ⟨rep,hrep⟩ := fixed_draw (C:=C) (r:=r) G Z hp prod post hf ξ hd
    (sw' ξ hξ') (hs ξ hξ.2)
  exact complete_record hp' space arr G Z post hc hf hh ha T sw' ξ hξ' hr rep hrep

theorem promotion_at : ∀ᶠ p : ℕ in atTop, PromotionAt p := by
  filter_upwards [eventually_ge_atTop 10000,OptScale.space_at,arrival_at,product_estimate]
    with p hp space arr prod
  exact promote hp space arr prod

end R3.Promotion

end
