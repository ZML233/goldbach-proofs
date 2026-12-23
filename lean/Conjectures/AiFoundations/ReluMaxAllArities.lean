import Mathlib

/-
Exact homogeneous maximum in two hidden layers.

Source for the geometric construction and signed walk:
F. Brunck, C. Hertrich, K. Rueß, J. Stade, A. Yehudayoff,
Two ReLU Layers is All You Need, arXiv:2610.28587, Sections 6 to 8.
Also consulted J. P. Zimmermann, arXiv:2610.26795, for the face viewpoint.

Here the walk is evaluated by induction on the remaining set. Its terms
are linear images of a single cube-based pyramid. A linear right-jump
functional on one-dimensional sections converts the signed identity to
support functions. We remove boundary terms with a separating functional
and directional evaluations. No numerical coefficients are assumed.
-/
noncomputable section
namespace NeuralMaximum
open Filter Finset
open scoped Topology

variable {n : ℕ}

-- Linear extensions of the eventual value and of finite summation.
theorem eventuallyLinear (F : Filter ℝ) [F.NeBot] :
    ∃ L : (ℝ → ℝ) →ₗ[ℝ] ℝ, ∀ f : ℝ → ℝ, ∀ c, (∀ᶠ t in F, f t = c) → L f = c := by
  let Z : Submodule ℝ (ℝ → ℝ) := by
    refine ⟨⟨⟨{f | ∀ᶠ t in F, f t = 0},?_⟩,Eventually.of_forall fun _ => rfl⟩,?_⟩
    · intro f g hf hg
      change ∀ᶠ t in F, (f + g) t = 0
      filter_upwards [show ∀ᶠ t in F, f t = 0 from hf, show ∀ᶠ t in F, g t = 0 from hg]
        with t ht hu using by simp [ht,hu]
    · intro c f hf
      change ∀ᶠ t in F, (c • f) t = 0
      filter_upwards [show ∀ᶠ t in F, f t = 0 from hf] with t ht using by simp [ht]
  have hn : (fun _ : ℝ => (1 : ℝ)) ∉ Z := by
    intro h
    obtain ⟨_,hx⟩ := (show ∀ᶠ _t in F, (1:ℝ) = 0 from h).exists
    exact one_ne_zero hx
  obtain ⟨l,hl,hz⟩ := Submodule.exists_le_ker_of_notMem hn
  refine ⟨(l (fun _ => 1))⁻¹ • l,fun f c hc => ?_⟩
  have hmem : f - c • (fun _ : ℝ => (1 : ℝ)) ∈ Z := by
    change ∀ᶠ t in F, (f - c • (fun _ : ℝ => (1 : ℝ))) t = 0
    filter_upwards [hc] with t ht using by simp [ht]
  have h := LinearMap.mem_ker.mp (hz hmem)
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at h
  rw [LinearMap.smul_apply,smul_eq_mul,h,mul_comm c,← mul_assoc,inv_mul_cancel₀ hl,one_mul]

def ev (F : Filter ℝ) [F.NeBot] := (eventuallyLinear F).choose

theorem ev_of {F : Filter ℝ} [F.NeBot] {f : ℝ → ℝ} {c : ℝ}
    (hc : ∀ᶠ t in F, f t = c) : ev F f = c :=
  (eventuallyLinear F).choose_spec f c hc

theorem finiteSumLinear :
    ∃ L : (ℝ → ℝ) →ₗ[ℝ] ℝ, ∀ a c : ℝ, L (fun x => if a = x then c else 0) = c := by
  let i : (ℝ →₀ ℝ) →ₗ[ℝ] (ℝ → ℝ) := Finsupp.lcoeFun
  have hi : i.ker = ⊥ := LinearMap.ker_eq_bot.mpr fun f g h => Finsupp.ext fun x =>
    congrFun (show (⇑f : ℝ → ℝ) = ⇑g from h) x
  obtain ⟨u,hu⟩ := i.exists_leftInverse_of_injective hi
  refine ⟨(Finsupp.linearCombination ℝ (fun _ : ℝ => (1 : ℝ))).comp u, fun a c => ?_⟩
  have hfun : (fun x => if a = x then c else 0) = i (Finsupp.single a c) := by
    funext x
    exact (Finsupp.single_apply).symm
  have hu' : u (i (Finsupp.single a c)) = Finsupp.single a c := by
    rw [← LinearMap.comp_apply,hu,LinearMap.id_apply]
  rw [hfun,LinearMap.comp_apply,hu',
    Finsupp.linearCombination_single,smul_eq_mul,mul_one]

def atomSum := finiteSumLinear.choose

def ind {α : Type} (S : Set α) (x : α) : ℝ := by
  classical
  exact if x ∈ S then 1 else 0

theorem in_ind {α : Type} {S : Set α} {x : α} (h : x ∈ S) : ind S x = 1 := by
  simp [ind,h]

theorem out_ind {α : Type} {S : Set α} {x : α} (h : x ∉ S) : ind S x = 0 := by
  simp [ind,h]

def atom (w : ℝ → ℝ) : (ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := atomSum fun x => w x * (f x - ev (𝓝[>] x) f)
  map_add' f g := by
    rw [← map_add]; congr 1; funext x
    simp only [Pi.add_apply,map_add]
    ring
  map_smul' c f := by
    change _ = c • atomSum _
    rw [← map_smul]; congr 1; funext x
    simp only [Pi.smul_apply,map_smul,smul_eq_mul]
    ring

theorem atom_of_greatest (w : ℝ → ℝ) {S : Set ℝ} {b : ℝ} (hc : IsClosed S)
    (hv : Convex ℝ S) (hb : IsGreatest S b) : atom w (ind S) = w b := by
  change atomSum _ = _
  rw [← show atomSum (fun x => if b = x then w b else 0) = w b from
    finiteSumLinear.choose_spec _ _]
  congr 1
  funext x
  by_cases he : b = x
  · subst x
    have h : ev (𝓝[>] b) (ind S) = 0 := by
      apply ev_of
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact out_ind fun h => not_lt_of_ge (hb.2 h) ht
    simp [h, in_ind hb.1]
  rw [ite_eq_right he]
  by_cases hx : x ∈ S
  · have h : ev (𝓝[>] x) (ind S) = 1 := by
      apply ev_of
      filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds ((hb.2 hx).lt_of_ne (Ne.symm he))).filter_mono nhdsWithin_le_nhds]
        with t ht ht'
      exact in_ind (hv.ordConnected.out hx hb.1 ⟨le_of_lt ht,le_of_lt ht'⟩)
    simp [h, in_ind hx]
  · have h : ev (𝓝[>] x) (ind S) = 0 := by
      apply ev_of
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.isOpen_compl.mem_nhds hx)] with t ht
      exact out_ind ht
    simp [h, out_ind hx]

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Fn (n : ℕ) := Vec n → ℝ

-- Eliminate coordinates by taking the right-end jump in each fibre.
theorem eulerLinear (n : ℕ) :
    ∃ E : Fn n →ₗ[ℝ] ℝ, ∀ C : Set (Vec n), IsCompact C → Convex ℝ C →
      C.Nonempty → E (ind C) = 1 := by
  induction n with
  | zero =>
    refine ⟨LinearMap.proj 0,fun C _ _ h => ?_⟩
    obtain ⟨p,hp⟩ := h
    change ind C 0 = 1
    rw [Subsingleton.elim (0 : Vec 0) p]
    exact in_ind hp
  | succ n ih =>
    obtain ⟨E,hE⟩ := ih
    let T : Vec (n+1) →ₗ[ℝ] Vec n := {
      toFun := fun x i => x i.succ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    let H : Vec (n+1) →ₗ[ℝ] ℝ := LinearMap.proj 0
    let A := atom (fun _ => 1)
    let put (t : ℝ) (y : Vec n) : Vec (n+1) := Fin.cons t y
    let J : Fn (n+1) →ₗ[ℝ] Fn n := {
      toFun := fun f y => A (fun t => f (put t y))
      map_add' := by
        intro f g
        funext y
        exact map_add A (fun t => f (put t y)) (fun t => g (put t y))
      map_smul' := by
        intro c f
        funext y
        exact map_smul A c (fun t => f (put t y)) }
    refine ⟨E.comp J,fun C hc hv hn => ?_⟩
    have hT := T.continuous_of_finiteDimensional
    have hJ : J (ind C) = ind (T '' C) := by
      funext y
      let S := C ∩ T ⁻¹' ({y} : Set (Vec n))
      have hS : IsCompact S := hc.inter_right (isClosed_singleton.preimage hT)
      have hV : Convex ℝ S := hv.inter ((convex_singleton y).linear_preimage T)
      have hj : (fun t => ind C (put t y)) = ind (H '' S) := by
        funext t
        have he : t ∈ H '' S ↔ put t y ∈ C := by
          constructor
          · rintro ⟨z,⟨hz,hzy⟩,hzt⟩
            change T z = y at hzy
            rw [← hzy,← hzt]
            change Fin.cons (z 0) (Fin.tail z) ∈ C
            rwa [Fin.cons_self_tail]
          · intro h
            refine ⟨put t y,⟨h,?_⟩,?_⟩
            · change Fin.tail (Fin.cons t y : Vec (n+1)) = y
              exact Fin.tail_cons (n:=n) (α:=fun _ => ℝ) t y
            · exact Fin.cons_zero (n:=n) (α:=fun _ => ℝ) t y
        by_cases h : put t y ∈ C
        · rw [in_ind h,in_ind (he.mpr h)]
        · rw [out_ind h,out_ind (mt he.mp h)]
      change A (fun t => ind C (put t y)) = _
      by_cases hy : y ∈ T '' C
      · rw [in_ind hy,hj]
        obtain ⟨x,hx,hxy⟩ := hy
        have hne : (H '' S).Nonempty := ⟨H x,x,⟨hx,hxy⟩,rfl⟩
        have hcompact := hS.image H.continuous_of_finiteDimensional
        obtain ⟨b,hb⟩ := hcompact.exists_isGreatest hne
        exact atom_of_greatest _ hcompact.isClosed (hV.linear_image H) hb
      · rw [out_ind hy]
        have hz : (fun t => ind C (put t y)) = 0 := by
          funext t
          apply out_ind
          exact fun h => hy ⟨put t y,h,Fin.tail_cons (n:=n) (α:=fun _ => ℝ) t y⟩
        rw [hz,map_zero]
    rw [LinearMap.comp_apply,hJ]
    exact hE _ (hc.image hT) (hv.linear_image T) (hn.image T)

def euler (n : ℕ) := (eulerLinear n).choose

theorem euler_of {n : ℕ} {C : Set (Vec n)} (hc : IsCompact C) (hv : Convex ℝ C)
    (hn : C.Nonempty) : euler n (ind C) = 1 :=
  (eulerLinear n).choose_spec _ hc hv hn

theorem ind_empty {α : Type} : ind (∅ : Set α) = 0 := by
  funext x
  exact out_ind (Set.notMem_empty x)

def form (x : Vec n) : Vec n →ₗ[ℝ] ℝ where
  toFun y := x ⬝ᵥ y
  map_add' := dotProduct_add x
  map_smul' c y := dotProduct_smul c x y

def above (x : Vec n) (t : ℝ) := {y : Vec n | t ≤ x ⬝ᵥ y}

def sweep (n : ℕ) : Fn n →ₗ[ℝ] (Vec n → ℝ → ℝ) where
  toFun f x t := euler n (fun y => f y * ind (above x t) y)
  map_add' f g := by
    funext x t
    simp only [Pi.add_apply,add_mul]
    exact map_add (euler n) (fun y => f y * ind (above x t) y) (fun y => g y * ind (above x t) y)
  map_smul' c f := by
    funext x t
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]
    exact map_smul (euler n) c (fun y => f y * ind (above x t) y)

-- A linear map on indicator functions recovering support by the jump of a half-space sweep.
def support (n : ℕ) : Fn n →ₗ[ℝ] Fn n where
  toFun f x := atom id (sweep n f x)
  map_add' f g := by funext x; simp only [map_add,Pi.add_apply]
  map_smul' c f := by funext x; simp only [map_smul,Pi.smul_apply,RingHom.id_apply]

theorem ind_inter {α : Type} (S T : Set α) :
    (fun y => ind S y * ind T y) = ind (S ∩ T) := by
  classical
  funext y
  simp only [ind,Set.mem_inter_iff]
  split_ifs <;> simp_all

theorem support_of_peak {S : Set (Vec n)} (hc : IsCompact S) (hv : Convex ℝ S)
    (x : Vec n) (z : ℝ) (hz : ∀ y ∈ S, x ⬝ᵥ y ≤ z) (he : ∃ y ∈ S, x ⬝ᵥ y = z) :
    support n (ind S) x = z := by
  have h : sweep n (ind S) x = ind (Set.Iic z) := by
    funext t
    change euler n (fun y => ind S y * ind (above x t) y) = _
    rw [ind_inter]
    by_cases ht : t ≤ z
    · obtain ⟨y,hy,hyz⟩ := he
      have hs : IsClosed (above x t) :=
        isClosed_le continuous_const (form x).continuous_of_finiteDimensional
      have hf : Convex ℝ (above x t) := convex_halfSpace_ge (form x).isLinear t
      rw [in_ind (show t ∈ Set.Iic z from ht)]
      exact euler_of (hc.inter_right hs) (hv.inter hf) ⟨y,hy,ht.trans hyz.ge⟩
    · have hs : S ∩ above x t = ∅ := Set.eq_empty_of_forall_notMem fun y hy =>
        ht (le_trans hy.2 (hz y hy.1))
      rw [hs,ind_empty,map_zero,out_ind (show t ∉ Set.Iic z from ht)]
  change atom id (sweep n (ind S) x) = z
  rw [h,atom_of_greatest id isClosed_Iic (convex_Iic z) isGreatest_Iic]
  rfl

theorem support_peak {S : Set (Vec n)} (hc : IsCompact S) (hv : Convex ℝ S)
    (hn : S.Nonempty) (x : Vec n) :
    (∀ y ∈ S, x ⬝ᵥ y ≤ support n (ind S) x) ∧ (∃ y ∈ S, x ⬝ᵥ y = support n (ind S) x) := by
  obtain ⟨p,hp,hm⟩ := hc.exists_isMaxOn hn (form x).continuous_of_finiteDimensional.continuousOn
  have h : ∀ y ∈ S, x ⬝ᵥ y ≤ x ⬝ᵥ p := isMaxOn_iff.mp hm
  rw [support_of_peak hc hv x _ h ⟨p,hp,rfl⟩]
  exact ⟨h,p,hp,rfl⟩

def pos (f : Fn n) : Fn n := fun x => max 0 (f x)

def layer (n : ℕ) : Submodule ℝ (Fn n) :=
  Submodule.span ℝ (Set.range fun a : Vec n => pos (form a))

def net (n : ℕ) : Submodule ℝ (Fn n) :=
  Submodule.span ℝ (Set.range fun a : layer n => pos a.val)

theorem pos_form (a : Vec n) : pos (form a) ∈ layer n :=
  Submodule.subset_span (Set.mem_range_self a)

theorem pos_in_net {f : Fn n} (hf : f ∈ layer n) : pos f ∈ net n :=
  Submodule.subset_span ⟨⟨f,hf⟩,rfl⟩

theorem unrectify (f : Fn n) : pos f - pos (-f) = f := by
  funext x
  simp only [Pi.sub_apply,pos,Pi.neg_apply]
  rcases le_total 0 (f x) with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),sub_zero]
  · rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h),zero_sub,neg_neg]

theorem linear_first (a : Vec n) : ⇑(form a) ∈ layer n := by
  have h : -(⇑(form a)) = ⇑(form (-a)) := by
    funext x
    exact (neg_dotProduct a x).symm
  have h' := (layer n).sub_mem (pos_form a) (pos_form (-a))
  rw [← h,unrectify] at h'
  exact h'

theorem layer_net : layer n ≤ net n := by
  intro f hf
  have h := (net n).sub_mem (pos_in_net hf) (pos_in_net ((layer n).neg_mem hf))
  rwa [unrectify] at h

theorem coord_first (i : Fin n) : (fun x : Vec n => x i) ∈ layer n := by
  convert linear_first (Pi.single i 1 : Vec n) using 1
  funext x
  change _ = Pi.single i (1 : ℝ) ⬝ᵥ x
  simp [dotProduct,Pi.single_apply]

-- Directional evaluation, linear even when applied to auxiliary functions.
def face (u : Vec n) : Fn n →ₗ[ℝ] Fn n where
  toFun f x := ev atTop (fun t => f (x + t • u) - f (t • u))
  map_add' f g := by
    funext x
    simp only [Pi.add_apply,add_sub_add_comm]
    exact map_add (ev atTop) (fun t => f (x + t • u) - f (t • u))
      (fun t => g (x + t • u) - g (t • u))
  map_smul' c f := by
    funext x
    simp only [Pi.smul_apply,← smul_sub]
    exact map_smul (ev atTop) c (fun t => f (x + t • u) - f (t • u))

def tailLinear (u : Vec n) (f g : Fn n) :=
  ∀ x, ∀ᶠ t : ℝ in atTop, f (x + t • u) = t * f u + g x

theorem pos_tail {u : Vec n} {f g : Fn n} (h : tailLinear u f g) :
    (0 < f u ∧ tailLinear u (pos f) g) ∨
    (f u < 0 ∧ tailLinear u (pos f) 0) ∨
    (f u = 0 ∧ tailLinear u (pos f) (pos g)) := by
  rcases lt_trichotomy 0 (f u) with hp|hz|hn
  · refine .inl ⟨hp, fun x => ?_⟩
    filter_upwards [h x,eventually_ge_atTop (-(g x) / f u)] with t ht ht'
    have hh := (div_le_iff₀ hp).mp ht'
    simp only [pos,ht,max_eq_right hp.le,max_eq_right (show 0 ≤ t * f u + g x by linarith)]
  · refine .inr (.inr ⟨hz.symm,fun x => ?_⟩)
    filter_upwards [h x] with t ht
    simp [pos,ht,← hz]
  · refine .inr (.inl ⟨hn,fun x => ?_⟩)
    filter_upwards [h x,eventually_ge_atTop (-(g x) / f u)] with t ht ht'
    have hh := (div_le_iff_of_neg hn).mp ht'
    simp [pos,ht,max_eq_left hn.le,max_eq_left (show t * f u + g x ≤ 0 by linarith)]

theorem linear_tail (u a : Vec n) : tailLinear u (form a) (form a) := by
  intro x
  exact Eventually.of_forall fun t => by rw [map_add,map_smul,smul_eq_mul,add_comm]

theorem tail_first (u : Vec n) {f : Fn n} (hf : f ∈ layer n) :
    ∃ g ∈ layer n, tailLinear u f g := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨a,rfl⟩ := h
    rcases pos_tail (linear_tail u a) with h|h|h
    · exact ⟨_,linear_first a,h.2⟩
    · exact ⟨_,(layer n).zero_mem,h.2⟩
    · exact ⟨_,pos_form a,h.2⟩
  | zero =>
    exact ⟨0,(layer n).zero_mem,fun x => Eventually.of_forall fun t => by simp⟩
  | add f g _ _ h k =>
    obtain ⟨r,hr,hr'⟩ := h
    obtain ⟨s,hs,hs'⟩ := k
    refine ⟨_,(layer n).add_mem hr hs,fun x => ?_⟩
    filter_upwards [hr' x,hs' x] with t ht ht'
    simp only [Pi.add_apply,ht,ht']
    ring
  | smul c f _ h =>
    obtain ⟨r,hr,hr'⟩ := h
    refine ⟨_,(layer n).smul_mem c hr,fun x => ?_⟩
    filter_upwards [hr' x] with t ht
    simp only [Pi.smul_apply,smul_eq_mul,ht]
    ring

theorem first_zero {f : Fn n} (hf : f ∈ layer n) : f 0 = 0 := by
  induction hf using Submodule.span_induction with
  | mem _ h => obtain ⟨a,rfl⟩ := h; simp [pos]
  | zero => rfl
  | add _ _ _ _ h k => simp [h,k]
  | smul _ _ _ h => simp [h]

theorem face_eq {f g : Fn n} {u : Vec n} (h : tailLinear u f g) (hz : g 0 = 0) :
    face u f = g := by
  funext x
  apply ev_of
  filter_upwards [h x,h 0] with t ht ht'
  rw [zero_add,hz,add_zero] at ht'
  rw [ht,ht',add_sub_cancel_left]

theorem face_net (u : Vec n) {f : Fn n} (hf : f ∈ net n) : face u f ∈ net n := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,rfl⟩ := h
    obtain ⟨g,hg,hl⟩ := tail_first u a.property
    rcases pos_tail hl with h|h|h
    · rw [face_eq h.2 (first_zero hg)]
      exact layer_net hg
    · rw [face_eq h.2 rfl]
      exact (net n).zero_mem
    · rw [face_eq h.2 (by simp [pos,first_zero hg])]
      exact pos_in_net hg
  | zero => rw [map_zero]; exact (net n).zero_mem
  | add _ _ _ _ h k => rw [map_add]; exact (net n).add_mem h k
  | smul c _ _ h => rw [map_smul]; exact (net n).smul_mem c h

def flat (v : Vec n) (f : Fn n) := ∀ x (t : ℝ), f (x + t • v) = f x + f (t • v)

theorem flat_fixed {v : Vec n} {f : Fn n} (h : flat v f) : face v f = f := by
  funext x
  exact ev_of (Eventually.of_forall fun t => by rw [h x t,add_sub_cancel_right])

theorem flat_preserve (u : Vec n) {v : Vec n} {f : Fn n} (h : flat v f) :
    flat v (face u f) := by
  intro x t
  change ev atTop _ = ev atTop _ + ev atTop _
  rw [← map_add]
  congr 1
  funext s
  simp only [Pi.add_apply]
  rw [add_right_comm x (t • v),add_comm (t • v) (s • u),h _ _,h _ _]
  ring

theorem flat_support {v : Vec n} {c : ℝ} {S : Set (Vec n)} (hc : IsCompact S)
    (hv : Convex ℝ S) (hs : ∀ y ∈ S, v ⬝ᵥ y = c) : flat v (support n (ind S)) := by
  rcases S.eq_empty_or_nonempty with h|h
  · subst S
    simp [flat,ind_empty]
  have shift (x : Vec n) (t : ℝ) :
      support n (ind S) (x + t • v) = support n (ind S) x + t * c := by
    obtain ⟨hub,p,hp,hp'⟩ := support_peak hc hv h x
    apply support_of_peak hc hv
    · intro y hy
      rw [add_dotProduct,smul_dotProduct,hs y hy,smul_eq_mul]
      exact add_le_add_left (hub y hy) _
    · exact ⟨p,hp,by rw [add_dotProduct,smul_dotProduct,hs p hp,smul_eq_mul,hp']⟩
  have h0 : support n (ind S) 0 = 0 := by
    obtain ⟨y,hy⟩ := h
    exact support_of_peak hc hv 0 0 (by simp) ⟨y,hy,by simp⟩
  intro x t
  have hh := shift 0 t
  rw [zero_add,h0,zero_add] at hh
  rw [shift,hh]

def mx (A : Finset (Fin n)) (h : A.Nonempty) : Fn n := fun x => A.sup' h x

def splits (A : Finset (Fin n)) (u : Vec n) := ∃ i ∈ A, ∃ j ∈ A, u i ≠ u j

theorem face_max {A : Finset (Fin n)} (h : A.Nonempty)
    (ih : ∀ B, B ⊂ A → ∀ hb : B.Nonempty, mx B hb ∈ net n)
    {u : Vec n} (hu : splits A u) : face u (mx A h) ∈ net n := by
  let m := mx A h u
  let B := A.filter fun i => u i = m
  have hb : B.Nonempty := by
    obtain ⟨i,hi,hi'⟩ := exists_mem_eq_sup' h u
    exact ⟨i,mem_filter.mpr ⟨hi,hi'.symm⟩⟩
  have hss : B ⊂ A := by
    refine ⟨filter_subset _ _,fun ha => ?_⟩
    obtain ⟨i,hi,j,hj,hne⟩ := hu
    exact hne ((mem_filter.mp (ha hi)).2.trans (mem_filter.mp (ha hj)).2.symm)
  suffices face u (mx A h) = mx B hb by rw [this]; exact ih B hss hb
  have hz : mx B hb 0 = 0 := by
    obtain ⟨_,_,hz⟩ := exists_mem_eq_sup' hb (0 : Vec n)
    exact hz
  apply face_eq _ hz
  intro x
  have bound : ∀ᶠ t : ℝ in atTop, ∀ i ∈ A, x i + t * u i ≤ t * m + mx B hb x := by
    rw [Finset.eventually_all]
    intro i hi
    rcases (show u i ≤ m from le_sup' u hi).eq_or_lt with he|hl
    · have hi' : i ∈ B := mem_filter.mpr ⟨hi,he⟩
      exact Eventually.of_forall fun t => by
        rw [he,add_comm]
        exact add_le_add_right (le_sup' x hi') _
    · filter_upwards [eventually_ge_atTop ((x i - mx B hb x) / (m - u i))] with t ht
      have hm := (div_le_iff₀ (sub_pos.mpr hl)).mp ht
      linarith
  filter_upwards [bound] with t ht
  apply le_antisymm
  · exact Finset.sup'_le h _ ht
  · obtain ⟨i,hi,hi'⟩ := exists_mem_eq_sup' hb x
    obtain ⟨hia,hei⟩ := mem_filter.mp hi
    have le := le_sup' (x + t • u) hia
    change x i + t * u i ≤ mx A h (x + t • u) at le
    change t * m + B.sup' hb x ≤ _
    rwa [hi',add_comm,← hei]

-- Kill all prescribed lower-dimensional terms while retaining the value on the target.
def detects {n : ℕ} (g : Fn n) (D : Finset (Vec n)) (L : Fn n →ₗ[ℝ] ℝ) :=
  L g ≠ 0 ∧ (∀ f ∈ net n, L f = 0) ∧ ∀ u ∈ D, ∀ f, flat u f → L f = 0

theorem separate_max {A : Finset (Fin n)} (h : A.Nonempty)
    (ih : ∀ B, B ⊂ A → ∀ hb : B.Nonempty, mx B hb ∈ net n)
    (bad : mx A h ∉ net n) (D : Finset (Vec n)) (hd : ∀ u ∈ D, splits A u) :
    ∃ L, detects (mx A h) D L := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    obtain ⟨L,hg,hl⟩ := Submodule.exists_le_ker_of_notMem bad
    exact ⟨L,hg,fun _ hf => hl hf,by simp⟩
  | @insert u D _ step =>
    obtain ⟨L,hg,hl,hr⟩ := step fun _ h => hd _ (mem_insert_of_mem h)
    refine ⟨L - L.comp (face u),?_,?_,?_⟩
    · simp only [LinearMap.sub_apply,LinearMap.comp_apply,
        hl _ (face_max h ih (hd u (mem_insert_self _ _))),sub_zero,hg,ne_eq,not_false_eq_true]
    · intro f hf
      rw [LinearMap.sub_apply,LinearMap.comp_apply,hl f hf,hl _ (face_net u hf),sub_zero]
    · intro v hv f hf
      rw [LinearMap.sub_apply,LinearMap.comp_apply]
      rcases mem_insert.mp hv with rfl | hv
      · rw [flat_fixed hf,sub_self]
      · rw [hr _ hv f hf,hr _ hv _ (flat_preserve _ hf),sub_zero]

def pieces (n : ℕ) : Submodule ℝ (Fn n) :=
  Submodule.span ℝ {f | ∃ S : Set (Vec n), IsCompact S ∧ Convex ℝ S ∧ f = ind S}

theorem piece_of {S : Set (Vec n)} (hc : IsCompact S) (hv : Convex ℝ S) :
    ind S ∈ pieces n := Submodule.subset_span ⟨S,hc,hv,rfl⟩

def cut (H : Set (Vec n)) : Fn n →ₗ[ℝ] Fn n where
  toFun f := fun y => f y * ind H y
  map_add' f g := by funext y; simp [add_mul]
  map_smul' c f := by funext y; simp [mul_assoc]

def wall (p : Vec n × ℝ) := {y : Vec n | p.1 ⬝ᵥ y = p.2}

theorem slice_piece (p : Vec n × ℝ) {f : Fn n} (hf : f ∈ pieces n) :
    cut (wall p) f ∈ pieces n ∧ flat p.1 (support n (cut (wall p) f)) := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨S,hc,hv,rfl⟩ := h
    have hc' : IsClosed (wall p) := isClosed_eq (form p.1).continuous_of_finiteDimensional continuous_const
    have hv' : Convex ℝ (wall p) := (convex_singleton p.2).linear_preimage (form p.1)
    rw [show cut (wall p) (ind S) = ind (S ∩ wall p) from ind_inter _ _]
    exact ⟨piece_of (hc.inter_right hc') (hv.inter hv'),
      flat_support (c := p.2) (hc.inter_right hc') (hv.inter hv') fun _ h => h.2⟩
  | zero =>
    rw [map_zero,map_zero]
    exact ⟨(pieces n).zero_mem,by simp [flat]⟩
  | add f g _ _ h k =>
    rw [map_add,map_add]
    refine ⟨(pieces n).add_mem h.1 k.1,fun x t => ?_⟩
    simp only [Pi.add_apply,h.2 x t,k.2 x t]
    ring
  | smul c f _ h =>
    rw [map_smul,map_smul]
    exact ⟨(pieces n).smul_mem _ h.1,fun x t => by simp [h.2 x t,mul_add]⟩

theorem away_zero (L : Fn n →ₗ[ℝ] ℝ) (D : Finset (Vec n × ℝ))
    (hd : ∀ p ∈ D, ∀ f, flat p.1 f → L f = 0)
    {f : Fn n} (hf : f ∈ pieces n) (hz : ∀ y, (∀ p ∈ D, y ∉ wall p) → f y = 0) :
    L (support n f) = 0 := by
  classical
  induction D using Finset.induction_on generalizing f with
  | empty =>
    have he : f = 0 := funext fun y => hz y (by simp)
    rw [he,map_zero,map_zero]
  | @insert p D _ ih =>
    obtain ⟨hc,hs⟩ := slice_piece p hf
    have hr : L (support n (f - cut (wall p) f)) = 0 := by
      apply ih (fun _ h => hd _ (mem_insert_of_mem h)) ((pieces n).sub_mem hf hc)
      intro y hy
      change f y - f y * ind (wall p) y = 0
      by_cases h : y ∈ wall p
      · rw [in_ind h,mul_one,sub_self]
      · rw [hz y (by intro q hq; rcases mem_insert.mp hq with rfl | hq; exact h; exact hy _ hq),zero_mul,sub_zero]
    rwa [map_sub,map_sub,hd p (mem_insert_self _ _) _ hs,sub_zero] at hr

abbrev Indices (n : ℕ) := Finset (Fin n)

def mask (B : Indices n) : Vec n := fun i => if i ∈ B then 1 else 0

theorem mask_sum (B : Indices n) (y : Vec n) :
    mask B ⬝ᵥ y = ∑ i ∈ B, y i := by
  simp [dotProduct,mask,ite_mul,sum_ite_mem]

def walls (A : Indices n) : Finset (Vec n × ℝ) := by
  classical
  let R := A.powerset.image mask
  exact (((R ×ˢ R).image fun p => (p.1 - p.2, (0 : ℝ))).filter fun p => splits A p.1)

theorem walls_split (A : Indices n) (p : Vec n × ℝ) (hp : p ∈ walls A) :
    splits A p.1 := by
  classical
  exact (mem_filter.mp hp).2

def regular (A : Indices n) (y : Vec n) :=
  (∀ B : Indices n, B ⊂ A → B.Nonempty → (∑ i ∈ B, y i) ≠ 0) ∧
  (∀ i ∈ A, ∀ j ∈ A, i ≠ j → y i ≠ y j)

theorem regular_away (A : Indices n) (y : Vec n) (hy : ∀ p ∈ walls A, y ∉ wall p) :
    regular A y := by
  classical
  have h (B C : Indices n) (hb : B ⊆ A) (hc : C ⊆ A) (hs : splits A (mask B - mask C)) :
      (∑ i ∈ B, y i) ≠ ∑ i ∈ C, y i := by
    have hmem : (mask B - mask C, (0 : ℝ)) ∈ walls A := by
      apply mem_filter.mpr
      exact ⟨mem_image.mpr ⟨(mask B,mask C),mem_product.mpr
        ⟨mem_image_of_mem mask (mem_powerset.mpr hb),mem_image_of_mem mask (mem_powerset.mpr hc)⟩,rfl⟩,hs⟩
    intro he
    apply hy _ hmem
    change (mask B - mask C) ⬝ᵥ y = 0
    rw [sub_dotProduct,mask_sum,mask_sum,he,sub_self]
  constructor
  · intro B hb hn
    obtain ⟨i,hi⟩ := hn
    obtain ⟨j,hj,hj'⟩ := exists_of_ssubset hb
    have hh := h B ∅ hb.1 (empty_subset _) ⟨i,hb.1 hi,j,hj,by simp [mask,hi,hj']⟩
    simpa using hh
  · intro i hi j hj he
    have hh := h {i} {j} (singleton_subset_iff.mpr hi) (singleton_subset_iff.mpr hj)
      ⟨i,hi,j,hj,by norm_num [mask,he,Ne.symm he]⟩
    simpa using hh

def plane (A : Indices n) : Set (Vec n) :=
  {y | ∑ i ∈ A, y i = 0 ∧ ∀ i ∉ A, y i = 0}

def sector (A B : Indices n) : Set (Vec n) :=
  {y | y ∈ plane A ∧ (∀ i ∈ B, 0 ≤ y i) ∧ ∀ i ∈ A \ B, -1 ≤ y i ∧ y i ≤ 0}

theorem cap_bound {A B : Indices n} {y : Vec n} (h : y ∈ sector A B) {i : Fin n} (hi : i ∈ A) :
    y i ≤ A.card := by
  have hle : ∀ j ∈ A, 0 ≤ y j + 1 := by
    intro j hj
    by_cases hb : j ∈ B
    · linarith [h.2.1 j hb]
    · linarith [(h.2.2 j (mem_sdiff.mpr ⟨hj,hb⟩)).1]
  have hs := single_le_sum hle hi
  rw [sum_add_distrib,h.1.1,sum_const,nsmul_eq_mul] at hs
  linarith

theorem sector_nice {A B : Indices n} (hb : B ⊆ A) :
    IsCompact (sector A B) ∧ Convex ℝ (sector A B) := by
  let L : Vec n := fun i => if i ∈ A \ B then -1 else 0
  let U : Vec n := fun i => if i ∈ B then (A.card : ℝ) else 0
  have he : sector A B = Set.Icc L U ∩ (form (mask A)) ⁻¹' {0} := by
    ext y
    change _ ↔ (L ≤ y ∧ y ≤ U) ∧ mask A ⬝ᵥ y = 0
    rw [mask_sum]
    constructor
    · intro h
      refine ⟨⟨fun i => ?_,fun i => ?_⟩,h.1.1⟩
      · by_cases hi : i ∈ A
        · by_cases hi' : i ∈ B
          · simpa [L,hi'] using h.2.1 i hi'
          · simpa [L,hi,hi'] using (h.2.2 i (mem_sdiff.mpr ⟨hi,hi'⟩)).1
        · simp [L,hi,h.1.2 i hi]
      · by_cases hi' : i ∈ B
        · simpa [U,hi'] using cap_bound h (hb hi')
        · by_cases hi : i ∈ A
          · simpa [U,hi'] using (h.2.2 i (mem_sdiff.mpr ⟨hi,hi'⟩)).2
          · simp [U,hi',h.1.2 i hi]
    · rintro ⟨⟨hl,hu⟩,he⟩
      refine ⟨⟨he,fun i hi => ?_⟩,fun i hi => ?_,fun i hi => ?_⟩
      · have hi' : i ∉ B := fun hi' => hi (hb hi')
        exact le_antisymm (by simpa [U,hi'] using hu i) (by simpa [L,hi] using hl i)
      · simpa [L,hi] using hl i
      · obtain ⟨ha,hb'⟩ := mem_sdiff.mp hi
        exact ⟨by simpa [L,ha,hb'] using hl i,by simpa [U,hb'] using hu i⟩
  rw [he]
  exact ⟨isCompact_Icc.inter_right (isClosed_singleton.preimage
    (form (mask A)).continuous_of_finiteDimensional),
    (convex_Icc L U).inter ((convex_singleton _).linear_preimage _)⟩

theorem plane_dot {A : Indices n} {y : Vec n} (hy : y ∈ plane A)
    (x : Vec n) : x ⬝ᵥ y = ∑ i ∈ A, x i * y i := by
  exact (sum_subset (subset_univ A) (fun i _ hi => by rw [hy.2 i hi,mul_zero])).symm

theorem centered_dot {A B : Indices n} (hb : B ⊆ A) {y : Vec n} (hy : y ∈ plane A)
    (x : Vec n) (c : ℝ) :
    x ⬝ᵥ y = (∑ i ∈ A \ B, (x i - c) * y i) + ∑ i ∈ B, (x i - c) * y i := by
  rw [sum_sdiff hb,plane_dot hy]
  simp only [sub_mul,sum_sub_distrib,← mul_sum,hy.1,mul_zero,sub_zero]

theorem cell_below {a b : ℝ} (h : -1 ≤ b) (h' : b ≤ 0) :
    a * b ≤ max 0 (-a) := by
  rcases le_total 0 a with ha|ha
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos ha h') (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    simpa using mul_le_mul_of_nonpos_left h ha

theorem sector_formula {A B : Indices n} (hb : B ⊆ A) (hn : B.Nonempty) :
    support n (ind (sector A B)) =
      ∑ j ∈ A \ B, (mx (insert j B) (insert_nonempty _ _) - (fun x : Vec n => x j)) := by
  funext x
  let m := mx B hn x
  suffices support n (ind (sector A B)) x = ∑ j ∈ A \ B, max 0 (m - x j) by
    rw [this,Finset.sum_apply]
    refine sum_congr rfl fun j _ => ?_
    simp only [Pi.sub_apply,mx,sup'_insert hn,m]
    rw [← max_sub_sub_right,sub_self]
  obtain ⟨hc,hv⟩ := sector_nice hb
  apply support_of_peak hc hv
  · intro y hy
    rw [centered_dot hb hy.1 x m]
    apply add_le_of_le_of_nonpos
    · refine sum_le_sum fun j hj => ?_
      obtain ⟨h,h'⟩ := hy.2.2 j hj
      simpa only [neg_sub] using cell_below (a := x j - m) h h'
    · exact sum_nonpos fun i hi => mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (le_sup' x hi)) (hy.2.1 i hi)
  · obtain ⟨p,hp,hp'⟩ := exists_mem_eq_sup' hn x
    let d : Vec n := fun i => if x i ≤ m then 1 else 0
    let s : ℝ := ∑ j ∈ A \ B, d j
    have hd (i) : 0 ≤ d i ∧ d i ≤ 1 := by unfold d; split <;> norm_num
    have hs : 0 ≤ s := sum_nonneg fun j _ => (hd j).1
    let y : Vec n := fun i => if i = p then s else if i ∈ A \ B then -d i else 0
    have hr (i) (hi : i ∈ A \ B) : y i = -d i := by
      have he : i ≠ p := by rintro rfl; exact (mem_sdiff.mp hi).2 hp
      simp only [y,he,hi,ite_true,ite_false]
    have ht (i) (hi : i ∈ B) : y i = if i = p then s else 0 := by simp [y,hi]
    have hplane : y ∈ plane A := by
      constructor
      · rw [← sum_sdiff hb,sum_congr rfl hr,sum_congr rfl ht,sum_neg_distrib,sum_ite_eq']
        simp [hp,s]
      · intro i hi
        have hne : i ≠ p := by rintro rfl; exact hi (hb hp)
        simp [y,hne,hi]
    refine ⟨y,⟨hplane,fun i hi => ?_,fun i hi => ?_⟩,?_⟩
    · rw [ht i hi]
      split <;> simp [hs]
    · rw [hr i hi]
      exact ⟨neg_le_neg (hd i).2,neg_nonpos.mpr (hd i).1⟩
    · rw [centered_dot hb hplane x m]
      have hz : ∑ i ∈ B, (x i - m) * y i = 0 := by
        refine sum_eq_zero fun i hi => ?_
        rw [ht i hi]
        by_cases he : i = p
        · subst i
          rw [show x p = m from hp'.symm,sub_self,zero_mul]
        · simp [he]
      rw [hz,add_zero]
      refine sum_congr rfl fun i hi => ?_
      rw [hr i hi]
      by_cases he : x i ≤ m
      · simp [d,he]
      · simp [d,he,max_eq_left (sub_nonpos.mpr (le_of_not_ge he))]

def weight (p q : ℕ) : ℝ :=
  (-1 : ℝ) ^ (p - 1) * (p.factorial : ℝ) * (q.factorial : ℝ)

def choices (A : Indices n) := A.powerset.filter Finset.Nonempty

theorem choice_iff {A B : Indices n} :
    B ∈ choices A ↔ B ⊆ A ∧ B.Nonempty := by simp [choices]

def signSum (A : Indices n) : Fn n :=
  ∑ B ∈ choices A, weight B.card ((A \ B).card - 1) • ind (sector A B)

theorem sign_piece (A : Indices n) : signSum A ∈ pieces n := by
  apply Submodule.sum_mem
  intro B hb
  obtain ⟨hc,hv⟩ := sector_nice (choice_iff.mp hb).1
  exact (pieces n).smul_mem _ (piece_of hc hv)

theorem sign_nonzero {A : Indices n} (ha : A.Nonempty) (hsize : 2 ≤ A.card)
    (ih : ∀ B, B ⊂ A → ∀ hb : B.Nonempty, mx B hb ∈ net n)
    (L : Fn n →ₗ[ℝ] ℝ) (hl : ∀ f ∈ net n, L f = 0) (hg : L (mx A ha) ≠ 0) :
    L (support n (signSum A)) ≠ 0 := by
  let c := weight (A.card - 1) 0 * L (mx A ha)
  let Q := (choices A).filter fun B => (A \ B).card = 1
  have hc : c ≠ 0 := by
    apply mul_ne_zero _ hg
    unfold weight
    have hff : ((A.card - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    simp [hff]
  have hq : Q.Nonempty := by
    obtain ⟨a,h⟩ := ha
    refine ⟨A.erase a,mem_filter.mpr ⟨choice_iff.mpr ⟨erase_subset _ _,?_⟩,?_⟩⟩
    · rw [← card_pos,card_erase_of_mem h]; omega
    · rw [sdiff_erase_self h,card_singleton]
  suffices L (support n (signSum A)) = ∑ _B ∈ Q, c by
    rw [this,sum_const,nsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast (card_pos.mpr hq).ne') hc
  unfold signSum Q
  rw [map_sum,map_sum,sum_filter]
  refine sum_congr rfl fun B hb => ?_
  obtain ⟨hs,hn⟩ := choice_iff.mp hb
  rw [map_smul,map_smul,smul_eq_mul,sector_formula hs hn,map_sum]
  by_cases he : (A \ B).card = 1
  · rw [ite_eq_left he]
    obtain ⟨i,hi⟩ := card_eq_one.mp he
    have hin : i ∈ A \ B := by simp [hi]
    have hie := mem_sdiff.mp hin
    have ins : insert i B = A := by
      apply Subset.antisymm (insert_subset hie.1 hs)
      intro j hj
      by_cases h : j ∈ B
      · exact mem_insert_of_mem h
      · exact mem_insert.mpr (.inl (mem_singleton.mp (hi ▸ mem_sdiff.mpr ⟨hj,h⟩)))
    have hcard : B.card = A.card - 1 := by have := card_sdiff_add_card_eq_card hs; omega
    rw [hi,sum_singleton,map_sub,hl _ (layer_net (coord_first i)),sub_zero]
    have hm : mx (insert i B) (insert_nonempty _ _) = mx A ha := by
      subst A
      rfl
    rw [hm,hcard,card_singleton]
  · rw [ite_eq_right he]
    suffices (∑ j ∈ A \ B,
        L (mx (insert j B) (insert_nonempty _ _) - fun x : Vec n => x j)) = 0 by rw [this,mul_zero]
    refine sum_eq_zero fun j hj => ?_
    obtain ⟨hj',hj''⟩ := mem_sdiff.mp hj
    have lt : insert j B ⊂ A := by
      refine ⟨insert_subset hj' hs,fun h => ?_⟩
      have ht := card_le_card h
      rw [card_insert_of_notMem hj''] at ht
      have ha' := card_sdiff_add_card_eq_card hs
      have hp := card_pos.mpr (show (A \ B).Nonempty from ⟨j,hj⟩)
      omega
    rw [map_sub,hl _ (ih _ lt _),hl _ (layer_net (coord_first j)),sub_zero]

-- The signed walk is evaluated on subsets, with no choice of an ordering.
def band (v i : Fin n) : Set (Vec n) := {y | y v ≤ y i ∧ y i ≤ 0}
def level (v : Fin n) (S : Indices n) : Set (Vec n) :=
  {y | 0 ≤ ∑ i ∈ S, y i ∧ ∑ i ∈ S, y i ≤ -y v}

def terms (v : Fin n) : ℕ → Indices n → Fn n
  | 0, _ => 1
  | k+1, S => ∑ i ∈ S, (ind (band v i) - ind (level v S)) * terms v k (S.erase i)

def walk (v : Fin n) (S : Indices n) := terms v S.card S

theorem walk_empty (v : Fin n) : walk v ∅ = 1 := by
  rw [walk,card_empty,terms]

theorem walk_step (v : Fin n) {S : Indices n} (hs : S.Nonempty) :
    walk v S = ∑ i ∈ S, (ind (band v i) - ind (level v S)) * walk v (S.erase i) := by
  have h : S.card - 1 + 1 = S.card := Nat.sub_add_cancel (card_pos.mpr hs)
  unfold walk
  conv => lhs; rw [← h,terms]
  exact sum_congr rfl fun i hi => by rw [card_erase_of_mem hi]

def ups (S : Indices n) (y : Vec n) := S.filter fun i => 0 < y i
def downs (S : Indices n) (y : Vec n) := S.filter fun i => y i < 0
def amp (S : Indices n) (y : Vec n) :=
  (-1 : ℝ) ^ (ups S y).card * ((ups S y).card.factorial : ℝ) * ((downs S y).card.factorial : ℝ)

theorem ups_erase (S : Indices n) (y : Vec n) (i : Fin n) :
    ups (S.erase i) y = (ups S y).erase i := by
  ext k
  simp only [ups,mem_filter,mem_erase,and_assoc]

theorem downs_erase (S : Indices n) (y : Vec n) (i : Fin n) :
    downs (S.erase i) y = (downs S y).erase i := by
  ext k
  simp only [downs,mem_filter,mem_erase,and_assoc]

theorem up_sum {S : Indices n} {y : Vec n} (h : 0 < ∑ i ∈ S, y i) :
    ∑ i ∈ ups S y, amp (S.erase i) y = weight (ups S y).card (downs S y).card := by
  let p := (ups S y).card
  let q := (downs S y).card
  have hp : 0 < p := by
    rw [show p = (ups S y).card from rfl,card_pos]
    by_contra he
    apply not_lt_of_ge (sum_nonpos (s := S) (f := y) fun i hi =>
      le_of_not_gt fun hh => he ⟨i,mem_filter.mpr ⟨hi,hh⟩⟩) h
  have hh : ∀ i ∈ ups S y, amp (S.erase i) y =
      (-1 : ℝ) ^ (p-1) * ((p-1).factorial : ℝ) * (q.factorial : ℝ) := by
    intro i hi
    have hn : i ∉ downs S y := fun hi' =>
      lt_asymm (mem_filter.mp hi).2 (mem_filter.mp hi').2
    rw [amp,ups_erase,downs_erase,card_erase_of_mem hi,erase_eq_of_notMem hn]
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul]
  change (p : ℝ) * _ = weight p q
  unfold weight
  rw [show p.factorial = p * (p-1).factorial by
    simpa [Nat.sub_add_cancel hp] using Nat.factorial_succ (p-1),Nat.cast_mul]
  ring

theorem neg_up_sum {S : Indices n} {y : Vec n} (h : 0 < ∑ i ∈ S, y i) :
    ∑ i ∈ ups S y, -(amp (S.erase i) y) = amp S y := by
  rw [sum_neg_distrib,up_sum h,weight,amp]
  have hp : 0 < (ups S y).card := by
    rw [card_pos]
    by_contra he
    exact (not_lt_of_ge (sum_nonpos (s := S) (f := y) fun i hi =>
      le_of_not_gt fun hh => he ⟨i,mem_filter.mpr ⟨hi,hh⟩⟩)) h
  rw [show (-1 : ℝ) ^ (ups S y).card = (-1 : ℝ) ^ ((ups S y).card-1) * (-1) by
    rw [← pow_succ,Nat.sub_add_cancel hp]]
  ring

theorem down_sum {S : Indices n} {y : Vec n} (h : ∑ i ∈ S, y i < 0) :
    ∑ i ∈ downs S y, amp (S.erase i) y = amp S y := by
  let q := (downs S y).card
  have hq : 0 < q := by
    change 0 < (downs S y).card
    rw [card_pos]
    by_contra he
    exact (not_lt_of_ge (sum_nonneg (s := S) (f := y) fun i hi =>
      le_of_not_gt fun hh => he ⟨i,mem_filter.mpr ⟨hi,hh⟩⟩)) h
  have hh : ∀ i ∈ downs S y, amp (S.erase i) y =
      (-1 : ℝ) ^ (ups S y).card * ((ups S y).card.factorial : ℝ) * ((q-1).factorial : ℝ) := by
    intro i hi
    have hn : i ∉ ups S y := fun hi' =>
      lt_asymm (mem_filter.mp hi).2 (mem_filter.mp hi').2
    rw [amp,ups_erase,downs_erase,card_erase_of_mem hi,erase_eq_of_notMem hn]
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,amp,← show q = (downs S y).card from rfl]
  rw [show q.factorial = q * (q-1).factorial by
    simpa [Nat.sub_add_cancel hq] using Nat.factorial_succ (q-1),Nat.cast_mul]
  ring

-- One local cancellation replaces the count of compatible interleavings.
theorem walk_scalar (z x s a : ℝ) (G : Prop) [Decidable G]
    (hz : z < 0) (hx : x ≠ 0) (hs : s ≠ 0) (ht : s ≠ -z) :
    ((if z ≤ x ∧ x ≤ 0 then (1 : ℝ) else 0) - (if 0 ≤ s ∧ s ≤ -z then 1 else 0)) *
      (if s - x < -z ∧ G then a else 0) =
    if s < -z ∧ z ≤ x ∧ G then
      (if 0 < s then (if 0 < x then -a else 0) else (if x < 0 then a else 0)) else 0 := by
  by_cases h : G
  · simp only [h,and_true]
    rcases lt_or_gt_of_ne ht with hs'|hs'
    · rcases lt_or_gt_of_ne hs with hn|hp
      · rw [ite_eq_right (show ¬(0 ≤ s ∧ s ≤ -z) from fun he => hn.not_ge he.1),
          ite_eq_right hn.not_gt,sub_zero]
        by_cases hx' : z ≤ x
        · have hlt : s - x < -z := by linarith
          simp [hs',hx',hlt,le_iff_lt_or_eq,hx]
        · simp [hx']
      · rw [ite_eq_left (show 0 ≤ s ∧ s ≤ -z from ⟨hp.le,hs'.le⟩),ite_eq_left hp]
        rcases lt_or_gt_of_ne hx with hlt|hgt
        · by_cases hh : z ≤ x
          · simp [hh,hlt.le,hlt.not_gt]
          · have hu : ¬ s - x < -z := by linarith
            simp [hu,hh]
        · have hu : s - x < -z := by linarith
          simp [hgt,hgt.not_ge,hs',hu,hz.le.trans hgt.le]
    · have hv : ¬ (0 ≤ s ∧ s ≤ -z) := fun h => hs'.not_ge h.2
      by_cases hle : x ≤ 0
      · have hu : ¬ s - x < -z := by linarith
        simp [hu,hs'.not_gt]
      · simp [hv,hle,hs'.not_gt]
  · simp [h]

theorem away_coord {A : Indices n} {y : Vec n} (hy : regular A y) (ha : 2 ≤ A.card)
    {i : Fin n} (hi : i ∈ A) : y i ≠ 0 := by
  have h : ({i} : Indices n) ⊂ A := by
    refine ⟨singleton_subset_iff.mpr hi,fun hs => ?_⟩
    have := card_le_card hs
    rw [card_singleton] at this
    omega
  simpa using hy.1 {i} h (singleton_nonempty i)

theorem walk_formula {A : Indices n} {v : Fin n} (hv : v ∈ A) (ha : 2 ≤ A.card)
    {y : Vec n} (hy : regular A y) (_hp : y ∈ plane A) (hv' : y v < 0)
    {S : Indices n} (hs : S ⊂ A.erase v) :
    walk v S y =
      if (∑ i ∈ S, y i) < -y v ∧ ∀ i ∈ S, y v ≤ y i then amp S y else 0 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hn
    · subst S
      simp [walk_empty,amp,ups,downs,hv']
    have hss : S ⊂ A := lt_trans hs (erase_ssubset hv)
    have h0 := hy.1 S hss hn
    have ht : (∑ i ∈ S, y i) ≠ -y v := by
      have hin : insert v S ⊂ A := by
        refine ⟨insert_subset hv hss.1,fun hb => hs.2 ?_⟩
        intro i hi
        obtain ⟨he,hm⟩ := mem_erase.mp hi
        exact (mem_insert.mp (hb hm)).resolve_left he
      have hh := hy.1 _ hin (insert_nonempty _ _)
      rw [sum_insert (show v ∉ S from fun h => notMem_erase _ _ (hs.1 h))] at hh
      intro h
      exact hh (by rw [h,add_neg_cancel])
    rw [walk_step v hn,Finset.sum_apply]
    let G := (∑ i ∈ S, y i) < -y v ∧ ∀ i ∈ S, y v ≤ y i
    have hterm (i : Fin n) (hi : i ∈ S) :
        ((ind (band v i) - ind (level v S)) * walk v (S.erase i)) y =
        if G then
          (if 0 < ∑ j ∈ S, y j then (if 0 < y i then -amp (S.erase i) y else 0)
            else (if y i < 0 then amp (S.erase i) y else 0)) else 0 := by
      have he : G ↔ (∑ j ∈ S, y j) < -y v ∧ y v ≤ y i ∧ ∀ j ∈ S.erase i, y v ≤ y j := by
        unfold G
        conv => lhs; rhs; rw [← insert_erase hi,Finset.forall_mem_insert]
      have h' := walk_scalar (y v) (y i) (∑ j ∈ S, y j) (amp (S.erase i) y)
        (∀ j ∈ S.erase i, y v ≤ y j) hv' (away_coord hy ha (hss.1 hi)) h0 ht
      simp only [Pi.mul_apply,Pi.sub_apply,ih (S.erase i) (erase_ssubset hi)
        (lt_trans (erase_ssubset hi) hs),sum_erase_eq_sub hi,he]
      have hd : ind (band v i) y = if y v ≤ y i ∧ y i ≤ 0 then 1 else 0 := by
        split
        · rename_i hp'; exact in_ind hp'
        · rename_i hp'; exact out_ind hp'
      have hl : ind (level v S) y =
          if 0 ≤ ∑ j ∈ S, y j ∧ ∑ j ∈ S, y j ≤ -y v then 1 else 0 := by
        split
        · rename_i hp'; exact in_ind hp'
        · rename_i hp'; exact out_ind hp'
      rw [hd,hl]
      exact h'
    rw [sum_congr rfl hterm]
    by_cases hg : G
    · rw [ite_eq_left hg]
      simp only [hg,ite_true]
      rcases lt_or_gt_of_ne h0 with h|h
      · simp only [h.not_gt,ite_false]
        rw [← sum_filter]
        exact down_sum h
      · simp only [h,ite_true]
        rw [← sum_filter]
        exact neg_up_sum h
    · rw [ite_eq_right hg]
      simp [hg]

def stemSet (A : Indices n) (v : Fin n) : Set (Vec n) :=
  {y | y ∈ plane A ∧ -1 ≤ y v ∧ y v ≤ 0}

def rooted (A : Indices n) (v : Fin n) : Fn n :=
  ∑ p ∈ A.erase v, ind (stemSet A v) * walk v ((A.erase v).erase p)

def walkSum (A : Indices n) : Fn n := ∑ v ∈ A, rooted A v

theorem rooted_out {A : Indices n} {v : Fin n} {y : Vec n}
    (h : y ∉ stemSet A v) : rooted A v y = 0 := by
  simp only [rooted,Finset.sum_apply,Pi.mul_apply,out_ind h,zero_mul,sum_const_zero]

theorem rooted_eval {A : Indices n} {v : Fin n} (hv : v ∈ A) (ha : 2 ≤ A.card)
    {y : Vec n} (hy : regular A y) (hp : y ∈ stemSet A v) :
    rooted A v y = if ∀ i ∈ A, y v ≤ y i then
      weight (ups A y).card ((A \ ups A y).card - 1) else 0 := by
  have hv' : y v < 0 := lt_of_le_of_ne hp.2.2 (away_coord hy ha hv)
  have hs : ∑ i ∈ A.erase v, y i = -y v := by rw [sum_erase_eq_sub hv,hp.1.1,zero_sub]
  have hr (i) (hi : i ∈ A.erase v) :
      (ind (stemSet A v) * walk v ((A.erase v).erase i)) y =
      if ∀ j ∈ A, y v ≤ y j then
        (if 0 < y i then amp ((A.erase v).erase i) y else 0) else 0 := by
    rw [Pi.mul_apply,in_ind hp,one_mul,walk_formula hv ha hy hp.1 hv' (erase_ssubset hi),
      sum_erase_eq_sub hi,hs]
    by_cases hi' : 0 < y i
    · have he : (∀ j ∈ (A.erase v).erase i, y v ≤ y j) ↔ ∀ j ∈ A, y v ≤ y j := by
        constructor
        · intro h j hj
          by_cases hji : j = i
          · subst j; exact (hv'.trans hi').le
          by_cases hjv : j = v
          · subst j; exact le_rfl
          exact h j (mem_erase.mpr ⟨hji,mem_erase.mpr ⟨hjv,hj⟩⟩)
        · exact fun h j hj => h j (mem_of_mem_erase (mem_of_mem_erase hj))
      simp only [he,hi',sub_lt_self _ hi',true_and,ite_true]
    · have hne : ¬ -y v - y i < -y v := by linarith
      simp [hi',hne]
  rw [rooted,Finset.sum_apply,sum_congr rfl hr]
  by_cases hmin : ∀ j ∈ A, y v ≤ y j
  · simp only [ite_eq_left hmin]
    rw [← sum_filter,show (A.erase v).filter (fun i => 0 < y i) = ups (A.erase v) y from rfl,
      up_sum (show 0 < ∑ i ∈ A.erase v, y i by rw [hs]; exact neg_pos.mpr hv')]
    have hd : downs A y = A \ ups A y := by
      ext i
      by_cases hi : i ∈ A
      · rcases lt_or_gt_of_ne (away_coord hy ha hi) with h|h
        · simp [downs,ups,hi,h,h.not_gt]
        · simp [downs,ups,hi,h,h.not_gt]
      · simp [downs,ups,hi]
    have hn : v ∉ ups A y := fun h => hv'.not_gt (mem_filter.mp h).2
    have hm : v ∈ downs A y := mem_filter.mpr ⟨hv,hv'⟩
    rw [ups_erase,downs_erase,erase_eq_of_notMem hn,card_erase_of_mem hm,hd]
  · simp only [ite_eq_right hmin,sum_const_zero]

theorem signed_identity {A : Indices n} (ha : 2 ≤ A.card) (y : Vec n) (hy : regular A y) :
    signSum A y = walkSum A y := by
  have hn : A.Nonempty := card_pos.mp (by omega)
  by_cases hzero : y ∈ plane A
  case neg =>
    rw [signSum,Finset.sum_apply,walkSum,Finset.sum_apply]
    have h1 (B : Indices n) : y ∉ sector A B := fun h => hzero h.1
    have h2 (v : Fin n) : y ∉ stemSet A v := fun h => hzero h.1
    simp only [Pi.smul_apply,out_ind (h1 _),smul_zero,rooted_out (h2 _),sum_const_zero]
  obtain ⟨v,hv,hv'⟩ := exists_min_image A y hn
  have hneg : y v < 0 := by
    by_contra! h
    have hpos := lt_of_le_of_ne h (Ne.symm (away_coord hy ha hv))
    exact (sum_pos (fun i hi => hpos.trans_le (hv' i hi)) hn).ne hzero.1.symm
  have hplus : ups A y ∈ choices A := by
    refine choice_iff.mpr ⟨filter_subset _ _,?_⟩
    by_contra h
    have hh (i) (hi : i ∈ A) : y i < 0 :=
      lt_of_le_of_ne (le_of_not_gt fun he => h ⟨i,mem_filter.mpr ⟨hi,he⟩⟩) (away_coord hy ha hi)
    exact (sum_neg hh hn).ne hzero.1
  have only (B : Indices n) (hb : B ∈ choices A) (hmem : y ∈ sector A B) : B = ups A y := by
    ext i
    rw [ups,mem_filter]
    constructor
    · intro h
      have hi := (choice_iff.mp hb).1 h
      exact ⟨hi,lt_of_le_of_ne (hmem.2.1 i h) (Ne.symm (away_coord hy ha hi))⟩
    · rintro ⟨hi,hl⟩
      by_contra h
      exact hl.not_ge (hmem.2.2 i (mem_sdiff.mpr ⟨hi,h⟩)).2
  rw [signSum,Finset.sum_apply,walkSum,Finset.sum_apply]
  rw [sum_eq_single_of_mem _ hplus (fun B hb hne => by
    rw [Pi.smul_apply,out_ind (show y ∉ sector A B from fun h => hne (only B hb h)),smul_zero])]
  have other (j) (hj : j ∈ A) (hne : j ≠ v) : rooted A j y = 0 := by
    by_cases hm : y ∈ stemSet A j
    · rw [rooted_eval hj ha hy hm,ite_eq_right]
      exact fun h => hy.2 j hj v hv hne (le_antisymm (h v hv) (hv' j hj))
    · exact rooted_out hm
  rw [sum_eq_single_of_mem v hv other,Pi.smul_apply,smul_eq_mul]
  by_cases hmin : -1 ≤ y v
  · have hmem : y ∈ sector A (ups A y) := by
      refine ⟨hzero,fun i hi => (mem_filter.mp hi).2.le,fun i hi => ?_⟩
      obtain ⟨hi,hout⟩ := mem_sdiff.mp hi
      exact ⟨hmin.trans (hv' i hi),le_of_not_gt fun h => hout (mem_filter.mpr ⟨hi,h⟩)⟩
    rw [in_ind hmem,mul_one,rooted_eval hv ha hy ⟨hzero,hmin,hneg.le⟩,ite_eq_left hv']
  · have hmem : y ∉ sector A (ups A y) := by
      intro h
      have hn' : v ∉ ups A y := fun hh => hneg.not_gt (mem_filter.mp hh).2
      exact hmin (h.2.2 v (mem_sdiff.mpr ⟨hv,hn'⟩)).1
    rw [out_ind hmem,mul_zero,rooted_out (show y ∉ stemSet A v from fun h => hmin h.2.1)]

abbrev Row (n : ℕ) := Vec n →ₗ[ℝ] ℝ

def box (v : Fin n) (S : Indices n) (C : Set (Vec n)) :=
  ∃ f : Fin n → Row n,
    (∀ u u' : Vec n, (∀ j ∈ S, u j = u' j) → ∀ j ∈ S, f j u = f j u') ∧
    ∀ y : Vec n, y v ≤ 0 →
      (y ∈ C ↔ ∃ u : Vec n, (∀ j, 0 ≤ u j ∧ u j ≤ -y v) ∧ ∀ j ∈ S, y j = f j u)

theorem box_empty (v : Fin n) : box v ∅ Set.univ := by
  refine ⟨0,by simp,fun y h => ⟨fun _ => ⟨0,fun _ => ⟨le_rfl,neg_nonneg.mpr h⟩,by simp⟩,
    fun _ => Set.mem_univ _⟩⟩

def tube (v i : Fin n) (S : Indices n) (a b : ℝ) : Set (Vec n) :=
  {y | ∃ q : ℝ, (0 ≤ q ∧ q ≤ -y v) ∧ y i = a * q + b * ∑ j ∈ S, y j}

theorem box_tube {v i : Fin n} {S : Indices n} (hi : i ∉ S) {C : Set (Vec n)}
    (hc : box v S C) (a b : ℝ) : box v (insert i S) (tube v i S a b ∩ C) := by
  obtain ⟨f,locality,hc'⟩ := hc
  let r : Row n := a • LinearMap.proj i + b • ∑ j ∈ S, f j
  let g : Fin n → Row n := fun j => if j = i then r else f j
  have gi (z : Vec n) : g i z = a * z i + b * ∑ j ∈ S, f j z := by
    simp [g,r,LinearMap.sum_apply]
  have gj (j) (hj : j ∈ S) : g j = f j :=
    ite_eq_right (show j ≠ i by rintro rfl; contradiction)
  refine ⟨g,?_,fun y hy => ?_⟩
  · intro z z' he j hj
    have he' : ∀ j ∈ S, z j = z' j := fun j h => he j (mem_insert_of_mem h)
    rcases mem_insert.mp hj with rfl|hj
    · rw [gi,gi,he _ (mem_insert_self _ _),sum_congr rfl (locality z z' he')]
    · rw [gj _ hj,locality z z' he' _ hj]
  rw [Set.mem_inter_iff,hc' y hy]
  constructor
  · rintro ⟨⟨q,hq,hqi⟩,u,hu,hf⟩
    let z := Function.update u i q
    have he (j) (hj : j ∈ S) : u j = z j := by
      have hne : j ≠ i := by rintro rfl; contradiction
      simp [z,hne]
    have he' (j) (hj : j ∈ S) : y j = f j z := (hf j hj).trans (locality u z he j hj)
    refine ⟨z,fun j => ?_,fun j hj => ?_⟩
    · by_cases hji : j = i
      · subst j; simpa [z] using hq
      · simpa [z,hji] using hu j
    · rcases mem_insert.mp hj with rfl | hj
      · rw [gi,hqi,sum_congr rfl he']
        simp [z]
      · rw [gj _ hj,he' _ hj]
  · rintro ⟨u,hu,hg⟩
    have he (j) (hj : j ∈ S) : y j = f j u := by
      rw [← gj _ hj]
      exact hg j (mem_insert_of_mem hj)
    refine ⟨⟨u i,hu i,?_⟩,u,hu,he⟩
    rw [hg i (mem_insert_self _ _),gi,sum_congr rfl he]

theorem box_fall {v i : Fin n} {S : Indices n} (hi : i ∈ S) {C : Set (Vec n)}
    (hc : box v (S.erase i) C) : box v S (band v i ∩ C) := by
  have he : band v i = tube v i (S.erase i) (-1) 0 := by
    ext y
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨-y i,⟨neg_nonneg.mpr h',neg_le_neg h⟩,by ring⟩
    · rintro ⟨q,⟨h,h'⟩,he⟩
      exact ⟨by linarith,by linarith⟩
  rw [he]
  simpa only [insert_erase hi] using box_tube (notMem_erase i S) hc (-1) 0

theorem box_rise {v i : Fin n} {S : Indices n} (hi : i ∈ S) {C : Set (Vec n)}
    (hc : box v (S.erase i) C) : box v S (level v S ∩ C) := by
  have he : level v S = tube v i (S.erase i) 1 (-1) := by
    ext y
    constructor
    · intro h
      exact ⟨∑ j ∈ S, y j,h,by rw [sum_erase_eq_sub hi]; ring⟩
    · rintro ⟨q,⟨h,h'⟩,he⟩
      rw [sum_erase_eq_sub hi] at he
      exact ⟨by linarith,by linarith⟩
  rw [he]
  simpa only [insert_erase hi] using box_tube (notMem_erase i S) hc 1 (-1)

def pyramid (n : ℕ) : Set (ℝ × Vec n) :=
  {z | (0 ≤ z.1 ∧ z.1 ≤ 1) ∧ ∀ i, 0 ≤ z.2 i ∧ z.2 i ≤ z.1}

theorem pyramid_compact (n : ℕ) : IsCompact (pyramid n) := by
  let S : Set (ℝ × Vec n) := Set.Icc 0 (1,1)
  have he : pyramid n = S ∩ ⋂ i : Fin n, {z : ℝ × Vec n | z.2 i ≤ z.1} := by
    ext z
    rw [Set.mem_inter_iff,Set.mem_iInter]
    constructor
    · rintro ⟨⟨h0,h1⟩,hi⟩
      exact ⟨⟨⟨h0,fun i => (hi i).1⟩,⟨h1,fun i => (hi i).2.trans h1⟩⟩,fun i => (hi i).2⟩
    · rintro ⟨⟨⟨h0,hl⟩,⟨h1,_⟩⟩,hi⟩
      exact ⟨⟨h0,h1⟩,fun i => ⟨hl i,hi i⟩⟩
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_iInter fun i =>
    isClosed_le ((continuous_apply i).comp continuous_snd) continuous_fst)

theorem pyramid_convex (n : ℕ) : Convex ℝ (pyramid n) := by
  rintro ⟨t,u⟩ ⟨⟨ht0,ht1⟩,hu⟩ ⟨s,v⟩ ⟨⟨hs0,hs1⟩,hv⟩ a b ha hb hab
  change (0 ≤ a*t + b*s ∧ a*t + b*s ≤ 1) ∧
    ∀ i, 0 ≤ a*u i + b*v i ∧ a*u i + b*v i ≤ a*t + b*s
  refine ⟨⟨add_nonneg (mul_nonneg ha ht0) (mul_nonneg hb hs0),?_⟩,fun i => ?_⟩
  · exact (add_le_add (mul_le_of_le_one_right ha ht1) (mul_le_of_le_one_right hb hs1)).trans hab.le
  · refine ⟨add_nonneg (mul_nonneg ha (hu i).1) (mul_nonneg hb (hv i).1),?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_left (hu i).2 ha) (mul_le_mul_of_nonneg_left (hv i).2 hb)

abbrev Chart (n : ℕ) := (ℝ × Vec n) →ₗ[ℝ] Vec n

def axis (i : Fin n) : ℝ × Vec n := (0, Pi.single i 1)
def tip (n : ℕ) : ℝ × Vec n := (1,0)

theorem decompose (t : ℝ) (u : Vec n) :
    (t,u) = t • tip n + ∑ i, u i • axis i := by
  ext
  · simp [axis,tip,Prod.fst_sum]
  · simp [axis,tip,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]

theorem chart_dot (F : Chart n) (x : Vec n) (t : ℝ) (u : Vec n) :
    x ⬝ᵥ F (t,u) = t * (F (tip n) ⬝ᵥ x) + ∑ i, u i * (F (axis i) ⬝ᵥ x) := by
  change form x (F (t,u)) = _
  rw [decompose t u]
  simp only [map_add,map_smul,map_sum,smul_eq_mul]
  simp only [form,LinearMap.coe_mk,AddHom.coe_mk,dotProduct_comm x]

def chartBase (F : Chart n) : Fn n :=
  ⇑(form (F (tip n))) + ∑ i, pos (form (F (axis i)))

theorem chart_base_first (F : Chart n) : chartBase F ∈ layer n :=
  (layer n).add_mem (linear_first _) (Submodule.sum_mem _ fun _ _ => pos_form _)

theorem chart_formula (F : Chart n) :
    support n (ind (F '' pyramid n)) = pos (chartBase F) := by
  funext x
  let c := F (tip n) ⬝ᵥ x
  let w : Vec n := fun i => F (axis i) ⬝ᵥ x
  show support n (ind (F '' pyramid n)) x = max 0 (chartBase F x)
  rw [chartBase,Pi.add_apply,Finset.sum_apply]
  change support n (ind (F '' pyramid n)) x = max 0 (c + ∑ i, max 0 (w i))
  apply support_of_peak ((pyramid_compact n).image F.continuous_of_finiteDimensional)
    ((pyramid_convex n).linear_image F)
  · rintro y ⟨⟨t,u⟩,⟨ht,hu⟩,rfl⟩
    rw [chart_dot]
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    calc
      _ ≤ t * c + ∑ i, t * max 0 (w i) := by
        apply add_le_add le_rfl
        exact sum_le_sum fun i _ =>
          (mul_le_mul_of_nonneg_left (le_max_right 0 (w i)) (hu i).1).trans
            (mul_le_mul_of_nonneg_right (hu i).2 (le_max_left _ _))
      _ = t * (c + ∑ i, max 0 (w i)) := by rw [mul_add,mul_sum]
      _ ≤ max 0 (c + ∑ i, max 0 (w i)) :=
        (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0).trans
          (mul_le_of_le_one_left (le_max_left _ _) ht1)
  · rcases le_total 0 (c + ∑ i, max 0 (w i)) with h|h
    · let u : Vec n := fun i => if 0 ≤ w i then 1 else 0
      have hu : (1,u) ∈ pyramid n := by
        refine ⟨⟨zero_le_one,le_rfl⟩,fun i => ?_⟩
        change 0 ≤ u i ∧ u i ≤ 1
        unfold u
        split <;> norm_num
      refine ⟨F (1,u),⟨(1,u),hu,rfl⟩,?_⟩
      rw [chart_dot,one_mul,max_eq_right h]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      change u i * w i = max 0 (w i)
      by_cases hi : 0 ≤ w i
      · simp [u,hi]
      · simp [u,hi,max_eq_left (le_of_not_ge hi)]
    · have h0 : (0 : ℝ × Vec n) ∈ pyramid n := by
        exact ⟨⟨le_rfl,zero_le_one⟩,fun _ => ⟨le_rfl,le_rfl⟩⟩
      exact ⟨F 0,⟨0,h0,rfl⟩,by rw [map_zero,dotProduct_zero,max_eq_left h]⟩

def decode (v p : Fin n) (S : Indices n) (f : Fin n → Row n) : Chart n :=
  let l := LinearMap.fst ℝ ℝ (Vec n)
  let r := LinearMap.snd ℝ ℝ (Vec n)
  LinearMap.pi (fun i =>
    if i = v then -l else if i = p then l - (∑ j ∈ S, f j).comp r
    else if i ∈ S then (f i).comp r else 0)

theorem decode_iff {A : Indices n} {v p : Fin n} (hv : v ∈ A) (hp : p ∈ A.erase v)
    (f : Fin n → Row n) (z : ℝ × Vec n) (y : Vec n) :
    decode v p ((A.erase v).erase p) f z = y ↔
      y ∈ plane A ∧ y v = -z.1 ∧ ∀ i ∈ (A.erase v).erase p, y i = f i z.2 := by
  let S := (A.erase v).erase p
  let w := decode v p S f z
  obtain ⟨hpv,hpa⟩ := mem_erase.mp hp
  have wv : w v = -z.1 := by simp [w,decode]
  have wp : w p = z.1 - ∑ j ∈ S, f j z.2 := by simp [w,decode,hpv]
  have wi (i) (hi : i ∈ S) : w i = f i z.2 := by
    have hip := (mem_erase.mp hi).1
    have hiv := (mem_erase.mp (mem_erase.mp hi).2).1
    simp only [w,decode,LinearMap.pi_apply,ite_eq_right hip,ite_eq_right hiv,ite_eq_left hi]
    rfl
  have wo (i) (hi : i ∉ A) : w i = 0 := by
    have hiv : i ≠ v := by rintro rfl; contradiction
    have hip : i ≠ p := by rintro rfl; contradiction
    have his : i ∉ S := fun h => hi (mem_of_mem_erase (mem_of_mem_erase h))
    simp only [w,decode,LinearMap.pi_apply,ite_eq_right hip,ite_eq_right hiv,ite_eq_right his]
    rfl
  have split (u : Vec n) : ∑ i ∈ S, u i = ∑ i ∈ A, u i - u v - u p := by
    rw [show S = (A.erase v).erase p from rfl,sum_erase_eq_sub hp,sum_erase_eq_sub hv]
  change w = y ↔ _
  constructor
  · rintro rfl
    refine ⟨⟨?_,wo⟩,wv,wi⟩
    have h := split w
    rw [sum_congr rfl wi,wv,wp] at h
    linarith
  · rintro ⟨hy,hyv,hyi⟩
    funext i
    by_cases hi : i ∈ A
    · by_cases he : i = v
      · subst i; rw [wv,hyv]
      by_cases he' : i = p
      · subst i
        have h := split y
        rw [sum_congr rfl hyi,hy.1,hyv] at h
        rw [wp]
        linarith
      have h : i ∈ S := mem_erase.mpr ⟨he',mem_erase.mpr ⟨he,hi⟩⟩
      rw [wi _ h,hyi _ h]
    · rw [wo _ hi,hy.2 _ hi]

theorem box_chart {A : Indices n} {v p : Fin n} (hv : v ∈ A) (hp : p ∈ A.erase v)
    {C : Set (Vec n)} (hc : box v ((A.erase v).erase p) C) :
    ∃ F : Chart n, stemSet A v ∩ C = F '' pyramid n := by
  obtain ⟨f,_,hf⟩ := hc
  refine ⟨decode v p ((A.erase v).erase p) f,?_⟩
  ext y
  constructor
  · rintro ⟨⟨hy,ht,ht'⟩,h⟩
    obtain ⟨u,hu,he⟩ := (hf y ht').mp h
    refine ⟨(-y v,u),⟨⟨neg_nonneg.mpr ht',?_⟩,hu⟩,(decode_iff hv hp _ _ _).mpr ⟨hy,?_,he⟩⟩
    · exact neg_le.mp ht
    · exact (neg_neg _).symm
  · rintro ⟨⟨t,u⟩,⟨⟨ht,ht'⟩,hu⟩,he⟩
    obtain ⟨hy,hyv,hyi⟩ := (decode_iff hv hp f _ _).mp he
    change 0 ≤ t at ht
    change t ≤ 1 at ht'
    change y v = -t at hyv
    have hn : y v ≤ 0 := by linarith
    refine ⟨⟨hy,by linarith,hn⟩,(hf y hn).mpr ⟨u,?_,hyi⟩⟩
    rw [hyv,neg_neg]
    exact hu

def allBoxes (v : Fin n) (S : Indices n) : Submodule ℝ (Fn n) :=
  Submodule.span ℝ {f | ∃ C, box v S C ∧ f = ind C}

theorem cut_inter (H C : Set (Vec n)) : cut H (ind C) = ind (H ∩ C) := by
  rw [Set.inter_comm]
  exact ind_inter _ _

theorem raise_box {v : Fin n} {S T : Indices n} {H : Set (Vec n)}
    (lift : ∀ C, box v S C → box v T (H ∩ C))
    {f : Fn n} (hf : f ∈ allBoxes v S) : cut H f ∈ allBoxes v T := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨C,hc,rfl⟩ := h
    exact Submodule.subset_span ⟨_,lift C hc,cut_inter H C⟩
  | zero => rw [map_zero]; exact (allBoxes v T).zero_mem
  | add _ _ _ _ h k => rw [map_add]; exact (allBoxes v T).add_mem h k
  | smul c _ _ h => rw [map_smul]; exact (allBoxes v T).smul_mem c h

theorem walk_boxes (v : Fin n) (S : Indices n) : walk v S ∈ allBoxes v S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he | hn
    · subst S
      rw [walk_empty]
      exact Submodule.subset_span ⟨_,box_empty v,funext fun _ => (in_ind (Set.mem_univ _)).symm⟩
    rw [walk_step _ hn]
    apply Submodule.sum_mem
    intro i hi
    have h := ih _ (erase_ssubset hi)
    rw [sub_mul,mul_comm (ind (band v i)),mul_comm (ind (level v S))]
    exact (allBoxes v S).sub_mem
      (raise_box (H := band v i) (fun _ => box_fall hi) h)
      (raise_box (H := level v S) (fun _ => box_rise hi) h)

def liftable (n : ℕ) : Submodule ℝ (Fn n) :=
  pieces n ⊓ (net n).comap (support n)

theorem lift_box {A : Indices n} {v p : Fin n} (hv : v ∈ A) (hp : p ∈ A.erase v)
    {f : Fn n} (hf : f ∈ allBoxes v ((A.erase v).erase p)) : cut (stemSet A v) f ∈ liftable n := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨C,hc,rfl⟩ := h
    obtain ⟨F,hF⟩ := box_chart hv hp hc
    rw [cut_inter,hF]
    refine ⟨piece_of ((pyramid_compact n).image F.continuous_of_finiteDimensional)
      ((pyramid_convex n).linear_image F),?_⟩
    change support n (ind (F '' pyramid n)) ∈ net n
    rw [chart_formula]
    exact pos_in_net (chart_base_first _)
  | zero => rw [map_zero]; exact (liftable n).zero_mem
  | add _ _ _ _ h k => rw [map_add]; exact (liftable n).add_mem h k
  | smul c _ _ h => rw [map_smul]; exact (liftable n).smul_mem c h

theorem lift_sum (A : Indices n) : walkSum A ∈ liftable n := by
  refine Submodule.sum_mem _ fun v hv => Submodule.sum_mem _ fun p hp => ?_
  rw [mul_comm]
  exact lift_box hv hp (walk_boxes _ _)

-- Induct on the set of requested coordinates, keeping the input space fixed.
theorem max_two (A : Indices n) : ∀ ha : A.Nonempty, mx A ha ∈ net n := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro ha
    by_cases hs : 2 ≤ A.card
    · by_contra h
      obtain ⟨L,hg,hl,hr⟩ := separate_max ha ih h ((walls A).image Prod.fst) (by
        intro u hu
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
        exact walls_split A p hp)
      have hpiece : signSum A - walkSum A ∈ pieces n :=
        (pieces n).sub_mem (sign_piece A) (lift_sum A).1
      have hz := away_zero L (walls A) (fun p hp => hr p.1 (mem_image_of_mem _ hp)) hpiece
        (fun y hy => sub_eq_zero.mpr (signed_identity hs y (regular_away A y hy)))
      rw [map_sub,map_sub,hl _ (lift_sum A).2,sub_zero] at hz
      exact sign_nonzero ha hs ih L hl hg hz
    · have hc : A.card = 1 := by have := card_pos.mpr ha; omega
      obtain ⟨i,rfl⟩ := card_eq_one.mp hc
      have he : mx {i} ha = fun x : Vec n => x i := by funext x; simp [mx]
      rw [he]
      exact layer_net (coord_first i)

theorem coordinates {α : Type} (v : α → Fn n) (c : α →₀ ℝ) (S : Finset α)
    (hs : c.support ⊆ S) {f : Fn n} (h : (c.sum fun i r => r • v i) = f) (x : Vec n) :
    (∑ i : Fin S.card, c (S.equivFin.symm i) * v (S.equivFin.symm i) x) = f x := by
  rw [Equiv.sum_comp S.equivFin.symm (fun i : ↥S => c i * v i x),sum_coe_sort S (fun i => c i * v i x)]
  rw [c.sum_of_support_subset hs _ (by simp)] at h
  rw [← h,Finset.sum_apply]
  exact sum_congr rfl fun _ _ => rfl

theorem realize {f : Fn n} (h : f ∈ net n) :
    ∃ p q : ℕ, ∃ W : Fin p → Vec n, ∃ U : Fin q → Fin p → ℝ, ∃ v : Fin q → ℝ,
      ∀ x : Vec n, (∑ j, v j * max 0 (∑ k, U j k * max 0 (W k ⬝ᵥ x))) = f x := by
  classical
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  have first (g : layer n) : ∃ d : Vec n →₀ ℝ,
      (d.sum fun w a => a • pos (form w)) = g.val :=
    Finsupp.mem_span_range_iff_exists_finsupp.mp g.property
  choose d hd using first
  let S := c.support
  let T := S.biUnion fun g => (d g).support
  let Z := fun j : Fin S.card => (S.equivFin.symm j).val
  let W := fun k : Fin T.card => (T.equivFin.symm k).val
  refine ⟨T.card,S.card,W,fun j k => d (Z j) (W k),fun j => c (Z j),fun x => ?_⟩
  refine Eq.trans ?_ (coordinates (fun a : layer n => pos a.val) c S (Subset.refl _) hc x)
  refine sum_congr rfl fun j _ => ?_
  have hsub : (d (Z j)).support ⊆ T :=
    subset_biUnion_of_mem (fun g => (d g).support) (S.equivFin.symm j).property
  have h1 := coordinates (fun w => pos (form w)) (d (Z j)) T hsub (hd (Z j)) x
  exact congrArg (fun z : ℝ => c (Z j) * max 0 z) h1

theorem exactMaximum (n : ℕ) (hn : 0 < n) :
    ∃ p q : ℕ, ∃ W : Fin p → Fin n → ℝ, ∃ U : Fin q → Fin p → ℝ, ∃ v : Fin q → ℝ,
    ∃ a : Fin p → ℝ, ∃ b : Fin q → ℝ, ∃ c : ℝ,
    ∀ x : Fin n → ℝ, ∃ i : Fin n, (∀ j, x j ≤ x i) ∧
    (∑ j : Fin q, v j * max 0 ((∑ k : Fin p, U j k * max 0 ((∑ l : Fin n, W k l * x l) + a k)) + b j)) + c = x i := by
  have h : (univ : Indices n).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  obtain ⟨p,q,W,U,v,he⟩ := realize (max_two _ h)
  refine ⟨p,q,W,U,v,0,0,0,fun x => ?_⟩
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' h x
  refine ⟨i,fun j => (le_sup' x (mem_univ j)).trans hi.le,?_⟩
  simp only [Pi.zero_apply,add_zero]
  exact (he x).trans hi
end NeuralMaximum
end

theorem Conjectures.AiFoundations.ReluMaxAllArities : (by
  classical
  exact
    ∀ n : ℕ, 0 < n →
    ∃ p q : ℕ, ∃ W : Fin p → Fin n → ℝ, ∃ U : Fin q → Fin p → ℝ, ∃ v : Fin q → ℝ,
    ∃ a : Fin p → ℝ, ∃ b : Fin q → ℝ, ∃ c : ℝ,
    ∀ x : Fin n → ℝ, ∃ i : Fin n, (∀ j, x j ≤ x i) ∧
    (∑ j : Fin q, v j * max 0 ((∑ k : Fin p, U j k * max 0 ((∑ l : Fin n, W k l * x l) + a k)) + b j)) + c = x i) := by
  exact NeuralMaximum.exactMaximum
