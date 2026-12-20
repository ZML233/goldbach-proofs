import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleSpecDDefs
import Conjectures.Goldbach.TgfqtLong.LogForms

/- GysinTameDefs -/
section
/-! Polynomial operators with linear degree growth and polynomial coefficient growth. -/
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin

noncomputable section
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine TgfqtLongProof.Polar.Forms
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A B C I J K : Type}

abbrev Poly (A I : Type) := A → MvPolynomial I ℂ_[2]
abbrev Space (A I : Type) [Fintype I] := A → Dagger I

def TameMap (F : Poly A I →ₗ[ℂ_[2]] Poly B J) : Prop :=
  ∃ a b d : ℕ, ∀ (f : Poly A I) (n : ℕ) (c : ℝ), 0 ≤ c →
    (∀ tag, Tame (f tag) c n) → ∀ tag,
      Tame (F f tag) ((b : ℝ) * ((n : ℝ) + 1)^d * c) (a * n + b)

variable [Fintype I]

def embed (A I : Type) [Fintype I] : Poly A I →ₗ[ℂ_[2]] Space A I where
  toFun f a := ⟨fun u => (f a).coeff (expn u), by
    refine ⟨⟨2, by norm_num⟩, ?_⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [(((f a).support.finite_toSet.preimage expn_inj.injOn).compl_mem_cofinite)] with u hu
    have h : (f a).coeff (expn u) = 0 := notMem_support_iff.mp hu
    simp [h]⟩
  map_add' f g := by
    ext a u
    rfl
  map_smul' c f := by
    ext a u
    exact coeff_smul _ _ _

theorem embed_apply (f : Poly A I) (a : A) (u : Index I) :
    (embed A I f a).val u = (f a).coeff (expn u) := rfl

end
end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end

/- GysinStage -/
section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin

noncomputable section
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine TgfqtLongProof.Polar.Forms
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A B C I J K : Type}


abbrev Stage (A I : Type) [Fintype I] (r : Radius) := A → TSeries 2 I r

variable [Fintype I] [Fintype J] [Fintype K] {r s : Radius}

def insert (r : Radius) : Stage A I r →ₗ[ℂ_[2]] Space A I where
  toFun f a := toDag (f a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem insert_injective (r : Radius) : Function.Injective (insert (A:=A) (I:=I) r) := by
  intro f g h
  exact funext fun a => toDag_injective (congrFun h a)

def enter (r : Radius) : Poly A I →ₗ[ℂ_[2]] Stage A I r where
  toFun f a := ⟨fun u => (f a).coeff (expn u), by
    apply tendsto_const_nhds.congr'
    filter_upwards [(((f a).support.finite_toSet.preimage expn_inj.injOn).compl_mem_cofinite)] with u hu
    have h : (f a).coeff (expn u) = 0 := notMem_support_iff.mp hu
    simp [h]⟩
  map_add' _ _ := funext fun _ => WeightedC0.ext (fun _ => rfl)
  map_smul' c f := by
    funext a
    apply WeightedC0.ext
    intro u
    exact coeff_smul _ _ _

theorem insert_enter (r : Radius) (f : Poly A I) :
    insert r (enter r f) = embed A I f := rfl

def atom (a : A) (u : Index I) : Poly A I := Pi.single a (multi X u)

theorem enter_atom (a : A) (u : Index I) (r : Radius) :
    enter r (atom a u) = Pi.single a (basic 2 r u) := by
  funext b
  apply WeightedC0.ext
  intro v
  change (atom a u b).coeff (expn v) = _
  by_cases h : b = a
  · subst b
    simp [atom, multi_X, coeff_monomial, expn_inj.eq_iff, basic, WeightedC0.single_apply, eq_comm]
  · rw [atom, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]; rfl

theorem atom_tame (a : A) (u : Index I) (b : A) :
    Tame (atom a u b) 1 (total u) := by
  by_cases h : b = a
  · rw [h, atom, Pi.single_eq_same]; exact Tame.multi_good Tame.variable' u
  · rw [atom, Pi.single_eq_of_ne h]; exact Tame.zero zero_le_one

theorem enter_tame (r : Radius) (f : Poly A I) (a : A) {c : ℝ} {n : ℕ}
    (h : Tame (f a) c n) : ‖enter r f a‖ ≤ c * r.r^(2*n) := by
  apply (WeightedC0.norm_le_iff (mul_nonneg h.pos (pow_nonneg r.pos.le _))).mpr
  intro u
  change ‖(f a).coeff (expn u)‖ * r.r ^ (2*total u) ≤ _
  by_cases h0 : (f a).coeff (expn u) = 0
  · rw [h0, norm_zero, zero_mul]; exact mul_nonneg h.pos (pow_nonneg r.pos.le _)
  have hs : total u ≤ n := by
    have hh := h.order (mem_support_iff.mpr h0)
    rw [Finsupp.degree_eq_sum] at hh; exact hh
  exact mul_le_mul (h.size _) (pow_le_pow_right₀ r.hi.le (Nat.mul_le_mul_left _ hs))
    (pow_nonneg r.pos.le _) h.pos

def squeezeStage (A I : Type) [Fintype I] {s r : Radius} (h : s.r ≤ r.r) :
    Stage A I r →L[ℂ_[2]] Stage A I s :=
  ContinuousLinearMap.pi fun a =>
    (Narrow.includeMap 2 I h).comp (ContinuousLinearMap.proj a)

theorem squeeze_enter (h : s.r ≤ r.r) (f : Poly A I) :
    squeezeStage A I h (enter r f) = enter s f := rfl

theorem squeeze_insert (h : s.r ≤ r.r) (f : Stage A I r) :
    insert s (squeezeStage A I h f) = insert r f := rfl

variable [Fintype A]

theorem stage_exists (x : Space A I) : ∃ (r : Radius) (f : Stage A I r), insert r f = x := by
  choose r f h using (fun a => toDag_exists (x a))
  by_cases ha : Nonempty A
  · obtain ⟨b,hb,he⟩ := Finset.exists_mem_eq_inf' (s:=univ) univ_nonempty (fun i => (r i).r)
    have hl (i : A) : (r b).r ≤ (r i).r :=
      he ▸ Finset.inf'_le (f:=fun i => (r i).r) (mem_univ i)
    exact ⟨r b, fun i => Narrow.includeMap 2 I (hl i) (f i), funext h⟩
  · have : IsEmpty A := not_nonempty_iff.mp ha
    exact ⟨⟨2, by norm_num⟩,0,funext isEmptyElim⟩

theorem stage_ext {U V : Stage A I r →L[ℂ_[2]] Stage B J s}
    (h : ∀ a u, U (enter r (atom a u)) = V (enter r (atom a u))) : U = V := by
  have hh (a : A) (b : B) :
      ((ContinuousLinearMap.proj b).comp U).comp
        (ContinuousLinearMap.single ℂ_[2] (fun _ : A => TSeries 2 I r) a) =
      ((ContinuousLinearMap.proj b).comp V).comp
        (ContinuousLinearMap.single ℂ_[2] (fun _ : A => TSeries 2 I r) a) := by
    apply on_basis
    intro u
    have ht := h a u
    rw [enter_atom] at ht
    exact congrFun ht b
  ext1 x
  rw [← Finset.univ_sum_single x, map_sum, map_sum]
  refine sum_congr rfl fun a _ => funext fun b => ?_
  exact DFunLike.congr_fun (hh a b) (x a)


end
end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end

/- GysinRegular -/
section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin

noncomputable section
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine TgfqtLongProof.Polar.Forms
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A B C I J K : Type}


variable [Fintype I] [Fintype J]
variable {r s : Radius}

/-- An operator on overconvergent series works continuously at every radius,
possibly after a loss of radius on output. -/
def Regular (F : Space A I →ₗ[ℂ_[2]] Space B J) : Prop :=
  ∀ r : Radius, ∃ (s : Radius) (U : Stage A I r →L[ℂ_[2]] Stage B J s),
    ∀ x, insert s (U x) = F (insert r x)

theorem Regular.ext [Fintype A] {F G : Space A I →ₗ[ℂ_[2]] Space B J} (hF : Regular F)
    (hG : Regular G) (h : ∀ a u, F (embed A I (atom a u)) = G (embed A I (atom a u))) :
    F = G := by
  apply LinearMap.ext
  intro x
  obtain ⟨r,x,rfl⟩ := stage_exists x
  obtain ⟨s,U,hU⟩ := hF r
  obtain ⟨t,V,hV⟩ := hG r
  have hh (a : A) (u : Index I) :
      insert s (U (enter r (atom a u))) = insert t (V (enter r (atom a u))) := by
    rw [hU,hV,insert_enter,h]
  rw [← hU, ← hV]
  rcases le_total s.r t.r with hs|ht
  · have he : U = (squeezeStage B J hs).comp V := stage_ext fun a u =>
      insert_injective s (hh a u)
    rw [he]; rfl
  · have he : (squeezeStage B J ht).comp U = V := stage_ext fun a u =>
      insert_injective t (hh a u)
    rw [← he]; rfl

theorem Regular.comp [Fintype K]
    {F : Space A I →ₗ[ℂ_[2]] Space B J} {G : Space B J →ₗ[ℂ_[2]] Space C K}
    (hG : Regular G) (hF : Regular F) : Regular (G.comp F) := by
  intro r
  obtain ⟨s,U,hU⟩ := hF r
  obtain ⟨t,V,hV⟩ := hG s
  exact ⟨t,V.comp U,fun x => (hV _).trans (congrArg G (hU x))⟩

theorem Regular.add {F G : Space A I →ₗ[ℂ_[2]] Space B J} (hF : Regular F)
    (hG : Regular G) : Regular (F + G) := by
  intro r
  obtain ⟨s,U,hU⟩ := hF r
  obtain ⟨t,V,hV⟩ := hG r
  rcases le_total s.r t.r with hs|ht
  · exact ⟨s, U + (squeezeStage B J hs).comp V, fun x =>
      (map_add (insert s) _ _).trans (congrArg₂ (·+·) (hU x) (hV x))⟩
  · exact ⟨t, (squeezeStage B J ht).comp U + V, fun x =>
      (map_add (insert t) _ _).trans (congrArg₂ (·+·) (hU x) (hV x))⟩

theorem Regular.smul {F : Space A I →ₗ[ℂ_[2]] Space B J} (c : ℂ_[2]) (hF : Regular F) :
    Regular (c • F) := by
  intro r
  obtain ⟨s,U,hU⟩ := hF r
  exact ⟨s,c • U,fun x => (map_smul (insert s) c (U x)).trans (congrArg (c • ·) (hU x))⟩

theorem Regular.id : Regular (LinearMap.id (M:=Space A I) (R:=ℂ_[2])) :=
  fun r => ⟨r,ContinuousLinearMap.id ℂ_[2] _, fun _ => rfl⟩

theorem Regular.zero : Regular (0 : Space A I →ₗ[ℂ_[2]] Space B J) :=
  fun r => ⟨r,0,fun _ => rfl⟩

theorem enter_atom_ext [Fintype A] {f g : Poly A I →ₗ[ℂ_[2]] Space B J}
    (h : ∀ a u, f (atom a u) = g (atom a u)) : f = g := by
  apply LinearMap.ext
  intro x
  rw [← Finset.univ_sum_single x, map_sum, map_sum]
  refine sum_congr rfl fun a _ => ?_
  let s := LinearMap.single ℂ_[2] (fun _ : A => Pol 2 I) a
  change f (s (x a)) = g (s (x a))
  have hx : x a = ∑ m ∈ (x a).support, (x a).coeff m • multi X m := by
    simpa using (sub_as_sum X (x a))
  rw [hx, map_sum, map_sum, map_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [map_smul, map_smul, map_smul]
  exact congrArg (_ • ·) (h a m)

theorem stage_of_tame [Fintype A] {F : Poly A I →ₗ[ℂ_[2]] Poly B J} (hF : TameMap F) (r : Radius) :
    ∃ (s : Radius) (U : Stage A I r →L[ℂ_[2]] Stage B J s),
      ∀ f, insert s (U (enter r f)) = embed B J (F f) := by
  obtain ⟨a,b,d,h⟩ := hF
  let s : Radius := ⟨r.r ^ ((↑(2*a+1 : ℕ):ℝ)⁻¹),
    Real.one_lt_rpow r.hi (by positivity)⟩
  have hs : s.r ^ (2*a+1) = r.r := Real.rpow_inv_natCast_pow r.pos.le (by omega)
  have hr : s.r ^ (2*a) ≤ r.r := hs ▸ pow_le_pow_right₀ s.hi.le (Nat.le_succ _)
  have hratio : r.r⁻¹ < 1 := inv_lt_one_of_one_lt₀ r.hi
  obtain ⟨M,hM⟩ := (tendsto_pow_const_mul_const_pow_of_lt_one d
    (inv_nonneg.mpr r.pos.le) hratio).bddAbove_range
  let C := (b:ℝ)*s.r^(2*b)*|M| *r.r
  have hc : 0 ≤ C := by
    unfold C; have := s.pos; have := r.pos; positivity
  have hbnd (x : A) (y : B) (u : Index I) :
      ‖enter s (F (atom x u)) y‖ ≤ C * (rad 2 r u).val := by
    have h1 := enter_tame s (F (atom x u)) y (h _ _ _ zero_le_one (atom_tame x u) y)
    refine h1.trans ?_
    set n := total u
    have hm : ((n:ℝ)+1)^d * r.r⁻¹^(n+1) ≤ |M| := by
      have hm := (hM (Set.mem_range_self (f:=fun k:ℕ => (k:ℝ)^d * r.r⁻¹^k) (n+1))).trans (le_abs_self M)
      simpa only [Nat.cast_add, Nat.cast_one] using hm
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos r.pos _)] at hm
    change _ ≤ C * r.r ^ (2*n)
    rw [mul_one, mul_add 2, ← mul_assoc 2 a n, pow_add, pow_mul s.r]
    have h0 := s.pos
    have h2 := r.pos
    calc
      _ ≤ (b:ℝ) * (|M| * r.r^(n+1)) * (r.r^n * s.r^(2*b)) := by gcongr
      _ = _ := by rw [pow_succ, mul_comm 2 n, pow_mul]; unfold C; ring
  let L (x : A) (y : B) := WeightedC0.mkCLM (fun u => enter s (F (atom x u)) y) C hc (hbnd x y)
  let U : Stage A I r →L[ℂ_[2]] Stage B J s :=
    ContinuousLinearMap.pi fun y => ∑ x : A, (L x y).comp (ContinuousLinearMap.proj x)
  refine ⟨s,U,?_⟩
  suffices hh : (insert s).comp (U.toLinearMap.comp (enter r)) = (embed B J).comp F from
    fun f => DFunLike.congr_fun hh f
  apply enter_atom_ext
  intro x u
  suffices he : U (enter r (atom x u)) = enter s (F (atom x u)) by
    exact congrArg (insert s) he
  funext y
  rw [enter_atom]
  simp only [U, ContinuousLinearMap.pi_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  rw [Finset.sum_eq_single x]
  · rw [Pi.single_eq_same]; exact extend_basis _ _ _ _
  · exact fun z _ hz => by rw [Pi.single_eq_of_ne hz, map_zero]
  · simp


end
end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end

/- GysinExtend -/
section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin

noncomputable section
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine TgfqtLongProof.Polar.Forms
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A B C I J K : Type}


variable [Fintype A] [Fintype I] [Fintype J]

theorem regular_columns (v : A → Index I → Space B J)
    (hv : ∀ r : Radius, ∃ (s : Radius) (U : Stage A I r →L[ℂ_[2]] Stage B J s),
      ∀ a u, insert s (U (enter r (atom a u))) = v a u) :
    ∃ G : Space A I →ₗ[ℂ_[2]] Space B J, Regular G ∧
      ∀ a u, G (embed A I (atom a u)) = v a u := by
  choose s U h using hv
  let act (r : Radius) (x : Stage A I r) := insert (s r) (U r x)
  have compat {r t : Radius} (ht : t.r ≤ r.r) (x : Stage A I r) :
      act t (squeezeStage A I ht x) = act r x := by
    have eq (a : A) (u : Index I) :
        act t (squeezeStage A I ht (enter r (atom a u))) = act r (enter r (atom a u)) :=
      (h t a u).trans (h r a u).symm
    unfold act
    rcases le_total (s t).r (s r).r with hs|hs
    · have he : (U t).comp (squeezeStage A I ht) = (squeezeStage B J hs).comp (U r) :=
        stage_ext fun a u => insert_injective (s t) (eq a u)
      exact congrArg (insert (s t)) (DFunLike.congr_fun he x)
    · have he : (squeezeStage B J hs).comp ((U t).comp (squeezeStage A I ht)) = U r :=
        stage_ext fun a u => insert_injective (s r) (eq a u)
      exact congrArg (insert (s r)) (DFunLike.congr_fun he x)
  choose r f hf using (stage_exists (A:=A) (I:=I))
  let act' (x : Space A I) := act (r x) (f x)
  have apply (t : Radius) (y : Stage A I t) : act' (insert t y) = act t y := by
    let x := insert t y
    have he : insert (r x) (f x) = insert t y := hf x
    change act (r x) (f x) = _
    rcases le_total (r x).r t.r with ht|ht
    · rw [show f x = squeezeStage A I ht y from insert_injective (r x) he,compat]
    · rw [show y = squeezeStage A I ht (f x) from insert_injective t he.symm,compat]
  have add (x y : Space A I) : act' (x+y) = act' x + act' y := by
    obtain ⟨t,u,v,hx,hy⟩ : ∃ t : Radius, ∃ u v : Stage A I t, insert t u = x ∧ insert t v = y := by
      rcases le_total (r x).r (r y).r with ht|ht
      · exact ⟨r x,f x,squeezeStage A I ht (f y),hf x,hf y⟩
      · exact ⟨r y,squeezeStage A I ht (f x),f y,hf x,hf y⟩
    rw [← hx, ← hy, ← map_add, apply, apply, apply]
    simp only [act,map_add]
  have smul (c : ℂ_[2]) (x : Space A I) : act' (c • x) = c • act' x := by
    obtain ⟨t,v,rfl⟩ := stage_exists x
    rw [← map_smul, apply, apply]
    simp only [act,map_smul]
  refine ⟨⟨⟨act',add⟩,smul⟩,fun t => ⟨s t,U t,fun x => (apply t x).symm⟩,?_⟩
  exact fun a u => (apply ⟨2,by norm_num⟩ (enter _ (atom a u))).trans (h _ a u)

theorem extends_exists {F : Poly A I →ₗ[ℂ_[2]] Poly B J} (hF : TameMap F) :
    ∃ G : Space A I →ₗ[ℂ_[2]] Space B J, Regular G ∧
      ∀ f, G (embed A I f) = embed B J (F f) := by
  obtain ⟨G,hG,h⟩ := regular_columns (fun a u => embed B J (F (atom a u))) (by
    intro r
    obtain ⟨s,U,hU⟩ := stage_of_tame hF r
    exact ⟨s,U,fun a u => hU (atom a u)⟩)
  have he : G.comp (embed A I) = (embed B J).comp F := enter_atom_ext h
  exact ⟨G,hG,fun f => DFunLike.congr_fun he f⟩

variable {F G : Poly A I →ₗ[ℂ_[2]] Poly B J}

def TameMap.extend (hF : TameMap F) :
    Space A I →ₗ[ℂ_[2]] Space B J := (extends_exists hF).choose

theorem TameMap.regular (hF : TameMap F) : Regular hF.extend :=
  (extends_exists hF).choose_spec.1

@[simp] theorem TameMap.extend_embed (hF : TameMap F) (f : Poly A I) :
    hF.extend (embed A I f) = embed B J (F f) :=
  (extends_exists hF).choose_spec.2 f

theorem TameMap.extend_unique (hF : TameMap F)
    {L : Space A I →ₗ[ℂ_[2]] Space B J} (hL : Regular L)
    (h : ∀ f, L (embed A I f) = embed B J (F f)) :
    hF.extend = L :=
  hF.regular.ext hL fun a u => (hF.extend_embed (atom a u)).trans (h _).symm

theorem TameMap.extend_id (h : TameMap (LinearMap.id (M:=Poly A I) (R:=ℂ_[2]))) :
    h.extend = LinearMap.id := h.extend_unique Regular.id (fun _ => rfl)

theorem TameMap.extend_zero (h : TameMap (0 : Poly A I →ₗ[ℂ_[2]] Poly B J)) :
    h.extend = 0 := h.extend_unique Regular.zero (fun _ => (map_zero _).symm)

theorem TameMap.extend_add (hF : TameMap F) (hG : TameMap G) (h : TameMap (F+G)) :
    h.extend = hF.extend + hG.extend := by
  refine h.extend_unique (hF.regular.add hG.regular) ?_
  intro f
  rw [LinearMap.add_apply, hF.extend_embed, hG.extend_embed,LinearMap.add_apply,map_add]

theorem TameMap.extend_smul (hF : TameMap F) (c : ℂ_[2]) (h : TameMap (c • F)) :
    h.extend = c • hF.extend := by
  refine h.extend_unique (hF.regular.smul c) ?_
  intro f
  rw [LinearMap.smul_apply, hF.extend_embed, LinearMap.smul_apply,map_smul]

theorem TameMap.extend_comp [Fintype B] [Fintype K] {H : Poly B J →ₗ[ℂ_[2]] Poly C K}
    (hH : TameMap H) (hF : TameMap F) (h : TameMap (H.comp F)) :
    h.extend = hH.extend.comp hF.extend := by
  refine h.extend_unique (hH.regular.comp hF.regular) ?_
  intro f
  rw [LinearMap.comp_apply, hF.extend_embed, hH.extend_embed,LinearMap.comp_apply]


end
end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end
