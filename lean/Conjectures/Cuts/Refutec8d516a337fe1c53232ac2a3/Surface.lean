import Conjectures.Cuts.Refutec8d516a337fe1c53232ac2a3.Pairing

/- SPDX-License-Identifier: Apache-2.0

The topology over the ternary Cantor group. Near the fiber over b only
the base coordinate and the view at b are needed for convergence.
-/

open Set Filter Function Ordinal Cardinal Topology
open scoped Classical Ordinal Cardinal
noncomputable section
namespace BranchSpace

def disc (t : C) (n : ℕ) : Set C := {b | ∀ i < n, b i = t i}

def Apart (t b : C) (n : ℕ) := b ∈ disc t n ∧ b n ≠ t n

def shell (t : C) (n : ℕ) : Set C := {b | Apart t b n}

section Cantor

variable {b c d t : C} {n m : ℕ}

theorem disc_self (t : C) (n : ℕ) : t ∈ disc t n := fun _ _ => rfl

theorem disc_symm (h : b ∈ disc t n) : t ∈ disc b n := fun i hi => (h i hi).symm

theorem disc_trans (h : b ∈ disc t n) (g : c ∈ disc b n) : c ∈ disc t n :=
  fun i hi => (g i hi).trans (h _ hi)

theorem disc_eq (h : b ∈ disc t n) : disc b n = disc t n :=
  Set.Subset.antisymm (fun _ => disc_trans h) (fun _ => disc_trans (disc_symm h))

theorem disc_mono (t : C) (h : m ≤ n) : disc t n ⊆ disc t m :=
  fun _ g _ hi => g _ (hi.trans_le h)

theorem disc_succ (t b : C) (n : ℕ) :
    b ∈ disc t (n+1) ↔ b ∈ disc t n ∧ b n = t n := by
  refine ⟨fun h => ⟨disc_mono _ (Nat.le_succ _) h,h n (Nat.lt_succ_self _)⟩,?_⟩
  intro h i hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|g
  · exact h.2
  exact h.1 i g

theorem disc_clopen (t : C) (n : ℕ) : IsClopen (disc t n) := by
  have e : disc t n = ⋂ i ∈ Finset.range n, (fun b : C => b i) ⁻¹' {t i} := by
    ext x
    simp [disc]
  rw [e]
  exact isClopen_biInter_finset fun i _ => (isClopen_discrete _).preimage (continuous_apply i)

theorem disc_nhds (t : C) (n : ℕ) : disc t n ∈ 𝓝 t :=
  (disc_clopen t n).2.mem_nhds (disc_self _ _)

theorem disc_add (d : C) : b+d ∈ disc (t+d) n ↔ b ∈ disc t n := by
  simp [disc,Pi.add_apply]

theorem shell_clopen (t : C) (n : ℕ) : IsClopen (shell t n) := by
  have e : shell t n = disc t n ∩ (disc t (n+1))ᶜ := by
    ext b
    simp only [shell,Apart,mem_ofPred_eq,mem_inter_iff,mem_compl_iff,disc_succ]
    tauto
  rw [e]
  exact (disc_clopen _ _).inter (disc_clopen _ _).compl

theorem Apart.ne (h : Apart t b n) : b ≠ t := fun e => h.2 (congrFun e _)

theorem Apart.bound (h : Apart t b n) (g : b ∈ disc t m) : m ≤ n :=
  le_of_not_gt fun e => h.2 (g _ e)

theorem Apart.disc_iff (h : Apart t b n) (m : ℕ) : b ∈ disc t m ↔ m ≤ n :=
  ⟨h.bound,fun l => disc_mono _ l h.1⟩

theorem Apart.unique (h : Apart t b n) (g : Apart t b m) : n = m :=
  le_antisymm (g.bound h.1) (h.bound g.1)

theorem Apart.move (h : Apart t b n) (g : c ∈ disc b (n+1)) : Apart t c n :=
  ⟨disc_trans h.1 (disc_mono _ (Nat.le_succ _) g),
    fun he => h.2 ((g n (Nat.lt_succ_self n)).symm.trans he)⟩

theorem Apart.add (h : Apart t b n) (d : C) : Apart (t+d) (b+d) n :=
  ⟨(disc_add _).mpr h.1,fun e => h.2 (add_right_cancel
    (show b n + d n = t n + d n from e))⟩

theorem apart_of_ne (h : b ≠ t) : ∃ n, Apart t b n := by
  have e : ∃ n, b n ≠ t n := by simpa only [Function.ne_iff] using h
  exact ⟨Nat.find e,fun _ hi => not_not.mp (Nat.find_min e hi),Nat.find_spec e⟩

def off (t : C) (n : ℕ) := Function.update t n (t n+1)

theorem off_apart (t : C) (n : ℕ) : Apart t (off t n) n := by
  constructor
  · exact fun i hi => Function.update_of_ne hi.ne _ _
  · simp [off]

theorem disc_shell (h : Apart t b n) : disc b (n+2) ⊆ shell t n :=
  fun _ g => h.move (disc_mono b (Nat.le_succ _) g)

theorem tendsto_disc {A : Type*} {F : Filter A} {f : A → C}
    (h : ∀ n, ∀ᶠ i in F, f i ∈ disc t n) : Tendsto f F (𝓝 t) :=
  tendsto_pi_nhds.mpr fun n => tendsto_nhds_of_eventually_eq
    ((h (n+1)).mono fun _ g => g n (Nat.lt_succ_self _))

end Cantor

structure X where
  b : C
  z : K

namespace X

variable {x y : X} {b₁ t c d : C} {m n : ℕ}

instance : Inhabited X := ⟨⟨0,K.base⟩⟩

instance : Small.{0} X := by
  refine small_of_injective (f := fun x : X => (x.b,x.z)) ?_
  rintro ⟨_,_⟩ ⟨_,_⟩ h
  exact X.mk.injEq _ _ _ _ ▸ Prod.mk.inj h

theorem ext (e : x.b = y.b) (g : x.z = y.z) : x = y := by
  cases x; cases y; congr

def look (t : C) (x : X) : K :=
  if h : x.b = t then x.z else sight t (apart_of_ne h).choose x.z

theorem look_b (x : X) : look x.b x = x.z := dite_eq_left rfl

theorem look_center (t : C) (z : K) : look t ⟨t,z⟩ = z := look_b _

theorem look_of_eq (e : x.b = t) : look t x = x.z := e ▸ look_b _

theorem look_off (h : Apart t x.b n) : look t x = sight t n x.z := by
  rw [look,dite_eq_right h.ne,((apart_of_ne h.ne).choose_spec).unique h]

theorem pi_near (g : x.b ∈ disc t m) : piAt m (look t x) = piAt m x.z := by
  by_cases e : x.b = t
  · rw [look_of_eq e]
  obtain ⟨n,h⟩ := apart_of_ne e
  rw [look_off h,sight_pi (h.bound g)]

theorem look_near (h : Apart t b₁ n) (g : x.b ∈ disc b₁ (n+1)) :
    look t x = sight t n (look b₁ x) := by
  rw [look_off (h.move g),sight,sight,pi_near g]

def tests (x : X) : C × (C → K) := (x.b,fun t => look t x)

instance : TopologicalSpace X := TopologicalSpace.induced tests inferInstance

theorem inducing : IsInducing tests := ⟨rfl⟩

theorem embedding : IsEmbedding tests := by
  refine ⟨inducing,fun x y h => ?_⟩
  have e : x.b = y.b := congrArg Prod.fst h
  have g : look x.b x = look x.b y := congrFun (congrArg Prod.snd h) _
  rw [look_b,e,look_b] at g
  exact ext e g

instance : T2Space X := embedding.t2Space

theorem b_cont : Continuous X.b := continuous_fst.comp inducing.continuous
theorem look_cont (t : C) : Continuous (look t) :=
  (continuous_apply t).comp (continuous_snd.comp inducing.continuous)


theorem tendsto_b {A : Type*} {l : Filter A} {f : A → X}
    (h : Tendsto f l (𝓝 x)) : Tendsto (fun i => (f i).b) l (𝓝 x.b) :=
  (b_cont.tendsto _).comp h

theorem tendsto_look {A : Type*} {l : Filter A} {f : A → X}
    (t : C) (h : Tendsto f l (𝓝 x)) :
    Tendsto (fun i => look t (f i)) l (𝓝 (look t x)) :=
  ((look_cont t).tendsto _).comp h

theorem converge {A : Type*} {l : Filter A} {f : A → X}
    (h : Tendsto (fun i => (f i).b) l (𝓝 x.b))
    (g : Tendsto (fun i => look x.b (f i)) l (𝓝 x.z)) :
    Tendsto f l (𝓝 x) := by
  apply inducing.tendsto_nhds_iff.mpr
  refine h.prodMk_nhds (tendsto_pi_nhds.mpr ?_)
  intro t
  by_cases e : x.b = t
  · subst t
    rwa [look_b]
  obtain ⟨n,hn⟩ := apart_of_ne e
  rw [look_off hn]
  exact ((sight_cont t n).tendsto _ |>.comp g).congr'
    ((h.eventually_mem (disc_nhds _ (n+1))).mono fun i hi => (look_near hn hi).symm)

instance : CompactSpace X := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.mpr fun F _ => ?_⟩
  let t := (F.map X.b).lim
  let v := (F.map (look t)).lim
  refine ⟨⟨t,v⟩,mem_univ _,?_⟩
  rw [← Filter.map_id (f := (F : Filter X))]
  exact converge (f := id) (tendsto_map_lim _ _) (tendsto_map_lim _ _)

theorem fiber_cont (t : C) : Continuous (fun v => X.mk t v) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  exact converge (x := ⟨t,v⟩) (f := fun z => ⟨t,z⟩) tendsto_const_nhds
    (tendsto_id.congr' (Eventually.of_forall fun i => (look_center t i).symm))

theorem not_first : ¬FirstCountableTopology X := by
  intro h
  have e : Injective (fun v => X.mk 0 v) := fun u v g => congrArg X.z g
  exact K.not_first ((fiber_cont 0).isClosedEmbedding e).isEmbedding.firstCountableTopology

def coord (n : ℕ) (x : X) : K := piAt n x.z

theorem coord_cont (n : ℕ) : Continuous (coord n) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  refine ((pi_cont n).comp (look_cont x.b)).continuousAt.congr ?_
  have h := b_cont.continuousAt (x := x)
  exact (h.eventually_mem (disc_nhds x.b n)).mono fun _ hg => pi_near hg

def disk (t : C) (n : ℕ) := X.b ⁻¹' disc t n

theorem disk_clopen (t : C) (n : ℕ) : IsClopen (disk t n) :=
  (disc_clopen t n).preimage b_cont

theorem disk_nhds (x : X) (n : ℕ) : disk x.b n ∈ 𝓝 x :=
  (disk_clopen _ _).2.mem_nhds (disc_self _ _)

theorem in_disk (x : X) (n : ℕ) : x ∈ disk x.b n := disc_self _ _

def sheet (t : C) (n : ℕ) := X.b ⁻¹' shell t n

theorem sheet_clopen (t : C) (n : ℕ) : IsClopen (sheet t n) :=
  (shell_clopen t n).preimage b_cont

theorem look_sheet (h : x ∈ sheet t n) : look t x = passAt t n (coord (n+1) x) :=
  look_off h


def shift (d : C) (x : X) : X := ⟨x.b+d,K.T d x.z⟩

theorem shift_inv (d : C) (x : X) : shift (-d) (shift d x) = x := by
  apply ext
  · exact add_neg_cancel_right _ _
  exact K.T_neg d _

theorem shift_look (d t : C) (x : X) : look (t+d) (shift d x) = K.T d (look t x) := by
  by_cases e : x.b = t
  · rw [look_of_eq e,look_of_eq (show (shift d x).b = t+d from congrArg (· + d) e)]
    rfl
  obtain ⟨n,h⟩ := apart_of_ne e
  rw [look_off (x := shift d x) (h.add d),look_off h]
  exact sight_T _ _ _ _

theorem shift_cont (d : C) : Continuous (shift d) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply converge
  · exact (b_cont.add continuous_const).tendsto x
  have g := ((K.T d).continuous.comp (look_cont x.b)).tendsto x
  rw [comp_apply,look_b] at g
  exact g.congr' (Eventually.of_forall fun _ => (shift_look _ _ _).symm)

def translation (d : C) : X ≃ₜ X where
  toFun := shift d
  invFun := shift (-d)
  left_inv := shift_inv d
  right_inv := fun x => by simpa only [neg_neg] using shift_inv (-d) x
  continuous_toFun := shift_cont d
  continuous_invFun := shift_cont _

theorem shift_coord (d : C) (n : ℕ) (x : X) :
    coord n (shift d x) = K.T d (coord n x) := pi_T n d x.z

theorem shift_disk (d t : C) (n : ℕ) (x : X) :
    shift d x ∈ disk (t+d) n ↔ x ∈ disk t n :=
  disc_add _

theorem shrink_disk {t : C} {z : K} {A : ℕ → Set X}
    (hn : ∀ n, (A n).Nonempty)
    (hd : ∀ n, A n ⊆ disk t n)
    (hs : Shrinks z (fun n => look t '' (A n))) :
    Shrinks (X.mk t z) A := by
  refine shrinks_of_select hn fun f hf => ?_
  apply converge
  · apply tendsto_disc
    intro n
    rw [Nat.cofinite_eq_atTop]
    exact (eventually_ge_atTop n).mono fun i hi => disc_mono _ hi (hd i (hf i))
  intro U hu
  exact (hs U hu).mono fun i g => g ⟨_,hf i,rfl⟩

theorem open_at_center {A : Set K} {v : K} (h : A ∈ 𝓝 v) (t : C) (n : ℕ) :
    disk t n ∩ (look t ⁻¹' A) ∈ 𝓝 (X.mk t v) :=
  inter_mem (disk_nhds _ _) ((look_cont t).continuousAt.preimage_mem_nhds
    (by rw [look_center];exact h))

theorem closure_visit {s : Set X} {v : K} {A : Set K}
    (h : X.mk t v ∈ closure s) (out : t ∉ X.b '' s)
    (hA : A ∈ 𝓝 v) (m : ℕ) :
    ∃ x ∈ s, ∃ n ≥ m, sight t n x.z ∈ A := by
  obtain ⟨x,⟨hd,hx⟩,hs⟩ :=
    mem_closure_iff_nhds.mp h _ (open_at_center hA t m)
  have he : x.b ≠ t := fun g => out ⟨_,hs,g⟩
  obtain ⟨n,hn⟩ := apart_of_ne he
  exact ⟨x,hs,n,hn.bound hd,by rw [← look_off hn]; exact hx⟩

end X
end BranchSpace

