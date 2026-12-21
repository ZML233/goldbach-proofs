import Conjectures.Cuts.Refutec8d516a337fe1c53232ac2a3.Metric

/- SPDX-License-Identifier: Apache-2.0

Lifting changes of the finite coordinates. Each base disk of length m
admits the same action on the mth projection. At its center this can be
combined with arbitrary homeomorphisms between subspaces of the full tree.
-/

open Set Filter Function Ordinal Cardinal Topology
open scoped Classical Ordinal Cardinal
noncomputable section
namespace BranchSpace

namespace IsoOn
variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {s t : Set A}

def conj (f : IsoOn s t) (e : B ≃ₜ A) : IsoOn (e ⁻¹' s) (e ⁻¹' t) where
  val := fun x => e.symm (f (e x))
  cont := e.symm.continuous.comp_continuousOn
    (f.cont.comp e.continuous.continuousOn (fun _ g => g))
  bij := by
    refine ⟨fun x h => ?_,fun x hx y hy h => e.injective (f.bij.injOn hx hy (e.symm.injective h)),
      fun z hz => ?_⟩
    · rw [mem_preimage,Homeomorph.apply_symm_apply]
      exact f.bij.mapsTo h
    obtain ⟨u,hu,h⟩ := f.bij.surjOn hz
    exact ⟨e.symm u,by rw [mem_preimage,e.apply_symm_apply];exact hu,
      by dsimp only; rw [e.apply_symm_apply,h,e.symm_apply_apply]⟩

theorem conj_val (f : IsoOn s t) (e : B ≃ₜ A) (z : B) :
    e (f.conj e z) = f (e z) := e.apply_symm_apply _

def ofGlob (e : A ≃ₜ B) : IsoOn (Set.univ : Set A) (Set.univ : Set B) :=
  ⟨e,e.continuous.continuousOn,bijOn_univ.mpr e.bijective⟩

def subsetIso (e : A ≃ₜ B) {s : Set A} {t : Set B} (h : ∀ x, e x ∈ t ↔ x ∈ s) :
    IsoOn s t where
  val := e
  cont := e.continuous.continuousOn
  bij := by
    refine ⟨fun z => (h z).mpr,e.injective.injOn,fun z hz => ?_⟩
    obtain ⟨x,rfl⟩ := e.surjective z
    exact ⟨x,(h x).mp hz,rfl⟩

def viaId {A : Type*} [TopologicalSpace A] {s t : Set A} (h : s = t) : IsoOn s t :=
  (IsoOn.refl s).change rfl h

end IsoOn

namespace X
variable {x y : X} {s t c d : C} {m n : ℕ} {A B : Set K} {p q : Set X}

def slice (t : C) (m : ℕ) (A : Set K) := disk t m ∩ (coord m ⁻¹' A)

theorem slice_clopen (h : IsClopen A) (t : C) (m : ℕ) : IsClopen (slice t m A) :=
  (disk_clopen _ _).inter (h.preimage (coord_cont _))

theorem slice_nonempty (h : A.Nonempty) (t : C) (m : ℕ) : (slice t m A).Nonempty := by
  obtain ⟨z,hz⟩ := h
  exact ⟨⟨t,(layers m).tip z⟩,disc_self _ _,show (layers m).down ((layers m).tip z) ∈ A by
    rw [Form.down_tip]; exact hz⟩

theorem slice_univ (t : C) (m : ℕ) : slice t m Set.univ = disk t m := by
  simp [slice]

def liftFn (m : ℕ) (f : K → K) (x : X) : X :=
  ⟨x.b,(layers m).up f x.z⟩

theorem lift_b (m : ℕ) (f : K → K) (x : X) : (liftFn m f x).b = x.b := rfl

theorem lift_coord (m : ℕ) (f : K → K) (x : X) :
    coord m (liftFn m f x) = f (coord m x) :=
  (layers m).up_down _ _

theorem lift_look (f : K → K) (h : x ∈ disk t m) :
    look t (liftFn m f x) = (layers m).up f (look t x) := by
  by_cases e : x.b = t
  · rw [look_of_eq (x := liftFn m f x) e,look_of_eq e]
    rfl
  obtain ⟨n,hn⟩ := apart_of_ne e
  rw [look_off (x := liftFn m f x) hn,look_off hn]
  exact sight_lift (hn.bound h) _ _ _

theorem lift_cont (m : ℕ) (f : IsoOn A B) :
    ContinuousOn (liftFn m f) (coord m ⁻¹' A) := by
  intro x hx
  apply converge
  · exact (b_cont.continuousWithinAt (x := x))
  change Tendsto (fun y => look x.b (liftFn m f y)) _ (𝓝 ((layers m).up f x.z))
  have h : Tendsto (look x.b) (𝓝[coord m ⁻¹' A] x) (𝓝 x.z) :=
    by simpa only [look_b] using
      ((look_cont x.b).continuousWithinAt (x := x) (s := coord m ⁻¹' A)).tendsto
  have he : ∀ᶠ y in 𝓝[coord m ⁻¹' A] x, y ∈ disk x.b m :=
    mem_nhdsWithin_of_mem_nhds (disk_nhds _ _)
  have hg : Tendsto (look x.b) (𝓝[coord m ⁻¹' A] x) (𝓝[(layers m).down ⁻¹' A] x.z) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h,?_⟩
    filter_upwards [he,self_mem_nhdsWithin] with y hy hy'
    change piAt m (look x.b y) ∈ A
    rw [pi_near hy]
    exact hy'
  have g := (layers m).up_cont f.cont f.bij.injOn _ (show x.z ∈ (layers m).down ⁻¹' A from hx)
  exact (g.tendsto.comp hg).congr' (he.mono fun y hy => (lift_look f.val hy).symm)

theorem lift_bij (t : C) (m : ℕ) (f : IsoOn A B) :
    BijOn (liftFn m f) (slice t m A) (slice t m B) := by
  have hf := (layers m).up_bij f.bij
  refine ⟨fun x h => ⟨h.1,hf.mapsTo h.2⟩,fun x hx y hy e => ?_,fun y hy => ?_⟩
  · have he : (liftFn m f x).b = (liftFn m f y).b := congrArg X.b e
    have ge : (liftFn m f x).z = (liftFn m f y).z := congrArg X.z e
    exact ext he (hf.injOn hx.2 hy.2 ge)
  obtain ⟨v,hv,e⟩ := hf.surjOn hy.2
  exact ⟨⟨y.b,v⟩,⟨hy.1,hv⟩,ext rfl e⟩

def liftDisk (t : C) (m : ℕ) (f : IsoOn A B) : IsoOn (slice t m A) (slice t m B) :=
  ⟨liftFn m f,(lift_cont m f).mono inter_subset_right,lift_bij t m f⟩

theorem liftDisk_eq (t : C) (m : ℕ) (f : IsoOn A B) (x : X) :
    liftDisk t m f x = liftFn m f x := rfl


def across (s t : C) (m : ℕ) : IsoOn (disk s m) (disk t m) :=
  IsoOn.subsetIso (translation (t-s)) (fun x => by
    have e := shift_disk (t-s) s m x
    rw [show s + (t-s) = t by abel] at e
    exact e)

def fromDisk (t : C) (m : ℕ) (e : Chart K A) : IsoOn (disk t m) (slice t m A) :=
  (liftDisk t m (IsoOn.via (Chart.whole _) e)).change (slice_univ _ _) rfl

theorem slice_iso (h : IsClopen B) (hb : B.Nonempty) (s t : C) (m : ℕ) :
    Nonempty (IsoOn (disk s m) (slice t m B)) :=
  ⟨(across s t m).trans (fromDisk t m (K.chart_of_clopen h hb).some)⟩

def fiber (t : C) : Set X := {x | x.b = t}

theorem bij_fiber {F : X → X} {f : K → K} (g : BijOn f A B)
    (a : ∀ v, X.mk t v ∈ p ↔ v ∈ A)
    (b : ∀ v, X.mk t v ∈ q ↔ v ∈ B)
    (e : ∀ v, F ⟨t,v⟩ = X.mk t (f v)) :
    BijOn F (fiber t ∩ p) (fiber t ∩ q) := by
  have h (x : X) (hx : x ∈ fiber t) : X.mk t x.z = x := ext hx.symm rfl
  have hp (x : X) (hx : x ∈ fiber t ∩ p) : x.z ∈ A :=
    (a x.z).mp (by rw [h _ hx.1];exact hx.2)
  have he (x : X) (hx : x ∈ fiber t) : F x = X.mk t (f x.z) :=
    (congrArg F (h _ hx).symm).trans (e _)
  refine ⟨fun x hx => ?_,fun x hx y hy eq => ?_,fun y hy => ?_⟩
  · rw [he _ hx.1]
    exact ⟨rfl,(b _).mpr (g.mapsTo (hp _ hx))⟩
  · rw [he _ hx.1,he _ hy.1] at eq
    exact ext ((show x.b = t from hx.1).trans (show y.b = t from hy.1).symm)
      (g.injOn (hp _ hx) (hp _ hy) (congrArg X.z eq))
  · have yb : y.z ∈ B := (b _).mp (by rw [h _ hy.1]; exact hy.2)
    obtain ⟨v,hv,hv'⟩ := g.surjOn yb
    exact ⟨⟨t,v⟩,⟨rfl,(a v).mpr hv⟩,by rw [e,hv',h _ hy.1]⟩

def Local (t : C) (p q : Set X) (F : X → X) : Prop :=
  ∀ c, c ≠ t → ∃ m, ContinuousOn F (disk c m ∩ p) ∧ BijOn F (disk c m ∩ p) (disk c m ∩ q)


namespace Local

variable {F : X → X}

theorem bij (h : Local t p q F) (hb : ∀ x, (F x).b = x.b)
    (hc : BijOn F (fiber t ∩ p) (fiber t ∩ q)) : BijOn F p q := by
  have local_part (c : C) : ∃ s : Set C, c ∈ s ∧
      BijOn F ((X.b ⁻¹' s) ∩ p) ((X.b ⁻¹' s) ∩ q) := by
    by_cases e : c = t
    · exact ⟨{t},e,hc⟩
    obtain ⟨m,_,hm⟩ := h c e
    exact ⟨disc c m,disc_self _ _,hm⟩
  refine ⟨fun x hx => ?_,fun x hx y hy he => ?_,fun y hy => ?_⟩
  · obtain ⟨s,hs,hf⟩ := local_part x.b
    exact (hf.mapsTo (show x ∈ _ from ⟨hs,hx⟩)).2
  · have e : x.b = y.b := (hb x).symm.trans ((congrArg X.b he).trans (hb y))
    obtain ⟨s,hs,hf⟩ := local_part x.b
    exact hf.injOn ⟨hs,hx⟩ ⟨show y.b ∈ s from e ▸ hs,hy⟩ he
  obtain ⟨s,hs,hf⟩ := local_part y.b
  obtain ⟨x,⟨_,hx⟩,he⟩ := hf.surjOn ⟨hs,hy⟩
  exact ⟨x,hx,he⟩

theorem cont (h : Local t p q F) (hb : ∀ x, (F x).b = x.b)
    (hc : ContinuousOn (look t ∘ F) p) : ContinuousOn F p := by
  intro x hx
  by_cases e : x.b = t
  · apply converge
    · simp only [hb]
      exact (b_cont.continuousWithinAt (s := p)).tendsto
    · have a : (F x).b = t := (hb _).trans e
      have g := (hc x hx).tendsto
      rw [comp_apply,look_of_eq a] at g
      rw [a]
      exact g
  obtain ⟨m,hm,_⟩ := h x.b e
  exact (hm x ⟨in_disk _ _,hx⟩).mono_of_mem_nhdsWithin
    (inter_mem (mem_nhdsWithin_of_mem_nhds (disk_nhds _ _)) self_mem_nhdsWithin)

def iso (h : Local t p q F) (hb : ∀ x, (F x).b = x.b)
    (hc : BijOn F (fiber t ∩ p) (fiber t ∩ q))
    (hf : ContinuousOn (look t ∘ F) p) : IsoOn p q :=
  ⟨F,h.cont hb hf,h.bij hb hc⟩

theorem of_disk {F : X → X} (f : IsoOn A B) (c : C) (m : ℕ)
    (a : disk c m ∩ p = slice c m A)
    (b : disk c m ∩ q = slice c m B)
    (e : EqOn F (liftFn m f) (disk c m ∩ p)) :
    ContinuousOn F (disk c m ∩ p) ∧ BijOn F (disk c m ∩ p) (disk c m ∩ q) := by
  let g := (liftDisk c m f).change a.symm b.symm
  exact ⟨g.cont.congr e,g.bij.congr e.symm⟩

end Local

def along (t : C) (f : K → K) (G : ℕ → C → K → K) (k : ℕ → ℕ) (x : X) : X :=
  if h : x.b = t then X.mk t (f x.z) else
    let n := (apart_of_ne h).choose
    liftFn (k n) (G n x.b) x

theorem along_b (t : C) (f : K → K) (G : ℕ → C → K → K) (k : ℕ → ℕ) (x : X) :
    (along t f G k x).b = x.b := by
  unfold along
  split
  · exact Eq.symm ‹_›
  rfl

theorem along_t (t : C) (f : K → K) (G : ℕ → C → K → K) (k : ℕ → ℕ) (z : K) :
    along t f G k ⟨t,z⟩ = X.mk t (f z) := dite_eq_left rfl

theorem along_off (f : K → K) (G : ℕ → C → K → K) (k : ℕ → ℕ) (hn : Apart t x.b n) :
    along t f G k x = liftFn (k n) (G n x.b) x := by
  rw [along,dite_eq_right hn.ne,(apart_of_ne hn.ne).choose_spec.unique hn]


def around (t : C) (f : IsoOn A B) : X → X :=
  along t f (fun n _ => (f.conj (passAt t n)).val) (fun n => n+1)

theorem around_b (t : C) (f : IsoOn A B) (x : X) : (around t f x).b = x.b :=
  along_b _ _ _ _ _

theorem around_t (t : C) (f : IsoOn A B) (v : K) :
    around t f (X.mk t v) = X.mk t (f v) :=
  along_t _ _ _ _ _

theorem around_off (f : IsoOn A B) (h : Apart t x.b n) :
    around t f x = liftFn (n+1) (f.conj (passAt t n)) x :=
  along_off _ _ _ h

theorem around_look (t : C) (f : IsoOn A B) (x : X) :
    look t (around t f x) = f (look t x) := by
  rcases x with ⟨c,v⟩
  by_cases e : c = t
  · subst c
    rw [around_t,look_center,look_center]
  obtain ⟨n,h⟩ := apart_of_ne e
  let y := X.mk c v
  change look t (around t f y) = f (look t y)
  have g : around t f y ∈ sheet t n := by
    change Apart t (around t f y).b n
    rw [around_b]
    exact h
  rw [look_sheet g,around_off (x := y) f h,lift_coord,IsoOn.conj_val,look_sheet (x := y) h]

theorem disk_slice (A : Set K) (h : Apart t c n) :
    disk c (n+1) ∩ (look t ⁻¹' A) = slice c (n+1) ((passAt t n) ⁻¹' A) := by
  ext x
  simp only [slice,mem_inter_iff,mem_preimage]
  exact and_congr_right fun hx => by rw [look_sheet (x := x) (h.move hx)]

theorem around_local (t : C) (f : IsoOn A B) :
    Local t (look t ⁻¹' A) (look t ⁻¹' B) (around t f) := by
  intro c hc
  obtain ⟨n,h⟩ := apart_of_ne hc
  exact ⟨n+1,Local.of_disk (f.conj (passAt t n)) _ _ (disk_slice _ h) (disk_slice _ h)
    (fun _ hx => around_off f (h.move hx.1))⟩

def applyCenter (t : C) (f : IsoOn A B) :
    IsoOn (look t ⁻¹' A) (look t ⁻¹' B) :=
  (around_local t f).iso (around_b _ _)
    (bij_fiber f.bij (fun _ => by rw [mem_preimage,look_center]) (fun _ => by rw [mem_preimage,look_center]) (around_t _ _))
    ((f.cont.comp (look_cont t).continuousOn (fun _ h => h)).congr fun x _ => around_look t f x)

theorem applyCenter_eq (t : C) (f : IsoOn A B) (x : X) :
    applyCenter t f x = around t f x := rfl

def centerHomeo (t : C) (f : K ≃ₜ K) : X ≃ₜ X :=
  ((applyCenter t (IsoOn.ofGlob f)).change preimage_univ preimage_univ).toHomeo

theorem centerHomeo_t (t : C) (f : K ≃ₜ K) (x : K) :
    centerHomeo t f ⟨t,x⟩ = X.mk t (f x) := around_t t (IsoOn.ofGlob f) x

theorem restrict_disk {F : X → X} (h : BijOn F p q) (e : ∀ x, (F x).b = x.b) (c : C) (m : ℕ) :
    BijOn F (disk c m ∩ p) (disk c m ∩ q) := by
  have h' (x : X) : F x ∈ disk c m ↔ x ∈ disk c m := by
    rw [disk,mem_preimage,e,mem_preimage]
  refine ⟨fun x hx => ⟨(h' x).mpr hx.1,h.mapsTo hx.2⟩,h.injOn.mono inter_subset_right,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := h.surjOn hz.2
  exact ⟨x,⟨(h' x).mp hz.1,hx⟩,rfl⟩

def applyDisk (t : C) (m : ℕ) (f : IsoOn A B) :
    IsoOn (disk t m ∩ (look t ⁻¹' A)) (disk t m ∩ (look t ⁻¹' B)) :=
  ⟨_,(applyCenter t f).cont.mono inter_subset_right,
    restrict_disk (applyCenter t f).bij (around_b t f) t m⟩

def intoDisk (t : C) (m : ℕ) (e : Chart K A) :
    IsoOn (disk t m ∩ (look t ⁻¹' A)) (disk t m) :=
  (applyDisk t m (IsoOn.via e (Chart.whole _))).change rfl (by rw [preimage_univ,inter_univ])

theorem change_disk (t c : C) (m : ℕ) (e : Chart K A) (g : Chart K B) :
    Nonempty (IsoOn (disk t m ∩ (look t ⁻¹' A)) (slice c m B)) :=
  ⟨((intoDisk t m e).trans (across t c m)).trans (fromDisk c m g)⟩

end X
end BranchSpace

