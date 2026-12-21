import Conjectures.MathEncyclopedia.SerrePositiveModules.Complex

-- SPDX-License-Identifier: Apache-2.0
namespace SerrePositiveModulesAux

section
/-! A split simplicial model for a complex. Label a summand by the set of
nonconstant edges in a simplex. Edge numbers start at one. -/
noncomputable section
open Function Finset Finsupp
universe u
namespace Serre.Ch.DK
variable {R : Type u} [CommRing R] (X : Ch R)

abbrev Word := Finset ℕ
abbrev D := Word →₀ X.V

def down (i a : ℕ) : ℕ := if a ≤ i then a else a - 1
def skip (i a : ℕ) : ℕ := if a ≤ i then a else a + 1
@[simp] lemma down_zero (i) : down i 0 = 0 := ite_eq_left (Nat.zero_le _)
@[simp] lemma skip_zero (i) : skip i 0 = 0 := ite_eq_left (Nat.zero_le _)

def im (f : ℕ → ℕ) (s : Word) := (s.image f).erase 0
lemma im_mem {f : ℕ → ℕ} {s : Word} {a : ℕ} :
    a ∈ im f s ↔ a ≠ 0 ∧ ∃ b ∈ s, f b = a := by simp [im]

lemma im_comp {f g : ℕ → ℕ} (hf : f 0 = 0) (s : Word) :
    im f (im g s) = im (f ∘ g) s := by
  ext a
  simp only [im_mem,Function.comp_apply]
  constructor
  · rintro ⟨h,b,⟨_,c,hc,rfl⟩,e⟩
    exact ⟨h,c,hc,e⟩
  · rintro ⟨h,c,hc,e⟩
    exact ⟨h,g c,⟨fun h' => h (by rw [←e,h',hf]),c,hc,rfl⟩,e⟩

def act (f : ℕ → ℕ) : Module.End R (D X) :=
  Finsupp.lsum R fun s =>
    if (s.image f).card = s.card then
      (lsingle (im f s)).comp (if 0 ∈ s.image f then X.d else LinearMap.id)
    else 0

lemma act_single (f : ℕ → ℕ) (s : Word) (x : X.V) :
    act X f (single s x) =
    if (s.image f).card = s.card then
      single (im f s) (if 0 ∈ s.image f then X.d x else x)
    else 0 := by
  rw [act,lsum_single]
  split <;> [split <;> rfl; rfl]

lemma card_comp (f g : ℕ → ℕ) (s : Word) :
    (s.image (f ∘ g)).card = s.card ↔
    (s.image g).card = s.card ∧ ((s.image g).image f).card = (s.image g).card := by
  rw [← image_image]
  have : ((s.image g).image f).card ≤ (s.image g).card := card_image_le
  have : (s.image g).card ≤ s.card := card_image_le
  omega

lemma act_comp {f g : ℕ → ℕ} (hf : f 0 = 0) :
    (act X f).comp (act X g) = act X (f ∘ g) := by
  apply Finsupp.lhom_ext
  intro s x
  rw [LinearMap.comp_apply,act_single,act_single]
  simp only [card_comp]
  by_cases h : (s.image g).card = s.card
  case neg => rw [ite_eq_right h, map_zero,ite_eq_right (by simp [h])]
  rw [ite_eq_left h]; simp only [and_iff_right h]; rw [act_single,im_comp hf,←image_image]
  by_cases hz : 0 ∈ s.image g
  case neg =>
    have e : im g s = s.image g := erase_eq_of_notMem hz
    rw [e,ite_eq_right hz]
  have hi : s.image g = insert 0 (im g s) := (insert_erase hz).symm
  have he := congrArg (fun v : Word => v.image f) hi
  simp only [image_insert,hf] at he
  rw [ite_eq_left hz,he,ite_eq_left (mem_insert_self _ _)]
  have hc : (s.image g).card = (im g s).card + 1 := (card_erase_add_one hz).symm
  rw [hc]
  by_cases hy : 0 ∈ (im g s).image f
  · have : ((im g s).image f).card ≤ (im g s).card := card_image_le
    rw [ite_eq_left hy,X.dd,single_zero,insert_eq_of_mem hy,ite_eq_right
      (show ¬ ((im g s).image f).card = (im g s).card + 1 by omega)]
    simp
  simp only [card_insert_of_notMem hy, Nat.add_right_cancel_iff,ite_eq_right hy]

abbrev face (i : ℕ) := act X (down i)
abbrev degeneracy (i : ℕ) := act X (skip i)
abbrev valid := act X id

lemma faces {i j : ℕ} (h : i < j) :
    (face X i).comp (face X j) = (face X (j-1)).comp (face X i) := by
  rw [act_comp _ (down_zero i),act_comp _ (down_zero (j-1))]
  congr 1
  funext a
  simp only [Function.comp_apply,down]
  split_ifs <;> omega

lemma face_skip (i j : ℕ) :
    (face X i).comp (degeneracy X j) =
      if i < j then (degeneracy X (j-1)).comp (face X i)
      else if j+1 < i then (degeneracy X j).comp (face X (i-1))
      else valid X := by
  rw [act_comp _ (down_zero i)]
  split_ifs <;> simp only [degeneracy,face,valid,act_comp _ (skip_zero _)] <;>
    congr 1 <;> funext a <;> simp only [Function.comp_apply,id,down,skip] <;>
    split_ifs <;> omega

lemma skip_inj (i) : Injective (skip i) := by
  intro a b
  simp only [skip]
  split_ifs <;> omega
lemma degeneracy_single (i : ℕ) (s : Word) (hs : 0 ∉ s) (x : X.V) :
    degeneracy X i (single s x) = single (s.image (skip i)) x := by
  have hz : 0 ∉ s.image (skip i) := by
    rintro h
    obtain ⟨a,ha,e⟩ := mem_image.mp h
    exact hs ((skip_inj i (e.trans (skip_zero i).symm)) ▸ ha)
  rw [act_single,ite_eq_left (card_image_of_injective _ (skip_inj i)),ite_eq_right hz,im,
    erase_eq_of_notMem hz]

end Serre.Ch.DK
end
end

section
noncomputable section
open Function Finset Finsupp
universe u
namespace Serre.Ch.DK
variable {R : Type u} [CommRing R] (X : Ch R) (r : ℕ)

abbrev W := ⋀[R]^r (D X)
def w (s : Fin r → Word) (x : Fin r → X.V) : W X r :=
  exteriorPower.ιMulti R r fun i => single (s i) (x i)
lemma w_zero (s : Fin r → Word) (x : Fin r → X.V) (i : Fin r) (hi : x i = 0) :
    w X r s x = 0 :=
  (exteriorPower.ιMulti R r).map_coord_zero i (by rw [hi,single_zero])

lemma wind (P : W X r → Prop) (h0 : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hc : ∀ c : R, ∀ x, P x → P (c • x))
    (hw : ∀ s x, P (w X r s x)) (z : W X r) : P z := by
  let B : Set (D X) := {x | ∃ s : Word, ∃ y : X.V, x = single s y}
  have hb : Submodule.span R B = ⊤ := by
    refine top_unique fun x _ => Finsupp.induction_linear (motive:=fun y => y ∈ Submodule.span R B)
      x (Submodule.zero_mem _) (fun _ _ a b => Submodule.add_mem _ a b)
      (fun i y => Submodule.subset_span ⟨i,y,rfl⟩)
  have hz := (exteriorPower.ιMulti_span_of_span R r _ hb).ge (Submodule.mem_top : z ∈ ⊤)
  refine Submodule.span_induction (p:=fun x _ => P x) ?_ h0
    (fun x y _ _ => ha x y) (fun c x _ => hc c x) hz
  rintro _ ⟨f,hf,rfl⟩
  have h (i : Fin r) : ∃ s : Word, ∃ y : X.V, f i = single s y := hf ⟨i,rfl⟩
  choose s x he using h
  rw [funext he]; exact hw s x

lemma wext {N : Type*} [AddCommGroup N] [Module R N]
    {f g : W X r →ₗ[R] N} (h : ∀ s x, f (w X r s x) = g (w X r s x)) :
    f = g := by
  apply LinearMap.ext
  exact wind X r _ (by simp)
    (by intros; simp_all only [map_add]) (by intros; simp_all only [map_smul]) h

def reg (s : Word) : Module.End R X.V :=
  if 0 ∈ s then 0 else X.p s.card
def allowed (s : Fin r → Word) (x : Fin r → X.V) : Prop :=
  ∀ i, 0 ∉ s i ∧ X.At (s i).card (x i)

def raw : Module.End R (D X) := Finsupp.lsum R fun s =>
  (lsingle s).comp (reg X s)
abbrev clean := exteriorPower.map r (raw X)

lemma clean_w (s : Fin r → Word) (x : Fin r → X.V) :
    clean X r (w X r s x) = w X r s (fun i => reg X (s i) (x i)) := by
  simp only [w,clean,exteriorPower.map_apply_ιMulti,Function.comp_def,raw,
    Finsupp.lsum_single,LinearMap.comp_apply,Finsupp.lsingle_apply]

lemma clean_ok {s : Fin r → Word} {x} (h : allowed X r s x) :
    clean X r (w X r s x) = w X r s x := by
  rw [clean_w]
  congr 1
  ext i
  rw [reg,ite_eq_right (h i).1]; exact (h i).2

lemma clean_ind (P : W X r → Prop) (h0 : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hc : ∀ c : R, ∀ x, P x → P (c • x))
    (hw : ∀ s x, allowed X r s x → P (w X r s x)) (z : W X r) : P (clean X r z) := by
  refine wind X r (fun y => P (clean X r y)) (by simpa only [map_zero])
    (fun a b h k => by rw [map_add]; exact ha _ _ h k)
    (fun c a h => by rw [map_smul]; exact hc _ _ h) ?_ z
  intro s x
  rw [clean_w]
  by_cases h : ∀ i, 0 ∉ s i
  · apply hw
    exact fun i => ⟨h i,by rw [reg,ite_eq_right (h i)]; exact X.at_p _ _⟩
  push Not at h
  obtain ⟨i,hi⟩ := h
  rw [w_zero _ _ _ _ i (by simp [reg,hi])]
  exact h0

def cover (s : Fin r → Word) := univ.biUnion s
lemma cover_mem (s : Fin r → Word) (a : ℕ) : a ∈ cover r s ↔ ∃ i, a ∈ s i := by simp [cover]
def seg (n : ℕ) := Icc 1 n
lemma seg_mem (n a : ℕ) : a ∈ seg n ↔ 1 ≤ a ∧ a ≤ n := mem_Icc
lemma seg_card (n : ℕ) : (seg n).card = n := by simp [seg]
lemma seg_inj : Injective seg := fun _ _ h => by simpa only [seg_card] using congrArg card h

def omitD (p : Word → Prop) [DecidablePred p] : Module.End R (D X) :=
  Finsupp.lsum R fun s => if p s then lsingle s else 0
abbrev omitW (p : Word → Prop) [DecidablePred p] := exteriorPower.map r (omitD X p)
lemma omit_w (p : Word → Prop) [DecidablePred p] (s : Fin r → Word) (x : Fin r → X.V) :
    omitW X r p (w X r s x) = if ∀ i, p (s i) then w X r s x else 0 := by
  rw [w,omitW,exteriorPower.map_apply_ιMulti]
  split
  · next h => simp only [Function.comp_def,omitD,lsum_single,ite_eq_left (h _),lsingle_apply]
  · next h =>
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact (exteriorPower.ιMulti R r).map_coord_zero i (by simp [omitD,hi])

def need : ℕ → Module.End R (W X r)
  | 0 => LinearMap.id
  | n+1 => (LinearMap.id - omitW X r (fun s => n+1 ∉ s)).comp (need n)

lemma need_w (n) (s : Fin r → Word) (x : Fin r → X.V) :
    need X r n (w X r s x) = if seg n ⊆ cover r s then w X r s x else 0 := by
  induction n with
  | zero => simp [need,seg]
  | succ n ih =>
    have he : seg (n+1) ⊆ cover r s ↔ seg n ⊆ cover r s ∧ n+1 ∈ cover r s := by
      rw [show seg (n+1) = insert (n+1) (seg n) by ext; simp only [seg_mem,mem_insert]; omega,
        insert_subset_iff,and_comm]
    rw [need,LinearMap.comp_apply,ih]
    simp only [he,cover_mem]
    split <;> simp_all only [false_and,ite_false,map_zero,LinearMap.sub_apply,LinearMap.id_apply,omit_w]
    split <;> simp_all

def pr (n : ℕ) := (need X r n).comp (omitW X r (fun s => s ⊆ seg n))
lemma pr_w (n) (s : Fin r → Word) (x : Fin r → X.V) :
    pr X r n (w X r s x) = if cover r s = seg n then w X r s x else 0 := by
  have h : (∀ i, s i ⊆ seg n) ↔ cover r s ⊆ seg n := by
    simp [cover,biUnion_subset_iff_forall_subset]
  rw [pr,LinearMap.comp_apply,omit_w]
  simp only [h]
  split
  · next h' => simp only [need_w,Subset.antisymm_iff,h',true_and]
  · next h' => rw [map_zero,ite_eq_right (fun e => h' e.le)]

end Serre.Ch.DK
end
end

section
noncomputable section
open Function Finset Finsupp
universe u
namespace Serre.Ch.DK
variable {R : Type u} [CommRing R] (X : Ch R) (r : ℕ)

def P (n : ℕ) := (pr X r n).comp (clean X r)
lemma P_w (n) {s : Fin r → Word} {x} (h : allowed X r s x) :
    P X r n (w X r s x) = if cover r s = seg n then w X r s x else 0 := by
  rw [P,LinearMap.comp_apply,clean_ok _ _ h,pr_w]

lemma P_ind (n : ℕ) (Q : W X r → Prop) (h0 : Q 0) (ha : ∀ x y, Q x → Q y → Q (x+y))
    (hc : ∀ c : R, ∀ x, Q x → Q (c • x))
    (hw : ∀ s x, allowed X r s x → cover r s = seg n → Q (w X r s x))
    (z : W X r) : Q (P X r n z) := by
  unfold P
  refine clean_ind X r (fun y => Q (pr X r n y)) (by simpa only [map_zero])
    (fun a b h k => by rw [map_add]; exact ha _ _ h k)
    (fun c a h => by rw [map_smul]; exact hc _ _ h) ?_ z
  intro s x he
  rw [pr_w]; split
  · exact hw s x he ‹_›
  · exact h0

lemma p_ext (n) {A : Type*} [AddCommGroup A] [Module R A] (f g : W X r →ₗ[R] A)
    (h : ∀ s x, allowed X r s x → cover r s = seg n → f (w X r s x) = g (w X r s x))
    (z : W X r) : f (P X r n z) = g (P X r n z) :=
  P_ind X r n (fun t => f t = g t) (by simp) (fun _ _ a b => by rw [map_add,map_add,a,b])
    (fun _ _ a => by rw [map_smul,map_smul,a]) h z

lemma pp (m n) (z : W X r) : P X r m (P X r n z) = if m = n then P X r n z else 0 := by
  refine P_ind X r n (fun t => P X r m t = if m = n then t else 0) (by simp)
    (by intros; split_ifs at * <;> simp_all) (by intros; split_ifs at * <;> simp_all) ?_ z
  intro s x h e
  rw [P_w _ _ _ h,e]
  simp only [seg_inj.eq_iff,eq_comm (a:=n)]

lemma high (n) (h : r * X.top < n) (z : W X r) : P X r n z = 0 := by
  refine P_ind X r n (fun t => t=0) rfl (by intros; simp_all) (by intros; simp_all) ?_ z
  intro s x hs he
  by_cases ht : ∀ i, (s i).card ≤ X.top
  · have hc := card_biUnion_le_card_mul univ s X.top (fun i _ => ht i)
    rw [← show cover r s = univ.biUnion s from rfl,he,seg_card,card_univ,Fintype.card_fin] at hc
    omega
  push Not at ht
  obtain ⟨i,hi⟩ := ht
  exact w_zero X r s x i ((hs i).2.high hi)

abbrev aw (f : ℕ → ℕ) := exteriorPower.map r (act X f)
abbrev fw (i) := aw X r (down i)
lemma aw_comp {f g : ℕ → ℕ} (hf : f 0 = 0) :
    (aw X r f).comp (aw X r g) = aw X r (f ∘ g) := by
  rw [aw,aw,←exteriorPower.map_comp,act_comp _ hf]
lemma fw_faces (i j : ℕ) (h : i < j) :
    (fw X r i).comp (fw X r j) = (fw X r (j-1)).comp (fw X r i) := by
  unfold fw aw
  rw [← exteriorPower.map_comp,← exteriorPower.map_comp,faces X h]

lemma im_cover (s : Fin r → Word) (f) :
    cover r (fun i => im f (s i)) = im f (cover r s) := by
  ext a
  simp only [cover_mem,im_mem]
  constructor
  · rintro ⟨i,h,b,hb,e⟩; exact ⟨h,b,⟨i,hb⟩,e⟩
  · rintro ⟨h,b,⟨i,hb⟩,e⟩; exact ⟨i,h,b,hb,e⟩

lemma aw_w (f) {s : Fin r → Word} {x} (h : allowed X r s x) :
    ∃ y, allowed X r (fun i => im f (s i)) y ∧
      aw X r f (w X r s x) = w X r (fun i => im f (s i)) y := by
  let y (i : Fin r) : X.V := if ((s i).image f).card = (s i).card then
    if 0 ∈ (s i).image f then X.d (x i) else x i else 0
  refine ⟨y,fun i => ⟨notMem_erase _ _,?_⟩,?_⟩
  · unfold y im; dsimp only
    split
    · next h' =>
      split
      · next h'' => rw [card_erase_of_mem h'',h']; exact (h i).2.d_pred
      · next h'' => rw [erase_eq_of_notMem h'',h']; exact (h i).2
    · exact X.at_zero _
  rw [aw,w,w,exteriorPower.map_apply_ιMulti]
  congr 1
  funext i
  rw [Function.comp_apply,act_single]
  unfold y
  split <;> simp

lemma down_seg {i n : ℕ} (h : i < n) : im (down i) (seg n) = seg (n-1) := by
  ext a
  simp only [im_mem,seg_mem,down]
  constructor
  · rintro ⟨_,b,_,he⟩; split at he <;> omega
  · intro ha
    by_cases hh : a ≤ i
    · exact ⟨by omega,a,by omega,ite_eq_left hh⟩
    exact ⟨by omega,a+1,by omega,by split <;> omega⟩

lemma fw_P (n i) (h : i < n) (z : W X r) :
    P X r (n-1) (fw X r i (P X r n z)) = fw X r i (P X r n z) := by
  refine p_ext X r n ((P X r (n-1)).comp (fw X r i)) (fw X r i) ?_ z
  intro s x hs he
  obtain ⟨y,hy,hf⟩ := aw_w X r (down i) hs
  rw [LinearMap.comp_apply,hf,P_w _ _ _ hy,im_cover,he,down_seg h,ite_eq_left rfl]

def bd (n : ℕ) : Module.End R (W X r) := ∑ i ∈ range n, (-1 : R)^i • fw X r i

lemma bd_P (n) (z : W X r) :
    P X r (n-1) (bd X r n (P X r n z)) = bd X r n (P X r n z) := by
  simp only [bd,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  exact sum_congr rfl fun i hi => by rw [fw_P X r _ _ (mem_range.mp hi)]

lemma bd_succ (n) : bd X r (n+1) = bd X r n + (-1 : R)^n • fw X r n :=
  sum_range_succ _ _

lemma bdfw (n) (z : W X r) :
    bd X r n (fw X r n z) = fw X r (n-1) (bd X r n z) := by
  simp only [bd,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  exact sum_congr rfl fun i hi => by rw [← LinearMap.comp_apply,fw_faces _ _ i n (mem_range.mp hi)]; rfl

lemma bdbd (n) (z : W X r) : bd X r n (bd X r (n+1) z) = 0 := by
  induction n with
  | zero => simp [bd]
  | succ n ih =>
    rw [bd_succ _ _ (n+1),LinearMap.add_apply,map_add,LinearMap.smul_apply,map_smul,
      bdfw,bd_succ _ _ n,LinearMap.add_apply,LinearMap.smul_apply,pow_succ,mul_neg_one]
    simp only [bd_succ _ _ n] at ih
    simp only [Nat.add_sub_cancel,ih,zero_add]
    rw [← add_smul,add_neg_cancel,zero_smul]

end Serre.Ch.DK
end
end

section
noncomputable section
open Function Finset
universe u
namespace Serre.Ch
variable {R : Type u} [CommRing R] {A : Type u} [AddCommGroup A] [Module R A]

structure Pieces (N : ℕ) (p d : ℕ → Module.End R A) : Prop where
  pp : ∀ i j x, p i (p j x) = if i = j then p j x else 0
  high : ∀ i, N < i → ∀ x, p i x = 0
  dd : ∀ i x, d i (d (i+1) x) = 0
  dp : ∀ i x, p (i-1) (d i (p i x)) = d i (p i x)
  dz : ∀ x, d 0 x = 0

namespace Pieces
variable {N : ℕ} {p d : ℕ → Module.End R A}
def allp (N : ℕ) (p : ℕ → Module.End R A) := ∑ i ∈ range (N+1), p i
def alld (N : ℕ) (p d : ℕ → Module.End R A) := ∑ i ∈ range (N+1), (d i).comp (p i)

variable (h : Pieces N p d)
include h
lemma ind (P : A → Prop) (h0 : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hi : ∀ i x, P (p i x)) (x : A) : P (allp N p x) := by
  rw [allp,LinearMap.sum_apply]
  exact sum_induction _ _ (by intros; apply ha <;> assumption) h0 fun i _ => hi i x

lemma sum_p {M : Type*} [AddCommGroup M] [Module R M] (f : ℕ → A →ₗ[R] M) (i : ℕ) (x : A) :
    (∑ j ∈ range (N+1), f j (p j (p i x))) = f i (p i x) := by
  by_cases hi : N < i
  · simp [h.high i hi]
  rw [sum_eq_single_of_mem i (mem_range.mpr (by omega)),h.pp,ite_eq_left rfl]
  intro j _ he
  rw [h.pp,ite_eq_right he,map_zero]

lemma fix (i) (x : A) : allp N p (p i x) = p i x := by
  rw [allp,LinearMap.sum_apply]; exact h.sum_p (fun _ => LinearMap.id) i x

lemma fixed (x : LinearMap.range (allp N p)) : allp N p x.val = x.val := by
  obtain ⟨x,he⟩ := x.property
  rw [← he]
  exact h.ind (fun y => allp N p y = y) (map_zero _) (fun _ _ a b => by rw [map_add,a,b]) h.fix x

lemma diff (i) (x : A) : alld N p d (p i x) = d i (p i x) := by
  rw [alld,LinearMap.sum_apply]; exact h.sum_p d i x

lemma stable (x : A) : allp N p (alld N p d x) = alld N p d x := by
  simp only [alld,LinearMap.sum_apply,LinearMap.comp_apply,map_sum]
  refine sum_congr rfl fun i _ => ?_
  exact (congrArg _ (h.dp i x).symm).trans ((h.fix _ _).trans (h.dp i x))

lemma square (x : A) : alld N p d (alld N p d x) = 0 := by
  conv => lhs; rhs; rw [alld,LinearMap.sum_apply]
  rw [map_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [LinearMap.comp_apply,← h.dp i x,h.diff,h.dp]
  cases i with
  | zero => rw [h.dz]
  | succ i => exact h.dd _ _

lemma step (i) (x : A) : alld N p d (p (i+1) x) = p i (alld N p d x) := by
  rw [h.diff,alld,LinearMap.sum_apply,map_sum]
  by_cases hi : N < i+1
  · rw [h.high _ hi,map_zero]
    symm
    refine sum_eq_zero fun j hj => ?_
    rw [mem_range] at hj
    rw [LinearMap.comp_apply]
    cases j with
    | zero => rw [h.dz,map_zero]
    | succ j => rw [←h.dp (j+1),h.pp,ite_eq_right (by omega)]
  rw [sum_eq_single_of_mem (i+1) (mem_range.mpr (by omega)),LinearMap.comp_apply]
  · exact (h.dp (i+1) x).symm
  intro j _ hj
  rw [LinearMap.comp_apply]
  cases j with
  | zero => rw [h.dz,map_zero]
  | succ j => rw [←h.dp (j+1),h.pp,ite_eq_right (by omega)]

variable [Module.Projective R A] [Module.Finite R (LinearMap.range (allp N p))]
lemma projective : Module.Projective R (LinearMap.range (allp N p)) :=
  Module.Projective.of_split _ (LinearMap.rangeRestrict (allp N p))
    (show (allp N p).rangeRestrict.comp (LinearMap.range (allp N p)).subtype = LinearMap.id
      from LinearMap.ext fun x => Subtype.ext (h.fixed x))

abbrev obj (h : Pieces N p d) : Ch R where
  V := LinearMap.range (allp N p)
  proj := h.projective
  top := N
  p i := (p i).codRestrict _ (fun x => ⟨p i x,h.fix i x⟩) ∘ₗ (LinearMap.range (allp N p)).subtype
  d := (alld N p d).codRestrict _ (fun x => ⟨_,h.stable x⟩) ∘ₗ
    (LinearMap.range (allp N p)).subtype
  pp i j x := by
    apply Subtype.ext
    change p i (p j x.val) = _
    rw [h.pp]; split <;> rfl
  total x := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact (LinearMap.sum_apply _ _ _).symm.trans (h.fixed x)
  dd x := Subtype.ext (h.square x.val)
  dz x := Subtype.ext ((h.diff _ x.val).trans (h.dz _))
  ds i x := Subtype.ext (h.step i x.val)
end Pieces
end Serre.Ch
end
end

section
noncomputable section
open Function Finset Finsupp
universe u
namespace Serre.Ch.DK
variable {R : Type u} [CommRing R] (X : Ch R) (r : ℕ)

lemma pieces : Pieces (r * X.top) (P X r) (bd X r) :=
  ⟨pp X r,high X r,bdbd X r,bd_P X r,fun _ => by simp [bd]⟩
abbrev big := Pieces.allp (r * X.top) (P X r)
abbrev Tot := LinearMap.range (big X r)

lemma projective_wedge {M : Type u} [AddCommGroup M] [Module R M] [h : Module.Projective R M] :
    Module.Projective R (⋀[R]^r M) := by
  obtain ⟨N,_,_,_,i,s,hsi⟩ := Module.Projective.iff_split.mp h
  letI := Module.addCommMonoidToAddCommGroup R (M := N)
  apply Module.Projective.of_split (exteriorPower.map r i) (exteriorPower.map r s)
  rw [← exteriorPower.map_comp,hsi,exteriorPower.map_id]

instance : Module.Projective R (W X r) := projective_wedge r

lemma gen_ind (Q : W X r → Prop) (h0 : Q 0) (ha : ∀ x y, Q x → Q y → Q (x+y))
    (hc : ∀ c : R, ∀ x, Q x → Q (c • x))
    (hw : ∀ n s x, allowed X r s x → cover r s = seg n → Q (w X r s x))
    (z : Tot X r) : Q z.val := by
  obtain ⟨v,hv⟩ := z.property
  rw [←hv]
  exact (pieces X r).ind Q h0 ha (fun n => P_ind X r n Q h0 ha hc (hw n)) _

lemma cover_bound {n} {s : Fin r → Word} (he : cover r s = seg n) (i : Fin r) :
    s i ⊆ seg n := by
  rw [←he]; exact fun a ha => (cover_mem _ _ _).mpr ⟨i,ha⟩

instance : Module.Finite R (Tot X r) := by
  let N := r * X.top
  let I := ((seg N).powerset : Set Word)
  let B := Finsupp.supported X.V R I
  let e : B ≃ₗ[R] (I →₀ X.V) := Finsupp.supportedEquivFinsupp I
  have : Finite I := by unfold I; infer_instance
  have : Module.Finite R B := Module.Finite.equiv e.symm
  let f := (big X r).rangeRestrict.comp (exteriorPower.map r B.subtype)
  apply Module.Finite.of_surjective f
  rintro ⟨z,y,rfl⟩
  have h : big X r y ∈ LinearMap.range (exteriorPower.map r B.subtype) := by
    apply (pieces X r).ind _ (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
    intro n t
    by_cases hn : N < n
    · rw [high X r _ hn]; exact Submodule.zero_mem _
    refine P_ind X r n _ (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
      (fun a _ => Submodule.smul_mem _ a) ?_ t
    intro s x hs he
    have hmem (i) : single (s i) (x i) ∈ B := by
      apply Finsupp.single_mem_supported
      apply mem_powerset.mpr
      exact (cover_bound r he i).trans fun a ha => by
        rw [seg_mem] at *
        omega
    refine ⟨exteriorPower.ιMulti R r (fun i => (⟨_,hmem i⟩ : B)),?_⟩
    rw [exteriorPower.map_apply_ιMulti]; rfl
  obtain ⟨b,hb⟩ := h
  refine ⟨b,Subtype.ext ?_⟩
  change big X r (exteriorPower.map r B.subtype b) = _
  rw [hb]; exact (pieces X r).fixed ⟨_,y,rfl⟩

abbrev lam := (pieces X r).obj
abbrev inc : (lam X r).V →ₗ[R] W X r := (Tot X r).subtype
abbrev tot : W X r →ₗ[R] (lam X r).V := (big X r).rangeRestrict
lemma inc_inj : Injective (inc X r) := Subtype.val_injective

lemma inc_p (i) (x) : inc X r ((lam X r).p i x) = P X r i (inc X r x) := rfl
lemma inc_tot (x) : inc X r (tot X r x) = big X r x := rfl
lemma tot_inc (x) : tot X r (inc X r x) = x := Subtype.ext ((pieces X r).fixed x)

lemma inc_d {i} {x} (h : (lam X r).At i x) :
    inc X r ((lam X r).d x) = bd X r i (inc X r x) := by
  have he : P X r i (inc X r x) = inc X r x := congrArg (inc X r) h
  have ht := (pieces X r).diff i (inc X r x)
  rw [he] at ht; exact ht

lemma at_eq {n} {x : (lam X r).V} :
    (lam X r).At n x ↔ P X r n (inc X r x) = inc X r x :=
  (inc_inj X r).eq_iff.symm

lemma lamind (Q : W X r → Prop) (h0 : Q 0) (ha : ∀ x y, Q x → Q y → Q (x+y))
    (hc : ∀ c : R, ∀ x, Q x → Q (c • x))
    {n x} (h : (lam X r).At n x)
    (hw : ∀ s z, allowed X r s z → cover r s = seg n → Q (w X r s z)) : Q (inc X r x) :=
  (at_eq X r |>.mp h) ▸ P_ind X r n Q h0 ha hc hw (inc X r x)

end Serre.Ch.DK
end
end

section
noncomputable section
open Function Finset Finsupp
universe u
namespace Serre.Ch.DK
variable {R : Type u} [CommRing R] {X Y Z : Ch R} (r : ℕ)

structure Grade (X Y : Ch R) (f : X.V →ₗ[R] Y.V) : Prop where
  preserves : ∀ i x, X.At i x → Y.At i (f x)
lemma grade {f} (hf : X.Map Y f) : Grade X Y f := ⟨hf.deg⟩
abbrev extD (f : X.V →ₗ[R] Y.V) : D X →ₗ[R] D Y := mapRange.linearMap f
abbrev extW (f : X.V →ₗ[R] Y.V) : W X r →ₗ[R] W Y r := exteriorPower.map r (extD f)

variable {f : X.V →ₗ[R] Y.V} {g : Y.V →ₗ[R] Z.V}
lemma extD_w (f : X.V →ₗ[R] Y.V) (s : Word) (x : X.V) :
    extD f (single s x) = single s (f x) := by
  change mapRange f (map_zero f) (single s x) = _
  simp
lemma extW_w (f : X.V →ₗ[R] Y.V) (s x) :
    extW r f (w X r s x) = w Y r s (f ∘ x) := by
  unfold w extW
  rw [exteriorPower.map_apply_ιMulti]
  congr 1; funext i; exact extD_w f _ _

lemma extD_act (hf : X.Map Y f) (p) :
    (extD f).comp (act X p) = (act Y p).comp (extD f) := by
  apply Finsupp.lhom_ext
  intro s x
  simp only [LinearMap.comp_apply,extD_w,act_single]
  split_ifs <;> simp only [extD_w,hf.comm,map_zero]

lemma extW_bd (hf : X.Map Y f) (n) (z) :
    extW r f (bd X r n z) = bd Y r n (extW r f z) := by
  simp only [bd,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  refine sum_congr rfl (fun i _ => congrArg _ ?_)
  rw [← LinearMap.comp_apply,← LinearMap.comp_apply (fw Y r _)]
  unfold extW fw aw
  rw [← exteriorPower.map_comp,←exteriorPower.map_comp,extD_act hf]

lemma extW_comp (f : X.V →ₗ[R] Y.V) (g : Y.V →ₗ[R] Z.V) (x) :
    extW r g (extW r f x) = extW r (g.comp f) x := by
  rw [← LinearMap.comp_apply,extW,extW,←exteriorPower.map_comp]
  exact congrArg (fun h : D X →ₗ[R] D Z => exteriorPower.map r h x)
    (mapRange.linearMap_comp _ _).symm
lemma extW_id (x : W X r) : extW r (LinearMap.id (R:=R) (M:=X.V)) x = x := by
  rw [extW,extD,mapRange.linearMap_id,exteriorPower.map_id]; rfl

def emap (f : X.V →ₗ[R] Y.V) := (tot Y r).comp ((extW r f).comp (inc X r))
lemma inc_emap (h : Grade X Y f) (z) :
    inc Y r (emap r f z) = extW r f (inc X r z) := by
  change big Y r (extW r f z.val) = extW r f z.val
  refine gen_ind X r (fun x => big Y r (extW r f x) = extW r f x) (by simp)
    (by intros; simp_all only [map_add]) (by intros; simp_all only [map_smul]) ?_ z
  intro n s x hs he
  have hv : allowed Y r s (f ∘ x) := fun i => ⟨(hs i).1,h.preserves _ _ (hs i).2⟩
  rw [extW_w]
  have hy : P Y r n (w Y r s (f ∘ x)) = w Y r s (f ∘ x) := by rw [P_w _ _ _ hv,ite_eq_left he]
  exact (congrArg _ hy.symm).trans (((pieces Y r).fix _ _).trans hy)

lemma extW_P (h : Grade X Y f) {n} {z} (hz : P X r n z = z) :
    P Y r n (extW r f z) = extW r f z := by
  rw [←hz]
  refine p_ext X r n ((P Y r n).comp (extW r f)) (extW r f) ?_ z
  intro s x hs he
  have hv : allowed Y r s (f ∘ x) := fun i => ⟨(hs i).1,h.preserves _ _ (hs i).2⟩
  rw [LinearMap.comp_apply,extW_w,P_w _ _ _ hv,ite_eq_left he]

lemma Grade.emap (h : Grade X Y f) : Grade (lam X r) (lam Y r) (DK.emap r f) := by
  constructor
  intro n z hz
  rw [at_eq,inc_emap _ h]
  exact extW_P _ h ((at_eq _ _).mp hz)

lemma map_lam (hf : X.Map Y f) : (lam X r).Map (lam Y r) (emap r f) := by
  refine ⟨((grade hf).emap r).preserves, fun x => inc_inj Y r ?_⟩
  refine (lam X r).induction (fun t => inc Y r ((lam Y r).d (emap r f t)) =
    inc Y r (emap r f ((lam X r).d t))) (by simp) (by intros; simp_all only [map_add]) ?_ x
  intro n z hz
  rw [inc_d _ _ (((grade hf).emap r).preserves _ _ hz),
    inc_emap r (grade hf),inc_emap r (grade hf),inc_d _ _ hz,extW_bd _ hf]

lemma emap_id (x : (lam X r).V) : emap r (LinearMap.id (R:=R) (M:=X.V)) x = x := by
  rw [emap,LinearMap.comp_apply,LinearMap.comp_apply,extW_id,tot_inc]

lemma emap_comp (hf : Grade X Y f) (hg : Grade Y Z g) (x) :
    emap r g (emap r f x) = emap r (g.comp f) x := by
  apply inc_inj Z r
  have h : Grade X Z (g.comp f) := ⟨fun i a ha => hg.preserves i _ (hf.preserves i a ha)⟩
  rw [inc_emap r hg,inc_emap r hf,inc_emap r h,extW_comp]

end Serre.Ch.DK
end
end

section
noncomputable section
open Function Finset Finsupp
universe u
namespace Serre.Ch.DK
variable {R : Type u} [CommRing R] {X : Ch R}

structure Retraction (X : Ch R) where
  g : Module.End R X.V
  k : Module.End R X.V
  chain : X.Map X g
  degree : ∀ n x, X.At n x → X.At (n+1) (k x)
  contra : ∀ x, X.d (k x) + k (X.d x) = x - g x
  gk : ∀ x, g (k x) = 0
  kg : ∀ x, k (g x) = 0

lemma valid_l (f) : (valid X).comp (act X f) = act X f :=
  act_comp X (f:=id) rfl
lemma valid_r {f} (hf : f 0 = 0) : (act X f).comp (valid X) = act X f :=
  act_comp X hf
lemma valid_single (s) (hs : 0 ∉ s) (x : X.V) :
    valid X (single s x) = single s x := by
  simp [valid,act_single,im,hs,erase_eq_of_notMem]

lemma ext_valid {f g : Module.End R (D X)}
    (hf : f.comp (valid X) = f) (hg : g.comp (valid X) = g)
    (h : ∀ s, 0 ∉ s → ∀ x, f (single s x) = g (single s x)) : f = g := by
  rw [←hf,←hg]
  apply Finsupp.lhom_ext
  intro s x
  simp only [LinearMap.comp_apply,valid,act_single,image_id,ite_true]
  exact h _ (notMem_erase _ _) _

def rise (s : Word) := s.image Nat.succ
lemma rise_card (s) : (rise s).card = s.card := card_image_of_injective _ Nat.succ_injective
@[simp] lemma rise_pos (s) : 0 ∉ rise s := by simp [rise]
lemma rise_one {s} (hs : 0 ∉ s) : 1 ∉ rise s := by simpa [rise]
lemma rise_dn (s) : (rise s).image (down 0) = s := by
  rw [rise,image_image,show down 0 ∘ Nat.succ = id by funext a; simp [down],image_id]
lemma rise_up (s i) : (rise s).image (down (i+1)) = rise (s.image (down i)) := by
  rw [rise,rise,image_image,image_image]
  congr 1
  funext a
  simp only [Function.comp_apply,down]
  split_ifs <;> omega

namespace Retraction
variable (c : Retraction X)

def aux : Module.End R (D X) :=
  Finsupp.lsum R fun s =>
    (lsingle (insert 1 (rise s))).comp c.k + (lsingle (rise s)).comp (c.k.comp X.d)
def extra := c.aux.comp (valid X)

lemma extra_valid : c.extra.comp (valid X) = c.extra := by
  rw [extra,LinearMap.comp_assoc,valid_l]
lemma extra_single (s) (hs : 0 ∉ s) (x : X.V) :
    c.extra (single s x) = single (insert 1 (rise s)) (c.k x) +
      single (rise s) (c.k (X.d x)) := by
  rw [extra,LinearMap.comp_apply,valid_single s hs,aux,lsum_single]; rfl
lemma valid_extra : (valid X).comp c.extra = c.extra := by
  refine ext_valid (by rw [LinearMap.comp_assoc,c.extra_valid]) c.extra_valid ?_
  intro s hs x
  simp only [LinearMap.comp_apply,c.extra_single s hs,map_add,
    valid_single (insert 1 (rise s)) (by simp),valid_single _ (rise_pos s)]
lemma zero_extra : (face X 0).comp c.extra = valid X - (extD c.g).comp (valid X) := by
  refine ext_valid (by rw [LinearMap.comp_assoc,c.extra_valid])
    (by rw [LinearMap.sub_comp,LinearMap.comp_assoc,valid_l]) ?_
  intro s hs x
  simp only [LinearMap.comp_apply,c.extra_single s hs,map_add,face,act_single,
    image_insert,show down 0 1 = 0 from rfl,rise_dn,card_insert_of_notMem hs,
    card_insert_of_notMem (rise_one hs),rise_card,im,mem_insert_self,ite_true,ite_eq_right hs,
    erase_insert hs,erase_eq_of_notMem hs,←Finsupp.single_add,c.contra,
    LinearMap.sub_apply,valid_single _ hs,extD_w,Finsupp.single_sub]

lemma step_extra (i) : (face X (i+1)).comp c.extra = c.extra.comp (face X i) := by
  refine ext_valid (by rw [LinearMap.comp_assoc,c.extra_valid])
    (by rw [LinearMap.comp_assoc,valid_r (down_zero i)]) ?_
  intro s hs x
  simp only [LinearMap.comp_apply,c.extra_single s hs,map_add,face,act_single,
    image_insert,show down (i+1) 1 = 1 by simp [down],rise_up,
    card_insert_of_notMem (rise_one hs),rise_card,im,rise_pos,
    show 0 ∉ insert 1 (rise (s.image (down i))) by simp, ite_false,
    erase_eq_of_notMem (show 0 ∉ insert 1 (rise (s.image (down i))) by simp),
    erase_eq_of_notMem (rise_pos _)]
  let t := s.image (down i)
  by_cases h : 0 ∈ t
  · have e : rise t = insert 1 (rise (t.erase 0)) := by
      conv => lhs; rw [←insert_erase h,rise,image_insert]
      rfl
    have e1 : (insert 1 (rise t)).card ≠ s.card + 1 := by
      rw [insert_eq_of_mem (by rw [e]; simp),rise_card]
      have : t.card ≤ s.card := card_image_le
      omega
    change (if (insert 1 (rise t)).card = s.card+1 then _ else _) + _ = _
    rw [ite_eq_right e1,zero_add]
    simp only [show s.image (down i) = t from rfl,ite_eq_left h]
    split
    · rw [c.extra_single _ (notMem_erase _ _),X.dd,map_zero,single_zero,add_zero,e]
    · simp
  · have h1 := rise_one h
    simp only [show s.image (down i) = t from rfl,card_insert_of_notMem h1,rise_card,
      Nat.add_right_cancel_iff,ite_eq_right h,erase_eq_of_notMem h]
    split
    · rw [c.extra_single t h]
    · simp

lemma kill_left : (extD c.g).comp c.extra = 0 := by
  refine ext_valid (by rw [LinearMap.comp_assoc,c.extra_valid]) (by simp) ?_
  intro s hs x
  simp only [LinearMap.comp_apply,c.extra_single s hs,map_add,extD_w,c.gk,single_zero,zero_add,LinearMap.zero_apply]
lemma kill_right : c.extra.comp (extD c.g) = 0 := by
  refine ext_valid (by
    rw [LinearMap.comp_assoc,extD_act c.chain,←LinearMap.comp_assoc,c.extra_valid]) (by simp) ?_
  intro s hs x
  simp [c.extra_single s hs,c.kg,c.chain.comm]

end Retraction
end Serre.Ch.DK
end
end

section
noncomputable section
open Function Finset Finsupp
universe u
namespace Serre.Ch.DK
variable {R : Type u} [CommRing R] {X : Ch R}

namespace Retraction
variable (c : Retraction X)
def U : ℕ → Module.End R (D X)
  | 0 => c.extra
  | j+1 => c.extra.comp ((U j).comp (face X 0))

def H (j : ℕ) : Module.End R (D X) := (degeneracy X j).comp (extD c.g) + c.U j

lemma step (i v) : face X (i+1) (c.extra v) = c.extra (face X i v) :=
  LinearMap.congr_fun (c.step_extra i) v
lemma first (v) : face X 0 (c.extra v) = valid X v - extD c.g (valid X v) :=
  LinearMap.congr_fun c.zero_extra v
lemma f0 (i v) : face X i (face X 0 v) = face X 0 (face X (i+1) v) :=
  LinearMap.congr_fun (faces X (Nat.zero_lt_succ i)).symm v

lemma first_u (j v) : face X 0 (c.U (j+1) v) = c.U j (face X 0 v) := by
  have a : (valid X).comp (c.U j) = c.U j := by
    cases j <;> simp only [U,←LinearMap.comp_assoc,c.valid_extra]
  have b : (extD c.g).comp (c.U j) = 0 := by
    cases j <;> simp only [U,←LinearMap.comp_assoc,c.kill_left,LinearMap.zero_comp]
  rw [U,LinearMap.comp_apply,LinearMap.comp_apply,c.first,←LinearMap.comp_apply (valid X),a,
    ←LinearMap.comp_apply (extD c.g),b,LinearMap.zero_apply,sub_zero]

lemma early_u {i j : ℕ} (hi : i ≤ j) (v) :
    face X i (c.U (j+1) v) = c.U j (face X i v) := by
  induction j generalizing i v with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hi; exact c.first_u 0 v
  | succ j ih =>
    cases i with
    | zero => exact c.first_u _ _
    | succ i =>
      rw [U,LinearMap.comp_apply,LinearMap.comp_apply,c.step,ih (by omega), f0,U]
      rfl
lemma mid_u (j : ℕ) (v) :
    face X (j+1) (c.U (j+1) v) = face X (j+1) (c.U j v) := by
  induction j generalizing v with
  | zero =>
    simp only [U,LinearMap.comp_apply,c.step,c.first,map_sub]
    rw [←LinearMap.comp_apply c.extra (extD c.g),c.kill_right,LinearMap.zero_apply,sub_zero,
      ← LinearMap.comp_apply (valid X),valid_l]
  | succ j ih =>
    rw [U,LinearMap.comp_apply,LinearMap.comp_apply,c.step,ih,U,LinearMap.comp_apply,
      LinearMap.comp_apply,c.step]
lemma late_u {i j : ℕ} (hi : j < i) (v) :
    face X (i+1) (c.U j v) = c.U j (face X i v) := by
  induction j generalizing i v with
  | zero => exact c.step i v
  | succ j ih =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    simp only [U,LinearMap.comp_apply,c.step,ih (show j < i by omega)]
    rw [f0]

lemma first_h : (face X 0).comp (c.H 0) = valid X := by
  rw [H,LinearMap.comp_add,← LinearMap.comp_assoc,face_skip,ite_eq_right (by decide),ite_eq_right (by decide),
    U,c.zero_extra,←extD_act c.chain]
  abel
lemma early_h {i j : ℕ} (hi : i ≤ j) :
    (face X i).comp (c.H (j+1)) = (c.H j).comp (face X i) := by
  rw [H,H,LinearMap.comp_add,LinearMap.add_comp,← LinearMap.comp_assoc,face_skip,
    ite_eq_left (show i < j+1 by omega),Nat.add_sub_cancel,LinearMap.comp_assoc,
    LinearMap.comp_assoc,extD_act c.chain]
  exact congrArg _ (LinearMap.ext (c.early_u hi))
lemma mid_h (j : ℕ) :
    (face X (j+1)).comp (c.H (j+1)) = (face X (j+1)).comp (c.H j) := by
  simp only [H,LinearMap.comp_add,← LinearMap.comp_assoc,face_skip,lt_self_iff_false,
    Nat.not_succ_lt_self,ite_false]
  exact congrArg _ (LinearMap.ext (c.mid_u j))
lemma late_h {i j : ℕ} (hi : j < i) :
    (face X (i+1)).comp (c.H j) = (c.H j).comp (face X i) := by
  rw [H,LinearMap.comp_add,LinearMap.add_comp,←LinearMap.comp_assoc,face_skip,
    ite_eq_right (show ¬i+1 < j by omega),ite_eq_left (show j+1 < i+1 by omega),
    Nat.add_sub_cancel,LinearMap.comp_assoc,LinearMap.comp_assoc,extD_act c.chain]
  exact congrArg _ (LinearMap.ext (c.late_u hi))

variable (r : ℕ)
abbrev HW (j : ℕ) := exteriorPower.map r (c.H j)
lemma first_w (z) : fw X r 0 (c.HW r 0 z) = aw X r id z := by
  rw [←LinearMap.comp_apply,fw,aw,HW,←exteriorPower.map_comp,c.first_h]
lemma early_w {i j : ℕ} (hi : i ≤ j) (z) :
    fw X r i (c.HW r (j+1) z) = c.HW r j (fw X r i z) := by
  rw [←LinearMap.comp_apply,←LinearMap.comp_apply (c.HW r j)]
  unfold fw aw HW
  rw [←exteriorPower.map_comp,←exteriorPower.map_comp,c.early_h hi]
lemma mid_w (j z) :
    fw X r (j+1) (c.HW r (j+1) z) = fw X r (j+1) (c.HW r j z) := by
  rw [←LinearMap.comp_apply,←LinearMap.comp_apply (fw X r _)]
  unfold fw aw HW
  rw [←exteriorPower.map_comp,←exteriorPower.map_comp,c.mid_h]
lemma late_w {i j : ℕ} (hi : j < i) (z) :
    fw X r (i+1) (c.HW r j z) = c.HW r j (fw X r i z) := by
  rw [←LinearMap.comp_apply,←LinearMap.comp_apply (c.HW r j)]
  unfold fw aw HW
  rw [←exteriorPower.map_comp,←exteriorPower.map_comp,c.late_h hi]

def K (n : ℕ) : Module.End R (W X r) := ∑ j ∈ range n, (-1 : R)^j • c.HW r j
lemma K_succ (n) : c.K r (n+1) = c.K r n + (-1 : R)^n • c.HW r n := sum_range_succ _ _

lemma K_late (n z) : fw X r (n+1) (c.K r n z) = c.K r n (fw X r n z) := by
  simp only [K,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  exact sum_congr rfl fun j hj => by rw [c.late_w r (mem_range.mp hj)]

lemma K_early (n z) : bd X r (n+1) (c.HW r (n+1) z) = c.HW r n (bd X r (n+1) z) := by
  simp only [bd,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  exact sum_congr rfl fun i hi => by rw [c.early_w r (Nat.le_of_lt_succ (mem_range.mp hi))]

lemma sq_sign (n : ℕ) (z : W X r) : (-1:R)^n • ((-1:R)^n • z) = z := by
  rw [smul_smul,←mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]

lemma prism (n z) :
    bd X r (n+1) (c.K r (n+1) z) + c.K r n (bd X r n z) = aw X r id z := by
  induction n with
  | zero =>
    simp only [K,bd,zero_add,range_zero,sum_empty,range_one,sum_singleton,pow_zero,one_smul,
      LinearMap.zero_apply,add_zero,c.first_w]
  | succ n ih =>
    have e : bd X r (n+2) (c.HW r (n+1) z) = c.HW r n (bd X r (n+1) z) +
        (-1:R)^(n+1) • fw X r (n+1) (c.HW r n z) := by
      rw [bd_succ _ _ (n+1),LinearMap.add_apply,LinearMap.smul_apply,c.K_early,c.mid_w]
    have h : fw X r (n+1) (c.K r (n+1) z) = c.K r n (fw X r n z) +
        (-1:R)^n • fw X r (n+1) (c.HW r n z) := by
      rw [c.K_succ r n,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,c.K_late]
    rw [c.K_succ r (n+1),LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,e,
      bd_succ _ _ (n+1),LinearMap.add_apply,LinearMap.smul_apply,h,←ih]
    simp only [c.K_succ r n,bd_succ X r n,LinearMap.add_apply,LinearMap.smul_apply,
      map_add,map_smul,smul_add,sq_sign]
    simp only [pow_succ,mul_neg_one,neg_smul,sq_sign]
    abel

end Retraction
end Serre.Ch.DK
end
end

section
noncomputable section
open Function Finset Finsupp
universe u
namespace Serre.Ch.DK
variable {R : Type u} [CommRing R] (X : Ch R) (r : ℕ)

lemma fw_last {n} {s : Fin r → Word} {x} (h : allowed X r s x) (he : cover r s = seg n)
    {a} (ha : n ≤ a) : fw X r a (w X r s x) = w X r s x := by
  unfold fw aw w
  rw [exteriorPower.map_apply_ιMulti]
  congr 1
  funext i
  have e : (s i).image (down a) = s i := by
    refine (image_congr (g:=id) ?_).trans image_id
    exact fun b hb => ite_eq_left (((seg_mem _ _).mp (cover_bound r he i hb)).2.trans ha)
  rw [Function.comp_apply,act_single,e,ite_eq_left rfl,ite_eq_right (h i).1,
    im,e,erase_eq_of_notMem (h i).1]

lemma fw_missing {k} {s : Fin r → Word} (hk : k+1 ∉ cover r s) (x) :
    fw X r k (w X r s x) = fw X r (k+1) (w X r s x) := by
  unfold fw aw w
  rw [exteriorPower.map_apply_ιMulti,exteriorPower.map_apply_ιMulti]
  congr 1
  funext i
  have e : (s i).image (down k) = (s i).image (down (k+1)) := by
    apply image_congr
    intro b hb
    have : b ≠ k+1 := fun e => hk ((cover_mem _ _ _).mpr ⟨i,e ▸ hb⟩)
    simp only [down]
    split_ifs <;> omega
  rw [Function.comp_apply,Function.comp_apply,act_single,act_single,im,im,e]

lemma down_gap {n k i} {s : Word} (hk : k ≤ n) (hm : k+1 ∉ s)
    (ib : i ≤ n+1) (hne : i ≠ k) (hne' : i ≠ k+1) : im (down i) s ≠ seg n := by
  intro he
  by_cases hi : i < k
  · have h : k ∈ im (down i) s := by rw [he,seg_mem]; omega
    obtain ⟨_,b,hb,e⟩ := im_mem.mp h
    have : b ≠ k+1 := fun r => hm (r ▸ hb)
    unfold down at e
    split at e <;> omega
  have h : k+1 ∈ im (down i) s := by rw [he,seg_mem]; omega
  obtain ⟨_,b,hb,e⟩ := im_mem.mp h
  have : b ≠ k+1 := fun r => hm (r ▸ hb)
  unfold down at e
  split at e <;> omega

lemma P_bd (n) {z : W X r} (hz : clean X r z = z) :
    P X r n (bd X r (n+2) z) = bd X r (n+1) (P X r (n+1) z) := by
  rw [←hz]
  refine clean_ind X r (fun t => P X r n (bd X r (n+2) t) =
    bd X r (n+1) (P X r (n+1) t)) (by simp)
    (by intros; simp_all only [map_add]) (by intros; simp_all only [map_smul]) ?_ z
  intro s x h
  have hf (i) (hi : im (down i) (cover r s) ≠ seg n) :
      P X r n (fw X r i (w X r s x)) = 0 := by
    obtain ⟨y,hy,ef⟩ := aw_w X r (down i) h
    rw [ef,P_w _ _ _ hy,im_cover,ite_eq_right hi]
  by_cases he : cover r s = seg (n+1)
  · have hp : P X r (n+1) (w X r s x) = w X r s x := by rw [P_w _ _ _ h,ite_eq_left he]
    have hb := bd_P X r (n+1) (w X r s x)
    rw [hp,Nat.add_sub_cancel] at hb
    rw [bd_succ X r (n+1),LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
      fw_last X r h he le_rfl,hb,hp,P_w _ _ _ h,he,ite_eq_right (by simp [seg_inj.eq_iff]),
      smul_zero,add_zero]
  rw [P_w X r _ h,ite_eq_right he,map_zero]
  simp only [bd,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  by_cases hb : cover r s ⊆ seg (n+1)
  · obtain ⟨a,ha,hm⟩ := not_subset.mp (fun H => he (Subset.antisymm hb H))
    rw [seg_mem] at ha
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
    have sub : ({k,k+1} : Finset ℕ) ⊆ range (n+2) := by
      simp only [insert_subset_iff,singleton_subset_iff,mem_range];omega
    rw [←sum_subset sub (by
      intro i hi hne
      simp only [mem_insert,mem_singleton,not_or] at hne
      rw [hf i (down_gap (by omega) hm (Nat.le_of_lt_succ (mem_range.mp hi)) hne.1 hne.2),smul_zero])]
    rw [sum_pair (show k ≠ k+1 by omega),fw_missing X r hm,pow_succ,mul_neg_one,←add_smul,add_neg_cancel,zero_smul]
  obtain ⟨a,ha,hm⟩ := not_subset.mp hb
  have hp : a ≠ 0 := by
    obtain ⟨j,hj⟩ := (cover_mem _ _ _).mp ha
    exact fun e => (h j).1 (e ▸ hj)
  rw [seg_mem] at hm
  refine sum_eq_zero fun i _ => ?_
  have e : im (down i) (cover r s) ≠ seg n := by
    intro e
    have h1 : down i a ∈ im (down i) (cover r s) :=
      im_mem.mpr ⟨by unfold down; split <;> omega, a,ha,rfl⟩
    rw [e,seg_mem] at h1
    unfold down at h1
    split at h1 <;> omega
  rw [hf _ e,smul_zero]

end Serre.Ch.DK
end
end

section
noncomputable section
open Function Finset Finsupp
universe u
namespace Serre.Ch.DK
variable {R : Type u} [CommRing R] {X : Ch R}

lemma raw_single {s} {x : X.V} (hs : 0 ∉ s) (hx : X.At s.card x) :
    raw X (single s x) = single s x := by
  rw [raw,lsum_single,LinearMap.comp_apply,reg,ite_eq_right hs,show X.p _ x = _ from hx]; rfl

lemma raw_ind (Q : D X → Prop) (h0 : Q 0) (ha : ∀ v w, Q v → Q w → Q (v+w))
    (hs : ∀ s, 0 ∉ s → ∀ x, X.At s.card x → Q (single s x)) {v} (hv : raw X v = v) :
    Q v := by
  rw [←hv]
  refine Finsupp.induction_linear (motive:=fun u => Q (raw X u)) v
    (by simpa only [map_zero]) (fun _ _ h k => by rw [map_add]; exact ha _ _ h k) ?_
  intro s x
  rw [raw,lsum_single,LinearMap.comp_apply,lsingle_apply,reg]
  split
  · rw [LinearMap.zero_apply,single_zero];exact h0
  · exact hs _ ‹_› _ (X.at_p _ _)

lemma raw_act (p) {v} (hv : raw X v = v) : raw X (act X p v) = act X p v := by
  refine raw_ind (fun z => raw X (act X p z) = act X p z) (by simp)
    (by intros; simp_all only [map_add]) ?_ hv
  intro s _ x hx
  rw [act_single]
  split
  · next h =>
    apply raw_single (notMem_erase _ _)
    split
    · next e => rw [card_erase_of_mem e,h]; exact hx.d_pred
    · next e => rw [erase_eq_of_notMem e,h]; exact hx
  · simp

lemma clean_of_raw {r} {z : W X r} (hz : clean X r z = z)
    {f : Module.End R (D X)} (hf : ∀ v, raw X v = v → raw X (f v) = f v) :
    clean X r (exteriorPower.map r f z) = exteriorPower.map r f z := by
  rw [←hz]
  refine clean_ind X r (fun t => clean X r (exteriorPower.map r f t) =
    exteriorPower.map r f t) (by simp)
    (by intros; simp_all only [map_add]) (by intros; simp_all only [map_smul]) ?_ z
  intro s x h
  unfold w clean
  rw [exteriorPower.map_apply_ιMulti,exteriorPower.map_apply_ιMulti]
  congr 1
  funext i
  exact hf _ (raw_single (h i).1 (h i).2)

lemma clean_P {r n} {z : W X r} (hz : P X r n z = z) : clean X r z = z := by
  rw [←hz]
  exact p_ext X r n (clean X r) LinearMap.id (fun _ _ h _ => clean_ok _ _ h) z

namespace Retraction
variable (c : Retraction X)
lemma raw_extra {v} (hv : raw X v = v) : raw X (c.extra v) = c.extra v := by
  refine raw_ind (fun z => raw X (c.extra z) = c.extra z) (by simp)
    (by intros; simp_all only [map_add]) ?_ hv
  intro s hs x hx
  rw [c.extra_single s hs,map_add]
  congr 1
  · apply raw_single (by simp)
    rw [card_insert_of_notMem (rise_one hs),rise_card]
    exact c.degree _ _ hx
  apply raw_single (rise_pos _)
  rw [rise_card]
  by_cases h : s.card = 0
  · rw [h] at hx ⊢; rw [hx.d_zero,map_zero]; exact X.at_zero _
  have e := c.degree _ _ hx.d_pred
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ s.card)] at e
lemma raw_U (j) {v} (hv : raw X v = v) : raw X (c.U j v) = c.U j v := by
  induction j generalizing v with
  | zero => exact c.raw_extra hv
  | succ j ih => exact c.raw_extra (ih (raw_act _ hv))
lemma raw_H (j) (v) (hv : raw X v = v) : raw X (c.H j v) = c.H j v := by
  rw [H,LinearMap.add_apply,LinearMap.comp_apply,map_add,c.raw_U _ hv]
  congr 1
  apply raw_act
  refine raw_ind (fun z => raw X (extD c.g z) = extD c.g z) (by simp)
    (by intros; simp_all only [map_add]) ?_ hv
  intro s hs x hx
  rw [extD_w]
  exact raw_single hs (c.chain.deg _ _ hx)
lemma clean_K (r n) {z} (hz : clean X r z = z) : clean X r (c.K r n z) = c.K r n z := by
  simp only [K,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  exact sum_congr rfl fun j _ => congrArg _ (clean_of_raw hz (c.raw_H j))
end Retraction

abbrev clip (X : Ch R) (n) := omitD X (fun s => s ⊆ seg n)

lemma clip_single {s} (n) (x : X.V) :
    clip X n (single s x) = if s ⊆ seg n then single s x else 0 := by
  rw [clip,omitD,lsum_single]; split <;> rfl
lemma clip_kill {s} {a n : ℕ} (ha : a ∈ s) (hn : n < a) (x : X.V) :
    clip X n (single s x) = 0 := by
  rw [clip_single,ite_eq_right (fun e => hn.not_ge ((seg_mem _ _).mp (e ha)).2)]

lemma clip_face (n) {v} (hv : raw X v = v) :
    clip X n (face X (n+1) v) = clip X n v := by
  refine raw_ind (fun z => clip X n (face X (n+1) z) = clip X n z) (by simp)
    (by intros; simp_all only [map_add]) ?_ hv
  intro s hs x _
  by_cases h : s ⊆ seg n
  · have e : s.image (down (n+1)) = s := by
      refine (image_congr (g:=id) ?_).trans image_id
      exact fun b hb => ite_eq_left (by have := (seg_mem _ _).mp (h hb); omega)
    rw [act_single,e,ite_eq_left rfl,ite_eq_right hs,im,e,erase_eq_of_notMem hs]
  obtain ⟨a,ha,he⟩ := not_subset.mp h
  have : a ≠ 0 := fun e => hs (e ▸ ha)
  rw [seg_mem] at he
  have hn : n < down (n+1) a := by unfold down; split <;> omega
  have hb : down (n+1) a ∈ im (down (n+1)) s :=
    im_mem.mpr ⟨by omega,a,ha,rfl⟩
  rw [clip_kill ha (by omega : n < a),act_single]
  split
  · exact clip_kill hb hn _
  · simp

lemma P_clip (r n) (z : W X r) : P X r n (exteriorPower.map r (clip X n) z) = P X r n z := by
  refine wind X r (fun t => P X r n (exteriorPower.map r (clip X n) t) = P X r n t)
    (by simp) (by intros; simp_all only [map_add]) (by intros; simp_all only [map_smul]) ?_ z
  intro s x
  rw [show exteriorPower.map r (clip X n) = omitW X r _ from rfl,omit_w]
  split
  · rfl
  · next h =>
    rw [map_zero,P,LinearMap.comp_apply,clean_w,pr_w,ite_eq_right (fun he => h (cover_bound r he))]

end Serre.Ch.DK
end
end

section
noncomputable section
open Function Finset Finsupp
universe u
namespace Serre.Ch.DK.Retraction
variable {R : Type u} [CommRing R] {X : Ch R} (c : Retraction X)

lemma extra_high {n a} {s : Word} (hs : 0 ∉ s) (ha : a ∈ s) (hn : n ≤ a) (x) :
    clip X n (c.extra (single s x)) = 0 := by
  have he : a+1 ∈ rise s := mem_image_of_mem _ ha
  have he' : a+1 ∈ insert 1 (rise s) := mem_insert_of_mem he
  rw [c.extra_single _ hs,map_add,clip_kill he' (by omega : n < a+1),
    clip_kill he (by omega : n < a+1),add_zero]

lemma extra_clip (n) {v} (hv : raw X v = v) :
    clip X (n+1) (c.extra (clip X n v)) = clip X (n+1) (c.extra v) := by
  refine raw_ind (fun z => clip X (n+1) (c.extra (clip X n z)) = clip X (n+1) (c.extra z))
    (by simp) (by intros; simp_all only [map_add]) ?_ hv
  intro s hs x hx
  rw [clip_single]
  split
  · rfl
  · next h =>
    obtain ⟨a,ha,he⟩ := not_subset.mp h
    have : a ≠ 0 := fun e => hs (e ▸ ha)
    rw [seg_mem] at he
    rw [map_zero,map_zero,c.extra_high hs ha (by omega : n+1 ≤ a)]

lemma U_end (n) {v} (hv : raw X v = v) : clip X n (c.U n v) = 0 := by
  induction n generalizing v with
  | zero =>
    refine raw_ind (fun z => clip X 0 (c.extra z) = 0) (by simp)
      (by intros; simp_all only [map_add,add_zero]) ?_ hv
    intro s hs x hx
    by_cases h : s.Nonempty
    · obtain ⟨a,ha⟩ := h
      exact c.extra_high hs ha (Nat.zero_le _) _
    rw [not_nonempty_iff_eq_empty.mp h,card_empty] at hx
    rw [c.extra_single s hs,hx.d_zero,map_zero,single_zero,add_zero]
    exact clip_kill (mem_insert_self 1 _) (by decide : 0 < 1) _
  | succ n ih =>
    have h := raw_act (down 0) hv
    rw [U,LinearMap.comp_apply,LinearMap.comp_apply,←c.extra_clip n (c.raw_U n h),ih h,
      map_zero,map_zero]

lemma U_high {n j} (hj : j < n) {s} (hs : 0 ∉ s) (hn : n ∈ s)
    {x} (hx : X.At s.card x) : clip X n (c.U j (single s x)) = 0 := by
  induction j generalizing n s x with
  | zero => exact c.extra_high hs hn le_rfl x
  | succ j ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have h := raw_act (down 0) (raw_single hs hx)
    rw [U,LinearMap.comp_apply,LinearMap.comp_apply,←c.extra_clip n (c.raw_U j h)]
    suffices e : clip X n (c.U j (face X 0 (single s x))) = 0 by
      rw [e,map_zero,map_zero]
    have hm : n ∈ im (down 0) s := im_mem.mpr ⟨by omega,n+1,hn,by simp [down]⟩
    rw [act_single]
    split
    · next e =>
      refine ih (by omega) (notMem_erase _ _) hm ?_
      split
      · next he => rw [card_erase_of_mem he,e];exact hx.d_pred
      · next he => rw [erase_eq_of_notMem he,e];exact hx
    · simp

lemma H_high {n j} (hj : j < n) {s} (hs : 0 ∉ s) (hn : n ∈ s)
    {x} (hx : X.At s.card x) : clip X n (face X (n+1) (c.H j (single s x))) = 0 := by
  have he : n+1 ∈ s.image (skip j) := mem_image.mpr ⟨n,hn,ite_eq_right hj.not_ge⟩
  rw [clip_face _ (c.raw_H _ _ (raw_single hs hx)),H,LinearMap.add_apply,LinearMap.comp_apply,
    extD_w,degeneracy_single _ _ _ hs,map_add,c.U_high hj hs hn hx,
    clip_kill he (by omega : n < n+1),add_zero]

lemma H_end {n} {s} (hs : 0 ∉ s) (hb : s ⊆ seg n) {x} (hx : X.At s.card x) :
    clip X n (face X (n+1) (c.H n (single s x))) = extD c.g (single s x) := by
  have h : s.image (skip n) = s := by
    refine (image_congr (g:=id) ?_).trans image_id
    exact fun b h => ite_eq_left ((seg_mem _ _).mp (hb h)).2
  rw [clip_face _ (c.raw_H _ _ (raw_single hs hx)),H,LinearMap.add_apply,LinearMap.comp_apply,
    extD_w,degeneracy_single _ _ _ hs,map_add,c.U_end n (raw_single hs hx),h,
    clip_single,ite_eq_left hb,add_zero]

variable (r : ℕ)
lemma K_high (n) {z} (hz : P X r n z = z) :
    P X r n (fw X r (n+1) (c.K r n z)) = 0 := by
  simp only [K,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  refine sum_eq_zero fun j hj => ?_
  rw [←hz,←P_clip]
  suffices ∀ y, exteriorPower.map r (clip X n) (fw X r (n+1) (c.HW r j (P X r n y))) = 0 by
    rw [this,map_zero,smul_zero]
  intro y
  refine P_ind X r n (fun t => exteriorPower.map r (clip X n) (fw X r (n+1) (c.HW r j t)) = 0)
    (by simp) (by intros; simp_all only [map_add,add_zero])
    (by intros; simp_all only [map_smul,smul_zero]) ?_ y
  intro s x h he
  have hh := mem_range.mp hj
  have hn : n ∈ cover r s := by rw [he,seg_mem];omega
  obtain ⟨i,hi⟩ := (cover_mem _ _ _).mp hn
  unfold w fw aw HW
  simp only [exteriorPower.map_apply_ιMulti]
  exact (exteriorPower.ιMulti R r).map_coord_zero i (c.H_high hh (h i).1 hi (h i).2)

lemma HW_end (n) {z} (hz : P X r n z = z) :
    P X r n (fw X r (n+1) (c.HW r n z)) = extW r c.g z := by
  rw [←P_clip]
  have ha := extW_P r (grade c.chain) hz
  refine Eq.trans (congrArg _ ?_) ha
  rw [←hz]
  refine P_ind X r n (fun t => exteriorPower.map r (clip X n) (fw X r (n+1) (c.HW r n t)) =
    extW r c.g t) (by simp) (by intros; simp_all only [map_add])
    (by intros; simp_all only [map_smul]) ?_ z
  intro s x h he
  unfold w fw aw HW extW
  simp only [exteriorPower.map_apply_ιMulti]
  congr 1
  funext i
  exact c.H_end (h i).1 (cover_bound r he i) (h i).2

lemma K_end (n) {z} (hz : P X r n z = z) :
    (-1:R)^(n+1) • P X r n (fw X r (n+1) (c.K r (n+1) z)) = -(extW r c.g z) := by
  rw [c.K_succ,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,map_add,map_smul,
    c.K_high _ _ hz,zero_add,c.HW_end _ _ hz]
  rw [pow_succ,mul_neg_one,smul_smul,neg_mul,←mul_pow,neg_mul_neg,one_mul,one_pow]
  exact neg_one_smul R _

end Serre.Ch.DK.Retraction
end
end

section
noncomputable section
open Function Finset Finsupp
universe u
namespace Serre.Ch.DK
variable {R : Type u} [CommRing R] {X Y : Ch R} (r : ℕ)

lemma aw_id {z : W X r} (hz : clean X r z = z) : aw X r id z = z := by
  rw [←hz]
  refine clean_ind X r (fun t => aw X r id t = t) (by simp)
    (by intros; simp_all only [map_add]) (by intros; simp_all only [map_smul]) ?_ z
  intro s x h
  unfold w aw
  rw [exteriorPower.map_apply_ιMulti]
  congr 1
  funext i
  exact valid_single _ (h i).1 _

lemma Retraction.boundary (c : Retraction X) {n} {z} (hz : P X r n z = z)
    (hd : bd X r n z = 0) :
    bd X r (n+1) (P X r (n+1) (c.K r (n+1) z)) = z - extW r c.g z := by
  have he := c.prism r n z
  rw [hd,map_zero,add_zero,aw_id r (clean_P hz)] at he
  rw [←P_bd _ _ _ (c.clean_K _ _ (clean_P hz)),bd_succ X r (n+1),LinearMap.add_apply,
    LinearMap.smul_apply,map_add,map_smul,he,hz,c.K_end r n hz,sub_eq_add_neg]

lemma Retraction.onH (c : Retraction X) (n) (v : (lam X r).H n) :
    (map_lam r c.chain).onH n v = v := by
  obtain ⟨z,rfl⟩ := (lam X r).cl_surj n v
  symm
  rw [Map.onH_cl,cl_eq,Map.onCycles_val]
  let t := c.K r (n+1) (inc X r z.val)
  let b := tot X r (P X r (n+1) t)
  have e : inc X r b = P X r (n+1) t := (pieces X r).fix _ _
  have hb : (lam X r).At (n+1) b := by rw [at_eq,e,pp,ite_eq_left rfl]
  refine ⟨b,inc_inj X r ?_⟩
  rw [map_sub,inc_emap r (grade c.chain),inc_d _ _ hb,e]
  exact c.boundary r ((at_eq X r).mp (cyc_at z)) (by rw [←inc_d _ _ (cyc_at z),cyc_d,map_zero])

lemma emap_zero (hr : 0 < r) (z : (lam X r).V) :
    emap r (0 : X.V →ₗ[R] Y.V) z = 0 := by
  rw [emap,LinearMap.comp_apply,LinearMap.comp_apply]
  suffices ∀ x, extW r (0 : X.V →ₗ[R] Y.V) x = 0 by rw [this,map_zero]
  intro x
  refine wind X r (fun t => extW r (0 : X.V →ₗ[R] Y.V) t = 0) (by simp)
    (by intros; simp_all) (by intros; simp_all) ?_ x
  intro s y
  rw [extW_w]
  exact w_zero Y r s _ ⟨0,hr⟩ rfl

lemma Retraction_of_null {g : Module.End R X.V} (hg : X.Map X g)
    (he : ∀ x, g (g x) = g x) (hn : X.Null X (LinearMap.id - g)) :
    ∃ c : Retraction X, c.g = g := by
  obtain ⟨k,hk,hd⟩ := hn
  let f : Module.End R X.V := LinearMap.id - g
  have hf (x) : X.d (f x) = f (X.d x) := by simp [f,hg.comm]
  have h0 (x) : g (f x) = 0 := by simp [f,he]
  have h1 (x) : f (f x) = f x := by
    change f x - g (f x) = _
    rw [h0,sub_zero]
  have h2 n x (hx : X.At n x) : X.At n (f x) := hx.sub (hg.deg _ _ hx)
  refine ⟨⟨g,f.comp (k.comp f),hg,fun n x hx => h2 _ _ (hk _ _ (h2 _ _ hx)),?_,
    fun _ => h0 _,?_⟩,rfl⟩
  · intro x
    simp only [LinearMap.comp_apply]
    rw [hf,←map_add,←hf,hd,show LinearMap.id - g = f from rfl,h1,h1]
    rfl
  intro x
  have h : f (g x) = 0 := by simp [f,he]
  simp only [LinearMap.comp_apply,h,map_zero]

lemma retraction_onH {g : Module.End R X.V} (hg : X.Map X g)
    (he : ∀ x, g (g x) = g x) (hn : X.Null X (LinearMap.id - g)) (n v) :
    (map_lam r hg).onH n v = v := by
  obtain ⟨c,rfl⟩ := Retraction_of_null hg he hn
  exact c.onH r n v

lemma acyclic_lam (hr : 0 < r) (h : X.Acyclic) : (lam X r).Acyclic := by
  have h0 : X.Null X (LinearMap.id - 0) := by
    rw [sub_zero]
    exact (Map.id X).null_of_zero (fun n => h _) fun _ => @Subsingleton.elim _ (h 0) _ _
  intro n
  refine (subsingleton_iff_forall_eq 0).mpr fun v => ?_
  rw [←retraction_onH r (Map.zero X X) (by simp) h0 n v]
  exact (Map.onH_congr _ (Map.zero _ _) (emap_zero r hr) n v).trans (Map.onH_zero _ _ _ _)

end Serre.Ch.DK
end
end

section
open Function TensorProduct
universe u
noncomputable section

namespace Serre.Ch
variable {R : Type u} [CommRing R] {X Y Z W : Ch R}

/-- A graded summand stable under the differential. The complement need not be stable. -/
structure Part (X : Ch R) where
  f : Module.End R X.V
  deg : ∀ i x, X.p i (f x) = f (X.p i x)
  idem : ∀ x, f (f x) = f x
  stable : ∀ x, f (X.d (f x)) = X.d (f x)

namespace Part
variable (P : Part X)

def i := (LinearMap.range P.f).subtype
def q := LinearMap.rangeRestrict P.f
lemma iq (x : X.V) : P.i (P.q x) = P.f x := rfl
lemma inj : Injective P.i := Subtype.val_injective
lemma fix (x : LinearMap.range P.f) : P.f (P.i x) = P.i x := by
  obtain ⟨x,⟨y,hy⟩⟩ := x
  exact (congrArg P.f hy.symm).trans ((P.idem y).trans hy)

lemma qi (x : LinearMap.range P.f) : P.q (P.i x) = x := P.inj (P.fix x)
lemma sur : Surjective P.q := fun x => ⟨P.i x,P.qi x⟩

instance : Module.Projective R (LinearMap.range P.f) :=
  Module.Projective.of_split _ _ (show P.q.comp P.i = LinearMap.id by ext x; exact P.fix x)
instance : Module.Finite R (LinearMap.range P.f) :=
  Module.Finite.of_surjective P.q P.sur

lemma fp (n : ℕ) (x : LinearMap.range P.f) :
    P.f (X.p n (P.i x)) = X.p n (P.i x) := by rw [← P.deg,P.fix]

lemma fd (x : LinearMap.range P.f) : P.f (X.d (P.i x)) = X.d (P.i x) := by
  simpa only [P.fix] using P.stable (P.i x)

abbrev obj : Ch R where
  V := LinearMap.range P.f
  top := X.top
  p n := P.q.comp ((X.p n).comp P.i)
  d := P.q.comp (X.d.comp P.i)
  pp i j x := by
    apply P.inj
    simp only [LinearMap.comp_apply,P.iq,P.fp,pp]
    split <;> simp only [P.iq,P.fp,map_zero]
  total x := by
    apply P.inj
    simp only [map_sum,LinearMap.comp_apply,P.iq,P.fp,total]
  dd x := by
    apply P.inj
    simp only [LinearMap.comp_apply,P.iq,P.fd,dd,map_zero]
  dz x := by
    apply P.inj
    simp only [LinearMap.comp_apply,P.iq,P.fp,dz,map_zero]
  ds i x := by
    apply P.inj
    simp only [LinearMap.comp_apply,P.iq,P.fd,P.fp,ds]

lemma inclusion : P.obj.Map X P.i where
  deg n x h := (P.fp n x).symm.trans (congrArg P.i h)
  comm x := (P.fd x).symm

lemma at_iff (n : ℕ) (x : P.obj.V) : P.obj.At n x ↔ X.At n (P.i x) :=
  ⟨P.inclusion.deg _ _,fun h => P.inj ((P.inclusion.p _ _).symm.trans h)⟩

lemma map {g : Y.V →ₗ[R] X.V} (hg : Y.Map X g) (h : ∀ x, P.f (g x) = g x) :
    Y.Map P.obj (P.q.comp g) where
  deg n x hx := by
    rw [P.at_iff,LinearMap.comp_apply,P.iq,h]
    exact hg.deg _ _ hx
  comm x := by
    apply P.inj
    rw [← P.inclusion.comm]
    simp only [LinearMap.comp_apply,P.iq,h,hg.comm]

end Part

structure Proj (X : Ch R) where
  f : Module.End R X.V
  hom : X.Map X f
  idem : ∀ x, f (f x) = f x

namespace Proj
variable (P : Proj X)

def part : Part X := ⟨P.f,P.hom.p,P.idem,fun x => by rw [← P.hom.comm,P.idem]⟩
abbrev obj := P.part.obj
abbrev i : P.obj.V →ₗ[R] X.V := P.part.i
abbrev q : X.V →ₗ[R] P.obj.V := P.part.q
lemma inclusion : P.obj.Map X P.i := P.part.inclusion
lemma projection : X.Map P.obj P.q where
  deg n x h := (P.part.at_iff _ _).mpr (P.hom.deg n x h)
  comm x := P.part.inj ((P.inclusion.comm (P.q x)).symm.trans (P.hom.comm x))
lemma inj : Injective P.i := P.part.inj
lemma iq (x : X.V) : P.i (P.q x) = P.f x := rfl
lemma qi (x : P.obj.V) : P.q (P.i x) = x := P.part.qi x
lemma fix (x : P.obj.V) : P.f (P.i x) = P.i x := P.part.fix x
lemma qf (x : X.V) : P.q (P.f x) = P.q x := P.qi (P.q x)

lemma hsur (n : ℕ) : Surjective (P.projection.onH n) := by
  intro x
  refine ⟨P.inclusion.onH n x,?_⟩
  rw [← Map.onH_comp]
  exact (Map.onH_congr _ (Map.id _) P.qi _ _).trans (Map.onH_id _ _ _)

lemma closed (h : X.Closed) : P.obj.Closed :=
  fun n => (h n).of_surjective (P.hsur n)
lemma supported {I : Ideal R} (h : X.Supported I) : P.obj.Supported I :=
  fun n => (h n).of_surjective _ (P.hsur n)
lemma acyclic (h : X.Acyclic) : P.obj.Acyclic := by
  intro n
  have := h n
  exact (P.hsur n).subsingleton

def split {u : Y.V →ₗ[R] X.V} {v : X.V →ₗ[R] Y.V} (_hu : Y.Map X u)
    (hv : X.Map Y v) (huv : ∀ x, u (v x) = P.f x) (hvu : ∀ y, v (u y) = y) :
    P.obj.Iso Y where
  e := LinearEquiv.ofLinearMap (v.comp P.i) (P.q.comp u)
    (LinearMap.ext fun y => by
      simp only [LinearMap.comp_apply,P.iq,← huv,hvu,LinearMap.id_apply])
    (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply,huv,P.fix,P.qi,LinearMap.id_apply])
  hom := hv.comp P.inclusion

def transform (Q : Proj Y) (e : X.Iso Y) (h : ∀ x, Q.f (e.e x) = e.e (P.f x)) :
    P.obj.Iso Q.obj :=
  P.split (e.symm.hom.comp Q.inclusion) (Q.projection.comp e.hom)
    (fun x => by
      change e.e.symm (Q.i (Q.q (e.e x))) = _
      rw [Q.iq,h,LinearEquiv.symm_apply_apply])
    (fun y => by
      change Q.q (e.e (e.e.symm (Q.i y))) = _
      rw [LinearEquiv.apply_symm_apply,Q.qi])

def id (X : Ch R) : Proj X := ⟨LinearMap.id,Map.id _,fun _ => rfl⟩
def idIso (X : Ch R) : (id X).obj.Iso X :=
  (id X).split (Map.id X) (Map.id X) (fun _ => rfl) (fun _ => rfl)

def tens (Q : Proj Y) : Proj (X.tens Y) where
  f := TensorProduct.map P.f Q.f
  hom := P.hom.tens Q.hom
  idem z := by
    induction z using TensorProduct.inductionOn with
    | add _ _ ha hb => rw [map_add,map_add,ha,hb]
    | tmul x y => rw [map_tmul,map_tmul,P.idem,Q.idem]

def tensIso (Q : Proj Y) : (P.tens Q).obj.Iso (P.obj.tens Q.obj) :=
  (P.tens Q).split (P.inclusion.tens Q.inclusion) (P.projection.tens Q.projection)
    (fun z => by
      change TensorProduct.map P.i Q.i (TensorProduct.map P.q Q.q z) =
        TensorProduct.map P.f Q.f z
      induction z using TensorProduct.inductionOn with
      | add _ _ ha hb => rw [map_add,map_add,map_add,ha,hb]
      | tmul x y => rw [map_tmul,map_tmul,map_tmul,P.iq,Q.iq])
    (fun z => by
      change TensorProduct.map P.q Q.q (TensorProduct.map P.i Q.i z) = z
      induction z using TensorProduct.inductionOn with
      | add _ _ ha hb => rw [map_add,map_add,ha,hb]
      | tmul x y => rw [map_tmul,map_tmul,P.qi,Q.qi])

end Proj
end Serre.Ch
end
end

section
open Function TensorProduct Finsupp
noncomputable section
universe u
namespace Serre.Ch
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] {σ : R →+* S}
  {M N V W : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module S W]

def Spread (f : M →ₛₗ[σ] N) : Prop :=
  ∀ (Q : Type u) [AddCommGroup Q] [Module S Q] (g : M →ₛₗ[σ] Q),
    ∃! h : N →ₗ[S] Q, ∀ x, h (f x) = g x

namespace Spread
variable {f : M →ₛₗ[σ] N} (h : Spread f)
include h in
lemma ext {a b : N →ₗ[S] W} (he : ∀ x, a (f x) = b (f x)) : a = b :=
  (h W (b.comp f)).unique he (fun _ => rfl)

def lift (h : Spread f) (a : M →ₛₗ[σ] W) : N →ₗ[S] W := (h W a).exists.choose
lemma apply (h : Spread f) (a : M →ₛₗ[σ] W) (x) : h.lift a (f x) = a x :=
  (h W a).exists.choose_spec x

def uniqueEquiv (h : Spread f) {g : M →ₛₗ[σ] W} (l : Spread g) : N ≃ₗ[S] W :=
  LinearEquiv.ofLinearMap (h.lift g) (l.lift f)
    (l.ext (by intro x; rw [LinearMap.comp_apply,l.apply,h.apply];rfl))
    (h.ext (by intro x; rw [LinearMap.comp_apply,h.apply,l.apply];rfl))
lemma unique_apply (h : Spread f) {g : M →ₛₗ[σ] W} (l : Spread g) (x) :
    h.uniqueEquiv l (f x) = g x := h.apply g x

lemma of_equiv (h : Spread f) (e : N ≃ₗ[S] W) : Spread (e.toLinearMap.comp f) := by
  intro Q _ _ a
  refine ⟨(h.lift a).comp e.symm.toLinearMap,fun x => by simp only [LinearMap.comp_apply,
    LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,h.apply],?_⟩
  intro b hb
  have he : b.comp e.toLinearMap = h.lift a := h.ext fun x => (hb x).trans (h.apply _ _).symm
  apply LinearMap.ext
  intro y
  rw [LinearMap.comp_apply,←he,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]

lemma retract (h : Spread f) (i : V →ₗ[R] M) (p : M →ₗ[R] V)
    (j : W →ₗ[S] N) (q : N →ₗ[S] W) (g : V →ₛₗ[σ] W)
    (pi : ∀ x, p (i x) = x) (qj : ∀ x, q (j x) = x)
    (ij : ∀ x, j (g x) = f (i x)) (pq : ∀ x, q (f x) = g (p x)) :
    Spread g := by
  intro Q _ _ a
  let b := (h.lift (a.comp p)).comp j
  have e (x) : b (g x) = a x := by
    rw [show b _ = h.lift (a.comp p) (j (g x)) from rfl,ij,h.apply,LinearMap.comp_apply,pi]
  refine ⟨b,e,fun l hl => ?_⟩
  have he : l.comp q = b.comp q := h.ext fun x => by rw [LinearMap.comp_apply,
    LinearMap.comp_apply,pq,hl,e]
  ext w
  simpa only [LinearMap.comp_apply,qj] using LinearMap.congr_fun he (j w)

lemma finsupp (h : Spread f) (I : Type) : Spread (mapRange.linearMap (α:=I) f) := by
  intro Q _ _ a
  let b := Finsupp.lsum S fun i : I => h.lift (a.comp (Finsupp.lsingle i))
  have e (i : I) (x) : b (single i (f x)) = a (single i x) := by
    unfold b
    rw [lsum_single,h.apply];rfl
  refine ⟨b,?_,?_⟩
  · intro x
    have he : b.comp (mapRange.linearMap (α:=I) f) = a := by
      apply Finsupp.lhom_ext
      intro i y
      simp only [LinearMap.comp_apply,mapRange.linearMap_apply,mapRange_single,e]
    exact LinearMap.congr_fun he x
  intro g hg
  apply Finsupp.lhom_ext
  intro i x
  have he : g.comp (lsingle i) = b.comp (lsingle i) := by
    apply h.ext
    intro y
    simpa only [LinearMap.comp_apply,lsingle_apply,mapRange.linearMap_apply,mapRange_single,e]
      using hg (single i y)
  exact LinearMap.congr_fun he x

lemma ind (h : Spread f) (P : N → Prop) (h0 : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ (r : S) x, P x → P (r • x)) (hf : ∀ x, P (f x)) (y) : P y := by
  let B : Submodule S N :=
    { carrier := {x | P x}
      zero_mem' := h0, add_mem' := ha _ _
      smul_mem' := hs }
  have hb : B.mkQ = 0 := h.ext fun x => (Submodule.Quotient.mk_eq_zero B).mpr (hf x)
  have hm : y ∈ B := (Submodule.Quotient.mk_eq_zero B).mp (LinearMap.congr_fun hb y)
  exact hm

lemma of_base [Algebra R S] [Module R N] [IsScalarTower R S N]
    {f : M →ₗ[R] N} (h : IsBaseChange S f)
    (a : M →ₛₗ[algebraMap R S] N) (e : ∀ x, a x = f x) : Spread a := by
  intro Q _ _ g
  letI : Module R Q := Module.compHom Q (algebraMap R S)
  letI : IsScalarTower R S Q := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let b : M →ₗ[R] Q := { toFun := g, map_add' := map_add g, map_smul' := map_smulₛₗ g }
  refine ⟨h.lift b,fun x => by rw [e,h.lift_eq];rfl,fun c hc => h.algHom_ext c _ ?_⟩
  intro x
  rw [h.lift_eq,←e,hc];rfl

def tensor (R S M : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] : M →ₛₗ[algebraMap R S] (S ⊗[R] M) where
  toFun x := 1 ⊗ₜ[R] x
  map_add' _ _ := tmul_add _ _ _
  map_smul' r x := by
    rw [←smul_tmul,Algebra.smul_def,mul_one]
    change (algebraMap R S r) ⊗ₜ[R] x = ((algebraMap R S r) * (1:S)) ⊗ₜ[R] x
    rw [mul_one]
lemma tensor_ok (R S M : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] : Spread (tensor R S M) :=
  of_base (TensorProduct.isBaseChange R M S) _ (fun _ => rfl)

def ring (σ : R →+* S) : R →ₛₗ[σ] S where
  toFun := σ
  map_add' := map_add σ
  map_smul' := map_mul σ
lemma ring_ok (σ : R →+* S) : Spread (ring σ) := by
  letI : Algebra R S := σ.toAlgebra
  exact of_base (IsBaseChange.linearMap R S) _ (fun _ => rfl)

end Spread
end Serre.Ch
end
end

section
open Function TensorProduct
noncomputable section
universe u
namespace Serre.Ch.Spread
variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S}
  {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]

lemma span_ext {B : Set M} (h : Submodule.span R B = ⊤) (f g : M →ₛₗ[σ] N)
    (he : ∀ x ∈ B, f x = g x) (x) : f x = g x :=
  Submodule.span_induction (p:=fun x _ => f x = g x) he (by simp)
    (fun _ _ _ _ a b => by rw [map_add,map_add,a,b])
    (fun _ _ _ a => by rw [map_smulₛₗ,map_smulₛₗ,a]) (h.ge (Submodule.mem_top (x:=x)))

open ExteriorAlgebra
def exteriorIso {L : Type u} [AddCommGroup L] [Module S L] (e : N ≃ₗ[S] L) :
    ExteriorAlgebra S N ≃ₗ[S] ExteriorAlgebra S L :=
  LinearEquiv.ofLinearMap (ExteriorAlgebra.map e.toLinearMap).toLinearMap
    (ExteriorAlgebra.map e.symm.toLinearMap).toLinearMap
    (by
      apply LinearMap.ext
      intro x
      change ((ExteriorAlgebra.map e.toLinearMap).comp (ExteriorAlgebra.map e.symm.toLinearMap)) x = x
      rw [map_comp_map,show e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id from
        LinearMap.ext e.apply_symm_apply,ExteriorAlgebra.map_id];rfl)
    (by
      apply LinearMap.ext
      intro x
      change ((ExteriorAlgebra.map e.symm.toLinearMap).comp (ExteriorAlgebra.map e.toLinearMap)) x = x
      rw [map_comp_map,show e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id from
        LinearMap.ext e.symm_apply_apply,ExteriorAlgebra.map_id];rfl)

lemma algebra {f : M →ₛₗ[σ] N} (h : Spread f) :
    ∃ a : ExteriorAlgebra R M →ₛₗ[σ] ExteriorAlgebra S N, Spread a ∧
      ∀ n v, a (ιMulti R n v) = ιMulti S n (f ∘ v) := by
  letI : Algebra R S := σ.toAlgebra
  let e := (tensor_ok R S M).uniqueEquiv h
  let b := baseChangeEquiv R M S
  let a := (tensor_ok R S (ExteriorAlgebra R M)).of_equiv b.toLinearEquiv
  refine ⟨_,a.of_equiv (exteriorIso e),?_⟩
  intro n v
  change (ExteriorAlgebra.map e.toLinearMap) (b (1 ⊗ₜ[R] ιMulti R n v)) = _
  have he : b (1 ⊗ₜ[R] ιMulti R n v) = ιMulti S n (tensor R S M ∘ v) := by
    let l := Algebra.TensorProduct.includeRight (R:=R) (A:=S) (B:=ExteriorAlgebra R M)
    change b (l _) = _
    rw [ιMulti_apply,ιMulti_apply,map_list_prod,map_list_prod]
    simp only [List.map_ofFn,Function.comp_def]
    congr 2
    funext i
    exact baseChangeEquiv_apply R M S 1 (v i)
  rw [he,map_apply_ιMulti]
  congr 1
  funext i
  exact (tensor_ok R S M).unique_apply h (v i)

def degreeFamily (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] (r : ℕ) :
    ∀ n, M [⋀^Fin n]→ₗ[R] (⋀[R]^r M) :=
  Function.update 0 r (exteriorPower.ιMulti R r)
def takeDegree (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] (r : ℕ) :
    ExteriorAlgebra R M →ₗ[R] (⋀[R]^r M) := liftAlternating (degreeFamily R M r)
lemma take_same (r) (v : Fin r → M) :
    takeDegree R M r (ιMulti R r v) = exteriorPower.ιMulti R r v := by
  rw [takeDegree,liftAlternating_apply_ιMulti,degreeFamily,Function.update_self]
lemma take_diff {r n} (hn : n ≠ r) (v : Fin n → M) :
    takeDegree R M r (ιMulti R n v) = 0 := by
  rw [takeDegree,liftAlternating_apply_ιMulti,degreeFamily,Function.update_of_ne hn];rfl
lemma take_in (r) (x : ⋀[R]^r M) :
    takeDegree R M r ((⋀[R]^r M).subtype x) = x := by
  refine span_ext (exteriorPower.ιMulti_span R r (M:=M))
    ((takeDegree R M r).comp (⋀[R]^r M).subtype) LinearMap.id ?_ x
  rintro _ ⟨v,rfl⟩
  exact take_same r v

lemma exterior {f : M →ₛₗ[σ] N} (h : Spread f) (r) :
    ∃ g : (⋀[R]^r M) →ₛₗ[σ] (⋀[S]^r N), Spread g ∧
      ∀ v, g (exteriorPower.ιMulti R r v) = exteriorPower.ιMulti S r (f ∘ v) := by
  obtain ⟨a,ha,e⟩ := h.algebra
  let i := (⋀[R]^r M).subtype
  let j := (⋀[S]^r N).subtype
  let g := (takeDegree S N r).comp (a.comp i)
  have hg (v) : g (exteriorPower.ιMulti R r v) = exteriorPower.ιMulti S r (f ∘ v) := by
    change takeDegree S N r (a (ιMulti R r v)) = _
    rw [e,take_same]
  refine ⟨g,ha.retract i _ j _ g (take_in r) (take_in r) ?_ ?_,hg⟩
  · refine span_ext (exteriorPower.ιMulti_span R r (M:=M)) (j.comp g) (a.comp i) ?_
    rintro _ ⟨v,rfl⟩
    rw [LinearMap.comp_apply,hg]
    exact (e r v).symm
  refine span_ext (ιMulti_span R M) ((takeDegree S N r).comp a)
    (g.comp (takeDegree R M r)) ?_
  rintro _ ⟨⟨n,v⟩,rfl⟩
  rw [LinearMap.comp_apply,LinearMap.comp_apply,e]
  by_cases hn : n = r
  · subst n;rw [take_same,take_same,hg]
  rw [take_diff hn,take_diff hn,map_zero]

end Serre.Ch.Spread
end
end

section
open Function TensorProduct Finset
noncomputable section
universe u
namespace Serre.Ch
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] {σ : R →+* S}
  {X Y : Ch R} {A B : Ch S}

structure Base (σ : R →+* S) (X : Ch R) (Y : Ch S) where
  f : X.V →ₛₗ[σ] Y.V
  free : Spread f
  p : ∀ n x, Y.p n (f x) = f (X.p n x)
  d : ∀ x, Y.d (f x) = f (X.d x)

namespace Base
variable (a : Base σ X A) (b : Base σ Y B)
lemma deg {i x} (h : X.At i x) : A.At i (a.f x) := (a.p i x).trans (congrArg a.f h)
def lin (a : Base σ X A) (b : Base σ Y B) (l : X.V →ₗ[R] Y.V) :=
  a.free.lift (b.f.comp l)
lemma apply (l : X.V →ₗ[R] Y.V) (x) : a.lin b l (a.f x) = b.f (l x) := a.free.apply _ _
lemma lin_ind {C : Type u} [AddCommGroup C] [Module S C] {g h : A.V →ₗ[S] C}
    (e : ∀ x, g (a.f x) = h (a.f x)) (x) : g x = h x :=
  LinearMap.congr_fun (a.free.ext e) x

lemma map {l : X.V →ₗ[R] Y.V} (hl : X.Map Y l) : A.Map B (a.lin b l) := by
  constructor
  · intro n x hx
    have he : (B.p n).comp (a.lin b l) = (a.lin b l).comp (A.p n) := by
      apply a.free.ext
      intro y
      simp only [LinearMap.comp_apply,apply,p,hl.p]
    rw [At,←LinearMap.comp_apply,he,LinearMap.comp_apply,show A.p n x = x from hx]
  intro x
  refine a.lin_ind (g:=B.d.comp (a.lin b l)) (h:=(a.lin b l).comp A.d) ?_ x
  intro y
  simp only [LinearMap.comp_apply,apply,d,hl.comm]

def iso (a : Base σ X A) (b : Base σ X B) : A.Iso B where
  e := a.free.uniqueEquiv b.free
  hom := by
    have e : (a.free.uniqueEquiv b.free).toLinearMap = (a.lin b LinearMap.id) :=
      a.free.ext fun _ => (a.free.unique_apply _ _).trans (a.apply b LinearMap.id _).symm
    rw [e]
    exact a.map b (Map.id _)

def retract (a : Base σ X A) (P : Part X) (Q : Part A)
    (h : ∀ x, Q.f (a.f x) = a.f (P.f x)) : Base σ P.obj Q.obj :=
  let g := Q.q.comp (a.f.comp P.i)
  have e (x) : Q.i (g x) = a.f (P.i x) := by
    rw [show Q.i _ = Q.f (a.f (P.i x)) from rfl,h,P.fix]
  have k (x) : Q.q (a.f x) = g (P.q x) := by
    apply Q.inj
    rw [e,Q.iq,h,P.iq]
  { f := g
    free := a.free.retract P.i P.q Q.i Q.q g P.qi Q.qi e k
    p := fun n x => Q.inj (by rw [←Q.inclusion.p,e,e,a.p,P.inclusion.p])
    d := fun x => Q.inj (by rw [←Q.inclusion.comm,e,e,a.d,P.inclusion.comm]) }

def specialize {M : Type u} [AddCommGroup M] [Module S M] [Module.Projective S M]
    [Module.Finite S M] {f : X.V →ₛₗ[σ] M} (h : Spread f) : Ch S :=
  let l := fun k : Module.End R X.V => h.lift (f.comp k)
  have le (k x) : l k (f x) = f (k x) := h.apply _ _
  { V := M
    top := X.top
    p n := l (X.p n)
    d := l X.d
    pp := by
      intro i j x
      split
      · have H : (l (X.p i)).comp (l (X.p j)) = l (X.p j) := h.ext (by
          intro x; rw [LinearMap.comp_apply,le,le,pp,ite_eq_left ‹_›])
        exact LinearMap.congr_fun H x
      · have H : (l (X.p i)).comp (l (X.p j)) = 0 := h.ext (by
          intro x; rw [LinearMap.comp_apply,le,le,pp,ite_eq_right ‹_›,map_zero];rfl)
        exact LinearMap.congr_fun H x
    total := by
      intro x
      have he : ∑ n ∈ range (X.top+1), l (X.p n) = LinearMap.id := h.ext (by
        intro y; simp only [LinearMap.sum_apply,le,←map_sum,X.total,LinearMap.id_apply])
      rw [←LinearMap.sum_apply,he];rfl
    dd := by
      have H : (l X.d).comp (l X.d) = 0 := h.ext (by
        intro x; rw [LinearMap.comp_apply,le,le,dd,map_zero];rfl)
      exact fun x => LinearMap.congr_fun H x
    dz := by
      have H : (l X.d).comp (l (X.p 0)) = 0 := h.ext (by
        intro x; rw [LinearMap.comp_apply,le,le,dz,map_zero];rfl)
      exact fun x => LinearMap.congr_fun H x
    ds := by
      intro i x
      have H : (l X.d).comp (l (X.p (i+1))) = (l (X.p i)).comp (l X.d) :=
        h.ext (by intro y; simp only [LinearMap.comp_apply,le,ds])
      exact LinearMap.congr_fun H x }

def ofSpread {M : Type u} [AddCommGroup M] [Module S M] [Module.Projective S M]
    [Module.Finite S M] {f : X.V →ₛₗ[σ] M} (h : Spread f) : Base σ X (specialize h) :=
  ⟨f,h,fun _ _ => h.apply _ _,fun _ => h.apply _ _⟩
def expand (σ : R →+* S) (X : Ch R) : Ch S :=
  letI := σ.toAlgebra
  specialize (X:=X) (Spread.tensor_ok R S X.V)
def canonical (σ : R →+* S) (X : Ch R) : Base σ X (expand σ X) :=
  letI := σ.toAlgebra
  ofSpread (Spread.tensor_ok R S X.V)
def refl (X : Ch R) : Base (RingHom.id R) X X :=
  ⟨LinearMap.id,fun _ _ _ g => ⟨g,fun _ => rfl,fun _ h => LinearMap.ext h⟩,
    fun _ _ => rfl,fun _ => rfl⟩

end Base
end Serre.Ch
end
end

section
open Function TensorProduct Finset Finsupp
noncomputable section
universe u
namespace Serre.Ch
open DK
variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S}
  {X Y : Ch R} {A B : Ch S}

namespace Base
variable (a : Base σ X A) (r : ℕ)

lemma exists_wedge : ∃ h : W X r →ₛₗ[σ] W A r, Spread h ∧
    ∀ s x, h (w X r s x) = w A r s (a.f ∘ x) := by
  obtain ⟨h,hf,he⟩ := (a.free.finsupp Word).exterior r
  refine ⟨h,hf,fun s x => ?_⟩
  rw [w,w,he]
  congr 1;funext i
  simp only [Function.comp_apply,mapRange.linearMap_apply,mapRange_single]

def wedge := (a.exists_wedge r).choose
lemma wedge_free : Spread (a.wedge r) := (a.exists_wedge r).choose_spec.1
lemma wedge_w (s x) : a.wedge r (w X r s x) = w A r s (a.f ∘ x) :=
  (a.exists_wedge r).choose_spec.2 _ _

lemma wedge_P (n z) : P A r n (a.wedge r z) = a.wedge r (P X r n z) := by
  refine wind X r (fun t => P A r n (a.wedge r t) = a.wedge r (P X r n t)) (by simp)
    (by intros; simp_all only [map_add]) (by intros; simp_all only [map_smulₛₗ,RingHom.id_apply]) ?_ z
  intro s x
  simp only [P,LinearMap.comp_apply,wedge_w,clean_w,pr_w]
  split
  · rw [wedge_w]
    congr 1;funext i
    simp only [reg,Function.comp_apply]
    split <;> simp only [LinearMap.zero_apply,map_zero,a.p]
  · rw [map_zero]

lemma big_eq (X : Ch R) (m) (hm : r * X.top ≤ m) (z) :
    big X r z = ∑ i ∈ range (m+1), P X r i z := by
  rw [big,Pieces.allp,LinearMap.sum_apply]
  refine sum_subset (range_mono (Nat.add_le_add_right hm 1)) ?_
  intro i _ h
  exact DK.high _ _ _ (by simp only [mem_range] at h;omega) _

lemma wedge_big (z) : big A r (a.wedge r z) = a.wedge r (big X r z) := by
  let n := max (r*X.top) (r*A.top)
  rw [big_eq _ _ n (le_max_right _ _),big_eq _ _ n (le_max_left _ _),map_sum]
  exact sum_congr rfl fun _ _ => a.wedge_P _ _ _

lemma wedge_aw (p z) : aw A r p (a.wedge r z) = a.wedge r (aw X r p z) := by
  refine wind X r (fun t => aw A r p (a.wedge r t) = a.wedge r (aw X r p t)) (by simp)
    (by intros; simp_all only [map_add]) (by intros; simp_all only [map_smulₛₗ,RingHom.id_apply]) ?_ z
  intro s x
  let y (i : Fin r) : X.V := if ((s i).image p).card = (s i).card then
    if 0 ∈ (s i).image p then X.d (x i) else x i else 0
  have h : aw X r p (w X r s x) = w X r (fun i => im p (s i)) y := by
    rw [aw,w,w,exteriorPower.map_apply_ιMulti]
    congr 1;funext i
    rw [Function.comp_apply,act_single]
    unfold y
    split <;> simp
  rw [h,wedge_w,wedge_w,aw,w,w,exteriorPower.map_apply_ιMulti]
  congr 1;funext i
  simp only [Function.comp_apply,act_single,y]
  split_ifs <;> simp only [a.d,map_zero,single_zero]

lemma wedge_bd (n z) : bd A r n (a.wedge r z) = a.wedge r (bd X r n z) := by
  simp only [bd,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smulₛₗ,map_neg,map_one,
    map_pow,fw,wedge_aw]

def liftLam := (tot A r).comp ((a.wedge r).comp (inc X r))
lemma inc_lift (z) : inc A r (a.liftLam r z) = a.wedge r (inc X r z) := by
  rw [liftLam,LinearMap.comp_apply,LinearMap.comp_apply,inc_tot,wedge_big,
    show big X r (inc X r z) = inc X r z from (pieces X r).fixed z]
lemma lift_tot (z) : tot A r (a.wedge r z) = a.liftLam r (tot X r z) := by
  apply inc_inj
  rw [inc_lift,inc_tot,inc_tot,wedge_big]

def exterior : Base σ (lam X r) (lam A r) where
  f := a.liftLam r
  free := (a.wedge_free r).retract (inc X r) (tot X r) (inc A r) (tot A r) _
    (tot_inc _ _) (tot_inc _ _) (a.inc_lift r) (a.lift_tot r)
  p i x := by
    apply inc_inj
    rw [inc_p,inc_lift,inc_lift,inc_p,wedge_P]
  d x := by
    refine (lam X r).induction (fun t => (lam A r).d (a.liftLam r t) =
      a.liftLam r ((lam X r).d t)) (by simp) (by intros; simp_all only [map_add]) ?_ x
    intro n t ht
    have hb : (lam A r).At n (a.liftLam r t) := by
      rw [at_eq,inc_lift,wedge_P,(at_eq _ _).mp ht]
    apply inc_inj
    rw [inc_d _ _ hb,inc_lift,inc_lift,inc_d _ _ ht,wedge_bd]

lemma exterior_natural (b : Base σ Y B) {l : X.V →ₗ[R] Y.V} {k : A.V →ₗ[S] B.V}
    (hl : Grade X Y l) (hk : Grade A B k) (he : ∀ x, k (a.f x) = b.f (l x)) (z) :
    emap r k ((a.exterior r).f z) = (b.exterior r).f (emap r l z) := by
  apply inc_inj
  change inc B r (emap r k (a.liftLam r z)) = inc B r (b.liftLam r (emap r l z))
  rw [inc_emap _ hk,inc_lift,inc_lift,inc_emap _ hl]
  refine wind X r (fun t => extW r k (a.wedge r t) = b.wedge r (extW r l t)) (by simp)
    (by intros; simp_all only [map_add]) (by intros; simp_all only [map_smulₛₗ,RingHom.id_apply]) ?_ _
  intro s x
  simp only [wedge_w,extW_w,Function.comp_def,he]

end Base
end Serre.Ch
end
end

section
open Function TensorProduct
noncomputable section
universe u
namespace Serre.Ch
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] {σ : R →+* S}
  {X Y : Ch R} {A B : Ch S} {τ : S →+* T}

lemma Spread.compose {M N W : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module S N] [AddCommGroup W] [Module T W]
    {f : M →ₛₗ[σ] N} {g : N →ₛₗ[τ] W} (a : Spread f) (b : Spread g)
    {ρ : R →+* T} [RingHomCompTriple σ τ ρ] : Spread (g.comp f : M →ₛₗ[ρ] W) := by
  intro Q _ _ l
  letI : Module S Q := Module.compHom Q τ
  let l' : M →ₛₗ[σ] Q :=
    { toFun := l
      map_add' := map_add l
      map_smul' := by
        intro r x
        change l (r • x) = τ (σ r) • l x
        rw [map_smulₛₗ,RingHomCompTriple.comp_apply] }
  let k := a.lift l'
  let k' : N →ₛₗ[τ] Q := { toFun := k, map_add' := map_add k, map_smul' := map_smul k }
  refine ⟨b.lift k',fun x => by rw [LinearMap.comp_apply,b.apply]; exact a.apply l' _,?_⟩
  intro h he
  let u : N →ₗ[S] Q :=
    { toFun := fun x => h (g x)
      map_add' := by intros; simp only [map_add]
      map_smul' := by
        intro r x
        change h (g (r • x)) = τ r • h (g x)
        rw [map_smulₛₗ,map_smul] }
  have hu : u = k := a.ext fun x => (he x).trans (a.apply l' x).symm
  exact b.ext fun x => (LinearMap.congr_fun hu x).trans (b.apply k' x).symm

def Base.comp {C : Ch T} (a : Base σ X A) (b : Base τ A C) {ρ : R →+* T}
    [RingHomCompTriple σ τ ρ] : Base ρ X C :=
  ⟨b.f.comp a.f,a.free.compose b.free,fun n x => by simp only [LinearMap.comp_apply,b.p,a.p],
    fun x => by simp only [LinearMap.comp_apply,b.d,a.d]⟩
def Base.thenBase {C : Ch T} (a : Base σ X A) (b : Base τ A C) : Base (τ.comp σ) X C :=
  haveI : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩
  a.comp b

def On (X : Ch R) (I : Ideal R) : Prop :=
  ∀ {K : Type u} [Field K] (σ : R →+* K) (A : Ch K), Base σ X A → ¬ I ≤ RingHom.ker σ → A.Acyclic

def Contract (X : Ch R) (r : R) : Prop :=
  ∃ k : Module.End R X.V, ∀ x, X.d (k x) + k (X.d x) = r • x

lemma Contract.base {r : R} (h : X.Contract r) (a : Base σ X A) : A.Contract (σ r) := by
  obtain ⟨k,hk⟩ := h
  let l := a.lin a k
  have he : A.d.comp l + l.comp A.d = σ r • LinearMap.id := by
    apply a.free.ext
    intro y
    simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.id_apply,
      l,Base.apply,a.d,←map_add,hk,map_smulₛₗ]
  exact ⟨l,LinearMap.congr_fun he⟩

lemma Contract.acyclic {r : R} (h : X.Contract r) (hu : IsUnit r) : X.Acyclic := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨u,rfl⟩ := hu
  intro n
  refine (X.H_subsingleton_iff _).mpr fun x _ hx => ⟨(↑u⁻¹:R) • k x,?_⟩
  have he := hk x
  rw [hx,map_zero,add_zero] at he
  rw [map_smul,he,smul_smul,Units.inv_mul,one_smul]

lemma Acyclic.contract (h : X.Acyclic) : X.Contract 1 := by
  obtain ⟨k,_,hk⟩ := (Map.id X).null_of_zero (fun n => h _) fun _ => @Subsingleton.elim _ (h 0) _ _
  exact ⟨k,fun x => by rw [hk,one_smul];rfl⟩

lemma Base.acyclic (a : Base σ X A) (h : X.Acyclic) : A.Acyclic :=
  (h.contract.base a).acyclic (by simp)
lemma Acyclic.on (h : X.Acyclic) (I : Ideal R) : X.On I :=
  by intro K _ σ A a _; exact a.acyclic h

lemma Supported.contract {I : Ideal R} (h : X.Supported I) {r : R} (hr : r ∈ I) :
    ∃ e, X.Contract (r^e) := by
  have aux (n : ℕ) : ∃ (e : ℕ) (k : Module.End R X.V),
      (∀ i x, X.At i x → X.At (i+1) (k x)) ∧
      (∀ i, n ≤ i → ∀ x, X.At i x → k x = 0) ∧
      ∀ i, i < n → ∀ x, X.At i x → X.d (k x) + k (X.d x) = r^e • x := by
    induction n with
    | zero => exact ⟨0,0,fun _ _ _ => X.at_zero _,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨e,k,hg,ht,he⟩ := ih
      obtain ⟨m,hm⟩ := h n hr
      let f := (r^e • (LinearMap.id : Module.End R X.V) - k.comp X.d).comp (X.p n)
      have hf (x) : X.At n (f x) := by
        change X.At n (r^e • X.p n x - k (X.d (X.p n x)))
        refine ((X.at_p _ _).smul _).sub ?_
        cases n with
        | zero => rw [dz,map_zero];exact X.at_zero _
        | succ n => exact hg _ _ (X.at_p _ _).d
      have hw (x) : X.d (f x) = 0 := by
        change X.d (r^e • X.p n x - k (X.d (X.p n x))) = 0
        rw [map_sub,map_smul]
        cases n with
        | zero => simp [dz]
        | succ n =>
          have ha := he n (by omega) _ (X.at_p (n+1) x).d
          rw [dd,map_zero,add_zero] at ha
          rw [ha,sub_self]
      obtain ⟨l,hl⟩ := lift_boundaries X X n (r^m • f) (fun x => (hf x).smul _) (by
        intro x
        let z : X.cycles n := ⟨_,mem_cycles.mpr ⟨hf x,hw x⟩⟩
        have hx := Module.mem_annihilator.mp hm (X.cl n z)
        rw [←map_smul,cl_zero] at hx
        exact hx)
      let K := r^m • k + l.comp (X.p n)
      have kk {i x} (hx : X.At i x) (hi : n ≠ i) : K x = r^m • k x := by
        change r^m • k x + l (X.p n x) = _
        rw [hx.zero_of_ne hi,map_zero,add_zero]
      refine ⟨m+e,K,?_,?_,?_⟩
      · intro i x hx
        by_cases hi : n = i
        · subst i; exact ((hg _ _ hx).smul _).add (hl _).1
        rw [kk hx hi]; exact (hg _ _ hx).smul _
      · intro i hi x hx
        rw [kk hx (by omega),ht _ (by omega) _ hx,smul_zero]
      intro i hi x hx
      have hd : K (X.d x) = r^m • k (X.d x) := by
        cases i with
        | zero => rw [hx.d_zero,map_zero,map_zero,smul_zero]
        | succ i => exact kk hx.d (by omega)
      rw [hd,pow_add,←smul_smul]
      by_cases hi' : n=i
      · subst i
        change X.d (r^m • k x + l (X.p n x)) + _ = _
        rw [ht _ le_rfl _ hx,smul_zero,zero_add,show X.p n x = x from hx,(hl x).2]
        change r^m • (r^e • X.p n x - k (X.d (X.p n x))) + _ = _
        rw [show X.p n x = x from hx,smul_sub];abel
      rw [kk hx hi',map_smul,←smul_add,he _ (by omega) _ hx]
  obtain ⟨e,k,hg,ht,he⟩ := aux (X.top+1)
  refine ⟨e,k,fun x => ?_⟩
  refine X.induction (fun y => X.d (k y) + k (X.d y) = r^e • y) (by simp)
    (fun a b ha hb => by rw [map_add,map_add,map_add,map_add,smul_add,←ha,←hb];abel) ?_ x
  intro i y hy
  by_cases hi : i < X.top+1
  · exact he _ hi y hy
  rw [hy.high (by omega)]
  simp

lemma Supported.on {I : Ideal R} (h : X.Supported I) : X.On I := by
  intro K _ σ A a hk
  obtain ⟨r,hr,he⟩ := Set.not_subset.mp hk
  obtain ⟨n,hn⟩ := h.contract hr
  exact (hn.base a).acyclic (by rw [map_pow];exact (isUnit_iff_ne_zero.mpr he).pow _)

end Serre.Ch
end
end

section
open Function TensorProduct IsLocalRing Finset
noncomputable section
universe u
namespace Serre.Ch
variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S}
  {X Y : Ch R} {A B : Ch S}

lemma Spread.surj {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module S N] {f : M →ₛₗ[σ] N} (a : Spread f) (hs : Surjective σ) : Surjective f := by
  intro y
  refine a.ind (fun y => ∃ x, f x = y) (by exact ⟨0,map_zero _⟩) ?_ ?_ (fun _ => ⟨_,rfl⟩) y
  · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x+y,map_add _ _ _⟩
  rintro s _ ⟨x,rfl⟩
  obtain ⟨r,rfl⟩ := hs s
  exact ⟨r • x,map_smulₛₗ _ _ _⟩

lemma acyclic_residue [IsLocalRing R] [IsNoetherianRing R] (X : Ch R)
    (h : (Base.expand (residue R) X).Acyclic) : X.Acyclic := by
  let A := Base.expand (residue R) X
  let a := Base.canonical (residue R) X
  letI : Module R A.V := Module.compHom A.V (residue R)
  let f : X.V →ₗ[R] A.V :=
    { toFun := a.f, map_add' := map_add a.f, map_smul' := map_smulₛₗ a.f }
  have hf : Surjective f := a.free.surj residue_surjective
  have hk : LinearMap.ker f = maximalIdeal R • (⊤ : Submodule R X.V) :=
    LinearMap.ker_tensorProductMk X.V (I:=maximalIdeal R)
  obtain ⟨k,he⟩ := h.contract
  let g : X.V →ₗ[R] A.V :=
    { toFun := fun x => k (a.f x)
      map_add' := by intros; simp only [map_add]
      map_smul' := by
        intro r x
        change k (a.f (r • x)) = residue R r • k (a.f x)
        rw [map_smulₛₗ,map_smul] }
  obtain ⟨l,hl⟩ := Module.projective_lifting_property f g hf
  have e x : a.f (l x) = k (a.f x) := LinearMap.congr_fun hl x
  let u := X.d.comp l + l.comp X.d
  have ue x : f (u x) = f x := by
    change a.f (X.d (l x) + l (X.d x)) = a.f x
    rw [map_add,←a.d,e,e,←a.d,he,one_smul]
  have us : Surjective u := by
    rw [←LinearMap.range_eq_top]
    apply top_unique
    refine Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
      (le_of_eq (ringJacobson_eq_maximalIdeal R).symm) ?_
    intro x _
    refine Submodule.mem_sup.mpr ⟨u x,⟨x,rfl⟩,x-u x,?_,by abel⟩
    rw [←hk,LinearMap.mem_ker,map_sub,ue,sub_self]
  have ui := IsNoetherian.injective_of_surjective_endomorphism u us
  intro n
  refine (X.H_subsingleton_iff _).mpr ?_
  intro x _ hx
  obtain ⟨y,rfl⟩ := us x
  have h1 : X.d y = 0 := ui (by
    rw [map_zero,←hx]
    simp only [u,LinearMap.add_apply,LinearMap.comp_apply,map_add,dd,map_zero,add_zero,zero_add])
  exact ⟨l y,by simp only [u,LinearMap.add_apply,LinearMap.comp_apply,h1,map_zero,add_zero]⟩

lemma local_boundary (P : Ideal R) [P.IsPrime] (X : Ch R)
    (h : (Base.expand (algebraMap R (Localization.AtPrime P)) X).Acyclic)
    {i} (z : X.cycles i) : ∃ r ∉ P, r • X.cl i z = 0 := by
  let S := Localization.AtPrime P
  let A := Base.specialize (X:=X) (Spread.tensor_ok R S X.V)
  let a := Base.ofSpread (X:=X) (Spread.tensor_ok R S X.V)
  have ha : A.Acyclic := ((Base.canonical _ _).iso a).acyclic h
  let f := TensorProduct.mk R S X.V 1
  have hf (x) : f x = a.f x := rfl
  obtain ⟨y,hy⟩ := (A.H_subsingleton_iff i).mp (ha i) _ (a.deg (cyc_at z)) (by
    rw [a.d,cyc_d,map_zero])
  obtain ⟨⟨x,s⟩,hs⟩ := IsLocalizedModule.surj P.primeCompl f y
  change (s.val:R) • (show S ⊗[R] X.V from y) = f x at hs
  have h' : algebraMap R S s.val • y = a.f x :=
    (IsScalarTower.algebraMap_smul S s.val (show S ⊗[R] X.V from y)).trans hs
  have hd : f (X.d x) = f (s.val • z.val) := by
    rw [hf,hf,←a.d,←h',map_smul,hy,map_smulₛₗ]
  obtain ⟨t,ht⟩ := (IsLocalizedModule.eq_iff_exists P.primeCompl f).mp hd
  change t.val • X.d x = t.val • s.val • z.val at ht
  refine ⟨t.val*s.val,(t*s).property,?_⟩
  rw [←map_smul,cl_zero]
  exact ⟨t.val • x,by rw [map_smul,ht,smul_smul];rfl⟩

lemma annihilator_escape {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (P : Ideal R) [P.IsPrime] (h : ∀ x : M, ∃ r ∉ P, r • x = 0) :
    ¬ Module.annihilator R M ≤ P := by
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R:=R) (M:=M)
  choose r hr he using fun i => h (v i)
  let s : Fin n → P.primeCompl := fun i => ⟨r i,hr i⟩
  let t := ∏ i, s i
  intro hp
  apply t.property
  apply hp
  apply Module.mem_annihilator.mpr
  intro x
  refine Submodule.span_induction (p:=fun y _ => t.val • y = 0) ?_ (smul_zero _)
    (by intro _ _ _ _ a b; rw [smul_add,a,b,add_zero])
    (by intro a y _ e;rw [smul_comm,e,smul_zero]) (hv.ge (Submodule.mem_top (x:=x)))
  rintro _ ⟨i,rfl⟩
  obtain ⟨z,hz⟩ := dvd_prod_of_mem s (mem_univ i)
  have e : t.val = z.val * r i := by
    rw [show t = s i * z from hz,Submonoid.coe_mul,mul_comm]
  rw [e,←smul_smul,he,smul_zero]

lemma On.supported [IsNoetherianRing R] {I : Ideal R} (h : X.On I) : X.Supported I := by
  intro i
  unfold Over
  rw [Ideal.radical_eq_sInf]
  refine le_sInf ?_
  rintro P ⟨hp,hP⟩
  by_contra he
  let S := Localization.AtPrime P
  let σ := algebraMap R S
  have hb : ¬ I ≤ RingHom.ker ((residue S).comp σ) := by
    intro hl
    apply he
    intro x hx
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff S P x).mp
      ((residue_eq_zero_iff _).mp (hl hx))
  have ha := acyclic_residue (Base.expand σ X) (h _ _
    ((Base.canonical σ X).thenBase (Base.canonical (residue S) _)) hb)
  refine annihilator_escape P (M:=X.H i) ?_ hp
  intro z
  obtain ⟨w,rfl⟩ := X.cl_surj _ z
  exact local_boundary P X ha w

lemma On.exterior {I : Ideal R} (h : X.On I) (r : ℕ) (hr : 0 < r) :
    (DK.lam X r).On I := by
  intro K _ σ A a hk
  let b := Base.canonical σ X
  exact ((b.exterior r).iso a).acyclic (DK.acyclic_lam r hr (h σ _ b hk))

end Serre.Ch
end
end

section
open Function TensorProduct
noncomputable section
universe u
namespace Serre.Ch
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] {σ : R →+* S}
  {X Y : Ch R} {A B : Ch S} {τ : S →+* T} {ρ : R →+* T}

namespace Spread
variable {M N W : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  [AddCommGroup W] [Module T W] {f : M →ₛₗ[σ] N}

lemma ext_sem (a : Spread f) {g h : N →ₛₗ[τ] W} (e : ∀ x, g (f x) = h (f x)) : g = h := by
  apply LinearMap.ext
  exact a.ind (fun y => g y = h y) (by simp)
    (by intros; simp_all only [map_add]) (by intros; simp_all only [map_smulₛₗ]) e

lemma factor [RingHomCompTriple σ τ ρ] (a : Spread f) (g : M →ₛₗ[ρ] W) :
    ∃ k : N →ₛₗ[τ] W, ∀ x, k (f x) = g x := by
  letI : Module S W := Module.compHom W τ
  let l : M →ₛₗ[σ] W :=
    { toFun := g
      map_add' := map_add g
      map_smul' := by
        intro r x
        change g (r • x) = τ (σ r) • g x
        rw [map_smulₛₗ,RingHomCompTriple.comp_apply] }
  let k := a.lift l
  exact ⟨{ toFun := k, map_add' := map_add k, map_smul' := map_smul k },a.apply l⟩

lemma cancel [RingHomCompTriple σ τ ρ] {g : M →ₛₗ[ρ] W} (a : Spread f)
    (b : Spread g) {k : N →ₛₗ[τ] W} (e : ∀ x, k (f x) = g x) : Spread k := by
  intro Q _ _ u
  let v : M →ₛₗ[ρ] Q := u.comp f
  have he : (b.lift v).comp k = u := a.ext_sem (by
    intro x; rw [LinearMap.comp_apply,e,b.apply];rfl)
  refine ⟨b.lift v,LinearMap.congr_fun he,fun l hl => b.ext ?_⟩
  intro x
  rw [b.apply,←e,hl];rfl

def pair {M' N' : Type u} [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module S N']
    (f : M →ₛₗ[σ] N) (g : M' →ₛₗ[σ] N') : (M × M') →ₛₗ[σ] (N × N') where
  toFun x := (f x.1,g x.2)
  map_add' _ _ := Prod.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' _ _ := Prod.ext (map_smulₛₗ _ _ _) (map_smulₛₗ _ _ _)

lemma pairs {M' N' : Type u} [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module S N']
    {g : M' →ₛₗ[σ] N'} (a : Spread f) (b : Spread g) : Spread (pair f g) := by
  intro Q _ _ u
  let h := (a.lift (u.comp (LinearMap.inl _ _ _))).coprod
    (b.lift (u.comp (LinearMap.inr _ _ _)))
  have he (x : M × M') : h (pair f g x) = u x := by
    change a.lift _ (f x.1) + b.lift _ (g x.2) = u x
    rw [a.apply,b.apply,LinearMap.comp_apply,LinearMap.comp_apply,←map_add]
    simp
  refine ⟨h,he,fun l hl => ?_⟩
  have e₁ : l.comp (LinearMap.inl S N N') = h.comp (LinearMap.inl S N N') := by
    apply a.ext
    intro x
    simpa only [pair,LinearMap.coe_mk,AddHom.coe_mk,map_zero,LinearMap.comp_apply,
      LinearMap.inl_apply] using (hl (x,0)).trans (he (x,0)).symm
  have e₂ : l.comp (LinearMap.inr S N N') = h.comp (LinearMap.inr S N N') := by
    apply b.ext
    intro x
    simpa only [pair,LinearMap.coe_mk,AddHom.coe_mk,map_zero,LinearMap.comp_apply,
      LinearMap.inr_apply] using (hl (0,x)).trans (he (0,x)).symm
  apply LinearMap.ext
  rintro ⟨x,y⟩
  have p : l (x,0) = h (x,0) := LinearMap.congr_fun e₁ x
  have q : l (0,y) = h (0,y) := LinearMap.congr_fun e₂ y
  rw [show (x,y) = (x,0)+(0,y) by simp,map_add,map_add,p,q]

end Spread

namespace Base
variable {D : Ch T}
lemma factor [RingHomCompTriple σ τ ρ] (a : Base σ X A) (b : Base ρ X D) :
    ∃ c : Base τ A D, ∀ x, c.f (a.f x) = b.f x := by
  obtain ⟨k,hk⟩ := a.free.factor (τ:=τ) b.f
  refine ⟨⟨k,a.free.cancel b.free hk,?_,?_⟩,hk⟩
  · intro n
    have h : (D.p n).comp k = k.comp (A.p n) := a.free.ext_sem (by
      intro x; rw [LinearMap.comp_apply,LinearMap.comp_apply,hk,a.p,hk,b.p])
    exact LinearMap.congr_fun h
  have h : D.d.comp k = k.comp A.d := a.free.ext_sem (by
    intro x; rw [LinearMap.comp_apply,LinearMap.comp_apply,hk,a.d,hk,b.d])
  exact LinearMap.congr_fun h
def up (a : Base σ X A) : Base σ X.up A.up where
  f := a.f
  free := a.free
  p := by rintro (_|i) x;exact (map_zero a.f).symm;exact a.p i _
  d := fun x => by rw [up_d,up_d,a.d,map_neg]

def cone (a : Base σ X A) (b : Base σ Y B) {f : X.V →ₗ[R] Y.V} {g : A.V →ₗ[S] B.V}
    (h : X.Map Y f) (k : A.Map B g) (e : ∀ x, g (a.f x) = b.f (f x)) :
    Base σ h.cone k.cone where
  f := Spread.pair b.f a.f
  free := b.free.pairs a.free
  p i x := Prod.ext (b.p i _) (a.up.p i _)
  d := by
    rintro ⟨y,x⟩
    change (B.d (b.f y) + g (a.f x),-A.d (a.f x)) = (b.f (Y.d y + f x),a.f (-X.d x))
    rw [map_add,map_neg,e,b.d,a.d]

def single {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    [Module.Projective R M] [Module.Finite R M] [Module.Projective S N] [Module.Finite S N]
    {f : M →ₛₗ[σ] N} (h : Spread f) : Base σ (one R M) (one S N) :=
  ⟨f,h,by rintro (_|i) x; rfl;exact (map_zero f).symm,fun _ => (map_zero f).symm⟩

def unit (σ : R →+* S) : Base σ (one R R) (one S S) := single (Spread.ring_ok σ)

end Base
end Serre.Ch
end
end

section
open Function
noncomputable section
universe u
namespace Serre.Ch
variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S}
  {X Y Z W : Ch R} {A B : Ch S}

abbrev duo (X Y : Ch R) : Ch R where
  V := X.V × Y.V
  top := max X.top Y.top
  p n := (X.p n).prodMap (Y.p n)
  d := X.d.prodMap Y.d
  pp i j x := by simp only [LinearMap.prodMap_apply,pp];split <;> rfl
  total x := by
    apply Prod.ext
    · simp only [Prod.fst_sum,LinearMap.prodMap_apply]; exact X.large_sum (le_max_left _ _) _
    · simp only [Prod.snd_sum,LinearMap.prodMap_apply]; exact Y.large_sum (le_max_right _ _) _
  dd _ := Prod.ext (X.dd _) (Y.dd _)
  dz _ := Prod.ext (X.dz _) (Y.dz _)
  ds i _ := Prod.ext (X.ds i _) (Y.ds i _)

lemma duo_at {n x y} : (duo X Y).At n (x,y) ↔ X.At n x ∧ Y.At n y := Prod.mk.injEq .. |>.to_iff
lemma duo_d (x y) : (duo X Y).d (x,y) = (X.d x,Y.d y) := rfl
lemma duo_p (n x y) : (duo X Y).p n (x,y) = (X.p n x,Y.p n y) := rfl
lemma inl (X Y : Ch R) : X.Map (duo X Y) (LinearMap.inl _ _ _) :=
  ⟨fun _ _ h => duo_at.mpr ⟨h,Y.at_zero _⟩,fun _ => Prod.ext rfl (map_zero Y.d)⟩
lemma inr (X Y : Ch R) : Y.Map (duo X Y) (LinearMap.inr _ _ _) :=
  ⟨fun _ _ h => duo_at.mpr ⟨X.at_zero _,h⟩,fun _ => Prod.ext (map_zero X.d) rfl⟩
lemma fst (X Y : Ch R) : (duo X Y).Map X (LinearMap.fst _ _ _) :=
  ⟨fun _ _ h => (duo_at.mp h).1,fun _ => rfl⟩
lemma snd (X Y : Ch R) : (duo X Y).Map Y (LinearMap.snd _ _ _) :=
  ⟨fun _ _ h => (duo_at.mp h).2,fun _ => rfl⟩
lemma duo_seq (X Y : Ch R) :
    SE X (duo X Y) Y (LinearMap.inl _ _ _) (LinearMap.snd _ _ _) where
  F := inl X Y
  G := snd X Y
  inj _ _ h := congrArg Prod.fst h
  sur y := ⟨(0,y),rfl⟩
  ex := by
    rintro ⟨x,y⟩
    change y = 0 ↔ ∃ z, (z,(0:Y.V)) = (x,y)
    simp [eq_comm]

lemma Map.prod {f : X.V →ₗ[R] Y.V} {g : Z.V →ₗ[R] W.V} (h : X.Map Y f) (k : Z.Map W g) :
    (duo X Z).Map (duo Y W) (f.prodMap g) :=
  ⟨fun i x hx => duo_at.mpr ⟨h.deg _ _ (duo_at.mp hx).1,k.deg _ _ (duo_at.mp hx).2⟩,
    fun _ => Prod.ext (h.comm _) (k.comm _)⟩
def Iso.prod (e : X.Iso Y) (l : Z.Iso W) : (duo X Z).Iso (duo Y W) :=
  ⟨e.e.prodCongr l.e,e.hom.prod l.hom⟩
def duo_swap (X Y : Ch R) : (duo X Y).Iso (duo Y X) :=
  ⟨LinearEquiv.prodComm _ _ _,⟨fun _ _ h => duo_at.mpr (duo_at.mp h).symm,fun _ => rfl⟩⟩
def duo_assoc (X Y Z : Ch R) : (duo (duo X Y) Z).Iso (duo X (duo Y Z)) :=
  ⟨LinearEquiv.prodAssoc _ _ _ _,⟨fun _ _ h => by
    exact duo_at.mpr ⟨(duo_at.mp (duo_at.mp h).1).1,duo_at.mpr
      ⟨(duo_at.mp (duo_at.mp h).1).2,(duo_at.mp h).2⟩⟩,fun _ => rfl⟩⟩

def Base.duoBase (a : Base σ X A) (b : Base σ Y B) : Base σ (duo X Y) (duo A B) :=
  ⟨Spread.pair a.f b.f,a.free.pairs b.free,fun _ _ => Prod.ext (a.p _ _) (b.p _ _),
    fun _ => Prod.ext (a.d _) (b.d _)⟩

lemma Map.cone_acyclic {f : X.V →ₗ[R] Y.V} (h : X.Map Y f)
    (he : ∀ n, Bijective (h.onH n)) : h.cone.Acyclic :=
  fun n => h.cone_vanish (fun i => (he i).1) (he n).2

lemma Map.cone_bij {f : X.V →ₗ[R] Y.V} (h : X.Map Y f) (he : Bijective f) :
    h.cone.Acyclic := by
  let e : X.Iso Y := ⟨LinearEquiv.ofBijective _ he,h⟩
  exact h.cone_acyclic fun i => (e.onH i).bijective

lemma Acyclic.up (h : X.Acyclic) : X.up.Acyclic := by
  rintro (_|i)
  · exact X.up_sub
  have := h i
  exact (X.upH i).symm.toEquiv.subsingleton

lemma Acyclic.down (h : X.up.Acyclic) : X.Acyclic := by
  intro i
  have := h (i+1)
  exact (X.upH i).toEquiv.subsingleton

lemma On.up {I : Ideal R} (h : X.On I) : X.up.On I := by
  intro K _ σ A a he
  let b := Base.canonical σ X
  exact (b.up.iso a).acyclic (h _ _ b he).up

lemma On.prod {I : Ideal R} (h : X.On I) (l : Y.On I) : (duo X Y).On I := by
  intro K _ σ A a he
  let b := Base.canonical σ X
  let c := Base.canonical σ Y
  exact ((b.duoBase c).iso a).acyclic ((duo_seq _ _).acyclic (h _ _ b he) (l _ _ c he))

lemma On.cone {I : Ideal R} (h : X.On I) (l : Y.On I) {f : X.V →ₗ[R] Y.V}
    (hf : X.Map Y f) : hf.cone.On I := by
  intro K _ σ A a he
  let b := Base.canonical σ X
  let c := Base.canonical σ Y
  exact ((b.cone c hf (b.map c hf) (b.apply c _)).iso a).acyclic
    ((b.map c hf).cone_seq.acyclic (l _ _ c he) (h _ _ b he).up)

def Base.transport (a : Base σ X A) (e : X.Iso Y) : Base σ Y A where
  f := a.f.comp e.e.symm.toLinearMap
  free := by
    intro Q _ _ g
    let l := a.free.lift (g.comp e.e.toLinearMap)
    have h (x) : l (a.f x) = g (e.e x) := a.free.apply _ _
    refine ⟨l,fun y => by rw [LinearMap.comp_apply,h]; simp,fun k hk => a.free.ext ?_⟩
    intro x
    simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,h]
      using hk (e.e x)
  p n x := by rw [LinearMap.comp_apply,LinearMap.comp_apply,a.p];exact congrArg a.f (e.symm.hom.p n x)
  d x := by rw [LinearMap.comp_apply,LinearMap.comp_apply,a.d];exact congrArg a.f (e.symm.hom.comm x)

lemma Iso.on {I : Ideal R} (e : X.Iso Y) (h : X.On I) : Y.On I := by
  intro K _ σ A a hk
  exact h σ A (a.transport e.symm) hk

def cone_zero (X Y : Ch R) : (Map.zero X Y).cone.Iso (duo Y X.up) :=
  ⟨LinearEquiv.refl _ _,⟨fun _ _ h => h,fun x => Prod.ext (add_zero _).symm rfl⟩⟩

end Serre.Ch
end
end

section
open Function Polynomial
noncomputable section
universe u
namespace Serre.Ch
variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S}
  {X Y Z W : Ch R} {A B : Ch S} {I : Ideal R}

abbrev polys (R : Type u) [CommRing R] := Polynomial R
abbrev atVal (r : R) : polys R →+* R := evalRingHom r
abbrev along (I : Ideal R) := I.map (C : R →+* polys R)
lemma along_ker (I : Ideal R) (σ : polys R →+* S) :
    along I ≤ RingHom.ker σ ↔ I ≤ RingHom.ker (σ.comp C) := Ideal.map_le_iff_le_comap

lemma Base.eval {D : Ch (polys R)} (a : Base C X D) (r : R) :
    ∃ b : Base (atVal r) D X, ∀ x, b.f (a.f x) = x := by
  haveI : RingHomCompTriple (C : R →+* polys R) (atVal r) (RingHom.id R) :=
    ⟨RingHom.ext fun x => by simp [atVal]⟩
  exact a.factor (Base.refl X)

lemma Base.vary {D : Ch (polys R)} (a : Base C X D) (σ : polys R →+* S)
    (b : Base (σ.comp C) X A) : ∃ c : Base σ D A, ∀ x, c.f (a.f x) = b.f x := by
  haveI : RingHomCompTriple (C : R →+* polys R) σ (σ.comp C) := ⟨rfl⟩
  exact a.factor b

lemma On.base {D : Ch (polys R)} (h : X.On I) (a : Base C X D) : D.On (along I) := by
  intro K _ σ B b he
  exact h _ _ (a.thenBase b) (mt (along_ker I σ).mpr he)
lemma On.weak {J : Ideal R} (h : X.On I) (e : J ≤ I) : X.On J := by
  intro K _ σ B b hb
  exact h _ _ b fun hi => hb (e.trans hi)
lemma On.top [IsNoetherianRing R] (h : X.On ⊤) : X.Acyclic := by
  intro n
  obtain ⟨m,hm⟩ := h.supported n (show (1:R) ∈ (⊤ : Ideal R) from Submodule.mem_top)
  rw [one_pow] at hm
  exact (subsingleton_iff_forall_eq 0).mpr fun x => (one_smul R x).symm.trans (Module.mem_annihilator.mp hm x)

structure Family (I : Ideal R) (X Y : Ch R) where
  obj : Ch (polys R)
  bound : obj.On (along I)
  start : Base (atVal 0) obj X
  stop : Base (atVal 1) obj Y

def Family.exterior (a : Family I X Y) (r : ℕ) (hr : 0 < r) :
    Family I (DK.lam X r) (DK.lam Y r) :=
  ⟨_,On.exterior a.bound r hr,a.start.exterior _,a.stop.exterior _⟩

structure Index (I : Ideal R) where
  val : Ch R → ℝ
  zero : ∀ {X}, X.Acyclic → val X = 0
  iso : ∀ {X Y}, X.Iso Y → val X = val Y
  plus : ∀ {X Y Z : Ch R} {f g}, SE X Y Z f g → X.On I → Z.On I → val Y = val X + val Z
  move : ∀ {X Y}, Family I X Y → val X = val Y

namespace Index
variable (v : Index I)
lemma duo_val (h : X.On I) (k : Y.On I) : v.val (duo X Y) = v.val X + v.val Y :=
  v.plus (duo_seq _ _) h k
lemma up_val (h : X.On I) : v.val X.up = -v.val X := by
  have e := v.plus (Map.id X).cone_seq h h.up
  rw [v.zero ((Map.id X).cone_bij bijective_id)] at e
  linarith
lemma cone_val {f : X.V →ₗ[R] Y.V} (hf : X.Map Y f) (h : X.On I) (k : Y.On I) :
    v.val hf.cone = v.val Y - v.val X := by
  rw [v.plus hf.cone_seq k h.up,v.up_val h,sub_eq_add_neg]
lemma invariant {f : X.V →ₗ[R] Y.V} (hf : X.Map Y f) (h : X.On I) (k : Y.On I)
    (ha : hf.cone.Acyclic) : v.val X = v.val Y :=
  (sub_eq_zero.mp ((v.cone_val hf h k).symm.trans (v.zero ha))).symm
lemma quasi {f : X.V →ₗ[R] Y.V} (hf : X.Map Y f) (h : X.On I) (k : Y.On I)
    (ha : ∀ n, Bijective (hf.onH n)) : v.val X = v.val Y :=
  v.invariant hf h k (hf.cone_acyclic ha)
end Index

def Iso.exterior (e : X.Iso Y) (r : ℕ) : (DK.lam X r).Iso (DK.lam Y r) :=
  let f := DK.emap r e.e.toLinearMap
  let g := DK.emap r e.e.symm.toLinearMap
  let a := DK.grade e.hom
  let b := DK.grade e.symm.hom
  have hf : f.comp g = LinearMap.id := by
    apply LinearMap.ext; intro y
    change DK.emap r _ (DK.emap r e.symm.e.toLinearMap y) = y
    rw [DK.emap_comp r b a,show e.e.toLinearMap.comp e.symm.e.toLinearMap = LinearMap.id
      from LinearMap.ext e.e.apply_symm_apply,DK.emap_id]
  have hg : g.comp f = LinearMap.id := by
    apply LinearMap.ext; intro x
    change DK.emap r e.symm.e.toLinearMap (DK.emap r e.e.toLinearMap x) = x
    rw [DK.emap_comp r a b,show e.symm.e.toLinearMap.comp e.e.toLinearMap = LinearMap.id
      from LinearMap.ext e.e.symm_apply_apply,DK.emap_id]
  ⟨LinearEquiv.ofLinearMap f g hf hg,DK.map_lam _ e.hom⟩

end Serre.Ch
end
end

section
open Function
noncomputable section
universe u
namespace Serre.Ch
variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S}
  {X Y Z : Ch R} {A B : Ch S} {I : Ideal R}

namespace Map
variable {f : X.V →ₗ[R] Y.V} {g : Y.V →ₗ[R] Z.V} (h : X.Map Y f) (k : Y.Map Z g)
lemma bij_of_cone (hc : h.cone.Acyclic) (n) : Bijective (h.onH n) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    rw [←h.cone_boundary,h.cone_seq.ex_right] at hx
    obtain ⟨v,hv⟩ := hx
    have : X.upH n x = 0 :=
      hv.symm.trans ((congrArg _ (@Subsingleton.elim _ (hc _) v 0)).trans (map_zero _))
    exact (X.upH n).injective (this.trans (map_zero _).symm)
  intro y
  exact (h.cone_exact n y).mp (@Subsingleton.elim _ (hc _) _ _)

lemma acyclic_comp (ha : h.cone.Acyclic) (hb : k.cone.Acyclic) :
    (k.comp h).cone.Acyclic := by
  apply cone_acyclic
  intro n
  rw [show (k.comp h).onH n = (k.onH n).comp (h.onH n) from LinearMap.ext (h.onH_comp k n)]
  exact (k.bij_of_cone hb n).comp (h.bij_of_cone ha n)

lemma on_comp (ha : h.cone.On I) (hb : k.cone.On I) : (k.comp h).cone.On I := by
  intro K _ σ A a hi
  let x := Base.canonical σ X
  let y := Base.canonical σ Y
  let z := Base.canonical σ Z
  let u := x.map y h
  let v := y.map z k
  have e t : ((y.lin z g).comp (x.lin y f)) (x.f t) = z.f ((g.comp f) t) := by
    simp only [LinearMap.comp_apply,Base.apply]
  apply ((x.cone z (k.comp h) (v.comp u) e).iso a).acyclic
  exact u.acyclic_comp v (ha _ _ (x.cone y h u (x.apply _ _)) hi)
    (hb _ _ (y.cone z k v (y.apply _ _)) hi)

lemma on_cone_of {J : Ideal R} (p : ∀ {K : Type u} [Field K] (σ : R →+* K),
    ¬ J ≤ RingHom.ker σ → ∃ A B : Ch K, ∃ a : Base σ X A, ∃ b : Base σ Y B,
      ∃ l : A.V →ₗ[K] B.V, ∃ hl : A.Map B l, (∀ x, l (a.f x) = b.f (f x)) ∧ hl.cone.Acyclic) :
    h.cone.On J := by
  intro K _ σ C c hσ
  obtain ⟨A,B,a,b,l,hl,he,ha⟩ := p σ hσ
  exact ((a.cone b h hl he).iso c).acyclic ha

def octIn (h : X.Map Y f) (k : Y.Map Z g) :
    h.cone.V →ₗ[R] (duo (k.comp h).cone (Map.id Y).cone).V where
  toFun x := ((g x.1,x.2),(x.1,f x.2))
  map_add' _ _ := Prod.ext (Prod.ext (map_add g _ _) rfl) (Prod.ext rfl (map_add f _ _))
  map_smul' _ _ := Prod.ext (Prod.ext (map_smul g _ _) rfl) (Prod.ext rfl (map_smul f _ _))

def octOut (h : X.Map Y f) (k : Y.Map Z g) :
    (duo (k.comp h).cone (Map.id Y).cone).V →ₗ[R] k.cone.V where
  toFun x := (x.1.1 - g x.2.1, f x.1.2 - x.2.2)
  map_add' := by
    rintro ⟨⟨_,_⟩,_,_⟩ ⟨⟨_,_⟩,_,_⟩
    simp only [Prod.mk_add_mk,map_add,Prod.mk.injEq]
    constructor <;> abel
  map_smul' := by
    rintro r ⟨⟨_,_⟩,_,_⟩
    simp only [Prod.smul_mk,map_smul,smul_sub,RingHom.id_apply]

lemma oct_seq : SE h.cone (duo (k.comp h).cone (Map.id Y).cone) k.cone
    (octIn h k) (octOut h k) where
  F := by
    constructor
    · intro i x hx
      have hy : Y.At i x.1 := congrArg Prod.fst (show h.cone.p i x = x from hx)
      have ht : X.up.At i x.2 := congrArg Prod.snd (show h.cone.p i x = x from hx)
      exact duo_at.mpr ⟨Prod.ext (k.deg _ _ hy) ht,Prod.ext hy (h.up.deg _ _ ht)⟩
    rintro ⟨y,x⟩
    change ((Z.d (g y) + g (f x), -X.d x),(Y.d y + f x, -Y.d (f x))) =
      ((g (Y.d y + f x),-X.d x),(Y.d y + f x, f (-X.d x)))
    rw [map_add,k.comm,h.comm,map_neg]
  G := by
    constructor
    · intro i x hx
      obtain ⟨a,b⟩ := duo_at.mp hx
      have hz : Z.At i x.1.1 := congrArg Prod.fst (show (k.comp h).cone.p i x.1 = _ from a)
      have ht : X.up.At i x.1.2 := congrArg Prod.snd (show (k.comp h).cone.p i x.1 = _ from a)
      have hy : Y.At i x.2.1 := congrArg Prod.fst (show (Map.id Y).cone.p i x.2 = _ from b)
      have hu : Y.up.At i x.2.2 := congrArg Prod.snd (show (Map.id Y).cone.p i x.2 = _ from b)
      exact Prod.ext (hz.sub (k.deg _ _ hy)) ((h.up.deg _ _ ht).sub hu)
    rintro ⟨⟨z,x⟩,y,t⟩
    change (Z.d (z - g y) + g (f x - t), -Y.d (f x - t)) =
      ((Z.d z + g (f x)) - g (Y.d y + t), f (-X.d x) - (-Y.d t))
    rw [map_sub,map_sub,map_sub,map_add,h.comm,k.comm,map_neg]
    apply Prod.ext <;> dsimp <;> abel
  inj x y e := Prod.ext (congrArg (fun t => t.2.1) e) (congrArg (fun t => t.1.2) e)
  sur := by
    rintro ⟨z,y⟩
    refine ⟨((z,0),(0,-y)),?_⟩
    change (z - g 0,f 0 - -y) = _
    simp
  ex := by
    rintro ⟨⟨z,x⟩,y,t⟩
    change (z - g y, f x - t) = (0,0) ↔ ∃ s : Y.V × X.V, ((g s.1,s.2),(s.1,f s.2)) = _
    constructor
    · intro e
      rw [Prod.mk.injEq,sub_eq_zero,sub_eq_zero] at e
      exact ⟨(y,x),by rw [e.1,e.2]⟩
    rintro ⟨⟨w,u⟩,e⟩
    simp only [Prod.mk.injEq] at e
    rw [←e.1.1,←e.1.2,←e.2.1,←e.2.2,sub_self,sub_self]

lemma oct_val (v : Index I) (ha : h.cone.On I) (hb : k.cone.On I) :
    v.val (k.comp h).cone = v.val h.cone + v.val k.cone := by
  have e := v.plus (h.oct_seq k) ha hb
  rw [v.duo_val (h.on_comp k ha hb) ((Map.cone_of_id Y).on _),v.zero (Map.cone_of_id Y),add_zero] at e
  exact e

end Map
end Serre.Ch
end
end

section
open Function
noncomputable section
universe u
namespace Serre.Ch
variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S}
  {X Y Z W : Ch R} {A B : Ch S} {I : Ideal R}
namespace Map
variable {f : X.V →ₗ[R] Y.V} {g : Z.V →ₗ[R] W.V} (h : X.Map Y f) (k : Z.Map W g)
def cone_congr (a : X.Iso Z) (b : Y.Iso W) (e : ∀ x, b.e (f x) = g (a.e x)) :
    h.cone.Iso k.cone where
  e := b.e.prodCongr a.e
  hom := by
    constructor
    · intro n x hx
      have he : h.cone.p n x = x := hx
      exact Prod.ext (b.hom.deg n x.1 (congrArg Prod.fst he))
        (a.hom.up.deg n x.2 (congrArg Prod.snd he))
    rintro ⟨y,x⟩
    change (W.d (b.e y) + g (a.e x), -Z.d (a.e x)) =
      (b.e (Y.d y + f x),a.e (-X.d x))
    rw [map_add,map_neg,e]
    exact Prod.ext (congrArg (· + _) (b.hom.comm y)) (congrArg Neg.neg (a.hom.comm x))

lemma square_val (v : Index I) (hh : h.cone.On I) (hk : k.cone.On I)
    {p : X.V →ₗ[R] Z.V} {q : Y.V →ₗ[R] W.V} (a : X.Map Z p) (b : Y.Map W q)
    (ha : a.cone.Acyclic) (hb : b.cone.Acyclic) (e : ∀ x, q (f x) = g (p x)) :
    v.val h.cone = v.val k.cone := by
  have H := h.oct_val b v hh (hb.on _)
  have K := a.oct_val k v (ha.on _) hk
  rw [v.zero hb,add_zero] at H
  rw [v.zero ha,zero_add] at K
  rw [←H,←K]
  exact v.iso ((b.comp h).cone_congr (k.comp a) (.refl _) (.refl _) e)

lemma iso_val (v : Index I) (a : X.Iso Z) (b : Y.Iso W)
    (e : ∀ x, b.e (f x) = g (a.e x)) : v.val h.cone = v.val k.cone :=
  v.iso (h.cone_congr k a b e)

lemma e_comp {l : Y.V →ₗ[R] Z.V} (hl : Y.Map Z l) (r : ℕ) (n : ℕ)
    (v : (DK.lam X r).H n) :
    (DK.map_lam r (hl.comp h)).onH n v =
    (DK.map_lam r hl).onH n ((DK.map_lam r h).onH n v) := by
  rw [←onH_comp]
  exact onH_congr _ _ (fun x => (DK.emap_comp r (DK.grade h) (DK.grade hl) x).symm) n v

lemma e_id (X : Ch R) (r n) (v : (DK.lam X r).H n) :
    (DK.map_lam r (Map.id X)).onH n v = v :=
  (onH_congr _ (Map.id _) (DK.emap_id _) n v).trans (onH_id _ _ _)

lemma e_retract {l : Y.V →ₗ[R] X.V} (hl : Y.Map X l) (e : ∀ x, f (l x) = x)
    (ha : X.Null X (LinearMap.id - l.comp f)) (r) : (DK.map_lam r h).cone.Acyclic := by
  apply cone_acyclic
  intro n
  let u := (DK.map_lam r h).onH n
  let v := (DK.map_lam r hl).onH n
  have ev : LeftInverse v u := by
    intro x
    change (DK.map_lam r hl).onH n ((DK.map_lam r h).onH n x) = x
    rw [←e_comp h hl]
    exact DK.retraction_onH r (hl.comp h) (by intro y; simp only [LinearMap.comp_apply,e]) ha _ _
  have eu : LeftInverse u v := by
    intro x
    change (DK.map_lam r h).onH n ((DK.map_lam r hl).onH n x) = x
    rw [←e_comp hl h]
    have H : f.comp l = LinearMap.id := LinearMap.ext e
    exact (onH_congr _ (DK.map_lam r (Map.id Y)) (by rw [H];intros;rfl) n x).trans (e_id _ _ _ _)
  exact ⟨ev.injective,eu.surjective⟩

lemma e_bij (hf : Bijective f) (r) : (DK.map_lam r h).cone.Acyclic := by
  let e : X.Iso Y := ⟨LinearEquiv.ofBijective _ hf,h⟩
  exact (DK.map_lam _ h).cone_bij (e.exterior r).e.bijective

end Map

abbrev cut (X : Ch R) (r : R) := (X.mult r).cone
lemma cut_acyclic {s : R} (X : Ch R) (h : IsUnit s) : (X.cut s).Acyclic :=
  (X.mult s).cone_bij (show Bijective (fun x : X.V => s • x) from h.smul_bijective)

def Base.cut (a : Base σ X A) (s : R) : Base σ (X.cut s) (A.cut (σ s)) :=
  a.cone a (X.mult s) (A.mult (σ s)) (by intro; simp only [LinearMap.smul_apply,
    LinearMap.id_apply,map_smulₛₗ])

lemma On.cut {J : Ideal R} {s : R} (h : X.On I) (hj : J ≤ I ⊔ Ideal.span {s}) :
    (X.cut s).On J := by
  intro K _ σ A a he
  let b := Base.canonical σ X
  apply ((b.cut s).iso a).acyclic
  by_cases hs : σ s = 0
  · have hk : ¬ I ≤ RingHom.ker σ :=
      fun e => he (hj.trans (sup_le e (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hs))))
    have ha := h σ _ b hk
    exact ((Base.expand σ X).mult _).cone_seq.acyclic ha ha.up
  exact cut_acyclic _ (isUnit_iff_ne_zero.mpr hs)

lemma cut_iter (s : R) (h : (X.cut s).On I) (v : Index I) (n : ℕ) :
    (X.cut (s^n)).On I ∧ v.val (X.cut (s^n)) = n * v.val (X.cut s) := by
  induction n with
  | zero =>
    have e : (X.cut (s^0)).Acyclic := cut_acyclic _ (by simp)
    exact ⟨e.on _,by rw [v.zero e];simp⟩
  | succ n ih =>
    let a := (X.mult (s^n)).comp (X.mult s)
    let b := X.mult (s^(n+1))
    have e : a.cone.Iso b.cone := a.cone_congr b (.refl _) (.refl _) (by
      intro x
      change s^n • s • x = s^(n+1) • x
      rw [smul_smul,pow_succ])
    refine ⟨e.on ((X.mult s).on_comp _ h ih.1),?_⟩
    have hw := (X.mult s).oct_val _ v h ih.1
    rw [v.iso e,ih.2] at hw
    rw [hw,Nat.cast_succ];ring

end Serre.Ch
end
end

end SerrePositiveModulesAux
