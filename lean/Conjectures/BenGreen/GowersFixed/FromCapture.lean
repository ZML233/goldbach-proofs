import Conjectures.BenGreen.GowersFixed.Leading
import Conjectures.BenGreen.GowersFixed.SamplePower
import Conjectures.BenGreen.GowersFixed.Sampling

-- SPDX-License-Identifier: Apache-2.0

/-! The first-order product formula after the lower coefficients vanish. -/
noncomputable section
namespace BGFixed.Chart
open Finset Function Module
open scoped BigOperators Classical

variable {ι K V W : Type} [DecidableEq ι] [Fintype ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {s t J I : Finset ι} {f : (ι → V) → W} {g : (ι → V) → K}

variable {A B D : Tests ι K V} {m n k : ℕ} {a : ι → V} {U : Submodule K (ι → V)}
  {v : (ι → V) → Data ι V}
  {b C r : ℕ} {P : (ι → V) → Prop} {E : SystemEq ι K V}

structure MatchAt (A : Tests ι K V) (a : ι → V) (g h : (ι → V) → K) : Prop where
  grad : ∀ w, diff w g a = diff w h a
  value : ∀ (w : Data ι V) (J : Finset ι), J.Nonempty → Kills a A (J.card-1) w →
    read w a (blocks ι) J g = read w a (blocks ι) J h

variable {g' h h' : (ι → V) → K}

omit [Module K V] in
lemma MatchAt.refl (A : Tests ι K V) (a : ι → V) (g : (ι → V) → K) : MatchAt A a g g :=
  ⟨fun _ => rfl,fun _ _ _ _ => rfl⟩

omit [Module K V] in
lemma MatchAt.add (hg : MatchAt A a g g') (hh : MatchAt A a h h') :
    MatchAt A a (g+h) (g'+h') where
  grad w := by rw [diff_add,diff_add,Pi.add_apply,Pi.add_apply,hg.grad,hh.grad]
  value w J hj hk := by rw [read_add,read_add,hg.value w J hj hk,hh.value w J hj hk]

omit [Module K V] in
lemma MatchAt.scale (hg : MatchAt A a g g') (c : K) : MatchAt A a (c • g) (c • g') where
  grad w := by rw [diff_smul,diff_smul,Pi.smul_apply,Pi.smul_apply,hg.grad]
  value w J hj hk := by rw [read_smul,read_smul,hg.value w J hj hk]

omit [Module K V] in
lemma MatchAt.mul (hg : Supported s g) (hh : Supported t h) (hd : Disjoint s t)
    (hm : g ∈ A) (a : ι → V) : MatchAt A a (g*h) (g a • h + h a • g) where
  grad w := by
    have he : g*h = fun x => g x • h x := rfl
    rw [he,diff_times hg hh hd,diff_add,diff_smul,diff_smul]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  value w J hj hk := by
    have he : g*h = fun x => g x • h x := rfl
    rw [he,read_times hg hh hd,read_add,read_smul,read_smul,starProd]
    rw [← add_sum_erase _ _ (show ∅ ∈ J.powerset by simp), sum_eq_single J]
    · simp only [read_empty,show J \ J = ∅ by simp,sdiff_empty,smul_eq_mul]
      ring
    · intro I hi hn
      obtain ⟨hne,hI⟩ := mem_erase.mp hi
      have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hI,hn⟩)
      have hh' := hk I (nonempty_iff_ne_empty.mpr hne) (by omega) _ hm
      simp only [hh',zero_smul]
    simp [hj.ne_empty]

end BGFixed.Chart

end

/-! A fixed lower-degree replacement modulo the fixed factors. -/
noncomputable section
namespace BGFixed.Chart
open Finset Function Module
open scoped BigOperators Classical

variable {ι K V W : Type} [DecidableEq ι] [Fintype ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {s t J I : Finset ι} {f : (ι → V) → W} {g : (ι → V) → K}

variable {A B D : Tests ι K V} {m n k : ℕ} {a : ι → V} {U : Submodule K (ι → V)}
  {v : (ι → V) → Data ι V}
  {b C r : ℕ} {P : (ι → V) → Prop} {E : SystemEq ι K V}

def Replace (P : (ι → V) → Prop) (A : Tests ι K V) (k : ℕ) (g : (ι → V) → K) :=
  ∃ h, Graded K k h ∧ ∀ a, P a → ∃ u ∈ A, MatchAt A a g (h+u)

lemma Replace.low (P : (ι → V) → Prop) (A : Tests ι K V) (h : Graded K k g) :
    Replace P A k g := by
  refine ⟨_,h,fun a _ => ⟨0,A.zero_mem,?_⟩⟩
  rw [add_zero]
  exact .refl ..

lemma Replace.add {h : (ι → V) → K} (hg : Replace P A k g) (hh : Replace P A k h) :
    Replace P A k (g+h) := by
  obtain ⟨g',hg',eg⟩ := hg
  obtain ⟨h',hh',eh⟩ := hh
  refine ⟨_,hg'.add hh',fun a ha => ?_⟩
  obtain ⟨u,hu,eu⟩ := eg a ha
  obtain ⟨w,hw,ew⟩ := eh a ha
  refine ⟨_,A.add_mem hu hw,?_⟩
  rw [add_add_add_comm]
  exact eu.add ew

lemma Replace.sum {α : Type} {L : Finset α} {F : α → (ι → V) → K}
    (h : ∀ i ∈ L, Replace P A k (F i)) :
    Replace P A k (∑ i ∈ L, F i) := by
  induction L using Finset.induction_on with
  | empty => rw [sum_empty]; exact .low _ _ .zero
  | @insert i L hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

def FixedValues (P : (ι → V) → Prop) (E : SystemEq ι K V) :=
  ∃ x, ∀ a, P a → ∀ e ∈ E, e.2 a = e.2 x

lemma Belongs.replace (hg : Belongs E s g) (hE : Lower E (k+1))
    (hs : s.card = k+1) (hp : FixedValues P E) : Replace P (spanTests E) k g := by
  obtain ⟨x,hp⟩ := hp
  induction hg with
  | zero => exact .low _ _ .zero
  | @prod I f u he hi hu =>
    have hf := hE.1 (I,f) he
    have hh : I.Nonempty := hf.1
    have hh' : (s \ I).card ≤ k := by
      rw [card_sdiff_of_subset hi]
      have := card_pos.mpr hh
      omega
    have hm : f ∈ spanTests E := Submodule.subset_span ⟨⟨(I,f),he⟩,rfl⟩
    refine ⟨_,(Graded.pure hh' hu).scale (f x),fun a ha =>
      ⟨_,(spanTests E).smul_mem (u a) hm,?_⟩⟩
    rw [← (show f a = f x from hp _ ha _ he)]
    exact MatchAt.mul (show Supported I f from hf.2.2.same) hu.same sdiff_disjoint.symm hm a
  | add _ _ h h' => exact h.add h'

lemma replace_total (h : Graded K (k+1) g) (hE : Lower E (k+1))
    (hp : FixedValues P E) (hg : ∀ I ∈ layer ι (k+1), Belongs E I (top I g)) :
    Replace P (spanTests E) k g := by
  have hh := (Replace.low P (spanTests E) h.lower).add
    (Replace.sum (fun I hi => (hg I hi).replace hE (mem_layer.mp hi) hp))
  rwa [sub_add_cancel] at hh

end BGFixed.Chart

end

/-! Selecting a replacement per basis element controls the dimension of the new tests. -/
noncomputable section
namespace BGFixed.Chart
open Finset Function Module
open scoped BigOperators Classical

variable {ι K V W : Type} [DecidableEq ι] [Fintype ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {s t J I : Finset ι} {f : (ι → V) → W} {g : (ι → V) → K}

variable {A B D : Tests ι K V} {m n k : ℕ} {a : ι → V} {U : Submodule K (ι → V)}
  {v : (ι → V) → Data ι V}
  {b C r : ℕ} {P : (ι → V) → Prop} {E : SystemEq ι K V}

def represented (A B : Tests ι K V) (a : ι → V) : Tests ι K V :=
  { carrier := {g | ∃ u ∈ B, MatchAt A a g u},
    zero_mem' := ⟨0,B.zero_mem,.refl ..⟩, add_mem' := by
      rintro g h ⟨u,hu,eu⟩ ⟨w,hw,ew⟩
      exact ⟨_,B.add_mem hu hw,eu.add ew⟩,
    smul_mem' := by
      rintro c g ⟨u,hu,eu⟩
      exact ⟨_,B.smul_mem c hu,eu.scale c⟩ }

def extractable (A : Tests ι K V) (k : ℕ) (E : SystemEq ι K V) : Tests ι K V :=
  A ⊓ ⨅ (I : layer ι k), (ideal E I.val).comap (leadingMap I.val)

omit [DecidableEq ι] [Module K V] [Fintype ι] in
lemma dim_sup [FiniteDimensional K ((ι → V) → K)] (A B : Tests ι K V) :
    finrank K ↥(A ⊔ B) ≤ finrank K A + finrank K B := by
  have := Submodule.finrank_sup_add_finrank_inf_eq A B
  omega

omit [Fintype ι] in
lemma Degree.sup (ha : Degree A k) (hb : Degree B k) : Degree (A ⊔ B) k := by
  intro g hg
  obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hg
  exact (ha _ hu).add (hb _ hw)

omit [Fintype ι] in
lemma Degree.range {α : Type} {F : α → (ι → V) → K} (h : ∀ i, Graded K k (F i)) :
    Degree (Submodule.span K (Set.range F)) k := by
  intro g hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨i,rfl⟩ := hg
    exact h i
  | zero => exact .zero
  | add _ _ _ _ h h' => exact h.add h'
  | smul c _ _ h => exact h.scale c

lemma Lower.degree (he : Lower E (k+1)) : Degree (spanTests E) k :=
  Degree.range (fun e => .pure (Nat.le_of_lt_succ (he.2 _ e.property)) (he.1 _ e.property).2.2)

lemma mem_extractable :
    g ∈ extractable A k E ↔ g ∈ A ∧ ∀ I ∈ layer ι k, Belongs E I (top I g) := by
  simp only [extractable,Submodule.mem_inf,Submodule.mem_iInf,Submodule.mem_comap]
  exact and_congr_right fun _ => ⟨fun h I hi => h ⟨I,hi⟩,fun h I => h I I.property⟩

lemma select_lower [Fintype V] (hA : Degree A (k+1)) (he : Lower E (k+1))
    (hf : FixedValues P E) :
    ∃ B : Tests ι K V, Degree B k ∧ finrank K B ≤ finrank K A + E.card ∧ spanTests E ≤ B ∧
      ∀ a, P a → extractable A (k+1) E ≤ represented (spanTests E) B a := by
  let D := extractable A (k+1) E
  let e := finBasis K D
  have hd : D ≤ A := inf_le_left
  have h (i : Fin (finrank K D)) : Replace P (spanTests E) k (e i).val :=
    replace_total (hA _ (hd (e i).property)) he hf (mem_extractable.mp (e i).property).2
  unfold Replace at h
  choose F hF hrep using h
  let B := Submodule.span K (Set.range F)
  have hc : finrank K B ≤ finrank K A := (finrank_range_le_card F).trans
    ((Fintype.card_fin _).le.trans (Submodule.finrank_mono hd))
  refine ⟨B ⊔ spanTests E,(Degree.range hF).sup he.degree,
    (dim_sup _ _).trans (Nat.add_le_add hc (spanTests_dim _)),le_sup_right,fun a ha => ?_⟩
  let U := represented (spanTests E) (B ⊔ spanTests E) a
  suffices hh : (⊤ : Submodule K D) ≤ U.comap D.subtype from
    fun g hg => hh (show (⟨g,hg⟩ : D) ∈ (⊤ : Submodule K D) from Submodule.mem_top)
  rw [← e.span_eq,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  obtain ⟨u,hu,hmu⟩ := hrep i a ha
  exact ⟨_,Submodule.add_mem_sup (Submodule.subset_span ⟨i,rfl⟩) hu,hmu⟩

end BGFixed.Chart

end

/-! Fixing the values of the physical factors and descending one degree. -/
noncomputable section
namespace BGFixed.Chart
open Finset Function Module
open scoped BigOperators Classical

variable {ι K V W : Type} [DecidableEq ι] [Fintype ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {s t J I : Finset ι} {f : (ι → V) → W} {g : (ι → V) → K}

variable {A B D : Tests ι K V} {m n k : ℕ} {a : ι → V} {U : Submodule K (ι → V)}
  {v : (ι → V) → Data ι V}
  {b C r : ℕ} {P : (ι → V) → Prop} {E : SystemEq ι K V}

lemma choose_color {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (Q : X → Prop) (c : X → Y) :
    ∃ y, prob Q * (Fintype.card Y : ℝ)⁻¹ ≤ prob (fun x => Q x ∧ c x = y) := by
  let R (y : Y) (x : X) := Q x ∧ c x = y
  have h : prob Q * (Fintype.card Y : ℝ)⁻¹ ≤ 𝔼 y, prob (R y) := by
    rw [Fintype.expect_eq_sum_div_card,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right
      (prob_sum_bound univ R (fun x hx => ⟨c x,mem_univ _,hx,rfl⟩)) (Nat.cast_nonneg _)
  obtain ⟨y,_,hy⟩ := exists_le_of_le_expect univ_nonempty h
  exact ⟨_,hy⟩

variable [Fintype K] [Fintype V] {d : ℕ}

omit [Module K V] [AddCommGroup V] in
lemma fix_values (E : SystemEq ι K V) (hp : 0 < prob P) :
    ∃ Q : (ι → V) → Prop, (∀ a, Q a → P a) ∧
      prob P * scaleF K E.card ≤ prob Q ∧ FixedValues Q E := by
  let c (x : ι → V) (e : E) := e.val.2 x
  obtain ⟨y,hy⟩ := choose_color P c
  rw [Fintype.card_fun,Fintype.card_coe,Nat.cast_pow] at hy
  obtain ⟨x,_,hx⟩ := prob_pos ((mul_pos hp (scale_pos K E.card)).trans_le hy)
  exact ⟨_,fun _ h => h.1,hy,⟨x,fun a ha e he => congrFun (ha.2.trans hx.symm) ⟨e,he⟩⟩⟩

def MovesTo (A B : Tests ι K V) (a : ι → V) := kernel A a ≤ represented B B a

def shiftPrice (C d n : ℕ) := 2+layerPrice C d n+layerPrice C d n

lemma lower_step (hC : Captures ι K V d C) (hA : Degree A (k+1))
    (hb : 0 < b) (hd : finrank K A ≤ b) (hk : 2 ≤ k+1) (hk' : k+1 ≤ d)
    (hp : scaleF K b ≤ prob P) :
    ∃ B : Tests ι K V, Degree B k ∧ finrank K B ≤ shiftPrice C d (Fintype.card ι)*b ∧
      scaleF K (shiftPrice C d (Fintype.card ι)*b) ≤
        prob (fun a => P a ∧ MovesTo A B a) := by
  obtain ⟨E,hE,he,hpE⟩ := capture_all hC hA hb hd hk hk' hp
  obtain ⟨Q,hq,hpQ,hf⟩ := fix_values E ((scale_pos _ _).trans_le hpE)
  obtain ⟨B,hB,hbB,hEB,hrep⟩ := select_lower hA hE hf
  unfold shiftPrice
  rw [add_mul]
  refine ⟨B,hB,hbB.trans (by rw [add_mul]; omega),?_⟩
  rw [scale_add]
  refine (mul_le_mul hpE (scale_le.mpr he) (scale_pos _ _).le (prob_nn _)).trans
    (hpQ.trans (prob_mono fun a ha => ⟨(hq a ha).1,fun g hg => ?_⟩))
  have hh : g ∈ extractable A (k+1) E :=
    mem_extractable.mpr ⟨hg.1,fun I hi => (hq a ha).2 I hi g hg⟩
  obtain ⟨u,hu,hu'⟩ := hrep a ha hh
  refine ⟨u,hu,hu'.grad,fun w J hj h => ?_⟩
  exact hu'.value w J hj (fun I hi hn f hf => h I hi hn f (hEB hf))

end BGFixed.Chart

end

/-! Critical-kernel refinement from the common physical factors principle. -/
noncomputable section
namespace BGFixed.Chart
open Finset Function Module
open scoped BigOperators Classical

variable {ι K V W : Type} [DecidableEq ι] [Fintype ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {s t J I : Finset ι} {f : (ι → V) → W} {g : (ι → V) → K}

variable {A B D : Tests ι K V} {m n k : ℕ} {a : ι → V} {U : Submodule K (ι → V)}
  {v : (ι → V) → Data ι V}
  {b C r : ℕ} {P : (ι → V) → Prop} {E : SystemEq ι K V}

omit [Module K V] in
lemma MovesTo.trans (h : MovesTo A B a) (hBD : B ≤ D) (hD : Covers B D a) :
    Covers A (A ⊔ D) a := by
  intro w J hj hk g hg hcrit
  obtain ⟨f,hf,hm⟩ := h (show g ∈ kernel A a from ⟨hg,hcrit⟩)
  have hd : Kills a D (J.card-1) w :=
    fun I hi hn f hf => hk I hi hn f (le_sup_right (a := A) hf)
  have he := hm.value w J hj (fun I hi hn f hf => hd I hi hn f (hBD hf))
  exact he.trans (hD _ J hj hd _ hf (fun v => (hm.grad v).symm.trans (hcrit v)))

lemma covers_linear (hA : Degree A 1) (a : ι → V) : Covers A A a := by
  intro w J hj _ g hg hcrit
  have he : g = fun _ => g 0 := funext fun x =>
    ((hA _ hg).one a x).trans (by rw [hcrit,add_zero])
  rw [he]
  exact read_const w a _ hj _

def refPrice (C d n : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => 1 + refPrice C d n i * shiftPrice C d n

lemma refPrice_pos (C d n k : ℕ) : 0 < refPrice C d n k := by
  cases k <;> rw [refPrice] <;> omega

variable [Fintype K] [Fintype V] {d : ℕ}

lemma refines_from (hC : Captures ι K V d C) (hk : k+1 ≤ d) :
    Refines ι K V (k+1) (refPrice C d (Fintype.card ι) k) := by
  induction k with
  | zero =>
    intro A hA b _ hd P hp
    rw [refPrice,one_mul]
    exact ⟨A,le_rfl,hA,hd,hp.trans (prob_mono (fun a ha => ⟨ha,covers_linear hA a⟩))⟩
  | succ k ih =>
    intro A hA b hb hd P hp
    obtain ⟨B,hB,hbB,hP⟩ := lower_step hC hA hb hd (by omega) hk hp
    have hs : 0 < shiftPrice C d (Fintype.card ι) := by unfold shiftPrice; omega
    obtain ⟨D,hBD,hD,hbD,hP'⟩ := ih (by omega) B hB _ (Nat.mul_pos hs hb) hbB _ hP
    rw [refPrice,add_mul,one_mul,mul_assoc]
    refine ⟨A ⊔ D,le_sup_left,hA.sup (fun g hg => (hD _ hg).mono (by omega)),
      (dim_sup _ _).trans (Nat.add_le_add hd hbD),?_⟩
    exact (scale_le.mpr (Nat.le_add_left _ _)).trans
      (hP'.trans (prob_mono fun a ha => ⟨ha.1.1,ha.1.2.trans hBD ha.2⟩))

def AllCapture : Prop :=
  ∀ p : ℕ, ∀ [Fact p.Prime], 5 ≤ p → ∀ d : ℕ, 1 ≤ d → d+2 < p →
    ∃ C : ℕ, ∀ n, Captures (Fin d) (ZMod p) (Vec p n) d C

theorem refinements (h : AllCapture) : Fit.Refinements := by
  intro p _ hp d hd hd'
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨C,hC⟩ := h p hp _ hd hd'
    exact ⟨_,refPrice_pos ..,fun n => refines_from (hC n) le_rfl⟩

end BGFixed.Chart

end
