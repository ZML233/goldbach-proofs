import Conjectures.BenGreen.GowersFixed.SquareFree

-- SPDX-License-Identifier: Apache-2.0

/-! Duality for the image of the differential of a test space. -/
noncomputable section
namespace BGFixed.Chart
open Finset Function Module
open scoped BigOperators Classical

variable {ι K V W : Type} [DecidableEq ι] [Fintype ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {s t J I : Finset ι} {f : (ι → V) → W} {g : (ι → V) → K}

abbrev Tests (ι K V : Type) [Field K] [AddCommGroup V] :=
  Submodule K ((ι → V) → K)

variable {A B : Tests ι K V} {m k : ℕ} {a : ι → V} {U : Submodule K (ι → V)}

def Degree (A : Tests ι K V) (k : ℕ) := ∀ g ∈ A, Graded K k g

def Critical (a : ι → V) (g : (ι → V) → K) := ∀ w, diff w g a = 0

def Full (A : Tests ι K V) (a : ι → V) (U : Submodule K (ι → V)) :=
  ∀ g ∈ A, (∀ w ∈ U, diff w g a = 0) → Critical a g

lemma Full.sub (h : Full B a U) (hAB : A ≤ B) : Full A a U :=
  fun g hg => h g (hAB hg)

def slope (hA : Degree A k) (a : ι → V) (U : Submodule K (ι → V)) :
    A →ₗ[K] Dual K U where
  toFun g := ((hA _ g.property).lin a).comp U.subtype
  map_add' g h := by ext; simp [diff_add]
  map_smul' c g := by ext; simp [diff_smul]

@[simp] lemma slope_apply (hA : Degree A k) (a : ι → V) (U : Submodule K (ι → V))
    (g : A) (w : U) : slope hA a U g w = diff w.val g.val a := by
  simp [slope]

lemma solver [FiniteDimensional K V] (hA : Degree A k) (hu : Full A a U) :
    ∃ C : Dual K A →ₗ[K] (ι → V),
    (∀ φ, C φ ∈ U) ∧
    ∀ φ, (∀ g : A, Critical a g.val → φ g = 0) →
      ∀ g : A, diff (C φ) g.val a = φ g := by
  let L := slope hA a U
  obtain ⟨S,hS⟩ := Line.section_exists L
  let c : Dual K A →ₗ[K] U := (evalEquiv K U).symm.toLinearMap.comp S.dualMap
  refine ⟨U.subtype.comp c,fun φ => (c φ).property,fun φ hφ g => ?_⟩
  have hc : L (S (L g)) = L g := hS _ ⟨g,rfl⟩
  have hz : Critical a (S (L g) - g).val := by
    apply hu _ (S (L g) - g).property
    intro w hw
    rw [← slope_apply hA a U (S (L g) - g) (⟨w,hw⟩ : U)]
    change L (S (L g) - g) _ = 0
    rw [map_sub,hc,sub_self,LinearMap.zero_apply]
  have he := hφ _ hz
  rw [map_sub,sub_eq_zero] at he
  change diff (c φ).val g.val a = _
  rw [← slope_apply hA a U g (c φ)]
  change L g ((evalEquiv K U).symm (S.dualMap φ)) = φ g
  rw [apply_evalEquiv_symm_apply]
  exact he

end BGFixed.Chart

end

/-! The critical-kernel condition and the corresponding linear correction. -/
noncomputable section
namespace BGFixed.Chart
open Finset Function Module
open scoped BigOperators Classical

variable {ι K V W : Type} [DecidableEq ι] [Fintype ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {s t J I : Finset ι} {f : (ι → V) → W} {g : (ι → V) → K}

variable {A B D : Tests ι K V} {m n k : ℕ} {a : ι → V} {U : Submodule K (ι → V)}
  {v : (ι → V) → Data ι V}

def test (A : Tests ι K V) (a : ι → V) (J : Finset ι) (w : Data ι V) : Dual K A :=
  (coeff w a (blocks ι) K J).comp A.subtype

omit [Module K V] in
@[simp] lemma test_apply (g : A) (w : Data ι V) :
    test A a J w g = read w a (blocks ι) J g.val := rfl

lemma test_slots (hA : Degree A k) (hv : Motion K v) (a : ι → V) (J : Finset ι) :
    Slots K J (fun x => test A a J (v x)) := by
  have h (g : A) := read_slots (hA _ g.property) hv a (blocks ι) J
  constructor
  · intro x y he
    exact LinearMap.ext fun g => (h g).same x y he
  · intro x i hi a b
    exact LinearMap.ext fun g => (h g).add x i hi a b
  · intro x i hi c a
    exact LinearMap.ext fun g => (h g).smul x i hi c a

def Kills (a : ι → V) (A : Tests ι K V) (n : ℕ) (w : Data ι V) :=
  ∀ I : Finset ι, I.Nonempty → I.card ≤ n → ∀ g ∈ A, read w a (blocks ι) I g = 0

def Covers (A B : Tests ι K V) (a : ι → V) :=
  ∀ w : Data ι V, ∀ J : Finset ι, J.Nonempty → Kills a B (J.card-1) w →
    ∀ g ∈ A, Critical a g → read w a (blocks ι) J g = 0

def Solved (A : Tests ι K V) (a : ι → V) (U : Submodule K (ι → V)) (n : ℕ) :=
  ∃ v : (ι → V) → Data ι V, Motion K v ∧
    (∀ x I, v x I - bare x I ∈ U) ∧ ∀ x, Kills a A n (v x)

lemma solved_zero (A : Tests ι K V) (a : ι → V) (U : Submodule K (ι → V)) :
    Solved A a U 0 := by
  refine ⟨bare,bare_slots K,fun x I => by simp,fun x I hi hi' => ?_⟩
  have := card_pos.mpr hi
  omega

lemma solve_next [FiniteDimensional K V] (hA : Degree A k) (hu : Full A a U)
    (hAB : A ≤ B) (hc : Covers A B a) (hs : Solved B a U n) : Solved A a U (n+1) := by
  obtain ⟨v,hv,hm,hk⟩ := hs
  obtain ⟨C,hmC,hC⟩ := solver hA hu
  let z (x : ι → V) (J : Finset ι) :=
    if J.card = n+1 then v x J - C (test A a J (v x)) else v x J
  have same (x : ι → V) (I : Finset ι) (hI : I.card ≤ n) : v x I = z x I := by
    simp [z,show I.card ≠ n+1 by omega]
  refine ⟨z,fun I => ?_,fun x I => ?_,fun x J hne hj g hg => ?_⟩
  · by_cases hi : I.card = n+1
    · simp only [z,ite_eq_left hi]
      exact (hv I).minus ((test_slots hA hv a I).post C)
    simpa only [z,ite_eq_right hi] using hv I
  · unfold z
    split
    · rw [sub_right_comm]
      exact U.sub_mem (hm _ _) (hmC _)
    exact hm x I
  · rcases Nat.eq_or_lt_of_le hj with hj|hj
    · have ht (q : A) (hcq : Critical a q.val) : test A a J (v x) q = 0 :=
        hc (v x) J hne (by simp only [hj,Nat.add_sub_cancel]; exact hk x) _ q.property hcq
      have h := change_top (v := v x) (w := z x) (blocks_nodup ι) (in_blocks J) hne
        (fun I hi => same x I (by have := card_lt_card hi; omega)) a g
      rw [show z x J = v x J - C (test A a J (v x)) by simp [z,hj],
        ← (hA _ hg).lin_apply,map_sub,Graded.lin_apply,Graded.lin_apply,
        hC _ ht (⟨g,hg⟩ : A),test_apply] at h
      change _ - _ = diff _ g _ - read _ _ _ _ g - _ at h
      linear_combination h
    have h := read_congr (v x) a (blocks ι) (w := z x) (J := J)
      (fun I _ _ hi => same x I ((card_le_card hi).trans (Nat.le_of_lt_succ hj))) g
    exact h.symm.trans (hk x J hne (Nat.le_of_lt_succ hj) g (hAB hg))

end BGFixed.Chart

end

/-! Public directions suffice simultaneously for every functional in a small space. -/
noncomputable section
namespace BGFixed.Chart
open Finset Function Module
open scoped BigOperators Classical

variable {ι K V W : Type} [DecidableEq ι] [Fintype ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {s t J I : Finset ι} {f : (ι → V) → W} {g : (ι → V) → K}

variable {A B D : Tests ι K V} {m n k : ℕ} {a : ι → V} {U : Submodule K (ι → V)}
  {v : (ι → V) → Data ι V}

variable [Fintype K] [Fintype V]

def pool (K : Type) [Field K] [Module K V] (z : Fin m → (ι → V)) :=
  Submodule.span K (Set.range z)

omit [DecidableEq ι] [Fintype ι] [Fintype K] [Fintype V] in
lemma pool_dim (z : Fin m → (ι → V)) : finrank K (pool K z) ≤ m := by
  exact (finrank_range_le_card z).trans (le_of_eq (Fintype.card_fin _))

lemma miss (h : Graded K k g) (ha : ¬Critical a g) :
    prob (fun z : Fin m → (ι → V) => ∀ w ∈ pool K z, diff w g a = 0) ≤ scaleF K m := by
  let L : (Fin m → (ι → V)) →ₗ[K] (Fin m → K) :=
    LinearMap.pi fun i => (h.lin a).comp (LinearMap.proj i)
  have hl : Surjective L := by
    unfold Critical at ha
    push Not at ha
    obtain ⟨w,hw⟩ := ha
    intro u
    refine ⟨fun i => (u i / diff w g a) • w,?_⟩
    funext i
    change h.lin a ((u i / diff w g a) • w) = u i
    rw [map_smul,smul_eq_mul,h.lin_apply,div_mul_cancel₀ _ hw]
  refine (prob_mono (Q := fun z => L z = 0) (fun z hz => ?_)).trans ?_
  · funext i
    change h.lin a (z i) = 0
    rw [h.lin_apply]
    exact hz _ (Submodule.subset_span ⟨i,rfl⟩)
  rw [ker_prob,LinearMap.range_eq_top.mpr hl,finrank_top,finrank_pi,Fintype.card_fin]
  exact le_rfl

lemma full_prob (hA : Degree A k) (a : ι → V) (hm : finrank K A < m) :
    1/2 ≤ prob (fun z : Fin m → (ι → V) => Full A a (pool K z)) := by
  let R (g : A) (z : Fin m → (ι → V)) :=
    ¬Critical a g.val ∧ ∀ w ∈ pool K z, diff w g.val a = 0
  have hr (g : A) : prob (R g) ≤ scaleF K m := by
    by_cases hg : Critical a g.val
    · simpa [R,hg,prob] using (scale_pos K m).le
    exact (prob_mono fun _ h => h.2).trans (miss (hA _ g.property) hg)
  suffices h : prob (fun z : Fin m → (ι → V) => ¬Full A a (pool K z)) ≤ 1/2 by
    rw [prob_not] at h
    linarith
  refine (prob_sum_bound univ R (fun z hz => ?_)).trans
    ((sum_le_sum (fun i _ => hr i)).trans ?_)
  · unfold Full at hz
    push Not at hz
    obtain ⟨g,hg,h,h'⟩ := hz
    exact ⟨⟨g,hg⟩,mem_univ _,h',h⟩
  rw [sum_const,card_univ,nsmul_eq_mul,Module.card_eq_pow_finrank (K := K),Nat.cast_pow]
  have hp := zero_lt_one.trans (sizeF_gt_one K)
  refine (mul_le_mul_of_nonneg_left (scale_le.mpr hm)
    (pow_nonneg hp.le _)).trans ?_
  rw [Nat.succ_eq_add_one,scale_add,← mul_assoc]
  change sizeF K ^ _ * (sizeF K ^ _)⁻¹ * _ ≤ _
  rw [mul_inv_cancel₀ (pow_pos hp _).ne',one_mul]
  exact scale_le_half (by decide)

end BGFixed.Chart

end

/-! Iterating critical-kernel refinement and then lifting in increasing order. -/
noncomputable section
namespace BGFixed.Chart
open Finset Function Module
open scoped BigOperators Classical

variable {ι K V W : Type} [DecidableEq ι] [Fintype ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {s t J I : Finset ι} {f : (ι → V) → W} {g : (ι → V) → K}

variable {A B D : Tests ι K V} {m n k : ℕ} {a : ι → V} {U : Submodule K (ι → V)}
  {v : (ι → V) → Data ι V}

variable [Fintype K] [Fintype V]

def Refines (ι K V : Type) [DecidableEq ι] [Fintype ι] [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype V] (k C : ℕ) : Prop :=
  ∀ (A : Tests ι K V), Degree A k → ∀ b : ℕ, 0 < b → finrank K A ≤ b →
    ∀ P : (ι → V) → Prop, scaleF K b ≤ prob P →
    ∃ B : Tests ι K V, A ≤ B ∧ Degree B k ∧ finrank K B ≤ C*b ∧
      scaleF K (C*b) ≤ prob (fun a => P a ∧ Covers A B a)

variable {C b : ℕ} {P : (ι → V) → Prop}

lemma iterate_steps (hc : 0 < C) (hr : Refines ι K V k C)
    (hA : Degree A k) (hb : 0 < b) (hd : finrank K A ≤ b)
    (hp : scaleF K b ≤ prob P) (n : ℕ) :
    ∃ D : Tests ι K V, A ≤ D ∧ Degree D k ∧ finrank K D ≤ C^n*b ∧
      scaleF K (C^n*b) ≤ prob (fun a => P a ∧
        ∀ U, Full D a U → Solved A a U n) := by
  induction n generalizing A b P with
  | zero =>
    rw [pow_zero,one_mul]
    exact ⟨A,le_rfl,hA,hd,hp.trans (prob_mono fun a ha =>
      ⟨ha,fun _ _ => solved_zero ..⟩)⟩
  | succ n ih =>
    obtain ⟨B,hAB,hB,hdB,hpB⟩ := hr A hA b hb hd P hp
    obtain ⟨D,hBD,hD,hdD,hpD⟩ := ih hB (Nat.mul_pos hc hb) hdB hpB
    rw [pow_succ,mul_assoc]
    refine ⟨D,hAB.trans hBD,hD,hdD,hpD.trans (prob_mono fun a ha =>
      ⟨ha.1.1,fun U hu => ?_⟩)⟩
    exact solve_next hA (hu.sub (hAB.trans hBD)) hAB ha.1.2 (ha.2 U hu)

lemma sample_steps (hc : 0 < C) (hr : Refines ι K V k C)
    (hA : Degree A k) (hb : 0 < b) (hd : finrank K A ≤ b)
    (hp : scaleF K b ≤ prob P) (n : ℕ) (hm : C^n*b < m) :
    scaleF K m ≤ prob (fun z : (ι → V) × (Fin m → (ι → V)) =>
      P z.1 ∧ Solved A z.1 (pool K z.2) n) := by
  obtain ⟨D,_,hD,hdD,hpD⟩ := iterate_steps hc hr hA hb hd hp n
  rw [prob_prod]
  refine (scale_le.mpr (Nat.succ_le_iff.mpr hm)).trans ?_
  rw [Nat.succ_eq_add_one,scale_add]
  refine (mul_le_mul hpD (scale_le_half (by decide)) (scale_pos K _).le (prob_nn _)).trans ?_
  rw [prob,expect_mul]
  refine avg_le fun a => ?_
  by_cases h : P a ∧ ∀ U, Full D a U → Solved A a U n
  · rw [bit_true h,one_mul]
    exact (full_prob hD a (lt_of_le_of_lt hdD hm)).trans (prob_mono fun z hz =>
      ⟨h.1,h.2 _ hz⟩)
  rw [bit_false h,zero_mul]
  exact prob_nn _

end BGFixed.Chart

end

/-! The corrected map is the identity on a set of controlled density. -/
noncomputable section
namespace BGFixed.Chart
open Finset Function Module
open scoped BigOperators Classical

variable {ι K V W : Type} [DecidableEq ι] [Fintype ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {s t J I : Finset ι} {f : (ι → V) → W} {g : (ι → V) → K}

variable {A B D : Tests ι K V} {m n k : ℕ} {a : ι → V} {U : Submodule K (ι → V)}
  {v : (ι → V) → Data ι V}

def Same (v : (ι → V) → Data ι V) (x : ι → V) :=
  ∀ I : Finset ι, I.Nonempty → v x I = bare x I

lemma same_read (hf : Slots K univ f) (a x : ι → V) (h : Same v x) :
    read (v x) a (blocks ι) univ f = f x := by
  rw [read_congr (v x) a (blocks ι) (w := bare x) (fun I _ hi _ => h I hi)]
  exact read_bare x a hf (blocks_nodup ι) fun _ _ => in_blocks _

variable [Fintype K] [Fintype V]

lemma same_prob (hv : Motion K v) (hh : ∀ x I, v x I - bare x I ∈ U)
    (hm : finrank K U ≤ m) :
    scaleF K ((2^Fintype.card ι*m)*Fintype.card ι) ≤ prob (Same v) := by
  have hb (I : Finset ι) := (hv I).minus (bare_slots (V := V) K I)
  have h0 : Same v 0 := by
    intro I hi
    obtain ⟨i,h⟩ := hi
    simpa [sub_eq_zero] using ((hb I).zero_at h 0)
  rw [scale_mul,← card_univ (α := ι)]
  refine fiber_spread (scale_pos K _).le _ _ ?_ ?_ h0
  · intro i _ x hx
    let L (I : Finset ι) : V →ₗ[K] U := if h : i ∈ I then
      ((hb I).lin h x).codRestrict U (fun y => hh _ _) else 0
    have he : (Fintype.card (Finset ι → U) : ℝ)⁻¹ = scaleF K (2^Fintype.card ι*finrank K U) := by
      rw [Fintype.card_fun,Fintype.card_finset,Module.card_eq_pow_finrank (K := K),
        Nat.cast_pow,Nat.cast_pow,← pow_mul,mul_comm]
      rfl
    refine (scale_le.mpr (Nat.mul_le_mul_left _ hm)).trans (he.ge.trans
      ((ker_prob_lower (LinearMap.pi L)).trans (prob_mono fun y hy => ?_)))
    intro I hi
    by_cases h : i ∈ I
    · have hz : L I y = 0 := congrFun hy I
      simp only [L,dite_eq_left h] at hz
      exact sub_eq_zero.mp (congrArg Subtype.val hz)
    rw [(hv I).off h,(bare_slots K I).off h,hx _ hi]
  · intro x y h
    rw [show x = y from funext fun i => h i (mem_univ _)]

end BGFixed.Chart

end

/-! From a short partition presentation to the original scalar test space. -/
noncomputable section
namespace BGFixed.Chart
open Finset Function Module
open scoped BigOperators Classical

variable {ι K V W : Type} [DecidableEq ι] [Fintype ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {s t J I : Finset ι} {f : (ι → V) → W} {g : (ι → V) → K}

variable {A B D : Tests ι K V} {m n k : ℕ} {a : ι → V} {U : Submodule K (ι → V)}
  {v : (ι → V) → Data ι V}

variable {E : SystemEq ι K V}

lemma cost_tests (h : Cost K s f m) :
    ∃ E : SystemEq ι K V, Valid s E ∧ E.card ≤ m ∧
      ∀ (a : ι → V) (w : Data ι V), (∀ e ∈ E, ∀ I, read w a (blocks ι) I e.2 = 0) →
        read w a (blocks ι) univ f = 0 := by
  induction h with
  | zero s => exact ⟨∅,fun _ h => by simp at h,by simp,fun _ _ _ => read_zero ..⟩
  | @term s t g f hn hd hg hf =>
    refine ⟨{(s,g)},?_,by simp,fun a w h =>
      read_kill hg.same hf.same hd (fun I _ => h (s,g) (mem_singleton_self _) I)⟩
    intro e he
    rw [mem_singleton.mp he]
    exact ⟨hn,subset_union_left,hg⟩
  | add _ _ ih ih' =>
    obtain ⟨E,hE,hc,he⟩ := ih
    obtain ⟨F,hF,hd,hf⟩ := ih'
    refine ⟨E ∪ F,hE.union hF,(card_union_le E F).trans (Nat.add_le_add hc hd),fun a w h => ?_⟩
    rw [read_add,he a w (fun e he => h e (mem_union_left _ he)),
      hf a w (fun e he => h e (mem_union_right _ he)),zero_add]
  | mono _ h ih =>
    obtain ⟨E,hE,hc,he⟩ := ih
    exact ⟨E,hE,hc.trans h,he⟩

def spanTests (E : SystemEq ι K V) : Tests ι K V :=
  Submodule.span K (Set.range fun e : E => e.val.2)

omit [Fintype ι] [DecidableEq ι] [Module K V] in
lemma spanTests_dim (E : SystemEq ι K V) : finrank K (spanTests E) ≤ E.card :=
  (finrank_range_le_card (fun e : E => e.val.2)).trans (le_of_eq (Fintype.card_coe _))

lemma spanTests_degree (h : Valid univ E) : Degree (spanTests E) (Fintype.card ι) := by
  intro g hg
  induction hg using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨e,rfl⟩ := hq
    exact .pure (card_le_univ _) (h _ e.property).2.2
  | zero => exact .zero
  | add _ _ _ _ h h' => exact h.add h'
  | smul c _ _ h => exact h.scale c

omit [Module K V] in
lemma kills_tests (ha : van E a) {w : Data ι V}
    (hk : Kills a (spanTests E) (Fintype.card ι) w) :
    ∀ e ∈ E, ∀ I, read w a (blocks ι) I e.2 = 0 := by
  intro e he I
  rcases eq_empty_or_nonempty I with h|h
  · rw [h,read_empty,ha _ he]
  exact hk I h (card_le_univ _) _ (Submodule.subset_span ⟨⟨e,he⟩,rfl⟩)

end BGFixed.Chart

end

/-! One public sample gives a correction on every raw input. -/
noncomputable section
namespace BGFixed.Chart
open Finset Function Module
open scoped BigOperators Classical

variable {ι K V W : Type} [DecidableEq ι] [Fintype ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {s t J I : Finset ι} {f : (ι → V) → W} {g : (ι → V) → K}

variable {A B D : Tests ι K V} {m n k : ℕ} {a : ι → V} {U : Submodule K (ι → V)}
  {v : (ι → V) → Data ι V}

abbrev Random (ι V : Type) (m : ℕ) := (ι → V) × (Fin m → (ι → V))

variable [Fintype K] [Fintype V] {C r : ℕ}

def Admits (K : Type) [Field K] [Module K V]
    (z : Random ι V m) (f : (ι → V) → W) :=
  ∃ v : (ι → V) → Data ι V, Motion K v ∧
    (∀ x I, v x I - bare x I ∈ pool K z.2) ∧ ∀ x, read (v x) z.1 (blocks ι) univ f = 0

def budget (C d : ℕ) := C^d*(d+1)+1

lemma sample_tests {E : SystemEq ι K V} (hE : Valid univ E) (hr : 0 < r) (he : E.card ≤ r)
    (hc : 0 < C) (hs : Refines ι K V (Fintype.card ι) C)
    (hm : budget C (Fintype.card ι) * r ≤ m) :
    scaleF K m ≤ prob (fun z : Random ι V m => van E z.1 ∧
      Solved (spanTests E) z.1 (pool K z.2) (Fintype.card ι)) := by
  let d := Fintype.card ι
  have h : E.card ≤ (d+1)*r := by rw [add_mul,one_mul]; omega
  refine sample_steps hc hs (spanTests_degree hE) (by exact Nat.mul_pos (Nat.succ_pos d) hr)
    ((spanTests_dim E).trans h) ?_ _ ?_
  · refine le_trans ?_ (van_large hE)
    rw [card_univ]
    change _ ≤ scaleF K E.card ^ d
    rw [← scale_mul K]
    exact scale_le.mpr ((Nat.mul_le_mul_right _ he).trans
      (by rw [mul_comm]; exact Nat.mul_le_mul_right r (Nat.le_succ _)))
  unfold budget at hm
  rw [add_mul _ 1,one_mul,mul_assoc] at hm
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_right hr) hm

lemma sample_cost (hf : Cost K univ f r) (hr : 0 < r) (hc : 0 < C)
    (hs : Refines ι K V (Fintype.card ι) C) (hm : budget C (Fintype.card ι) * r ≤ m) :
    scaleF K m ≤ prob (fun z : Random ι V m => Admits K z f) := by
  obtain ⟨E,hE,he,hk⟩ := cost_tests hf
  refine (sample_tests hE hr he hc hs hm).trans (prob_mono fun z hz => ?_)
  obtain ⟨ha,v,hv,hh,h⟩ := hz
  exact ⟨v,hv,hh,fun x => hk _ _ (kills_tests ha (h x))⟩

def options (K : Type) [Field K] [Module K V] (z : Random ι V m)
    (f : (ι → V) → W) (x : ι → V) : Finset W :=
  univ.image fun u : Finset ι → pool K z.2 =>
    read (fun I => bare x I + (u I).val) z.1 (blocks ι) univ f

omit [Module K W] [Fintype K] in
lemma options_mem {z : Random ι V m} (h : ∀ x I, v x I - bare x I ∈ pool K z.2)
    (f : (ι → V) → W) (x : ι → V) :
    read (v x) z.1 (blocks ι) univ f ∈ options K z f x := by
  refine mem_image.mpr ⟨fun I => ⟨_,h x I⟩,mem_univ _,?_⟩
  simp

omit [Module K W] in
lemma options_size (z : Random ι V m) (f : (ι → V) → W) (x : ι → V) :
    ((options K z f x).card : ℝ) * scaleF K (2^Fintype.card ι*m) ≤ 1 := by
  rw [scaleF,← div_eq_mul_inv,div_le_iff₀ (pow_pos (zero_lt_one.trans (sizeF_gt_one K)) _),one_mul]
  refine (Nat.cast_le.mpr card_image_le).trans ?_
  rw [card_univ,Fintype.card_fun,Fintype.card_finset,Module.card_eq_pow_finrank (K := K),
    Nat.cast_pow,Nat.cast_pow,← pow_mul,mul_comm]
  exact pow_le_pow_right₀ (sizeF_gt_one K).le (Nat.mul_le_mul_left _ (pool_dim _))

end BGFixed.Chart

end
