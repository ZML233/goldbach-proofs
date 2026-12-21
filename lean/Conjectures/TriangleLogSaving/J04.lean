import Mathlib

/- We adapt the three-partition recovery argument from our By13 solution.
Two small designs have even cell sizes and each admits two distinguished,
disjoint cells in its first two partitions. We can identify these cells
across different designs. The third partition determines the local totals.
Individual points outside the parity constraint use singleton readings. -/
namespace PairCuts
noncomputable section
open Finset
open scoped Classical
section
variable {ι : Type} [Fintype ι]

def fiber (A : ι → ℕ) (f : ι → ℝ) (j : ℕ) :=
  ∑ i, if A i = j then f i else 0

def clean (A B : ι → ℕ) :=
  (∀ x y, A x = A y → B x = B y → x=y) ∧
  ∀ x y z t, A x = A y → A z = A t → B x = B z → B y = B t → A x = A z ∨ B x = B y

omit [Fintype ι] in
lemma clean.rev {A B : ι → ℕ} (h : clean A B) : clean B A :=
  ⟨fun x y hx hy => h.1 x y hy hx,
    fun x y z t a b c d => (h.2 x z y t c d a b).symm⟩

def measured (A : ι → ℕ) (d m : ι → ℝ) :=
  ∀ j, fiber A d j ≠ 0 → 2 * fiber A m j = ∑ i, m i

def active (A : ι → ℕ) (d : ι → ℝ) := ∃ j, fiber A d j ≠ 0

def splitMass (A : ι → ℕ) (m : ι → ℝ) :=
  ∃ a b, a ≠ b ∧ (∀ x, 0 < m x → A x = a ∨ A x = b) ∧
    (∀ x, 0 < m x → 2 * fiber A m (A x) = ∑ i, m i)

lemma split_two {A : ι → ℕ} {d m : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hd : ∑ i, d i = 0) (h : measured A d m) (ha : active A d) :
    splitMass A m := by
  obtain ⟨a,ha⟩ := ha
  let s := univ.image A
  have ht : ∑ j ∈ s, fiber A d j = 0 := by
    simp only [fiber,←sum_filter]
    exact (sum_fiberwise_of_maps_to (t:=s) (g:=A) (fun i hi => mem_image_of_mem _ hi) d).trans hd
  have hmem : a ∈ s := by
    by_contra e
    exact ha (sum_eq_zero fun i hi => ite_eq_right (fun he => e (mem_image.mpr ⟨i,hi,he⟩)))
  obtain ⟨b,hb,hb'⟩ : ∃ b, a ≠ b ∧ fiber A d b ≠ 0 := by
    by_contra! e
    rw [sum_eq_single_of_mem a hmem (fun i _ hi => e i hi.symm)] at ht
    exact ha ht
  have h₁ := h a ha
  have h₂ := h b hb'
  have he : ∑ i, ((if A i = a then m i else 0) + (if A i = b then m i else 0)) =
      ∑ i, m i := by rw [sum_add_distrib]; unfold fiber at h₁ h₂; linarith
  have cover (i) (hi : 0 < m i) : A i = a ∨ A i = b := by
    have hh := (sum_eq_sum_iff_of_le ?_).mp he i (mem_univ i)
    · by_contra! h'
      simp [h'.1,h'.2] at hh
      linarith
    · intro j _
      split_ifs <;> grind
  refine ⟨a,b,hb,cover,?_⟩
  intro i hi
  rcases cover i hi with H|H
  · rwa [H]
  · rwa [H]

lemma collision {A : ι → ℕ} {m : ι → ℝ} (ha : splitMass A m)
    (hm : 3 ≤ (univ.filter (fun x => 0 < m x)).card) :
    ∃ x y, 0 < m x ∧ 0 < m y ∧ x ≠ y ∧ A x = A y := by
  obtain ⟨a,b,hab,h,_⟩ := ha
  have he : ({a,b}:Finset ℕ).card = 2 := by simp [hab]
  obtain ⟨x,hx,y,hy,hne,hxy⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (he ▸ hm : ({a,b}:Finset ℕ).card < (univ.filter (fun x => 0 < m x)).card)
    (f:=A) (fun i hi => by simpa using h i (mem_filter.mp hi).2)
  exact ⟨x,y,(mem_filter.mp hx).2,(mem_filter.mp hy).2,hne,hxy⟩

lemma disallow {A B : ι → ℕ} {m : ι → ℝ} (hAB : clean A B) (ha : splitMass A m)
    (hm : ∀ i, 0 ≤ m i) (hc : 3 ≤ (univ.filter (fun x => 0 < m x)).card) :
    ¬ splitMass B m := by
  intro hb
  obtain ⟨x,y,hx,hy,hne,he⟩ := collision ha hc
  obtain ⟨a,b,hab,hcov,hta⟩ := ha
  obtain ⟨_,_,_,_,htb⟩ := hb
  have ex (u v) (hu : 0 < m u) (hv : 0 < m v) (hne : u ≠ v) (he : A u = A v) :
      ∃ z, 0 < m z ∧ A z ≠ A u ∧ B z = B u := by
    by_contra! h
    have hl : fiber B m (B u) < fiber A m (A u) := by
      apply sum_lt_sum
      · intro i _
        by_cases ht : 0 < m i
        · by_cases h' : A i = A u
          · simp [h']; split <;> linarith
          · simp [h',h i ht h']
        · simp [le_antisymm (not_lt.mp ht) (hm i)]
      · refine ⟨v,mem_univ _,?_⟩
        have ht : B v ≠ B u := fun t => hne (hAB.1 _ _ he t.symm)
        simpa [ht,he] using hv
    linarith [hta u hu,htb u hu]
  obtain ⟨z,hz,hzx,hbz⟩ := ex x y hx hy hne he
  obtain ⟨t,ht,hty,hbt⟩ := ex y x hy hx hne.symm he.symm
  have hzt : A z = A t := by
    have := hcov x hx
    have := hcov z hz
    have := hcov t ht
    grind
  exact (hAB.2 x y z t he hzt hbz.symm hbt.symm).elim
    (fun e => hzx e.symm) (fun e => hne (hAB.1 _ _ he e))
end

section
variable {ι : Type} [Fintype ι]
lemma partner {A : ι → ℕ} {d : ι → ℝ} (h : ¬active A d)
    (x : ι) (hx : d x ≠ 0) : ∃ y, d y ≠ 0 ∧ x ≠ y ∧ A x = A y := by
  by_contra! hn
  apply h
  refine ⟨A x,?_⟩
  unfold fiber
  rw [sum_eq_single_of_mem x (mem_univ _),ite_eq_left rfl]
  · exact hx
  · intro y _ hne
    by_cases hy : d y = 0
    · simp [hy]
    · exact ite_eq_right (Ne.symm (hn y hy hne.symm))

lemma all_zero {A B C : ι → ℕ} {d m : ι → ℝ} (hAB : clean A B) (hAC : clean A C)
    (hBC : clean B C) (hm : ∀ i, 0 ≤ m i) (hs : ∀ i, d i ≠ 0 → 0 < m i)
    (hc : 3 ≤ (univ.filter (fun x => 0 < m x)).card) (hd : ∑ i, d i = 0)
    (ha : measured A d m) (hb : measured B d m) (hp : measured C d m) :
    ∀ j, fiber A d j = 0 := by
  intro j
  by_contra he
  have ha' := split_two hm hd ha ⟨j,he⟩
  have hb' : ¬active B d := fun t => disallow hAB ha' hm hc (split_two hm hd hb t)
  have hp' : ¬active C d := fun t => disallow hAC ha' hm hc (split_two hm hd hp t)
  obtain ⟨a,b,hne,hcov,_⟩ := ha'
  have h2 (x) (hx : d x ≠ 0) : A x = a ∨ A x = b := hcov x (hs _ hx)
  have h3 (x y z) (hx : d x ≠ 0) (hy : d y ≠ 0) (hz : d z ≠ 0)
      (hxy : A x ≠ A y) (hxz : A x ≠ A z) : A y = A z := by
    rcases h2 x hx with e|e <;> rcases h2 y hy with e'|e' <;>
      rcases h2 z hz with e''|e'' <;> grind
  obtain ⟨x,hx⟩ : ∃ i, d i ≠ 0 := by
    by_contra! h
    simp [fiber,h] at he
  obtain ⟨y,hy,hxy,byy⟩ := partner hb' x hx
  obtain ⟨z,hz,hxz,czz⟩ := partner hp' x hx
  obtain ⟨t,ht,hzt,bzt⟩ := partner hb' z hz
  have axy : A x ≠ A y := fun e => hxy (hAB.1 _ _ e byy)
  have axz : A x ≠ A z := fun e => hxz (hAC.1 _ _ e czz)
  have azt : A z ≠ A t := fun e => hzt (hAB.1 _ _ e bzt)
  have ayz := h3 x y z hx hy hz axy axz
  have axt := h3 z x t hz hx ht axz.symm azt
  rcases hAB.2 x t y z axt ayz byy bzt.symm with e|e
  · exact axy e
  · exact hxz (hBC.1 _ _ (e.trans bzt.symm) czz)

lemma fiber_function (d : ι → ℝ) (A : ι → ℕ) (h : ∀ j, fiber A d j = 0) (g : ℕ → ℝ) :
    ∑ y, g (A y)*d y = 0 := by
  rw [←sum_fiberwise_of_maps_to (t:=univ.image A) (g:=A) (fun i hi => mem_image_of_mem A hi)]
  apply sum_eq_zero
  intro j _
  have hh := h j
  unfold fiber at hh
  rw [←sum_filter] at hh
  rw [sum_congr rfl (g:=fun y => g j*d y) (fun y hy => by rw [(mem_filter.mp hy).2]),
    ←mul_sum,hh,mul_zero]

end
end
end PairCuts

namespace PairCuts
noncomputable section
open Finset
open scoped Classical

variable {I J : Type} {A B C : I → ℕ} {A' B' C' : J → ℕ} {a b : ℕ}

def away (A B : I → ℕ) := ∀ i, A i = 0 → B i ≠ 0

def shift (a x : ℕ) := if x = 0 then 0 else a+x
def join (a : ℕ) (A : I → ℕ) (A' : J → ℕ) := Sum.elim A (shift a ∘ A')

lemma shift_inj (a : ℕ) : Function.Injective (shift a) := by
  intro x y h
  unfold shift at h
  split_ifs at h <;> omega

lemma left_right {i : I} {j : J} (ha : ∀ i, A i ≤ a)
    (h : join a A A' (.inl i) = join a A A' (.inr j)) :
    A i = 0 ∧ A' j = 0 := by
  change A i = shift a (A' j) at h
  have := ha i
  unfold shift at h
  split at h <;> omega

lemma clean_join (ha : ∀ i, A i ≤ a) (hb : ∀ i, B i ≤ b)
    (he : away A B) (he' : away A' B') (hc : clean A B) (hc' : clean A' B') :
    clean (join a A A') (join b B B') := by
  have xlr (i : I) (j : J) := @left_right I J A A' a i j ha
  have ylr (i : I) (j : J) := @left_right I J B B' b i j hb
  have xrr (i j : J) : join a A A' (.inr i) = join a A A' (.inr j) → A' i = A' j :=
    fun h => shift_inj a h
  have yrr (i j : J) : join b B B' (.inr i) = join b B B' (.inr j) → B' i = B' j :=
    fun h => shift_inj b h
  have xll (i j : I) : join a A A' (.inl i) = join a A A' (.inl j) ↔ A i = A j := Iff.rfl
  have yll (i j : I) : join b B B' (.inl i) = join b B B' (.inl j) ↔ B i = B j := Iff.rfl
  have rx (i j : J) : A' i = A' j → join a A A' (.inr i) = join a A A' (.inr j) :=
    fun h => congrArg (shift a) h
  have ry (i j : J) : B' i = B' j → join b B B' (.inr i) = join b B B' (.inr j) :=
    fun h => congrArg (shift b) h
  unfold away at he he'
  constructor
  · rintro (x | x) (y | y) e f
    · exact congrArg Sum.inl (hc.1 _ _ e f)
    · exact (he x (xlr x y e).1 (ylr x y f).1).elim
    · exact (he y (xlr y x e.symm).1 (ylr y x f.symm).1).elim
    · exact congrArg Sum.inr (hc'.1 _ _ (xrr x y e) (yrr x y f))
  rintro (x | x) (y | y) (z | z) (t | t) hx hz hy ht
  · exact hc.2 _ _ _ _ hx hz hy ht
  · exact (he' t (xlr z t hz).2 (ylr y t ht).2).elim
  · exact (he' z (xlr t z hz.symm).2 (ylr x z hy).2).elim
  · right
    exact (ylr x z hy).1.trans (ylr y t ht).1.symm
  · exact (he' y (xlr x y hx).2 (ylr t y ht.symm).2).elim
  · left
    exact (xlr x y hx).1.trans (xlr z t hz).1.symm
  · exact (he x (xlr x y hx).1 (ylr x z hy).1).elim
  · exact (he x (xlr x y hx).1 (ylr x z hy).1).elim
  · exact (he' x (xlr y x hx.symm).2 (ylr z x hy.symm).2).elim
  · exact (he' x (xlr y x hx.symm).2 (ylr z x hy.symm).2).elim
  · left
    exact rx x z ((xlr y x hx.symm).2.trans (xlr t z hz.symm).2.symm)
  · exact (he y (xlr y x hx.symm).1 (ylr y t ht).1).elim
  · right
    exact ry x y ((ylr z x hy.symm).2.trans (ylr t y ht.symm).2.symm)
  · exact (he z (xlr z t hz).1 (ylr z x hy.symm).1).elim
  · exact (he t (xlr t z hz.symm).1 (ylr t y ht.symm).1).elim
  exact (hc'.2 _ _ _ _ (xrr _ _ hx) (xrr _ _ hz) (yrr _ _ hy) (yrr _ _ ht)).imp (rx _ _) (ry _ _)
end
end PairCuts

namespace PairCuts
noncomputable section
open Finset
open scoped Classical

variable {I J : Type} {A B C : I → ℕ} {A' B' C' : J → ℕ} {a b : ℕ}

variable [Fintype I] [Fintype J]

def Z (A : I → ℕ) (d : I → ℝ) := ∀ j, fiber A d j = 0

def sharp (A B C : I → ℕ) :=
  ∀ d : I → ℝ, Z A d → Z B d → Z C d → ∀ i, d i = 0

lemma Z.total {d : I → ℝ} (h : Z A d) : ∑ i, d i = 0 := by
  simpa using fiber_function d A h (fun _ => 1)

lemma completeZ {d : I → ℝ} (h : ∀ j, j ≠ 0 → fiber A d j = 0)
    (hd : (∑ i, d i = 0) ∨ ∀ i, A i ≠ 0) : Z A d := by
  intro j
  by_cases hj : j = 0
  · subst j
    rcases hd with hd|hd
    · let K := insert 0 (univ.image A)
      have eq : (∑ i ∈ K, fiber A d i) = ∑ i, d i := by
        simp only [fiber,←sum_filter]
        exact sum_fiberwise_of_maps_to (fun i _ => mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))) d
      rw [sum_eq_single_of_mem 0 (mem_insert_self ..) (fun j _ hj => h j hj),hd] at eq
      exact eq
    exact sum_eq_zero fun i _ => ite_eq_right (hd i)
  exact h j hj

lemma separate {d : I ⊕ J → ℝ} (h : Z (join a A A') d) (ha : ∀ i, A i ≤ a)
    (hp : (∑ i, d (.inl i) = 0) ∨ ∀ i, A i ≠ 0)
    (hq : (∑ j, d (.inr j) = 0) ∨ ∀ j, A' j ≠ 0) :
    Z A (d ∘ Sum.inl) ∧ Z A' (d ∘ Sum.inr) := by
  constructor
  · refine completeZ ?_ hp
    intro j hj
    by_cases hj' : j ≤ a
    · have hz := h j
      unfold fiber at hz
      rw [Fintype.sum_sum_type] at hz
      have ux (i : J) : join a A A' (.inr i) ≠ j := by
        change shift a (A' i) ≠ j
        unfold shift
        split <;> omega
      simp only [ux, ↓reduceIte, sum_const_zero, add_zero] at hz
      exact hz
    exact sum_eq_zero fun i _ => ite_eq_right (by have := ha i; omega)
  refine completeZ ?_ hq
  intro j hj
  have hz := h (shift a j)
  unfold fiber at hz
  rw [Fintype.sum_sum_type] at hz
  have ux (i : I) : join a A A' (.inl i) ≠ shift a j := by
    change A i ≠ shift a j
    have := ha i
    rw [shift,ite_eq_right hj]
    omega
  simp only [ux, ↓reduceIte,sum_const_zero,zero_add] at hz
  change (∑ i, if shift a (A' i) = shift a j then d (.inr i) else 0) = 0 at hz
  simp only [(shift_inj a).eq_iff] at hz
  exact hz

lemma sharp_join {c : ℕ} (ha : ∀ i, A i ≤ a) (hb : ∀ i, B i ≤ b) (hc : ∀ i, C i ≤ c)
    (hc0 : ∀ i, C i ≠ 0) (hc' : ∀ j, C' j ≠ 0) (h : sharp A B C) (h' : sharp A' B' C') :
    sharp (join a A A') (join b B B') (join c C C') := by
  intro d h1 h2 h3
  obtain ⟨hl,hr⟩ := separate h3 hc (.inr hc0) (.inr hc')
  obtain ⟨al,ar⟩ := separate h1 ha (.inl hl.total) (.inl hr.total)
  obtain ⟨bl,br⟩ := separate h2 hb (.inl hl.total) (.inl hr.total)
  rintro (i|i)
  · exact h _ al bl hl i
  exact h' _ ar br hr i

def Par (A : I → ℕ) := ∀ f : ℕ → ℕ, Even (∑ i, f (A i))

lemma Par.joined (a : ℕ) (h : Par A) (h' : Par A') : Par (join a A A') := by
  intro f
  rw [Fintype.sum_sum_type]
  exact (h f).add (h' (f ∘ shift a))

lemma par_test (h : ∀ k ≤ a, Even (∑ i, if A i = k then 1 else (0:ℕ)))
    (ha : ∀ i, A i ≤ a) : Par A := by
  intro f
  rw [← sum_fiberwise_of_maps_to (t:=range (a+1)) (g:=A)
    (fun i _ => mem_range.mpr (by have := ha i; omega))]
  apply even_sum
  intro j hj
  have key := h j (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one] at key
  rw [sum_congr rfl (g:=fun _ => f j) (fun i hi => by rw [(mem_filter.mp hi).2]),
    sum_const, smul_eq_mul]
  exact key.mul_right _
end
end PairCuts

namespace PairCuts
noncomputable section
open Finset
open scoped Classical

variable {I J : Type} {A B C : I → ℕ} {A' B' C' : J → ℕ} {a b : ℕ}

variable [Fintype I] [Fintype J]

structure Pack (I : Type) [Fintype I] where
  A : I → ℕ
  B : I → ℕ
  C : I → ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  size : a+b+c = Fintype.card I
  ha : ∀ i, A i ≤ a
  hb : ∀ i, B i ≤ b
  hc : ∀ i, C i ≤ c
  cn : ∀ i, C i ≠ 0
  ab : away A B
  AB : clean A B
  AC : clean A C
  BC : clean B C
  rk : sharp A B C
  pa : Par A
  pb : Par B
  pc : Par C

lemma range_join (ha : ∀ i, A i ≤ a) (hb : ∀ j, A' j ≤ b) :
    ∀ i, join a A A' i ≤ a+b := by
  rintro (i|i)
  · exact (ha i).trans (Nat.le_add_right ..)
  change shift a (A' i) ≤ a+b
  have := hb i
  unfold shift
  split <;> omega

def addPack (P : Pack I) (Q : Pack J) : Pack (I ⊕ J) where
  A := join P.a P.A Q.A
  B := join P.b P.B Q.B
  C := join P.c P.C Q.C
  a := P.a+Q.a
  b := P.b+Q.b
  c := P.c+Q.c
  size := by rw [Fintype.card_sum,←P.size,←Q.size]; omega
  ha := range_join P.ha Q.ha
  hb := range_join P.hb Q.hb
  hc := range_join P.hc Q.hc
  cn := by
    rintro (i|i)
    · exact P.cn i
    change shift P.c (Q.C i) ≠ 0
    have := Q.cn i
    unfold shift
    split <;> omega
  ab := by
    rintro (i|i)
    · exact P.ab i
    change shift P.a (Q.A i) = 0 → shift P.b (Q.B i) ≠ 0
    have := Q.ab i
    unfold shift
    split_ifs <;> omega
  AB := clean_join P.ha P.hb P.ab Q.ab P.AB Q.AB
  AC := clean_join P.ha P.hc (fun i _ => P.cn i) (fun i _ => Q.cn i) P.AC Q.AC
  BC := clean_join P.hb P.hc (fun i _ => P.cn i) (fun i _ => Q.cn i) P.BC Q.BC
  rk := sharp_join P.ha P.hb P.hc P.cn Q.cn P.rk Q.rk
  pa := P.pa.joined _ Q.pa
  pb := P.pb.joined _ Q.pb
  pc := P.pc.joined _ Q.pc

def built (n : ℕ) : Prop := ∃ (I : Type) (_ : Fintype I), Fintype.card I = n ∧ Nonempty (Pack I)

lemma combine {m n : ℕ} (h : built m) (k : built n) : built (m+n) := by
  obtain ⟨I,t,rfl,⟨P⟩⟩ := h
  obtain ⟨J,u,rfl,⟨Q⟩⟩ := k
  exact ⟨I ⊕ J,inferInstance,Fintype.card_sum,⟨addPack P Q⟩⟩
end
end PairCuts

namespace PairCuts
noncomputable section
open Finset
open scoped Classical

variable {I J : Type} {A B C : I → ℕ} {A' B' C' : J → ℕ} {a b : ℕ}


lemma injectCells (hs : ∀ x y, A x = A y →
    ((B x = B y → x=y) ∧ (B x ≠ B y → ∀ z, A z ≠ A x → B z = B x →
      ∀ t, A t = A z → B t ≠ B y))) : clean A B := by
  refine ⟨fun x y h => (hs x y h).1,?_⟩
  intro x y z t h g e q
  by_contra! ne
  exact (hs x y h).2 ne.2 z ne.1.symm e.symm t g.symm q.symm

variable [Fintype I]

lemma par_fin (ha : ∀ i, A i ≤ a)
    (h : ∀ k : Fin (a+1), Even (∑ i, if A i = k.val then 1 else (0:ℕ))) : Par A :=
  par_test (fun k hk => h ⟨k, Nat.lt_succ_of_le hk⟩) ha
end
end PairCuts

namespace PairCuts
noncomputable section
open Finset
open scoped Classical

variable {I J : Type} {A B C : I → ℕ} {A' B' C' : J → ℕ} {a b : ℕ}

variable [Fintype I] [Fintype J]

lemma checkedRankFin [DecidableEq I] (X Y W : I → ℕ → ℤ)
    (hx : ∀ i j, X i (A j) + Y i (B j) + W i (C j) = if i = j then 4 else 0) :
    sharp A B C := by
  intro d h1 h2 h3 i
  have e : ∑ j, ((X i (A j):ℝ) + Y i (B j) + W i (C j))*d j = 0 := by
    simp only [add_mul, sum_add_distrib, fiber_function d A h1 (fun k => (X i k:ℝ)),
      fiber_function d B h2 (fun k => (Y i k:ℝ)),fiber_function d C h3 (fun k => (W i k:ℝ)), add_zero]
  have hr (j) : (X i (A j):ℝ) + Y i (B j) + W i (C j) = if i = j then 4 else 0 := by
    have := congrArg (fun u : ℤ => (u:ℝ)) (hx i j)
    simpa [apply_ite] using this
  simp only [hr,ite_mul,zero_mul,Fintype.sum_ite_eq] at e
  linarith

end
end PairCuts

namespace PairCuts
noncomputable section
open Finset
open scoped Classical
namespace Base36
def A (i : Fin 36) := ([4,8,12,8,11,6,9,12,0,11,9,9,12,7,11,1,10,6,3,3,10,10,7,2,2,10,1,0,12,9,5,4,8,5,11,8] : List ℕ).getD i.val 0
def B (i : Fin 36) := ([3,4,6,8,2,7,12,1,8,11,9,5,10,11,8,9,0,9,8,9,10,11,4,6,12,12,11,10,2,1,5,0,12,10,7,3] : List ℕ).getD i.val 0
def C (i : Fin 36) := ([3,2,9,7,7,11,3,11,12,8,4,10,4,9,5,9,10,2,8,12,5,6,8,7,11,12,10,11,1,8,7,12,6,10,1,9] : List ℕ).getD i.val 0
def R (i : Fin 36) (k : ℕ) : ℤ :=
  let u : ℕ := ([8180111077858494555724684616805499185276312066436841379297012250528796307885219258258438724,
    8180099376253857825864058298983871902064499201326899870995276715368714029028568653451247168,
    8180114978433360941586581712522569398692273253570739140808249499417478879118912749968570952,
    8180111077858957724053919056413362611507429103633632209476014385158730189822092397611334212,
    8180095445444289251303694159295894033797585708815761368107944265961937444340530697795027520,
    8180099376253857825864057877734705227835752409654789136313547439788332426833249536114179648,
    8180083743839652521443175261657273236237404916242477057275939710902905234464758388588824124,
    8181062742720470409125886624195591150538266410036239292223695081441616743216613261880216628,
    8179092982763902952840152646784174674751351911203644737130114654953268519928749999930885184,
    8180087644413590754327820045126722201296284503189348683456826460140149772340917411908698684,
    8181082275709542099436381162809428770582692978240325172050716417012853158773523277894534204,
    8180091544869422865414082238404992962672706830172407420926527178945749308990194321067098684,
    8179112545988604977758977861253837303521584359827753287809345431729839767507180051406928964,
    8180099376253857825864058298983871902064499201326551421851549674382127533718788898954427968,
    8180111108094124897400295711988192811696414666262100119187361313038865764365156309985671748,
    8180091575223624306468813377091753997591560842446126673747682825388916323779520571000242748,
    8180111077858494555724684616805499185276312066436841379297093380167210914566915030083713604,
    8180095445444289251303694160941398591118785904964181221736709973065678953227929596198928960,
    8181074474679308580041136662166477539955377525815190494895265045825859759816235432208648248,
    8179120347018838497126615376509626278999160788803779863154992367028151620243817800264726600,
    8180083713604022186834844585801448325591313651328544302172831687317621448181321727591073340,
    8180099376254322803444687071657288821592256999272252269647256934386314807201645348681432640,
    8180095445444289251303693739692231916890039113292418936198707738471883846629494709603549760,
    8180079843264786135581170326153534420262265083884194300537366010369108012133062664561641016,
    8180114978433360941586581712522569398692273230734776057512891402484903367926990567844887112,
    8180095475679454608331287803087971305449193912200302764983332823841711293448682875155137088,
    8180103246474522770698938661584349821362977472172843684302574587465095056280532661406024260,
    8181101838934244124327599391891929144203186403415325620920142757900742860131303232475380804,
    8180099376253857825864057879380209785156952605803208995259225130031737427334750775732616768,
    8179132078977676668041865414480512668416271904582731065847331518846533947357561955842929740,
    8180103276828724211753669800271110856281831484535765917917852726474404944160452357363088964,
    8180083743839652521443067421870604633678226248182128978753245162325215072174833991327696444,
    8180095445443826082974459300084368490658922076095278295746510879101509689383158007367483968,
    8180091544869422865414082238404992962672706830083204440132404686379606435899605273089688124,
    8180095445444289251303694160941398591118791750970730545348382787805009818358882320022258240,
    8180083743839652521443067421870604633678226248182130339882712846079068925673263701220673084] : List ℕ).getD i.val 0
  ((Nat.mod (u >>> (8*k)) 256 : ℕ) : ℤ) - 64
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma cert : built 36 := by
  have ha : ∀ i, A i ≤ 12 := by decide +kernel
  have hb : ∀ i, B i ≤ 12 := by decide +kernel
  have hc : ∀ i, C i ≤ 12 := by decide +kernel
  refine ⟨Fin 36,inferInstance,Fintype.card_fin _,⟨{
    A := A
    B := B
    C := C
    a := 12
    b := 12
    c := 12
    size := by rw [Fintype.card_fin]
    ha := ha
    hb := hb
    hc := hc
    cn := by decide +kernel
    ab := by unfold away; decide +kernel
    AB := injectCells (by decide +kernel)
    AC := injectCells (by decide +kernel)
    BC := injectCells (by decide +kernel)
    rk := checkedRankFin R (fun i k => R i (13+k)) (fun i k => R i (25+k)) (by decide +kernel)
    pa := par_fin ha (by decide +kernel)
    pb := par_fin hb (by decide +kernel)
    pc := par_fin hc (by decide +kernel)
  }⟩⟩
end Base36
end
end PairCuts

namespace PairCuts
noncomputable section
open Finset
open scoped Classical
namespace Base38
def A (i : Fin 38) := ([9,11,11,9,4,12,12,0,12,13,5,10,11,7,13,10,2,1,2,9,3,1,13,4,11,12,13,10,8,0,9,8,3,6,10,7,6,5] : List ℕ).getD i.val 0
def B (i : Fin 38) := ([4,10,7,12,9,11,5,6,8,1,12,8,3,9,0,0,7,12,11,1,11,9,10,2,2,6,11,9,5,10,8,10,12,8,7,4,3,7] : List ℕ).getD i.val 0
def C (i : Fin 38) := ([10,5,10,6,11,13,7,10,3,8,2,7,12,12,13,6,4,12,2,1,11,1,4,12,13,11,9,5,9,9,11,3,8,8,8,9,10,13] : List ℕ).getD i.val 0
def R (i : Fin 38) (k : ℕ) : ℤ :=
  let u : ℕ := ([536353518698135337180310533737230589251747301496720150289933205138246406765324108223964709861462,
    536419724345002962639732039170393571318793539691906340764619261548827496231995641547444188821090,
    535827699885451140187443059656582604640931906735264623239023780609990203648175120945081593186338,
    536222381527089665667113345087606613262374865150437458873744754881117739232069578209114730347602,
    536091246353137968635267797954043436455068162810182370542694754976884792644717715168487092731974,
    536025296326543697356747443659742218754569262148200727299322106274564123606995715753206089335358,
    535893649912075884240320138761993238188977380643305018589650233301687848426436665050309114676778,
    536025296326543697356747471266727605916824411893093018919830823109594771544787416077439824642622,
    536288077922733882608945686451669288852282392082610107866716541669645462634162609184652113820246,
    536156687128539423671610253691042370770913252698935746736151991247033898024966762493959291354694,
    536288077930535149523311774161758103771758993869219813438154051320129055039792840145789666277970,
    536288077922734001180045037856468015426715891239981464543995734123050217781745007691712684178006,
    536024785086027462236088698432334667343215636736384348222664413014215971168528606567506226528822,
    536353518698135337180310533737230589251747301496720061086952411015753840622451305860894837651542,
    536222381527089665203944988138341831568090925115685827460664836987742917213549756299447528668242,
    535959346307720101645320809468335308310913697871183013924516853590245006729376406461514835772462,
    536288077930535149523311774053918317103156434690551753090075528625580477349630550221375225543250,
    536025040706270343177655543915213519941417141541141422538300313744474151060538304928241633674810,
    535893649904274617325954023552758822775848188296317088295106141183220012453985098417601822279214,
    536025040706270343177655543915634769108091370287933094649034995473749731442140501373258877583930,
    536353772329085391518814865557901103549505425892384920739406401179320965781558582900388236965978,
    536156687128539423671610253691463619937587481445727418846881356064326338743077343710735413886534,
    535893649904274617325961090941017936313166521486320059969169451118807514929817584842406992496174,
    536090481481671798213997999652633703423936460176686470842486914831915697158897933470507134697530,
    536091246353137968635267797954043436455068162810182370544055884444568546498571213598196985708614,
    536156431508266069492518326339949533962180211099621829014674458372020457589693364640160953089602,
    536090737109715827497015262442952141105838546672796048604377060345146287853503875337929287745594,
    535762003489806804211343009830616634113704379935723249180769751770373627384736531841656501389854,
    536288077922733882608945658844683901690027242343586658758614731865209573952690175510850056829526,
    536156431508266069492518326339949533962180211093775822465350846699205718258828232561537222917702,
    535762514738124187673452172472882308135795709038646978957650384124487102186586575403094358182430,
    535893649912075884240320138761993238188977380643282182626566937943590915850999260104421828937258,
    535827955505724375330450932048776036329499197094483920645775268629479524022057065738588877703206,
    536024785086027462236088698432334667343215636736384347874215269287174984582033009683275484840502,
    536354027949358626661822738057934321906675276926849955121081000133932132547076629741586772605022,
    535828209136674429668955263869446550627257321490148780298229258793046649181164631008458361620522,
    536156942748782304613177099174342472535788986250484493510966400521625505221582640081601469562442,
    535893649904274617325954023444919036107245629117649027947027618488671434763822808497585427793454] : List ℕ).getD i.val 0
  ((Nat.mod (u >>> (8*k)) 256 : ℕ) : ℤ) - 64
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma cert : built 38 := by
  have ha : ∀ i, A i ≤ 13 := by decide +kernel
  have hb : ∀ i, B i ≤ 12 := by decide +kernel
  have hc : ∀ i, C i ≤ 13 := by decide +kernel
  refine ⟨Fin 38,inferInstance,Fintype.card_fin _,⟨{
    A := A
    B := B
    C := C
    a := 13
    b := 12
    c := 13
    size := by rw [Fintype.card_fin]
    ha := ha
    hb := hb
    hc := hc
    cn := by decide +kernel
    ab := by unfold away; decide +kernel
    AB := injectCells (by decide +kernel)
    AC := injectCells (by decide +kernel)
    BC := injectCells (by decide +kernel)
    rk := checkedRankFin R (fun i k => R i (14+k)) (fun i k => R i (26+k)) (by decide +kernel)
    pa := par_fin ha (by decide +kernel)
    pb := par_fin hb (by decide +kernel)
    pc := par_fin hc (by decide +kernel)
  }⟩⟩
end Base38
end
end PairCuts

namespace PairCuts
noncomputable section
open Finset
open scoped Classical

variable {I J : Type} {A B C : I → ℕ} {A' B' C' : J → ℕ} {a b : ℕ}

theorem multiples {n : ℕ} (hn : built n) (k : ℕ) : built (n*(k+1)) := by
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    rw [mul_add n _ 1,mul_one]
    exact combine ih hn

theorem all_even {n : ℕ} (hne : Even n) (h : 1368 ≤ n) : built n := by
  obtain ⟨x,rfl⟩ := hne
  let u := x/18 - x % 18 - 1
  have b := multiples Base36.cert u
  by_cases hz : x % 18 = 0
  · rw [show x+x = 36*(u+1) by dsimp only [u]; omega]
    exact b
  rw [show x+x = 36*(u+1) + 38*(x % 18-1+1) by dsimp only [u]; omega]
  exact combine b (multiples Base38.cert _)
end
end PairCuts

namespace PairCuts
noncomputable section
open Finset
open scoped Classical

variable {I J : Type} {A B C : I → ℕ} {A' B' C' : J → ℕ} {a b : ℕ}

variable [Fintype I] [Fintype J]

variable {D S : Finset ℕ} {f : I → ℕ}

def block (f A : I → ℕ) (j : ℕ) := (univ.filter fun i => A i = j).image f
def rd (w : ℕ → ℝ) (D U : Finset ℕ) : ℝ := ∑ i ∈ D, if i ∈ U then -w i else w i

lemma weight (hf : Function.Injective f) (hd : univ.image f = D) (w : ℕ → ℝ) (j : ℕ) :
    rd w D (block f A j) = (∑ i, w (f i)) - 2*fiber A (w ∘ f) j := by
  unfold rd fiber
  rw [← hd,sum_image hf.injOn,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have h : f i ∈ block f A j ↔ A i = j := by
    simp [block,hf.eq_iff]
  by_cases e : A i = j <;> simp [h,e] <;> ring

lemma detects {H : Finset (Finset ℕ)} (hf : Function.Injective f) (hd : univ.image f = D)
    {w v : ℕ → ℝ} (he : ∀ U ∈ H, rd w D U ^ 2 = rd v D U ^ 2)
    (ht : ∑ i, w (f i) = ∑ i, v (f i)) (hh : ∀ j, block f A j ∈ H) :
    measured A ((w ∘ f) - (v ∘ f)) ((w ∘ f) + (v ∘ f)) := by
  intro j hj
  have eq := he _ (hh j)
  rw [weight hf hd, weight hf hd, ht, sq_eq_sq_iff_eq_or_eq_neg] at eq
  have e1 : fiber A ((w ∘ f) - (v ∘ f)) j =
      fiber A (w ∘ f) j - fiber A (v ∘ f) j := by
    simp only [fiber, ← sum_filter,Pi.sub_apply,sum_sub_distrib]
  have e2 : fiber A ((w ∘ f) + (v ∘ f)) j =
      fiber A (w ∘ f) j + fiber A (v ∘ f) j := by
    simp only [fiber, ← sum_filter,Pi.add_apply,sum_add_distrib]
  rw [e1] at hj
  rw [e2]
  simp only [Pi.add_apply,Function.comp_apply,sum_add_distrib,ht]
  rcases eq with e|e
  · exact (hj (by linarith)).elim
  linarith
end
end PairCuts

namespace PairCuts
noncomputable section
open Finset
open scoped Classical

variable {I J : Type} {A B C : I → ℕ} {A' B' C' : J → ℕ} {a b : ℕ}

variable [Fintype I] [Fintype J]

variable {D S : Finset ℕ} {f : I → ℕ} {H : Finset (Finset ℕ)}

def recover (D : Finset ℕ) (H : Finset (Finset ℕ)) :=
  ∀ w v : ℕ → ℝ, ((∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card) →
    ((∀ x ∈ D, 0 ≤ v x) ∧ 3 ≤ (D.filter fun x => 0 < v x).card) →
    (∀ U ∈ H, rd w D U ^ 2 = rd v D U ^ 2) → ∀ x ∈ D, w x = v x

lemma recovery (hf : Function.Injective f) (hd : univ.image f = D)
    (ab : clean A B) (ac : clean A C) (bc : clean B C) (rank : sharp A B C)
    (h0 : ∅ ∈ H) (ha : ∀ j, block f A j ∈ H)
    (hb : ∀ j, block f B j ∈ H) (hc : ∀ j, block f C j ∈ H) : recover D H := by
  rintro w v ⟨hw,hs⟩ ⟨hv,_⟩ he
  have hi (i : I) : f i ∈ D := hd ▸ mem_image_of_mem f (mem_univ i)
  have ht : ∑ i, w (f i) = ∑ i, v (f i) := by
    have ht := he _ h0
    simp only [rd,notMem_empty,↓reduceIte] at ht
    have h := (sq_eq_sq₀ (sum_nonneg hw) (sum_nonneg hv)).mp ht
    rwa [←hd,sum_image hf.injOn,sum_image hf.injOn] at h
  have oa := detects hf hd he ht ha
  have ob := detects hf hd he ht hb
  have oc := detects hf hd he ht hc
  let d := (w ∘ f) - (v ∘ f)
  let m := (w ∘ f) + (v ∘ f)
  have dz : ∑ i, d i = 0 := by simp only [d,Pi.sub_apply,Function.comp_apply,sum_sub_distrib,ht,sub_self]
  have hm (i : I) : 0 ≤ m i := add_nonneg (hw _ (hi i)) (hv _ (hi i))
  have hp (i : I) (h : d i ≠ 0) : 0 < m i := by
    change w (f i) - v (f i) ≠ 0 at h
    change 0 < w (f i) + v (f i)
    rcases lt_or_gt_of_ne h with h|h <;> linarith [hw _ (hi i),hv _ (hi i)]
  have hs' : 3 ≤ (univ.filter (fun x => 0 < m x)).card := by
    have hinc : D.filter (fun q => 0 < w q) ⊆
        (univ.filter (fun x => 0 < m x)).image f := by
      intro q hq
      obtain ⟨hq,hq'⟩ := mem_filter.mp hq
      rw [←hd] at hq
      obtain ⟨i,_,rfl⟩ := mem_image.mp hq
      exact mem_image.mpr ⟨i,mem_filter.mpr
        ⟨mem_univ _,add_pos_of_pos_of_nonneg hq' (hv _ (hi i))⟩,rfl⟩
    exact hs.trans ((card_le_card hinc).trans card_image_le)
  have heq := rank d
    (all_zero ab ac bc hm hp hs' dz oa ob oc)
    (all_zero bc ab.rev ac.rev hm hp hs' dz ob oc oa)
    (all_zero ac.rev bc.rev ab hm hp hs' dz oc oa ob)
  intro q hq
  rw [← hd] at hq
  obtain ⟨i,_,rfl⟩ := mem_image.mp hq
  exact sub_eq_zero.mp (heq i)
end
end PairCuts

namespace PairCuts
noncomputable section
open Finset
open scoped Classical

variable {I J : Type} {A B C : I → ℕ} {A' B' C' : J → ℕ} {a b : ℕ}

variable [Fintype I] [Fintype J]

variable {D S : Finset ℕ}

def allowed (D S : Finset ℕ) := D.powerset.filter fun U => Even (U ∩ S).card

lemma ample (hs : S ⊆ D) (hd : 6 ≤ S.card) : D.card + 3 ≤ (allowed D S).card := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  have hxd := hs hx
  let g (U : Finset ℕ) := if Even (U ∩ S).card then U else insert x U
  let E := (D.erase x).powerset
  have sub : E.image g ⊆ allowed D S := by
    intro W hw
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hw
    have h := mem_powerset.mp hu
    have hn : x ∉ U := fun e => (mem_erase.mp (h e)).1 rfl
    have ud := h.trans (erase_subset _ _)
    apply mem_filter.mpr
    unfold g
    split
    · exact ⟨mem_powerset.mpr ud,by assumption⟩
    rename_i hn'
    refine ⟨mem_powerset.mpr (insert_subset hxd ud),?_⟩
    rw [show insert x U ∩ S = insert x (U ∩ S) by ext i; simp; grind,
      card_insert_of_notMem (by simp [hn])]
    simp only [Nat.even_iff] at hn' ⊢
    omega
  have m := card_le_card sub
  rw [card_image_of_injOn] at m
  · dsimp only [E] at m
    rw [card_powerset,card_erase_of_mem hxd] at m
    have bound (n : ℕ) (hn : 6 ≤ n) : n+3 ≤ 2^(n-1) := by
      induction n, hn using Nat.le_induction with
      | base => decide
      | succ k hk ih =>
        rw [show k.succ-1 = (k-1)+1 by omega,pow_succ]
        omega
    exact (bound _ (hd.trans (card_le_card hs))).trans m
  have back (U : Finset ℕ) (hu : U ∈ E) : (g U).erase x = U := by
    have hn : x ∉ U := fun e => (mem_erase.mp (mem_powerset.mp hu e)).1 rfl
    unfold g
    split <;> simp [hn]
  exact fun U hu V hv e => (back U hu).symm.trans ((congrArg (fun W => W.erase x) e).trans (back V hv))

lemma allowed_block {f : I → ℕ} (hf : Function.Injective f) (hs : univ.image f = S)
    (hd : S ⊆ D) (hp : Par A) (k : ℕ) : block f A k ∈ allowed D S := by
  have h : block f A k ⊆ S := by
    rw [←hs]
    exact image_mono f (filter_subset ..)
  apply mem_filter.mpr
  refine ⟨mem_powerset.mpr (h.trans hd),?_⟩
  rw [inter_eq_left.mpr h,block,card_image_of_injective _ hf]
  have e := hp (fun j => if j = k then 1 else 0)
  simpa only [sum_boole,Nat.cast_id] using e

lemma label_ok {t : J → ℕ} (ht : Function.Injective t) : clean t t := by
  refine ⟨fun _ _ e _ => ht e, ?_⟩
  intro x y z w h _ _ _
  exact .inr h

lemma label_rk {t : J → ℕ} (ht : Function.Injective t) : sharp t t t := by
  intro d h _ _ i
  simpa [fiber,ht.eq_iff] using h (t i)
end
end PairCuts

namespace PairCuts
noncomputable section
open Finset
open scoped Classical

variable {I J : Type} {A B C : I → ℕ} {A' B' C' : J → ℕ} {a b : ℕ}

variable [Fintype I] [Fintype J]

lemma cover_join {t : J → ℕ} (ht : Function.Injective t) (hn : ∀ j, t j ≠ 0)
    {f : I → ℕ} {g : J → ℕ} {H : Finset (Finset ℕ)}
    (h0 : ∅ ∈ H) (ha : ∀ i, A i ≤ a)
    (hA : ∀ k ≤ a, block f A k ∈ H) (hg : ∀ j, {g j} ∈ H) :
    ∀ k, block (Sum.elim f g) (join a A t) k ∈ H := by
  have big (j) : a < join a A t (.inr j) := by
    change a < shift a (t j)
    have := hn j
    rw [shift,ite_eq_right this]
    omega
  intro k
  by_cases hk : k ≤ a
  · suffices block (Sum.elim f g) (join a A t) k = block f A k by rw [this]; exact hA k hk
    ext x
    simp only [block,mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨i|j,e,rfl⟩
      · exact ⟨i,e,rfl⟩
      have := big j
      omega
    rintro ⟨i,e,rfl⟩
    exact ⟨.inl i,e,rfl⟩
  by_cases ex : ∃ j, join a A t (.inr j) = k
  · obtain ⟨j,hj⟩ := ex
    suffices block (Sum.elim f g) (join a A t) k = {g j} by rw [this]; exact hg j
    ext x
    simp only [block,mem_image,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · rintro ⟨i|i,e,rfl⟩
      · exact (hk (e ▸ ha i)).elim
      have eq : i = j := ht (shift_inj a (e.trans hj.symm))
      rw [eq]; rfl
    rintro rfl
    exact ⟨.inr j,hj,rfl⟩
  suffices block (Sum.elim f g) (join a A t) k = ∅ by rw [this]; exact h0
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨i|i,hi,_⟩ := mem_image.mp hx
  · have he : A i = k := (mem_filter.mp hi).2
    exact hk (he ▸ ha i)
  exact ex ⟨i,(mem_filter.mp hi).2⟩

lemma realize {D S : Finset ℕ} (P : Pack I) (hs : S ⊆ D) (hl : 6 ≤ S.card)
    {f : I → ℕ} {g : J → ℕ}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hS : univ.image f = S) (hT : univ.image g = D \ S) :
    ∃ H : Finset (Finset ℕ), H ⊆ allowed D S ∧ H.card = D.card + 3 ∧ recover D H := by
  have hfi (i : I) : f i ∈ S := hS ▸ mem_image_of_mem f (mem_univ i)
  have hgj (j : J) : g j ∈ D \ S := hT ▸ mem_image_of_mem g (mem_univ j)
  have dis (i : I) (j : J) : f i ≠ g j := fun e =>
    (mem_sdiff.mp (hgj j)).2 (e ▸ hfi i)
  have hfg : Function.Injective (Sum.elim f g) := by
    rintro (x|x) (y|y) e
    · exact congrArg Sum.inl (hf e)
    · exact (dis x y e).elim
    · exact (dis y x e.symm).elim
    exact congrArg Sum.inr (hg e)
  have hall : univ.image (Sum.elim f g) = D := by
    ext x
    constructor
    · rintro h
      obtain ⟨i|i,_,rfl⟩ := mem_image.mp h
      · exact hs (hfi i)
      exact (mem_sdiff.mp (hgj i)).1
    intro hx
    by_cases q : x ∈ S
    · rw [← hS] at q
      obtain ⟨i,_,rfl⟩ := mem_image.mp q
      exact mem_image.mpr ⟨.inl i,mem_univ _,rfl⟩
    have h : x ∈ univ.image g := hT.symm ▸ mem_sdiff.mpr ⟨hx,q⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨.inr j,mem_univ _,rfl⟩
  let X := (range (P.a+1)).image (block f P.A)
  let Y := (range (P.b+1)).image (block f P.B)
  let W := (Icc 1 P.c).image (block f P.C)
  let R := univ.image (fun j : J => ({g j} : Finset ℕ))
  let K := insert ∅ (((X ∪ Y) ∪ W) ∪ R)
  have sub : K ⊆ allowed D S := by
    intro U hu
    rcases mem_insert.mp hu with e|h
    · simp [e,allowed]
    rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with h|h
      · rcases mem_union.mp h with h|h
        · obtain ⟨k,_,rfl⟩ := mem_image.mp h
          exact allowed_block hf hS hs P.pa k
        obtain ⟨k,_,rfl⟩ := mem_image.mp h
        exact allowed_block hf hS hs P.pb k
      obtain ⟨k,_,rfl⟩ := mem_image.mp h
      exact allowed_block hf hS hs P.pc k
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    obtain ⟨h1,h2⟩ := mem_sdiff.mp (hgj j)
    have e : ({g j} : Finset ℕ) ∩ S = ∅ := by
      ext i
      simp
      grind
    simp [allowed,e,h1]
  have sz : K.card ≤ D.card + 3 := by
    have h1 : X.card ≤ P.a+1 := card_image_le.trans (card_range _).le
    have h2 : Y.card ≤ P.b+1 := card_image_le.trans (card_range _).le
    have h3 : W.card ≤ P.c := card_image_le.trans (by simp)
    have h4 : R.card ≤ Fintype.card J := card_image_le.trans card_univ.le
    have e := congrArg card hall
    rw [card_image_of_injective _ hfg, card_univ, Fintype.card_sum] at e
    have := P.size
    exact (card_insert_le _ _).trans (by
      have := card_union_le X Y
      have := card_union_le (X ∪ Y) W
      have := card_union_le (X ∪ Y ∪ W) R
      omega)
  obtain ⟨H,hk,ha,hcard⟩ := exists_subsuperset_card_eq sub sz (ample hs hl)
  refine ⟨H,ha,hcard,?_⟩
  have h0 : ∅ ∈ H := hk (mem_insert_self ..)
  have hg' (j) : {g j} ∈ H := hk (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem
    (fun i => ({g i} : Finset ℕ)) (mem_univ j))))
  let t := fun j => g j + 1
  have ht : Function.Injective t := fun _ _ h => hg (Nat.add_right_cancel h)
  have hn : ∀ j, t j ≠ 0 := fun _ => Nat.succ_ne_zero _
  have hab : away t t := fun j _ => hn j
  have ok := label_ok ht
  apply recovery hfg hall (clean_join P.ha P.hb P.ab hab P.AB ok)
    (clean_join P.ha P.hc (fun i _ => P.cn i) hab P.AC ok)
    (clean_join P.hb P.hc (fun i _ => P.cn i) hab P.BC ok)
    (sharp_join P.ha P.hb P.hc P.cn hn P.rk (label_rk ht)) h0
  · apply cover_join ht hn h0 P.ha _ hg'
    intro k hk'
    have h : block f P.A k ∈ X := mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hk'))
    exact hk (mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_union_left _ h))))
  · apply cover_join ht hn h0 P.hb _ hg'
    intro k hk'
    have h : block f P.B k ∈ Y := mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hk'))
    exact hk (mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_union_right _ h))))
  apply cover_join ht hn h0 P.hc _ hg'
  intro k hk'
  by_cases h : k = 0
  · simpa [block,h,P.cn] using h0
  have q : block f P.C k ∈ W := mem_image_of_mem _ (mem_Icc.mpr ⟨by omega,hk'⟩)
  exact hk (mem_insert_of_mem (mem_union_left _ (mem_union_right _ q)))
end
end PairCuts

open PairCuts Finset

theorem Conjectures.TriangleLogSaving.J04 : (open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let readSq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let recovers := fun (D : Finset ℕ) (cut : Finset ℕ → Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ V ∈ H, readSq D (cut V) w = readSq D (cut V) v) → ∀ x ∈ D, w x = v x
∃ r₀ : ℕ, 6 ≤ r₀ ∧ ∀ D S : Finset ℕ, S ⊆ D → Even S.card → r₀ ≤ S.card →
  ∃ H : Finset (Finset ℕ), H ⊆ D.powerset ∧
    (∀ U ∈ H, Even (U ∩ S).card) ∧ H.card = D.card + 3 ∧
    recovers D (fun U => U) H) := by
  classical
  refine ⟨1368,by decide,?_⟩
  intro D S hs hp hl
  obtain ⟨I,t,hI,⟨P⟩⟩ := all_even hp hl
  let e : I ≃ ↥S := Fintype.equivOfCardEq (hI.trans (Fintype.card_coe _).symm)
  let f := fun i => (e i).val
  let g := fun j : ↥(D \ S) => j.val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hS : univ.image f = S := by
    ext x
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (e i).property
    intro h
    exact mem_image.mpr ⟨e.symm ⟨x,h⟩,mem_univ _, by simp [f]⟩
  have hT : univ.image g = D \ S := by
    ext x
    constructor
    · intro h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact j.property
    intro h
    exact mem_image.mpr ⟨⟨x,h⟩, mem_univ _,rfl⟩
  obtain ⟨H,hk,hc,hr⟩ := realize P hs (by omega) hf Subtype.val_injective hS hT
  exact ⟨H,fun _ hu => (mem_filter.mp (hk hu)).1,
    fun _ hu => (mem_filter.mp (hk hu)).2,hc,hr⟩
