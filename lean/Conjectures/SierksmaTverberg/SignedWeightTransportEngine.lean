import Conjectures.SierksmaTverberg.FoundationsClosureAndExtremals
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Signed weight transport

Use a common generic ray in the tensor space for all colorings at both endpoints.
Each cone on an omitted column contributes the sign of its Cramer cofactor.
Two distinct hits cancel. A lone hit forces a nonnegative dependence even for
a degenerate destination. At a calibrated source the resulting coefficient
agrees with the signed containment indicator.

The face terms omitting an ordinary column sum to zero along a color fiber,
and the face omitting the free column is independent of its position.
No perturbation of the fixed base or transversality of a path is required.
The separate density argument uses independent translations of the color classes.
-/

open Finset
open scoped Classical
noncomputable section
namespace SignedTV


abbrev Col (k : ℕ) := Fin (k+1)
abbrev Index (d k : ℕ) := Fin (d+1) × Fin k
abbrev Free (d k : ℕ) := Option (Index d k)
abbrev Paint (d k : ℕ) := Index d k → Col k
abbrev Base (d k : ℕ) := Index d k → Tver.Pt d

variable {k d : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def vec (c : Col k) (b : Fin k) : ℝ :=
  if c.val < k then (if b.val = c.val then 1 else 0) else -1

@[simp] lemma vec_cast (c b : Fin k) :
    vec c.castSucc b = if b = c then 1 else 0 := by
  simp [vec,c.isLt,Fin.ext_iff]

@[simp] lemma vec_last (b : Fin k) : vec (Fin.last k) b = -1 := by simp [vec]

lemma vec_sum (b : Fin k) : ∑ c : Col k, vec c b = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp

def zeros (W : (I → Col k) → ℝ) :=
  ∀ (f : I → Col k) (i : I), ∑ c, W (Function.update f i c) = 0

def embed (g : I → Fin k) (i : I) : Col k := (g i).castSucc

def extend (u : (I → Fin k) → ℝ) (f : I → Col k) :=
  ∑ g : I → Fin k, u g * ∏ i, vec (f i) (g i)

lemma extend_embed (u : (I → Fin k) → ℝ) (g : I → Fin k) : extend u (embed g) = u g := by
  rw [extend,sum_eq_single_of_mem g (mem_univ g)]
  · simp [embed]
  intro b _ hb
  have hex : ∃ i, b i ≠ g i := Function.ne_iff.mp hb
  obtain ⟨i,hi⟩ := hex
  rw [prod_eq_zero (mem_univ i) (by simp [embed,hi]),mul_zero]

lemma extend_zero (u : (I → Fin k) → ℝ) : zeros (extend u) := by
  intro f i
  unfold extend
  rw [sum_comm]
  apply sum_eq_zero
  intro g _
  let r := ∏ j ∈ univ.erase i, vec (f j) (g j)
  have he (c : Col k) : ∏ j, vec (Function.update f i c j) (g j) = vec c (g i) * r := by
    rw [← mul_prod_erase _ _ (mem_univ i),Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  simp only [he,← Finset.mul_sum,← Finset.sum_mul,vec_sum,zero_mul,mul_zero]

lemma zero_ext {W U : (I → Col k) → ℝ} (hw : zeros W) (hu : zeros U)
    (he : ∀ g, W (embed g) = U (embed g)) : W = U := by
  let lastSet (f : I → Col k) := univ.filter fun i => f i = Fin.last k
  funext f
  generalize h : (lastSet f).card = n
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases hf : (lastSet f).Nonempty
    · obtain ⟨i,hi⟩ := hf
      have hi' := (mem_filter.mp hi).2
      have aux (c : Fin k) : W (Function.update f i c.castSucc) =
          U (Function.update f i c.castSucc) := by
        apply ih (lastSet (Function.update f i c.castSucc)).card _ _ rfl
        rw [← h]
        apply card_lt_card
        constructor
        · intro j hj
          obtain ⟨_,h'⟩ := mem_filter.mp hj
          by_cases e : j = i
          · exact e.symm ▸ hi
          rw [Function.update_of_ne e] at h'
          exact mem_filter.mpr ⟨mem_univ _,h'⟩
        intro hs
        have hh := (mem_filter.mp (hs hi)).2
        rw [Function.update_self] at hh
        exact Fin.castSucc_ne_last c hh
      have hf₁ : Function.update f i (Fin.last k) = f := by rw [← hi',Function.update_eq_self]
      have h₁ := hw f i
      have h₂ := hu f i
      rw [Fin.sum_univ_castSucc,hf₁] at h₁ h₂
      exact add_left_cancel ((congrArg (fun r => r + W f) (sum_congr rfl fun c _ =>
        (aux c).symm)).trans (h₁.trans h₂.symm))
    · have hlt (i : I) : (f i).val < k := by
        have hn : f i ≠ Fin.last k := fun e => hf ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩
        have := (f i).isLt
        have hne : (f i).val ≠ k := fun h => hn (Fin.ext h)
        omega
      exact he (fun i => ⟨(f i).val,hlt i⟩)

lemma extension (u : (I → Fin k) → ℝ) :
    ∃! W : (I → Col k) → ℝ, (∀ g, W (embed g) = u g) ∧ zeros W := by
  refine ⟨extend u,⟨extend_embed u,extend_zero u⟩,?_⟩
  rintro W ⟨hw,hz⟩
  exact zero_ext hz (extend_zero u) fun g => (hw g).trans (extend_embed u g).symm

end SignedTV
end

open Finset
open scoped Classical
noncomputable section
namespace SignedTV


open Matrix
open scoped Matrix

abbrev Vectors (I : Type) := Option I → I → ℝ
abbrev Coeff (I : Type) := Option I → ℝ
abbrev Sq (I : Type) := Matrix (Option I) (Option I) ℝ

variable {I : Type} [Fintype I] [DecidableEq I]

def aug (v : Vectors I) : Sq I
  | none, _ => 1
  | some j, i => v i j

def unitCol (I : Type) [DecidableEq I] : Coeff I := Pi.single none 1

def cofs (v : Vectors I) : Coeff I := cramer (aug v) (unitCol I)

def solves (v : Vectors I) (t : Coeff I) :=
  (∀ i, 0 ≤ t i) ∧ (aug v) *ᵥ t = unitCol I

def feasible (v : Vectors I) := ∃ t, solves v t

def regular (v : Vectors I) (z : I → ℝ) :=
  ∀ w, Tver.lin v w = z → ∀ i, w i = 0 → ∀ j, w j = 0 → j = i

def calibrated (v : Vectors I) :=
  ∀ t, solves v t → (aug v).det ≠ 0 ∧ ∀ i, 0 < t i

lemma aug_none (v : Vectors I) (t : Coeff I) : (aug v *ᵥ t) none = ∑ i, t i := by
  simp [Matrix.mulVec,dotProduct,aug]

lemma aug_some (v : Vectors I) (t : Coeff I) (j : I) :
    (aug v *ᵥ t) (some j) = Tver.lin v t j := by
  simp [Matrix.mulVec,dotProduct,aug,Tver.lin_apply,Finset.sum_apply,mul_comm]

lemma aug_iff (v : Vectors I) (t : Coeff I) (r : ℝ) :
    (aug v *ᵥ t = r • unitCol I) ↔ ∑ i, t i = r ∧ Tver.lin v t = 0 := by
  constructor
  · intro h
    constructor
    · rw [← aug_none v,h]; simp [unitCol]
    funext j
    rw [← aug_some,h]; simp [unitCol]
  · rintro ⟨ht,hv⟩
    funext i
    cases i with
    | none => rw [aug_none,ht]; simp [unitCol]
    | some j => rw [aug_some,hv]; simp [unitCol]

lemma solves_iff (v : Vectors I) (t : Coeff I) :
    solves v t ↔ 0 ≤ t ∧ (∑ i, t i = 1) ∧ Tver.lin v t = 0 := by
  have h := aug_iff v t 1
  rw [one_smul] at h
  exact and_congr_right fun _ => h

lemma cof_id (v : Vectors I) :
    ∑ i, cofs v i = (aug v).det ∧ Tver.lin v (cofs v) = 0 :=
  (aug_iff _ _ _).mp (Matrix.mulVec_cramer _ _)

lemma top_zero {A : Sq I} (h : ∀ w, A *ᵥ w = 0 → w = 0) : A.det ≠ 0 := by
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro a b he
  exact sub_eq_zero.mp (h _ (by rw [Matrix.mulVec_sub,he,sub_self]))

lemma cofs_ne {v : Vectors I} (i : Option I)
    (hin : ∀ u, Tver.lin v u = 0 → u i = 0 → u = 0) : cofs v i ≠ 0 := by
  rw [cofs,cramer_apply]
  apply top_zero
  intro w hw
  have he : (aug v).updateCol i (unitCol I) *ᵥ w =
      aug v *ᵥ (Function.update w i 0) + w i • unitCol I := by
    funext j
    simp only [Matrix.mulVec,dotProduct,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase univ
      (fun l => aug v j l * Function.update w i 0 l) (mem_univ i),
      Matrix.updateCol_self,Function.update_self,mul_zero,zero_add,add_comm _ (w i * _),mul_comm]
    congr 1
    exact sum_congr rfl fun l hl => by
      rw [Matrix.updateCol_ne (mem_erase.mp hl).1,Function.update_of_ne (mem_erase.mp hl).1]
  rw [he] at hw
  have hzero : Tver.lin v (Function.update w i 0) = 0 := by
    funext j
    have hj := congrFun hw (some j)
    simpa [aug_some,unitCol] using hj
  have hu := hin _ hzero (Function.update_self _ _ _)
  rw [hu,Matrix.mulVec_zero,zero_add] at hw
  have hi : w i = 0 := by simpa [unitCol] using congrFun hw none
  simpa [← hi] using hu

lemma augmented_nonsing {v : Vectors I} {t : Coeff I} (ht : solves v t)
    (hin : ∀ u, Tver.lin v u = 0 → u none = 0 → u = 0)
    (hp : 0 < t none) : (aug v).det ≠ 0 := by
  apply top_zero
  intro w hw
  have hv : Tver.lin v w = 0 := by funext j; rw [← aug_some,hw]; rfl
  let a := w none / t none
  have he : w - a • t = 0 := by
    apply hin
    · simp [hv,((solves_iff _ _).mp ht).2.2]
    · change w none - a * t none = 0
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hp.ne').symm
  have hs : a = 0 := by
    rw [sub_eq_zero.mp he,Matrix.mulVec_smul,ht.2] at hw
    simpa [unitCol] using congrFun hw none
  rw [sub_eq_zero.mp he,hs,zero_smul]

lemma calibrate {v : Vectors I} (hf : ∀ t, solves v t → ∀ i, 0 < t i) : calibrated v := by
  intro t ht
  have hp := hf t ht
  obtain ⟨ht₀,ht₁,htv⟩ := (solves_iff _ _).mp ht
  refine ⟨augmented_nonsing ht ?_ (hp none),hp⟩
  intro u hu hi
  by_contra hn
  obtain ⟨a,i,ha⟩ := Tver.direction u hn
  obtain ⟨s,_,hw,j,_,hj⟩ := Tver.pivot t (a • u) ht₀ (fun i _ => hp i) ⟨i,ha⟩
  let w := t + s • a • u
  have hw' : 0 < w none := by simpa [w,hi] using hp none
  have hs : 0 < ∑ i, w i := sum_pos' (fun i _ => hw i) ⟨none,mem_univ _,hw'⟩
  let z := (∑ i, w i)⁻¹ • w
  have hz : solves v z := by
    rw [solves_iff]
    refine ⟨fun i => mul_nonneg (inv_nonneg.mpr hs.le) (hw i),?_,?_⟩
    · simp only [z,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,inv_mul_cancel₀ hs.ne']
    · simp [z,w,hu,htv]
  have hj' : w j = 0 := hj
  have h := hf z hz j
  simp [z,hj'] at h

end SignedTV
end

open Finset
open scoped Classical
noncomputable section
namespace SignedTV


open Matrix
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I]
  {v : Vectors I} {z : I → ℝ} {i j : Option I}

def hit (v : Vectors I) (z : I → ℝ) (i : Option I) :=
  ∃ w, 0 ≤ w ∧ Tver.lin v w = z ∧ w i = 0

def sgn (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0

def flux (v : Vectors I) (z : I → ℝ) :=
  ∑ i ∈ univ.filter (hit v z), sgn (cofs v i)

lemma rigid (hr : regular v z) (hi : hit v z i) {u : Coeff I}
    (hu : Tver.lin v u = 0) (h : u i = 0) : u = 0 := by
  obtain ⟨w,_,hw,hw'⟩ := hi
  funext j
  change u j = 0
  by_contra hj
  let a := w j / u j
  have he : Tver.lin v (w - a • u) = z := by simp [hw,hu]
  have hz : (w - a • u) j = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hj).symm
  have hij := hr _ he i (by simp [h,hw']) j hz
  exact hj (hij.symm ▸ h)

lemma cofs_hit (hr : regular v z) (hi : hit v z i) : cofs v i ≠ 0 :=
  cofs_ne _ (fun _ => rigid hr hi)

lemma opposite (hr : regular v z) (hi : hit v z i) (hj : hit v z j) (hne : j ≠ i) :
    cofs v i * cofs v j < 0 := by
  have hi' := cofs_hit hr hi
  obtain ⟨a,ha,ha',hai⟩ := hi
  obtain ⟨b,hb,hb',hbj⟩ := hj
  have h₁ : 0 < a j := (show 0 ≤ a j from ha j).lt_of_ne
    (fun e => hne (hr a ha' i hai j e.symm))
  have h₂ : 0 < b i := (show 0 ≤ b i from hb i).lt_of_ne
    (fun e => hne (hr b hb' j hbj i e.symm).symm)
  have he : (cofs v i) • (b - a) - b i • cofs v = 0 := by
    apply rigid hr (i := i) ⟨a,ha,ha',hai⟩
    · simp [ha',hb',(cof_id v).2]
    · simp [hai,mul_comm]
  have eq : cofs v i * (0 - a j) - b i * cofs v j = 0 := by
    simpa [hbj] using congrFun he j
  have hlt : b i * (cofs v i * cofs v j) < 0 := by
    have hsq := mul_pos (sq_pos_of_ne_zero hi') h₁
    linarith [congrArg (fun t => cofs v i * t) eq]
  exact neg_of_mul_neg_right hlt h₂.le

lemma only_hit (hr : regular v z) (hi : hit v z i) (hj : hit v z j) (hne : j ≠ i) :
    univ.filter (hit v z) = {i,j} := by
  ext l
  simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
  constructor
  · intro hl
    by_contra! hn
    have ht : (cofs v i * cofs v j) * (cofs v l)^2 < 0 :=
      mul_neg_of_neg_of_pos (opposite hr hi hj hne) (sq_pos_of_ne_zero (cofs_hit hr hl))
    have hp := mul_pos_of_neg_of_neg (opposite hr hi hl hn.1) (opposite hr hj hl hn.2)
    linarith
  rintro (rfl|rfl) <;> assumption

lemma single_success (hr : regular v z) (hi : hit v z i)
    (hu : ∀ j, hit v z j → j = i) : feasible v := by
  let c := (cofs v i)⁻¹ • cofs v
  have hc : Tver.lin v c = 0 := by simp [c,(cof_id v).2]
  have hc' : c i = 1 := by simp [c,cofs_hit hr hi]
  have hnn : 0 ≤ c := by
    intro j
    by_contra! hj
    obtain ⟨w,hw,hw',hwi⟩ := hi
    have hpos (l) (hl : c l < 0) : 0 < w l := by
      apply (show 0 ≤ w l from hw l).lt_of_ne
      intro e
      rw [hr w hw' i hwi l e.symm,hc'] at hl
      exact one_pos.not_gt hl
    obtain ⟨t,_,ht,l,hl,hl'⟩ := Tver.pivot w c hw hpos ⟨j,hj⟩
    have he := hu l ⟨_,ht,by simp [hw',hc],hl'⟩
    rw [he,hc'] at hl
    exact one_pos.not_gt hl
  have hs : 0 < ∑ j, c j := sum_pos' (fun j _ => hnn j) ⟨i,mem_univ _,by rw [hc']; exact one_pos⟩
  refine ⟨(∑ j, c j)⁻¹ • c,(solves_iff _ _).mpr
    ⟨fun j => mul_nonneg (inv_nonneg.mpr hs.le) (hnn j),?_,by simp [hc]⟩⟩
  simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,inv_mul_cancel₀ hs.ne']

lemma flux_bound (hr : regular v z) :
    |flux v z| ≤ 1 ∧ (flux v z ≠ 0 → feasible v) := by
  by_cases hh : ∃ i, hit v z i
  · obtain ⟨i,hi⟩ := hh
    by_cases h : ∀ j, hit v z j → j = i
    · have he : univ.filter (hit v z) = {i} := by
        ext j; simp only [mem_filter,mem_univ,true_and,mem_singleton]
        exact ⟨h j,fun e => e.symm ▸ hi⟩
      rw [flux,he,sum_singleton]
      refine ⟨?_,fun _ => single_success hr hi h⟩
      unfold sgn
      split_ifs <;> norm_num
    push Not at h
    obtain ⟨j,hj,hn⟩ := h
    have hz : flux v z = 0 := by
      rw [flux,only_hit hr hi hj hn,sum_pair hn.symm]
      rcases mul_neg_iff.mp (opposite hr hi hj hn) with h|h
      · simp [sgn,h.1,h.2,not_lt.mpr h.2.le]
      simp [sgn,h.1,h.2,not_lt.mpr h.1.le]
    simp [hz]
  have he : univ.filter (hit v z) = ∅ := filter_eq_empty_iff.mpr fun i _ hi => hh ⟨i,hi⟩
  simp [flux,he]

end SignedTV
end

open Finset
open scoped Classical
noncomputable section
namespace SignedTV


open Matrix
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {v : Vectors I} {z : I → ℝ}

/-- A calibrated solution puts the origin inside a simplex. Subtract a multiple of its
barycentric coordinates to reach the first coordinate hyperplane. -/
lemma facet_exists {t : Coeff I} (ht : solves v t) (hc : calibrated v) (z : I → ℝ) :
    ∃ i, hit v z i := by
  obtain ⟨hd,hp⟩ := hc _ ht
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  obtain ⟨w,hw⟩ := hs (Option.elim' 0 z)
  have hlin : Tver.lin v w = z := by
    funext j
    rw [← aug_some,hw]; rfl
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => w i / t i) univ_nonempty
  let a := w i / t i
  refine ⟨i,w - a • t,?_,?_,?_⟩
  · intro l
    exact sub_nonneg.mpr ((le_div_iff₀ (hp l)).mp (hi l (mem_univ _)))
  · simp [hlin,((solves_iff _ _).mp ht).2.2]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ (hp i).ne').symm

lemma cof_scaled {t : Coeff I} (ht : solves v t) (hc : calibrated v) :
    cofs v = (aug v).det • t := by
  apply Matrix.mulVec_injective_of_det_ne_zero (hc _ ht).1
  rw [cofs,Matrix.mulVec_cramer,Matrix.mulVec_smul,ht.2]

lemma calibrated_flux (hc : calibrated v) (hr : regular v z) :
    flux v z = if feasible v then sgn (aug v).det else 0 := by
  by_cases hf : feasible v
  · rw [if_pos hf]
    obtain ⟨t,ht⟩ := hf
    obtain ⟨i,hi⟩ := facet_exists ht hc z
    have hp := (hc _ ht).2
    have he : univ.filter (hit v z) = {i} := by
      ext j
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      refine ⟨?_,fun h => h.symm ▸ hi⟩
      intro hj
      by_contra hn
      have hh := opposite hr hi hj hn
      rw [cof_scaled ht hc,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at hh
      have ht' := mul_nonneg (sq_nonneg (aug v).det) (mul_pos (hp i) (hp j)).le
      linarith
    rw [flux,he,sum_singleton,cof_scaled ht hc,Pi.smul_apply,smul_eq_mul]
    unfold sgn
    have hs : (aug v).det * t i < 0 ↔ (aug v).det < 0 := by
      exact ⟨fun h => neg_of_mul_neg_left h (hp i).le,fun h => mul_neg_of_neg_of_pos h (hp i)⟩
    simp only [mul_pos_iff_of_pos_right (hp i),hs]
  rw [if_neg hf]
  exact not_not.mp (fun hn => hf ((flux_bound hr).2 hn))

lemma common_ray {A : Type} [Fintype A] (v : A → Vectors I) :
    ∃ z, ∀ a, regular (v a) z := by
  let C := A × {s : Finset (Option I) // s.card < Fintype.card I}
  let U (c : C) := LinearMap.range (Tver.lin (fun i : ↥c.2.val => v c.1 i.val))
  have hd (c : C) : Dense (U c : Set (I → ℝ))ᶜ := by
    apply Tver.dense_outside
    apply lt_of_le_of_lt (LinearMap.finrank_range_le _)
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_coe]
    exact c.2.property
  have ho (c : C) : IsOpen (U c : Set (I → ℝ))ᶜ :=
    (U c).isClosed_of_finiteDimensional.isOpen_compl
  obtain ⟨z,hz⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  refine ⟨z,?_⟩
  intro a w he i hi j hj
  by_contra hn
  let B := (univ.erase i).erase j
  have hb : B.card < Fintype.card I := by
    have hk : 2 ≤ Fintype.card (Option I) := by
      exact (card_pair hn).symm.le.trans (card_le_univ _)
    rw [Fintype.card_option] at hk
    rw [show B = (univ.erase i).erase j from rfl,card_erase_of_mem
      (mem_erase.mpr ⟨hn,mem_univ _⟩),card_erase_of_mem (mem_univ _),card_univ,Fintype.card_option]
    omega
  apply Set.mem_iInter.mp hz (a,⟨B,hb⟩)
  refine ⟨fun i => w i.val,?_⟩
  change Tver.lin (fun i : ↥B => v a i.val) (fun i => w i.val) = z
  rw [← Tver.lin_restrict (v a) B (fun i => w i.val)]
  refine Eq.trans ?_ he
  apply congrArg (Tver.lin (v a))
  funext l
  by_cases h : l = i
  · subst l; simp [hi]
  by_cases h' : l = j
  · subst l; simp [hj]
  simp [B,h,h']

end SignedTV
end

open Finset
open scoped Classical
noncomputable section
namespace SignedTV


open Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}

def face (v : Vectors I) (z : I → ℝ) (i : Option I) :=
  if hit v z i then sgn (cofs v i) else 0

lemma face_sum (v : Vectors I) (z : I → ℝ) : flux v z = ∑ i, face v z i := by
  rw [flux,sum_filter]
  rfl

lemma face_congr (v w : Vectors I) (z : I → ℝ) (i : Option I)
    (h : ∀ j, j ≠ i → v j = w j) : face v z i = face w z i := by
  have hl (t : Coeff I) (ht : t i = 0) : Tver.lin v t = Tver.lin w t := by
    rw [Tver.lin_apply,Tver.lin_apply]
    apply sum_congr rfl
    intro j _
    by_cases hj : j = i
    · simp [hj,ht]
    rw [h j hj]
  have he : hit v z i ↔ hit w z i :=
    ⟨fun ⟨t,ht,hs,hi⟩ => ⟨t,ht,(hl t hi).symm.trans hs,hi⟩,
     fun ⟨t,ht,hs,hi⟩ => ⟨t,ht,(hl t hi).trans hs,hi⟩⟩
  have hd : (aug v).updateCol i (unitCol I) = (aug w).updateCol i (unitCol I) := by
    ext l j
    by_cases hj : j = i
    · rw [hj,updateCol_self,updateCol_self]
    rw [updateCol_ne hj,updateCol_ne hj]
    cases l with
    | none => rfl
    | some l => simp only [aug,h j hj]
  simp only [face,he,cofs,cramer_apply,hd]

def exchange (i : I) : ((I → Col k) × Col k) ≃ ((I → Col k) × Col k) :=
  let e := fun p : (I → Col k) × Col k => (Function.update p.1 i p.2,p.1 i)
  have hi : Function.Involutive e := by rintro ⟨f,c⟩; simp [e]
  hi.toPerm

lemma balanced_total (u : (I → Col k) → ℝ) (i : I)
    (hu : ∀ f, ∑ c, u (Function.update f i c) = 0) : ∑ f, u f = 0 := by
  let g := fun p : (I → Col k) × Col k => u p.1
  have h : ∑ p, g p = ∑ p : (I → Col k) × Col k, u (Function.update p.1 i p.2) :=
    (Equiv.sum_comp (exchange i) g).symm
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simp only [g,hu,sum_const_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

def coloring (f : I → Col k) : Option I → Col k := Option.elim' (Fin.last k) f

def pick (V : I → Col k → I → ℝ) (x : I → ℝ) (f : I → Col k) : Vectors I
  | none => x
  | some i => V i (f i)

lemma cancel (V : I → Col k → I → ℝ) (x z : I → ℝ)
    {W : (I → Col k) → ℝ} (hw : zeros W) (i : I) :
    ∑ f, face (pick V x f) z (some i) * W f = 0 := by
  apply balanced_total _ i
  intro f
  have he (c : Col k) : face (pick V x (Function.update f i c)) z (some i) =
      face (pick V x f) z (some i) := by
    apply face_congr
    rintro (_|j) h
    · rfl
    simp only [ne_eq,Option.some.injEq] at h
    simp [pick,h]
  simp only [he,← Finset.mul_sum,hw f i,mul_zero]

lemma flux_total (V : I → Col k → I → ℝ) (x z : I → ℝ)
    {W : (I → Col k) → ℝ} (hw : zeros W) :
    ∑ f, flux (pick V x f) z * W f = ∑ f, face (pick V x f) z none * W f := by
  simp only [face_sum,Finset.sum_mul]
  rw [sum_comm,Fintype.sum_option]
  simp only [cancel V x z hw,sum_const_zero,add_zero]

lemma transported (V : I → Col k → I → ℝ) (x y z : I → ℝ)
    {W : (I → Col k) → ℝ} (hw : zeros W) :
    ∑ f, flux (pick V x f) z * W f = ∑ f, flux (pick V y f) z * W f := by
  rw [flux_total V x z hw,flux_total V y z hw]
  refine sum_congr rfl fun f _ => congrArg (fun a => a * W f) ?_
  apply face_congr
  rintro (_|i) h
  · exact (h rfl).elim
  rfl

end SignedTV
end

open Finset
open scoped Classical
noncomputable section
namespace SignedTV


abbrev Config (d k : ℕ) := Free d k → Tver.Pt d
abbrev Painting (d k : ℕ) := Free d k → Col k

variable {d k : ℕ}

def space (B : Base d k) (x : Tver.Pt d) : Config d k := Option.elim' x B

def lift (y : Tver.Pt d) (j : Fin (d+1)) : ℝ := if h : j.val < d then y ⟨j.val,h⟩ else 1

def tensor (y : Tver.Pt d) (c : Col k) (p : Index d k) := lift y p.1 * vec c p.2

def cloud (P : Config d k) (q : Painting d k) : Vectors (Index d k) :=
  fun i => tensor (P i) (q i)

def part (q : Painting d k) (c : Col k) : Finset (Free d k) :=
  univ.filter (fun i => q i = c)

@[simp] lemma mem_part (q : Painting d k) (c : Col k) (i : Free d k) :
    i ∈ part q c ↔ q i = c := by simp [part]

def mass (P : Config d k) (q : Painting d k) (w : Coeff (Index d k)) (c : Col k)
    (j : Fin (d+1)) := ∑ i ∈ part q c, w i * lift (P i) j

lemma vec_indicator (c : Col k) (b : Fin k) : vec c b =
    (if c = b.castSucc then 1 else 0) - (if c = Fin.last k then 1 else 0) := by
  induction c using Fin.lastCases with
  | last => simp [Ne.symm (Fin.castSucc_ne_last b)]
  | cast j => simp [eq_comm (a := b) (b := j)]

lemma coordinate (P : Config d k) (q : Painting d k) (w : Coeff (Index d k))
    (j : Fin (d+1)) (b : Fin k) :
    Tver.lin (cloud P q) w (j,b) = mass P q w b.castSucc j - mass P q w (Fin.last k) j := by
  simp only [Tver.lin_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,cloud,tensor,
    vec_indicator,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,mass,part,sum_filter]

lemma all_mass {P : Config d k} {q : Painting d k} {w : Coeff (Index d k)}
    (he : Tver.lin (cloud P q) w = 0) (a b : Col k) :
    mass P q w a = mass P q w b := by
  have aux (c : Col k) : mass P q w c = mass P q w (Fin.last k) := by
    induction c using Fin.lastCases with
    | last => rfl
    | cast u =>
      ext j
      apply sub_eq_zero.mp
      rw [← coordinate,he]; rfl
  exact (aux a).trans (aux b).symm

lemma common_amount {P : Config d k} {q : Painting d k} {w : Coeff (Index d k)}
    (hw : solves (cloud P q) w) :
    ∃ (s : ℝ) (p : Tver.Pt d), 0 < s ∧ ∀ c, (∑ i ∈ part q c, w i • P i) = p ∧
      (∑ i ∈ part q c, w i) = s := by
  obtain ⟨hn,ht,he⟩ := (solves_iff _ _).mp hw
  have hx : ∃ i, 0 < w i := by
    by_contra! h
    have hz : w = 0 := funext fun i => le_antisymm (h i) (hn i)
    simp [hz] at ht
  obtain ⟨i,hi⟩ := hx
  refine ⟨∑ l ∈ part q (q i), w l,∑ l ∈ part q (q i), w l • P l,?_,?_⟩
  · exact sum_pos' (fun a _ => hn a) ⟨i,by simp,hi⟩
  intro c
  have hc := all_mass he c (q i)
  constructor
  · funext j
    simpa [mass,lift,j.isLt,Finset.sum_apply] using congrFun hc j.castSucc
  · simpa [mass,lift] using congrFun hc (Fin.last d)

lemma weighted_hull (P : Config d k) (B : Finset (Free d k)) (w : Coeff (Index d k))
    (hw : ∀ i, 0 ≤ w i) {s : ℝ} {p : Tver.Pt d} (hs : 0 < s)
    (he : (∑ i ∈ B, w i • P i) = p) (ht : (∑ i ∈ B, w i) = s) :
    s⁻¹ • p ∈ convexHull ℝ (P '' (B : Set (Free d k))) := by
  have hsum : ∑ i ∈ B, s⁻¹ * w i = 1 := by rw [← Finset.mul_sum,ht,inv_mul_cancel₀ hs.ne']
  have h := (convex_convexHull ℝ (P '' (B : Set (Free d k)))).sum_mem
    (fun i _ => mul_nonneg (inv_nonneg.mpr hs.le) (hw i)) hsum
    (fun i hi => subset_convexHull ℝ _ (Set.mem_image_of_mem P hi))
  simpa only [← smul_smul,← Finset.smul_sum,he] using h

lemma meets_parts {P : Config d k} {q : Painting d k} (hf : feasible (cloud P q)) :
    ∃ y, ∀ c, y ∈ convexHull ℝ (P '' (part q c : Set (Free d k))) := by
  obtain ⟨w,hw⟩ := hf
  obtain ⟨s,p,hs,h⟩ := common_amount hw
  exact ⟨s⁻¹ • p,fun c => weighted_hull P _ w hw.1 hs (h c).1 (h c).2⟩

end SignedTV
end

open Finset
open scoped Classical
noncomputable section
namespace SignedTV


abbrev Delta (d k : ℕ) := Fin k → Tver.Pt d
abbrev Ambient (d k : ℕ) := Delta d k × (Col k → ℝ)

variable {d k : ℕ}

def offset (c : Col k) (z : Delta d k) : Tver.Pt d :=
  if h : c.val < k then z ⟨c.val,h⟩ else 0

def shifted (P : Config d k) (q : Painting d k) (z : Delta d k) : Config d k :=
  fun i => P i - offset (q i) z

def tint (c : Col k) : Tver.Pt d →ₗ[ℝ] Delta d k where
  toFun p := fun b => vec c b • p
  map_add' x y := by funext i; simp [smul_add]
  map_smul' r x := by funext i; simp [smul_comm (vec c i) r]

def marker (c : Col k) (p : Tver.Pt d) : (Ambient d k) := (tint c p,Pi.single c 1)

def missing (q : Painting d k) (i₀ : Free d k) : Tver.Family (Free d k) := univ.image fun c => (part q c).erase i₀

def columnSpace (P : Config d k) (q : Painting d k) (i₀ : Free d k) : Submodule ℝ (Ambient d k) :=
  Submodule.span ℝ (Set.range (fun i : ↥(univ.erase i₀) => marker (q i.val) (P i.val)))

lemma mark_inside (P : Config d k) (q : Painting d k) {i₀ i : Free d k} (hi : i ≠ i₀) :
    marker (q i) (P i) ∈ columnSpace P q i₀ :=
  Submodule.subset_span ⟨⟨i,mem_erase.mpr ⟨hi,mem_univ i⟩⟩,rfl⟩

lemma mark_convex (U : Submodule ℝ (Ambient d k)) (c : Col k) (v : Tver.Pt d) :
    Convex ℝ {y | marker c (y+v) ∈ U} := by
  intro x hx y hy a b ha hb hab
  have he : a • x + b • y + v = a • (x+v) + b • (y+v) := by
    rw [smul_add,smul_add,add_add_add_comm (a • x),← add_smul,hab,one_smul]
  have e : marker c (a • x + b • y + v) = a • marker c (x+v) + b • marker c (y+v) := by
    rw [he]
    apply Prod.ext <;> simp [marker,map_add,map_smul,← add_smul,hab]
  change marker c _ ∈ U
  rw [e]
  exact U.add_mem (U.smul_mem a hx) (U.smul_mem b hy)

def tags (k : ℕ) : Col k → ℝ := ∑ c, Pi.single c 1

lemma marker_sum (z : Delta d k) (y : Tver.Pt d) :
    ∑ c, marker c (y + offset c z) = (z,tags k) := by
  apply Prod.ext
  · funext b j
    rw [Prod.fst_sum,Fin.sum_univ_castSucc]
    simp [marker,tint,offset,Finset.sum_apply,ite_smul]
  · rw [Prod.snd_sum]; rfl

lemma displacement {P : Config d k} {q : Painting d k} {i₀ : Free d k} {z : (Delta d k)}
    (h : Tver.meets (shifted P q z) (missing q i₀)) : (z,tags k) ∈ columnSpace P q i₀ := by
  obtain ⟨y,hy⟩ := h
  have hm (c : Col k) : marker c (y + offset c z) ∈ columnSpace P q i₀ := by
    have hc := hy ((part q c).erase i₀) (mem_image_of_mem _ (mem_univ c))
    refine convexHull_min ?_ (mark_convex (columnSpace P q i₀) c (offset c z)) hc
    rintro _ ⟨i,hi,rfl⟩
    obtain ⟨hn,hc⟩ := mem_erase.mp hi
    obtain rfl := (mem_part _ _ _).mp hc
    change marker (q i) (shifted P q z i + offset (q i) z) ∈ columnSpace P q i₀
    rw [shifted,sub_add_cancel]
    exact mark_inside _ _ hn
  rw [← marker_sum z y]
  exact Submodule.sum_mem _ fun c _ => hm c

lemma column_top {P : Config d k} {q : Painting d k} {i₀ : Free d k}
    (h : Tver.meets P (missing q i₀))
    (hd : ∀ z : (Delta d k), (z,(0:Col k → ℝ)) ∈ columnSpace P q i₀) : columnSpace P q i₀ = ⊤ := by
  let U := columnSpace P q i₀
  obtain ⟨y,hy⟩ := h
  have htag (c : Col k) : ((0:(Delta d k)),Pi.single c (1:ℝ)) ∈ U := by
    have hc := hy ((part q c).erase i₀) (mem_image_of_mem _ (mem_univ c))
    obtain ⟨i,hi⟩ := Set.image_nonempty.mp (convexHull_nonempty_iff.mp ⟨y,hc⟩)
    obtain ⟨hn,hp⟩ := mem_erase.mp hi
    obtain rfl := (mem_part _ _ _).mp hp
    have he : marker (q i) (P i) - (tint (q i) (P i),0) =
        ((0:(Delta d k)),Pi.single (q i) (1:ℝ)) := by apply Prod.ext <;> simp [marker]
    rw [← he]
    exact U.sub_mem (mark_inside P q hn) (hd _)
  apply top_unique
  rintro ⟨z,v⟩ _
  have hv : ((0:(Delta d k)),v) ∈ U := by
    have he : ((0:(Delta d k)),v) = ∑ c : Col k, v c • (((0:(Delta d k)),Pi.single c (1:ℝ)) : (Ambient d k)) := by
      apply Prod.ext
      · simp [Prod.fst_sum]
      · simp only [Prod.snd_sum,Prod.smul_snd]
        exact pi_eq_sum_univ' v
    rw [he]
    exact U.sum_mem fun c _ => U.smul_mem _ (htag c)
  have he : (z,v) = (z,(0:Col k → ℝ)) + ((0:(Delta d k)),v) := by simp
  rw [he]
  exact U.add_mem (hd _) hv

lemma dense_miss (q : Painting d k) (i₀ : Free d k) :
    Dense {P : Config d k | Tver.meets P (missing q i₀)}ᶜ := by
  rw [← interior_eq_empty_iff_dense_compl]
  by_contra h
  obtain ⟨P,hP⟩ := Set.nonempty_iff_ne_empty.mpr h
  have hp : Tver.meets P (missing q i₀) := interior_subset hP
  have hz : shifted P q 0 = P := by
    funext i; simp [shifted,offset]
  let W := (columnSpace P q i₀).comap (LinearMap.inl ℝ (Delta d k) (Col k → ℝ))
  have he : W = ⊤ := by
    apply W.eq_top_of_nonempty_interior'
    refine ⟨0,?_⟩
    have hc : Continuous (shifted P q) := by
      unfold shifted offset
      apply continuous_pi
      intro i
      split_ifs <;> fun_prop
    refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      ((isOpen_interior.preimage hc).mem_nhds
        (show shifted P q 0 ∈ interior {P | Tver.meets P (missing q i₀)} by rwa [hz])) ?_)
    intro z hz'
    have hm : (z,tags k) ∈ columnSpace P q i₀ :=
      displacement (interior_subset (show shifted P q z ∈ interior {P | Tver.meets P (missing q i₀)}
        from hz'))
    have h₀ : ((0:(Delta d k)),tags k) ∈ columnSpace P q i₀ := displacement (by rwa [hz])
    change (z,(0:Col k → ℝ)) ∈ columnSpace P q i₀
    simpa using (columnSpace P q i₀).sub_mem hm h₀
  have ht := column_top hp (fun z => show z ∈ W from he.symm ▸ Submodule.mem_top)
  have hb : Module.finrank ℝ (columnSpace P q i₀) ≤ (d+1)*k := by
    unfold columnSpace
    exact (finrank_range_le_card (R := ℝ) (fun i : ↥(univ.erase i₀) => marker (q i.val) (P i.val))).trans
      (by simp [card_erase_of_mem,Free,Index])
  rw [ht,finrank_top] at hb
  simp [Ambient,Delta,Tver.Pt,Col,Module.finrank_prod,Module.finrank_pi_fintype] at hb
  nlinarith

lemma dense_general : Dense {P : Config d k | ∀ q, calibrated (cloud P q)} := by
  let A (s : Painting d k × Free d k) := {P : Config d k | Tver.meets P (missing s.1 s.2)}ᶜ
  have hd : Dense (⋂ s, A s) := dense_iInter_of_isOpen
    (fun s => (Tver.closed_meet (missing s.1 s.2)).isOpen_compl)
    (fun s => dense_miss s.1 s.2)
  apply hd.mono
  intro P hP q
  apply calibrate
  intro w hw i₀
  apply (hw.1 i₀).lt_of_ne
  intro hk
  obtain ⟨s,p,hs,h⟩ := common_amount hw
  apply Set.mem_iInter.mp hP (q,i₀)
  refine ⟨s⁻¹ • p,?_⟩
  intro B hb
  obtain ⟨c,_,rfl⟩ := mem_image.mp hb
  apply weighted_hull _ _ w hw.1 hs
  · refine Eq.trans (sum_subset (erase_subset _ _) ?_) (h c).1
    intro i hi hn'
    have e : i = i₀ := by by_contra h'; exact hn' (mem_erase.mpr ⟨h',hi⟩)
    simp [e,← hk]
  · refine Eq.trans (sum_subset (erase_subset _ _) ?_) (h c).2
    intro i hi hn'
    have e : i = i₀ := by by_contra h'; exact hn' (mem_erase.mpr ⟨h',hi⟩)
    rw [e,← hk]

lemma dense_space : Dense {p : Base d k × Tver.Pt d |
    ∀ q, calibrated (cloud (space p.1 p.2) q)} := by
  let F : Config d k → Base d k × Tver.Pt d := fun P => (fun i => P (some i),P none)
  have hf : Continuous F := by unfold F; fun_prop
  have hs : Function.Surjective F := fun p => ⟨space p.1 p.2,rfl⟩
  apply (hs.denseRange.dense_image hf dense_general).mono
  rintro _ ⟨P,hP,rfl⟩ q
  have he : space (F P).1 (F P).2 = P := by funext i; cases i <;> rfl
  rw [he]
  exact hP q

end SignedTV
end

open Finset
open scoped Classical
noncomputable section
namespace SignedTV


variable {d k : ℕ}

abbrev Labels (d k : ℕ) := Fin (k*(d+1)+1)

def idx : Free d k → Labels d k
  | none => Fin.last _
  | some i => ⟨i.2.val + k*i.1.val, by
      apply Nat.lt_succ_of_lt
      calc
        i.2.val + k*i.1.val < k + k*i.1.val := Nat.add_lt_add_right i.2.isLt _
        _ = k * (i.1.val+1) := by rw [Nat.mul_succ,add_comm]
        _ ≤ k * (d+1) := Nat.mul_le_mul_left k i.1.isLt⟩

def decode (hk : 0 < k) (i : Labels d k) : Free d k :=
  if h : i.val < k*(d+1) then
    some (⟨i.val / k,Nat.div_lt_of_lt_mul h⟩,⟨i.val % k,Nat.mod_lt _ hk⟩)
  else none

def positions (d : ℕ) (hk : 0 < k) : Free d k ≃ Labels d k where
  toFun := idx
  invFun := decode hk
  left_inv i := by
    cases i with
    | none => simp [decode,idx]
    | some i =>
      have hs : (idx (some i)).val < k*(d+1) := by
        change i.2.val + k*i.1.val < k*(d+1)
        rw [mul_comm k (d+1)]
        exact (finProdFinEquiv i).isLt
      rw [decode,dif_pos hs]
      apply congrArg some
      apply Prod.ext
      · apply Fin.ext
        change (i.2.val + k*i.1.val) / k = i.1.val
        rw [Nat.add_mul_div_left _ _ hk,Nat.div_eq_of_lt i.2.isLt,zero_add]
      · apply Fin.ext
        change (i.2.val + k*i.1.val) % k = i.2.val
        rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.2.isLt]
  right_inv i := by
    rw [decode]
    split
    · exact Fin.ext (Nat.mod_add_div i.val k)
    · apply Fin.ext
      change k*(d+1) = i.val
      omega

def assembly (hk : 0 < k) (B : Base d k) (x : Tver.Pt d) (i : Labels d k) :=
  if h : i.val < k*(d+1) then
    B (⟨i.val / k,Nat.div_lt_of_lt_mul h⟩,⟨i.val % k,Nat.mod_lt _ hk⟩)
  else x

lemma assembly_eq (hk : 0 < k) (B : Base d k) (x : Tver.Pt d) (i : Labels d k) :
    assembly hk B x i = space B x ((positions d hk).symm i) := by
  change assembly hk B x i = space B x (decode hk i)
  unfold assembly decode
  split <;> rfl

end SignedTV
end

open Finset
open scoped Classical
noncomputable section
namespace SignedTV


variable {d k : ℕ}

def lifted (B : Base d k) (x : Tver.Pt d) (f : Paint d k) :=
  cloud (space B x) (coloring f)

lemma open_blocks {B : Base d k} {x : Tver.Pt d} {f : Paint d k}
    (hf : feasible (lifted B x f)) :
    ∃ y, ∀ c : Fin k, y ∈ convexHull ℝ (B '' {i | (f i).val = c.val}) := by
  obtain ⟨y,hy⟩ := meets_parts hf
  refine ⟨y,fun c => convexHull_mono ?_ (hy c.castSucc)⟩
  rintro _ ⟨(_|i),hi,rfl⟩
  · exact (Fin.castSucc_ne_last c ((mem_part _ _ _).mp hi).symm).elim
  exact ⟨i,congrArg Fin.val ((mem_part _ _ _).mp hi),rfl⟩

def repaint (hk : 0 < k) (w : Paint d k × Col k) (i : Labels d k) :=
  Equiv.swap (Fin.last k) w.2 (coloring w.1 ((positions d hk).symm i))

def orderAt (hk : 0 < k) (w : Paint d k × Col k) (c : Col k) :=
  univ.filter fun i => repaint hk w i = c

@[simp] lemma mem_order (hk : 0 < k) (w : Paint d k × Col k) (c : Col k) (i : Labels d k) :
    i ∈ orderAt hk w c ↔ repaint hk w i = c := by simp [orderAt]

lemma order_inj (hk : 0 < k) : Function.Injective (orderAt (d := d) hk) := by
  rintro ⟨f,a⟩ ⟨g,b⟩ h
  have he (i : Free d k) :
      Equiv.swap (Fin.last k) a (coloring f i) = Equiv.swap (Fin.last k) b (coloring g i) := by
    have hm : positions d hk i ∈ orderAt hk (f,a) (repaint hk (g,b) (positions d hk i)) :=
      by rw [h]; simp
    simpa [repaint] using (mem_order _ _ _ _).mp hm
  have hab : a = b := by simpa [coloring] using he none
  subst b
  exact Prod.ext (funext fun i => (Equiv.swap (Fin.last k) a).injective (he (some i))) rfl

lemma is_order {B : Base d k} {x : Tver.Pt d} (hk : 0 < k) {w : Paint d k × Col k}
    (hf : feasible (lifted B x w.1)) :
    Tver.ordered (assembly hk B x) (orderAt hk w) := by
  obtain ⟨y,hy⟩ := meets_parts hf
  have hc (c : Col k) : y ∈ convexHull ℝ
      (assembly hk B x '' (orderAt hk w c : Set (Labels d k))) := by
    let e := Equiv.swap (Fin.last k) w.2
    refine convexHull_mono ?_ (hy (e.symm c))
    rintro _ ⟨i,hi,rfl⟩
    refine ⟨positions d hk i,(mem_order _ _ _ _).mpr ?_,?_⟩
    · rw [repaint,Equiv.symm_apply_apply,(mem_part _ _ _).mp hi]
      exact e.apply_symm_apply c
    rw [assembly_eq,Equiv.symm_apply_apply]
  refine ⟨?_,?_,fun i => ⟨repaint hk w i,by simp⟩,y,hc⟩
  · intro c
    exact Set.image_nonempty.mp (convexHull_nonempty_iff.mp ⟨y,hc c⟩)
  intro a b h
  exact disjoint_left.mpr fun i hi hj => h (((mem_order _ _ _ _).mp hi).symm.trans
    ((mem_order _ _ _ _).mp hj))

lemma count_bound (B : Base d k) (x : Tver.Pt d) (hk : 0 < k) :
    (univ.filter fun f => feasible (lifted B x f)).card ≤
    k.factorial * Tver.countT (k+1) (assembly hk B x) := by
  let A := univ.filter fun f => feasible (lifted B x f)
  let S := A ×ˢ (univ : Finset (Col k))
  have h : (S : Set (Paint d k × Col k)).ncard ≤
      Set.ncard {Q : Col k → Finset (Labels d k) | Tver.ordered (assembly hk B x) Q} := by
    apply Set.ncard_le_ncard_of_injOn (orderAt hk) _ (order_inj hk).injOn
    exact fun w hw => is_order hk (mem_filter.mp (mem_product.mp hw).1).2
  rw [Set.ncard_coe_finset,show S = A ×ˢ (univ : Finset (Col k)) from rfl,card_product,
    card_univ,Fintype.card_fin,Tver.count_ordered,Nat.factorial_succ,mul_assoc,mul_comm A.card] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.succ_pos k)

end SignedTV
end

open Finset
open scoped Classical
noncomputable section
namespace SignedTV


variable {d k : ℕ}

lemma as_pick (B : Base d k) (x : Tver.Pt d) (f : Paint d k) :
    lifted B x f = pick (fun i c => tensor (B i) c) (tensor x (Fin.last k)) f := by
  funext i
  cases i <;> rfl

def signed (B : Base d k) (x : Tver.Pt d) (W : Paint d k → ℝ) :=
  ∑ f, if feasible (lifted B x f) then sgn (aug (lifted B x f)).det * W f else 0

lemma signed_eq (B : Base d k) (x₀ x : Tver.Pt d) (W : Paint d k → ℝ)
    (hc : ∀ f, calibrated (lifted B x₀ f)) (hw : zeros W) :
    ∃ z, (∀ f, regular (lifted B x f) z) ∧
      signed B x₀ W = ∑ f, flux (lifted B x f) z * W f := by
  obtain ⟨z,hz⟩ := common_ray (fun w : Bool × Paint d k => lifted B (if w.1 then x₀ else x) w.2)
  refine ⟨z,fun f => hz (false,f),?_⟩
  calc
    signed B x₀ W = ∑ f, flux (lifted B x₀ f) z * W f := by
      apply sum_congr rfl
      intro f _
      rw [calibrated_flux (hc f) (hz (true,f))]
      split <;> simp
    _ = _ := by
      simp only [as_pick]
      exact transported _ _ _ _ hw

lemma signed_bound (hk : 0 < k) (B : Base d k) (x₀ : Tver.Pt d)
    (W : Paint d k → ℝ) (b : ℝ) (hc : ∀ f, calibrated (lifted B x₀ f))
    (hb : 0 < b) (hw : zeros W)
    (hu : ∀ f : Paint d k, (∃ y, ∀ c : Fin k,
      y ∈ convexHull ℝ (B '' {i | (f i).val = c.val})) → |W f| ≤ b)
    (x : Tver.Pt d) : |signed B x₀ W| ≤
      (k.factorial : ℝ) * b * (Tver.countT (k+1) (assembly hk B x) : ℝ) := by
  obtain ⟨z,hz,he⟩ := signed_eq B x₀ x W hc hw
  rw [he]
  calc
    _ ≤ ∑ f, |flux (lifted B x f) z * W f| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ f, if feasible (lifted B x f) then b else 0 := by
      apply sum_le_sum
      intro f _
      have hh := flux_bound (hz f)
      split_ifs with h
      · rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hh.1).trans (hu f (open_blocks h))
      · have hz' := not_not.mp (mt hh.2 h)
        simp [hz']
    _ = ((univ.filter fun f => feasible (lifted B x f)).card : ℝ) * b := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
    _ ≤ ((k.factorial * Tver.countT (k+1) (assembly hk B x) : ℕ) : ℝ) * b :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count_bound B x hk)) hb.le
    _ = _ := by rw [Nat.cast_mul]; ring


end SignedTV
end

open Finset
open scoped Classical
noncomputable section
namespace SignedTV


variable {d k : ℕ}

def sourceMat :
    ∀ (d r : ℕ), 2 ≤ r →
      ((Fin (d + 1) × Fin (r - 1)) → (Fin d → ℝ)) → (Fin d → ℝ) →
      ((Fin (d + 1) × Fin (r - 1)) → Fin r) →
      Matrix (Option (Fin (d + 1) × Fin (r - 1))) (Option (Fin (d + 1) × Fin (r - 1))) ℝ := by
  classical
  let vVec : (∀ (r : ℕ), Fin r → (Fin (r - 1) → ℝ)) :=
    fun r c u =>
      if c.1 < r - 1 then (if u.1 = c.1 then 1 else 0) else -1
  let homog : (∀ (d : ℕ), (Fin d → ℝ) → (Fin (d + 1) → ℝ)) :=
    fun d y j =>
      if h : j.1 < d then y ⟨j.1, h⟩ else 1
  let augMat :
      (∀ (d r : ℕ), 2 ≤ r →
        ((Fin (d + 1) × Fin (r - 1)) → (Fin d → ℝ)) → (Fin d → ℝ) →
        ((Fin (d + 1) × Fin (r - 1)) → Fin r) →
        Matrix (Option (Fin (d + 1) × Fin (r - 1))) (Option (Fin (d + 1) × Fin (r - 1))) ℝ) :=
    fun d r hr B x f row col =>
      match row with
      | none => 1
      | some p =>
        match col with
        | none => homog d x p.1 * vVec r ⟨r - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ p.2
        | some i => homog d (B i) p.1 * vVec r (f i) p.2
  exact augMat

lemma exact_aug (hr : 2 ≤ k+1) (B : Base d k) (x : Tver.Pt d) (f : Paint d k) :
    sourceMat d (k+1) hr B x f = aug (lifted B x f) := by
  ext row col
  cases row <;> cases col <;> rfl

def exactCalib (hr : 2 ≤ k+1) (B : Base d k) (x : Tver.Pt d) :=
  ∀ (f : Paint d k) (t : Coeff (Index d k)), (∀ a, 0 ≤ t a) →
    Matrix.mulVec (sourceMat d (k+1) hr B x f) t = Pi.single none 1 →
    (sourceMat d (k+1) hr B x f).det ≠ 0 ∧ ∀ a, 0 < t a

lemma calib_iff (hr : 2 ≤ k+1) (B : Base d k) (x : Tver.Pt d) :
    exactCalib hr B x ↔ ∀ f, calibrated (lifted B x f) := by
  unfold exactCalib
  simp only [exact_aug]
  exact ⟨fun h f t ht => h f t ht.1 ht.2,fun h f t hn ht => h f t ⟨hn,ht⟩⟩

lemma explicit_bound (hk : 0 < k) (B : Base d k) (x₀ : Tver.Pt d)
    (W : Paint d k → ℝ) (b : ℝ) (hc : exactCalib (Nat.succ_le_succ hk) B x₀)
    (hb : 0 < b) (hw : zeros W)
    (hu : ∀ f : Paint d k, (∃ y, ∀ c : Fin k,
      y ∈ convexHull ℝ (B '' {i | (f i).val = c.val})) → |W f| ≤ b)
    (x : Tver.Pt d) :
    |∑ f : Paint d k, if ∃ t : Coeff (Index d k), (∀ a, 0 ≤ t a) ∧
        Matrix.mulVec (sourceMat d (k+1) (Nat.succ_le_succ hk) B x₀ f) t = Pi.single none 1
       then sgn (sourceMat d (k+1) (Nat.succ_le_succ hk) B x₀ f).det * W f else 0| ≤
      (k.factorial : ℝ) * b * (Tver.countT (k+1) (assembly hk B x) : ℝ) := by
  simp only [exact_aug]
  exact signed_bound hk B x₀ W b ((calib_iff _ _ _).mp hc) hb hw hu x

lemma explicit_dense (d k : ℕ) (hr : 2 ≤ k+1) : Dense {p : Base d k × Tver.Pt d | exactCalib hr p.1 p.2} := by
  apply dense_space.mono
  intro p hp
  exact (calib_iff _ _ _).mpr fun f => hp (coloring f)

end SignedTV
end

theorem Conjectures.SierksmaTverberg.SignedWeightTransportEngine : (by
  classical
  let TverbergValid :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) →
        Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) → Prop) :=
    fun d r P F =>
      F.card = r ∧ (∀ B ∈ F, B.Nonempty) ∧
      (∀ i : Fin ((r - 1) * (d + 1) + 1), ∃! B, B ∈ F ∧ i ∈ B) ∧
      ∃ y : Fin d → ℝ, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (Fin ((r - 1) * (d + 1) + 1))))
  let TverbergCount :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) → ℕ) :=
    fun d r P =>
      Nat.card {F : Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) // TverbergValid d r P F}
  let vVec : (∀ (r : ℕ), Fin r → (Fin (r - 1) → ℝ)) :=
    fun r c u =>
      if c.1 < r - 1 then (if u.1 = c.1 then 1 else 0) else -1
  let homog : (∀ (d : ℕ), (Fin d → ℝ) → (Fin (d + 1) → ℝ)) :=
    fun d y j =>
      if h : j.1 < d then y ⟨j.1, h⟩ else 1
  let augMat :
      (∀ (d r : ℕ), 2 ≤ r →
        ((Fin (d + 1) × Fin (r - 1)) → (Fin d → ℝ)) → (Fin d → ℝ) →
        ((Fin (d + 1) × Fin (r - 1)) → Fin r) →
        Matrix (Option (Fin (d + 1) × Fin (r - 1))) (Option (Fin (d + 1) × Fin (r - 1))) ℝ) :=
    fun d r hr B x f row col =>
      match row with
      | none => 1
      | some p =>
        match col with
        | none => homog d x p.1 * vVec r ⟨r - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ p.2
        | some i => homog d (B i) p.1 * vVec r (f i) p.2
  let assemble :
      (∀ (d r : ℕ), 2 ≤ r →
        ((Fin (d + 1) × Fin (r - 1)) → (Fin d → ℝ)) → (Fin d → ℝ) →
        (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ))) :=
    fun d r hr B x idx =>
      if h : idx.1 < (r - 1) * (d + 1) then
        B (⟨idx.1 / (r - 1), Nat.div_lt_of_lt_mul h⟩,
           ⟨idx.1 % (r - 1), Nat.mod_lt _ (Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two hr))⟩)
      else x
  let sgn : (ℝ → ℝ) := fun t => if 0 < t then 1 else if t < 0 then -1 else 0
  let IsCalib :
      (∀ (d r : ℕ), 2 ≤ r →
        ((Fin (d + 1) × Fin (r - 1)) → (Fin d → ℝ)) → (Fin d → ℝ) → Prop) :=
    fun d r hr B x0 =>
      ∀ (f : (Fin (d + 1) × Fin (r - 1)) → Fin r)
        (t : Option (Fin (d + 1) × Fin (r - 1)) → ℝ),
        (∀ a, 0 ≤ t a) →
        Matrix.mulVec (augMat d r hr B x0 f) t = Pi.single none 1 →
        Matrix.det (augMat d r hr B x0 f) ≠ 0 ∧ ∀ a, 0 < t a
  exact
    (∀ (d r : ℕ) (hr : 2 ≤ r) (u : ((Fin (d + 1) × Fin (r - 1)) → Fin (r - 1)) → ℝ),
      ∃! W : ((Fin (d + 1) × Fin (r - 1)) → Fin r) → ℝ,
        (∀ g : (Fin (d + 1) × Fin (r - 1)) → Fin (r - 1),
          W (fun i => ⟨(g i).1, Nat.lt_trans (g i).2 (Nat.sub_lt (by omega) Nat.one_pos)⟩) = u g) ∧
        (∀ (f : (Fin (d + 1) × Fin (r - 1)) → Fin r) (i : Fin (d + 1) × Fin (r - 1)),
          ∑ c : Fin r, W (Function.update f i c) = 0)) ∧
    (∀ (d r : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r)
        (B : (Fin (d + 1) × Fin (r - 1)) → (Fin d → ℝ)) (x0 : Fin d → ℝ)
        (W : ((Fin (d + 1) × Fin (r - 1)) → Fin r) → ℝ) (b : ℝ),
      IsCalib d r hr B x0 →
      0 < b →
      (∀ (f : (Fin (d + 1) × Fin (r - 1)) → Fin r) (i : Fin (d + 1) × Fin (r - 1)),
        ∑ c : Fin r, W (Function.update f i c) = 0) →
      (∀ f : (Fin (d + 1) × Fin (r - 1)) → Fin r,
        (∃ y : Fin d → ℝ, ∀ c : Fin (r - 1),
          y ∈ convexHull ℝ (B '' {i | (f i).1 = c.1})) →
        |W f| ≤ b) →
      ∀ x : Fin d → ℝ,
        |∑ f : (Fin (d + 1) × Fin (r - 1)) → Fin r,
          if ∃ t : Option (Fin (d + 1) × Fin (r - 1)) → ℝ,
              (∀ a, 0 ≤ t a) ∧ Matrix.mulVec (augMat d r hr B x0 f) t = Pi.single none 1
          then sgn (Matrix.det (augMat d r hr B x0 f)) * W f
          else 0| ≤
        ((r - 1).factorial : ℝ) * b * (TverbergCount d r (assemble d r hr B x) : ℝ)) ∧
    (∀ (d r : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r),
      Dense {p : ((Fin (d + 1) × Fin (r - 1)) → (Fin d → ℝ)) × (Fin d → ℝ) |
        IsCalib d r hr p.1 p.2})) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro d r hr u
    cases r with
    | zero => omega
    | succ k => exact SignedTV.extension u
  · intro d r hd hr
    cases r with
    | zero => omega
    | succ k => exact SignedTV.explicit_bound (d := d) (k := k) (by omega)
  · intro d r hd hr
    cases r with
    | zero => omega
    | succ k => exact SignedTV.explicit_dense d k hr
