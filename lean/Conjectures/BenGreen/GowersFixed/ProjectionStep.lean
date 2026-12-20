import Conjectures.BenGreen.GowersFixed.Display

-- SPDX-License-Identifier: Apache-2.0

/-! The number of relations on one support after enlarging an ideal. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {S T U : SystemEq ι K V}

def rowsMap (U : SystemEq ι K V) : (U → K) →ₗ[K] Form ι K V :=
  synth fun a : U => a.val.2

def relSpace (S : SystemEq ι K V) (I : Finset ι) (U : SystemEq ι K V) :
    Submodule K (U → K) := LinearMap.ker ((ideal S I).mkQ.comp (rowsMap U))

def nullity (S : SystemEq ι K V) (I : Finset ι) (U : SystemEq ι K V) : ℕ :=
  finrank K (relSpace S I U)

lemma rel_iff {x : U → K} : x ∈ relSpace S I U ↔ Belongs S I (rowsMap U x) :=
  Submodule.Quotient.mk_eq_zero _

lemma rel_mono (h : S ⊆ T) : relSpace S I U ≤ relSpace T I U :=
  fun _ hx => rel_iff.mpr ((rel_iff.mp hx).extend h)

lemma nullity_mono (h : S ⊆ T) : nullity S I U ≤ nullity T I U :=
  Submodule.finrank_mono (rel_mono h)

lemma nullity_le : nullity S I U ≤ U.card := by
  have hh := (relSpace S I U).finrank_le
  rw [finrank_pi,Fintype.card_coe] at hh
  exact hh

lemma rows_slots (hv : Valid s U) (h : Block U I) (x : U → K) :
    Slots K I (rowsMap U x) := by
  refine Slots.sum fun a _ => ?_
  rw [← h _ a.property]
  exact (hv _ a.property).2.2.post (x a • LinearMap.id)

lemma basis_rows {X : Type} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    (Z : X →ₗ[K] Form ι K V) (hi : I.Nonempty) (hZ : ∀ x, Slots K I (Z x)) :
    ∃ D, Valid I D ∧ Block D I ∧ D.card ≤ finrank K X ∧ ∀ x, Belongs D I (Z x) := by
  let B := finBasis K X
  let D : SystemEq ι K V := univ.image fun x => (I,Z (B x))
  refine ⟨D,?_,?_,?_,fun x => ?_⟩
  · intro e he
    obtain ⟨a,_,rfl⟩ := mem_image.mp he
    exact ⟨hi,Subset.rfl,hZ _⟩
  · intro e he
    obtain ⟨a,_,rfl⟩ := mem_image.mp he
    rfl
  · exact card_image_le.trans_eq (by rw [card_univ,Fintype.card_fin])
  have he := congrArg Z (B.sum_repr x)
  simp only [map_sum,map_smul] at he
  rw [← he]
  exact .sum fun a _ => (belong_mem (e := (I,Z (B a)))
    (mem_image.mpr ⟨a,mem_univ _,rfl⟩)).scale _

lemma extra_relations (hv : Valid s U) (h : Block U I) (hi : I.Nonempty)
    (hst : S ⊆ T) :
    ∃ D, Valid I D ∧ Block D I ∧ nullity S I U + D.card ≤ nullity T I U ∧
      ∀ x ∈ relSpace T I U, Belongs (S ∪ D) I (rowsMap U x) := by
  let A := relSpace S I U
  let B := relSpace T I U
  have hk : A ≤ B := rel_mono hst
  let W := (Submodule.inclusion hk).range
  obtain ⟨F,hF⟩ := W.exists_isCompl
  let Z := (rowsMap U).comp (B.subtype.comp F.subtype)
  obtain ⟨D,hd,hb,hc,hz⟩ := basis_rows (K := K) (V := V) (X := ↥F) Z hi (fun x => rows_slots hv h x.val.val)
  refine ⟨D,hd,hb,?_,fun x hx => ?_⟩
  · have hh := Submodule.finrank_add_eq_of_isCompl hF
    rw [show finrank K W = finrank K A from
      LinearMap.finrank_range_of_inj (Submodule.inclusion_injective hk)] at hh
    exact (Nat.add_le_add_left hc _).trans_eq hh
  have ht : (⟨x,hx⟩ : B) ∈ W ⊔ F := by rw [hF.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨_,⟨a,rfl⟩,b,hb,heq⟩ := Submodule.mem_sup.mp ht
  have heq' : a.val + b.val = x := congrArg Subtype.val heq
  rw [← heq',map_add]
  exact ((rel_iff.mp a.property).extend subset_union_left).add
    ((hz ⟨b,hb⟩).extend subset_union_right)

end BGFixed.Tensor

end

/-! Projecting on one support and retaining the complementary rows. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {S T U : SystemEq ι K V} {P Q : Coeff ι K V}

lemma one_projection (hv : Valid s U) (h : Block U I) (hi : I.Nonempty)
    (hst : S ⊆ T) :
    ∃ (D : SystemEq ι K V) (L : Form ι K V →ₗ[K] (U → K)),
      Valid I D ∧ Block D I ∧ nullity S I U + D.card ≤ nullity T I U ∧
      (∀ f, Belongs T I f → L f = 0) ∧
      ∀ a ∈ U, Belongs (S ∪ D) I (a.2 - rowsMap U (L a.2)) := by
  obtain ⟨D,hd,hb,hc,hr⟩ := extra_relations hv h hi hst
  let Q := (ideal T I).mkQ
  let R := Q.comp (rowsMap U)
  obtain ⟨B,hB⟩ := Line.section_exists R
  refine ⟨D,B.comp Q,hd,hb,hc,?_,fun a ha => ?_⟩
  · intro f hf
    have hx : Q f = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hf
    rw [LinearMap.comp_apply,hx,map_zero]
  let e : U → K := Pi.single (⟨a,ha⟩ : U) 1
  have he : rowsMap U e = a.2 := (synth_single (fun d : U => d.val.2)
    (⟨a,ha⟩ : U) (1 : K)).trans (one_smul _ _)
  have hx : e - B (Q a.2) ∈ relSpace T I U := by
    change R (e - B (Q a.2)) = 0
    have hr' : R e = Q a.2 := congrArg Q he
    rw [map_sub,hB _ ⟨e,hr'⟩,hr',sub_self]
  have hc' := hr _ hx
  rw [map_sub,he] at hc'
  exact hc'

def contract (U : SystemEq ι K V) (P : Coeff ι K V) (φ : Form ι K V →ₗ[K] K) : Form ι K V :=
  ∑ a ∈ U, φ a.2 • P a

omit [DecidableEq ι] [AddCommGroup V] [Module K V] in
lemma transpose_rows (U : SystemEq ι K V) (P : Coeff ι K V)
    (L : Form ι K V →ₗ[K] (U → K)) :
    ∑ a ∈ U, rowsMap U (L a.2) * P a =
      ∑ b : U, b.val.2 * contract U P ((LinearMap.proj b).comp L) := by
  simp only [rowsMap,synth_apply,sum_mul,smul_mul_assoc,contract,mul_sum,
    mul_smul_comm,LinearMap.comp_apply,LinearMap.proj_apply]
  rw [sum_comm]

lemma projected (hv : Valid s U) (h : Block U I) (hP : Good U s P)
    (L : Form ι K V →ₗ[K] (U → K))
    (hres : ∀ a ∈ U, Belongs S I (a.2 - rowsMap U (L a.2)))
    (hc : ∀ b : U, Belongs T (s \ I) (contract U P ((LinearMap.proj b).comp L))) :
    Belongs (S ∪ T) s (comb U P) := by
  let f := ∑ a ∈ U, rowsMap U (L a.2) * P a
  have hf : Belongs T s f := by
    unfold f
    rw [transpose_rows]
    refine Belongs.sum fun b _ => belong_other (hv _ b.property).2.1
      (hv _ b.property).2.2 ?_
    rw [h _ b.property]
    exact hc b
  have hg : Belongs S s (comb U P-f) := by
    unfold comb f
    rw [← sum_sub_distrib]
    refine .sum fun a ha => ?_
    rw [← sub_mul]
    exact belong_times (hres a ha) ((h a ha).symm.subset.trans (hv a ha).2.1)
      (hP.on h _ ha)
  simpa only [sub_add_cancel] using (hg.extend (subset_union_left (s₂ := T))).add
    (hf.extend subset_union_right)

end BGFixed.Tensor

end

/-! Linear coefficients of displayed generators under a functional killing the old ideal. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {S T U : SystemEq ι K V} {P Q : Coeff ι K V}
  {φ : Form ι K V →ₗ[K] K}

def liftWeights (D : SystemEq ι K V) (φ : Form ι K V →ₗ[K] K) : D → K :=
  fun d => φ d.val.2

lemma display_weights (hd : Block D I) (h : Display B D I f P)
    (hφ : ∀ f, Belongs B I f → φ f = 0) :
    weigh D P (liftWeights D φ) = φ f • (1 : Form ι K V) := by
  have hx := hφ _ h.rem
  rw [map_sub,sub_eq_zero] at hx
  have hh := h.good.weigh hd (liftWeights D φ)
  rw [sdiff_self] at hh
  rw [slot_const hh,hx,comb,map_sum]
  congr 1
  rw [weigh_apply,Finset.sum_apply]
  conv => rhs; rw [← sum_attach D]
  change (∑ d ∈ D.attach, (liftWeights D φ d • P d.val) 0) =
    ∑ d ∈ D.attach, φ (d.val.2*P d.val)
  refine sum_congr rfl fun d _ => ?_
  rw [leading_term h.good d.property (hd _ d.property),map_smul,Pi.smul_apply,smul_eq_mul,
    smul_eq_mul,mul_comm]
  rfl

lemma contract_display (hi : I ⊆ s) (hd : Block D I) (hu : Block U I)
    (hp : Good U s P) (hc : Covers (B ∪ D) U) :
    ∃ Q, Display B D s (comb U P) Q ∧
      ∀ φ : Form ι K V →ₗ[K] K, (∀ f, Belongs B I f → φ f = 0) →
        contract U P φ = weigh D Q (liftWeights D φ) := by
  have hd' (a) (ha : a ∈ U) : ∃ Z, Display B D I a.2 Z := by
    have hh := hc a ha
    rw [hu a ha] at hh
    obtain ⟨Z,hz,_⟩ := display hh hd
    exact ⟨Z,hz⟩
  choose! Z hz using hd'
  let R : Eqn ι K V → Coeff ι K V := fun a d => Z a d * P a
  refine ⟨∑ a ∈ U, R a,Display.sum ?_,fun φ hφ => ?_⟩
  · exact fun a ha => (hz a ha).times hi (hp.on hu a ha)
      (fun d he => .inl (hd _ he).subset)
  rw [weigh_sum,contract]
  refine sum_congr rfl fun a ha => ?_
  unfold R
  rw [weigh_mul,display_weights hd (hz _ ha) hφ,smul_mul_assoc,one_mul]

lemma Display.pair (h : Display B D s f P) (h' : Display B D s g Q) :
    Display B D s (f+g) (P+Q) := by
  refine ⟨h.good.add h'.good,?_⟩
  rw [comb_add,add_sub_add_comm]
  exact h.rem.add h'.rem

omit [DecidableEq ι] [AddCommGroup V] [Module K V] in
lemma weigh_pair (P Q : Coeff ι K V) (x : D → K) :
    weigh D (P+Q) x = weigh D P x + weigh D Q x := by
  simp only [weigh_apply,Pi.add_apply,smul_add,sum_add_distrib]

lemma triangle_contract {R : Coeff ι K V} {W : SystemEq ι K V}
    (hi : I ⊆ s) (hd : Block D I) (hu : Block U I) (ht : Block T I) (hw : Block W I)
    (hP : Good U s P) (hQ : Good T s Q) (hR : Good W s R)
    (hU : Covers (B ∪ D) U) (hT : Covers (B ∪ D) T) (hW : Covers (B ∪ D) W)
    (h : Tested s B D) (hx : Belongs B s (comb U P + comb T Q - comb W R))
    (hφ : ∀ f, Belongs B I f → φ f = 0) :
    Belongs B (s \ I) (contract U P φ + contract T Q φ - contract W R φ) := by
  obtain ⟨X,hX,heX⟩ := contract_display hi hd hu hP hU
  obtain ⟨Y,hY,heY⟩ := contract_display hi hd ht hQ hT
  obtain ⟨Z,hZ,heZ⟩ := contract_display hi hd hw hR hW
  rw [heX φ hφ,heY φ hφ,heZ φ hφ,← weigh_pair]
  exact (hX.pair hY).compare hZ h hx hd _

end BGFixed.Tensor

end

/-! A triangle of three presentations with one support displayed. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {S T U W : SystemEq ι K V} {P Q R : Coeff ι K V} {φ : Form ι K V →ₗ[K] K}

lemma contract_mates (ha : Block A I) (φ : Form ι K V →ₗ[K] K) (Q : Coeff ι K V) :
    Belongs (mates A s Q) (s \ I) (contract A Q φ) := by
  refine .sum fun a he => ?_
  rw [← ha _ he]
  exact (belong_mem (e := (s \ a.1,Q a)) (mate_mem he)).scale _

lemma contract_zero (hw : Block W I) (h : W ⊆ T)
    (hφ : ∀ f, Belongs T I f → φ f = 0) : contract W R φ = 0 := by
  refine sum_eq_zero fun a ha => ?_
  rw [hφ _ (by rw [← hw a ha]; exact belong_mem (h ha)),zero_smul]

lemma project_triangle (hv : Valid s G) (hf : Free s G) (hd : Block D I) (hD : D ⊆ G)
    (hi : I ⊂ s) (hi' : I.Nonempty) (hvU : Valid s U)
    (hu : Block U I) (ha : Block A I) (hw : Block W I)
    (hP : Good U s P) (hQ : Good A s Q) (hR : Good W s R)
    (hU : Covers G U) (hA : Covers G A) (hW : Covers G W)
    (hx : Belongs (G \ D) s (comb U P + comb A Q - comb W R))
    (hst : S ⊆ T) (ht : core (G \ D) I ⊆ T) (hw' : W ⊆ T) :
    ∃ F, Proper s F ∧ nullity S I U + F.card ≤ nullity T I U ∧
      Belongs ((S ∪ F) ∪ (core G (s \ I) ∪ mates A s Q)) s (comb U P) := by
  obtain ⟨F,hL,hvF,_,hc,hkill,hres⟩ := one_projection hvU hu hi' hst
  refine ⟨F,proper_up hvF hi,hc,projected hvU hu hP hL hres ?_⟩
  intro a
  let φ := (LinearMap.proj a).comp hL
  have hz : ∀ f, Belongs T I f → φ f = 0 := by
    intro f h
    change hL f a = 0
    rw [hkill _ h]; rfl
  have he : G \ D ∪ D = G := sdiff_union_of_subset hD
  have hh := (show Free s (G \ D ∪ D) by rwa [he]).test sdiff_disjoint
    (hv.mono Subset.rfl hD) hd
  have hn := triangle_contract (φ := φ) hi.1 hd hu ha hw hP hQ hR
    (by rwa [he]) (by rwa [he]) (by rwa [he]) hh hx
    (fun f h => hz f ((belong_core h).extend ht))
  rw [contract_zero hw hw' hz,sub_zero] at hn
  have hm := belong_core (hn.extend sdiff_subset)
  have hh' := belong_sub (hm.extend (subset_union_left (s₂ := mates A s Q)))
    ((contract_mates ha φ Q).extend subset_union_right)
  rw [add_sub_cancel_right] at hh'
  exact hh'

end BGFixed.Tensor

end

/-! Training score using a bounded number of additional strict lower rows. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {S T U W : SystemEq ι K V}

lemma score_exists (S : SystemEq ι K V) (I : Finset ι) (U : SystemEq ι K V) (r : ℕ) :
    ∃ n, (∃ F, Proper I F ∧ F.card ≤ r ∧ n = nullity (S ∪ F) I U) ∧
      ∀ F, Proper I F → F.card ≤ r → nullity (S ∪ F) I U ≤ n := by
  let P (F : SystemEq ι K V) := Proper I F ∧ F.card ≤ r
  obtain ⟨F,⟨hp,hc⟩,hm⟩ := minimize (P := P) ⟨∅,proper_empty,by simp⟩
    (fun F => U.card - nullity (S ∪ F) I U)
  refine ⟨_,⟨F,hp,hc,rfl⟩,fun G hg hg' => ?_⟩
  have := hm G ⟨hg,hg'⟩
  have := nullity_le (S := S ∪ F) (I := I) (U := U)
  have := nullity_le (S := S ∪ G) (I := I) (U := U)
  omega

def score (S : SystemEq ι K V) (I : Finset ι) (U : SystemEq ι K V) (r : ℕ) : ℕ :=
  (score_exists S I U r).choose

lemma optimum (S : SystemEq ι K V) (I : Finset ι) (U : SystemEq ι K V) (r : ℕ) :
    ∃ F, Proper I F ∧ F.card ≤ r ∧ score S I U r = nullity (S ∪ F) I U :=
  (score_exists S I U r).choose_spec.1

lemma le_score (S : SystemEq ι K V) (U : SystemEq ι K V) (hp : Proper I F)
    (hc : F.card ≤ r) : nullity (S ∪ F) I U ≤ score S I U r :=
  (score_exists S I U r).choose_spec.2 _ hp hc

lemma score_mono (h : S ⊆ T) (hc : m ≤ n) : score S I U m ≤ score T I U n := by
  obtain ⟨F,hp,hf,he⟩ := optimum S I U m
  rw [he]
  exact (nullity_mono (union_subset_union h Subset.rfl)).trans (le_score T U hp (hf.trans hc))

lemma score_le : score S I U r ≤ U.card := by
  obtain ⟨F,_,_,he⟩ := optimum S I U r
  rw [he]
  exact nullity_le

def jump (S : SystemEq ι K V) (I : Finset ι) (U W : SystemEq ι K V) (r k : ℕ) :=
  score (S ∪ W) I U (r+k) - score S I U r

lemma score_step (S : SystemEq ι K V) (I : Finset ι) (U W : SystemEq ι K V)
    (r k : ℕ) :
    score S I U r + jump S I U W r k = score (S ∪ W) I U (r+k) :=
  Nat.add_sub_of_le (score_mono subset_union_left (Nat.le_add_right ..))

lemma score_project (hv : Valid s G) (hf : Free s G) (hd : Block D I) (hD : D ⊆ G)
    (hi : I ⊂ s) (hi' : I.Nonempty) (hvU : Valid s U)
    (hu : Block U I) (ha : Block A I) (hw : Block W I)
    {P Q R : Coeff ι K V} (hP : Good U s P) (hQ : Good A s Q) (hR : Good W s R)
    (hU : Covers G U) (hA : Covers G A) (hW : Covers G W)
    (hx : Belongs (G \ D) s (comb U P + comb A Q - comb W R))
    (ht : core (G \ D) I ⊆ S ∪ T) (hp : Proper I T) (hc : T.card ≤ k) (r : ℕ) :
    ∃ F R', Proper I F ∧ F.card ≤ r ∧ Proper s R' ∧ R'.card ≤ jump S I U W r k ∧
      Belongs (((S ∪ F) ∪ R') ∪ (core G (s \ I) ∪ mates A s Q)) s (comb U P) := by
  obtain ⟨F,hF,hcF,he⟩ := optimum S I U r
  let B := (S ∪ W) ∪ (F ∪ T)
  have hsub : S ∪ F ⊆ B := union_subset_union subset_union_left subset_union_left
  have hB : S ∪ T ⊆ B := union_subset_union subset_union_left subset_union_right
  obtain ⟨R',hr',hr,hb⟩ := project_triangle hv hf hd hD hi hi' hvU hu ha hw hP hQ hR
    hU hA hW hx hsub (ht.trans hB) (subset_union_right.trans subset_union_left)
  refine ⟨F,R',hF,hcF,hr',?_,hb⟩
  have hle := hr.trans (le_score _ _ (proper_union hF hp)
    ((card_union_le ..).trans (Nat.add_le_add hcF hc)))
  rw [← score_step,he] at hle
  exact Nat.le_of_add_le_add_left hle

end BGFixed.Tensor

end

/-! Normal additions cost total weight, exceptional additions also cost outside weight. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {L : Finset ι → Prop} {M b w q : ℕ}

def later (L : Finset ι → Prop) (I : Finset ι) (J : Finset ι) := L J ∧ ¬ I ⊆ J

structure Next (s : Finset ι) (L : Finset ι → Prop) (I : Finset ι) : Prop where
  strict : I ⊂ s
  pos : I.Nonempty
  down : Down L
  mem : L I
  top : ∀ J, J ⊂ s → L J → I ⊆ J → J = I

omit [DecidableEq ι] in
lemma Next.tail (h : Next s L I) : Down (later L I) :=
  fun _ _ ha hb => ⟨h.down ha.1 hb,fun hc => ha.2 (hc.trans hb)⟩

omit [DecidableEq ι] in
lemma Next.before (h : Next s L I) (hj : J ⊂ I) : later L I J :=
  ⟨h.down h.mem hj.1,hj.2⟩

omit [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V] in
lemma Within.all_before (h : Within (later L I) E) : Within L E := fun _ he => (h _ he).1

omit [Field K] [AddCommGroup V] [Module K V] [DecidableEq ι] in
lemma outside_none (hL : Within L E) : outside L E = ∅ :=
  eq_empty_of_forall_notMem fun _ he => (mem_outside.mp he).2 (hL _ (outside_sub he))

def freshCap (s : Finset ι) (b : ℕ) := 24*b^s.card

lemma tracked_counts [Fintype K] {P : Coeff ι K V}
    (h : Tracked s E ((E ∪ F) ∪ D) P L b A G)
    (hb : 0 < b) (hq : 1 ≤ q) (he : Proper s E) (hs : Strong E (need s b q))
    (hF : Proper s F) (hL : Within L F) (hD : Proper s D)
    (hfc : F.card ≤ 6*r) (hdc : D.card ≤ 2*w) (hw : w ≤ r) :
    (G \ A).card ≤ freshCap s b*r ∧
      q*(outside L (G \ A)).card ≤ 2*b^s.card*(q*w+8*r) := by
  have htot : price b G ≤ price b E + b^s.card*(8*r+(E \ A).card) := by
    have hh := (price_valid hb (hF.1.union hD.1)).trans (Nat.mul_le_mul_left _
      ((card_union_le ..).trans (show F.card+D.card ≤ 8*r by omega)))
    rw [mul_add,← add_assoc]
    refine h.all.trans (Nat.add_le_add_right ?_ _)
    rw [union_assoc]
    exact (price_union ..).trans (Nat.add_le_add_left hh _)
  have hout : price b (outside L G) ≤
      price b (outside L E) + b^s.card*(2*w+(E \ A).card) := by
    rw [mul_add,← add_assoc]
    refine h.exc.trans (Nat.add_le_add_right ?_ _)
    rw [outside_union,outside_union,outside_none hL,union_empty]
    exact (price_union ..).trans (Nat.add_le_add_left
      ((price_out_valid hb L hD.1).trans (Nat.mul_le_mul_left _ hdc)) _)
  obtain ⟨hz,hn⟩ := h.retain.waste hb he.1 h.proper.1 hs hq htot
  refine ⟨hn.trans_eq (by unfold freshCap; ring),?_⟩
  have hh := h.retain.exception hb he.1 hout
  calc _ ≤ q * (b^s.card * (2*w+2*(E \ A).card)) := Nat.mul_le_mul_left _ hh
       _ = 2*b^s.card*(q*w+q*(E \ A).card) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_left hz _)

lemma drop_pair (hd : Block D I) (hi : I.Nonempty) (ht : t ⊆ s) (hf : Slots K t f)
    (hg : Slots K (s \ t) g) (hc : Belongs G t f) (hc' : Belongs G (s \ t) g) :
    Belongs (G \ D) s (f*g) := by
  by_cases hn : I ⊆ t
  · obtain ⟨j,hj⟩ := hi
    exact belong_other ht hf (omit_block hd (fun h => (mem_sdiff.mp (h hj)).2 (hn hj)) hc')
  exact belong_times (omit_block hd hn hc) ht hg

lemma drop_pairs {P : Coeff ι K V} (h : Block D I) (hi : I.Nonempty)
    (hv : Valid s F) (hP : Good F s P) (hc : Covers G F)
    (hr : ∀ e ∈ F, e ∉ G \ D → Belongs G (s \ e.1) (P e)) :
    Belongs (G \ D) s (comb F P) := by
  refine Belongs.sum fun a ha => ?_
  by_cases hh : a ∈ G \ D
  · exact .prod hh (hv _ ha).2.1 (hP _ ha)
  exact drop_pair h hi (hv _ ha).2.1 (hv _ ha).2.2 (hP _ ha) (hc _ ha) (hr a ha hh)

end BGFixed.Tensor

end

/-! Clearing the error and old products before projecting a triangle. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {L : Finset ι → Prop} {M b w q : ℕ} {S T : SystemEq ι K V}

structure Cleared (s I : Finset ι) (L : Finset ι → Prop) (E S : SystemEq ι K V)
    (f : Form ι K V) (q b r w : ℕ) (A G : SystemEq ι K V) : Prop where
  proper : Proper s G
  free : Free s G
  old : A ⊆ E
  gen : Covers G S
  extra : (G \ A).card ≤ freshCap s b*r
  exc : q*(outside L (G \ A)).card ≤ 2*b^s.card*(q*w+8*r)
  rem : Belongs (G \ level (G \ A) I) s f

lemma drop_tracked {P : Coeff ι K V} (h : Tracked s E F P L b A G)
    (hi : I.Nonempty) (hv : Valid s E) (hP : Good E s P) :
    Belongs (G \ level (G \ A) I) s (comb E P) := by
  refine drop_pairs (block_level _ _) hi hv hP h.retain.covers fun e he hn =>
    h.both e (mem_sdiff.mpr ⟨he,fun ha => hn ?_⟩)
  exact mem_sdiff.mpr ⟨h.retain.now ha,fun h => (mem_sdiff.mp (level_sub h)).2 ha⟩

lemma drop_later (h : Block D I) (ht : Within (later L I) T) (hc : Covers G T) :
    Covers (G \ D) T := fun _ he => omit_block h (ht _ he).2 (hc _ he)

lemma clear [Fintype K] (hn : Next s L I) (hr : Ready s K V M b)
    (hf : FreeAt s K V M) (hq : 1 ≤ q)
    (he : Proper s E) (hs : Strong E (need s b q))
    (hp : Proper s S) (hl : Within L S) (hc : S.card ≤ 6*r)
    (ht : T ⊆ S) (hT : Within (later L I) T)
    (hw : w ≤ r) (hx : Short (E ∪ T) s f w) :
    ∃ A G, Cleared s I L E S f q b r w A G := by
  obtain ⟨g,hg,hen⟩ := hx.split
  obtain ⟨X,hX,hcx,hx⟩ := hen.out
  obtain ⟨Q,hQ,rfl⟩ := expand hx
  obtain ⟨u,v,hu,hv,heq⟩ := belong_split hg
  obtain ⟨P,hP,rfl⟩ := expand hu
  let R := X ∪ mates X s Q
  have hR : Proper s R := proper_union hX (mates_proper hX hQ)
  have hcr : R.card ≤ 2*w := (card_union_le ..).trans
    ((Nat.add_le_add hcx (mates_size.trans hcx)).trans_eq (two_mul w).symm)
  have hfull := proper_union (proper_union he hp) hR
  obtain ⟨A,G,h,hfree⟩ := tracked_end hr hn.down hfull
    (subset_union_left.trans subset_union_left) hP
  obtain ⟨h₁,h₂⟩ := tracked_counts h hr.1 hq he hs hp hl hR hc hcr hw
  have hgs := h.covers.mono Subset.rfl (show S ⊆ (E ∪ S) ∪ R from
    subset_union_right.trans subset_union_left)
  refine ⟨A,G,h.proper,hf _ h.proper within_all hfree,h.retain.old,hgs,h₁,h₂,?_⟩
  have ho := drop_tracked h hn.pos he.1 hP
  have ht' := (drop_later (block_level (G \ A) I) hT (hgs.mono Subset.rfl ht)).apply hv
  have hr' := h.covers.mono Subset.rfl (show R ⊆ (E ∪ S) ∪ R from subset_union_right)
  have hg' := drop_pairs (block_level (G \ A) I) hn.pos hX.1 hQ
    (hr'.mono Subset.rfl subset_union_left) (fun e hem _ =>
      hr' (s \ e.1,Q e) (mem_union_right _ (mate_mem hem)))
  rw [sub_eq_iff_eq_add.mp heq]
  exact (ho.add ht').add hg'

end BGFixed.Tensor

end

/-! Accounting for complementary generators after a projection. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {L : Finset ι → Prop} {w q b : ℕ} {S T U W Z : SystemEq ι K V}
  {P Q R : Coeff ι K V}

def pending (L : Finset ι → Prop) (N : SystemEq ι K V) := N.filter fun a => L a.1

section
omit [Field K] [AddCommGroup V] [Module K V]
omit [DecidableEq ι] in
lemma pending_sub : pending L G ⊆ G := filter_subset _ _

omit [DecidableEq ι] in
lemma pending_within : Within L (pending L G) := fun _ he => (mem_filter.mp he).2

lemma old_or_low (ha : A ⊆ E) :
    core (G \ level (G \ A) I) I ⊆ (E ∪ Z) ∪ low (G \ A) I := by
  intro e he
  obtain ⟨he,hi⟩ := mem_core.mp he
  obtain ⟨he,hn⟩ := mem_sdiff.mp he
  by_cases hx : e ∈ A
  · exact mem_union_left _ (mem_union_left _ (ha hx))
  have hh := mem_sdiff.mpr ⟨he,hx⟩
  exact mem_union_right _ (mem_low.mpr ⟨hh,Finset.ssubset_iff_subset_ne.mpr
    ⟨hi,fun heq => hn (mem_level.mpr ⟨hh,heq⟩)⟩⟩)

lemma old_or_later (ha : A ⊆ E) (hi : I.Nonempty) :
    core G (s \ I) ⊆ E ∪ pending (later L I) (G \ A) ∪ outside L (G \ A) := by
  intro e he
  obtain ⟨he,ht⟩ := mem_core.mp he
  by_cases hx : e ∈ A
  · exact mem_union_left _ (mem_union_left _ (ha hx))
  have hh := mem_sdiff.mpr ⟨he,hx⟩
  by_cases hl : L e.1
  · obtain ⟨i,hj⟩ := hi
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
      ⟨hh,hl,fun hx => (mem_sdiff.mp (ht (hx hj))).2 hj⟩))
  exact mem_union_right _ (mem_outside.mpr ⟨hh,hl⟩)

lemma collect_later {N X Y : SystemEq ι K V} (h : B ⊆ E ∪ N ∪ X) :
    (((E ∪ Z) ∪ F) ∪ D) ∪ (B ∪ Y) ⊆ ((E ∪ Z ∪ Y) ∪ (F ∪ N)) ∪ (D ∪ X) := by
  intro a ha
  have hx : a ∈ B → a ∈ E ∪ N ∪ X := fun hb => h hb
  simp only [mem_union] at ha hx ⊢
  tauto
end

lemma Cleared.roll (h : Cleared s I L E S (comb U P + comb T Q - comb W R) q b r w A G)
    (hn : Next s L I) (hU : U ⊆ S) (hT : T ⊆ S) (hW : W ⊆ S) (hvU : Valid s U)
    (hu : Block U I) (ht : Block T I) (hw : Block W I)
    (hP : Good U s P) (hQ : Good T s Q) (hR : Good W s R)
    (Z : SystemEq ι K V) (k : ℕ) :
    ∃ F, Proper s F ∧ Within (later L I) F ∧ F.card ≤ k + freshCap s b*r ∧
      Short (E ∪ Z ∪ mates T s Q ∪ F) s (comb U P)
        (jump (E ∪ Z) I U W k (freshCap s b*r) + (outside L (G \ A)).card) := by
  let D := level (G \ A) I
  let N := pending (later L I) (G \ A)
  have hN : N ⊆ G \ A := pending_sub
  have hd : D ⊆ G := level_sub.trans sdiff_subset
  have hp := low_proper (h.proper.1.mono Subset.rfl (sdiff_subset (t := A))) I
  obtain ⟨F,X,hf,hc,hX,hcx,hb⟩ := score_project h.proper.1 h.free (block_level _ I) hd
    hn.strict hn.pos hvU hu ht hw hP hQ hR (h.gen.mono Subset.rfl hU)
    (h.gen.mono Subset.rfl hT) (h.gen.mono Subset.rfl hW) h.rem
    (old_or_low (Z := Z) h.old) hp ((card_le_card low_sub).trans h.extra) k
  have hl : Within (later L I) F := fun _ he => hn.before (proper_lt hf he)
  refine ⟨F ∪ N,proper_union (proper_up hf.1 hn.strict)
    (proper_sub h.proper (hN.trans sdiff_subset)),hl.union pending_within,
    (card_union_le ..).trans (Nat.add_le_add hc ((card_le_card hN).trans h.extra)),
    X ∪ outside L (G \ A),proper_union hX
      (proper_sub h.proper (outside_sub.trans sdiff_subset)),
    (card_union_le ..).trans (Nat.add_le_add_right hcx _),
    hb.extend (collect_later (old_or_later h.old hn.pos))⟩

end BGFixed.Tensor

end

/-! Minimum error at a prescribed cap for the unprocessed supports. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {L : Finset ι → Prop} {w : ℕ}

def Possible (E : SystemEq ι K V) (s : Finset ι) (L : Finset ι → Prop) (r : ℕ)
    (f : Form ι K V) (w : ℕ) :=
  ∃ F, Proper s F ∧ Within L F ∧ F.card ≤ r ∧ Short (E ∪ F) s f w

def err (E : SystemEq ι K V) (s : Finset ι) (L : Finset ι → Prop) (r : ℕ)
    (f : Form ι K V) := sInf {w | Possible E s L r f w}

def debt (E : SystemEq ι K V) (s : Finset ι) (f : Form ι K V) :=
  sInf {w | Short E s f w}

def Affordable (E : SystemEq ι K V) (s : Finset ι) (f : Form ι K V) := ∃ w, Short E s f w

lemma Short.debt_le (h : Short E s f w) : debt E s f ≤ w :=
  Nat.sInf_le (s := {w | Short E s f w}) h

lemma Possible.err_le (h : Possible E s L r f w) : err E s L r f ≤ w :=
  Nat.sInf_le (s := {w | Possible E s L r f w}) h

lemma Affordable.pay (h : Affordable E s f) : Short E s f (debt E s f) :=
  Nat.sInf_mem (s := {w | Short E s f w}) h

lemma Affordable.cover (h : Affordable E s f) (hc : Covers F E) : Affordable F s f :=
  ⟨_,h.pay.cover hc⟩

lemma Affordable.best (h : Affordable E s f) (L : Finset ι → Prop) (r : ℕ) :
    Possible E s L r f (err E s L r f) :=
  Nat.sInf_mem (s := {w | Possible E s L r f w}) ⟨_,∅,proper_empty,by simp [Within],by simp,
    h.pay.extend subset_union_left⟩

lemma Affordable.err_mono (h : Affordable E s f) (hc : Covers F E) :
    err F s L r f ≤ err E s L r f := by
  obtain ⟨G,hp,hl,hg,hf⟩ := h.best L r
  exact Possible.err_le ⟨G,hp,hl,hg,hf.cover
    ((hc.mono subset_union_left Subset.rfl).join (.of_sub subset_union_right))⟩

lemma err_start (h : Short E s f r) : err E s (fun _ => True) r f = 0 := by
  obtain ⟨F,hp,hc,hf⟩ := h
  exact Nat.eq_zero_of_le_zero (Possible.err_le ⟨F,hp,within_all,hc,short_mem hf⟩)

lemma debt_zero (E : SystemEq ι K V) (s : Finset ι) : debt E s 0 = 0 :=
  Nat.eq_zero_of_le_zero (Short.debt_le short_zero)

lemma debt_add (hf : Affordable E s f) (hg : Affordable E s g) :
    debt E s (f+g) ≤ debt E s f + debt E s g := (hf.pay.add hg.pay).debt_le

structure Move (E : SystemEq ι K V) (s : Finset ι) (L : Finset ι → Prop) (I : Finset ι)
    (r : ℕ) (f : Form ι K V) where
  rows : SystemEq ι K V
  mult : Coeff ι K V
  tail : SystemEq ι K V
  proper : Proper s rows
  block : Block rows I
  good : Good rows s mult
  cap : rows.card ≤ r
  properTail : Proper s tail
  next : Within (later L I) tail
  rest : tail.card ≤ r
  pay : Short (E ∪ tail) s (f - comb rows mult) (err E s L r f)

lemma Affordable.move (h : Affordable E s f) (hn : Next s L I) (r : ℕ) :
    Nonempty (Move E s L I r f) := by
  obtain ⟨F,hp,hL,hc,X,hX,hcX,hf⟩ := h.best L r
  let U := level F I
  let T := F \ U
  have hU : U ⊆ F := level_sub
  have hT : T ⊆ F := sdiff_subset
  have heq : E ∪ F ∪ X = U ∪ (E ∪ T ∪ X) := by
    have hu : T ∪ U = F := sdiff_union_of_subset hU
    conv => lhs; rw [← hu]
    ac_rfl
  rw [heq] at hf
  obtain ⟨g,a,hg,ha,hfa⟩ := belong_split hf
  obtain ⟨P,hP,rfl⟩ := expand hg
  refine ⟨U,P,T,proper_sub hp hU,block_level F I,hP,(card_le_card hU).trans hc,
    proper_sub hp hT,?_,(card_le_card hT).trans hc,⟨X,hX,hcX,?_⟩⟩
  · intro e he
    have hl := hL _ (hT he)
    exact ⟨hl,fun hx => (mem_sdiff.mp he).2 (mem_level.mpr
      ⟨hT he,hn.top _ (proper_lt hp (hT he)) hl hx⟩)⟩
  rwa [hfa,add_sub_cancel_left]

end BGFixed.Tensor

end

/-! A triangle of canonical minimum-error presentations. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {L : Finset ι → Prop} {w b q : ℕ}
  {P : Move E s L I r f} {Q : Move E s L I r g} {R : Move E s L I r h}

def capacity (s : Finset ι) (b q : ℕ) := 1 + (q+1)*freshCap s b

def penalty (s : Finset ι) (b : ℕ) := 16*b^s.card+2

lemma Move.active (P : Move E s L I r f) (h : Next s L I) : Within L P.rows :=
  fun _ he => by rw [P.block _ he]; exact h.mem

lemma Move.remove (P : Move E s L I r f) (hf : E ⊆ F) (hv : Proper s A)
    (hl : Within (later L I) A) (hc : r + A.card ≤ n)
    (hx : Short (F ∪ A) s (comb P.rows P.mult) w) :
    err F s (later L I) n f ≤ err E s L r f + w := by
  have hp := P.pay.extend (union_subset_union hf (subset_union_left (s₂ := A)))
  have hq := hx.extend (union_subset_union Subset.rfl (subset_union_right (s₁ := P.tail)))
  refine Possible.err_le ⟨P.tail ∪ A,proper_union P.properTail hv,P.next.union hl,
    (card_union_le ..).trans ((Nat.add_le_add_right P.rest _).trans hc),?_⟩
  simpa only [sub_add_cancel] using hp.add hq

lemma Move.ignore (P : Move E s L I r f) (hf : E ⊆ F) (hr : r ≤ n) :
    err F s (later L I) n f ≤ err E s L r f + r := by
  refine P.remove hf (A := ∅) proper_empty (by simp [Within]) (by simpa) ?_
  exact ⟨P.rows,P.proper,P.cap,comb_belong P.proper.1 P.good (.of_sub subset_union_right)⟩

def restRows (P : Move E s L I r f) (Q : Move E s L I r g) (R : Move E s L I r h) :=
  P.tail ∪ Q.tail ∪ R.tail

def allRows (P : Move E s L I r f) (Q : Move E s L I r g) (R : Move E s L I r h) :=
  (P.rows ∪ Q.rows ∪ R.rows) ∪ restRows P Q R

lemma allRows_proper (P : Move E s L I r f) (Q : Move E s L I r g) (R : Move E s L I r h) :
    Proper s (allRows P Q R) :=
  proper_union (proper_union (proper_union P.proper Q.proper) R.proper)
    (proper_union (proper_union P.properTail Q.properTail) R.properTail)

lemma rest_later (P : Move E s L I r f) (Q : Move E s L I r g) (R : Move E s L I r h) :
    Within (later L I) (restRows P Q R) := (P.next.union Q.next).union R.next

lemma allRows_active (h : Next s L I) (P : Move E s L I r f) (Q : Move E s L I r g)
    {u : Form ι K V} (R : Move E s L I r u) : Within L (allRows P Q R) :=
  (((P.active h).union (Q.active h)).union (R.active h)).union (rest_later P Q R).all_before

lemma allRows_bound (P : Move E s L I r f) (Q : Move E s L I r g) (R : Move E s L I r h) :
    (allRows P Q R).card ≤ 6*r := by
  have hx := (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add P.cap Q.cap)) R.cap))
    ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add P.rest Q.rest)) R.rest)))
  exact hx.trans (by omega)

lemma triangle_error (P : Move E s L I r f) (Q : Move E s L I r g) (R : Move E s L I r h)
    (he : f+g = h) :
    Short (E ∪ restRows P Q R) s (comb P.rows P.mult + comb Q.rows Q.mult - comb R.rows R.mult)
      (err E s L r f + err E s L r g + err E s L r h) := by
  have hp := P.pay.extend (union_subset_union Subset.rfl (show P.tail ⊆ restRows P Q R from
    subset_union_left.trans subset_union_left))
  have hq := Q.pay.extend (union_subset_union Subset.rfl
    (show Q.tail ⊆ restRows P Q R from subset_union_right.trans subset_union_left))
  have hr := R.pay.extend (union_subset_union Subset.rfl (show R.tail ⊆ restRows P Q R from
    subset_union_right))
  have hx := ((hp.add hq).sub hr).neg
  have hval : -(f - comb P.rows P.mult + (g - comb Q.rows Q.mult) - (h - comb R.rows R.mult)) =
      comb P.rows P.mult + comb Q.rows Q.mult - comb R.rows R.mult := by
    generalize comb R.rows R.mult = y
    rw [← he]
    abel
  rwa [hval] at hx

end BGFixed.Tensor

end

/-! A local error bound for processing one support. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {L : Finset ι → Prop} {w b q M : ℕ}

lemma bill (he : n ≤ w) (hx : q*m ≤ 2*b*(q*w+8*r)) :
    q*(n+(k+m)) ≤ (16*b+2)*q*w + (16*b+2)*r + q*k := by
  have hw := Nat.mul_le_mul_left q he
  have h₀ := Nat.zero_le (b*q*w)
  nlinarith only [hx,hw,h₀,Nat.zero_le (q*w),Nat.zero_le r]

lemma fallback_bill (he : n ≤ w) (hr : r ≤ w) :
    q*(n+r) ≤ (16*b+2)*q*w + (16*b+2)*r + q*k := by
  have hw := Nat.mul_le_mul_left q he
  have hw' := Nat.mul_le_mul_left q hr
  nlinarith only [hw,hw',Nat.zero_le (b*q*w),Nat.zero_le ((16*b+2)*r),Nat.zero_le (q*k)]

omit [DecidableEq ι] in
lemma capacity_ge (s : Finset ι) (b q r : ℕ) : r ≤ capacity s b q * r :=
  Nat.le_mul_of_pos_left _ (by unfold capacity; omega)

omit [DecidableEq ι] in
lemma capacity_le (s : Finset ι) (b q r : ℕ) (ht : n ≤ q)
    (h : k ≤ n*(freshCap s b*r) + freshCap s b*r) : r+k ≤ capacity s b q*r := by
  have hw := Nat.mul_le_mul_right (freshCap s b*r) ht
  unfold capacity
  nlinarith only [hw,h]

lemma local_step [Fintype K] (hn : Next s L I) (hr : Ready s K V M b)
    (hf : FreeAt s K V M) (hq : 1 ≤ q) (he : Proper s E) (hs : Strong E (need s b q))
    (P : Move E s L I r f) (Q : Move E s L I r g) (R : Move E s L I r h)
    (heq : f+g = h) (Z : SystemEq ι K V) (ht : n ≤ q) :
    q * err (E ∪ Z ∪ mates Q.rows s Q.mult) s (later L I) (capacity s b q*r) f ≤
      penalty s b*q*(err E s L r f + err E s L r g + err E s L r h) + penalty s b*r +
        q*jump (E ∪ Z) I P.rows R.rows (n*(freshCap s b*r)) (freshCap s b*r) := by
  have hsub : E ⊆ E ∪ Z ∪ mates Q.rows s Q.mult := subset_union_left.trans subset_union_left
  have hel : err E s L r f ≤ err E s L r f + err E s L r g + err E s L r h := by omega
  by_cases hw : err E s L r f + err E s L r g + err E s L r h ≤ r
  · obtain ⟨A,G,hc⟩ := clear hn hr hf hq he hs (allRows_proper P Q R)
      (allRows_active hn P Q R) (allRows_bound P Q R) subset_union_right
      (rest_later P Q R) hw (triangle_error P Q R heq)
    have hp : P.rows ⊆ allRows P Q R :=
      subset_union_left.trans (subset_union_left.trans subset_union_left)
    have hq' : Q.rows ⊆ allRows P Q R :=
      subset_union_right.trans (subset_union_left.trans subset_union_left)
    have hr' : R.rows ⊆ allRows P Q R := subset_union_right.trans subset_union_left
    obtain ⟨F,hpF,hl,hsize,hx⟩ := hc.roll hn hp hq' hr' P.proper.1 P.block Q.block R.block
      P.good Q.good R.good Z (n*(freshCap s b*r))
    have hy := P.remove hsub hpF hl (capacity_le _ _ _ _ ht hsize) hx
    exact (Nat.mul_le_mul_left q hy).trans (bill hel hc.exc)
  exact (Nat.mul_le_mul_left q (P.ignore hsub (capacity_ge s b q r))).trans
    (fallback_bill hel (le_of_not_ge hw))

end BGFixed.Tensor

end
