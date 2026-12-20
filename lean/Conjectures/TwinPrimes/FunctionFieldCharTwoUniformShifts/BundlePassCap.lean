import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundlePassD
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGrDDefs
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGrDHorizontalIff

/- PassCap -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Finset Dwork TgfqtLongProof.Polar
open scoped Classical

variable {n K : ℕ}
open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Gysin MvPolynomial

variable {N : ℕ}

namespace Family

variable (A : Family n K N)

def cap : A.ScalarP →ₗ[ℂ_[2]] A.FormsP :=
  A.stamp (Pi.single univ 1)

theorem cap_tame : TameMap A.cap := A.stamp_tame _

theorem cap_component (f : A.ScalarP) (U : Finset (Fin n)) :
    A.component U (A.cap f) = if U = univ then f else 0 := by
  rw [cap,component_stamp,Pi.single_apply]
  split <;> simp

theorem cap_rank {r : ℕ} {f : A.ScalarP} (h : A.rankGe r f) :
    A.cap f ∈ A.rankForms r := by
  intro U
  rw [cap_component]
  split
  · exact h
  · exact rankGe.zero A r

theorem resolve_other (s : A.FaceT) (T : Finset (Fin n)) (h : T ≠ univ) :
    resolve (A.chart s).b (Pi.single univ 1) T = 0 := by
  let a := (A.chart s).a
  have he : word a univ = word a univ univ • Pi.single univ 1 := by
    funext U
    by_cases hu : U = univ
    · simp [hu]
    rw [Pi.smul_apply,Pi.single_eq_of_ne hu,smul_zero]
    exact word_level _ _ U (ne_of_lt (card_lt_card (ssubset_univ_iff.mpr hu)))
  have hd := dual_word _ _ (A.chart s).dual (Pi.single univ 1)
  rw [assemble_single,he,map_smul] at hd
  have ht := congrFun hd T
  rw [Pi.single_eq_of_ne h,Pi.smul_apply] at ht
  exact (smul_eq_zero.mp ht).resolve_left (A.top_ne s)

theorem cap_low {r : ℕ} {f : A.ScalarP} (hf : A.scalarLayer r f) :
    A.low_poly (A.cap f) := by
  intro s a T u hu j hj
  change (A.cap f (s,a,T)).coeff (expn u) ≠ 0 at hu
  rw [cap,stamp_apply,coeff_smul] at hu
  have ht : T = univ := by
    by_contra h
    exact hu (by rw [resolve_other _ _ _ h,zero_smul])
  rw [ht]
  have he : (f (s,a)).coeff (expn u) ≠ 0 := fun h => hu (by rw [h,smul_zero])
  exact ⟨mem_univ _,(hf s a u he).2 j hj⟩

theorem cap_closed (D : Module.End ℂ_[2] A.FormsP)
    (hD : ∀ x, A.unpack (D x) = A.delta (A.unpack x))
    (f : A.ScalarP) : D (A.cap f) = 0 := by
  apply A.unpack_inj
  rw [hD,cap,unpack_stamp,map_zero,delta]
  funext U
  rw [edgeComponent]
  refine sum_eq_zero fun i _ => ?_
  have h : U.erase i ≠ univ := fun h => notMem_erase i U (by rw [h];exact mem_univ _)
  rw [simple_single,ite_eq_right h,map_zero,smul_zero]

theorem chain_square (D : Module.End ℂ_[2] A.FormsP)
    (hD : ∀ x, A.unpack (D x) = A.delta (A.unpack x)) (x : A.FormsP) :
    D (D x) = 0 := by
  apply A.unpack_inj
  rw [hD,hD,map_zero]
  exact GD.exterior_zero A.conn (fun _ _ x =>
    twice (Ratio.comm _ _) (by rw [Derivation.map_smul,Derivation.map_smul,Ratio.comm]) x) _

theorem low_horizontal {r : ℕ} (x : A.FormsP) (hx : A.low_poly x)
    (hh : x ∈ A.horizontal r) :
    x - A.cap (A.component univ x) ∈ A.rankForms (r+1) := by
  intro U
  rw [map_sub,cap_component]
  by_cases hu : U = univ
  · rw [ite_eq_left hu,hu,sub_self]
    exact rankGe.zero A _
  rw [ite_eq_right hu,sub_zero]
  intro s a hs
  change A.change (RingPoly n) x U (s,a) = 0
  rw [change_apply]
  refine sum_eq_zero fun T _ => ?_
  dsimp only
  by_cases ht : T = univ
  · rw [ht,word_level _ _ U (ne_of_lt (card_lt_card (ssubset_univ_iff.mpr hu))),zero_smul]
  have hzero : x (s,a,T) = 0 := by
    apply coeff_ext_zero
    intro u
    by_contra h
    rcases hh s a T u h with hr|⟨hr,hfree⟩
    · omega
    apply ht
    apply eq_univ_of_forall
    intro i
    by_cases hi : r ≤ i.val
    · exact hfree i hi
    have he : i ∈ A.axes s := (A.axes_iff s i).mpr (by omega)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    exact (hx s a T u h j hj).1
  rw [hzero,smul_zero]

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD

end
end

/- PassRelation -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Finset Dwork TgfqtLongProof.Polar
open scoped Classical

variable {n K : ℕ}
open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Gysin MvPolynomial

variable {N : ℕ}

namespace Family

variable (A : Family n K N)

def sliceFace (i : Fin n) (f : A.ScalarP) : A.FormsP :=
  A.stamp (Pi.single (univ.erase i) 1) (sgn 2 univ i • f)

/-- Equality with a given face of codimension one determines the omitted index. -/
theorem match_slice (U : Finset (Fin n)) {i j : Fin n} (hj : j ∈ U)
    (h : U.erase j = univ.erase i) : j = i ∧ U = univ := by
  have eq : j = i := by
    by_contra hji
    have hj' : j ∈ U.erase j := h.symm ▸ (mem_erase.mpr ⟨hji,mem_univ _⟩)
    exact notMem_erase _ _ hj'
  subst j
  exact ⟨rfl,by rw [← insert_erase hj,h,insert_erase (mem_univ _)]⟩

theorem slice_delta (i : Fin n) (f : A.ScalarP) :
    A.delta (A.unpack (A.sliceFace i f)) =
      simple (p:=2) (Pi.single univ 1) (A.conn i (A.unpackScalar f)) := by
  rw [sliceFace,unpack_stamp,map_smul,delta]
  funext U
  rw [edgeComponent,simple_single]
  by_cases hu : U = univ
  · subst U
    rw [ite_eq_left rfl,sum_eq_single_of_mem i (mem_univ _)]
    · rw [simple_single,ite_eq_left rfl,map_smul,smul_smul,sgn_self,one_smul]
    intro j hj hji
    have he : univ.erase j ≠ univ.erase i := fun h => hji (match_slice _ hj h).1
    rw [simple_single,ite_eq_right he,map_zero,smul_zero]
  rw [ite_eq_right hu]
  refine sum_eq_zero fun j hj => ?_
  have he : U.erase j ≠ univ.erase i := fun h => hu (match_slice _ hj h).2
  rw [simple_single,ite_eq_right he,map_zero,smul_zero]

def HorizontalTest : Prop :=
  ∀ (r : ℕ) (x : A.FormsP), x ∈ A.horizontal r ↔
    ∀ U, A.rankGe r (A.component U x) ∧
      (∀ i : Fin n, r ≤ i.val → i ∉ U → A.rankGe (r+1) (A.component U x))

theorem slice_horizontal (hh : A.HorizontalTest) {r : ℕ} (i : Fin n) (hi : i.val < r)
    (f : A.ScalarP) (hf : A.rankGe r f) : A.sliceFace i f ∈ A.horizontal r := by
  rw [hh]
  intro U
  rw [sliceFace,component_stamp,Pi.single_apply]
  split
  · next he =>
      refine ⟨(hf.smul _).smul _,fun j hj hji => False.elim (hji ?_)⟩
      rw [he]
      exact mem_erase.mpr ⟨fun hij => by rw [hij] at hj; omega,mem_univ _⟩
  · rw [zero_smul]
    exact ⟨rankGe.zero A _,fun _ _ _ => rankGe.zero A _⟩

theorem vertical_cap (hh : A.HorizontalTest)
    (D : Module.End ℂ_[2] A.FormsP) (hD : ∀ x, A.unpack (D x) = A.delta (A.unpack x))
    {r : ℕ} {f g : A.ScalarP} (h : A.vertical r (A.unpackScalar f - A.unpackScalar g)) :
    ∃ y ∈ A.horizontal r, ∃ z ∈ A.rankForms (r+1), A.cap f - A.cap g = D y + z := by
  obtain ⟨l,hl,u,⟨v,hv,hvu⟩,he⟩ := h
  choose k hk hk' using hl
  refine ⟨∑ i : Fin n with i.val < r, A.sliceFace i (k i),
    (A.horizontal r).sum_mem fun i hi => A.slice_horizontal hh i (mem_filter.mp hi).2 _ (hk i),
    A.cap v,A.cap_rank hv,?_⟩
  apply A.unpack_inj
  rw [map_sub,map_add,hD,map_sum,map_sum,cap,unpack_stamp,unpack_stamp,unpack_stamp,
    ← map_sub,he,map_add,map_sum,hvu]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [slice_delta,hk']

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD

end
end

/- PassCarry -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Finset Dwork TgfqtLongProof.Polar
open scoped Classical

variable {n K : ℕ}
open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Gysin MvPolynomial

variable {N : ℕ}

namespace Family

variable (A : Family n K N)

variable (D H : Module.End ℂ_[2] A.FormsP)

def carryVertical : Module.End ℂ_[2] A.FormsP :=
  LinearMap.id - D.comp H - H.comp D

theorem carry_apply (x : A.FormsP) :
    A.carryVertical D H x = x - D (H x) - H (D x) := rfl

theorem carry_comm (hD : ∀ x, A.unpack (D x) = A.delta (A.unpack x)) (x : A.FormsP) :
    A.carryVertical D H (D x) = D (A.carryVertical D H x) := by
  rw [carry_apply,carry_apply,map_sub,map_sub,chain_square _ _ hD,chain_square _ _ hD,
    map_zero,sub_zero,sub_zero]

theorem carry_fix (hD : ∀ x, A.unpack (D x) = A.delta (A.unpack x))
    (hfix : ∀ x, A.low_poly x → H x = 0) {r : ℕ} {f : A.ScalarP}
    (hf : A.scalarLayer r f) : A.carryVertical D H (A.cap f) = A.cap f := by
  rw [carry_apply,hfix _ (A.cap_low hf),A.cap_closed D hD,map_zero,map_zero,sub_zero,sub_zero]

def Keeps (P : Module.End ℂ_[2] A.FormsP) : Prop :=
  ∀ d, ∀ x ∈ A.filtration d, P x ∈ A.filtration d

theorem keeps_rank (hd : A.Keeps D) (r : ℕ) {x : A.FormsP}
    (hx : x ∈ A.rankForms r) : D x ∈ A.rankForms r := by
  rw [← A.filtration_even] at hx ⊢
  exact hd _ _ hx

theorem keeps_horizontal (hd : A.Keeps D) (r : ℕ) {x : A.FormsP}
    (hx : x ∈ A.horizontal r) : D x ∈ A.horizontal r := by
  rw [← A.filtration_odd] at hx ⊢
  exact hd _ _ hx

theorem carry_keeps (hd : A.Keeps D) (hh : A.Keeps H) :
    A.Keeps (A.carryVertical D H) := fun d _ hx =>
  (A.filtration d).sub_mem ((A.filtration d).sub_mem hx (hd _ _ (hh _ _ hx))) (hh _ _ (hd _ _ hx))

def pullVertical : Module.End ℂ_[2] A.ScalarP :=
  (A.component univ).comp ((A.carryVertical D H).comp A.cap)

theorem pullVertical_tame (hd : TameMap D) (hh : TameMap H) : TameMap (A.pullVertical D H) :=
  (A.component_tame _).comp (((TameMap.id.sub (hd.comp hh)).sub (hh.comp hd)).comp A.cap_tame)

theorem vertical_match (hhoriz : A.HorizontalTest)
    (hD : ∀ x, A.unpack (D x) = A.delta (A.unpack x))
    (hl : ∀ x, A.low_poly (x - D (H x) - H (D x))) (hfix : ∀ x, A.low_poly x → H x = 0)
    (hfD : A.Keeps D) (hfH : A.Keeps H)
    {r : ℕ} {f g : A.ScalarP} (hf : A.scalarLayer r f)
    (hv : A.vertical r (A.unpackScalar f - A.unpackScalar g)) :
    A.rankGe (r+1) (f - A.pullVertical D H g) := by
  obtain ⟨y,hy,z,hz,he⟩ := A.vertical_cap hhoriz D hD hv
  have hp := A.carry_keeps D H hfD hfH
  have hz' := A.keeps_rank _ hp _ hz
  have hy' : A.carryVertical D H y ∈ A.horizontal r := A.keeps_horizontal _ hp _ hy
  have hb := A.low_horizontal _ (show A.low_poly (A.carryVertical D H y) from hl y) hy'
  have hd := A.keeps_rank _ hfD _ hb
  rw [map_sub,A.cap_closed D hD,sub_zero] at hd
  have ht : A.carryVertical D H (A.cap f - A.cap g) ∈ A.rankForms (r+1) := by
    rw [he,map_add,carry_comm _ _ _ hD]
    exact (A.rankForms _).add_mem hd hz'
  have htop := (A.mem_rankForms _ _).mp ht univ
  rw [map_sub,carry_fix _ _ _ hD hfix hf,map_sub,cap_component,ite_eq_left rfl] at htop
  exact htop

theorem vertical_estimate (hhoriz : A.HorizontalTest)
    (hd : TameMap D) (hD : ∀ x, A.unpack (D x) = A.delta (A.unpack x))
    (hh : TameMap H)
    (hl : ∀ x, A.low_poly (x - D (H x) - H (D x))) (hfix : ∀ x, A.low_poly x → H x = 0)
    (hfD : A.Keeps D) (hfH : A.Keeps H) : A.VerticalBound := by
  obtain ⟨a,b,d,h⟩ := A.pullVertical_tame D H hd hh
  intro r _
  refine ⟨max a b,d,?_⟩
  intro f g hf _ hv m c hc hg tag
  obtain ⟨s,e⟩ := tag
  have h₀ := TameMap.enlarge h (le_max_left a b) (le_max_right a b) (le_refl d)
    g m c hc hg (s,e)
  by_cases hs : s.val.card = r
  · have he := A.vertical_match D H hhoriz hD hl hfix hfD hfH hf hv s e (by omega)
    rw [Pi.sub_apply,sub_eq_zero] at he
    rw [he]
    exact h₀
  rw [hf.rank s e hs]
  exact Tame.zero h₀.pos

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD

end
end

/- PassVertical -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Finset Dwork TgfqtLongProof.Polar
open scoped Classical

variable {n K : ℕ}
open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Gysin MvPolynomial

variable {N : ℕ}

namespace Family

variable (A : Family n K N)

theorem vertical_of_H (D : Module.End ℂ_[2] A.FormsP) (hd : TameMap D)
    (hD : ∀ x, A.unpack (D x) = A.delta (A.unpack x))
    (H : Module.End ℂ_[2] A.FormsP) (hh : TameMap H)
    (hl : ∀ x, A.low_poly (x - D (H x) - H (D x)))
    (hfix : ∀ x, A.low_poly x → H x = 0)
    (hfD : ∀ d, ∀ x ∈ A.filtration d, D x ∈ A.filtration d)
    (hfH : ∀ d, ∀ x ∈ A.filtration d, H x ∈ A.filtration d) :
    A.VerticalBound :=
  A.vertical_estimate D H A.horizontal_iff hd hD hh hl hfix hfD hfH

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD

end
end
