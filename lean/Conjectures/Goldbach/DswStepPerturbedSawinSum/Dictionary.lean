import Conjectures.Goldbach.DswStepPerturbedSawinSum.Transport
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Images
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Symbols
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Saturation
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Charges

/- NuclearCubeBase -/
section
open Dwork Finset Equiv Fruit.Rank
open Fruit.Rank.Tate (Ball basis)
open Fruit.Fiber.Koszul (parity)
open scoped Classical
noncomputable section
namespace Fruit.Nuclear.Cube

open Flat

variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [LinearOrder J]
    {X : ℕ → Type} {t n m k h : ℕ} {side : Bool}

namespace Base

def origin : (s : Bool) → J → Slice J s (bottom s)
  | false,j => ⟨(j,⟨∅,card_empty⟩),notMem_empty _⟩
  | true,j => ⟨(j,⟨{j},card_singleton _⟩),mem_singleton_self _⟩

omit [Fintype J] [LinearOrder J] in
lemma label (side : Bool) (j : J) : (origin side j).val.1 = j := by cases side <;> rfl

omit [Fintype J] [LinearOrder J] in
lemma unique (u : Slice J side (bottom side)) : origin side u.val.1 = u := by
  rcases u with ⟨⟨j,⟨I,hi⟩⟩,hu⟩
  cases side
  · have he : I = ∅ := card_eq_zero.mp hi
    subst I
    rfl
  · obtain ⟨i,rfl⟩ := card_eq_one.mp hi
    have he : j = i := mem_singleton.mp hu
    subst i
    rfl

omit [Fintype J] [LinearOrder J] in
lemma absent (side : Bool) {i j : J} (hi : i ≠ j) : i ∉ (origin side j).val.2.val := by
  cases side
  · exact notMem_empty _
  · exact fun h => hi (mem_singleton.mp h)

def source (side : Bool) (j i : J) (hi : i ≠ j) : Slice J side (bottom side+1) :=
  ⟨(j,above (origin side j).val.2 i (absent side hi)),by
    cases side
    · exact fun h => (mem_insert.mp h).elim hi.symm (notMem_empty _)
    · exact mem_insert_of_mem (mem_singleton_self _)⟩

variable (C : Data p J X) (side : Bool) (j : J)

set_option maxHeartbeats 550000 in
theorem boundary (i : J) (hi : i ≠ j) (x : Ball p (X (bottom side+1))) :
    C.cutLower side (bottom side) (put (source side j i hi) x) =
      put (origin side j) (parity ℂ_[p] i (origin side j).val.2.val • C.D (bottom side) i x) := by
  apply Flat.ext
  intro v
  by_cases hv : v.val.1 = j
  · have he : v = origin side j := (unique v).symm.trans (congrArg _ hv)
    subst v
    rw [get_put,C.cutLower_apply,label,C.lower_apply,sum_eq_single_of_mem i (mem_univ _)]
    · rw [C.edge_out _ _ (absent side hi),spread_put,ite_eq_left ⟨rfl,rfl⟩]
    intro l _ hli
    by_cases hl : l ∈ (origin side j).val.2.val
    · exact C.edge_in _ _ hl _
    have hh : above (origin side j).val.2 l hl ≠ (source side j i hi).val.2 := by
      intro he'
      have hh' : l ∈ (source side j i hi).val.2.val := he' ▸ mem_insert_self _ _
      exact (mem_insert.mp hh').elim hli hl
    rw [C.edge_out _ _ hl,spread_put,ite_eq_right (fun e => hh e.2),map_zero,smul_zero]
  have hv' : v ≠ origin side j := fun h => hv (by rw [h,label])
  rw [get_other hv',C.cutLower_apply,C.lower_apply]
  apply sum_eq_zero
  intro l _
  by_cases hl : l ∈ v.val.2.val
  · exact C.edge_in _ _ hl _
  rw [C.edge_out _ _ hl,spread_put,ite_eq_right (fun e => hv e.1),map_zero,smul_zero]

theorem relation (i : J) (hi : i ≠ j) (x : Ball p (X (bottom side+1))) :
    ∃ u, C.cutLower side (bottom side) u = put (origin side j) (C.D (bottom side) i x) := by
  let a := parity ℂ_[p] i (origin side j).val.2.val
  have ha : a ≠ 0 := by
    intro h
    have h' : ‖a‖ = 1 := parity_unit _ _ _
    rw [h,norm_zero] at h'
    exact zero_ne_one h'
  refine ⟨a⁻¹ • put (source side j i hi) x,?_⟩
  rw [map_smul,boundary,← map_smul,inv_smul_smul₀ ha]


variable (w : Heights X) (a : J ≃ Fin m) {H b : ℕ}

def prior (h : ℕ) (x : Ball p (X (bottom side))) :=
  ∀ z, h ≤ w.h (bottom side) z → x z = 0

def low (h : ℕ) (x : Ball p (X (bottom side))) :=
  ∃ y : {i : J // i ≠ j} → Ball p (X (bottom side+1)),
    prior side w h (x - ∑ i, C.D (bottom side) i.val (y i))

def columns (H h : ℕ) :=
  columnSpan (C.kernel side (bottom side)) (w.initial J side (bottom side) H).low
    (fun z => a z.1.val.1) (w.onMark (bottom side)) (a j) h

theorem prior.put_mem {x : Ball p (X (bottom side))} (hx : prior side w h x) (hh : h ≤ H) :
    (C.kernel side (bottom side)).mkQ (put (origin side j) x) ∈ columns C side j w a H h := by
  apply Below.in_span
  rintro ⟨v,z⟩ hz
  rw [← get_apply] at hz
  by_cases hv : v = origin side j
  · subst v
    rw [get_put] at hz
    have hl : w.h (bottom side) z < h := lt_of_not_ge fun he => hz (hx z he)
    exact ⟨((w.initial J side (bottom side) H).mem _).mpr (hl.le.trans hh),
      congrArg a (label side j),hl⟩
  rw [get_other hv,WeightedC0.zero_apply] at hz
  exact (hz rfl).elim

theorem low.put_mem {x : Ball p (X (bottom side))} (hx : low C side j w h x) (hh : h ≤ H) :
    (C.kernel side (bottom side)).mkQ (put (origin side j) x) ∈ columns C side j w a H h := by
  obtain ⟨y,hy⟩ := hx
  have hm := prior.put_mem C side j w a hy hh
  have he (i : {i : J // i ≠ j}) :
      (C.kernel side (bottom side)).mkQ (put (origin side j) (C.D (bottom side) i.val (y i))) = 0 := by
    obtain ⟨u,hu⟩ := relation C side j i.val i.property (y i)
    rw [← hu]
    exact coinvariant_zero _ _ _
  rw [map_sub,map_sum,map_sub,map_sum,sum_eq_zero (fun i _ => he i),sub_zero] at hm
  exact hm

theorem prior.low {x : Ball p (X (bottom side))} (hx : prior side w h x) : low C side j w h x := by
  refine ⟨0,?_⟩
  simpa only [Pi.zero_apply,map_zero,sum_const_zero,sub_zero] using hx

set_option maxHeartbeats 750000 in
theorem cost (hh : h ≤ H)
    {Y Z : Type} [AddCommGroup Y] [Module ℂ_[p] Y] [FiniteDimensional ℂ_[p] Y]
    [AddCommGroup Z] [Module ℂ_[p] Z]
    (f : Z →ₗ[ℂ_[p]] Y) (g : Y →ₗ[ℂ_[p]] Ball p (X (bottom side)))
    (he : ∀ z, low C side j w h (g (f z)))
    (hl : ∀ x, w.h (bottom side) x = h →
      ∃ y, low C side j w h (C.proj (bottom side) (basis p x) - g y))
    (hb : Module.finrank ℂ_[p] (Y ⧸ f.range) ≤ b) :
    LayerCost (columns C side j w a H h) (columns C side j w a H (h+1)) b := by
  let P := C.cutProj side (bottom side)
  let D := (C.cutLower side (bottom side)).toLinearMap
  let G := (put (origin side j)).toLinearMap.comp g
  refine columnSpan_step f ((C.kernel side (bottom side)).mkQ.comp G) ?_ ?_ hb
  · exact fun z => low.put_mem C side j w a (he z) hh
  rintro ⟨u,x⟩ _ hu hx
  have hu' : u = origin side j := (unique u).symm.trans (congrArg _ (a.injective hu))
  subst u
  obtain ⟨y,hy⟩ := hl x hx
  have hm := low.put_mem C side j w a hy hh
  rw [map_sub,← across_put,map_sub] at hm
  have hp := coinvariant_project D P (C.cutStage side (bottom side)).idem
    (put (origin side j) (basis p x))
  rw [Flat.basis_pair] at hp
  rw [Flat.basis_pair] at hm
  change (coinvariants D P).mkQ (P (basis p (origin side j,x))) - _ ∈ _ at hm
  rw [hp] at hm
  exact ⟨y,hm⟩

theorem layers (h : ∀ j : J, ∀ l ≤ n-m+1,
    LayerCost (columns C side j w a (n-m+1) l) (columns C side j w a (n-m+1) (l+1))
      (Rank.columnBound n (m-1) k)) : Transport.Layers C w side a n k := by
  intro i l hl
  obtain ⟨j,rfl⟩ := a.surjective i
  exact h j l hl

end Base
end Fruit.Nuclear.Cube
end
end

/- NuclearCubeBridgeExact -/
section
open Dwork Finset Fruit.Rank.Tate Fruit.Thin.Ordered
open Fruit.Fiber.Koszul (parity)
open scoped Classical
noncomputable section
namespace Fruit.Nuclear.Cube.Bridge

variable {A B J K : Type} [Fintype A] [Fintype B] [Field K]
    {p : ℕ} [Fact p.Prime] {side : Bool} {t k H h : ℕ}

def relations (B A K : Type) [Fintype B] [Fintype A] [Field K] :
    ∀ t, Submodule K (Model.Dict (Sigil.shelves B) A K t)
  | 0 => (Words.saturatedRank A B K).ker
  | _+1 => ⊥

lemma mem_relations (x : Model.Dict (Sigil.shelves B) A K t) :
    x ∈ relations B A K t ↔ Model.Vanishes (Sigil.shelves B) t x := by
  cases t <;> rfl

variable [Fintype J] [LinearOrder J] {C : Data p J (Letters B A)}
    {A₀ : Integral C (heights B A)} {φ : padicValSubring p →+* K}
    {D : Model.Arrows (Sigil.shelves B) K J} {β : J → Kˣ}

def readMap (B A K : Type) [Fintype A] [Fintype B] [Field K]
    (side : Bool) (k H h : ℕ) (j : J) :
    Layer B A J K side (bottom side+k) H h →ₗ[K]
      Model.Chain (Sigil.shelves B) A (Rest j) K (bottom side) k := by
  refine ⟨⟨fun v => decode v j,?_⟩,?_⟩
  · intro x y
    funext M
    simp only [Pi.add_apply,decode,pick]
    split
    · simp only [add_smul,sum_add_distrib,smul_add]
    · rw [add_zero]
  intro a x
  funext M
  simp only [Pi.smul_apply,decode,pick,RingHom.id_apply]
  split
  · simp only [smul_eq_mul,← smul_smul,← Finset.smul_sum]
    exact smul_comm _ _ _
  · rw [smul_zero]

lemma boundary_with (D : Model.Arrows (Sigil.shelves B) K J) (β : J → Kˣ)
    (ε k : ℕ) (x : Model.Chain (Sigil.shelves B) A J K ε (k+1)) (M : Finset J)
    (d : DecidableEq J) :
    Model.boundary (Sigil.shelves B) D β ε k x M =
      (letI := d
       ∑ i ∈ univ \ M, parity K i M • Model.edge (Sigil.shelves B) D β A (ε+k) i
         (x (insert i M))) := by
  have he : d = @LinearOrder.toDecidableEq J (inferInstance : LinearOrder J) :=
    Subsingleton.elim _ _
  subst d
  rfl

set_option maxHeartbeats 900000 in
lemma compare_single (hc : Fintype.card J = Fintype.card B + 1)
    (ha : Agree A₀ φ D β H) (hh : h ≤ H)
    (z : Stratum B A J side (bottom side+k+1) H h) (j : J) (M : Finset (Rest j)) :
    decode (symbol A₀ φ side (bottom side+k) H h (Pi.single z 1)) j M -
      Model.boundary (Sigil.shelves B) (restrict D j) (fun i => β i.val)
        (bottom side) k (decode (k := k+1) (Pi.single z 1) j) M ∈ relations B A K (bottom side+k) := by
  rw [boundary_with _ _ _ _ _ _ (inferInstance : DecidableEq (Rest j))]
  by_cases hm : M.card = k
  · rw [decode_cell _ _ _ hm,pick_symbol _ _ _ _ _ _ _ hh,Finset.smul_sum,← sum_sub_distrib]
    apply Submodule.sum_mem
    intro i hi
    have hi' := (mem_sdiff.mp hi).2
    have hmi : (insert i M).card = k+1 := by rw [card_insert_of_notMem hi',hm]
    rw [decode_cell _ _ _ hmi,pick_single]
    have hhit := hit_iff side j M hm z.val.val.1 i hi'
    by_cases hi'' : hit side j M z.val.val.1 i
    · rw [ite_eq_left hi'',ite_eq_left (hhit.mpr hi''),map_smul,smul_smul,smul_smul,
        sign_edge _ _ _ _ hi',← smul_sub]
      apply Submodule.smul_mem
      have hcard := card_le_univ z.val.val.1.val.2.val
      rw [z.val.val.1.val.2.property,hc] at hcard
      have hx := ha _ (Nat.le_of_succ_le_succ hcard) i.val z.val.val.2
        ((atom_height z).le.trans hh)
      rw [atom_height z] at hx
      exact (mem_relations _).mpr hx
    · rw [ite_eq_right hi'',ite_eq_right (hhit.not.mpr hi'')]
      simp only [smul_zero,map_zero,sub_zero]
      exact Submodule.zero_mem _
  rw [(decode_level _ _).1 M hm,sum_eq_zero,sub_zero]
  · exact Submodule.zero_mem _
  intro i hi
  have hne : (insert i M).card ≠ k+1 := by
    rw [card_insert_of_notMem (mem_sdiff.mp hi).2]
    exact fun he => hm (Nat.succ.inj he)
  rw [(decode_level (k := k+1) (Pi.single z (1 : K)) j).1 _ hne,map_zero,smul_zero]

set_option maxHeartbeats 850000 in
theorem compare (hc : Fintype.card J = Fintype.card B + 1)
    (ha : Agree A₀ φ D β H) (hh : h ≤ H)
    (v : Layer B A J K side (bottom side+k+1) H h) (j : J) (M : Finset (Rest j)) :
    Model.Vanishes (Sigil.shelves B) (bottom side+k)
      (decode (symbol A₀ φ side (bottom side+k) H h v) j M -
        Model.boundary (Sigil.shelves B) (restrict D j) (fun i => β i.val)
          (bottom side) k (decode (k := k+1) v j) M) := by
  let Ψ := readMap B A K side k H h j
  let Φ := readMap B A K side (k+1) H h j
  let P := Model.boundary (A := A) (Sigil.shelves B) (restrict D j) (fun i => β i.val) (bottom side) k
  let G := Ψ.comp (symbol A₀ φ side (bottom side+k) H h) - P.comp Φ
  apply (mem_relations _).mp
  change G v M ∈ _
  let e := Pi.basisFun K (Stratum B A J side (bottom side+k+1) H h)
  rw [← e.sum_repr v,map_sum,Finset.sum_apply]
  apply Submodule.sum_mem
  intro z _
  rw [map_smul,Pi.smul_apply]
  apply Submodule.smul_mem
  rw [show e z = Pi.single z 1 from Pi.basisFun_apply _ _ _]
  exact compare_single hc ha hh z j M

theorem positive (hc : Fintype.card J = Fintype.card B + 1)
    (ha : Agree A₀ φ D β H) (hh : h ≤ H) (ht : 0 < bottom side+k)
    (v : Layer B A J K side (bottom side+k+1) H h) (j : J) :
    decode (symbol A₀ φ side (bottom side+k) H h v) j =
      Model.boundary (Sigil.shelves B) (restrict D j) (fun i => β i.val)
        (bottom side) k (decode (k := k+1) v j) := by
  have pos {t : ℕ} (ht : 0 < t) (x : Model.Dict (Sigil.shelves B) A K t)
      (h : Model.Vanishes (Sigil.shelves B) t x) : x = 0 := by
    cases t
    · omega
    · exact h
  funext M
  exact sub_eq_zero.mp (pos ht _ (compare hc ha hh v j M))

theorem cycle (hc : Fintype.card J = Fintype.card B + 1)
    (ha : Agree A₀ φ D β H) (hh : h ≤ H)
    (v : Layer B A J K side (bottom side+k+1) H h)
    (hv : symbol A₀ φ side (bottom side+k) H h v = 0) (j : J) :
    Model.Cycle (Sigil.shelves B) (restrict D j) (fun i => β i.val)
      (bottom side) k (decode (k := k+1) v j) := by
  intro M
  have he := (mem_relations _).mpr (compare hc ha hh v j M)
  rw [hv,decode_zero,Pi.zero_apply,zero_sub,neg_mem_iff] at he
  exact (mem_relations _).mp he

set_option maxHeartbeats 700000 in
lemma lift_one (hc : Fintype.card J = Fintype.card B + 1)
    (ha : Agree A₀ φ D β H) (he : ExactAt D β A side H)
    (hh : h ≤ H) (hk : k < Fintype.card B)
    (v : Layer B A J K side (bottom side+k+1) H h)
    (hv : symbol A₀ φ side (bottom side+k) H h v = 0) (j : J) :
    ∃ y : Model.Chain (Sigil.shelves B) A (Rest j) K (bottom side) (k+2),
      Model.Level (Sigil.shelves B) (bottom side) h (k+2) y ∧
      Model.boundary (Sigil.shelves B) (restrict D j) (fun i => β i.val)
        (bottom side) (k+1) y = decode (k := k+1) v j := by
  have h₁ := decode_level (k := k+1) v j
  have h₂ := cycle (k := k) hc ha hh v hv j
  exact he j h hh k hk (decode (k := k+1) v j) h₁ h₂

set_option maxHeartbeats 850000 in
theorem exact_level (hc : Fintype.card J = Fintype.card B + 1)
    (ha : Agree A₀ φ D β H) (he : ExactAt D β A side H)
    (hh : h ≤ H) (k : ℕ) :
    (symbol A₀ φ side (bottom side+k) H h).ker ≤
      (symbol A₀ φ side (bottom side+k+1) H h).range := by
  intro v hv
  change symbol A₀ φ side (bottom side+k) H h v = 0 at hv
  by_cases hk : k < Fintype.card B
  · choose y hy hz using lift_one (k := k) hc ha he hh hk v hv
    refine ⟨encode (k := k+2) y H h,?_⟩
    apply decode_inj (side := side) (k := k+1) hh
    intro j
    have hup := positive (side := side) (k := k+1) hc ha hh (by omega)
      (encode (k := k+2) y H h) j
    have hs := congrFun (decode_encode (side := side) (k := k+2) y hh hy) j
    have hb := congrArg (Model.boundary (Sigil.shelves B) (restrict D j)
      (fun i => β i.val) (bottom side) (k+1)) hs
    exact hup.trans (hb.trans (hz j))
  refine ⟨0,?_⟩
  rw [map_zero]
  funext z
  have hz := card_le_univ z.val.val.1.val.2.val
  rw [z.val.val.1.val.2.property,hc] at hz
  have hd : 0 < bottom side ∨ side = false := by cases side <;> simp [bottom]
  rcases hd with hd | rfl
  · omega
  have hj : z.val.val.1.val.1 ∉ z.val.val.1.val.2.val := z.val.val.1.property
  have hlt := card_le_univ (insert z.val.val.1.val.1 z.val.val.1.val.2.val)
  rw [card_insert_of_notMem hj,z.val.val.1.val.2.property,hc] at hlt
  omega

theorem exact_at (hc : Fintype.card J = Fintype.card B + 1)
    (ha : Agree A₀ φ D β H) (he : ExactAt D β A side H)
    (ht : bottom side ≤ t) (hh : h ≤ H) :
    (symbol A₀ φ side t H h).ker ≤ (symbol A₀ φ side (t+1) H h).range := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  exact exact_level hc ha he hh k

theorem symbols (A₀ : Integral C (heights B A)) (hc : Fintype.card J = Fintype.card B + 1)
    {D : Model.Arrows (Sigil.shelves B) (PadicResidueField p) J}
    {β : J → (PadicResidueField p)ˣ}
    (ha : Agree A₀ (padicRed p) D β H) (he : ExactAt D β A side H)
    (ht : bottom side ≤ t) (_hm : t+1 ≤ Fintype.card J) : A₀.Symbols side t H :=
  fun _ hh => exact_at hc ha he ht hh

end Fruit.Nuclear.Cube.Bridge
end
end

/- NuclearCubeBridgeCost -/
section
open Dwork Finset Fruit.Rank.Tate Fruit.Thin.Ordered
open Fruit.Fiber.Koszul (parity)
open scoped Classical
noncomputable section
namespace Fruit.Nuclear.Cube.Bridge

variable {A B J I : Type} [Fintype A] [Fintype B]
    {p : ℕ} [Fact p.Prime] {side : Bool} {d k H h m : ℕ}

def pack (p : ℕ) [Fact p.Prime] (I : Type) : (I →₀ ℂ_[p]) →ₗ[ℂ_[p]] Ball p I :=
  Finsupp.linearCombination _ (basis p)

lemma pack_unit (x : I) : pack p I (unitVec ℂ_[p] x) = basis p x := by
  rw [pack,unitVec,Finsupp.linearCombination_single,one_smul]

lemma pack_apply (x : I →₀ ℂ_[p]) (i : I) : pack p I x i = x i := by
  rw [pack,Finsupp.linearCombination_apply,Finsupp.sum,WeightedC0.sum_apply,sum_eq_single i]
  · rw [WeightedC0.smul_apply,basis_apply,ite_eq_left rfl,mul_one]
  · intro j _ hj
    rw [WeightedC0.smul_apply,basis_apply,ite_eq_right hj.symm,mul_zero]
  · intro hi
    rw [Finsupp.notMem_support_iff.mp hi,zero_smul,WeightedC0.zero_apply]

variable [Fintype J] [LinearOrder J] {C : Data p J (Letters B A)}
    {A₀ : Integral C (heights B A)}
    {D : Model.Arrows (Sigil.shelves B) ℂ_[p] J} {β : J → ℂ_[p]ˣ}

structure Projection (C : Data p J (Letters B A)) (side : Bool) (h : ℕ) : Prop where
  prior : ∀ x, Base.prior side (heights B A) h x →
    Base.prior side (heights B A) h (C.proj (bottom side) x)
  vanish : ∀ x, Model.Vanishes (Sigil.shelves B) (bottom side) x →
    C.proj (bottom side) (pack p _ x) = 0


/- A character projector can have a large norm. All that is used here
   is its support on individual atoms and its kernel in degree zero. -/
theorem Projection.of_basis
    (hs : ∀ t ≤ 1, ∀ x y, measure B A t x < measure B A t y → C.proj t (basis p x) y = 0)
    (hk : ∀ x : Model.Dict (Sigil.shelves B) A ℂ_[p] 0,
      Words.saturatedRank A B ℂ_[p] x = 0 → C.proj 0 (pack p _ x) = 0)
    (side : Bool) (h : ℕ) : Projection C side h := by
  constructor
  · intro x hx y hy
    let t := bottom side
    let a := (heights B A).finite t h
    have he : truncProj a.toFinset x = x := by
      apply WeightedC0.ext
      intro z
      rw [truncProj_apply]
      split
      · rfl
      · rename_i hz
        exact (hx z (le_of_not_ge fun h' => hz (a.mem_toFinset.mpr h'))).symm
    rw [← he,trunc_columns,map_sum,WeightedC0.sum_apply]
    apply sum_eq_zero
    intro i _
    rw [map_smul,WeightedC0.smul_apply]
    by_cases hl : h ≤ measure B A t i
    · exact mul_eq_zero_of_left (hx i hl) _
    have ht : t ≤ 1 := by cases side <;> simp [t,bottom]
    exact mul_eq_zero_of_right _ (hs t ht i y ((lt_of_not_ge hl).trans_le hy))
  cases side
  · exact hk
  · intro x hx
    have he : x = 0 := hx
    rw [he,map_zero,map_zero]

variable (hp : Projection C side h)

include hp in
lemma single_prior (ha : Agree A₀ (padicValSubring p).subtype D β H)
    (hh : h ≤ H) (ht : bottom side ≤ Fintype.card B) (i : J)
    (x : Letters B A (bottom side+1)) (hx : measure B A (bottom side+1) x = h) :
    Base.prior side (heights B A) h
      (C.proj (bottom side) (pack p _ (Model.edge (Sigil.shelves B) D β A (bottom side) i
        (unitVec ℂ_[p] x))) -
       C.D (bottom side) i (C.proj (bottom side+1) (basis p x))) := by
  have hq := hp.vanish _ (ha _ ht i x (hx.le.trans hh))
  rw [hx,map_sub,map_sub,sub_eq_zero] at hq
  rw [← hq,← C.proj_d,← map_sub]
  apply hp.prior
  intro y hy
  rw [WeightedC0.sub_apply,pack_apply,Sigil.portion_apply,sub_eq_zero]
  change h ≤ measure B A (bottom side) y at hy
  rcases hy.eq_or_lt with he | he
  · rw [ite_eq_left he.symm]
    exact Bounded.entry ((heights B A).finite _) (A₀.edge _ i) x y
  rw [ite_eq_right he.ne']
  exact ((A₀.edge _ i).lower x y (hx.trans_lt he)).symm

include hp in
lemma edge_prior (ha : Agree A₀ (padicValSubring p).subtype D β H)
    (hh : h ≤ H) (ht : bottom side ≤ Fintype.card B) (i : J)
    (x : Model.Dict (Sigil.shelves B) A ℂ_[p] (bottom side+1))
    (hx : Model.Pure (Model.weight (Sigil.shelves B) (bottom side+1)) h x) :
    Base.prior side (heights B A) h
      (C.proj (bottom side) (pack p _ (Model.edge (Sigil.shelves B) D β A (bottom side) i x)) -
       C.D (bottom side) i (C.proj (bottom side+1) (pack p _ x))) := by
  have he : x = ∑ z ∈ x.support, x z • unitVec ℂ_[p] z := by
    simp only [unitVec,Finsupp.smul_single,smul_eq_mul,mul_one]
    exact (Finsupp.sum_single x).symm
  intro y hy
  rw [he,map_sum,map_sum,map_sum,map_sum,map_sum,map_sum,← sum_sub_distrib,WeightedC0.sum_apply]
  apply sum_eq_zero
  intro z hz
  simp only [map_smul,pack_unit,← smul_sub,WeightedC0.smul_apply]
  exact mul_eq_zero_of_right _ (single_prior hp ha hh ht i z
    (hx z (Finsupp.mem_support_iff.mp hz)) y hy)


include hp in
theorem boundary_low (ha : Agree A₀ (padicValSubring p).subtype D β H)
    (hh : h ≤ H) (ht : bottom side ≤ Fintype.card B) (j : J)
    (y : Model.Chain (Sigil.shelves B) A (Rest j) ℂ_[p] (bottom side) 1)
    (hy : Model.Level (Sigil.shelves B) (bottom side) h 1 y) :
    Base.low C side j (heights B A) h
      (C.proj (bottom side) (pack p _ (Model.boundary (Sigil.shelves B)
        (restrict D j) (fun i => β i.val) (bottom side) 0 y ∅))) := by
  refine ⟨fun i => C.proj (bottom side+1) (pack p _ (y (insert i ∅))),?_⟩
  intro z hz
  rw [boundary_with _ _ _ _ _ _ (inferInstance : DecidableEq (Rest j))]
  rw [sdiff_empty,map_sum,map_sum,← sum_sub_distrib,WeightedC0.sum_apply]
  apply sum_eq_zero
  intro i _
  have hu : parity ℂ_[p] i ∅ = 1 := by simp [parity]
  rw [hu,one_smul]
  exact edge_prior hp ha hh ht i.val _ (hy.2 _) z hz

set_option maxHeartbeats 850000 in
include hp in
theorem layer (ha : Agree A₀ (padicValSubring p).subtype D β H)
    (hh : h ≤ H) (ht : bottom side ≤ Fintype.card B) (j : J) (a : J ≃ Fin m)
    {Y Z : Type} [AddCommGroup Y] [Module ℂ_[p] Y] [FiniteDimensional ℂ_[p] Y]
    [AddCommGroup Z] [Module ℂ_[p] Z] {b : ℕ}
    (f : Z →ₗ[ℂ_[p]] Y)
    (g : Y →ₗ[ℂ_[p]] Model.Dict (Sigil.shelves B) A ℂ_[p] (bottom side))
    (he : ∀ z, ∃ y : Model.Chain (Sigil.shelves B) A (Rest j) ℂ_[p] (bottom side) 1,
      Model.Level (Sigil.shelves B) (bottom side) h 1 y ∧
      Model.Vanishes (Sigil.shelves B) (bottom side)
        (g (f z) - Model.boundary (Sigil.shelves B) (restrict D j)
          (fun i => β i.val) (bottom side) 0 y ∅))
    (hl : ∀ x, measure B A (bottom side) x = h → ∃ y,
      C.proj (bottom side) (basis p x) = C.proj (bottom side) (pack p _ (g y)))
    (hb : Module.finrank ℂ_[p] (Y ⧸ f.range) ≤ b) :
    LayerCost (Base.columns C side j (heights B A) a H h)
      (Base.columns C side j (heights B A) a H (h+1)) b := by
  refine Base.cost C side j (heights B A) a hh f
    ((C.proj (bottom side)).toLinearMap.comp ((pack p _).comp g)) ?_ ?_ hb
  · intro z
    obtain ⟨y,hy,hz⟩ := he z
    have hq := hp.vanish _ hz
    rw [map_sub,map_sub,sub_eq_zero] at hq
    change Base.low _ _ _ _ _ (C.proj (bottom side) (pack p _ (g (f z))))
    rw [hq]
    exact boundary_low hp ha hh ht j y hy
  intro x hx
  obtain ⟨y,hy⟩ := hl x hx
  refine ⟨y,Base.prior.low _ _ _ _ ?_⟩
  change Base.prior _ _ _ (C.proj (bottom side) (basis p x) -
    C.proj (bottom side) (pack p _ (g y)))
  rw [hy,sub_self]
  exact fun _ _ => rfl

section Rows

open Fruit.Word

def rowPart (e : A ≃ Fin d ⊕ Fin k) (t : ℕ) (x : Model.Dict (Sigil.shelves B) A ℂ_[p] t) :=
  (Fintype.card (Slots.Rows d k) : ℂ_[p])⁻¹ • ∑ g : Slots.Rows d k,
    Slots.char ℂ_[p] g • Column.move (Sigil.shelves B) ℂ_[p] t (Slots.perm e g) x

def Character (C : Data p J (Letters B A)) (e : A ≃ Fin d ⊕ Fin k) (side : Bool) : Prop :=
  ∀ x : Letters B A (bottom side), C.proj (bottom side)
      (pack p _ (rowPart e (bottom side) (unitVec ℂ_[p] x))) =
    C.proj (bottom side) (basis p x)

theorem character_of_rows (e : A ≃ Fin d ⊕ Fin k)
    (hs : ∀ (g : Slots.Rows d k) (x : Letters B A (bottom side)),
      C.proj (bottom side) (Slots.char ℂ_[p] g •
        basis p (x.1 ∘ (Slots.perm e g).symm,x.2)) = C.proj (bottom side) (basis p x)) :
    Character C e side := by
  rintro ⟨w,v⟩
  have he (g : Slots.Rows d k) :
      C.proj (bottom side) (pack p _ (Slots.char ℂ_[p] g •
        Column.move (Sigil.shelves B) ℂ_[p] (bottom side) (Slots.perm e g)
          (unitVec ℂ_[p] (w,v)))) = C.proj (bottom side) (basis p (w,v)) := by
    rw [map_smul,unitVec,Column.move_single,pack,Finsupp.linearCombination_single,one_smul]
    exact hs g (w,v)
  rw [rowPart,map_smul,map_sum,map_smul,map_sum]
  simp only [he,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ_[p]]
  have hc : (Fintype.card (Slots.Rows d k) : ℂ_[p]) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  exact inv_smul_smul₀ hc _

end Rows

end Fruit.Nuclear.Cube.Bridge
end
end

/- WordColumn -/
section
open Equiv Finset Module Fruit.Thin.Ordered
open scoped Classical
noncomputable section
namespace Fruit.Word.Column
open Slots

variable {A B J K C D : Type} [Fintype A] [Fintype B] [Field K]
    {ε t h d k r : ℕ} (E : ℕ → Finset B) (e : A ≃ Fin d ⊕ Fin k)

section Quotient

variable {X U V : Type} [AddCommGroup X] [Module K X] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V]

variable (P : Module.End K X) (N : Submodule K X)

/-- Quotient inside the image, by the simultaneous vanishing conditions. -/
def Piece := (LinearMap.range P) ⧸ N.comap (LinearMap.range P).subtype

instance pieceGroup : AddCommGroup (Piece P N) :=
  inferInstanceAs (AddCommGroup ((LinearMap.range P) ⧸ N.comap (LinearMap.range P).subtype))

instance pieceModule : Module K (Piece P N) :=
  inferInstanceAs (Module K ((LinearMap.range P) ⧸ N.comap (LinearMap.range P).subtype))

def quotientMap : X →ₗ[K] Piece P N :=
  (N.comap (LinearMap.range P).subtype).mkQ.comp P.rangeRestrict

lemma quotientMap_onto : Function.Surjective (quotientMap P N) := by
  intro z
  let R := N.comap (LinearMap.range P).subtype
  obtain ⟨⟨y,x,hx⟩,hz⟩ := R.mkQ_surjective z
  exact ⟨x,(congrArg R.mkQ (show P.rangeRestrict x = ⟨y,⟨x,hx⟩⟩ from Subtype.ext hx)).trans hz⟩

instance finitePiece [FiniteDimensional K X] : FiniteDimensional K (Piece P N) :=
  FiniteDimensional.of_surjective (quotientMap P N) (quotientMap_onto P N)

lemma quotientMap_zero (x : X) : quotientMap P N x = 0 ↔ P x ∈ N := by
  exact Submodule.Quotient.mk_eq_zero (N.comap (LinearMap.range P).subtype)
    (x := P.rangeRestrict x)

lemma quotientMap_fixed (x : X) (hx : P (P x) = P x) :
    quotientMap P N (P x) = quotientMap P N x :=
  congrArg (N.comap (LinearMap.range P).subtype).mkQ (Subtype.ext hx)

def sameImage (q : X →ₗ[K] U) (F : X →ₗ[K] V) (hq : Function.Surjective q)
    (hf : ∀ x, q x = 0 ↔ F x = 0) : U ≃ₗ[K] LinearMap.range F := by
  have he : q.ker = F.ker := Submodule.ext fun x => hf x
  exact (q.quotKerEquivOfSurjective hq).symm.trans
    ((Submodule.quotEquivOfEq _ _ he).trans F.quotKerEquivRange)

end Quotient

def invisible (A K : Type) [Fintype A] [Field K] :
    ∀ n, Submodule K (Model.Dict E A K n)
  | 0 => (Words.saturatedRank A B K).ker
  | _+1 => ⊥

lemma invisible_iff {n : ℕ} (x : Model.Dict E A K n) :
    x ∈ invisible E A K n ↔ Model.Vanishes E n x := by
  cases n <;> rfl

def relations (A J K : Type) [Fintype A] [Field K] (ε h t : ℕ) :
    Submodule K (space E A J K ε h t) :=
  { carrier := {x | ∀ M, x.val M ∈ invisible E A K (ε+t)}
    zero_mem' := fun _ => zero_mem _, add_mem' := by
      intro x y hx hy M
      exact Submodule.add_mem _ (hx M) (hy M)
    smul_mem' := by
      intro a x hx M
      exact Submodule.smul_mem _ a (hx M) }

abbrev Y (J K : Type) [Field K] (ε h t : ℕ) :=
  Piece (K := K) (X := ↥(space E A J K ε h t))
    (project E e J K ε h t) (relations E A J K ε h t)

def classMap (J K : Type) [Field K] (ε h t : ℕ) :=
  quotientMap (K := K) (X := ↥(space E A J K ε h t))
    (project E e J K ε h t) (relations E A J K ε h t)

set_option maxHeartbeats 1200000 in
theorem classMap_surjective (J K : Type) [Field K] (ε h t : ℕ) :
    Function.Surjective (classMap E e J K ε h t) := by
  rw [classMap]
  exact quotientMap_onto _ _

lemma representatives (z : Y E e J K ε h t) : ∃ x, classMap E e J K ε h t x = z :=
  classMap_surjective E e J K ε h t z

theorem classMap_zero (x : space E A J K ε h t) :
    classMap E e J K ε h t x = 0 ↔
      ∀ M, Model.Vanishes E (ε+t) ((project E e J K ε h t x).val M) := by
  rw [classMap, quotientMap_zero]
  exact forall_congr' fun M => invisible_iff E ((project E e J K ε h t x).val M)

theorem classMap_ker {x : space E A J K ε h t}
    (hx : x ∈ LinearMap.ker (classMap E e J K ε h t)) (M : Finset J) :
    Model.Vanishes E (ε+t) ((project E e J K ε h t x).val M) :=
  (classMap_zero E e x).mp (LinearMap.mem_ker.mp hx) M

lemma positive_zero (ht : 0 < ε+t) (x : space E A J K ε h t) :
    classMap E e J K ε h t x = 0 ↔ project E e J K ε h t x = 0 := by
  have hv {n : ℕ} (hn : 0 < n) (u : Model.Dict E A K n) : Model.Vanishes E n u ↔ u = 0 := by
    cases n
    · omega
    · rfl
  rw [classMap_zero]
  constructor
  · intro he
    exact Subtype.ext (funext fun M => (hv ht _).mp (he M))
  · intro he M
    rw [he]
    exact (hv ht _).mpr rfl

def imageEquiv {V : Type} [AddCommGroup V] [Module K V]
    (F : space E A J K ε h t →ₗ[K] V)
    (hF : ∀ x, classMap E e J K ε h t x = 0 ↔ F x = 0) :
    Y E e J K ε h t ≃ₗ[K] LinearMap.range F := by
  exact sameImage (K := K) (X := ↥(space E A J K ε h t)) (U := Y E e J K ε h t)
    (classMap E e J K ε h t) F (classMap_surjective E e J K ε h t) hF

def positiveEquiv (J K : Type) [Field K] (h : ℕ) (ht : 0 < ε+t) :
    Y E e J K ε h t ≃ₗ[K] LinearMap.range (project E e J K ε h t) :=
  imageEquiv E e (V := ↥(space E A J K ε h t)) (project E e J K ε h t) (positive_zero E e ht)

variable [Fintype J] [LinearOrder A] [CharZero K]

set_option maxHeartbeats 1200000 in
lemma classMap_project (x : space E A J K ε h t) :
    classMap E e J K ε h t (project E e J K ε h t x) = classMap E e J K ε h t x := by
  rw [classMap]
  exact quotientMap_fixed _ _ _ (project_fix E e x)

lemma projected_representatives (z : Y E e J K ε h t) :
    ∃ x, project E e J K ε h t x = x ∧ classMap E e J K ε h t x = z := by
  obtain ⟨u,rfl⟩ := representatives E e z
  exact ⟨_,project_fix E e u,classMap_project E e u⟩

section Dimension

lemma masks_card (J : Type) [Fintype J] (t : ℕ) :
    Fintype.card (Masks J t) = (Fintype.card J).choose t := by
  change Fintype.card ↥(powersetCard t (univ : Finset J)) = _
  rw [Fintype.card_coe,card_powersetCard,card_univ]

variable (e : A ≃ Fin d ⊕ Fin (r-d)) (J K : Type) [Fintype J] [Field K] [CharZero K]

lemma dimension_of_split (hj : Fintype.card J = Fintype.card B)
    (ht : 0 < ε+t) (h : ℕ) [Fintype C] [Fintype D]
    (c : Model.Letter E (ε+t) ≃ C ⊕ D) (hc : ∀ u, shift (c u) = Model.offset E (ε+t) u)
    (h0 : Fintype.card C = Fintype.card B + 1 - (t+ε)) (h1 : Fintype.card D = t+ε-1) :
    Rank.layerTerm r (Fintype.card B) d ε h t = (finrank K (Y E e J K ε h t) : ℤ) := by
  let U : Signed K (Rows d (r-d)) (Positions E c A J h) := action K e False
  let L := coords E c hc A J K h
  have hL : L.toLinearMap.comp (project E e J K ε h t) = U.project.comp L.toLinearMap :=
    LinearMap.ext (coords_project E c hc e)
  rw [(positiveEquiv E e J K h ht).finrank_eq, ← L.finrank_map_eq, ← LinearMap.range_comp,
    hL, LinearMap.range_comp_of_range_eq_top _ L.range, U.project_range]
  unfold U
  rw [count, Rank.layerTerm_cells, Nat.cast_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [Nat.cast_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [Rank.layerCell, Rank.wedgeMultiplicity, Rank.symMultiplicity, masks_card, hj,
    Fintype.card_option, h0, h1, ite_eq_right (show t+ε ≠ 0 by omega), one_mul, and_true, ite_false]

lemma colors (n : ℕ) (hn : 0 < n) :
    ∃ c : Model.Letter E n ≃ Fin (Fintype.card B + 1 - n) ⊕ ↥(E n),
      ∀ u, shift (c u) = Model.offset E n u := by
  cases n with
  | zero => omega
  | succ n =>
    refine ⟨Equiv.refl _,?_⟩
    intro u
    cases u <;> simp [Model.offset,Rank.Line.generatorShift,shift,high]

theorem positive_dimension (hj : Fintype.card J = Fintype.card B)
    (ha : ε ≤ 1) (ht : t ≤ Fintype.card B) (hp : 0 < ε+t) (h : ℕ) :
    Rank.layerTerm r (Fintype.card B) d ε h t =
      (finrank K (Y (Sigil.shelves B) e J K ε h t) : ℤ) := by
  obtain ⟨c,hc⟩ := colors (Sigil.shelves B) (ε+t) hp
  refine dimension_of_split _ e J K hj hp h c hc ?_ ?_
  · rw [Fintype.card_fin, Nat.add_comm ε t]
  · rw [Fintype.card_coe, Sigil.shelves, Stage.shelf_card _ (by omega), Nat.add_comm ε t]

def GroundRank (B : Type) [Fintype B] (h : ℕ) : Prop :=
  Rank.layerTerm r (Fintype.card B) d 0 h 0 =
    (finrank K (Y (Sigil.shelves B) e J K 0 h 0) : ℤ)

theorem dimension (hj : Fintype.card J = Fintype.card B)
    (ha : ε ≤ 1) (hz : ε = 0 → GroundRank e J K B h) (t : ℕ) (ht : t ≤ Fintype.card B) :
    Rank.layerTerm r (Fintype.card B) d ε h t =
      (finrank K (Y (Sigil.shelves B) e J K ε h t) : ℤ) := by
  by_cases hp : 0 < ε+t
  · exact positive_dimension e J K hj ha ht hp h
  have he : ε = 0 := by omega
  have ht0 : t = 0 := by omega
  subst ε t
  exact hz rfl

end Dimension
end Fruit.Word.Column
end
end

/- WordBoundary -/
section
open Equiv Finset Module Fruit.Thin.Ordered Fruit.Rank.Tate
open scoped Classical
noncomputable section
namespace Fruit.Word.Column
open Slots

variable {A B J K : Type} [Fintype A] [Fintype B] [Field K]
    {ε t h d k r : ℕ} (E : ℕ → Finset B) (e : A ≃ Fin d ⊕ Fin k)

omit [Fintype A] in
lemma move_unit (n : ℕ) (π : Perm A) (w : A → Model.Letter E n)
    (v : Rank.Line.Mon B) :
    move E K n π (unitVec K (w,v)) = unitVec K (w ∘ π.symm,v) :=
  move_single E n π w v 1

lemma group_move (n : ℕ) (π : Perm A) (x : Model.Dict E A K n) (z : A → Model.Letter E n) :
    Model.group B K _ (move E K n π x) z = Model.group B K _ x (z ∘ π) := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero,Finsupp.zero_apply,Finsupp.zero_apply]
  | add x y hx hy => rw [map_add,map_add,map_add,Finsupp.add_apply,Finsupp.add_apply,hx,hy]
  | single z' a =>
    obtain ⟨w,v⟩ := z'
    have he : Finsupp.single (w,v) a = a • unitVec K (w,v) := by
      rw [unitVec,Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [he,map_smul,move_unit,map_smul,map_smul,Model.group_unit,Model.group_unit,
      Finsupp.smul_apply,Finsupp.smul_apply,Finsupp.single_apply,Finsupp.single_apply]
    have hi : w ∘ π.symm = z ↔ w = z ∘ π := by
      constructor
      · intro hu
        rw [← hu]
        simp [Function.comp_assoc]
      · intro hu
        rw [hu]
        simp [Function.comp_assoc]
    simp only [hi]

lemma move_lift (n : ℕ) (π : Perm A) (u : Model.Image E K n) (x : Model.Dict E A K (n+1)) :
    move E K n π (Model.lift E A n u x) =
      Model.lift E A n u (move E K (n+1) π x) := by
  suffices (move E K n π).comp (Model.lift E A n u) =
      (Model.lift E A n u).comp (move E K (n+1) π) from LinearMap.congr_fun this x
  apply linear_test
  rintro ⟨w,v⟩
  apply (Model.group B K _).injective
  apply Finsupp.ext
  intro z
  rw [LinearMap.comp_apply,LinearMap.comp_apply,group_move,move_unit,Model.lift_unit,
    Model.lift_unit]
  congr 1
  refine Fintype.prod_equiv π _ _ fun i => ?_
  simp only [Function.comp_apply,Equiv.symm_apply_apply]

variable (D : Model.Arrows E K J) (β : J → Kˣ)

lemma move_edge (n : ℕ) (π : Perm A) (i : J) (x : Model.Dict E A K (n+1)) :
    move E K n π (Model.edge E D β A n i x) =
      Model.edge E D β A n i (move E K (n+1) π x) := by
  simp only [Model.edge,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,move_lift]

variable [Fintype J] [LinearOrder J]

def Preserves (A : Type) [Fintype A] (ε h : ℕ) : Prop :=
  ∀ t, ∀ x : Model.Chain E A J K ε (t+1), Model.Level E ε h (t+1) x →
    Model.Level E ε h t (Model.boundary E D β ε t x)

def Square (A : Type) [Fintype A] (ε h : ℕ) : Prop :=
  ∀ t < Fintype.card B, ∀ x : Model.Chain E A J K ε (t+2), Model.Level E ε h (t+2) x →
    Model.Cycle E D β ε t (Model.boundary E D β ε (t+1) x)

variable {E D β} (H : Preserves E D β A ε h)

def lower (H : Preserves E D β A ε h) (t : ℕ) :
    space E A J K ε h (t+1) →ₗ[K] space E A J K ε h t :=
  (Model.boundary E D β ε t).restrict (fun x hx => H t x hx)

lemma lower_apply (x : space E A J K ε h (t+1)) :
    (lower H t x).val = Model.boundary E D β ε t x.val := rfl

lemma lower_act (π : Perm A) (x : space E A J K ε h (t+1)) :
    lower H t (act E J K ε h (t+1) π x) = act E J K ε h t π (lower H t x) := by
  apply Subtype.ext
  funext M
  change Model.boundary E D β ε t (fun N => move E K (ε+(t+1)) π (x.val N)) M =
    move E K (ε+t) π (Model.boundary E D β ε t x.val M)
  rw [Model.boundary_apply,Model.boundary_apply,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,move_edge]; rfl

lemma lower_project (x : space E A J K ε h (t+1)) :
    lower H t (project E e J K ε h (t+1) x) = project E e J K ε h t (lower H t x) := by
  rw [project_apply,project_apply,map_smul,map_sum]
  congr 1
  exact sum_congr rfl fun g _ => by rw [map_smul,lower_act]

/-- Differential on the projected layer, with the saturated test at the bottom. -/
def f (e : A ≃ Fin d ⊕ Fin k) (H : Preserves E D β A ε h) (t : ℕ) :
    Y E e J K ε h (t+1) →ₗ[K] Y E e J K ε h t :=
  LinearMap.liftOfSurjective (R := K) (M := ↥(space E A J K ε h (t+1)))
    (M₂ := Y E e J K ε h (t+1)) (M₃ := Y E e J K ε h t)
    (classMap_surjective E e J K ε h (t+1))
    ⟨(classMap E e J K ε h t).comp (lower H t), by
      intro x hx
      have hu := (positive_zero E e (ε := ε) (t := t+1) (by omega) x).mp (LinearMap.mem_ker.mp hx)
      rw [LinearMap.mem_ker,LinearMap.comp_apply,classMap_zero]
      intro M
      rw [← lower_project, hu, map_zero]
      exact (invisible_iff E _).mp (zero_mem _)⟩

lemma f_classMap (x : space E A J K ε h (t+1)) :
    f e H t (classMap E e J K ε h (t+1) x) = classMap E e J K ε h t (lower H t x) := by
  rw [f,LinearMap.equivOfSurjective_apply,LinearMap.comp_apply]

lemma f_zero (x : space E A J K ε h (t+1)) :
    f e H t (classMap E e J K ε h (t+1) x) = 0 ↔
      Model.Cycle E D β ε t (project E e J K ε h (t+1) x).val := by
  rw [f_classMap, classMap_zero, ← lower_project]
  rfl

theorem top (hj : Fintype.card J = Fintype.card B) : f e H (Fintype.card B) = 0 := by
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := representatives E e z
  have hx : x = 0 := Subtype.ext (Model.top_zero E (level E x) (by omega))
  rw [hx,map_zero,map_zero,LinearMap.zero_apply]

lemma image_in_kernel (hs : Square E D β A ε h) (ht : t < Fintype.card B) :
    LinearMap.range (f e H (t+1)) ≤ LinearMap.ker (f e H t) := by
  rintro _ ⟨z,rfl⟩
  obtain ⟨x,rfl⟩ := representatives E e z
  rw [LinearMap.mem_ker,f_classMap,f_zero,← lower_project,lower_apply]
  exact hs t ht _ (level E _)

variable [LinearOrder A] [CharZero K]

lemma kernel_in_image (he : Model.Exact E D β A ε h) (ht : t < Fintype.card B) :
    LinearMap.ker (f e H t) ≤ LinearMap.range (f e H (t+1)) := by
  intro z hz
  obtain ⟨x,rfl⟩ := representatives E e z
  rw [LinearMap.mem_ker,f_zero] at hz
  obtain ⟨y,hy,hyx⟩ := he t ht _ (level E _) hz
  refine ⟨classMap E e J K ε h (t+2) ⟨y,hy⟩,?_⟩
  have hu : lower H (t+1) ⟨y,hy⟩ = project E e J K ε h (t+1) x := Subtype.ext hyx
  rw [f_classMap,hu,classMap_project]

theorem exact_at (hs : Square E D β A ε h) (he : Model.Exact E D β A ε h)
    (t : ℕ) (ht : t < Fintype.card B) :
    LinearMap.ker (f e H t) = LinearMap.range (f e H (t+1)) :=
  le_antisymm (kernel_in_image e H he ht) (image_in_kernel e H hs ht)

variable (e : A ≃ Fin d ⊕ Fin (r-d))

theorem homology_bound {D : Model.Arrows (Sigil.shelves B) K J} (hj : Fintype.card J = Fintype.card B)
    (hr : Fintype.card B < r) (hd : d < Fintype.card B) (ha : ε ≤ 1)
    (H : Preserves (Sigil.shelves B) D β A ε h)
    (hs : Square (Sigil.shelves B) D β A ε h)
    (he : Model.Exact (Sigil.shelves B) D β A ε h)
    (hz : ε = 0 → GroundRank e J K B h) :
    finrank K (Y (Sigil.shelves B) e J K ε h 0 ⧸ LinearMap.range (f e H 0)) ≤
      Rank.columnBound r (Fintype.card B) d :=
  Rank.ordered_homology_bound (F := K) (V := Y (Sigil.shelves B) e J K ε h) hr hd ha (f e H) (top e H hj) (exact_at e H hs he)
    (dimension e J K hj ha hz)

end Fruit.Word.Column
end

open Finset Fruit.Thin.Ordered Fruit.Rank.Tate MvPolynomial
open scoped Classical
noncomputable section
namespace Fruit.Word.Column

variable {A B J K : Type} [Fintype A] [Fintype B] [Field K] [Fintype J] [LinearOrder J]
    {E : ℕ → Finset B} {D : Model.Arrows E K J} {ε h : ℕ}
    {a : B → K} {s : B → Kˣ} {ι : J ↪ Option B}

private lemma grouped {L : Type} (x : (L × Rank.Line.Mon B) →₀ K)
    (w : L) (v : Rank.Line.Mon B) :
    (Model.group B K L x w).coeff v = x (w,v) :=
  congrArg (fun u : Rank.Line.Mon B →₀ K => u v)
    ((basisMonomials (Option B) K).repr.apply_symm_apply (x.curry w))

private lemma tensor_term {t : ℕ} (u : Model.Image E K t)
    (hu : ∀ i, Model.Pure (Model.offset E t) (Model.offset E (t+1) i) (u i))
    (w : A → Model.Letter E (t+1)) (v : Rank.Line.Mon B) (z : A → Model.Letter E t)
    (I : Finset A) (m : Rank.Line.Mon B)
    (hm : (monomial v 1 * ∏ i ∈ I, Model.group B K _ (u (w i)) (z i)).coeff m ≠ 0) :
    (∑ i ∈ I, Model.offset E t (z i)) + m.degree =
      (∑ i ∈ I, Model.offset E (t+1) (w i)) + v.degree := by
  induction I using Finset.induction_on generalizing m with
  | empty =>
    rw [prod_empty,mul_one,coeff_monomial] at hm
    have he : v = m := by by_contra hn; exact hm (ite_eq_right hn)
    rw [he,sum_empty,sum_empty]
  | @insert i I hi ih =>
    rw [prod_insert hi,mul_left_comm,coeff_mul] at hm
    obtain ⟨⟨m₁,m₂⟩,hpair,hn⟩ := exists_ne_zero_of_sum_ne_zero hm
    have he : m₁ + m₂ = m := mem_antidiagonal.mp hpair
    have h₁ := left_ne_zero_of_mul hn
    rw [grouped] at h₁
    have hz : Model.offset E t (z i) + m₁.degree = Model.offset E (t+1) (w i) :=
      hu (w i) _ h₁
    have hs := ih m₂ (right_ne_zero_of_mul hn)
    rw [sum_insert hi,sum_insert hi,← he,map_add]
    omega

private lemma lift_pure {t : ℕ} (u : Model.Image E K t)
    (hu : ∀ i, Model.Pure (Model.offset E t) (Model.offset E (t+1) i) (u i))
    {x : Model.Dict E A K (t+1)} (hx : Model.Pure (Model.weight E (t+1)) h x) :
    Model.Pure (Model.weight E t) h (Model.lift E A t u x) := by
  rintro ⟨z,m⟩ hm
  have he : x = ∑ i ∈ x.support, Finsupp.single i (x i) := (Finsupp.sum_single x).symm
  rw [he,map_sum,Finsupp.finsetSum_apply] at hm
  obtain ⟨⟨w,v⟩,hi,hn⟩ := exists_ne_zero_of_sum_ne_zero hm
  have hs : Finsupp.single (w,v) (x (w,v)) = x (w,v) • unitVec K (w,v) := by
    rw [unitVec,Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [hs,map_smul,Finsupp.smul_apply,smul_eq_mul] at hn
  have hz := right_ne_zero_of_mul hn
  rw [← grouped,Model.lift_unit] at hz
  exact (tensor_term u hu w v z univ m hz).trans (hx (w,v) (Finsupp.mem_support_iff.mp hi))

omit [Fintype J] [LinearOrder J] in
private lemma edge_level (hc : Model.Correct E a s ι D) (β : J → Kˣ)
    {t : ℕ} (ht : t ≤ Fintype.card B) (i : J)
    {x : Model.Dict E A K (t+1)} (hx : Model.Pure (Model.weight E (t+1)) h x) :
    Model.Pure (Model.weight E t) h (Model.edge E D β A t i x) := by
  intro z hz
  by_cases hu : Model.lift E A t (D.unit t) x z = 0
  · refine lift_pure (D.column t i) (fun l => ((hc t ht).2 i l).1) hx z fun hf => hz ?_
    rw [Model.edge,LinearMap.sub_apply,LinearMap.smul_apply,Finsupp.sub_apply,
      Finsupp.smul_apply,hu,hf,smul_zero,sub_zero]
  exact lift_pure (D.unit t) (fun l => ((hc t ht).1 l).1) hx z hu

/-- The zero chain above the top removes any degree requirement on later arrows. -/
theorem preserves (A : Type) [Fintype A] (β : J → Kˣ) (h : ℕ)
    (hj : Fintype.card J = Fintype.card B) (ha : ε ≤ 1) (hc : Model.Correct E a s ι D) :
    Preserves E D β A ε h := by
  intro t x hx
  constructor
  · intro M hm
    rw [Model.boundary_apply]
    refine sum_eq_zero fun i hi => ?_
    have hn : (insert i M).card ≠ t+1 := by
      rw [card_insert_of_notMem (mem_sdiff.mp hi).2]
      exact fun he => hm (Nat.succ.inj he)
    rw [hx.1 _ hn,map_zero,smul_zero]
  intro M
  by_cases ht : t < Fintype.card B
  · intro z hz
    rw [Model.boundary_apply,Finsupp.finsetSum_apply] at hz
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hz
    rw [Finsupp.smul_apply,smul_eq_mul] at hi
    exact edge_level hc β (t := ε+t) (by omega) i (hx.2 (insert i M)) z
      (right_ne_zero_of_mul hi)
  rw [Model.top_zero E hx (by omega),map_zero]
  exact fun _ hn => (hn rfl).elim

end Fruit.Word.Column
end
end

/- WordGround -/
section
open Dwork Finset Module Fruit.Thin.Ordered Fruit.Fiber Fruit.Silent.Tate
open scoped Classical
noncomputable section
namespace Fruit.Word.Column
open Slots

variable {p : ℕ} [Fact p.Prime] {A B J : Type} [Fintype A] [Fintype B]
    {d k r h : ℕ} (E : ℕ → Finset B) (e : A ≃ Fin d ⊕ Fin k)

private lemma include_apply (x : Words.Coeff A J ℂ_[p]) (z : (A → J) × (J →₀ ℕ)) :
    Shell.includeWord p A J x z = x z := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,WeightedC0.add_apply,hx,hy,Finsupp.add_apply]
  | single w a =>
    obtain ⟨e,m⟩ := w
    obtain ⟨f,u⟩ := z
    rw [Shell.includeWord,Finsupp.linearCombination_single,WeightedC0.smul_apply,Silent.Tate.basis_apply,
      Finsupp.single_apply]
    simp [mul_ite,eq_comm]

lemma shell_zero (x : Words.Coeff A (Option B) ℂ_[p]) :
    Shell.P p A none (Shell.includeWord p A (Option B) x) = 0 ↔
      Words.saturatedRank A B ℂ_[p] x = 0 := by
  let L := Words.assemble A (Option B) ℂ_[p]
  let F := Shell.evaluate p A (Option B)
  have inj : Function.Injective F := by
    intro y z hy
    apply L.symm.injective
    apply Finsupp.ext
    intro i
    rw [← include_apply,← include_apply]
    exact DFunLike.congr_fun hy i
  have hu : Shell.includeWord p A (Option B) x = Shell.evaluate p A (Option B) (L x) := by
    rw [Shell.evaluate,LinearMap.comp_apply,LinearEquiv.coe_coe]
    exact congrArg _ (L.symm_apply_apply x).symm
  rw [Shell.P_zero,hu,Shell.W_evaluate]
  exact ⟨fun he => inj (he.trans (map_zero F).symm),
    fun he => (congrArg F he).trans (map_zero F)⟩

def input (J : Type) (p : ℕ) [Fact p.Prime] (h : ℕ) :
    space E A J ℂ_[p] 0 h 0 →ₗ[ℂ_[p]] Shell.Space p A (Option B) :=
  (Shell.includeWord p A (Option B)).comp ((LinearMap.proj (∅ : Finset J)).comp
    (space E A J ℂ_[p] 0 h 0).subtype)

lemma input_apply (x : space E A J ℂ_[p] 0 h 0) :
    input E J p h x = Shell.includeWord p A (Option B) (x.val ∅) := rfl

lemma weight_zero (w : A → Model.Letter E 0) : Model.weight E 0 w = 0 := by
  simp [Model.weight,Model.offset]

lemma input_fixed (x : space E A J ℂ_[p] 0 h 0) :
    Shell.layer p Shell.degree h (input E J p h x) = input E J p h x := by
  apply WeightedC0.ext
  intro i
  rw [Shell.layer_apply,input_apply,include_apply]
  by_cases hi : x.val ∅ i = 0
  · rw [hi,ite_self]
  have hs := (level E x).2 ∅ i hi
  change Model.weight E 0 i.1 + i.2.degree = h at hs
  rw [weight_zero,zero_add] at hs
  exact ite_eq_left hs

lemma input_onto (J : Type) (h : ℕ) (x : Shell.Space p A (Option B)) :
    ∃ y, input E J p h y = Shell.layer p Shell.degree h x := by
  let z := Shell.layer p Shell.degree h x
  let s := Shell.finite_degree (E := A → Option B) (J := Option B) h
  let u : Words.Coeff A (Option B) ℂ_[p] := Finsupp.onFinset s.toFinset z (by
    intro i hi
    rw [Set.Finite.mem_toFinset]
    by_contra hn
    exact hi ((Shell.layer_apply _ _ x i).trans (ite_eq_right hn)))
  have hu : Model.Pure (Model.weight E 0) h u := by
    intro i hi
    rw [weight_zero,zero_add]
    exact (Set.Finite.mem_toFinset s).mp (show i ∈ s.toFinset from by
      by_contra hn
      have he : Shell.degree i ≠ h := fun hm => hn ((Set.Finite.mem_toFinset s).mpr hm)
      exact hi ((Shell.layer_apply _ _ x i).trans (ite_eq_right he)))
  refine ⟨⟨Pi.single ∅ u,?_⟩,?_⟩
  · constructor
    · intro M hm
      exact Pi.single_eq_of_ne (fun he => hm (by rw [he,card_empty])) _
    · intro M
      by_cases hm : M = ∅
      · rw [hm,Pi.single_eq_same]
        exact hu
      rw [Pi.single_eq_of_ne hm]
      exact fun _ hn => (hn rfl).elim
  · rw [input_apply]
    change Shell.includeWord p A (Option B) ((Pi.single ∅ u : Finset J → _) ∅) = z
    rw [Pi.single_eq_same]
    apply WeightedC0.ext
    exact fun i => include_apply u i

def rowMean (p : ℕ) [Fact p.Prime] (L : Type) : Operator p (A → L) L :=
  Nuclear.average (fun g => char ℂ_[p] g • reorder (perm e g))

omit [Fintype A] in
lemma include_move (π : Equiv.Perm A) (x : Model.Dict E A ℂ_[p] 0) :
    Shell.includeWord p A (Option B) (move E ℂ_[p] 0 π x) =
      reorder π (Shell.includeWord p A (Option B) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | single w a =>
    obtain ⟨w,v⟩ := w
    rw [move_single,Shell.includeWord,Finsupp.linearCombination_single,
      Finsupp.linearCombination_single,map_smul,reorder_basis]

lemma input_project (x : space E A J ℂ_[p] 0 h 0) :
    input E J p h (project E e J ℂ_[p] 0 h 0 x) =
      rowMean e p (Option B) (input E J p h x) := by
  rw [input_apply,input_apply,project_at,rowMean,Nuclear.average_apply,map_smul,map_sum]
  congr 1
  refine sum_congr rfl fun g _ => ?_
  rw [map_smul,smul_apply]
  exact congrArg (char ℂ_[p] g • ·) (include_move E (perm e g) (x.val ∅))

/-- The shell image at one height, in the order layer, character, saturation. -/
def shellImage (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] (h : ℕ) :
    Submodule ℂ_[p] (Shell.Space p A (Option B)) :=
  LinearMap.range ((Shell.P p A none).comp ((rowMean e p (Option B)).comp
    (Shell.layer p Shell.degree h))).toLinearMap

def observe (J : Type) (p : ℕ) [Fact p.Prime] (h : ℕ) :
    space E A J ℂ_[p] 0 h 0 →ₗ[ℂ_[p]] Shell.Space p A (Option B) :=
  (Shell.P p A none).toLinearMap.comp ((input E J p h).comp (project E e J ℂ_[p] 0 h 0))

lemma observe_apply (x : space E A J ℂ_[p] 0 h 0) :
    observe E e J p h x = Shell.P p A none (rowMean e p (Option B) (input E J p h x)) := by
  rw [← input_project]
  rfl

lemma observe_kernel (x : space E A J ℂ_[p] 0 h 0) :
    classMap E e J ℂ_[p] 0 h 0 x = 0 ↔ observe E e J p h x = 0 := by
  rw [classMap_zero]
  let y := project E e J ℂ_[p] 0 h 0 x
  change (∀ M, Words.saturatedRank A B ℂ_[p] (y.val M) = 0) ↔
    Shell.P p A none (Shell.includeWord p A (Option B) (y.val ∅)) = 0
  rw [shell_zero]
  refine ⟨fun H => H ∅,fun H M => ?_⟩
  by_cases hm : M = ∅
  · exact hm.symm ▸ H
  rw [(level E y).1 M (fun hu => hm (card_eq_zero.mp hu)),map_zero]

theorem observe_range (J : Type) (p : ℕ) [Fact p.Prime] (h : ℕ) :
    LinearMap.range (observe E e J p h) = shellImage e p B h := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    refine ⟨input E J p h x,?_⟩
    change Shell.P p A none (rowMean e p (Option B)
      (Shell.layer p Shell.degree h (input E J p h x))) = _
    rw [observe_apply,input_fixed]
  · rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := input_onto E J h x
    refine ⟨y,?_⟩
    rw [observe_apply,hy]
    rfl

theorem ground_finrank (J : Type) (p : ℕ) [Fact p.Prime] (h : ℕ) :
    finrank ℂ_[p] (Y E e J ℂ_[p] 0 h 0) = finrank ℂ_[p] (shellImage e p B h) := by
  rw [(imageEquiv E e (observe E e J p h) (observe_kernel E e)).finrank_eq,observe_range]

theorem ground_of_shell (e : A ≃ Fin d ⊕ Fin (r-d)) (J : Type) (p : ℕ) [Fact p.Prime]
    (hdim : (finrank ℂ_[p] (shellImage e p B h) : ℤ) =
      Rank.layerTerm r (Fintype.card B) d 0 h 0) :
    GroundRank e J ℂ_[p] B h := by
  rw [GroundRank,ground_finrank,hdim]

end Fruit.Word.Column
end
end

/- WordCube -/
section
open Dwork Finset Fruit.Thin.Ordered.Slices Fruit.Rank
open scoped Classical
noncomputable section
namespace Fruit.Word.Column

variable {I J L K : Type} [Field K]

section Block
variable [Fintype I] [Fintype J] [Fintype L]
    {w : I → ℕ} {v : J → ℕ} {u : L → ℕ} {D : Matrix J I K} {E : Matrix L J K}

lemma block_square (hd : Lower w v D) (he : Lower v u E) (hz : E * D = 0)
    (h : ℕ) (x : Fruit.Thin.Ordered.Slices.level w h → K) :
    (block v u E h).mulVecLin ((block w v D h).mulVecLin x) = 0 := by
  have ht : block v u E h * block w v D h = 0 := by
    ext l i
    have hi : w i.val = h := (mem_filter.mp i.property).2
    have hv : Below v (h+1) (fun j => D j i.val) :=
      fun j hj => hd j _ (by omega)
    have hu := he.at_level hv l
    exact hu.symm.trans (congrArg (fun M : Matrix L I K => M l.val i.val) hz)
  rw [← LinearMap.comp_apply,← Matrix.mulVecLin_mul,ht,Matrix.mulVecLin_apply,Matrix.zero_mulVec]

end Block

variable {p H : ℕ} [Fact p.Prime] (U : Cut I H) (V : Cut J H) (W : Cut L H)
    (D : Tate.Lattice p I →ₗ[padicValSubring p] Tate.Lattice p J)
    (E : Tate.Lattice p J →ₗ[padicValSubring p] Tate.Lattice p L)

theorem symbol_square (φ : padicValSubring p →+* K)
    (hd : Tate.Lower U.height V.height D) (he : Tate.Lower V.height W.height E)
    (hz : E.comp D = 0) (h : ℕ) (x : Fruit.Thin.Ordered.Slices.level U.weight h → K) :
    (block V.weight W.weight ((V.matrix W E).map φ) h).mulVecLin
      ((block U.weight V.weight ((U.matrix V D).map φ) h).mulVecLin x) = 0 := by
  refine block_square ?_ ?_ ?_ h x
  · intro j i hij
    exact (congrArg φ (hd i.val j.val hij)).trans (map_zero φ)
  · intro l j hjl
    exact (congrArg φ (he j.val l.val hjl)).trans (map_zero φ)
  have hm : V.matrix W E * U.matrix V D = 0 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,map_zero]
    exact LinearMap.ext (U.square V W D E hd he hz)
  rw [← Matrix.map_mul,hm]
  ext i j
  exact map_zero φ

end Fruit.Word.Column
end

open Dwork Finset Module Fruit.Thin.Ordered Fruit.Nuclear.Cube Fruit.Nuclear.Cube.Bridge
open scoped Classical
noncomputable section
namespace Fruit.Word.Column

variable {A B J K : Type} [Fintype A] [Fintype B] [Fintype J] [LinearOrder J] [Field K]
    {p d r H h t : ℕ} [Fact p.Prime] {side : Bool} {C : Data p J (Letters B A)}
    {A₀ : Integral C (heights B A)} {φ : padicValSubring p →+* K}
    {D : Model.Arrows (Sigil.shelves B) K J} {β : J → Kˣ}

theorem bridge_square (A₀ : Integral C (heights B A)) (φ : padicValSubring p →+* K)
    (side : Bool) (t H h : ℕ) (v : Bridge.Layer B A J K side (t+2) H h) :
    symbol A₀ φ side t H h (symbol A₀ φ side (t+1) H h v) = 0 :=
  symbol_square ((heights B A).initial J side (t+2) H)
    ((heights B A).initial J side (t+1) H) ((heights B A).initial J side t H)
    (A₀.matrix side (t+1)) (A₀.matrix side t) φ (A₀.lower side (t+1))
    (A₀.lower side t) (A₀.square side t) h v

lemma decode_exists (j : J) (hh : h ≤ H)
    (x : Model.Chain (Sigil.shelves B) A (Rest j) K (bottom side) t)
    (hx : Model.Level (Sigil.shelves B) (bottom side) h t x) :
    ∃ v : Bridge.Layer B A J K side (bottom side+t) H h, decode (k := t) v j = x := by
  let y : Chains B A J K side t := Pi.single j x
  have hy : ∀ i, Model.Level (Sigil.shelves B) (bottom side) h t (y i) := by
    intro i
    by_cases hi : i = j
    · subst i
      simpa only [y,Pi.single_eq_same] using hx
    rw [show y i = 0 from Pi.single_eq_of_ne hi _]
    exact ⟨fun _ _ => rfl,fun _ _ hz => (hz rfl).elim⟩
  exact ⟨encode y H h,by rw [decode_encode y hh hy]; exact Pi.single_eq_same _ _⟩

set_option maxHeartbeats 700000 in
theorem square_of_agree (hc : Fintype.card J = Fintype.card B + 1)
    (ha : Agree A₀ φ D β H) (hh : h ≤ H) (side : Bool) (j : J) :
    Square (Sigil.shelves B) (restrict D j) (fun i => β i.val) A (bottom side) h := by
  intro t _ x hx
  obtain ⟨v,rfl⟩ := decode_exists (side := side) (t := t+2) j hh x hx
  have hp := Bridge.positive (side := side) (k := t+1) hc ha hh (by omega) v j
  rw [← hp]
  exact Bridge.cycle (side := side) (k := t) hc ha hh
    (symbol A₀ φ side (bottom side+(t+1)) H h v)
    (bridge_square A₀ φ side (bottom side+t) H h v) j

variable {a : B → K} {s : B → Kˣ} {ι : J ↪ Option B}

theorem preserves_rest (A : Type) [Fintype A] (β : J → Kˣ) (h : ℕ)
    (hc : Fintype.card J = Fintype.card B + 1)
    (hd : Model.Correct (Sigil.shelves B) a s ι D) (side : Bool) (j : J) :
    Preserves (Sigil.shelves B) (restrict D j) (fun i => β i.val) A (bottom side) h :=
  preserves A (fun i : Rest j => β i.val) h (card_rest hc j)
    (by cases side <;> simp [bottom]) (correct_restrict hd j)

variable [LinearOrder A] [CharZero K] (e : A ≃ Fin d ⊕ Fin (r-d))

theorem deleted_bound (hc : Fintype.card J = Fintype.card B + 1)
    (hr : Fintype.card B < r) (hd : d < Fintype.card B)
    (hu : Model.Correct (Sigil.shelves B) a s ι D)
    (ha : Agree A₀ φ D β H) (he : ExactAt D β A side H) (hh : h ≤ H) (j : J)
    (hz : bottom side = 0 → GroundRank e (Rest j) K B h) :
    finrank K (Y (Sigil.shelves B) e (Rest j) K (bottom side) h 0 ⧸
      LinearMap.range (f e (preserves_rest A β h hc hu side j) 0)) ≤
      Rank.columnBound r (Fintype.card B) d :=
  homology_bound e (card_rest hc j) hr hd (by cases side <;> simp [bottom])
    (preserves_rest A β h hc hu side j)
    (square_of_agree hc ha hh side j) (he j h hh) hz

end Fruit.Word.Column
end
end

/- NuclearCubeBridgeWord -/
section
open Dwork Finset Fruit.Rank.Tate Fruit.Thin.Ordered Fruit.Word
open scoped Classical
noncomputable section
namespace Fruit.Nuclear.Cube.Bridge

variable {A B J : Type} [Fintype A] [Fintype B]
    {p : ℕ} [Fact p.Prime] {side : Bool} {d k H h r m : ℕ}

variable [Fintype J] [LinearOrder J] {C : Data p J (Letters B A)}

section Representatives

variable (e : A ≃ Fin d ⊕ Fin k) (L : Type)

/- Take the empty-face component after applying the character.
   The actual projector kills precisely the ambiguity needed here. -/
def observation (C : Data p J (Letters B A)) (side : Bool) (h : ℕ) :
    Column.space (Sigil.shelves B) A L ℂ_[p] (bottom side) h 0 →ₗ[ℂ_[p]]
      Ball p (Letters B A (bottom side)) :=
  (C.proj (bottom side)).toLinearMap.comp ((pack p _).comp
    ((LinearMap.proj (∅ : Finset L)).comp
      ((Column.space (Sigil.shelves B) A L ℂ_[p] (bottom side) h 0).subtype.comp
        (Column.project (Sigil.shelves B) e L ℂ_[p] (bottom side) h 0))))

lemma Projection.observation_kernel (hp : Projection C side h) :
    (Column.classMap (Sigil.shelves B) e L ℂ_[p] (bottom side) h 0).ker ≤
      (observation e L C side h).ker := by
  intro x hx
  exact hp.vanish _ (Column.classMap_ker (Sigil.shelves B) e hx ∅)

theorem descent {K U V W : Type} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (q : U →ₗ[K] V) (g : U →ₗ[K] W)
    (hq : Function.Surjective q) (hg : q.ker ≤ g.ker) :
    ∃ G : V →ₗ[K] W, ∀ x, G (q x) = g x :=
  ⟨LinearMap.liftOfSurjective hq ⟨g,hg⟩,fun x =>
    LinearMap.equivOfSurjective_apply (m := x) hq hg⟩

set_option maxHeartbeats 900000 in
lemma Projection.descend (hp : Projection C side h) :
    ∃ G : Column.Y (Sigil.shelves B) e L ℂ_[p] (bottom side) h 0 →ₗ[ℂ_[p]]
      Ball p (Letters B A (bottom side)), ∀ x,
        G (Column.classMap (Sigil.shelves B) e L ℂ_[p] (bottom side) h 0 x) =
          observation e L C side h x :=
  descent (K := ℂ_[p])
    (U := ↥(Column.space (Sigil.shelves B) A L ℂ_[p] (bottom side) h 0))
    (V := Column.Y (Sigil.shelves B) e L ℂ_[p] (bottom side) h 0)
    (W := Ball p (Letters B A (bottom side)))
    (Column.classMap (Sigil.shelves B) e L ℂ_[p] (bottom side) h 0)
    (observation e L C side h)
    (Column.classMap_surjective (Sigil.shelves B) e L ℂ_[p] (bottom side) h 0)
    (hp.observation_kernel e L)

def Projection.factor (hp : Projection C side h) :
    Column.Y (Sigil.shelves B) e L ℂ_[p] (bottom side) h 0 →ₗ[ℂ_[p]]
      Ball p (Letters B A (bottom side)) :=
  (hp.descend e L).choose

lemma Projection.factor_map (hp : Projection C side h)
    (x : Column.space (Sigil.shelves B) A L ℂ_[p] (bottom side) h 0) :
    hp.factor e L (Column.classMap (Sigil.shelves B) e L ℂ_[p] (bottom side) h 0 x) =
      C.proj (bottom side) (pack p _
        ((Column.project (Sigil.shelves B) e L ℂ_[p] (bottom side) h 0 x).val ∅)) := by
  rw [factor]
  exact (hp.descend e L).choose_spec x

def singleton (side : Bool) (x : Letters B A (bottom side))
    (hx : measure B A (bottom side) x = h) :
    Column.space (Sigil.shelves B) A L ℂ_[p] (bottom side) h 0 := by
  refine ⟨fun M => if M = ∅ then unitVec ℂ_[p] x else 0,?_,?_⟩
  · intro M hM
    exact ite_eq_right (fun he => hM (by rw [he,card_empty]))
  intro M z hz
  change (if M = ∅ then unitVec ℂ_[p] x else 0) z ≠ 0 at hz
  by_cases hm : M = ∅
  · rw [ite_eq_left hm] at hz
    have he : z = x := by
      by_contra hn
      exact hz (Finsupp.single_eq_of_ne hn)
    subst z
    exact hx
  rw [ite_eq_right hm,Finsupp.zero_apply] at hz
  exact (hz rfl).elim

set_option maxHeartbeats 800000 in
theorem Projection.hits (hp : Projection C side h) (hχ : Character C e side)
    (x : Letters B A (bottom side)) (hx : measure B A (bottom side) x = h) :
    ∃ y, hp.factor e L y = C.proj (bottom side) (basis p x) := by
  let z := singleton (p := p) L side x hx
  refine ⟨Column.classMap (Sigil.shelves B) e L ℂ_[p] (bottom side) h 0 z,?_⟩
  rw [hp.factor_map,Column.project_at]
  have hz : z.val ∅ = unitVec ℂ_[p] x := by simp only [z,singleton,ite_true]
  rw [hz]
  exact hχ x

end Representatives

variable {A₀ : Integral C (heights B A)} {D : Model.Arrows (Sigil.shelves B) ℂ_[p] J}
    {β : J → ℂ_[p]ˣ}

set_option maxHeartbeats 900000 in
theorem Projection.boundaries (hp : Projection C side h) (e : A ≃ Fin d ⊕ Fin k)
    (ha : Agree A₀ (padicValSubring p).subtype D β H)
    (hh : h ≤ H) (ht : bottom side ≤ Fintype.card B) (j : J)
    (hs : Column.Preserves (Sigil.shelves B) (restrict D j) (fun i => β i.val) A (bottom side) h)
    (z : Column.Y (Sigil.shelves B) e (Rest j) ℂ_[p] (bottom side) h 1) :
    Base.low C side j (heights B A) h (hp.factor e (Rest j) (Column.f e hs 0 z)) := by
  obtain ⟨x,rfl⟩ := Column.representatives (Sigil.shelves B) e z
  rw [Column.f_classMap,hp.factor_map,← Column.lower_project,Column.lower_apply]
  exact boundary_low hp ha hh ht j _ (Column.level (Sigil.shelves B)
    (Column.project (Sigil.shelves B) e (Rest j) ℂ_[p] (bottom side) h 1 x))

set_option maxHeartbeats 1000000 in
theorem cost_of_word (e : A ≃ Fin d ⊕ Fin k) (a : J ≃ Fin m)
    (ha : Agree A₀ (padicValSubring p).subtype D β H)
    (hh : h ≤ H) (ht : bottom side ≤ Fintype.card B) (j : J)
    (hp : Projection C side h) (hχ : Character C e side)
    (hs : Column.Preserves (Sigil.shelves B) (restrict D j) (fun i => β i.val) A (bottom side) h)
    {b : ℕ} (hb : Module.finrank ℂ_[p]
      (Column.Y (Sigil.shelves B) e (Rest j) ℂ_[p] (bottom side) h 0 ⧸
        LinearMap.range (Column.f e hs 0)) ≤ b) :
    LayerCost (Base.columns C side j (heights B A) a H h)
      (Base.columns C side j (heights B A) a H (h+1)) b := by
  refine Base.cost C side j (heights B A) a hh (Column.f e hs 0)
    (hp.factor e (Rest j)) (hp.boundaries e ha hh ht j hs) ?_ hb
  intro x hx
  obtain ⟨y,hy⟩ := hp.hits e (Rest j) hχ x hx
  refine ⟨y,Base.prior.low _ _ _ _ ?_⟩
  rw [hy,sub_self]
  exact fun _ _ => rfl

variable [LinearOrder A] {α : B → ℂ_[p]} {s : B → ℂ_[p]ˣ} {ι : J ↪ Option B}
    (e : A ≃ Fin d ⊕ Fin (r-d)) (a : J ≃ Fin m)

set_option maxHeartbeats 1200000 in
theorem layers (hc : Fintype.card J = Fintype.card B + 1)
    (hr : Fintype.card B < r) (hd : d < Fintype.card B)
    (hu : Model.Correct (Sigil.shelves B) α s ι D)
    (ha : Agree A₀ (padicValSubring p).subtype D β (r-m+1))
    (he : ExactAt D β A side (r-m+1))
    (hp : ∀ h ≤ r-m+1, Projection C side h) (hχ : Character C e side)
    (hz : ∀ j : J, ∀ h ≤ r-m+1, bottom side = 0 →
      Column.GroundRank e (Rest j) ℂ_[p] B h) :
    Transport.Layers C (heights B A) side a r d := by
  have hm := (Fintype.card_congr a).trans (Fintype.card_fin m)
  have ht : bottom side ≤ Fintype.card B := by
    have h1 : bottom side ≤ 1 := by cases side <;> simp [bottom]
    omega
  apply Base.layers
  intro j h hh
  have hb := Column.deleted_bound e hc hr hd hu ha he hh j (hz j h hh)
  rw [show m-1 = Fintype.card B by omega]
  exact cost_of_word e a ha hh ht j (hp h hh) hχ
    (Column.preserves_rest A β h hc hu side j) hb

theorem layers_of_shell (hc : Fintype.card J = Fintype.card B + 1)
    (hr : Fintype.card B < r) (hd : d < Fintype.card B)
    (hu : Model.Correct (Sigil.shelves B) α s ι D)
    (ha : Agree A₀ (padicValSubring p).subtype D β (r-m+1))
    (he : ExactAt D β A side (r-m+1))
    (hp : ∀ h ≤ r-m+1, Projection C side h) (hχ : Character C e side)
    (hz : ∀ h ≤ r-m+1, bottom side = 0 →
      (Module.finrank ℂ_[p] (Column.shellImage e p B h) : ℤ) =
        Rank.layerTerm r (Fintype.card B) d 0 h 0) :
    Transport.Layers C (heights B A) side a r d :=
  layers e a hc hr hd hu ha he hp hχ fun j h hh h0 =>
    Column.ground_of_shell e (Rest j) p (hz h hh h0)

end Fruit.Nuclear.Cube.Bridge
end
end
