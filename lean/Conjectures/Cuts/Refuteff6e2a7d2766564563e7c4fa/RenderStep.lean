import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Render
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.GridStep
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.TranslateSupply

/-! Turn selected grids and ordinary joints into a filled grid.
Exits reserved by the grid selection are consumed as sources of the
ordinary joints. Cross checks against the old labels only concern the
fresh sources and the final endpoints. -/

namespace GN06

open Finset Segments Reuse ReuseRows ReuseBridge Intersections GridBatch

noncomputable section
open scoped Classical

variable {ι : Type*} {S : Segment} {s b j k R lower δ m : ℕ} {K : Vec}
  {I : Finset ι} {t : ι → Bits → ℕ} {X : ι → Fin (dimension s) → ℤ} {B : ι → ℤ}
  {u v : ℕ → ℕ} {C₀ C : ℕ → Row.Slot → ℕ} {r : ℕ → Row}
  {U : Finset ℕ} {P : Layout}

theorem GridBatch.Chosen.allInterior (h : Chosen S s K R lower δ U I X B) :
    AllInterior S K I X B :=
  fun i hi => (h.safe i hi).interior

namespace ReuseRows

/-- Only free rows used as sources and middle centers of ordinary
joints are new. The last free row is kept separate as the final pair. -/
def fresh (I : Finset ι) (t : ι → Bits → ℕ) (s m : ℕ)
    (u v : ℕ → ℕ) (C₀ : ℕ → Row.Slot → ℕ) : Finset ℕ :=
  let J := range m \ covered I t s
  ((J \ windows I t s (2^s+1)).biUnion fun i => pair (u i) (v i)) ∪
    J.biUnion fun i => univ.image (Row.middle (C₀ i))

theorem source_mem_iff {J : Finset ℕ} {x : ℕ} :
    x ∈ (Row.collected S r C J).image Prod.fst ↔
      ∃ i ∈ J, ∃ e, x = Row.source S (r i) e ∨ x = Row.middle (C i) e := by
  constructor
  · intro hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨e,_,rfl⟩ := mem_image.mp hp
      exact ⟨i,hi,e,Or.inl rfl⟩
    · obtain ⟨e,_,rfl⟩ := mem_image.mp hp
      exact ⟨i,hi,e,Or.inr rfl⟩
  · rintro ⟨i,hi,e,rfl | rfl⟩
    · exact mem_image.mpr ⟨_,mem_biUnion.mpr
        ⟨i,hi,mem_union_left _ (mem_image_of_mem _ (mem_univ e))⟩,rfl⟩
    · exact mem_image.mpr ⟨_,mem_biUnion.mpr
        ⟨i,hi,mem_union_right _ (mem_image_of_mem _ (mem_univ e))⟩,rfl⟩

/-- Accounting for ordinary sources is exact. The empty extra set in
reserved means that only grid terminals themselves are included. -/
theorem Rendered.sources (h : Rendered S K I t X B u v C₀ r C) (hg : Spaced I t s m)
    (hs : S.Fits b j) :
    (Row.collected S r C₀ (range m \ covered I t s)).image Prod.fst =
      fresh I t s m u v C₀ ∪ reserved S s K ∅ I X B := by
  rw [reserved, union_empty]
  ext x
  rw [source_mem_iff]
  constructor
  · rintro ⟨i,hi,e,rfl | rfl⟩
    · have hb := (Row.back_iff (S := S) (L := r i) hs).mpr ⟨e,rfl⟩
      rcases h.left (mem_sdiff.mp hi).2 with hfree | ⟨a,ha,ω,hω,_,hcop⟩
      · have hoff : i ∉ windows I t s (2^s+1) := by
          intro hm
          obtain ⟨a,ha,ω,hω,d,hd,he⟩ := mem_windows_iff.mp hm
          have heq := (h.placed a ha ω hω).2.1 d (Nat.le_of_lt_succ hd)
          rw [he,hfree] at heq
          cases heq
        apply mem_union_left
        apply mem_union_left
        refine mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨hi,hoff⟩,?_⟩
        rw [hfree] at hb ⊢
        exact hb
      · apply mem_union_right
        refine mem_biUnion.mpr ⟨a,ha,?_⟩
        rw [hcop] at hb ⊢
        exact back_mem hs hω (h.placed a ha ω hω).1 hb
    · exact mem_union_left _ (mem_union_right _
        (mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ (mem_univ e)⟩))
  · intro hx
    rcases mem_union.mp hx with hx | hx
    · rcases mem_union.mp hx with hx | hx
      · obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
        obtain ⟨hi,hoff⟩ := mem_sdiff.mp hi
        have hb : x ∈ Row.back S (r i) := by
          rw [h.off i hoff]
          exact hx
        obtain ⟨e,he⟩ := (Row.back_iff hs).mp hb
        exact ⟨i,hi,e,Or.inl he.symm⟩
      · obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
        obtain ⟨e,_,rfl⟩ := mem_image.mp hx
        exact ⟨i,hi,e,Or.inr rfl⟩
    · obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
      obtain ⟨⟨ω,p⟩,hωp,rfl⟩ := mem_image.mp hx
      obtain ⟨hω,hp⟩ := mem_product.mp hωp
      obtain ⟨⟨l,f⟩,hlf,rfl⟩ := mem_image.mp hp
      have hl : l < 2 := mem_range.mp (mem_product.mp hlf).1
      have hf : f < 4 := mem_range.mp (mem_product.mp hlf).2
      obtain ⟨e,he⟩ := code_surj (a := 2*f+l) (by omega)
      unfold code at he
      have := index_lt e.1
      have he₁ : index e.1 = l := by omega
      have he₂ : slot e.2 = f := by omega
      refine ⟨_,hg.after_last ha hω,e,Or.inl ?_⟩
      rw [(h.placed a ha ω hω).2.1 _ le_rfl,
        GridClash.final_source S (h.placed a ha ω hω).1, he₁, he₂]

end ReuseRows

namespace GridStep.Grid

variable {E F : Layout.Edges} {W T : Finset ℕ}

/-- Conditions to check when adding the ordinary edges F to the batch
E. W consists of free-row sources and the middle sources of the new
joints. Column exits are already protected against the old labels. -/
structure Seams (P : Layout) (b k : ℕ) (E F : Layout.Edges) (W : Finset ℕ) : Prop where
  direct : ∀ e ∈ F, High b k e.2
  injective : Set.InjOn Prod.snd (↑F : Set (ℕ × ℕ))
  clear : Clear P b k F
  labels : Disjoint (E.image Prod.snd) (F.image Prod.snd)
  old : ∀ e ∈ E, ∀ x ∈ W ∪ pair P.stop₁ P.stop₂, ¬ x ≡ e.1 [MOD e.2]
  new : ∀ f ∈ F, ∀ e ∈ E, ¬ e.1 ≡ f.1 [MOD f.2]

/-- Reserved column exits may now be sources in F. They no longer
belong to the set of positions that the labels in F must avoid. -/
theorem Seams.apart (h : Seams P b k E F W) (hg : Guard R lower E U)
    (ht : T ⊆ U) (hsrc : F.image Prod.fst = W ∪ T) :
    Apart E ∅ F (pair P.stop₁ P.stop₂) := by
  refine ⟨h.labels,?_,?_⟩
  · intro e he x hx
    rcases mem_union.mp hx with hx | hx
    · rw [hsrc] at hx
      rcases mem_union.mp hx with hx | hx
      · exact h.old e he x (mem_union_left _ hx)
      · exact hg.free x (ht hx) e he
    · exact h.old e he x (mem_union_right _ hx)
  · intro f hf x hx
    rw [points, union_empty] at hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact h.new f hf e he

theorem Seams.clear_union (h : Seams P b k E F W) (hg : Guard R lower E U)
    (ht : T ⊆ U) (hsrc : F.image Prod.fst = W ∪ T)
    (hh : ∀ e ∈ E, High b k e.2) (hpos : ∀ e ∈ E, 0 < e.1)
    (hcap : R*lower + 2*scale k + 1 ≤ Layout.bound k)
    (hl : ∀ e ∈ E, ∀ q ≤ cut b k, q.Prime → ¬ q ∣ P.value q + e.1) :
    Clear P b k (E ∪ F) := by
  have ha := h.apart hg ht hsrc
  intro e he
  rcases mem_union.mp he with he | he
  · have hb := Nat.add_le_add (hg.sources e he) (hh e he).2.2.2
    refine ⟨hpos e he,(Nat.succ_le_succ hb).trans hcap,hl e he,?_,?_⟩
    · intro f hf hne
      rcases mem_union.mp hf with hf | hf
      · exact fun hc => hne ((hg.source_iff e he f hf).mp hc)
      · exact fun hc => hne ((ha.cross he hf).mp hc)
    · exact fun z hz => h.old e he z (mem_union_right _ hz)
  · obtain ⟨hp,hb,hl,hf,ht⟩ := h.clear e he
    refine ⟨hp,hb,hl,?_,ht⟩
    intro f hm hne
    rcases mem_union.mp hm with hm | hm
    · exact h.new e he f hm
    · exact hf f hm hne

variable {G : Grid S s} {I : Finset ℕ} {X : ℕ → Fin (dimension s) → ℤ}
  {B : ℕ → ℤ}

/-- Given the locations, a chosen batch, and the ordinary data, all
fields of Filled are derived on the actual rendered array. The modular
tests inside the batch concern low primes only. -/
theorem Good.render (hg : G.Good k) (hs : S.Fits (2^s) j)
    (hi : I ⊆ G.positions k)
    (hn : (100*2^s-1)*(G.positions k).card ≤ 100*2^s*I.card)
    (hx : ∀ a ∈ I, X a ∈ G.C.front (bits s))
    (hc : Chosen S s G.C.weights R lower δ U I X B)
    (hcap : R*lower + 2*scale k + 1 ≤ Layout.bound k)
    (hlow : P.Low (2^s) k)
    (hl : ∀ e ∈ (diagram S s).batch G.C.weights I X B,
      ∀ q ≤ cut (2^s) k, q.Prime → ¬ q ∣ P.value q + e.1)
    (ha : AllAligned S G.C.weights I X B P (2^s) j k)
    (u v : ℕ → ℕ) (C₀ : ℕ → Row.Slot → ℕ)
    (h0 : u 0 = P.start₁ ∧ v 0 = P.start₂)
    (hm : u (copies k) = P.stop₁ ∧ v (copies k) = P.stop₂)
    (hj : Seams P (2^s) k ((diagram S s).batch G.C.weights I X B)
      (Row.collected S (renderRows S G.C.weights I (G.t k) X B u v) C₀ (G.ordinary k I))
      (fresh I (G.t k) s (copies k) u v C₀)) :
    G.Filled j k P (renderRows S G.C.weights I (G.t k) X B u v)
      (renderCenters S G.C.weights I (G.t k) X B C₀) I X B := by
  have hsp := hg.spaced hi
  have h := hsp.rendered hc.allInterior u v C₀
  have hb := collected_batch S _ _ h.placed
  have ho := h.ordinary_eq (copies k)
  have ht : reserved S s G.C.weights ∅ I X B ⊆ reserved S s G.C.weights U I X B := by
    rw [reserved, union_empty, reserved]
    exact subset_union_left
  refine ⟨hi,hn,hx,h.placed,h.free hsp,hlow,?_,?_,?_,hc.isolated,?_,?_,?_,?_⟩
  · rw [h.first hsp,h0.1,h0.2]
  · rw [h.last hsp,hm.1,hm.2]
  · exact (hsp.ready_iff h.placed (h.free hsp) P _ _ _).mpr ha
  · rw [ordinary,interior,ho]
    exact hj.direct
  · rw [ordinary,interior,ho]
    exact hj.injective
  · rw [ordinary,interior,ho,hb]
    exact hj.labels
  · rw [h.collected_eq hsp]
    have hhigh : ∀ e ∈ (diagram S s).batch G.C.weights I X B, High (2^s) k e.2 := by
      rw [← hb]
      exact fun _ he => hg.high hx h.placed he
    have hpos : ∀ e ∈ (diagram S s).batch G.C.weights I X B, 0 < e.1 := by
      rw [← hb]
      exact h.placed.source_pos fun e he => ((hc.placed_guard h.placed).high e he).1.pos
    exact hj.clear_union hc.guarded ht (h.sources hsp hs) hhigh hpos hcap hl

open Translate.Supply Translate.Bounds GridClash

variable {M : ℕ} {ρ : ℤ} {prior : ℕ → ℕ} {keep : Finset ℤ}
  {c : Anchor s} {n : Fin (dimension s) → ℕ}

/-- The copy shifts have a common residue ρ. Only the marks of a single
column, with coordinates c before the intersection procedure, are tested
at the primes of M. The original base modulus divides M. -/
structure ColumnResidues (S : Segment) (s j M : ℕ) (prior : ℕ → ℕ)
    (ρ : ℤ) (c : Anchor s) : Prop where
  base : baseModulus S (2^s) j ∣ M
  even : (2:ℤ) ∣ ρ
  match_old : ∀ q ∈ S.used (cut (2^s) j),
    (prior q:ℤ) + ρ ≡ S.value q [ZMOD (q:ℤ)]
  spare : ∀ y ∈ S.protect (cut (2^s) j), ∀ q, q.Prime → q ≤ 2*scale j →
    q ∉ S.used (cut (2^s) j) → q ∣ M → ¬ (q:ℤ) ∣ (prior q:ℤ) + (ρ+y)
  copies : ∀ d ≤ 2^s, ∀ l < 2, extendZero c (6*d+l) ≡ ρ [ZMOD (M:ℤ)]
  marks : ∀ q ≤ cut (2^s) (advance j), q.Prime → q ∣ M →
    ∀ p ∈ allMarks S s, ¬ (q:ℤ) ∣ (prior q:ℤ) + (extendZero c p.1 + p.2)

namespace ColumnResidues

variable (h : ColumnResidues S s j M prior ρ c)

include h

theorem used_dvd {q : ℕ} (hq : q ∈ S.used (cut (2^s) j)) : q ∣ M := by
  have hd : q ∣ Centers.modulus (S.used (cut (2^s) j)) :=
    dvd_prod_of_mem (fun i => i) hq
  exact hd.trans ((Nat.dvd_mul_left _ 4).trans h.base)

theorem small_dvd (q : ℕ) (hq : q ≤ cut (2^s) j) (hpr : q.Prime) : q ∣ M :=
  h.used_dvd (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hq),hpr⟩))

theorem two_dvd : 2 ∣ M :=
  (show 2 ∣ 4 by decide).trans ((Nat.dvd_mul_right _ _).trans h.base)

/-- Transport the old congruences. For the extra primes in M, the
single residue ρ already protects all of S.protect. -/
theorem aligned {z : ℤ} (hp : Protected (2^s) j M prior P.value keep)
    (hz : z ≡ ρ [ZMOD (M:ℤ)]) (hpos : 1 ≤ z)
    (hsize : z + (Layout.bound j:ℤ) ≤ (Layout.bound (advance j):ℤ))
    (hsieve : ∀ y ∈ S.protect (cut (2^s) j), ∀ q, q.Prime → q ≤ 2*scale j →
      ¬ q ∣ M → ¬ (q:ℤ) ∣ (P.value q:ℤ) + (z+y)) :
    P.Aligned S (2^s) j (advance j) z.toNat := by
  have hcast := Int.toNat_of_nonneg (show 0 ≤ z by omega)
  refine ⟨?_, by omega, ?_, ?_⟩
  · apply Nat.dvd_iff_mod_eq_zero.mp
    rw [← Int.natCast_dvd_natCast, hcast]
    exact (hz.of_dvd (Int.natCast_dvd_natCast.mpr h.two_dvd)).dvd_iff.mpr h.even
  · intro q hq
    have hd := h.used_dvd hq
    apply Int.natCast_modEq_iff.mp
    rw [Int.natCast_add, hcast, hp.1 q hd]
    exact ((hz.of_dvd (Int.natCast_dvd_natCast.mpr hd)).add_left _).trans (h.match_old q hq)
  · intro y hy q hq hmax ho
    rw [← Int.natCast_dvd_natCast, Int.natCast_add, Int.natCast_add, hcast]
    by_cases hd : q ∣ M
    · rw [hp.1 q hd]
      have he := ((hz.of_dvd (Int.natCast_dvd_natCast.mpr hd)).add_right (y:ℤ)).add_left
        (prior q:ℤ)
      exact fun hc => h.spare y hy q hq hmax ho hd (he.dvd_iff.mp hc)
    · exact hsieve y hy q hq hmax hd

end ColumnResidues

theorem Good.vertex_mod (hg : G.Good k) (hb : G.W ⊆ box G.M c n)
    {x : Anchor s} {a : ℤ} (hx : x ∈ G.C.front (bits s)) (ha : (G.M:ℤ) ∣ a)
    (ω : Bits) (i : ℕ) (hi : i < dimension s) :
    vertices (diagram S s) G.C.weights (extendZero x) a ω i ≡
      extendZero c i [ZMOD (G.M:ℤ)] := by
  let u : Fin (dimension s) := ⟨i,hi⟩
  obtain ⟨hw,he⟩ := Diagram.chain_residue G.C (bits_pos hg.spos) hg.q hx ha ω u
  obtain ⟨l,_,hl⟩ := mem_image.mp (Fintype.mem_piFinset.mp (hb hw) u)
  have he' : vertices (diagram S s) G.C.weights (extendZero x) a ω i ≡
      x u [ZMOD (G.M:ℤ)] := he
  apply he'.trans
  rw [← hl, show extendZero c i = c u from extendZero_apply c u]
  exact Int.add_mul_emod_self_left _ _ _

/-- Uniform cap for both the copy displacements and the grid sources. -/
theorem scale_cap (k : ℕ) :
    (4*copies k)*(scale k/2+1) + 2*scale k + 1 ≤ Layout.bound k := by
  have hp : 0 < scale k := Nat.pow_pos (by decide)
  have hm : copies k ≤ scale k := Nat.pow_le_pow_right (by decide) (by omega : k ≤ 4*k)
  have hu := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hm)
    (by omega : scale k / 2 + 1 ≤ scale k)
  rw [Nat.mul_assoc 4 (scale k)] at hu
  have := Nat.le_mul_of_pos_left (scale k) hp
  rw [Layout.bound, pow_two]
  omega

/-- Actual positions selected by the sieve, before choosing the ordinary
rows. The input on used primes is separate and refers only to one column. -/
structure Screened (G : Grid S s) (j : ℕ) (value : ℕ → ℕ) (I : Finset ℕ)
    (X : ℕ → Anchor s) (B : ℕ → ℤ) : Prop where
  use : ∀ a ∈ I, X a ∈ G.C.front (bits s)
  moved : ∀ a ∈ I, (G.M:ℤ) ∣ B a
  sift : ∀ a ∈ I, Screen S (2^s) j s G.M G.C.weights value (X a) (B a)
  size : ∀ a ∈ I, ∀ ω ∈ words (bits s), ∀ i < dimension s,
    let z := vertices (diagram S s) G.C.weights (extendZero (X a)) (B a) ω i
    1 ≤ z ∧ z + (Layout.bound j:ℤ) ≤
      (↑((4*copies (advance j))*(scale (advance j)/2+1)):ℤ)

namespace Screened

variable (h : G.Screened j P.value I X B) (hg : G.Good (advance j))
  (hb : G.W ⊆ box G.M c n) (hr : ColumnResidues S s j G.M prior ρ c)
  (hp : Protected (2^s) j G.M prior P.value keep)

include h hg hb hr hp

theorem aligned (hcut : 2*scale j ≤ cut (2^s) (advance j)) :
    AllAligned S G.C.weights I X B P (2^s) j (advance j) := by
  intro a ha ω hω
  dsimp only
  intro d hd
  have hshift (l : ℕ) (hl : l < 2) :
      P.Aligned S (2^s) j (advance j)
        (vertices (diagram S s) G.C.weights (extendZero (X a)) (B a) ω (6*d+l)).toNat := by
    have hi : 6*d+l < dimension s := by unfold dimension; omega
    obtain ⟨hz,hsize⟩ := h.size a ha ω hω _ hi
    have he := hg.vertex_mod hb (h.use a ha) (h.moved a ha) ω _ hi
    have hcap := scale_cap (advance j)
    apply hr.aligned hp (he.trans (hr.copies d hd l hl)) hz (by omega)
    intro y hy q hq hmax hn
    exact (h.sift a ha).old q (hmax.trans hcut) hq hn hmax ω hω _ hi y hy
  exact ⟨hshift 0 (by decide),hshift 1 (by decide)⟩

/-- The fixed primes use the old coset. Every other prime was tested
on the translated point. The marks include the terminal exits. -/
theorem marks (hs : S.Fits (2^s) j) {a : ℕ} (ha : a ∈ I)
    {ω : Bits} (hω : ω ∈ words (bits s)) {p : Mark} (hm : p ∈ allMarks S s)
    (q : ℕ) (hq : q ≤ cut (2^s) (advance j)) (hpr : q.Prime) :
    ¬ q ∣ P.value q +
      (atMark (diagram S s) G.C.weights (B a) (extendZero (X a)) ω p).toNat := by
  have hi := standard_bounded S s p hm
  have hpos := (h.size a ha ω hω _ hi).1
  have hoff := (offset_bound hs p hm).1
  have hnonneg : 0 ≤ atMark (diagram S s) G.C.weights (B a) (extendZero (X a)) ω p := by
    unfold atMark
    omega
  rw [← Int.natCast_dvd_natCast, Int.natCast_add, Int.toNat_of_nonneg hnonneg]
  by_cases hd : q ∣ G.M
  · have he := hg.vertex_mod hb (h.use a ha) (h.moved a ha) ω _ hi
    have he' := ((he.of_dvd (Int.natCast_dvd_natCast.mpr hd)).add_right p.2).add_left
      (prior q:ℤ)
    rw [hp.1 q hd]
    exact fun hc => hr.marks q hq hpr hd p hm (he'.dvd_iff.mp hc)
  · exact (h.sift a ha).fresh q hq hpr hd ω hω p hm

theorem batch_low (hs : S.Fits (2^s) j) :
    ∀ e ∈ (diagram S s).batch G.C.weights I X B,
      ∀ q ≤ cut (2^s) (advance j), q.Prime → ¬ q ∣ P.value q + e.1 := by
  intro e he
  obtain ⟨a,ha,he⟩ := mem_biUnion.mp he
  obtain ⟨f,hf,he⟩ := mem_biUnion.mp he
  obtain ⟨ω,hω,rfl⟩ := mem_image.mp he
  exact h.marks hg hb hr hp hs ha hω (p := source f)
    (mem_union_left _ (mem_image_of_mem _ hf))

theorem terminal_low (hs : S.Fits (2^s) j) :
    ∀ z ∈ reserved S s G.C.weights ∅ I X B,
      ∀ q ≤ cut (2^s) (advance j), q.Prime → ¬ q ∣ P.value q + z := by
  rw [reserved, union_empty]
  intro z hz
  obtain ⟨a,ha,hz⟩ := mem_biUnion.mp hz
  obtain ⟨⟨ω,p⟩,hm,rfl⟩ := mem_image.mp hz
  obtain ⟨hω,hp'⟩ := mem_product.mp hm
  exact h.marks hg hb hr hp hs ha hω (mem_union_right _ hp')

end Screened

/-- At the starting scale of the translation sieve, every prime
possibly affecting an old protected point is below the new cutoff. -/
theorem cutoff_at_start {g : ℕ} (hj : beginAt (2^s) g ≤ j) :
    239 ≤ cut (2^s) j ∧ 2*scale j ≤ cut (2^s) (advance j) := by
  have hb : 0 < 2^s := Nat.pow_pos (by decide)
  unfold beginAt start at hj
  have h6 : 6 ≤ j := by omega
  have h3 : 3 ≤ copies j :=
    (show 3 ≤ 2^6 by decide).trans (Nat.pow_le_pow_right (by decide) h6)
  have hc : 239 ≤ cut (2^s) j := by
    rw [cut, Nat.le_div_iff_mul_le hb]
    exact (show 239*2^s ≤ (100*2^s)*3 by omega).trans
      (Nat.mul_le_mul (by omega : 100*2^s ≤ j) h3)
  exact ⟨hc,cut_covers_previous hb h6 hc⟩

/-- Optional endpoint interface when the four final positions have
already been reserved in the simultaneous sieve. -/
theorem ColumnResidues.low (hr : ColumnResidues S s j M prior ρ c)
    (hp : Protected (2^s) j M prior P.value keep)
    (hs : S.Fits (2^s) j) (h5 : 5 ≤ cut (2^s) j) (hρ : (15:ℤ) ∣ ρ)
    (h₁ : 1 < P.start₁) (h₂ : P.start₁ + 2 < P.start₂)
    (h₃ : P.start₂ + 3 < P.stop₁) (h₄ : P.stop₁ + 2 < P.stop₂)
    (he : ∀ t ∈ ({P.start₁,P.start₂,P.stop₁,P.stop₂} : Finset ℕ),
      15 ∣ t ∧ t % 2 = 1)
    (hstop : ∀ t ∈ pair P.stop₁ P.stop₂, ∀ q ≤ cut (2^s) (advance j),
      q.Prime → q ∣ M → ¬ q ∣ prior q + t)
    (hk : ∀ t ∈ pair P.stop₁ P.stop₂, (t:ℤ) ∈ keep) :
    P.Low (2^s) (advance j) := by
  have old (q : ℕ) (hq : q ≤ 5) (hpr : q.Prime) (hz : (q:ℤ) ∣ ρ) :
      P.value q % q = S.value q % q := by
    have hm := hr.small_dvd q (hq.trans h5) hpr
    have hu : q ∈ S.used (cut (2^s) j) := mem_union_left _
      (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hq.trans h5)),hpr⟩)
    apply Int.natCast_modEq_iff.mp
    rw [hp.1 q hm]
    have hzero : (0:ℤ) ≡ ρ [ZMOD (q:ℤ)] := Int.modEq_of_dvd (by simpa using hz)
    simpa only [add_zero] using (hzero.add_left (prior q:ℤ)).trans (hr.match_old q hu)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hs₂,hs₃,hs₅,_⟩ := hs
  refine ⟨h₁,h₂,h₃,h₄,he,(old 2 (by decide) (by decide) hr.even).trans hs₂,
    (old 3 (by decide) (by decide) ((show (3:ℤ) ∣ 15 by decide).trans hρ)).trans hs₃,
    (old 5 le_rfl (by decide) ((show (5:ℤ) ∣ 15 by decide).trans hρ)).trans hs₅,?_⟩
  intro t ht q hq hpr
  by_cases hd : q ∣ M
  · rw [hp.1 q hd]
    exact hstop t ht q hq hpr hd
  · rw [← Int.natCast_dvd_natCast, Int.natCast_add]
    exact (hp.2 q hq hpr hd).2 _ (hk t ht)

/-- Assembly after the simultaneous sieve. No internal collision,
source size, small-prime or row alignment checks remain at this stage. -/
theorem Good.render_screened (hg : G.Good (advance j)) (hs : S.Fits (2^s) j)
    (hj : beginAt (2^s) (Translate.Supply.charge s) ≤ j)
    (hb : G.W ⊆ box G.M c n) (hr : ColumnResidues S s j G.M prior ρ c)
    (hp : Protected (2^s) j G.M prior P.value keep)
    (hi : I ⊆ G.positions (advance j))
    (hn : (100*2^s-1)*(G.positions (advance j)).card ≤ 100*2^s*I.card)
    (hc : Chosen S s G.C.weights (4*copies (advance j)) (scale (advance j)/2+1)
      δ U I X B)
    (hz : G.Screened j P.value I X B) (hlow : P.Low (2^s) (advance j))
    (u v : ℕ → ℕ) (C₀ : ℕ → Row.Slot → ℕ)
    (h0 : u 0 = P.start₁ ∧ v 0 = P.start₂)
    (hm : u (copies (advance j)) = P.stop₁ ∧ v (copies (advance j)) = P.stop₂)
    (hseam : Seams P (2^s) (advance j) ((diagram S s).batch G.C.weights I X B)
      (Row.collected S (renderRows S G.C.weights I (G.t (advance j)) X B u v)
        C₀ (G.ordinary (advance j) I))
      (fresh I (G.t (advance j)) s (copies (advance j)) u v C₀)) :
    G.Filled j (advance j) P (renderRows S G.C.weights I (G.t (advance j)) X B u v)
      (renderCenters S G.C.weights I (G.t (advance j)) X B C₀) I X B :=
  hg.render hs hi hn hz.use hc (scale_cap _) hlow (hz.batch_low hg hb hr hp hs)
    (hz.aligned hg hb hr hp (cutoff_at_start hj).2) u v C₀ h0 hm hseam

end GridStep.Grid
end
end GN06
