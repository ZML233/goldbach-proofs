import Conjectures.TriangleLogSaving.Jr13.G277Jr13Rows
import Conjectures.TriangleLogSaving.Je09.Chain

/- Reader linking uses the verified JE09 construction, goldbach-proofs commit
   cf84d48d5d1f055a50680fc29f5047e97f87b230. -/

namespace JR13

open Finset
open TLS09 (Pos link atRow)

structure Layout where
  K : ℕ
  v : ℕ
  pos : 0 < K
  single_le : v ≤ K

def baseSites (L : Layout) : Finset Pos := range L.K ×ˢ range 1120
def markedSites : Finset Pos := ({0} : Finset ℕ) ×ˢ tilePoints
def singleSites (L : Layout) : Finset Pos := range L.v ×ˢ {1128}
def points (L : Layout) : Finset Pos := (baseSites L ∪ markedSites) ∪ singleSites L

def ordinaryPieces (L : Layout) : Finset Pos := range L.K ×ˢ Ico 4 1124
def tilePieces : Finset Pos := ({0} : Finset ℕ) ×ˢ Ico 1124 1132
def singlePieces (L : Layout) : Finset Pos := range L.v ×ˢ {1132}
def pieces (L : Layout) : Finset Pos := (ordinaryPieces L ∪ tilePieces) ∪ singlePieces L
def readers (L : Layout) : Finset Pos := TLS09.initial ∪ (pieces L).image TLS09.wire

def included (L : Layout) (i r : ℕ) : Prop :=
  r < 1124 ∨ (i = 0 ∧ 1124 ≤ r ∧ r < 1132) ∨ (i < L.v ∧ r = 1132)

def localReaders (x : ℕ) : Finset ℕ := (range 1133).filter fun r => x ∈ row r
def column (z : Pos) : Finset Pos := (localReaders z.2).image (link z.1)
def region (L : Layout) (a : Pos) : Finset Pos := (points L).filter fun z => a ∈ column z

lemma point_iff {L : Layout} {i x : ℕ} :
    (i,x) ∈ points L ↔ i < L.K ∧
      (x < 1120 ∨ (i = 0 ∧ x ∈ tilePoints) ∨ (i < L.v ∧ x = 1128)) := by
  simp only [points, baseSites, markedSites, singleSites, mem_union, mem_product,
    mem_range, mem_singleton]
  constructor
  · rintro ((⟨hi, hx⟩ | ⟨hi, hx⟩) | ⟨hi, hx⟩)
    · exact ⟨hi, .inl hx⟩
    · exact ⟨hi.symm ▸ L.pos, .inr (.inl ⟨hi, hx⟩)⟩
    · exact ⟨hi.trans_le L.single_le, .inr (.inr ⟨hi, hx⟩)⟩
  · rintro ⟨hi, hx | ⟨h0, hx⟩ | ⟨hv, hx⟩⟩
    · exact .inl (.inl ⟨hi, hx⟩)
    · exact .inl (.inr ⟨h0, hx⟩)
    · exact .inr ⟨hv, hx⟩

private lemma base_tile_disjoint (L : Layout) : Disjoint (baseSites L) markedSites := by
  apply disjoint_left.mpr
  rintro ⟨i,x⟩ hi hj
  have hx := (mem_product.mp hi).2
  have ht := mem_tilePoints (mem_product.mp hj).2
  exact (mem_range.mp hx).not_ge ht.1

private lemma points_single_disjoint (L : Layout) :
    Disjoint (baseSites L ∪ markedSites) (singleSites L) := by
  apply disjoint_left.mpr
  rintro ⟨i,x⟩ hi hj
  have hx : x = 1128 := mem_singleton.mp (mem_product.mp hj).2
  rcases mem_union.mp hi with h | h
  · have hb := mem_range.mp (mem_product.mp h).2
    omega
  · have ht := (mem_tilePoints (mem_product.mp h).2).2
    omega

lemma card_points (L : Layout) : (points L).card = 1120 * L.K + 8 + L.v := by
  rw [points, card_union_of_disjoint (points_single_disjoint L),
    card_union_of_disjoint (base_tile_disjoint L)]
  simp [baseSites, markedSites, singleSites, card_product, tilePoints_card, Nat.mul_comm]

lemma piece_iff {L : Layout} {i r : ℕ} :
    (i,r) ∈ pieces L ↔ i < L.K ∧ 4 ≤ r ∧ r < 1133 ∧ included L i r := by
  have hv := L.single_le
  have hK := L.pos
  simp only [pieces, ordinaryPieces, tilePieces, singlePieces, included, mem_union,
    mem_product, mem_range, mem_Ico, mem_singleton]
  omega

private lemma ordinary_tile_disjoint (L : Layout) : Disjoint (ordinaryPieces L) tilePieces := by
  apply disjoint_left.mpr
  rintro ⟨i,r⟩ hi hj
  have ha := (mem_Ico.mp (mem_product.mp hi).2).2
  have hb := (mem_Ico.mp (mem_product.mp hj).2).1
  omega

private lemma pieces_single_disjoint (L : Layout) :
    Disjoint (ordinaryPieces L ∪ tilePieces) (singlePieces L) := by
  apply disjoint_left.mpr
  rintro ⟨i,r⟩ hi hj
  have he : r = 1132 := mem_singleton.mp (mem_product.mp hj).2
  rcases mem_union.mp hi with ha | hb
  · have hn := (mem_Ico.mp (mem_product.mp ha).2).2
    omega
  · have hn := (mem_Ico.mp (mem_product.mp hb).2).2
    omega

private lemma pieces_card (L : Layout) : (pieces L).card = 1120 * L.K + 8 + L.v := by
  rw [pieces, card_union_of_disjoint (pieces_single_disjoint L),
    card_union_of_disjoint (ordinary_tile_disjoint L)]
  simp [ordinaryPieces, tilePieces, singlePieces, card_product, Nat.card_Ico, Nat.mul_comm]

private lemma wire_inj (L : Layout) : Set.InjOn TLS09.wire (pieces L : Set Pos) := by
  rintro ⟨i,r⟩ hr ⟨j,s⟩ hs he
  exact Prod.ext_iff.mpr (TLS09.link_rest (piece_iff.mp hr).2.1 (piece_iff.mp hs).2.1 he)

private lemma no_overlap (L : Layout) : Disjoint TLS09.initial ((pieces L).image TLS09.wire) := by
  apply disjoint_left.mpr
  intro a ha hb
  obtain ⟨⟨i,r⟩,hr,rfl⟩ := mem_image.mp hb
  have h4 := (piece_iff.mp hr).2.1
  have hh := TLS09.initial_iff.mp ha
  change (link i r).1 = 0 ∧ (link i r).2 < 4 at hh
  rcases h4.eq_or_lt with h | h
  · subst r
    simp [link] at hh
  · rw [TLS09.link_spare (by omega : 5 ≤ r)] at hh
    exact hh.2.not_ge h4

lemma card_readers (L : Layout) : (readers L).card = (points L).card + 4 := by
  rw [readers, card_union_of_disjoint (no_overlap L), card_image_of_injOn (wire_inj L),
    pieces_card, card_points]
  have hinj : Function.Injective (fun r : ℕ => ((0 : ℕ),r)) :=
    fun _ _ h => congrArg Prod.snd h
  rw [TLS09.initial, card_image_of_injective _ hinj, card_range, Nat.add_comm]

lemma readers_split {A : Type} [AddCommMonoid A] (L : Layout) (f : Pos → A) :
    (∑ a ∈ readers L, f a) =
      (∑ r ∈ range 4, f (0,r)) +
      (∑ i ∈ range L.K, ∑ r ∈ Ico 4 1124, f (link i r)) +
      (∑ r ∈ Ico 1124 1132, f (link 0 r)) +
      ∑ i ∈ range L.v, f (link i 1132) := by
  have hinj : Set.InjOn (fun r : ℕ => ((0 : ℕ),r)) (range 4 : Set ℕ) :=
    fun _ _ _ _ he => congrArg Prod.snd he
  rw [readers,sum_union (no_overlap L),TLS09.initial,sum_image hinj,sum_image (wire_inj L),
    pieces,sum_union (pieces_single_disjoint L),sum_union (ordinary_tile_disjoint L)]
  simp [ordinaryPieces,tilePieces,singlePieces,sum_product,TLS09.wire,add_assoc]

lemma link_mem_readers {L : Layout} {i r : ℕ}
    (hi : i < L.K) (hr : r < 1133) (h : included L i r) : link i r ∈ readers L := by
  by_cases h4 : 4 ≤ r
  · exact mem_union_right _ (mem_image_of_mem _ (piece_iff.mpr ⟨hi,h4,hr,h⟩))
  by_cases h3 : r < 3
  · apply mem_union_left _
    rw [TLS09.initial_iff, link, if_pos h3]
    exact ⟨rfl, by omega⟩
  have eq : r = 3 := by omega
  subst r
  cases i with
  | zero => exact mem_union_left _ (TLS09.initial_iff.mpr ⟨rfl, by decide⟩)
  | succ i =>
    have hp : (i,4) ∈ pieces L := piece_iff.mpr ⟨by omega, by decide, by decide, .inl (by decide)⟩
    exact mem_union_right _ (mem_image_of_mem _ hp)

lemma reader_rep {L : Layout} {a : Pos} (h : a ∈ readers L) :
    ∃ i r, i < L.K ∧ r < 1133 ∧ included L i r ∧ a = link i r := by
  rcases mem_union.mp h with h|h
  · obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    have h4 := mem_range.mp hr
    refine ⟨0,r,L.pos,by omega,.inl (by omega),?_⟩
    by_cases h3 : r < 3 <;> simp [link,h3,show r ≠ 4 by omega]
  · obtain ⟨⟨i,r⟩,hr,rfl⟩ := mem_image.mp h
    obtain ⟨hi,_,hu,hv⟩ := piece_iff.mp hr
    exact ⟨i,r,hi,hu,hv,rfl⟩

lemma column_iff {z a : Pos} : a ∈ column z ↔
    a = link z.1 (atRow z.1 a) ∧ atRow z.1 a < 1133 ∧ z.2 ∈ row (atRow z.1 a) := by
  constructor
  · intro h
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    rw [TLS09.pull_row]
    exact ⟨rfl, mem_range.mp (mem_filter.mp hr).1, (mem_filter.mp hr).2⟩
  · rintro ⟨he,hr,hx⟩
    exact mem_image.mpr ⟨atRow z.1 a, mem_filter.mpr ⟨mem_range.mpr hr,hx⟩, he.symm⟩

lemma included_of_point {L : Layout} {i x r : ℕ}
    (hp : (i,x) ∈ points L) (hr : r < 1133) (hx : x ∈ row r) :
    included L i r := by
  have hz := (point_iff.mp hp).2
  by_cases h : r < 1124
  · exact .inl h
  rcases extra_row_support (by omega) hr hx with ⟨hn,hl,hu⟩ | ⟨hn,he'⟩
  · rcases hz with h | ⟨hi',_⟩ | ⟨_,h'⟩
    · omega
    · exact .inr (.inl ⟨hi', by omega, hn⟩)
    · omega
  · rcases hz with h | ⟨_,hm⟩ | ⟨hi',_⟩
    · omega
    · have := (mem_tilePoints hm).2
      omega
    · exact .inr (.inr ⟨hi',hn⟩)

lemma column_subset_readers {L : Layout} {z : Pos} (hz : z ∈ points L) :
    column z ⊆ readers L := by
  intro a ha
  obtain ⟨he,hr,hx⟩ := column_iff.mp ha
  rw [he]
  exact link_mem_readers (point_iff.mp hz).1 hr (included_of_point hz hr hx)

lemma region_at {L : Layout} {i x r : ℕ} (hx : (i,x) ∈ points L) (hr : r < 1133) :
    (i,x) ∈ region L (link i r) ↔ x ∈ row r := by
  rw [region, mem_filter, and_iff_right hx, column_iff]
  simp [TLS09.pull_row, hr]

lemma marked_subset (L : Layout) : markedSites ⊆ points L := by
  rintro ⟨i,x⟩ hm
  obtain ⟨h0,hx⟩ := mem_product.mp hm
  have e : i = 0 := mem_singleton.mp h0
  subst i
  exact point_iff.mpr ⟨L.pos,.inr (.inl ⟨rfl,hx⟩)⟩

lemma card_marked : markedSites.card = 8 := by
  simp [markedSites,card_product,tilePoints_card]

lemma region_marked_even (L : Layout) (a : Pos) : Even (region L a ∩ markedSites).card := by
  by_cases he : a = link 0 (atRow 0 a) ∧ atRow 0 a < 1133
  · have full : region L a ∩ markedSites =
        ((row (atRow 0 a) ∩ tilePoints).image fun x : ℕ => ((0 : ℕ),x)) := by
      ext z
      constructor
      · intro hz
        obtain ⟨ha,hm⟩ := mem_inter.mp hz
        obtain ⟨h0,hx⟩ := mem_product.mp hm
        have hzi : z.1 = 0 := mem_singleton.mp h0
        have hr := (column_iff.mp (mem_filter.mp ha).2).2.2
        rw [hzi] at hr
        exact mem_image.mpr ⟨z.2,mem_inter.mpr ⟨hr,hx⟩,Prod.ext hzi.symm rfl⟩
      · intro hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        obtain ⟨hr,ht⟩ := mem_inter.mp hx
        have hp : (0,x) ∈ points L := point_iff.mpr ⟨L.pos,.inr (.inl ⟨rfl,ht⟩)⟩
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨hp,column_iff.mpr ⟨he.1,he.2,hr⟩⟩,
          mem_product.mpr ⟨mem_singleton_self _,ht⟩⟩
    rw [full, card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
    exact tile_projection_even _
  · have empty : region L a ∩ markedSites = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨ha,hm⟩ := mem_inter.mp hz
      have h0 : z.1 = 0 := mem_singleton.mp (mem_product.mp hm).1
      have hc := column_iff.mp (mem_filter.mp ha).2
      rw [h0] at hc
      exact he ⟨hc.1,hc.2.1⟩
    simp [empty]

end JR13
