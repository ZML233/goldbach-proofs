import Conjectures.TriangleLogSaving.Jr13.G277Jr13RecoveryCore
import Conjectures.TriangleLogSaving.Je09.Geometry
import Conjectures.TriangleLogSaving.Je09.Relabel

namespace JR13

open Finset
open TLS09 (Pos link atRow)

private lemma base_nonempty {r : ℕ} (hr : r < 1124) :
    ∃ x, x < 1120 ∧ x ∈ TLS09.R r := by
  have hI : r ∈ TLS09.I := mem_range.mpr (by omega : r < 1131)
  obtain ⟨x,hx,hb⟩ := (TLS09.row_info hI).2.1
  exact ⟨x,hb hr,hx⟩

private lemma new_row_point {L : Layout} {i r x : ℕ}
    (hi : i < L.K) (h4 : 1124 ≤ r) (hr : r < 1133) (ha : included L i r)
    (hx : x ∈ row r) : (i,x) ∈ points L := by
  rcases extra_row_support h4 hr hx with ⟨hR,hl,hu⟩ | ⟨hR,hx⟩
  · rcases ha with h | ⟨h, _, _⟩ | ⟨_, h⟩
    · omega
    · exact point_iff.mpr ⟨hi,.inr (.inl ⟨h,mem_tilePoints_iff.mpr ⟨hl,hu⟩⟩)⟩
    · omega
  · rcases ha with h | ⟨_,_,h⟩ | ⟨hv,_⟩
    · omega
    · omega
    · exact point_iff.mpr ⟨hi,.inr (.inr ⟨hv,hx⟩)⟩

private lemma region_nonempty {L : Layout} {a : Pos} (ha : a ∈ readers L) :
    (region L a).Nonempty := by
  obtain ⟨i,r,hi,hr,hinc,rfl⟩ := reader_rep ha
  by_cases h : r < 1124
  · obtain ⟨x,hx,hR⟩ := base_nonempty h
    have hp : (i,x) ∈ points L := point_iff.mpr ⟨hi,.inl hx⟩
    exact ⟨(i,x),(region_at hp hr).mpr ((base_mem_row_iff h hx).mpr hR)⟩
  · let j : Fin 9 := ⟨r - 1124, by omega⟩
    have hj : 1124 + j.val = r := by
      change 1124 + (r - 1124) = r
      omega
    obtain ⟨x,hx⟩ := hj ▸ new_rows_nonempty j
    exact ⟨(i,x),(region_at (new_row_point hi (by omega) hr hinc hx) hr).mpr hx⟩

private lemma restricted_rows_distinct {L : Layout} {i r s : ℕ}
    (hi : i < L.K) (hr : r < 1133) (hs : s < 1133)
    (hri : included L i r) (hsi : included L i s)
    (he : ∀ x, (i,x) ∈ points L → (x ∈ row r ↔ x ∈ row s)) : r = s := by
  by_cases hrOld : r < 1124
  · obtain ⟨x,hx,hOld⟩ := base_nonempty hrOld
    have hp : (i,x) ∈ points L := point_iff.mpr ⟨hi,.inl hx⟩
    have hxNew := (he x hp).mp ((base_mem_row_iff hrOld hx).mpr hOld)
    by_cases hsOld : s < 1124
    · have hD : x ∈ TLS09.D := mem_range.mpr (by omega : x < 1127)
      have hrI : r ∈ TLS09.I := mem_range.mpr (by omega : r < 1131)
      have hsI : s ∈ TLS09.I := mem_range.mpr (by omega : s < 1131)
      apply TLS09.distinguish hD (TLS09.row_col hrI hOld).2
        (TLS09.row_col hsI ((base_mem_row_iff hsOld hx).mp hxNew)).2
      intro y hy
      rcases hy with hy | ⟨hxy,_⟩
      · exact (base_mem_row_iff hrOld hy).symm.trans
          ((he y (point_iff.mpr ⟨hi,.inl hy⟩)).trans (base_mem_row_iff hsOld hy))
      · omega
    · rcases extra_row_support (by omega) hs hxNew with ⟨_,hh,_⟩ | ⟨_,hh⟩ <;> omega
  · by_cases hsOld : s < 1124
    · obtain ⟨x,hx,hOld⟩ := base_nonempty hsOld
      have hp : (i,x) ∈ points L := point_iff.mpr ⟨hi,.inl hx⟩
      have hxNew := (he x hp).mpr ((base_mem_row_iff hsOld hx).mpr hOld)
      rcases extra_row_support (by omega) hr hxNew with ⟨_,hh,_⟩ | ⟨_,hh⟩ <;> omega
    · have same : row r = row s := by
        ext x
        exact ⟨fun h => (he x (new_row_point hi (by omega) hr hri h)).mp h,
          fun h => (he x (new_row_point hi (by omega) hs hsi h)).mpr h⟩
      let j : Fin 9 := ⟨r - 1124, by omega⟩
      let k : Fin 9 := ⟨s - 1124, by omega⟩
      have hj : 1124 + j.val = r := Nat.add_sub_of_le (Nat.le_of_not_gt hrOld)
      have hk : 1124 + k.val = s := Nat.add_sub_of_le (Nat.le_of_not_gt hsOld)
      have rowsEq : row (1124 + j.val) = row (1124 + k.val) :=
        (congrArg row hj).trans (same.trans (congrArg row hk).symm)
      have e : j = k := new_rows_injective rowsEq
      calc
        r = 1124 + j.val := hj.symm
        _ = 1124 + k.val := congrArg (fun t : Fin 9 => 1124 + t.val) e
        _ = s := hk

lemma region_inj (L : Layout) : Set.InjOn (region L) (readers L : Set Pos) := by
  intro a ha b hb he
  obtain ⟨⟨i,x⟩,haX⟩ := region_nonempty ha
  have hbX : (i,x) ∈ region L b := he ▸ haX
  obtain ⟨hp,haC⟩ := mem_filter.mp haX
  obtain ⟨pa,ar,ax⟩ := column_iff.mp haC
  obtain ⟨pb,br,bx⟩ := column_iff.mp (mem_filter.mp hbX).2
  have eq : atRow i a = atRow i b := restricted_rows_distinct (point_iff.mp hp).1
    ar br (included_of_point hp ar ax) (included_of_point hp br bx) (by
      intro y hy
      rw [← region_at hy ar,← region_at hy br,← pa,← pb,he])
  exact pa.trans ((congrArg (link i) eq).trans pb.symm)

def goodAt (P : Finset Pos) (w : Pos → ℝ) : Prop :=
  (∀ x ∈ P, 0 ≤ w x) ∧ 3 ≤ (P.filter fun x => 0 < w x).card

def robust (L : Layout) : Prop :=
  ∀ e ∈ readers L, ∀ w v : Pos → ℝ, goodAt (points L) w → goodAt (points L) v →
    (∀ a ∈ (readers L).erase e, (score L w a)^2 = (score L v a)^2) →
    ∀ z ∈ points L, w z = v z

lemma robust_of_recovers {L : Layout} (recover : recovers L) : robust L := by
  intro e he w v hw hv equal z hz
  exact sub_eq_zero.mp (recover e he (w+v) (w-v)
    (polarize hw.1 hv.1 hw.2 equal) z hz)

def code (L : Layout) (f : Pos → ℕ) (a : Pos) := (region L a).image f

private lemma region_subset (L : Layout) (a : Pos) : region L a ⊆ points L :=
  filter_subset _ _

private lemma code_mem {L : Layout} {f : Pos → ℕ}
    (hf : Set.InjOn f (points L : Set Pos)) {z : Pos} (hz : z ∈ points L) (a : Pos) :
    f z ∈ code L f a ↔ z ∈ region L a := by
  refine ⟨?_,mem_image_of_mem _⟩
  intro h
  obtain ⟨x,hx,he⟩ := mem_image.mp h
  exact hf (region_subset L a hx) hz he ▸ hx

private lemma score_sum (L : Layout) (w : Pos → ℝ) (a : Pos) :
    score L w a = ∑ z ∈ points L, if z ∈ region L a then -w z else w z := by
  unfold score total
  have eq (z : Pos) : (if z ∈ region L a then -w z else w z) =
      w z - 2 * (if z ∈ region L a then w z else 0) := by
    split_ifs <;> ring
  simp_rw [eq]
  rw [sum_sub_distrib,← mul_sum,← sum_filter]
  have filters : region L a = (points L).filter (fun z => z ∈ region L a) := by
    ext z
    simp only [mem_filter]
    exact ⟨fun hz => ⟨region_subset L a hz,hz⟩,fun hz => hz.2⟩
  conv_rhs => rw [← filters]

private lemma lifted_good {L : Layout} {f : Pos → ℕ} {D : Finset ℕ}
    (hf : Set.InjOn f (points L : Set Pos)) (hD : (points L).image f = D)
    (w : ℕ → ℝ) (h₁ : ∀ x ∈ D, 0 ≤ w x)
    (h₂ : 3 ≤ (D.filter fun x => 0 < w x).card) :
    goodAt (points L) (fun z => w (f z)) := by
  have eq : ((points L).filter fun z => 0 < w (f z)).image f =
      D.filter fun x => 0 < w x := by
    ext x
    rw [← hD]
    constructor
    · intro h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      obtain ⟨hp,hw⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_image_of_mem _ hp,hw⟩
    · intro h
      obtain ⟨hx,hw⟩ := mem_filter.mp h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hz,hw⟩)
  refine ⟨fun x hx => h₁ (f x) (hD ▸ mem_image_of_mem _ hx),?_⟩
  have hi := hf.mono (show ((points L).filter fun z => 0 < w (f z) : Set Pos) ⊆
    points L from fun _ hz => (mem_filter.mp hz).1)
  rw [← card_image_of_injOn hi, eq]
  exact h₂

private theorem chain_dimensions {N n : ℕ} (h : 1120 * (N + 1120) + 8 ≤ n) :
    ∃ K v : ℕ, N ≤ K ∧ v < 1120 ∧ v ≤ K ∧ n = 1120 * K + 8 + v := by
  let K := (n - 8) / 1120
  let v := (n - 8) % 1120
  have rest : v < 1120 := Nat.mod_lt _ (by decide)
  have split : v + 1120 * K = n - 8 := Nat.mod_add_div _ _
  exact ⟨K, v, by omega, rest, by omega, by omega⟩

theorem frozen_of_eventual (N₀ : ℕ)
    (recover : ∀ L : Layout, N₀ ≤ L.K → L.v < 1120 → robust L) :
    (open scoped Classical in
      let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
        (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
      let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
        (∑ x ∈ D, if x ∈ U then -w x else w x)^2
      let robust := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
        ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
          (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
      let ok := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
        H ⊆ D.powerset ∧ H.card = D.card + 4 ∧ robust D H
      ∃ N : ℕ, 8 ≤ N ∧ ∀ n : ℕ, N ≤ n → let D := Finset.range n
        ∀ S ∈ D.powersetCard 8, ∃ H, ok D H ∧ ∀ U ∈ H, Even (U ∩ S).card) := by
  classical
  refine ⟨1120 * (N₀ + 1120) + 8, by omega,?_⟩
  intro n hn D S hS
  obtain ⟨K,v,hK,hvBound,hvK,hn'⟩ := chain_dimensions hn
  let L : Layout := ⟨K,v,by omega,hvK⟩
  have hp : (points L).card = D.card := by
    rw [card_points]
    dsimp [L,D]
    simpa using hn'.symm
  obtain ⟨hSsub,hScard⟩ := mem_powersetCard.mp hS
  obtain ⟨f,hf,hD,hm⟩ := TLS09.relabel (marked_subset L) hSsub hp (card_marked.trans hScard.symm)
  let H := (readers L).image (code L f)
  have inj : Set.InjOn (code L f) (readers L : Set Pos) := by
    intro a ha b hb he
    apply region_inj L ha hb
    ext x
    by_cases hx : x ∈ points L
    · rw [← code_mem hf hx a,← code_mem hf hx b,he]
    · exact iff_of_false (fun h => hx (region_subset L a h)) (fun h => hx (region_subset L b h))
  refine ⟨H,⟨?_,?_,?_⟩,?_⟩
  · intro U hU
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hU
    rw [mem_powerset,← hD]
    exact image_subset_image (region_subset L a)
  · rw [card_image_of_injOn inj,card_readers,hp]
  · intro E hE w v hw hv equal i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hE
    have compare (a : Pos) (u : ℕ → ℝ) :
        score L (fun z => u (f z)) a =
          ∑ x ∈ D, if x ∈ code L f a then -u x else u x := by
      rw [score_sum,← hD,sum_image hf]
      apply sum_congr rfl
      intro x hx
      simp only [code_mem hf hx a]
    have scores : ∀ a ∈ (readers L).erase e,
        (score L (fun z => w (f z)) a)^2 = (score L (fun z => v (f z)) a)^2 := by
      intro a ha
      have hib := mem_erase.mp ha
      have nh : code L f a ≠ code L f e := fun h => hib.1 (inj hib.2 he h)
      have hs := equal (code L f a) (mem_erase.mpr ⟨nh,mem_image_of_mem _ hib.2⟩)
      rw [compare a w, compare a v]
      exact hs
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (hD.symm ▸ hi)
    exact recover L (show N₀ ≤ L.K from hK) (show L.v < 1120 from hvBound) e he _ _
      (lifted_good hf hD w hw.1 hw.2) (lifted_good hf hD v hv.1 hv.2) scores z hz
  · intro U hU
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hU
    have hsub : ((region L a ∩ markedSites : Finset Pos) : Set Pos) ⊆ points L :=
      fun _ h => region_subset L a (mem_inter.mp h).1
    have huni : Set.InjOn f ((region L a : Set Pos) ∪ (markedSites : Set Pos)) :=
      hf.mono (by
        intro x hx
        exact hx.elim (fun hr => region_subset L a hr) (fun hm' => marked_subset L hm'))
    rw [code,← hm,← image_inter_of_injOn _ _ huni,card_image_of_injOn (hf.mono hsub)]
    exact region_marked_even L a

end JR13
