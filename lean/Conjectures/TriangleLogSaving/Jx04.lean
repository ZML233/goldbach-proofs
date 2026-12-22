import Mathlib
import Conjectures.TriangleLogSaving.Je03

/- The original partition, incidence data and reconstruction coefficients
   come from By13 (carl-joseph-lee) and Je03 (jinyouzhi).

   Index the merged cell by 177. Polarization makes every unerased row
   with a nonzero difference a half of the total positive mass. If two
   such small cells are disjoint they support all mass. The four incidences
   per point and the short list of exceptional neighbours then force the
   difference to be supported at two points, ruled out by the remaining
   measurements. Otherwise the active small cells belong to one of 173
   triples. Project the linear relations onto four coordinates, omitting
   the possible active colours. A nonzero minor separates the three
   columns and the erased column. Recover the difference by base rank. -/

section
noncomputable section
open Finset JC
namespace X4
def sm := insert 177 (((range 173).erase 58).erase 115)
def col := Ico 173 177
def idx := sm ∪ col
def row (i : ℕ) := if i = 177 then JC.row 58 ∪ JC.row 115 else JC.row i
def setp (i : ℕ) : Finset Pt := univ.filter fun x => x.val ∈ row i
def rd (d : Pt → ℝ) (i : ℕ) := tot d - 2 * ∑ x ∈ setp i, d x
def ok (e : ℕ) (d m : Pt → ℝ) := ∀ i ∈ idx, i ≠ e → rd d i = 0 ∨ rd m i = 0
def sparse (e : ℕ) (d : Pt → ℝ) := ∀ i ∈ sm, i ≠ e → rd d i ≠ 0 →
    ∀ j ∈ sm, j ≠ e → rd d j ≠ 0 → ¬ Disjoint (setp i) (setp j)
end X4
end
end

section
noncomputable section
namespace X4
open Finset JC

lemma row_old {i : ℕ} (hi : i < 177) : row i = JC.row i := by
  rw [row,ite_eq_right hi.ne]

lemma rd_eq (d : JC.Pt → ℝ) (i : ℕ) (hi : i < 177) : rd d i = JC.reading d i := by
  rw [rd,setp,row_old hi,sum_filter,reading,PhaseRows.fiber]
  simp only [JC.row_mem hi]

lemma merge_disjoint : Disjoint (JC.row 58) (JC.row 115) := by
  rw [JC.row,ite_eq_left (by decide : 58 < 173),JC.row,ite_eq_left (by decide : 115 < 173),
    JC.cell_short (by decide : 58 < 173),JC.cell_short (by decide : 115 < 173)]
  decide +kernel

lemma merge_eq : row 177 = JC.row 58 ∪ JC.row 115 := by
  rw [row,ite_eq_left rfl]

lemma rd_merge (d : JC.Pt → ℝ) :
    rd d 177 = JC.reading d 58 + JC.reading d 115 - JC.tot d := by
  have h0 : setp 177 = setp 58 ∪ setp 115 := by
    ext x
    simp only [setp,mem_filter,mem_univ,true_and,mem_union,merge_eq,
      row_old (by decide : 58 < 177),row_old (by decide : 115 < 177)]
  have hd : Disjoint (setp 58) (setp 115) := by
    rw [disjoint_left]
    intro x hx hy
    have hx := (mem_filter.mp hx).2
    have hy := (mem_filter.mp hy).2
    rw [row_old (by decide : 58 < 177)] at hx
    rw [row_old (by decide : 115 < 177)] at hy
    exact disjoint_left.mp merge_disjoint hx hy
  rw [← rd_eq d 58 (by decide),← rd_eq d 115 (by decide)]
  unfold rd
  rw [h0,sum_union hd]
  ring
end X4
end
end

section
noncomputable section
namespace X4
open Finset JC PhaseRows

private lemma read_col (d : Pt → ℝ) {i : ℕ} (hi : i ∈ col) :
    rd d i = tot d - 2 * fiber (line 3) d i := by
  have h : i < 177 ∧ grp i = 3 := (block_iff (by decide : 3 < 4)).mp hi
  rw [rd_eq d i h.1,reading,h.2]

set_option maxRecDepth 6000 in
private lemma outside_pair {d m : Pt → ℝ} (hp : pos d m) {u v : ℕ}
    (hu : u ∈ col) (hv : v ∈ col) (huv : u ≠ v)
    (hu' : rd m u = 0) (hv' : rd m v = 0)
    (i : ℕ) (hi : i ∈ col) (hiu : i ≠ u) (hiv : i ≠ v) :
    rd d i = tot d ∧ rd m i ≠ 0 := by
  rw [read_col m hu] at hu'
  rw [read_col m hv] at hv'
  have heq : ∑ x, ((if line 3 x = u then m x else 0) +
      (if line 3 x = v then m x else 0)) = ∑ x, m x := by
    rw [sum_add_distrib]
    change fiber (line 3) m u + fiber (line 3) m v = tot m
    linarith
  have hz (x : Pt) (hx : line 3 x = i) : m x = 0 := by
    have hy := (sum_eq_sum_iff_of_le ?_).mp heq x (mem_univ _)
    · simpa [hx,hiu,hiv] using hy.symm
    · intro y _
      have hm := hp.1 y
      split_ifs <;> grind
  have hmd : fiber (line 3) d i = 0 := by
    refine sum_eq_zero fun x _ => ?_
    split
    · rename_i hx
      by_contra h
      exact (hp.2.1 x h).ne' (hz x hx)
    · rfl
  have hmm : fiber (line 3) m i = 0 := by
    refine sum_eq_zero fun x _ => ?_
    split
    · exact hz x (by assumption)
    · rfl
  have ht : 0 < tot m := by
    have hn : 0 < (univ.filter (fun x => 0 < m x)).card :=
      lt_of_lt_of_le (by decide : 0 < 3) hp.2.2
    obtain ⟨x,hx⟩ := card_pos.mp hn
    exact sum_pos' (s:=univ) (f:=m) (fun y _ => hp.1 y)
      ⟨x,mem_univ _,(mem_filter.mp hx).2⟩
  rw [read_col d hi,read_col m hi,hmd,hmm,mul_zero,sub_zero,sub_zero]
  exact ⟨rfl,ht.ne'⟩

private lemma spare (e u v : ℕ) : ∃ i ∈ col, i ≠ e ∧ i ≠ u ∧ i ≠ v := by
  by_contra! h
  have h0 := h 173 (by decide)
  have h1 := h 174 (by decide)
  have h2 := h 175 (by decide)
  have h3 := h 176 (by decide)
  omega

theorem colors {e : ℕ} {d m : JC.Pt → ℝ} (_he : e ∈ idx) (hp : JC.pos d m)
    (ha : ok e d m) :
    (∃ u ∈ col, ∀ i ∈ col, i ≠ e → i ≠ u → rd d i = 0) ∨
      (JC.tot d = 0 ∧ ∃ u ∈ col, ∃ v ∈ col, u ≠ v ∧
        ∀ i ∈ col, i ≠ e → i ≠ u → i ≠ v → rd d i = 0) := by
  have hc : col ⊆ idx := subset_union_right
  by_cases h : ∃ u ∈ col, u ≠ e ∧ rd d u ≠ 0
  · obtain ⟨u,hu,hue,hud⟩ := h
    by_cases h : ∃ v ∈ col, v ≠ e ∧ v ≠ u ∧ rd d v ≠ 0
    · obtain ⟨v,hv,hve,hvu,hvd⟩ := h
      have hu' := (ha u (hc hu) hue).resolve_left hud
      have hv' := (ha v (hc hv) hve).resolve_left hvd
      have h0 := outside_pair hp hu hv hvu.symm hu' hv'
      have hz (i : ℕ) (hi : i ∈ col) (hie : i ≠ e) (hiu : i ≠ u) (hiv : i ≠ v) :
          rd d i = 0 := (ha i (hc hi) hie).resolve_right (h0 i hi hiu hiv).2
      obtain ⟨i,hi,hie,hiu,hiv⟩ := spare e u v
      exact Or.inr ⟨(h0 i hi hiu hiv).1.symm.trans (hz i hi hie hiu hiv),
        u,hu,v,hv,hvu.symm,hz⟩
    · exact Or.inl ⟨u,hu,fun i hi hie hiu => by by_contra hn;exact h ⟨i,hi,hie,hiu,hn⟩⟩
  · exact Or.inl ⟨173,by decide,fun i hi hie _ => by by_contra hn;exact h ⟨i,hi,hie,hn⟩⟩
end X4
end
end

section
noncomputable section
namespace X4
open Finset JC

def smaller := ((range 173).erase 58).erase 115
def family := insert (JC.cell 58 ∪ JC.cell 115) ((JC.H.erase (JC.cell 58)).erase (JC.cell 115))

private lemma old_sub {r s : ℕ} (hr : r < 177) (hs : s < 177)
    (he : JC.row r ⊆ JC.row s) : r = s := by
  obtain ⟨ha,hb,hu⟩ := JC.markers ⟨r,hr⟩
  have h1 := (JC.row_mem hs (JC.markerA r)).mp (he ((JC.row_mem hr _).mpr ha))
  have h2 := (JC.row_mem hs (JC.markerB r)).mp (he ((JC.row_mem hr _).mpr hb))
  exact ((hu ⟨JC.grp s,JC.grp_lt s⟩ (h1.trans h2.symm)).symm.trans h1)

lemma row_fresh {i : ℕ} (hi : i < 177) : row 177 ≠ JC.row i := by
  intro h
  rw [merge_eq] at h
  have ha : 58 = i := old_sub (by decide) hi (h ▸ subset_union_left)
  have hb : 115 = i := old_sub (by decide) hi (h ▸ subset_union_right)
  omega

lemma idx_mem {i : ℕ} : i ∈ idx ↔ i = 177 ∨ i < 177 ∧ i ≠ 58 ∧ i ≠ 115 := by
  simp only [idx,sm,col,mem_union,mem_insert,mem_erase,mem_range,mem_Ico]
  omega

lemma row_inj : Set.InjOn row (↑idx : Set ℕ) := by
  intro i hi j hj he
  rcases idx_mem.mp hi with rfl|⟨hi,_,_⟩ <;>
    rcases idx_mem.mp hj with rfl|⟨hj,_,_⟩
  · rfl
  · rw [row_old hj] at he
    exact (row_fresh hj he).elim
  · rw [row_old hi] at he
    exact (row_fresh hi he.symm).elim
  · rw [row_old hi,row_old hj] at he
    exact JC.row_injective (mem_range.mpr hi) (mem_range.mpr hj) he

private lemma small_old {i : ℕ} (hi : i < 173) : JC.row i = JC.cell i := by
  rw [JC.row,ite_eq_left hi]

private lemma base_image : JC.base = (range 173).image JC.row := by
  exact image_congr fun i hi => (small_old (mem_range.mp hi)).symm

lemma family_eq : family = idx.image row := by
  rw [family,← small_old (by decide : 58 < 173),← small_old (by decide : 115 < 173),
    ← merge_eq,JC.H_image]
  ext U
  simp only [mem_insert,mem_erase,mem_image,mem_range]
  constructor
  · rintro (rfl|⟨h1,h2,i,hi,rfl⟩)
    · exact ⟨177,idx_mem.mpr (Or.inl rfl),rfl⟩
    · refine ⟨i,idx_mem.mpr (Or.inr ⟨hi,?_,?_⟩),row_old hi⟩
      · exact fun h => h2 (congrArg JC.row h)
      · exact fun h => h1 (congrArg JC.row h)
  · rintro ⟨i,hi,rfl⟩
    rcases idx_mem.mp hi with rfl|⟨h0,h1,h2⟩
    · exact Or.inl rfl
    rw [row_old h0]
    exact Or.inr ⟨fun h => h2 (old_sub h0 (by decide) h.subset),
      fun h => h1 (old_sub h0 (by decide) h.subset),i,h0,rfl⟩

lemma inter_eq : family ∩ JC.base = smaller.image row := by
  rw [family_eq,base_image]
  ext U
  constructor
  · intro h
    obtain ⟨h,k⟩ := mem_inter.mp h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨j,hj,he⟩ := mem_image.mp k
    have hj' := mem_range.mp hj
    rcases idx_mem.mp hi with rfl|⟨h0,h1,h2⟩
    · exact (row_fresh (by omega : j < 177) he.symm).elim
    have hi' := old_sub h0 (by omega : j < 177) (by rw [he,row_old h0])
    exact mem_image.mpr ⟨i,by simp only [smaller,mem_erase,mem_range];omega,rfl⟩
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    simp only [smaller,mem_erase,mem_range] at hi
    exact mem_inter.mpr ⟨mem_image_of_mem _ (idx_mem.mpr (by omega)),
      mem_image.mpr ⟨i,mem_range.mpr (by omega),(row_old (by omega)).symm⟩⟩

theorem sizes : family.card = 176 ∧ (family ∩ JC.base).card = 171 := by
  have hs : smaller ⊆ idx := by
    intro i hi
    simp only [smaller,mem_erase,mem_range] at hi
    exact idx_mem.mpr (by omega)
  have hi : Set.InjOn row (↑smaller : Set ℕ) := row_inj.mono hs
  rw [inter_eq,family_eq,card_image_of_injOn row_inj,card_image_of_injOn hi]
  decide +kernel

theorem family_even (U : Finset ℕ) (hu : U ∈ family) : Even (U ∩ JC.S).card := by
  rw [family_eq] at hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  rcases idx_mem.mp hi with rfl|⟨h0,_,_⟩
  · have ha : JC.row 58 ∈ JC.H := by rw [JC.H_image];exact mem_image_of_mem _ (by decide)
    have hb : JC.row 115 ∈ JC.H := by rw [JC.H_image];exact mem_image_of_mem _ (by decide)
    rw [merge_eq,union_inter_distrib_right,card_union_of_disjoint
      (merge_disjoint.mono inter_subset_left inter_subset_left)]
    exact (JC.family_even _ ha).add (JC.family_even _ hb)
  · rw [row_old h0]
    exact JC.family_even _ (by rw [JC.H_image];exact mem_image_of_mem _ (mem_range.mpr h0))
end X4
end
end

section
noncomputable section
namespace X4
open Finset JC

-- The polarization argument adapts the proof of JC.reading_orth in Je03.
private lemma rd_balance (r : ℕ) (w : ℕ → ℝ) :
    rd (fun i => w i.val) r = JC.balance (row r) w := by
  unfold rd tot setp JC.balance D
  rw [← Fin.sum_univ_eq_sum_range (fun i => if i ∈ row r then -w i else w i),
    sum_filter,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  split <;> ring

private lemma rd_orth (r : ℕ) (w v : ℕ → ℝ)
    (h : JC.balance (row r) w ^ 2 = JC.balance (row r) v ^ 2) :
    rd (fun i => w i.val - v i.val) r = 0 ∨ rd (fun i => w i.val + v i.val) r = 0 := by
  rw [rd_balance r (fun i => w i - v i),rd_balance r (fun i => w i + v i)]
  have hm : JC.balance (row r) (fun i => w i - v i) =
      JC.balance (row r) w - JC.balance (row r) v := by
    unfold JC.balance
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    split <;> ring
  have hp : JC.balance (row r) (fun i => w i + v i) =
      JC.balance (row r) w + JC.balance (row r) v := by
    unfold JC.balance
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split <;> ring
  rw [hm,hp,← mul_eq_zero]
  linarith only [h]

private lemma recover (sound : ∀ e ∈ idx, ∀ d m : JC.Pt → ℝ, JC.pos d m → ok e d m → d = 0)
    (E : Finset ℕ) (he : E ∈ family) (w v : ℕ → ℝ)
    (hw : (∀ i ∈ D, 0 ≤ w i) ∧ 3 ≤ (D.filter fun i => 0 < w i).card)
    (hv : (∀ i ∈ D, 0 ≤ v i) ∧ 3 ≤ (D.filter fun i => 0 < v i).card)
    (hs : ∀ U ∈ family.erase E, JC.balance U w ^ 2 = JC.balance U v ^ 2)
    (i : ℕ) (hi : i ∈ D) : w i = v i := by
  rw [family_eq] at he
  obtain ⟨e,hie,heq⟩ := mem_image.mp he
  subst E
  have hp := JC.polar_pos w v hw.1 hv.1 hw.2
  have ha : ok e (fun j => w j.val - v j.val) (fun j => w j.val + v j.val) := by
    intro r hr hn
    have hne : row r ≠ row e := fun h => hn (@row_inj r hr e hie h)
    have hm : row r ∈ family := by rw [family_eq];exact mem_image_of_mem row hr
    exact rd_orth r w v (hs _ (mem_erase.mpr ⟨hne,hm⟩))
  have hd := sound e hie (fun j => w j.val - v j.val) (fun j => w j.val + v j.val) hp ha
  exact sub_eq_zero.mp (congrFun hd ⟨i,mem_range.mp hi⟩)
end X4
end

namespace X4
lemma finish (sound : ∀ e ∈ idx, ∀ d m : JC.Pt → ℝ, JC.pos d m → ok e d m → d = 0) :
  (open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let robust := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
let D := Finset.range 171
let rel : ℕ := 1947006162945369443858205634890126033527866820221024
let S := D.filter fun x => (rel / 2^x) % 2 = 1
let tape : ℕ := 28909130065363589940378769380178242605963801500926375613279547741418311631938536238484260256027709690487399551283567147631629599043244397044646018938410129130422655221269790849745482387284177593992302011068400732346266456358572011624251469484379390577978019585792297794639172766306851433070970475199572450327100560581036369836931443663009823367666850489308542227658522616775960384338823771191503617273436925122836687897686165554685600295902662276055705833424102417353514153707000572002419421512369303731723071612667607976469312121512504160129159566222391732301699881804105496446245435927708787532072497141480383066235272006951654883818677244287573591876463442064544908689820725566321042813635790525023862872384984365209477469437552654082761542477326312394415300299280180614928859466523451196042438867661999573601358591046384559313589118685010791612177482690644788289325223573316624396764286956961629049078217186946810653386496001580964013947879229216984358693247100468101063043582858396585539198682652298622385859279541183047032969598932969369527645500652730495078761210960920143389025359258407414598973709643983404715123951543338266742966989763628411500861998516474815607682134607238429772363992932177672668267064324983964187801249230449871069150028
let cell := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 3, (tape / 2^(24*i + 8*j)) % 256 = x+1
let base := (Finset.range 173).image cell
let palette : ℕ := 7922698951187365427906264538397875280285811307519989030984959713236994608607843884172669261073012799720
let group := fun j : ℕ => D.filter fun x => (palette / 2^(2*x)) % 4 = j
let H := base ∪ (Finset.range 4).image group
let H' := insert (cell 58 ∪ cell 115) ((H.erase (cell 58)).erase (cell 115))
H'.card = 176 ∧ (H' ∩ base).card = 171 ∧
  (∀ U ∈ H', Even (U ∩ S).card) ∧ robust D H') := by
  exact ⟨sizes.1,sizes.2,X4.family_even,X4.recover sound⟩
end X4
end

section
namespace X4
def cliques : List (ℕ × ℕ × ℕ) := [
  (0, 68, 121),
  (0, 81, 156),
  (0, 93, 135),
  (1, 72, 171),
  (1, 76, 161),
  (1, 94, 160),
  (2, 67, 132),
  (2, 82, 119),
  (2, 95, 133),
  (3, 61, 162),
  (3, 83, 163),
  (3, 103, 149),
  (4, 64, 122),
  (4, 98, 142),
  (4, 109, 120),
  (5, 57, 177),
  (5, 95, 167),
  (5, 108, 159),
  (6, 59, 124),
  (6, 98, 154),
  (6, 104, 136),
  (7, 85, 153),
  (7, 89, 158),
  (7, 105, 121),
  (8, 106, 139),
  (8, 108, 128),
  (8, 113, 170),
  (9, 60, 154),
  (9, 84, 161),
  (9, 96, 132),
  (10, 86, 147),
  (10, 109, 138),
  (10, 111, 159),
  (11, 59, 172),
  (11, 74, 136),
  (11, 97, 153),
  (12, 66, 151),
  (12, 78, 172),
  (12, 97, 123),
  (13, 62, 132),
  (13, 80, 160),
  (13, 82, 165),
  (14, 61, 169),
  (14, 66, 171),
  (14, 87, 144),
  (15, 78, 116),
  (15, 79, 165),
  (15, 114, 131),
  (16, 83, 153),
  (16, 91, 168),
  (16, 94, 157),
  (17, 72, 162),
  (17, 75, 145),
  (17, 108, 156),
  (18, 68, 130),
  (18, 105, 118),
  (18, 105, 164),
  (18, 107, 118),
  (19, 84, 139),
  (19, 103, 127),
  (19, 114, 150),
  (20, 68, 139),
  (20, 95, 142),
  (20, 112, 149),
  (21, 70, 156),
  (21, 84, 155),
  (21, 93, 123),
  (22, 60, 126),
  (22, 74, 151),
  (22, 106, 143),
  (23, 79, 155),
  (23, 89, 130),
  (23, 110, 129),
  (24, 74, 131),
  (24, 77, 137),
  (24, 110, 172),
  (25, 80, 170),
  (25, 81, 131),
  (25, 91, 141),
  (26, 60, 122),
  (26, 75, 141),
  (26, 101, 152),
  (27, 62, 140),
  (27, 99, 120),
  (27, 114, 135),
  (28, 88, 117),
  (28, 90, 163),
  (28, 107, 134),
  (29, 92, 155),
  (29, 101, 138),
  (29, 149, 177),
  (30, 71, 137),
  (30, 87, 162),
  (30, 99, 167),
  (31, 73, 166),
  (31, 83, 122),
  (31, 105, 118),
  (32, 63, 154),
  (32, 86, 164),
  (32, 113, 166),
  (33, 62, 177),
  (33, 85, 127),
  (33, 104, 170),
  (34, 63, 157),
  (34, 64, 117),
  (34, 89, 143),
  (35, 69, 145),
  (35, 80, 137),
  (35, 97, 152),
  (36, 61, 152),
  (36, 77, 140),
  (36, 102, 147),
  (37, 65, 125),
  (37, 70, 126),
  (37, 106, 123),
  (38, 70, 158),
  (38, 71, 151),
  (38, 111, 134),
  (39, 63, 119),
  (39, 65, 144),
  (39, 78, 118),
  (40, 76, 129),
  (40, 100, 135),
  (40, 104, 146),
  (41, 88, 133),
  (41, 98, 164),
  (41, 112, 145),
  (42, 69, 165),
  (42, 71, 138),
  (42, 73, 134),
  (43, 72, 163),
  (43, 92, 146),
  (43, 102, 161),
  (44, 57, 142),
  (44, 66, 128),
  (44, 69, 159),
  (45, 86, 148),
  (45, 88, 150),
  (45, 91, 136),
  (46, 77, 148),
  (46, 81, 157),
  (46, 109, 146),
  (47, 67, 169),
  (47, 73, 121),
  (47, 113, 124),
  (48, 87, 158),
  (48, 96, 126),
  (48, 107, 120),
  (49, 65, 140),
  (49, 67, 167),
  (49, 92, 127),
  (50, 82, 166),
  (50, 99, 144),
  (50, 110, 148),
  (51, 75, 150),
  (51, 93, 171),
  (51, 100, 125),
  (52, 94, 125),
  (52, 102, 133),
  (52, 102, 147),
  (52, 112, 147),
  (53, 76, 124),
  (53, 90, 119),
  (53, 130, 177),
  (54, 64, 168),
  (54, 79, 169),
  (54, 111, 129),
  (55, 96, 128),
  (55, 101, 168),
  (55, 103, 141),
  (56, 85, 143),
  (56, 90, 160),
  (56, 100, 116)]
end X4
end

section
noncomputable section
namespace X4
open Finset JC
abbrev Tri := ℕ × ℕ × ℕ
abbrev Quad := ℤ × ℤ × ℤ × ℤ

def first (i : ℕ) : ℤ := if i < 57 then 1 else 0
def second (i : ℕ) : ℤ := 56 * first i - if 57 ≤ i ∧ i < 115 then 55 else 0
def third (i : ℕ) : ℤ := 56 * first i - if 115 ≤ i ∧ i < 173 then 55 else 0
def vc (z i : ℕ) : ℤ :=
  if z = 0 then second i + third i - first i - if i = 177 then 55 else 0
  else if z = 1 then first i else
    second i * JC.coeff z 58 + third i * JC.coeff z 115 -
    (csum z - denom)*first i + (if i < 173 then 55*JC.coeff z i else 0) -
    if i = z then 55*denom else 0

def charts : List Tri := [(173,174,175),(173,174,176),(173,175,176),(174,175,176),
  (173,174,1),(173,175,1),(173,176,1),(174,175,1),(174,176,1),(175,176,1)]
def verts (s : Tri) := sm ∪ (col ∩ {s.1,s.2.1,s.2.2})

def proj (s : Tri) (i : ℕ) : Quad := (vc 0 i,vc s.1 i,vc s.2.1 i,vc s.2.2 i)
def wedge (a0 b0 c0 : Quad) : Quad :=
  let (a,b,c,d) := a0
  let (e,f,g,h) := b0
  let (i,j,k,l) := c0
  let p := e*j-f*i
  let q := e*k-g*i
  let r := e*l-h*i
  let s := f*k-g*j
  let t := f*l-h*j
  let u := g*l-h*k
  (b*u-c*t+d*s,-a*u+c*r-d*q,a*t-b*r+d*p,-a*s+b*q-c*p)

def dot4 (a b : Quad) : ℤ :=
  a.1*b.1 + a.2.1*b.2.1 + a.2.2.1*b.2.2.1 + a.2.2.2*b.2.2.2

def checkTriple (s c : Tri) : Bool :=
  let w := wedge (proj s c.1) (proj s c.2.1) (proj s c.2.2)
  (List.range 178).all fun i =>
    i == c.1 || i == c.2.1 || i == c.2.2 || i == 58 || i == 115 ||
    (173 ≤ i && i < 177 && i != s.1 && i != s.2.1 && i != s.2.2) ||
    dot4 w (proj s i) != 0
end X4
end
end

section
noncomputable section
namespace X4
open Finset JC
def inc (x : JC.Pt) := idx.filter fun i => x ∈ setp i
def good (e i j : ℕ) (x : JC.Pt) := x ∈ setp i ∧
  ∀ r ∈ idx, x ∈ setp r → r ≠ i → r ≠ e → ¬ Disjoint (setp r) (setp j)
end X4
end
end

section
noncomputable section
namespace X4
open JC Finset
def merge (i : ℕ) := if i = 58 ∨ i = 115 then 177 else i
def anc (x : Pt) : Finset ℕ :=
  {line 0 x, merge (line 1 x), merge (line 2 x), line 3 x}
def raw (i : ℕ) := if i = 177 then short 58 ∪ short 115 else short i
def toPt (n : ℕ) : Pt := ⟨n % 171,Nat.mod_lt _ (by decide)⟩
def tiny (i : ℕ) := (raw i).image toPt
def bars (i : ℕ) := (tiny i).biUnion anc

lemma sm_iff {i : ℕ} : i ∈ sm ↔ i = 177 ∨ (i < 173 ∧ i ≠ 58 ∧ i ≠ 115) := by
  simp only [sm,mem_insert,mem_erase,mem_range]; tauto

lemma idx_iff {i : ℕ} : i ∈ idx ↔ i = 177 ∨ (i < 177 ∧ i ≠ 58 ∧ i ≠ 115) := by
  rw [idx,mem_union,sm_iff,col,mem_Ico]
  omega

lemma row_of_sm {i : ℕ} (hi : i ∈ sm) : X4.row i = raw i := by
  unfold X4.row raw
  split
  · simp only [JC.row,ite_eq_left (by decide : 58 < 173),ite_eq_left (by decide : 115 < 173),
      cell_short (by decide : 58 < 173),cell_short (by decide : 115 < 173)]
  · have h : i < 173 := by rw [sm_iff] at hi;omega
    rw [JC.row,ite_eq_left h,cell_short h]

lemma setp_tiny {i : ℕ} (hi : i ∈ sm) : setp i = tiny i := by
  ext x
  simp only [setp,mem_filter,mem_univ,true_and,row_of_sm hi,tiny,mem_image]
  constructor
  · intro hx
    exact ⟨x.val,hx,Fin.ext (Nat.mod_eq_of_lt x.isLt)⟩
  · rintro ⟨n,hn,rfl⟩
    have h : ∀ j ∈ sm, ∀ a ∈ raw j, a < 171 := by decide +kernel
    simpa only [toPt,Nat.mod_eq_of_lt (h _ hi _ hn)] using hn

lemma inc_anc (x : Pt) : inc x = anc x := by
  have hh {i : ℕ} (hi : i < 177) : x.val ∈ JC.row i ↔
      i = line 0 x ∨ i = line 1 x ∨ i = line 2 x ∨ i = line 3 x := by
    rw [row_mem hi]
    constructor
    · have h := grp_lt i
      interval_cases he : grp i <;> simp_all only [eq_comm,or_true,true_or,implies_true]
    · rintro (rfl|rfl|rfl|rfl)
      all_goals
        first
        | rw [((block_iff (by decide : 0 < 4)).mp (line_mem 0 x)).2]
        | rw [((block_iff (by decide : 1 < 4)).mp (line_mem 1 x)).2]
        | rw [((block_iff (by decide : 2 < 4)).mp (line_mem 2 x)).2]
        | rw [((block_iff (by decide : 3 < 4)).mp (line_mem 3 x)).2]
  have h0 := line_mem 0 x
  have h1 := line_mem 1 x
  have h2 := line_mem 2 x
  have h3 := line_mem 3 x
  change line 0 x ∈ range 57 at h0
  change line 1 x ∈ Ico 57 115 at h1
  change line 2 x ∈ Ico 115 173 at h2
  change line 3 x ∈ Ico 173 177 at h3
  simp only [mem_range,mem_Ico] at h0 h1 h2 h3
  ext i
  rw [inc,mem_filter,idx_iff,setp,mem_filter,propext (iff_true_intro (mem_univ x)),true_and,X4.row]
  simp only [anc,mem_insert,mem_singleton]
  by_cases hi : i = 177
  · rw [ite_eq_left hi,mem_union,hh (by decide : 58 < 177),hh (by decide : 115 < 177)]
    unfold merge
    split_ifs <;> omega
  rw [ite_eq_right hi]
  by_cases h : i < 177
  · rw [hh h]
    unfold merge
    split_ifs <;> omega
  unfold merge
  split_ifs <;> omega

lemma inc_card (x : Pt) : (inc x).card = 4 := by
  rw [inc_anc]
  have h : ∀ y : Pt, (anc y).card = 4 := by decide +kernel
  exact h x

lemma bar_iff {i j : ℕ} (hi : i ∈ sm) (hj : j ∈ idx) :
    j ∈ bars i ↔ ¬ Disjoint (setp i) (setp j) := by
  rw [bars,mem_biUnion,← setp_tiny hi,not_disjoint_iff]
  simp only [← inc_anc,inc,mem_filter,hj,true_and]

end X4
end
end

section
noncomputable section
namespace X4
open Finset JC

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private lemma quickCheck : ∀ z ∈ insert 0 (insert 1 col), ∀ x : Pt,
    (∑ i ∈ idx, vc z i) - 2 * (∑ i ∈ anc x, vc z i) =
      if z = 1 then 55 else 0 := by decide +kernel

lemma dual (d : JC.Pt → ℝ) (z : ℕ) (hz : z = 0 ∨ z = 1 ∨ z ∈ col) :
    (∑ i ∈ idx, (vc z i : ℝ) * rd d i) = if z = 1 then 55 * JC.tot d else 0 := by
  have he (x : Pt) : (∑ i ∈ idx, (vc z i:ℝ)) - 2 * (∑ i ∈ inc x, (vc z i:ℝ)) =
      if z = 1 then 55 else 0 := by
    rw [inc_anc]
    exact_mod_cast quickCheck z (by simp only [mem_insert];exact hz) x
  have h (x : Pt) :
      (∑ i ∈ idx, (vc z i:ℝ) * (d x - 2 * (if x ∈ setp i then d x else 0))) =
      (if z = 1 then 55 else 0) * d x := by
    rw [← he x, sub_mul,sum_mul,mul_assoc,sum_mul,inc,sum_filter,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    split <;> ring
  calc
    _ = ∑ i ∈ idx, ∑ x : Pt, (vc z i:ℝ) * (d x - 2 * (if x ∈ setp i then d x else 0)) := by
      refine sum_congr rfl fun i _ => ?_
      simp only [rd,tot,setp,sum_filter,mul_sum,← sum_sub_distrib,mem_filter,mem_univ,true_and]
    _ = _ := by
      rw [sum_comm]
      simp only [h,← mul_sum,tot]
      split <;> simp
lemma rd_injective (d : JC.Pt → ℝ) (h : ∀ i ∈ sm, rd d i = 0) : d = 0 := by
  have hl (i : ℕ) (hi : i < 173) (hn : i ≠ 58) (hn' : i ≠ 115) : reading d i = 0 := by
    rw [← rd_eq d i (by omega)]
    apply h
    simp only [sm,mem_insert,mem_erase,mem_range]
    omega
  have ht : tot d = 0 := by
    have hh : (∑ r ∈ block 0, reading d r) = 0 := by
      refine sum_eq_zero fun r hr => ?_
      have h0 : r < 57 := mem_range.mp hr
      exact hl r (by omega) (by omega) (by omega)
    rw [sum_reading _ (by decide : 0 < 4),show (block 0).card = 57 by decide] at hh
    norm_num at hh
    linarith
  have hs (g : ℕ) (hg : g < 3) : ∀ r ∈ block g, reading d r = 0 := by
    intro r hr
    have hs : (∑ j ∈ block g, reading d j) = 0 := by
      rw [sum_reading d (by omega : g < 4),ht,mul_zero]
    have hi : r < 173 := by unfold block at hr;split_ifs at hr <;> simp only [mem_range,mem_Ico] at hr <;> omega
    by_cases hn : r ≠ 58 ∧ r ≠ 115
    · exact hl r hi hn.1 hn.2
    rw [sum_eq_single_of_mem r hr] at hs
    · exact hs
    · intro j hj hjr
      unfold block at hr hj
      split_ifs at hr hj <;> simp only [mem_range,mem_Ico] at hr hj <;>
        exact hl j (by omega) (by omega) (by omega)
  apply JC.base_rank
  intro g hg
  rintro ⟨i,hi⟩
  apply hi
  by_cases hmem : i ∈ block g
  · have he := hs g hg i hmem
    rw [reading,ht,((block_iff (by omega : g < 4)).mp hmem).2] at he
    linarith
  · refine sum_eq_zero fun x _ => ?_
    exact ite_eq_right (by intro hx; exact hmem (hx ▸ line_mem g x))
end X4
end
end

section
noncomputable section
namespace X4
open Finset JC

lemma wedge_zero (a b c : Quad) :
    dot4 (wedge a b c) a = 0 ∧ dot4 (wedge a b c) b = 0 ∧ dot4 (wedge a b c) c = 0 := by
  simp only [dot4,wedge]
  constructor
  · ring
  constructor <;> ring

lemma wedge_rotate (a b c d : Quad) (h : dot4 (wedge a b c) d ≠ 0) :
    dot4 (wedge b c d) a ≠ 0 := by
  have hr : dot4 (wedge b c d) a = -dot4 (wedge a b c) d := by
    simp only [dot4,wedge]
    ring
  rw [hr]; exact neg_ne_zero.mpr h

def ZeroSum (d : Pt → ℝ) (s : Tri) :=
  ∀ w : Quad, ∑ i ∈ idx, (dot4 w (proj s i) : ℝ) * rd d i = 0

lemma elim_one {d : Pt → ℝ} {s : Tri} (h : ZeroSum d s) (w : Quad)
    {j : ℕ} (hj : j ∈ idx) (hn : dot4 w (proj s j) ≠ 0)
    (hrest : ∀ i ∈ idx, i ≠ j → rd d i = 0 ∨ dot4 w (proj s i) = 0) :
    rd d j = 0 := by
  have he := h w
  rw [sum_eq_single_of_mem j hj] at he
  · exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast hn)
  · intro i hi hij
    rcases hrest i hi hij with h|h <;> simp [h]

lemma forgotten (s : Tri) {i : ℕ} (hi : i ∈ idx) (hout : i ∉ verts s) (w : Quad) :
    dot4 w (proj s i) = 0 := by
  have hc : i ∈ col := (mem_union.mp hi).resolve_left fun h => hout (mem_union_left _ h)
  have hx : i ∉ ({s.1,s.2.1,s.2.2} : Finset ℕ) := fun h =>
    hout (mem_union_right _ (mem_inter.mpr ⟨hc,h⟩))
  simp only [mem_insert,mem_singleton,not_or] at hx
  obtain ⟨hi,hj⟩ := mem_Ico.mp hc
  have hz (z : ℕ) (h : i ≠ z) : vc z i = 0 := by
    simp [vc,first,second,third,h,show ¬i < 57 by omega,show ¬i < 115 by omega,
      show ¬i < 173 by omega,show i ≠ 177 by omega]
  simp [dot4,proj,hz _ hx.1,hz _ hx.2.1,hz _ hx.2.2,hz 0 (by omega)]

lemma remove_fourth {d : Pt → ℝ} {s : Tri} (h : ZeroSum d s) (a b c e : ℕ)
    (hne : e ≠ a → e ≠ b → e ≠ c →
       dot4 (wedge (proj s a) (proj s b) (proj s c)) (proj s e) ≠ 0)
    (hs : ∀ i ∈ verts s, i ≠ e → i ≠ a → i ≠ b → i ≠ c → rd d i = 0) :
    ∀ i ∈ verts s, i ≠ a → i ≠ b → i ≠ c → rd d i = 0 := by
  intro i hi ha hb hc
  by_cases he : i = e
  · subst i
    have hi' : e ∈ idx := (union_subset_union (Subset.refl sm)
      (inter_subset_left (s₁:=col) (s₂:={s.1,s.2.1,s.2.2}))) hi
    refine elim_one h _ hi' (hne ha hb hc) ?_
    intro i hidx hne'
    by_cases hm : i ∈ verts s
    · obtain ⟨xa,xb,xc⟩ := wedge_zero (proj s a) (proj s b) (proj s c)
      by_cases h1 : i = a
      · exact .inr (h1.symm ▸ xa)
      by_cases h2 : i = b
      · exact .inr (h2.symm ▸ xb)
      by_cases h3 : i = c
      · exact .inr (h3.symm ▸ xc)
      exact .inl (hs i hm hne' h1 h2 h3)
    · exact .inr (forgotten s hidx hm _)
  exact hs i hi he ha hb hc

lemma eliminate {d : Pt → ℝ} {s : Tri} (h : ZeroSum d s) (a b c u : ℕ)
    (hdet : dot4 (wedge (proj s a) (proj s b) (proj s c)) (proj s u) ≠ 0)
    (h1 : ∀ i ∈ verts s, i ≠ a → i ≠ b → i ≠ c → rd d i = 0) :
    ∀ i ∈ verts s, rd d i = 0 := by
  have h2 := remove_fourth h b c u a (fun _ _ _ => wedge_rotate _ _ _ _ hdet)
    (fun i hi ha hb hc _ => h1 i hi ha hb hc)
  have h3 := remove_fourth h c u a b
    (fun _ _ _ => wedge_rotate _ _ _ _ (wedge_rotate _ _ _ _ hdet))
    (fun i hi hb hc hu _ => h2 i hi hb hc hu)
  have h4 := remove_fourth h u a b c
    (fun _ _ _ => wedge_rotate _ _ _ _ (wedge_rotate _ _ _ _ (wedge_rotate _ _ _ _ hdet)))
    (fun i hi hc hu ha _ => h3 i hi hc hu ha)
  have hne := wedge_zero (proj s a) (proj s b) (proj s c)
  have hn : u ≠ a ∧ u ≠ b ∧ u ≠ c := by
    refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> tauto
  have hab : a ≠ b := by
    rintro rfl
    apply hdet
    simp only [dot4,wedge]; ring
  have hac : a ≠ c := by
    rintro rfl
    apply hdet
    simp only [dot4,wedge]; ring
  have hbc : b ≠ c := by
    rintro rfl
    apply hdet
    simp only [dot4,wedge]; ring
  intro i hi
  by_cases hiu : i = u
  · subst i; exact h1 _ hi hn.1 hn.2.1 hn.2.2
  by_cases hia : i = a
  · subst i; exact h2 _ hi hab hac hiu
  by_cases hib : i = b
  · subst i; exact h3 _ hi hbc hiu hia
  exact h4 _ hi hiu hia hib
end X4
end
end

section
noncomputable section
namespace X4
open Finset JC

def Dual (d : Pt → ℝ) := ∀ z : ℕ, z = 0 ∨ z = 1 ∨ z ∈ col →
    (∑ i ∈ idx, (vc z i : ℝ) * rd d i) = if z = 1 then 55 * tot d else 0

lemma chart_info : ∀ s ∈ charts, s.1 ∈ col ∧ s.2.1 ∈ col ∧ (s.2.2 = 1 ∨ s.2.2 ∈ col) := by
  decide +kernel

lemma chart_zero {d : Pt → ℝ} (h : Dual d) (s : Tri) (hs : s ∈ charts)
    (ht : s.2.2 = 1 → tot d = 0) : ZeroSum d s := by
  have hcol {z : ℕ} (hz : z ∈ col) : (∑ i ∈ idx, (vc z i : ℝ) * rd d i) = 0 := by
    have hz' : z ≠ 1 := by have := mem_Ico.mp hz; omega
    rw [h z (.inr (.inr hz)),ite_eq_right hz']
  obtain ⟨ha,hb,hc⟩ := chart_info s hs
  have h0 := h 0 (.inl rfl)
  norm_num at h0
  have h1 := hcol ha
  have h2 := hcol hb
  have h3 : (∑ i ∈ idx, (vc s.2.2 i : ℝ) * rd d i) = 0 := by
    rcases hc with he|hc
    · rw [h s.2.2 (.inr (.inl he)),ite_eq_left he,ht he,mul_zero]
    exact hcol hc
  intro w
  simp only [dot4,proj,Int.cast_add,Int.cast_mul,add_mul,mul_assoc,
    sum_add_distrib,← mul_sum,h0,h1,h2,h3,mul_zero,add_zero]

lemma choose_one : ∀ u ∈ col, ∃ s ∈ charts, s.2.2 ≠ 1 ∧ u ∉ verts s := by decide +kernel
lemma choose_two : ∀ u ∈ col, ∀ v ∈ col, u ≠ v → ∃ s ∈ charts,
    u ∉ verts s ∧ v ∉ verts s := by decide +kernel

lemma pick {e : ℕ} {d m : Pt → ℝ} (he : e ∈ idx) (hp : pos d m)
    (ha : ok e d m) (hd : Dual d) : ∃ s ∈ charts,
    ZeroSum d s ∧ ∀ i ∈ verts s, i ∈ col → i ≠ e → rd d i = 0 := by
  rcases colors he hp ha with ⟨u,hu,h⟩|⟨ht,u,hu,v,hv,hne,h⟩
  · obtain ⟨s,hs,hc,hn⟩ := choose_one u hu
    refine ⟨s,hs,chart_zero hd s hs (fun he => (hc he).elim),fun i hi hi' ine =>
      h i hi' ine (fun eq => hn (eq ▸ hi))⟩
  obtain ⟨s,hs,hn,hn'⟩ := choose_two u hu v hv hne
  exact ⟨s,hs,chart_zero hd s hs (fun _ => ht),fun i hi hi' ine =>
    h i hi' ine (fun eq => hn (eq ▸ hi)) (fun eq => hn' (eq ▸ hi))⟩

lemma certify {s c : Tri} (h : checkTriple s c = true) (i : ℕ) (hi : i ∈ verts s)
    (ha : i ≠ c.1) (hb : i ≠ c.2.1) (hc : i ≠ c.2.2) :
    dot4 (wedge (proj s c.1) (proj s c.2.1) (proj s c.2.2)) (proj s i) ≠ 0 := by
  simp only [verts,mem_union,sm,mem_insert,mem_erase,mem_range,col,mem_inter,mem_Ico,
    mem_singleton] at hi
  have hi' : i < 178 := by omega
  unfold checkTriple at h
  have hv := List.all_eq_true.mp h i (List.mem_range.mpr hi')
  simp only [Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at hv
  omega

lemma in_small : ∀ c ∈ cliques, c.1 ∈ sm ∧ c.2.1 ∈ sm ∧ c.2.2 ∈ sm := by decide +kernel

lemma alone {s c : Tri} (hs : s ∈ charts) (hc : c ∈ cliques) (hh : checkTriple s c = true)
    (d : Pt → ℝ) (hz : ZeroSum d s) (e : ℕ)
    (hm : ∀ i ∈ sm, i ≠ e → i ≠ c.1 → i ≠ c.2.1 → i ≠ c.2.2 → rd d i = 0)
    (hcol : ∀ i ∈ verts s, i ∈ col → i ≠ e → rd d i = 0) :
    ∀ i ∈ sm, rd d i = 0 := by
  have hu := (chart_info s hs).1
  have hv : s.1 ∈ verts s := mem_union_right _ (mem_inter.mpr ⟨hu,mem_insert_self _ _⟩)
  have hn (i : ℕ) (h : i ∈ sm) : s.1 ≠ i := by
    simp only [sm,mem_insert,mem_erase,mem_range] at h
    have := mem_Ico.mp hu
    omega
  obtain ⟨h1,h2,h3⟩ := in_small c hc
  have hdet := certify hh s.1 hv (hn _ h1) (hn _ h2) (hn _ h3)
  have hbase : ∀ i ∈ verts s, i ≠ c.1 → i ≠ c.2.1 → i ≠ c.2.2 → rd d i = 0 := by
    by_cases he : e ∈ verts s
    · refine remove_fourth hz _ _ _ e (certify hh e he) ?_
      intro i hi he' ha hb hc
      rcases mem_union.mp hi with h|h
      · exact hm i h he' ha hb hc
      exact hcol i hi (mem_inter.mp h).1 he'
    intro i hi ha hb hc
    have hn' : i ≠ e := fun h => he (h ▸ hi)
    rcases mem_union.mp hi with h|h
    · exact hm i h hn' ha hb hc
    exact hcol i hi (mem_inter.mp h).1 hn'
  exact fun i hi => eliminate hz _ _ _ _ hdet hbase i (mem_union_left _ hi)

end X4
end
end

section
namespace X4
open Finset JC
theorem sound_of (checks : ∀ s ∈ charts, cliques.all (checkTriple s) = true)
    (hs : ∀ {e : ℕ} {d m : JC.Pt → ℝ}, e ∈ idx → JC.pos d m → ok e d m → sparse e d)
    (hc : ∀ {e : ℕ} {d : JC.Pt → ℝ}, sparse e d →
      ∃ c ∈ cliques, ∀ i ∈ sm, i ≠ e → i ≠ c.1 → i ≠ c.2.1 → i ≠ c.2.2 → rd d i = 0) :
    ∀ e ∈ idx, ∀ d m : Pt → ℝ, pos d m → ok e d m → d = 0 := by
  intro e he d m hp ha
  obtain ⟨s,hs',hz,hcol⟩ := pick he hp ha (dual d)
  obtain ⟨c,hc',hm⟩ := hc (hs he hp ha)
  exact rd_injective d (alone hs' hc' (List.all_eq_true.mp (checks s hs') c hc') d hz e hm hcol)
end X4
end

section
namespace X4
open Finset

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
lemma triple0 : cliques.all (checkTriple (173, 174, 175)) = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
lemma triple1 : cliques.all (checkTriple (173, 174, 176)) = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
lemma triple2 : cliques.all (checkTriple (173, 175, 176)) = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
lemma triple3 : cliques.all (checkTriple (174, 175, 176)) = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
lemma triple4 : cliques.all (checkTriple (173, 174, 1)) = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
lemma triple5 : cliques.all (checkTriple (173, 175, 1)) = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
lemma triple6 : cliques.all (checkTriple (173, 176, 1)) = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
lemma triple7 : cliques.all (checkTriple (174, 175, 1)) = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
lemma triple8 : cliques.all (checkTriple (174, 176, 1)) = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
lemma triple9 : cliques.all (checkTriple (175, 176, 1)) = true := by decide +kernel

theorem checked (s : Tri) (hs : s ∈ charts) : cliques.all (checkTriple s) = true := by
  simp only [charts,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact triple0
  · exact triple1
  · exact triple2
  · exact triple3
  · exact triple4
  · exact triple5
  · exact triple6
  · exact triple7
  · exact triple8
  · exact triple9
end X4
end

section
noncomputable section
namespace X4
open JC Finset

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
lemma union_checked : ∀ r ∈ sm,
    ((tiny r).biUnion fun x => (anc x).erase r).card = ∑ x ∈ tiny r, ((anc x).erase r).card := by
  decide +kernel

lemma uniq_checked (r : ℕ) (hr : r ∈ sm) (x : Pt) (hx : x ∈ tiny r) (y : Pt)
    (hy : y ∈ tiny r) (hxy : x ≠ y) : (anc x ∩ anc y).card ≤ 1 := by
  let u := fun x => (anc x).erase r
  have eq : ((tiny r).biUnion u).card = ∑ a ∈ tiny r, (u a).card := union_checked r hr
  rw [← insert_erase hx,biUnion_insert,sum_insert (notMem_erase _ _)] at eq
  have he : Disjoint (u x) (((tiny r).erase x).biUnion u) := by
    rw [← card_union_eq_card_add_card]
    refine le_antisymm (card_union_le ..) ?_
    rw [eq]
    exact Nat.add_le_add_left card_biUnion_le _
  have h {j : ℕ} (hj : j ∈ anc x ∩ anc y) : j = r := by
    by_contra hn
    obtain ⟨hxj,hyj⟩ := mem_inter.mp hj
    exact disjoint_left.mp he (mem_erase.mpr ⟨hn,hxj⟩)
      (mem_biUnion.mpr ⟨y,mem_erase.mpr ⟨hxy.symm,hy⟩,mem_erase.mpr ⟨hn,hyj⟩⟩)
  exact card_le_one_iff.mpr fun {_ _} hi hj => (h hi).trans (h hj).symm

lemma inc_uniq {x y : JC.Pt} (hxy : x ≠ y) {i j : ℕ} (hi : i ∈ inc x) (hi' : i ∈ inc y)
    (hj : j ∈ inc x) (hj' : j ∈ inc y) : i = j := by
  have h {r : ℕ} (hr : r ∈ inc x) (hr' : r ∈ inc y) (hs : r ∈ sm) : i = j := by
    have hx := (mem_filter.mp hr).2
    have hy := (mem_filter.mp hr').2
    rw [setp_tiny hs] at hx hy
    rw [inc_anc] at hi hi' hj hj'
    exact card_le_one_iff.mp (uniq_checked r hs x hx y hy hxy)
      (mem_inter.mpr ⟨hi,hi'⟩) (mem_inter.mpr ⟨hj,hj'⟩)
  by_cases h₁ : i ∈ sm
  · exact h hi hi' h₁
  by_cases h₂ : j ∈ sm
  · exact h hj hj' h₂
  have hc : ∀ t : Pt, ((anc t).filter fun r => 173 ≤ r ∧ r < 177).card ≤ 1 := by decide +kernel
  refine card_le_one_iff.mp (hc x) ?_ ?_
  · have hh := idx_iff.mp (mem_filter.mp hi).1
    rw [sm_iff] at h₁
    exact mem_filter.mpr ⟨inc_anc x ▸ hi,by omega⟩
  · have hh := idx_iff.mp (mem_filter.mp hj).1
    rw [sm_iff] at h₂
    exact mem_filter.mpr ⟨inc_anc x ▸ hj,by omega⟩
end X4
end
end

section
open Finset
namespace X4
local instance : Std.Commutative (α := ℕ) (· ||| ·) := ⟨Nat.or_comm⟩
local instance : Std.Associative (α := ℕ) (· ||| ·) := ⟨Nat.or_assoc⟩
def bits (s : Finset ℕ) := s.fold (· ||| ·) 0 (fun i => (1:ℕ) <<< i)
lemma bits_test (s : Finset ℕ) (j : ℕ) : (bits s).testBit j = true ↔ j ∈ s := by
  unfold bits
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [fold_insert ha,Nat.testBit_or,Bool.or_eq_true,ih,mem_insert]
    simp [Nat.one_shiftLeft,Nat.testBit_two_pow,eq_comm]
def mask (i : ℕ) := bits (bars i)
lemma mask_test (i j : ℕ) : (mask i).testBit j = true ↔ j ∈ bars i := bits_test _ _
end X4
namespace X4
open JC
def rare (x : Pt) : Finset ℕ :=
  if x.val = 7 then {105} else if x.val = 14 then {102} else if x.val = 21 then {18}
  else if x.val = 71 then {147} else if x.val = 96 then {118} else if x.val = 118 then {52}
  else ∅
def triMask (a b c : ℕ) :=
  (((a &&& b) ||| (a &&& c)) ||| (b &&& c)) ^^^ ((a &&& b) &&& c)
def tri (x : Pt) := (bits sm) &&& triMask (mask (line 0 x)) (mask (merge (line 1 x)))
  (mask (merge (line 2 x)))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 6000 in
lemma tri_checked : ∀ x : Pt, tri x = bits (rare x) := by decide +kernel

def possible (i j : ℕ) := (tiny i).filter fun x => (anc x \ bars j).card ≤ 2

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 6000 in
lemma rare_checked : ∀ x : Pt, ∀ j ∈ rare x, ∀ i ∈ anc x, i ∈ sm → i ∉ bars j →
    line 3 x ∈ bars j → (possible i j).card ≤ 1 ∧ (possible j i).card ≤ 1 := by decide +kernel
end X4
end

section
noncomputable section
namespace X4
open Finset JC

lemma line_structure (x : Pt) :
    line 0 x ∈ sm ∧ merge (line 1 x) ∈ sm ∧ merge (line 2 x) ∈ sm ∧
    line 3 x ∉ sm ∧ line 0 x ≠ merge (line 1 x) ∧ line 0 x ≠ merge (line 2 x) ∧
    merge (line 1 x) ≠ merge (line 2 x) := by
  simp only [sm_iff]
  revert x
  decide +kernel

lemma force_rare {i j : ℕ} (hi : i ∈ sm) (hj : j ∈ sm)
    (hd : Disjoint (setp i) (setp j)) {x : Pt} (hx : x ∈ setp i)
    (hall : ∀ r ∈ anc x, r ≠ i → r ∈ bars j) :
    (possible i j).card ≤ 1 ∧ (possible j i).card ≤ 1 := by
  have hix : i ∈ anc x := by rw [← inc_anc];exact mem_filter.mpr ⟨mem_union_left _ hi,hx⟩
  have hnot : i ∉ bars j := fun h => (bar_iff hj (mem_union_left _ hi)).mp h hd.symm
  obtain ⟨ha,hb,hc,hd',hab,hac,hbc⟩ := line_structure x
  have he : line 3 x ∈ bars j := hall _ (by simp [anc]) (by rintro h;exact hd' (h.symm ▸ hi))
  refine rare_checked x j ?_ i hix hi hnot he
  have hm (r : ℕ) (hr : r ∈ sm) (hx' : r ∈ anc x) :
      (mask r).testBit j = true ↔ r ≠ i := by
    rw [mask_test,bar_iff hr (mem_union_left _ hj)]
    constructor
    · rintro h rfl;exact h hd
    · intro h
      exact fun hh => (bar_iff hj (mem_union_left _ hr)).mp (hall r hx' h) hh.symm
  have h₀ := hm _ ha (by simp [anc])
  have h₁ := hm _ hb (by simp [anc])
  have h₂ := hm _ hc (by simp [anc])
  rw [← bits_test,← tri_checked]
  simp only [tri,triMask,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,Bool.and_eq_true,
    bits_test,hj,true_and]
  simp only [anc,mem_insert,mem_singleton] at hix
  rcases hix with hi'|hi'|hi'|hi'
  · subst i
    grind
  · subst i
    grind
  · subst i
    grind
  · exact (hd' (hi' ▸ hi)).elim

lemma good_weak {e i j : ℕ} (hi : i ∈ sm) (hj : j ∈ sm) {x : Pt} (hx : good e i j x) :
    x ∈ possible i j := by
  refine mem_filter.mpr ⟨setp_tiny hi ▸ hx.1,?_⟩
  have h : anc x \ bars j ⊆ {i,e} := by
    intro r hr
    obtain ⟨hr,hn⟩ := mem_sdiff.mp hr
    rw [← inc_anc] at hr
    obtain ⟨hr,hxr⟩ := mem_filter.mp hr
    by_contra hab
    simp only [mem_insert,mem_singleton,not_or] at hab
    exact hn ((bar_iff hj hr).mpr (fun hc => hx.2 r hr hxr hab.1 hab.2 hc.symm))
  exact (card_le_card h).trans (by simpa using card_insert_le i ({e} : Finset ℕ))

lemma good_uniq {e i j : ℕ} (hi : i ∈ sm) (hj : j ∈ sm) (hd : Disjoint (setp i) (setp j))
    {x y z : JC.Pt} (hx : good e i j x) (hy : good e j i y) (hz : good e i j z) : x = z := by
  refine card_le_one_iff.mp ?_ (good_weak hi hj hx) (good_weak hi hj hz)
  by_cases h : e ∈ bars j
  · refine (force_rare hi hj hd hx.1 ?_).1
    intro r hr hr'
    by_cases he : r = e
    · rwa [he]
    rw [← inc_anc] at hr
    obtain ⟨hr,hrx⟩ := mem_filter.mp hr
    exact (bar_iff hj hr).mpr (fun hc => hx.2 r hr hrx hr' he hc.symm)
  refine (force_rare hj hi hd.symm hy.1 ?_).2
  intro r hr hr'
  rw [← inc_anc] at hr
  obtain ⟨hr,hry⟩ := mem_filter.mp hr
  have hne : r ≠ e := by
    intro he
    exact h (he ▸ (bar_iff hj hr).mpr (not_disjoint_iff.mpr ⟨y,hy.1,hry⟩))
  exact (bar_iff hi hr).mpr (fun hc => hy.2 r hr hry hr' hne hc.symm)
end X4
end
end

section

end

section
noncomputable section
namespace X4
open Finset JC
open scoped Classical

namespace Isolate

variable {e i j : ℕ} {d m : Pt → ℝ} {x y : Pt}
variable (h4 : ∀ x : Pt, (inc x).card = 4)
variable (hu : ∀ {x y : Pt}, x ≠ y → ∀ {i j : ℕ}, i ∈ inc x → i ∈ inc y →
  j ∈ inc x → j ∈ inc y → i = j)

lemma small_len (hi : i ∈ sm) : (setp i).card ≤ 6 := by
  have hs (r : ℕ) (hr : r < 173) : (JC.row r).card ≤ 3 := by
    rw [JC.row,ite_eq_left hr,JC.cell_short hr,short]
    exact card_image_le.trans ((card_le_card (erase_subset _ _)).trans
      (card_image_le.trans (card_range 3).le))
  have ht : (row i).card ≤ 6 := by
    rcases mem_insert.mp hi with rfl|hi
    · rw [row,ite_eq_left rfl]
      exact (card_union_le _ _).trans (Nat.add_le_add (hs 58 (by decide)) (hs 115 (by decide)))
    · have hi : i < 173 := mem_range.mp (mem_erase.mp (mem_erase.mp hi).2).2
      rw [row,ite_eq_right (by omega)]
      exact (hs i hi).trans (by omega)
  exact le_trans (card_le_card_of_injOn Fin.val
    (fun _ hx => (mem_filter.mp hx).2) (fun _ _ _ _ h => Fin.ext h)) ht

lemma coverage (hp : pos d m) (hi : rd m i = 0) (hj : rd m j = 0)
    (hd : Disjoint (setp i) (setp j)) (x : Pt) (hx : 0 < m x) :
    x ∈ setp i ∪ setp j := by
  have hs : (∑ z ∈ setp i ∪ setp j, m z) = tot m := by
    rw [sum_union hd]
    unfold rd at hi hj
    linarith
  by_contra hx'
  have hle := sum_le_sum_of_subset_of_nonneg
    (subset_univ (insert x (setp i ∪ setp j))) (fun z _ _ => hp.1 z)
  rw [sum_insert hx',hs] at hle
  change m x + tot m ≤ tot m at hle
  linarith

set_option maxRecDepth 6000 in
lemma total (hp : pos d m) (ha : ok e d m) (hi : i ∈ sm) (hj : j ∈ sm)
    (hc : ∀ x, 0 < m x → x ∈ setp i ∪ setp j) : tot d = 0 := by
  have hm : 0 < tot m := by
    obtain ⟨x,hx⟩ := card_pos.mp ((show 0 < 3 by decide).trans_le hp.2.2)
    exact sum_pos' (fun z _ => hp.1 z) ⟨x,mem_univ _,(mem_filter.mp hx).2⟩
  by_contra ht
  have hs : range 57 ⊆ insert e ((setp i ∪ setp j).image (line 0)) := by
    intro r hr
    have h57 := mem_range.mp hr
    by_cases hre : r = e
    · exact mem_insert.mpr (.inl hre)
    refine mem_insert.mpr (.inr ?_)
    by_contra h
    have hi' : r ∈ idx := by
      simp only [idx,sm,mem_union,mem_insert,mem_erase,mem_range,
      col,mem_Ico]; omega
    have hz (x : Pt) (hx : x ∈ setp r) : ¬ 0 < m x := by
      have hxr := (mem_filter.mp hx).2
      rw [row,ite_eq_right (by omega),JC.row_mem (by omega : r < 177),
        show grp r = 0 by rw [grp,ite_eq_left h57]] at hxr
      exact fun hp' => h (mem_image.mpr ⟨x,hc x hp',hxr⟩)
    rcases ha r hi' hre with h1|h1
    · have h0 : (∑ z ∈ setp r, d z) = 0 :=
        sum_eq_zero fun z hzr => Classical.byContradiction fun hn => hz z hzr (hp.2.1 _ hn)
      exact ht (by simpa only [rd,h0,mul_zero,sub_zero] using h1)
    · have h0 : (∑ z ∈ setp r, m z) = 0 :=
        sum_eq_zero fun z hzr => le_antisymm (not_lt.mp (hz z hzr)) (hp.1 z)
      exact hm.ne' (by simpa only [rd,h0,mul_zero,sub_zero] using h1)
  have hl := (card_le_card hs).trans (card_insert_le _ _)
  rw [card_range] at hl
  have hle : ((setp i ∪ setp j).image (line 0)).card ≤ 6+6 :=
    card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add (small_len hi) (small_len hj)))
  omega

set_option maxRecDepth 6000 in
lemma two_lt (hp : pos d m) (hxy : x ≠ y) : m x + m y < tot m := by
  have hn : ¬ univ.filter (fun z => 0 < m z) ⊆ ({x,y} : Finset Pt) := by
    intro h
    have ht := hp.2.2.trans (card_le_card h)
    simp [hxy] at ht
  obtain ⟨z,hz,hz'⟩ := not_subset.mp hn
  have hle := sum_le_sum_of_subset_of_nonneg (subset_univ (insert z ({x,y} : Finset Pt)))
    (fun w _ _ => hp.1 w)
  rw [sum_insert hz',sum_pair hxy] at hle
  unfold tot
  linarith [(mem_filter.mp hz).2]

def others (e : ℕ) (x y : Pt) := (inc x \ inc y).erase e

include hu in
lemma meet_le (hxy : x ≠ y) : (inc x ∩ inc y).card ≤ 1 := by
  refine card_le_one.mpr fun a ha b hb => ?_
  exact hu hxy (mem_inter.mp ha).1 (mem_inter.mp ha).2 (mem_inter.mp hb).1 (mem_inter.mp hb).2

include h4 hu in
lemma count (e : ℕ) (hxy : x ≠ y) : 2 ≤ (others e x y).card ∧
    (e ∉ inc x \ inc y → 3 ≤ (others e x y).card) := by
  have hc := card_sdiff_add_card_inter (inc x) (inc y)
  rw [h4] at hc
  have h1 := meet_le hu hxy
  unfold others
  by_cases he : e ∈ inc x \ inc y
  · rw [card_erase_of_mem he]
    exact ⟨by omega,fun hh => False.elim (hh he)⟩
  · rw [erase_eq_of_notMem he]; omega

lemma from_others {r : ℕ} (hr : r ∈ others e x y) :
    r ≠ e ∧ r ∈ idx ∧ x ∈ setp r ∧ y ∉ setp r := by
  obtain ⟨hre,hr⟩ := mem_erase.mp hr
  obtain ⟨hr,hy⟩ := mem_sdiff.mp hr
  obtain ⟨hr,hx⟩ := mem_filter.mp hr
  exact ⟨hre,hr,hx,fun h => hy (mem_filter.mpr ⟨hr,h⟩)⟩

lemma balanced (ha : ok e d m) (ht : tot d = 0) {r : ℕ} (hr : r ∈ idx)
    (hre : r ≠ e) (hxr : x ∈ setp r) (hx : d x ≠ 0)
    (ho : ∀ z ∈ setp r, z ≠ x → d z = 0) : rd m r = 0 := by
  refine (ha r hr hre).resolve_left ?_
  rw [rd,ht,sum_eq_single_of_mem x hxr ho]
  exact fun h => hx (by linarith)

set_option maxRecDepth 6000 in
include hu in
lemma meet_positive (hp : pos d m) (ha : ok e d m) (ht : tot d = 0)
    (hi : i ∈ sm) (hc : ∀ z, 0 < m z → z ∈ setp i ∪ setp j)
    (hxi : x ∈ setp i) (hx : d x ≠ 0) (hlt : 2 * m x < tot m)
    {r : ℕ} (hr : r ∈ idx) (hxr : x ∈ setp r) (hri : r ≠ i) (hre : r ≠ e) :
    ∃ z ∈ setp r, z ∈ setp j ∧ 0 < m z := by
  by_contra hn
  have hzero (z : Pt) (hz : z ∈ setp r) (hzx : z ≠ x) : ¬ 0 < m z := by
    intro hzp
    rcases mem_union.mp (hc z hzp) with hzi|hzj
    · have hi' : i ∈ idx := mem_union.mpr (.inl hi)
      exact hri (hu hzx (mem_filter.mpr ⟨hr,hz⟩) (mem_filter.mpr ⟨hr,hxr⟩)
        (mem_filter.mpr ⟨hi',hzi⟩) (mem_filter.mpr ⟨hi',hxi⟩))
    · exact hn ⟨z,hz,hzj,hzp⟩
  have hmr := balanced ha ht hr hre hxr hx (fun z hz hzx =>
    Classical.byContradiction fun hne => hzero z hz hzx (hp.2.1 z hne))
  rw [rd,sum_eq_single_of_mem x hxr (fun z hz hzx =>
    le_antisymm (not_lt.mp (hzero z hz hzx)) (hp.1 z))] at hmr
  linarith

set_option maxRecDepth 6000 in
include h4 hu in
lemma strict (hp : pos d m) (ha : ok e d m) (ht : tot d = 0)
    (hj : j ∈ sm) (hm : rd m i = 0) (hd : Disjoint (setp i) (setp j))
    (hc : ∀ z, 0 < m z → z ∈ setp i ∪ setp j)
    (hxi : x ∈ setp i) (hyj : y ∈ setp j) (hy : d y ≠ 0) : 2 * m x < tot m := by
  have hxy : x ≠ y := fun h => disjoint_left.mp hd (h ▸ hxi) hyj
  by_contra! hle
  have hlt : 2 * m y < tot m := by linarith [two_lt hp hxy]
  obtain ⟨r,hr,hrj⟩ : ∃ r ∈ others e y x, r ≠ j := by
    by_contra! h
    have hh := (count h4 hu e hxy.symm).1.trans (card_le_card
      (show others e y x ⊆ {j} from fun r hr => mem_singleton.mpr (h r hr)))
    simp at hh
  obtain ⟨hre,hr,hyr,hxr⟩ := from_others hr
  obtain ⟨z,hzr,hzi,hz⟩ := meet_positive hu hp ha ht hj
    (fun z hz => by rw [union_comm]; exact hc z hz) hyj hy hlt hr hyr hrj hre
  have hzx : z ≠ x := fun h => hxr (h ▸ hzr)
  have hsub : ({z,x} : Finset Pt) ⊆ setp i :=
    insert_subset hzi (singleton_subset_iff.mpr hxi)
  have hbound := sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => hp.1 w)
  rw [sum_pair hzx] at hbound
  unfold rd at hm
  linarith

set_option maxRecDepth 6000 in
include h4 hu in
lemma good_of (hp : pos d m) (ha : ok e d m) (ht : tot d = 0)
    (hi : i ∈ sm) (hj : j ∈ sm) (hm : rd m i = 0) (hd : Disjoint (setp i) (setp j))
    (hc : ∀ z, 0 < m z → z ∈ setp i ∪ setp j)
    (hxi : x ∈ setp i) (hx : d x ≠ 0) (hyj : y ∈ setp j) (hy : d y ≠ 0) :
    good e i j x := by
  have hlt := strict h4 hu hp ha ht hj hm hd hc hxi hyj hy
  refine ⟨hxi,fun r hr hxr hri hre hh => ?_⟩
  obtain ⟨z,hzr,hzj,_⟩ := meet_positive hu hp ha ht hi hc hxi hx hlt hr hxr hri hre
  exact disjoint_left.mp hh hzr hzj

set_option maxRecDepth 6000 in
include hu in
lemma mass_cost (hp : pos d m) (ha : ok e d m) (ht : tot d = 0)
    (hxy : x ≠ y) (hx : d x ≠ 0) (hs : ∀ z, d z ≠ 0 → z=x ∨ z=y) :
    ((others e x y).card : ℝ) * (tot m / 2 - m x) ≤ tot m - m x - m y := by
  let T := (univ.erase x).erase y
  have hym : y ∈ univ.erase x := mem_erase.mpr ⟨hxy.symm,mem_univ _⟩
  have hsT : (∑ z ∈ T, m z) = tot m - m x - m y := by
    rw [show T = (univ.erase x).erase y from rfl,sum_erase_eq_sub hym,
      sum_erase_eq_sub (mem_univ x),tot]
  have he (r : ℕ) (hr : r ∈ others e x y) :
      (∑ z ∈ T, if z ∈ setp r then m z else 0) = tot m / 2 - m x := by
    obtain ⟨hre,hr,hxr,hyr⟩ := from_others hr
    have hb := balanced ha ht hr hre hxr hx (fun z hz hzx =>
      Classical.byContradiction fun hn => hyr (((hs z hn).resolve_left hzx) ▸ hz))
    unfold rd at hb
    rw [show T = (univ.erase x).erase y from rfl,sum_erase_eq_sub hym,
      sum_erase_eq_sub (mem_univ x),ite_eq_left hxr,ite_eq_right hyr,← sum_filter]
    rw [filter_mem_eq_inter,univ_inter]
    linarith
  rw [← hsT,← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_congr rfl he).symm.le ?_
  rw [sum_comm]
  refine sum_le_sum fun z hz => ?_
  have hzx := (mem_erase.mp (mem_erase.mp hz).2).1
  have hh : ((others e x y).filter (fun r => z ∈ setp r)).card ≤ 1 := by
    refine (card_le_card ?_).trans (meet_le hu hzx.symm)
    intro r hr
    obtain ⟨hr,hzr⟩ := mem_filter.mp hr
    obtain ⟨_,hr,hxr,_⟩ := from_others hr
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hr,hxr⟩,mem_filter.mpr ⟨hr,hzr⟩⟩
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left (hp.1 z) (by exact_mod_cast hh)

set_option maxRecDepth 6000 in
include h4 hu in
lemma impossible (hp : pos d m) (ha : ok e d m) (ht : tot d = 0)
    (hxy : x ≠ y) (hx : d x ≠ 0) (hy : d y ≠ 0) (hs : ∀ z, d z ≠ 0 → z=x ∨ z=y)
    (hlt : 2*m x < tot m) (hlt' : 2*m y < tot m) : False := by
  have h1 := mass_cost hu hp ha ht hxy hx hs
  have h2 := mass_cost hu hp ha ht hxy.symm hy (fun z hz => (hs z hz).symm)
  obtain ⟨h3,h4'⟩ := count h4 hu e hxy
  obtain ⟨h5,h6⟩ := count h4 hu e hxy.symm
  have hp1 : 0 ≤ tot m / 2 - m x := by linarith
  have hp2 : 0 ≤ tot m / 2 - m y := by linarith
  by_cases h : e ∈ inc x \ inc y
  · have he : e ∉ inc y \ inc x := fun he => (mem_sdiff.mp h).2 (mem_sdiff.mp he).1
    have h7 : (3 : ℝ) ≤ (others e y x).card := by exact_mod_cast h6 he
    have h8 : (2 : ℝ) ≤ (others e x y).card := by exact_mod_cast h3
    linarith [(mul_le_mul_of_nonneg_right h7 hp2).trans h2,
      (mul_le_mul_of_nonneg_right h8 hp1).trans h1]
  · have h7 : (3 : ℝ) ≤ (others e x y).card := by exact_mod_cast h4' h
    have h8 : (2 : ℝ) ≤ (others e y x).card := by exact_mod_cast h5
    linarith [(mul_le_mul_of_nonneg_right h7 hp1).trans h1,
      (mul_le_mul_of_nonneg_right h8 hp2).trans h2]

lemma exists_point (ht : tot d = 0) (hi : rd d i ≠ 0) : ∃ z ∈ setp i, d z ≠ 0 := by
  by_contra! h
  exact hi (by rw [rd,ht,sum_eq_zero h,mul_zero,sub_zero])

set_option maxRecDepth 6000 in
include h4 hu in
theorem main (hg : ∀ {e i j : ℕ}, i ∈ sm → j ∈ sm → Disjoint (setp i) (setp j) →
    ∀ {x y z : Pt}, good e i j x → good e j i y → good e i j z → x = z)
    (hp : pos d m) (ha : ok e d m) : sparse e d := by
  intro i hi hie hdi j hj hje hdj hd
  have hmi := (ha i (mem_union.mpr (.inl hi)) hie).resolve_left hdi
  have hmj := (ha j (mem_union.mpr (.inl hj)) hje).resolve_left hdj
  have hc := coverage hp hmi hmj hd
  have hc' := coverage hp hmj hmi hd.symm
  have ht := total hp ha hi hj hc
  obtain ⟨x,hxi,hx⟩ := exists_point ht hdi
  obtain ⟨y,hyj,hy⟩ := exists_point ht hdj
  have hxy : x ≠ y := fun h => disjoint_left.mp hd (h ▸ hxi) hyj
  have hgi := good_of h4 hu hp ha ht hi hj hmi hd hc hxi hx hyj hy
  have hgj := good_of h4 hu hp ha ht hj hi hmj hd.symm hc' hyj hy hxi hx
  refine impossible h4 hu hp ha ht hxy hx hy ?_
    (strict h4 hu hp ha ht hj hmi hd hc hxi hyj hy)
    (strict h4 hu hp ha ht hi hmj hd.symm hc' hyj hxi hx)
  intro z hz
  rcases mem_union.mp (hc _ (hp.2.1 z hz)) with hzi|hzj
  · exact .inl (hg hi hj hd hgi hgj
      (good_of h4 hu hp ha ht hi hj hmi hd hc hzi hz hyj hy)).symm
  · exact .inr (hg hj hi hd.symm hgj hgi
      (good_of h4 hu hp ha ht hj hi hmj hd.symm hc' hzj hz hxi hx)).symm

end Isolate

set_option maxRecDepth 6000 in
theorem pairwise {e : ℕ} {d m : JC.Pt → ℝ} (_he : e ∈ idx) (hp : JC.pos d m)
    (ha : ok e d m) : sparse e d :=
  Isolate.main inc_card (@inc_uniq) (@good_uniq) hp ha

end X4
end
end

section
noncomputable section
namespace X4
open JC Finset

namespace Cover
abbrev holds (c : ℕ × ℕ × ℕ) (i : ℕ) := i = c.1 ∨ i = c.2.1 ∨ i = c.2.2
def three (x : Pt) : Finset ℕ := {line 0 x, merge (line 1 x), merge (line 2 x)}
def full (x : Pt) := three x ∪ rare x
def two (a b c : ℕ) := ((a &&& b) ||| (a &&& c)) ||| (b &&& c)
def shared (x : Pt) := bits sm &&& two (mask (line 0 x)) (mask (merge (line 1 x)))
  (mask (merge (line 2 x)))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
lemma shared_ok : ∀ x : Pt, shared x = bits (full x) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
lemma rare_ok : ∀ x : Pt, ∀ r ∈ rare x, ∃ c ∈ cliques,
    ∀ i ∈ full x ∩ bars r, holds c i := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
lemma three_ok : ∀ x : Pt, ∃ c ∈ cliques, ∀ i ∈ three x, holds c i := by decide +kernel

lemma belongs {i : ℕ} {x : Pt} (hi : i ∈ sm) (hx : x ∈ setp i) : i ∈ three x := by
  have hh : i ∈ inc x := mem_filter.mpr ⟨mem_union.mpr (.inl hi),hx⟩
  rw [inc_anc] at hh
  have hl : line 3 x ∈ Ico 173 177 := line_mem 3 x
  have h3 : i ≠ line 3 x := by
    rw [sm_iff] at hi
    rw [mem_Ico] at hl
    omega
  simpa only [anc,three,mem_insert,mem_singleton,h3,or_false] using hh

lemma common {x : Pt} {i j k : ℕ} (hi : i ∈ three x) (hj : j ∈ three x)
    (hij : i ≠ j) (hk : k ∈ sm) (hki : k ∈ bars i) (hkj : k ∈ bars j) :
    k ∈ full x := by
  rw [← bits_test,← shared_ok,shared,two]
  simp only [Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true,
    bits_test,mask_test,hk,true_and]
  simp only [three,mem_insert,mem_singleton] at hi hj
  rcases hi with hi|hi|hi <;> rcases hj with hj|hj|hj <;>
    subst i <;> subst j <;> tauto

end Cover
open Cover

theorem clique_cover {e : ℕ} {d : JC.Pt → ℝ} (hs : sparse e d) :
    ∃ c ∈ cliques, ∀ i ∈ sm, i ≠ e → i ≠ c.1 → i ≠ c.2.1 → i ≠ c.2.2 → rd d i = 0 := by
  let T := sm.filter (fun i => i ≠ e ∧ rd d i ≠ 0)
  have meet {i j : ℕ} (hi : i ∈ T) (hj : j ∈ T) : ¬ Disjoint (setp i) (setp j) := by
    obtain ⟨hi,hie,hd⟩ := mem_filter.mp hi
    obtain ⟨hj,hje,hd'⟩ := mem_filter.mp hj
    exact hs i hi hie hd j hj hje hd'
  have hh {i j : ℕ} (hi : i ∈ T) (hj : j ∈ T) : j ∈ bars i :=
    (bar_iff (mem_filter.mp hi).1 (mem_union.mpr (.inl (mem_filter.mp hj).1))).mpr (meet hi hj)
  suffices ∃ c ∈ cliques, ∀ i ∈ T, holds c i by
    obtain ⟨c,hc,h⟩ := this
    refine ⟨c,hc,fun i hi hie hi1 hi2 hi3 => ?_⟩
    by_contra hn
    exact ((h i (mem_filter.mpr ⟨hi,hie,hn⟩)).resolve_left hi1).elim hi2 hi3
  rcases T.eq_empty_or_nonempty with hT|⟨i,hi⟩
  · exact ⟨(0,68,121),by decide +kernel,by simp [hT]⟩
  have hi' := (mem_filter.mp hi).1
  by_cases h : ∃ j ∈ T, i ≠ j
  · obtain ⟨j,hj,hij⟩ := h
    obtain ⟨x,hxi,hxj⟩ := not_disjoint_iff.mp (meet hi hj)
    have hx := belongs hi' hxi
    have hy := belongs (mem_filter.mp hj).1 hxj
    have hf (k : ℕ) (hk : k ∈ T) : k ∈ full x :=
      common hx hy hij (mem_filter.mp hk).1 (hh hi hk) (hh hj hk)
    by_cases hr : ∃ r ∈ T, r ∈ rare x
    · obtain ⟨r,hr,hr'⟩ := hr
      obtain ⟨c,hc,h⟩ := rare_ok x r hr'
      exact ⟨c,hc,fun k hk => h k (mem_inter.mpr ⟨hf k hk,hh hr hk⟩)⟩
    · obtain ⟨c,hc,h⟩ := three_ok x
      exact ⟨c,hc,fun k hk =>
        h k ((mem_union.mp (hf k hk)).resolve_right (fun he => hr ⟨k,hk,he⟩))⟩
  · obtain ⟨x,hxi,_⟩ := not_disjoint_iff.mp (meet hi hi)
    obtain ⟨c,hc,h1⟩ := three_ok x
    refine ⟨c,hc,fun r hr => ?_⟩
    have hir : i = r := Classical.byContradiction fun hn => h ⟨r,hr,hn⟩
    exact hir ▸ h1 i (belongs hi' hxi)

end X4
end
end

section
theorem Conjectures.TriangleLogSaving.Jx04 : (open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let robust := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
let D := Finset.range 171
let rel : ℕ := 1947006162945369443858205634890126033527866820221024
let S := D.filter fun x => (rel / 2^x) % 2 = 1
let tape : ℕ := 28909130065363589940378769380178242605963801500926375613279547741418311631938536238484260256027709690487399551283567147631629599043244397044646018938410129130422655221269790849745482387284177593992302011068400732346266456358572011624251469484379390577978019585792297794639172766306851433070970475199572450327100560581036369836931443663009823367666850489308542227658522616775960384338823771191503617273436925122836687897686165554685600295902662276055705833424102417353514153707000572002419421512369303731723071612667607976469312121512504160129159566222391732301699881804105496446245435927708787532072497141480383066235272006951654883818677244287573591876463442064544908689820725566321042813635790525023862872384984365209477469437552654082761542477326312394415300299280180614928859466523451196042438867661999573601358591046384559313589118685010791612177482690644788289325223573316624396764286956961629049078217186946810653386496001580964013947879229216984358693247100468101063043582858396585539198682652298622385859279541183047032969598932969369527645500652730495078761210960920143389025359258407414598973709643983404715123951543338266742966989763628411500861998516474815607682134607238429772363992932177672668267064324983964187801249230449871069150028
let cell := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 3, (tape / 2^(24*i + 8*j)) % 256 = x+1
let base := (Finset.range 173).image cell
let palette : ℕ := 7922698951187365427906264538397875280285811307519989030984959713236994608607843884172669261073012799720
let group := fun j : ℕ => D.filter fun x => (palette / 2^(2*x)) % 4 = j
let H := base ∪ (Finset.range 4).image group
let H' := insert (cell 58 ∪ cell 115) ((H.erase (cell 58)).erase (cell 115))
H'.card = 176 ∧ (H' ∩ base).card = 171 ∧
  (∀ U ∈ H', Even (U ∩ S).card) ∧ robust D H') := by
  exact X4.finish (X4.sound_of X4.checked (@X4.pairwise) (@X4.clique_cover))
end
