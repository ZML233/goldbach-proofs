import Mathlib
import Conjectures.TriangleLogSaving.Je03

/- Based on By13 (carl-joseph-lee) and Je03 (jinyouzhi).
   Intersecting erasures give a direct three-point collision. Otherwise
   each point loses at most one row. Two disjoint active base rows confine
   the mass to their union. The incidence check and the half-mass equations
   then give the four-point bound. In the remaining case all active base
   rows belong to one of 173 triples. Eliminate the total and separate
   possible erased columns by their projected slopes. An integer quotient
   is used only as a necessary condition for equal slopes. Repeated bit
   positions are checked against the full list, including the exceptional
   pairs, where the two active colours give the support bound directly. -/

section
noncomputable section
namespace XT
open JC PhaseRows Finset

def rows := range 177
def base := range 173
def cell (r : ℕ) : Finset Pt := univ.filter fun x => line (grp r) x = r
def gone (e f r : ℕ) := r = e ∨ r = f
def live (e f : ℕ) (d : Pt → ℝ) (r : ℕ) :=
  r < 177 ∧ r ≠ e ∧ r ≠ f ∧ reading d r ≠ 0
def ok (e f : ℕ) (d m : Pt → ℝ) := ∀ r, live e f d r → reading m r = 0
def small (m : Pt → ℝ) := (univ.filter fun x => 0 < m x).card ≤ 4
def split (e f : ℕ) (d : Pt → ℝ) :=
  ∃ i < 173, ∃ j < 173, Disjoint (XT.cell i) (XT.cell j) ∧ live e f d i ∧ live e f d j
def weight (w : ℕ → ℝ) := (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
def collision (R : Finset (Finset ℕ)) (w v : ℕ → ℝ) :=
  weight w ∧ weight v ∧ (∃ x ∈ D, w x ≠ v x) ∧ (∀ U ∈ R, (balance U w)^2 = (balance U v)^2)
def result (e f : ℕ) := ∃ w v, collision ((H.erase (row e)).erase (row f)) w v ∧
  (D.filter fun x => 0 < w x ∨ 0 < v x).card ≤ 4

end XT
end
end

section
noncomputable section
namespace XT
open JC Finset

-- A two-erasure form of the single-row expansion JC.shift_all.
lemma shift_two {a b c e f : ℕ} (d : JC.Pt → ℝ) (hne : e ≠ f)
    (hs : ∀ r < 173, XT.live e f d r → r = JC.sel a b c r) (z : ℕ) (hz : z ∈ JC.block 3) :
    (JC.mainTerm a b c z : ℝ) * JC.tot d +
      (JC.delta a b c e z : ℝ) * (if e < 173 then JC.reading d e else 0) +
      (JC.delta a b c f z : ℝ) * (if f < 173 then JC.reading d f else 0) =
    (JC.denom : ℝ) * JC.reading d z := by
  have step (r : ℕ) (hr : r ∈ range 173) : (coeff z r : ℝ) * reading d r =
      (coeff z (sel a b c r) : ℝ) * reading d r +
      (delta a b c e z : ℝ) * (if e = r then reading d e else 0) +
      (delta a b c f z : ℝ) * (if f = r then reading d f else 0) := by
    by_cases he : e = r
    · subst r
      rw [ite_eq_left rfl,ite_eq_right hne.symm,delta,Int.cast_sub]
      ring
    by_cases hf : f = r
    · subst r
      rw [ite_eq_right hne,ite_eq_left rfl,delta,delta,Int.cast_sub,Int.cast_sub]
      ring
    rw [ite_eq_right he,ite_eq_right hf,mul_zero,mul_zero,add_zero,add_zero]
    by_cases h : reading d r = 0
    · simp [h]
    have hr' := mem_range.mp hr
    rw [← hs r hr' ⟨by omega,Ne.symm he,Ne.symm hf,h⟩]
  have part (g i : ℕ) (hg : g < 4) (hi : ∀ r ∈ block g, sel a b c r = i) :
      (∑ r ∈ block g, (coeff z (sel a b c r) : ℝ) * reading d r) =
      (coeff z i : ℝ) * (((block g).card:ℝ) - 2) * tot d := by
    rw [mul_assoc,← sum_reading d hg,mul_sum]
    exact sum_congr rfl (fun r hr => by rw [hi r hr])
  have h := coeff_identity d hz
  rw [sum_congr rfl step,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    sum_ite_eq,sum_ite_eq,base_split,
    part 0 a (by decide) (by intro r hr;rw [sel,ite_eq_left (mem_range.mp hr)]),
    part 1 b (by decide) (by intro r hr;have := mem_Ico.mp hr;unfold sel;split_ifs <;> first | rfl | omega),
    part 2 c (by decide) (by intro r hr;have := mem_Ico.mp hr;unfold sel;split_ifs <;> first | rfl | omega)] at h
  norm_num [block,mem_range] at h
  unfold mainTerm
  push_cast
  simp only [mul_ite,mul_zero]
  linear_combination h
end XT
end
end

section
noncomputable section
namespace XT
open JC Finset
abbrev select (j : ℕ) := JC.sel (abc j 0) (abc j 1) (abc j 2)
abbrev u (j : ℕ) := JC.mainTerm (abc j 0) (abc j 1) (abc j 2)
abbrev v (j : ℕ) := JC.delta (abc j 0) (abc j 1) (abc j 2)

def digit (a b : ℤ) : ℕ := (a.natAbs * 100000000000000000000 / b.natAbs)

def scan (key : ℕ → ℕ) (ok : ℕ → ℕ → Bool) : List ℕ → ℕ × Bool
  | [] => (0,true)
  | i :: t =>
      let r := scan key ok t
      let z := key i
      (r.1 ||| (1 <<< (z % 32768)), r.2 && (!r.1.testBit (z % 32768) || t.all fun l => key l != z || ok i l))

def test (j : ℕ) (A B : ℕ → ℤ) (ok : ℕ → ℕ → Bool) : Bool :=
  let s := (List.range 173).filter (fun i => i != select j i)
  (s.all fun i => B i != 0) && (scan (fun i => digit (A i) (B i)) ok s).2

def wedge (j r z w : ℕ) := u j z * v j r w - u j w * v j r z
def as3 (j z w t : ℕ) := test j (fun r => wedge j r z t) (fun r => wedge j r z w) fun _ _ => false
def connects (i k : ℕ) (p : Pt → Bool) : Bool :=
  (List.range 3).any fun l =>
    let x := decodePt (token i l)
    line (grp i) x == i && line (grp k) x == k && p x

def skip (j z w e f : ℕ) : Bool :=
  connects e f (fun _ => true) ||
  (grp e != grp f && !connects (select j e) (select j f)
    (fun x => line 3 x != z && line 3 x != w))
def as2 (j z w : ℕ) :=
  test j (fun r => v j r z) (fun r => v j r w) (skip j z w) &&
    (List.range 173).all fun r => r == select j r || wedge j r z w != 0
def cert (j : ℕ) : Bool :=
  as3 j 173 174 175 && as3 j 173 174 176 && as3 j 173 175 176 && as3 j 174 175 176 &&
  as2 j 173 174 && as2 j 173 175 && as2 j 173 176 && as2 j 174 175 &&
  as2 j 174 176 && as2 j 175 176
end XT
end
end

section
noncomputable section
namespace XT.DualCut
open Finset JC

variable {i j e f r : ℕ} {x y : Pt} {d m : Pt → ℝ}

lemma cell_mem : x ∈ XT.cell i ↔ line (grp i) x = i := by simp [XT.cell]

lemma separate (hij : i ≠ j) (hg : grp i = grp j) : Disjoint (XT.cell i) (XT.cell j) := by
  rw [disjoint_left]
  intro t hm hn
  rw [cell_mem,hg] at hm
  exact hij (hm.symm.trans (cell_mem.mp hn))

lemma cross (hi : i < 173) (hne : i ≠ j)
    (hx : x ∈ XT.cell i) (hy : y ∈ XT.cell i)
    (hx' : x ∈ XT.cell j) (hy' : y ∈ XT.cell j) : x = y := by
  have hg : grp i < 3 := by unfold grp;split_ifs <;> omega
  have hd : grp i ≠ grp j := fun h => disjoint_left.mp (separate hne h) hx hx'
  have h₁ := (cell_mem.mp hx).trans (cell_mem.mp hy).symm
  have h₂ := (cell_mem.mp hx').trans (cell_mem.mp hy').symm
  by_cases h : grp j < 3
  · exact (Atlas.lines_clean hg h hd).1 _ _ h₁ h₂
  have hj : grp j = 3 := by have := grp_lt j;omega
  rw [hj] at h₂
  exact Atlas.color_inj hg x y h₁ h₂

lemma inter_le (hi : i < 173) (hne : i ≠ j) :
    (XT.cell i ∩ XT.cell j).card ≤ 1 := by
  refine card_le_one_iff.mpr fun {_ _} ha hb => ?_
  exact cross hi hne (mem_inter.mp ha).1 (mem_inter.mp hb).1
    (mem_inter.mp ha).2 (mem_inter.mp hb).2

lemma cell_size (hi : i < 173) : (XT.cell i).card ≤ 3 := by
  have h : (JC.row i).card ≤ 3 := by
    rw [JC.row,ite_eq_left hi,JC.cell_short hi,short]
    exact card_image_le.trans ((card_le_card (erase_subset _ _)).trans
      (card_image_le.trans (card_range 3).le))
  exact le_trans (card_le_card_of_injOn Fin.val
    (fun z hz => (row_mem (by omega : i < 177) z).mpr (cell_mem.mp hz))
    (fun _ _ _ _ he => Fin.ext he)) h

lemma read_eq (m : Pt → ℝ) (i : ℕ) : reading m i = tot m - 2 * ∑ z ∈ XT.cell i, m z := by
  rw [reading,XT.cell,sum_filter,PhaseRows.fiber]

lemma witness (ht : tot d = 0) (hi : reading d i ≠ 0) : ∃ z ∈ XT.cell i, d z ≠ 0 := by
  by_contra! h
  exact hi (by rw [read_eq,ht,sum_eq_zero h,mul_zero,sub_zero])

def supp (m : Pt → ℝ) := univ.filter fun z => 0 < m z

lemma coverage (hp : pos d m) (hi : reading m i = 0) (hj : reading m j = 0)
    (hd : ∀ z ∈ XT.cell i ∩ XT.cell j, m z = 0) :
    supp m ⊆ XT.cell i ∪ XT.cell j := by
  rw [read_eq] at hi hj
  have hc : (∑ z ∈ XT.cell i ∪ XT.cell j, m z) + (∑ z ∈ XT.cell i ∩ XT.cell j, m z) =
      (∑ z ∈ XT.cell i, m z) + (∑ z ∈ XT.cell j, m z) := sum_union_inter
  rw [sum_eq_zero hd] at hc
  intro z hz
  have hpos := (mem_filter.mp hz).2
  by_contra h
  have hle := sum_le_sum_of_subset_of_nonneg (subset_univ (insert z (XT.cell i ∪ XT.cell j)))
    (fun w _ _ => hp.1 w)
  rw [sum_insert h] at hle
  change m z + _ ≤ tot m at hle
  linarith

lemma measured (ht : tot d = 0) (ha : ok e f d m)
    (hr : r < 177) (hre : r ≠ e) (hrf : r ≠ f)
    (hx : x ∈ XT.cell r) (hn : d x ≠ 0)
    (hu : ∀ z ∈ XT.cell r, d z ≠ 0 → z = x) : reading m r = 0 := by
  refine ha r ⟨hr,hre,hrf,?_⟩
  have he (z : Pt) (hz : z ∈ XT.cell r) (hne : z ≠ x) : d z = 0 :=
    Classical.byContradiction fun h => hne (hu z hz h)
  rw [read_eq,ht,sum_eq_single_of_mem x hx he]
  intro h
  exact hn (by linarith)

end XT.DualCut
end
end

section
noncomputable section
namespace XT
open JC Finset

lemma reps {e f : ℕ} {d : Pt → ℝ} (hs : ¬XT.split e f d) :
    ∃ j ∈ range 173, ∀ r < 173, XT.live e f d r → r = JC.sel (abc j 0) (abc j 1) (abc j 2) r := by
  let A (r : ℕ) := r < 173 ∧ live e f d r
  have meet {i j : ℕ} (hi : A i) (hj : A j) :
      ∃ x, line (grp i) x = i ∧ line (grp j) x = j := by
    have h : ¬ Disjoint (XT.cell i) (XT.cell j) :=
      fun hd => hs ⟨i,hi.1,j,hj.1,hd,hi.2,hj.2⟩
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp h
    exact ⟨x,(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩
  have uniq {i j : ℕ} (hi : A i) (hj : A j) (hg : grp i = grp j) : i = j := by
    obtain ⟨x,hx,hy⟩ := meet hi hj
    rw [hg] at hx
    exact hx.symm.trans hy
  have low {r : ℕ} (hr : A r) : grp r < 3 := by
    have := hr.1
    unfold grp
    split_ifs <;> omega
  have finish (j : ℕ) (h : ∀ r, A r → abc j (grp r) = r) :
      ∀ r < 173, XT.live e f d r → r = JC.sel (abc j 0) (abc j 1) (abc j 2) r := by
    intro r hr hl
    have h0 := h r ⟨hr,hl⟩
    unfold grp at h0
    unfold sel
    split_ifs at h0 ⊢ <;> exact h0.symm
  by_cases hp : ∃ x, ∀ r, A r → line (grp r) x = r
  · obtain ⟨x,hx⟩ := hp
    have hx' : x.val ∈ range 173 := mem_range.mpr (by omega)
    refine ⟨x.val,hx',finish x.val ?_⟩
    intro r hr
    simpa [abc,x.isLt] using hx r hr
  push Not at hp
  obtain ⟨i,hi,_⟩ := hp 0
  obtain ⟨x,hx,_⟩ := meet hi hi
  obtain ⟨j,hj,hjx⟩ := hp x
  obtain ⟨y,hy,hz⟩ := meet hi hj
  obtain ⟨k,hk,hky⟩ := hp y
  have h1 : grp i ≠ grp j := fun h => hjx (by rw [← uniq hi hj h];exact hx)
  have h2 : grp i ≠ grp k := fun h => hky (by rw [← uniq hi hk h];exact hy)
  have h3 : grp j ≠ grp k := fun h => hky (by rw [← uniq hj hk h];exact hz)
  have full (g : ℕ) (hg : g < 3) : ∃ r, A r ∧ grp r = g := by
    have h : grp i = g ∨ grp j = g ∨ grp k = g := by
      have := low hi; have := low hj; have := low hk; omega
    rcases h with h|h|h
    · exact ⟨i,hi,h⟩
    · exact ⟨j,hj,h⟩
    · exact ⟨k,hk,h⟩
  obtain ⟨a,ha,hga⟩ := full 0 (by decide)
  obtain ⟨b,hb,hgb⟩ := full 1 (by decide)
  obtain ⟨c,hc,hgc⟩ := full 2 (by decide)
  obtain ⟨t,ht,hta,htb,htc⟩ := list_triples (a:=a) (b:=b) (c:=c)
    (by simpa only [hga,hgb] using meet ha hb)
    (by simpa only [hga,hgc] using meet ha hc)
    (by simpa only [hgb,hgc] using meet hb hc)
  refine ⟨t,ht,finish t ?_⟩
  intro r hr
  have h0 := low hr
  interval_cases h : grp r
  · exact hta.symm.trans (uniq ha hr (hga.trans h.symm))
  · exact htb.symm.trans (uniq hb hr (hgb.trans h.symm))
  · exact htc.symm.trans (uniq hc hr (hgc.trans h.symm))

set_option maxRecDepth 6000 in
lemma total_disj {e f i j : ℕ} {d m : Pt → ℝ} (hp : JC.pos d m) (ha : XT.ok e f d m)
    (hi : live e f d i) (hj : live e f d j) (hi' : i < 173)
    (hd : Disjoint (XT.cell i) (XT.cell j)) : tot d = 0 := by
  have hc (x : Pt) (hx : 0 < m x) : x ∈ XT.cell i ∪ XT.cell j := by
    exact DualCut.coverage hp (ha i hi) (ha j hj)
      (fun _ h => (disjoint_left.mp hd (mem_inter.mp h).1 (mem_inter.mp h).2).elim)
      (mem_filter.mpr ⟨mem_univ _,hx⟩)
  have hm : 0 < tot m := by
    obtain ⟨x,hx⟩ := card_pos.mp ((show 0 < 3 by decide).trans_le hp.2.2)
    exact sum_pos' (fun z _ => hp.1 z) ⟨x,mem_univ _,(mem_filter.mp hx).2⟩
  by_contra ht
  have hs : range 57 ⊆ insert e (insert f ((XT.cell i ∪ XT.cell j).image (line 0))) := by
    intro r hr
    have h57 := mem_range.mp hr
    by_cases hre : r = e
    · exact mem_insert.mpr (.inl hre)
    refine mem_insert.mpr (.inr ?_)
    by_cases hrf : r = f
    · exact mem_insert.mpr (.inl hrf)
    refine mem_insert.mpr (.inr ?_)
    by_contra h
    have hz (x : Pt) (hx : x ∈ XT.cell r) : ¬ 0 < m x := by
      have hxr := (mem_filter.mp hx).2
      rw [show grp r = 0 by rw [grp,ite_eq_left h57]] at hxr
      exact fun hp' => h (mem_image.mpr ⟨x,hc x hp',hxr⟩)
    have h0 : (∑ z ∈ XT.cell r, d z) = 0 :=
      sum_eq_zero fun z hzr => Classical.byContradiction fun hn => hz z hzr (hp.2.1 _ hn)
    have h1 : (∑ z ∈ XT.cell r, m z) = 0 :=
      sum_eq_zero fun z hzr => le_antisymm (not_lt.mp (hz z hzr)) (hp.1 z)
    have h2 := ha r ⟨by omega,hre,hrf,by simpa only [DualCut.read_eq,h0,mul_zero,sub_zero] using ht⟩
    exact hm.ne' (by simpa only [DualCut.read_eq,h1,mul_zero,sub_zero] using h2)
  have hl := (card_le_card hs).trans ((card_insert_le _ _).trans (Nat.add_le_add (card_insert_le _ _) (le_refl _)))
  rw [card_range] at hl
  have hle := (card_image_le (f:=line 0) (s:=XT.cell i ∪ XT.cell j)).trans (card_union_le _ _)
  have hi1 := DualCut.cell_size hi'
  have hj1 : (XT.cell j).card ≤ 45 := by
    by_cases hj0 : j < 173
    · exact (DualCut.cell_size hj0).trans (by decide)
    have h : ∀ r ∈ block 3, (XT.cell r).card ≤ 45 := by decide +kernel
    exact h j (mem_Ico.mpr ⟨not_lt.mp hj0,hj.1⟩)
  omega
end XT
end
end

section
noncomputable section
namespace XT
open JC Finset

def exc (d : JC.Pt → ℝ) (j e : ℕ) : ℝ :=
  if e < 173 ∧ e ≠ select j e then reading d e else 0

private lemma same_sel (j : ℕ) {i r : ℕ} (h : grp i = grp r) : select j i = select j r := by
  unfold select sel
  unfold grp at h
  split_ifs at h ⊢ <;> first | rfl | omega

private lemma mate {d : Pt → ℝ} (ht : tot d = 0) {r : ℕ} (hr : r < 173)
    (hd : reading d r ≠ 0) :
    ∃ i < 173, grp i = grp r ∧ i ≠ r ∧ reading d i ≠ 0 := by
  have hs := sum_reading d (grp_lt r)
  rw [ht,mul_zero] at hs
  by_contra! hn
  apply hd
  rw [sum_eq_single_of_mem r ((block_iff (grp_lt r)).mpr ⟨by omega,rfl⟩)] at hs
  · exact hs
  · intro j hj hjr
    have hgj := ((block_iff (grp_lt r)).mp hj).2
    have hl : j < 173 := by unfold grp at hgj;split_ifs at hgj <;> omega
    exact hn j hl hgj hjr

lemma recover {e f j : ℕ} {d : JC.Pt → ℝ}
    (h : ∀ r < 173, live e f d r → r = select j r)
    (ht : tot d = 0) (he : exc d j e = 0) (hf : exc d j f = 0) : d = 0 := by
  have uniq (r : ℕ) (hr : r < 173) (hn : reading d r ≠ 0) : r = select j r := by
    by_cases hre : r = e
    · subst r
      exact Classical.byContradiction fun hs => hn (by rwa [exc,ite_eq_left ⟨hr,hs⟩] at he)
    by_cases hrf : r = f
    · subst r
      exact Classical.byContradiction fun hs => hn (by rwa [exc,ite_eq_left ⟨hr,hs⟩] at hf)
    exact h r hr ⟨by omega,hre,hrf,hn⟩
  have hz (r : ℕ) (hr : r < 173) : reading d r = 0 := by
    by_contra hn
    obtain ⟨i,hi,hg,hir,hd⟩ := mate ht hr hn
    exact hir ((uniq i hi hd).trans ((same_sel j hg).trans (uniq r hr hn).symm))
  apply JC.base_rank
  intro g hg
  rintro ⟨r,hr⟩
  apply hr
  by_cases hm : r ∈ block g
  · have hgr := ((block_iff (by omega : g < 4)).mp hm).2
    have hl : r < 173 := by unfold grp at hgr;split_ifs at hgr <;> omega
    have h0 := hz r hl
    rw [reading,ht,hgr] at h0
    linarith
  · refine sum_eq_zero fun x _ => ?_
    exact ite_eq_right (by intro hx;exact hm (hx ▸ line_mem g x))

lemma reply {e f j : ℕ} {d : JC.Pt → ℝ}
    (h : ∀ r < 173, live e f d r → r = select j r)
    (ht : tot d = 0) (he : exc d j e ≠ 0) (hf : exc d j f ≠ 0)
    (hne : grp e ≠ grp f) : select j e < 173 ∧ live e f d (select j e) := by
  unfold exc at he
  split at he
  · rename_i h0
    obtain ⟨i,hi,hg,hie,hd⟩ := mate ht h0.1 he
    have hl : live e f d i := ⟨by omega,hie,fun h => hne (h ▸ hg.symm),hd⟩
    have eq := (h i hi hl).trans (same_sel j hg)
    rw [← eq]
    exact ⟨hi,hl⟩
  · exact (he rfl).elim

end XT
end
end

section
namespace XT
open JC Finset

lemma digit_eq {a b c d : ℤ} (hb : b ≠ 0) (hd : d ≠ 0) (h : a*d = c*b) :
    digit a b = digit c d := by
  have ht := congrArg Int.natAbs h
  simp only [Int.natAbs_mul] at ht
  unfold digit
  rw [← Nat.mul_div_mul_right _ _ (Int.natAbs_pos.mpr hd),
      ← Nat.mul_div_mul_right (c.natAbs * _) d.natAbs (Int.natAbs_pos.mpr hb),
      mul_comm d.natAbs b.natAbs]
  rw [mul_right_comm a.natAbs _ d.natAbs,ht,mul_right_comm c.natAbs b.natAbs]

lemma scan_mem (key : ℕ → ℕ) (ok : ℕ → ℕ → Bool) {l : List ℕ} {i : ℕ} (hi : i ∈ l) :
    (scan key ok l).1.testBit (key i % 32768) = true := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    rw [scan]
    simp only [Nat.testBit_or,Bool.or_eq_true,Nat.shiftLeft_eq,one_mul]
    rcases List.mem_cons.mp hi with rfl|ht
    · exact .inr Nat.testBit_two_pow_self
    exact .inl (ih ht)

lemma scan_result (key : ℕ → ℕ) (ok : ℕ → ℕ → Bool) {l : List ℕ}
    (h : (scan key ok l).2 = true) {e f : ℕ} (he : e ∈ l) (hf : f ∈ l) (hef : e ≠ f)
    (hk : key e = key f) : ok e f = true ∨ ok f e = true := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    rw [scan] at h
    obtain ⟨ht,hr⟩ := Bool.and_eq_true_iff.mp h
    have hh (i : ℕ) (hi : i ∈ l) (hki : key i = key j) : ok j i = true := by
      have hbit := scan_mem key ok hi
      rw [hki] at hbit
      simp only [hbit,Bool.not_true,Bool.false_or] at hr
      have hrow := List.all_eq_true.mp hr i hi
      simpa only [hki,bne_self_eq_false,Bool.false_or] using hrow
    rcases List.mem_cons.mp he with rfl|heL
    · exact .inl (hh f ((List.mem_cons.mp hf).resolve_left hef.symm) hk.symm)
    rcases List.mem_cons.mp hf with rfl|hf
    · exact .inr (hh e heL hk)
    exact ih ht heL hf

def valid (j i : ℕ) := i < 173 ∧ i ≠ select j i
lemma test_eq {j : ℕ} {A B : ℕ → ℤ} {ok : ℕ → ℕ → Bool} (h : test j A B ok = true)
    {e f : ℕ} (he : valid j e) (hf : valid j f) (hef : e ≠ f)
    (heq : A e * B f = A f * B e) : ok e f = true ∨ ok f e = true := by
  unfold test at h
  obtain ⟨hb,h⟩ := Bool.and_eq_true_iff.mp h
  have hm (r : ℕ) (hr : valid j r) : r ∈ (List.range 173).filter (fun i => i != select j i) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hr.1,bne_iff_ne.mpr hr.2⟩
  have hn (r : ℕ) (hr : valid j r) : B r ≠ 0 :=
    bne_iff_ne.mp (List.all_eq_true.mp hb r (hm r hr))
  exact scan_result _ _ h (hm e he) (hm f hf) hef (digit_eq (hn e he) (hn f hf) heq)

lemma certified2 {j z w : ℕ} (h : cert j) (hz : z ∈ block 3) (hw : w ∈ block 3)
    (lt : z < w) : as2 j z w := by
  simp [block] at hz hw
  simp only [cert,Bool.and_eq_true] at h
  have ht : z = 173 ∧ w = 174 ∨ z = 173 ∧ w = 175 ∨ z = 173 ∧ w = 176 ∨
      z = 174 ∧ w = 175 ∨ z = 174 ∧ w = 176 ∨ z = 175 ∧ w = 176 := by omega
  rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.1.1.1.1.1.2
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

lemma certified3 {j z w t : ℕ} (h : cert j) (hz : z ∈ block 3) (hw : w ∈ block 3)
    (ht : t ∈ block 3) (lt : z < w) (lt' : w < t) : as3 j z w t := by
  simp [block] at hz hw ht
  simp only [cert,Bool.and_eq_true] at h
  have hs : z = 173 ∧ w = 174 ∧ t = 175 ∨ z = 173 ∧ w = 174 ∧ t = 176 ∨
      z = 173 ∧ w = 175 ∧ t = 176 ∨ z = 174 ∧ w = 175 ∧ t = 176 := by omega
  rcases hs with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact h.1.1.1.1.1.1.1.1.1
  · exact h.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.2
end XT
end

section
noncomputable section
namespace XT
open Finset JC

variable {j e f z w t : ℕ} {d : Pt → ℝ}

def focus (d : Pt → ℝ) (j e f : ℕ) := ∀ r < 173, live e f d r → r = select j r
lemma flip (h : focus d j e f) : focus d j f e :=
  fun r hr ht => h r hr ⟨ht.1,ht.2.2.1,ht.2.1,ht.2.2.2⟩

lemma exc_valid (h : exc d j e ≠ 0) : valid j e := by
  unfold exc at h
  split at h
  · assumption
  exact (h rfl).elim

lemma fix_term (j e z : ℕ) (d : Pt → ℝ) :
    (v j e z:ℝ) * (if e < 173 then reading d e else 0) = v j e z * exc d j e := by
  by_cases h : e = select j e
  · have hz : v j e z = 0 := sub_eq_zero.mpr (congrArg (coeff z) h)
    rw [hz,Int.cast_zero,zero_mul,zero_mul]
  simp only [exc,ne_eq,h,not_false_eq_true,and_true]

lemma eqn (hne : e ≠ f) (h : focus d j e f) (hz : z ∈ block 3) :
    (u j z:ℝ)*tot d + (v j e z:ℝ)*exc d j e + (v j f z:ℝ)*exc d j f =
    (denom:ℝ)*reading d z := by
  rw [← fix_term,← fix_term]
  exact shift_two d hne h z hz

lemma zero_eqn (hne : e ≠ f) (h : focus d j e f) (hz : z ∈ block 3) (hz0 : reading d z = 0) :
    (u j z:ℝ)*tot d + (v j e z:ℝ)*exc d j e + (v j f z:ℝ)*exc d j f = 0 := by
  rw [eqn hne h hz,hz0,mul_zero]

lemma shifted (hne : e ≠ f) (h : focus d j e f) (hz : z ∈ block 3) (hw : w ∈ block 3)
    (hz0 : reading d z = 0) (hw0 : reading d w = 0) :
    (wedge j e z w:ℝ)*exc d j e + (wedge j f z w:ℝ)*exc d j f = 0 := by
  simp only [wedge,Int.cast_sub,Int.cast_mul]
  linear_combination (u j z:ℝ)*zero_eqn hne h hw hw0 - (u j w:ℝ)*zero_eqn hne h hz hz0

lemma nz_left (hj : j ∈ range 173) (hne : e ≠ f) (h : focus d j e f)
    (hd : d ≠ 0) (h2 : as2 j z w) (hz : z ∈ block 3) (hw : w ∈ block 3)
    (hz0 : reading d z = 0) (hw0 : reading d w = 0) : exc d j e ≠ 0 := by
  intro he
  have hf : exc d j f = 0 := by
    by_contra hh
    have hv := exc_valid hh
    have eq := shifted hne h hz hw hz0 hw0
    rw [he,mul_zero,zero_add] at eq
    have hcheck := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h2).2 f (List.mem_range.mpr hv.1)
    have ha := bne_iff_ne.mp ((Bool.or_eq_true_iff.mp hcheck).resolve_left
      fun hh => hv.2 (beq_iff_eq.mp hh))
    exact ha (by exact_mod_cast (mul_eq_zero.mp eq).resolve_right hh)
  have h0 := zero_eqn hne h hz hz0
  rw [he,hf,mul_zero,mul_zero,add_zero,add_zero] at h0
  have hb : (u j z:ℝ) ≠ 0 := by exact_mod_cast nonzero_main j hj z hz
  exact hd (XT.recover h ((mul_eq_zero.mp h0).resolve_left hb) he hf)

lemma parallel {a b c d : ℤ} {x y : ℝ} (hx : x ≠ 0)
    (h1 : (a:ℝ)*x + c*y = 0) (h2 : (b:ℝ)*x + d*y = 0) : a*d = c*b := by
  have h : ((a:ℝ)*d - c*b)*x = 0 := by
    linear_combination (d:ℝ)*h1 - (c:ℝ)*h2
  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hx)

lemma triple_false (hj : j ∈ range 173) (hne : e ≠ f) (h : focus d j e f)
    (hd : d ≠ 0) (hj' : cert j) (hz : z ∈ block 3) (hw : w ∈ block 3)
    (ht : t ∈ block 3) (hzw : z < w) (hwt : w < t)
    (hz0 : reading d z = 0) (hw0 : reading d w = 0) (ht0 : reading d t = 0) : False := by
  have h2 := certified2 hj' hz hw hzw
  have he := nz_left hj hne h hd h2 hz hw hz0 hw0
  have hf := nz_left hj hne.symm (flip h) hd h2 hz hw hz0 hw0
  have heq := parallel he (shifted hne h hz ht hz0 ht0) (shifted hne h hz hw hz0 hw0)
  have hh := test_eq (certified3 hj' hz hw ht hzw hwt) (exc_valid he) (exc_valid hf) hne heq
  simp only [Bool.false_eq_true,or_self] at hh

end XT
end
end

section
noncomputable section
namespace XT
open Finset JC DualCut

private lemma col_cell {z : ℕ} (hz : 173 ≤ z) {x : Pt} : x ∈ XT.cell z ↔ line 3 x = z := by
  rw [cell_mem,show grp z = 3 by unfold grp;split_ifs <;> omega]

lemma color_cover {e f z w : ℕ} {d m : JC.Pt → ℝ}
    (hp : JC.pos d m) (ha : XT.ok e f d m) (hz : live e f d z) (hw : live e f d w)
    (hz' : 173 ≤ z) (hw' : 173 ≤ w) (hn : z ≠ w) :
    ∀ x, 0 < m x → JC.line 3 x = z ∨ JC.line 3 x = w := by
  have he : grp z = grp w := by unfold grp;split_ifs <;> omega
  have hd := separate hn he
  have hc := coverage hp (ha _ hz) (ha _ hw) (fun _ h =>
    (disjoint_left.mp hd (mem_inter.mp h).1 (mem_inter.mp h).2).elim)
  intro x hx
  exact (mem_union.mp (hc (mem_filter.mpr ⟨mem_univ _,hx⟩))).imp
    (col_cell hz').mp (col_cell hw').mp

lemma pinch {e f i j z w : ℕ} {d m : JC.Pt → ℝ}
    (hp : JC.pos d m) (ha : XT.ok e f d m) (hi : live e f d i) (hj : live e f d j)
    (hz : live e f d z) (hw : live e f d w) (hi' : i < 173) (hj' : j < 173)
    (hz' : 173 ≤ z) (hw' : 173 ≤ w) (hn : z ≠ w)
    (hnc : ∀ x ∈ XT.cell i, x ∈ XT.cell j → JC.line 3 x ≠ z ∧ JC.line 3 x ≠ w) :
    XT.small m := by
  have hcol := color_cover hp ha hz hw hz' hw' hn
  have hzero (x : Pt) (hx : x ∈ XT.cell i ∩ XT.cell j) : m x = 0 := by
    obtain ⟨hx,hy⟩ := mem_inter.mp hx
    by_contra he
    exact (hcol x ((hp.1 x).lt_of_ne (Ne.symm he))).elim (hnc x hx hy).1 (hnc x hx hy).2
  have hc := coverage hp (ha _ hi) (ha _ hj) hzero
  have hsub : supp m ⊆ (XT.cell i ∩ XT.cell z ∪ XT.cell i ∩ XT.cell w) ∪
      (XT.cell j ∩ XT.cell z ∪ XT.cell j ∩ XT.cell w) := by
    intro x hx
    have hv := mem_union.mp (hc hx)
    have hb := hcol x (mem_filter.mp hx).2
    simp only [mem_union,mem_inter,col_cell hz',col_cell hw']
    exact hv.elim (fun a => Or.inl (hb.elim (fun b => Or.inl ⟨a,b⟩)
      (fun b => Or.inr ⟨a,b⟩))) (fun a => Or.inr (hb.elim
        (fun b => Or.inl ⟨a,b⟩) (fun b => Or.inr ⟨a,b⟩)))
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add
      (inter_le hi' (by omega : i ≠ z)) (inter_le hi' (by omega : i ≠ w))))
    ((card_union_le _ _).trans (Nat.add_le_add
      (inter_le hj' (by omega : j ≠ z)) (inter_le hj' (by omega : j ≠ w))))))

end XT
end
end

section
noncomputable section
namespace XT
open Finset JC

private lemma triple_away : ∀ c ∈ block 3, ∃ z ∈ block 3, ∃ w ∈ block 3, ∃ t ∈ block 3,
    z < w ∧ w < t ∧ c ≠ z ∧ c ≠ w ∧ c ≠ t := by decide +kernel

private lemma pair_away {a : ℕ} (ha : a ∈ block 3) (b : ℕ) :
    ∃ z ∈ block 3, ∃ w ∈ block 3, z < w ∧ a ≠ z ∧ a ≠ w ∧ b ≠ z ∧ b ≠ w := by
  obtain ⟨z,hz,w,hw,t,ht,h₁,h₂,h₃,h₄,h₅⟩ := triple_away a ha
  by_cases h : b = z
  · exact ⟨w,hw,t,ht,h₂,h₄,h₅,by omega,by omega⟩
  by_cases h' : b = w
  · exact ⟨z,hz,t,ht,by omega,h₃,h₅,h,by omega⟩
  exact ⟨z,hz,w,hw,h₁,h₃,h₄,h,h'⟩

set_option maxRecDepth 6000 in
private lemma colors_rest {e f a b : ℕ} {d m : Pt → ℝ} (hp : pos d m)
    (ha : XT.ok e f d m) (a₀ : a ∈ block 3) (b₀ : b ∈ block 3) (hab : a ≠ b)
    (a₁ : live e f d a) (b₁ : live e f d b) (z : ℕ) (hz : z ∈ block 3) (haz : a ≠ z)
    (hbz : b ≠ z) : reading d z = tot d ∧ ¬live e f d z := by
  have hc := color_cover hp ha a₁ b₁ (mem_Ico.mp a₀).1 (mem_Ico.mp b₀).1 hab
  have h0 (x : Pt) (hx : x ∈ XT.cell z) : ¬ 0 < m x := by
    rw [DualCut.cell_mem,((block_iff (by decide : 3 < 4)).mp hz).2] at hx
    intro h
    exact (hc x h).elim (fun h' => haz (h'.symm.trans hx)) (fun h' => hbz (h'.symm.trans hx))
  constructor
  · have hd (x : Pt) (hx : x ∈ XT.cell z) : d x = 0 :=
      Classical.byContradiction fun hn => h0 _ hx (hp.2.1 x hn)
    rw [DualCut.read_eq,sum_eq_zero hd,mul_zero,sub_zero]
  intro hl
  have hm := ha z hl
  rw [DualCut.read_eq,sum_eq_zero (fun x hx => le_antisymm (not_lt.mp (h0 x hx)) (hp.1 x)),
    mul_zero,sub_zero] at hm
  obtain ⟨x,hx⟩ := card_pos.mp ((show 0 < 3 by decide).trans_le hp.2.2)
  exact (sum_pos' (fun x _ => hp.1 x) ⟨x,mem_univ _,(mem_filter.mp hx).2⟩).ne' hm

set_option maxRecDepth 6000 in
lemma choices {e f : ℕ} {d m : JC.Pt → ℝ} (_hne : e ≠ f) (hp : JC.pos d m) (ha : XT.ok e f d m) :
    (∃ z ∈ JC.block 3, JC.reading d z = JC.tot d) ∧ e ≥ 173 ∧ f ≥ 173 ∨
    (∃ z ∈ JC.block 3, JC.reading d z = 0) ∧ e ≥ 173 ∧ f ≥ 173 ∨
    (∃ z ∈ JC.block 3, ∃ w ∈ JC.block 3, z < w ∧ JC.reading d z = 0 ∧ JC.reading d w = 0 ∧
      (e ≥ 173 ∨ f ≥ 173 ∨ JC.tot d = 0 ∧ ∃ a ∈ JC.block 3, ∃ b ∈ JC.block 3,
        a ≠ b ∧ live e f d a ∧ live e f d b ∧ a ≠ z ∧ a ≠ w ∧ b ≠ z ∧ b ≠ w)) ∨
    (∃ z ∈ JC.block 3, ∃ w ∈ JC.block 3, ∃ t ∈ JC.block 3, z < w ∧ w < t ∧
      JC.reading d z = 0 ∧ JC.reading d w = 0 ∧ JC.reading d t = 0) := by
  have zero {z : ℕ} (hz : z ∈ block 3) (nh : ¬live e f d z) (he : z ≠ e) (hf : z ≠ f) :
      reading d z = 0 :=
    Classical.byContradiction fun hn => nh ⟨(mem_Ico.mp hz).2,he,hf,hn⟩
  by_cases hh : ∃ a ∈ block 3, ∃ b ∈ block 3, a ≠ b ∧ live e f d a ∧ live e f d b
  · obtain ⟨a,ha₀,b,hb₀,hab,ha₁,hb₁⟩ := hh
    obtain ⟨z,hz,w,hw,hzw,haz,haw,hbz,hbw⟩ := pair_away ha₀ b
    obtain ⟨hz',hnz⟩ := colors_rest hp ha ha₀ hb₀ hab ha₁ hb₁ _ hz haz hbz
    obtain ⟨hw',hnw⟩ := colors_rest hp ha ha₀ hb₀ hab ha₁ hb₁ _ hw haw hbw
    by_cases h : 173 ≤ e ∧ 173 ≤ f
    · exact Or.inl ⟨⟨z,hz,hz'⟩,h⟩
    have h₁ := (mem_Ico.mp hz).1
    have h₂ := (mem_Ico.mp hw).1
    have ht : tot d = 0 := by
      by_cases he : z ≠ e ∧ z ≠ f
      · exact hz'.symm.trans (zero hz hnz he.1 he.2)
      exact hw'.symm.trans (zero hw hnw (by omega) (by omega))
    exact Or.inr (Or.inr (Or.inl ⟨z,hz,w,hw,hzw,hz'.trans ht,hw'.trans ht,
      .inr (.inr ⟨ht,a,ha₀,b,hb₀,hab,ha₁,hb₁,haz,haw,hbz,hbw⟩)⟩))
  have hv : ∃ a ∈ block 3, ∀ z ∈ block 3, a ≠ z → ¬ live e f d z := by
    by_cases hx : ∃ a ∈ block 3, live e f d a
    · obtain ⟨a,h₀,h₁⟩ := hx
      exact ⟨a,h₀,fun z hz hn hl => hh ⟨a,h₀,z,hz,hn,h₁,hl⟩⟩
    exact ⟨173,by decide,fun z hz _ hl => hx ⟨z,hz,hl⟩⟩
  obtain ⟨a,ha₀,hm⟩ := hv
  have z0 {z} (hz : z ∈ block 3) (haz : a ≠ z) (he : z ≠ e) (hf : z ≠ f) :=
    zero hz (hm z hz haz) he hf
  right
  by_cases he : 173 ≤ e
  · obtain ⟨z,hz,w,hw,hzw,haz,haw,hez,hew⟩ := pair_away ha₀ e
    by_cases hf : 173 ≤ f
    · left
      refine ⟨?_,he,hf⟩
      by_cases h : z = f
      · exact ⟨w,hw,z0 hw haw hew.symm (by omega)⟩
      exact ⟨z,hz,z0 hz haz hez.symm h⟩
    have h₁ := (mem_Ico.mp hz).1
    have h₂ := (mem_Ico.mp hw).1
    exact .inr (.inl ⟨z,hz,w,hw,hzw,z0 hz haz hez.symm (by omega),
      z0 hw haw hew.symm (by omega),.inl he⟩)
  by_cases hf : 173 ≤ f
  · obtain ⟨z,hz,w,hw,hzw,haz,haw,hfz,hfw⟩ := pair_away ha₀ f
    have h₁ := (mem_Ico.mp hz).1
    have h₂ := (mem_Ico.mp hw).1
    exact .inr (.inl ⟨z,hz,w,hw,hzw,z0 hz haz (by omega) hfz.symm,
      z0 hw haw (by omega) hfw.symm,.inr (.inl hf)⟩)
  obtain ⟨z,hz,w,hw,t,ht,h₁,h₂,haz,haw,hat⟩ := triple_away a ha₀
  have h₃ := (mem_Ico.mp hz).1
  exact .inr (.inr ⟨z,hz,w,hw,t,ht,h₁,h₂,z0 hz haz (by omega) (by omega),
    z0 hw haw (by omega) (by omega),z0 ht hat (by omega) (by omega)⟩)

end XT
end
end

section
noncomputable section
namespace XT
open JC Finset
def good (e f i j : ℕ) (x : JC.Pt) : Prop := x ∈ XT.cell i ∧
   ∀ r < 177, x ∈ XT.cell r → r ≠ i → r ≠ e → r ≠ f → ¬ Disjoint (XT.cell r) (XT.cell j)
end XT
end
end

section
noncomputable section
namespace XT.DualCut
open Finset JC

variable {i j e f r : ℕ} {x y : Pt} {d m : Pt → ℝ}

lemma pick (hed : Disjoint (XT.cell e) (XT.cell f)) (hxy : x ≠ y) (i : ℕ) :
    ∃ r < 177, r ≠ e ∧ r ≠ f ∧ r ≠ i ∧ x ∈ XT.cell r ∧ y ∉ XT.cell r := by
  let S := (range 177).filter (fun r => x ∈ XT.cell r)
  have h4 : 4 ≤ S.card := by
    have hm (g : ℕ) (hg : g ∈ range 4) := (block_iff (mem_range.mp hg)).mp (line_mem g x)
    rw [← card_range 4]
    apply card_le_card_of_injOn (fun g => line g x)
    · intro g hg
      obtain ⟨hl,he⟩ := hm g hg
      exact mem_filter.mpr ⟨mem_range.mpr hl,cell_mem.mpr (by rw [he])⟩
    intro g hg h hh he
    exact (hm g hg).2.symm.trans ((congrArg grp he).trans (hm h hh).2)
  let a := if x ∈ XT.cell e then e else f
  let T := (S.erase a).erase i
  have hm (r : ℕ) (hr : r ∈ T) : r < 177 ∧ r ≠ e ∧ r ≠ f ∧ r ≠ i ∧ x ∈ XT.cell r := by
    obtain ⟨hri,hr⟩ := mem_erase.mp hr
    obtain ⟨hra,hr⟩ := mem_erase.mp hr
    obtain ⟨hr,hx⟩ := mem_filter.mp hr
    refine ⟨mem_range.mp hr,?_,?_,hri,hx⟩
    · rintro rfl; exact hra (by simp [a,hx])
    · rintro rfl
      have he : x ∉ XT.cell e := fun h => disjoint_left.mp hed h hx
      exact hra (by simp [a,he])
  by_contra hh
  have hy (r : ℕ) (hr : r ∈ T) : y ∈ XT.cell r := by
    obtain ⟨hr,he,hf,hi,hx⟩ := hm r hr
    exact Classical.byContradiction fun h => hh ⟨r,hr,he,hf,hi,hx,h⟩
  have h1 : T.card ≤ 1 := by
    refine card_le_one_iff.mpr fun {r s} hr hs => ?_
    have hxr := (hm r hr).2.2.2.2
    have hxs := (hm s hs).2.2.2.2
    by_contra hne
    by_cases h : r < 173
    · exact hxy (cross h hne hxr (hy r hr) hxs (hy s hs))
    by_cases h' : s < 173
    · exact hxy (cross h' (Ne.symm hne) hxs (hy s hs) hxr (hy r hr))
    exact disjoint_left.mp (separate hne (by unfold grp;split_ifs <;> omega)) hxr hxs
  have erase (U : Finset ℕ) (b : ℕ) : U.card ≤ (U.erase b).card + 1 := by
    by_cases hb : b ∈ U
    · exact (card_erase_add_one hb).symm.le
    rw [erase_eq_of_notMem hb];omega
  have h₂ := erase S a
  have h₃ := erase (S.erase a) i
  unfold T at h1
  omega

lemma active_good (hp : pos d m) (ha : ok e f d m) (ht : tot d = 0) (hn : ¬ small m)
    (hi : i < 173) (hj : j < 173) (hm : reading m j = 0)
    (hc : supp m ⊆ XT.cell i ∪ XT.cell j) (hxi : x ∈ XT.cell i) (hx : d x ≠ 0) :
    good e f i j x := by
  refine ⟨hxi,fun r hr hxr hri hre hrf hd => ?_⟩
  have hu (z : Pt) (hz : z ∈ XT.cell r) (hz' : d z ≠ 0) : z = x := by
    have hs : z ∈ supp m := mem_filter.mpr ⟨mem_univ _,hp.2.1 _ hz'⟩
    have hzi := (mem_union.mp (hc hs)).resolve_right fun h => disjoint_left.mp hd hz h
    exact cross hi hri.symm hzi hxi hz hxr
  have hmr := measured ht ha hr hre hrf hxr hx hu
  have hc' := coverage hp hmr hm (fun _ h =>
    (disjoint_left.mp hd (mem_inter.mp h).1 (mem_inter.mp h).2).elim)
  have hs : supp m ⊆ (XT.cell i ∩ XT.cell r) ∪ XT.cell j := by
    intro z hz
    rcases mem_union.mp (hc hz) with hz'|hz'
    · rcases mem_union.mp (hc' hz) with hz''|hz''
      · exact mem_union_left _ (mem_inter.mpr ⟨hz',hz''⟩)
      exact mem_union_right _ hz''
    exact mem_union_right _ hz'
  apply hn
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add (inter_le hi hri.symm) (cell_size hj)))

end XT.DualCut
end
end

section
noncomputable section
namespace XT
open Finset JC DualCut

set_option maxRecDepth 6000 in
lemma split_of_uniqueness
    (hu : ∀ {e f i j : ℕ}, Disjoint (XT.cell e) (XT.cell f) → i < 173 → j < 173 →
      Disjoint (XT.cell i) (XT.cell j) → ∀ {x y z : Pt}, good e f i j x → good e f j i y →
        good e f i j z → x = z)
    {e f : ℕ} {d m : JC.Pt → ℝ} (hed : Disjoint (XT.cell e) (XT.cell f))
    (hp : JC.pos d m) (ha : XT.ok e f d m) (ht : JC.tot d = 0) (hs : XT.split e f d) :
    XT.small m := by
  by_contra hn
  obtain ⟨i,hi,j,hj,hd,hi',hj'⟩ := hs
  have hmi := ha _ hi'
  have hmj := ha _ hj'
  have hc := coverage hp hmi hmj (fun _ h =>
    (disjoint_left.mp hd (mem_inter.mp h).1 (mem_inter.mp h).2).elim)
  have hc' : supp m ⊆ XT.cell j ∪ XT.cell i := by rw [union_comm];exact hc
  obtain ⟨x,hxi,hx⟩ := witness ht hi'.2.2.2
  obtain ⟨y,hyj,hy⟩ := witness ht hj'.2.2.2
  have hxy : x ≠ y := fun h => disjoint_left.mp hd (h ▸ hxi) hyj
  have gx := active_good hp ha ht hn hi hj hmj hc hxi hx
  have gy := active_good hp ha ht hn hj hi hmi hc' hyj hy
  have pair (z : Pt) (hz : d z ≠ 0) : z = x ∨ z = y := by
    have hzm : z ∈ supp m := mem_filter.mpr ⟨mem_univ _,hp.2.1 z hz⟩
    rcases mem_union.mp (hc hzm) with h|h
    · exact .inl (hu hed hi hj hd gx gy (active_good hp ha ht hn hi hj hmj hc h hz)).symm
    exact .inr (hu hed hj hi hd.symm gy gx (active_good hp ha ht hn hj hi hmi hc' h hz)).symm
  obtain ⟨r,hr,re',rf',ri,hxr,hyr⟩ := pick hed hxy i
  obtain ⟨s,hs,se',sf',sj,hys,hxs⟩ := pick hed hxy.symm j
  have hmr := measured ht ha hr re' rf' hxr hx (fun z hz hnz =>
    (pair z hnz).resolve_right fun he => hyr (he ▸ hz))
  have hms := measured ht ha hs se' sf' hys hy (fun z hz hnz =>
    (pair z hnz).resolve_left fun he => hxs (he ▸ hz))
  have hzero (z : Pt) (hz : z ∈ XT.cell r ∩ XT.cell s) : m z = 0 := by
    by_contra hz'
    have hpz : z ∈ supp m := mem_filter.mpr ⟨mem_univ _,(hp.1 z).lt_of_ne (Ne.symm hz')⟩
    obtain ⟨hzr,hzs⟩ := mem_inter.mp hz
    rcases mem_union.mp (hc hpz) with hzi|hzj
    · exact hxs ((cross hi ri.symm hzi hxi hzr hxr) ▸ hzs)
    exact hyr ((cross hj sj.symm hzj hyj hzs hys) ▸ hzr)
  have hcs := coverage hp hmr hms hzero
  have hsub : supp m ⊆ (XT.cell i ∩ XT.cell r ∪ XT.cell i ∩ XT.cell s) ∪
      (XT.cell j ∩ XT.cell r ∪ XT.cell j ∩ XT.cell s) := by
    intro z hz
    have ha := hc hz
    have hb := hcs hz
    simp only [mem_union,mem_inter] at ha hb ⊢
    exact ha.elim (fun hi => Or.inl (hb.elim (fun hr => Or.inl ⟨hi,hr⟩)
      (fun hs => Or.inr ⟨hi,hs⟩))) (fun hj => Or.inr (hb.elim
        (fun hr => Or.inl ⟨hj,hr⟩) (fun hs => Or.inr ⟨hj,hs⟩)))
  have his : i ≠ s := fun h => hxs (h ▸ hxi)
  have hjr : j ≠ r := fun h => hyr (h ▸ hyj)
  apply hn
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (inter_le hi ri.symm) (inter_le hi his)))
    ((card_union_le _ _).trans (Nat.add_le_add (inter_le hj hjr) (inter_le hj sj.symm)))))

end XT
end
end

section
noncomputable section
namespace XT
namespace Geo
open JC Finset

def toPt (n : ℕ) : Pt := ⟨n % 171,Nat.mod_lt _ (by decide)⟩
def tiny (i : ℕ) := (short i).image toPt
def anc (x : Pt) : Finset ℕ := {line 0 x,line 1 x,line 2 x,line 3 x}
def bars (i : ℕ) := (tiny i).biUnion anc
local instance : Std.Commutative (α := ℕ) (· ||| ·) := ⟨Nat.or_comm⟩
local instance : Std.Associative (α := ℕ) (· ||| ·) := ⟨Nat.or_assoc⟩
def bits (s : Finset ℕ) := s.fold (· ||| ·) 0 (fun i => (1:ℕ) <<< i)
def mask (i : ℕ) := bits (bars i)
def rare (x : Pt) : Finset ℕ :=
  if x.val = 7 then {105} else if x.val = 14 then {102} else if x.val = 21 then {18}
  else if x.val = 71 then {147} else if x.val = 96 then {118} else if x.val = 118 then {52}
  else ∅
def triMask (a b c : ℕ) :=
  (((a &&& b) ||| (a &&& c)) ||| (b &&& c)) ^^^ ((a &&& b) &&& c)
def tri (x : Pt) := bits (range 173) &&&
  triMask (mask (line 0 x)) (mask (line 1 x)) (mask (line 2 x))
def holes (i j : ℕ) (x : Pt) := (anc x \ bars j).erase i

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 6000 in
lemma tri_checked : ∀ x : Pt, tri x = bits (rare x) := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 6000 in
lemma rare_checked : ∀ x : Pt, ∀ j ∈ rare x, ∀ i ∈ anc x, i < 173 → i ∉ bars j →
    holes i j x = ∅ →
    (∀ z ∈ tiny i, (holes i j z).card ≤ 1 → x = z) ∧
    (∀ y ∈ tiny j, ∀ z ∈ tiny j, (holes j i y).card ≤ 1 → (holes j i z).card ≤ 1 → y = z) := by
  decide +kernel

end Geo
end XT
end
end

section
noncomputable section
namespace XT
open Finset JC

def free (i j : ℕ) (x : JC.Pt) := ∀ r < 177, x ∈ XT.cell r → r ≠ i →
  ¬ Disjoint (XT.cell r) (XT.cell j)

private lemma miss {e f i j : ℕ} {x : Pt} (hx : good e f i j x) (hn : ¬ free i j x) :
    ∃ r, (r = e ∨ r = f) ∧ x ∈ XT.cell r ∧ r ≠ i ∧ Disjoint (XT.cell r) (XT.cell j) := by
  unfold free at hn
  push Not at hn
  obtain ⟨r,hr,hxr,hri,hd⟩ := hn
  refine ⟨r,?_,hxr,hri,hd⟩
  by_cases he : r = e
  · exact .inl he
  exact .inr (Classical.byContradiction fun hf => hx.2 r hr hxr hri he hf hd)

lemma one_free {e f i j : ℕ} (hi : i < 173) {x y z : JC.Pt}
    (hx : good e f i j x) (hy : good e f j i y)
    (hz : good e f i j z) (hxz : x ≠ z) :
    free i j x ∨ free i j z ∨ free j i y := by
  by_contra! hn
  obtain ⟨a,ha,hxa,hai,had⟩ := miss hx hn.1
  obtain ⟨b,hb,hzb,_,hbd⟩ := miss hz hn.2.1
  obtain ⟨c,hc,hyc,_,_⟩ := miss hy hn.2.2
  have hab : a ≠ b := fun he =>
    hxz (DualCut.cross hi hai.symm hx.1 hz.1 hxa (he.symm ▸ hzb))
  have hac : a ≠ c := fun he => disjoint_left.mp had (he.symm ▸ hyc) hy.1
  have hbc : b ≠ c := fun he => disjoint_left.mp hbd (he.symm ▸ hyc) hy.1
  omega
end XT
end
end

section
noncomputable section
namespace XT
namespace Geo
open JC Finset

lemma bits_test (s : Finset ℕ) (j : ℕ) : (bits s).testBit j = true ↔ j ∈ s := by
  unfold bits
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [fold_insert ha,Nat.testBit_or,Bool.or_eq_true,ih,mem_insert]
    simp [Nat.one_shiftLeft,Nat.testBit_two_pow,eq_comm]

lemma cell_tiny {i : ℕ} (hi : i < 173) : XT.cell i = tiny i := by
  have h : JC.row i = short i := by rw [JC.row,ite_eq_left hi,cell_short hi]
  ext x
  simp only [XT.cell,mem_filter,mem_univ,true_and,← row_mem (show i < 177 by omega),h,tiny,mem_image]
  constructor
  · intro hx
    exact ⟨x.val,hx,Fin.ext (Nat.mod_eq_of_lt x.isLt)⟩
  · rintro ⟨n,hn,rfl⟩
    have hb : ∀ j ∈ range 173, ∀ a ∈ short j, a < 171 := by decide +kernel
    simpa only [toPt,Nat.mod_eq_of_lt (hb _ (mem_range.mpr hi) _ hn)] using hn

lemma anc_iff {i : ℕ} {x : Pt} : i ∈ anc x ↔ i < 177 ∧ x ∈ XT.cell i := by
  simp only [anc,mem_insert,mem_singleton,XT.cell,mem_filter,mem_univ,true_and]
  constructor
  · rintro (rfl|rfl|rfl|rfl)
    all_goals
      refine ⟨?_,?_⟩
      · exact ((block_iff (by decide)).mp (line_mem _ x)).1
      · rw [((block_iff (by decide)).mp (line_mem _ x)).2]
  · rintro ⟨_,hx⟩
    have h := grp_lt i
    have hh : grp i = 0 ∨ grp i = 1 ∨ grp i = 2 ∨ grp i = 3 := by omega
    rcases hh with he|he|he|he <;> rw [he] at hx
    · exact .inl hx.symm
    · exact .inr (.inl hx.symm)
    · exact .inr (.inr (.inl hx.symm))
    · exact .inr (.inr (.inr hx.symm))

lemma bar_iff {i j : ℕ} (hi : i < 173) (hj : j < 177) :
    j ∈ bars i ↔ ¬ Disjoint (XT.cell i) (XT.cell j) := by
  rw [bars,mem_biUnion,← cell_tiny hi,not_disjoint_iff]
  simp only [anc_iff,hj,true_and]

lemma forced {i j : ℕ} (hi : i < 173) (hj : j < 173)
    (hd : Disjoint (XT.cell i) (XT.cell j)) {x : Pt} (hx : x ∈ XT.cell i)
    (hall : free i j x) :
    (∀ z ∈ tiny i, (holes i j z).card ≤ 1 → x = z) ∧
    (∀ y ∈ tiny j, ∀ z ∈ tiny j, (holes j i y).card ≤ 1 → (holes j i z).card ≤ 1 → y = z) := by
  have hix : i ∈ anc x := anc_iff.mpr ⟨by omega,hx⟩
  have hnot : i ∉ bars j := fun h => (bar_iff hj (by omega)).mp h hd.symm
  have he : holes i j x = ∅ := by
    apply eq_empty_of_forall_notMem
    intro r hr
    obtain ⟨hri,hr⟩ := mem_erase.mp hr
    obtain ⟨hr,hn⟩ := mem_sdiff.mp hr
    obtain ⟨hr,hxr⟩ := anc_iff.mp hr
    exact hn ((bar_iff hj hr).mpr (fun hh => hall r hr hxr hri hh.symm))
  refine rare_checked x j ?_ i hix hi hnot he
  have hm (r : ℕ) (hr : r < 173) (hx' : r ∈ anc x) :
      (mask r).testBit j = true ↔ r ≠ i := by
    rw [mask,bits_test,bar_iff hr (by omega)]
    constructor
    · rintro h rfl; exact h hd
    · intro h
      exact hall r (by omega) (anc_iff.mp hx').2 h
  have ha : line 0 x ∈ range 57 := line_mem 0 x
  have hb : line 1 x ∈ Ico 57 115 := line_mem 1 x
  have hc : line 2 x ∈ Ico 115 173 := line_mem 2 x
  have hd' : line 3 x ∈ Ico 173 177 := line_mem 3 x
  simp only [mem_range,mem_Ico] at ha hb hc hd'
  have h₀ := hm (line 0 x) (by omega) (by simp [anc])
  have h₁ := hm (line 1 x) (by omega) (by simp [anc])
  have h₂ := hm (line 2 x) (by omega) (by simp [anc])
  simp only [anc,mem_insert,mem_singleton] at hix
  rw [← bits_test,← tri_checked,tri,Nat.testBit_and,Bool.and_eq_true,bits_test]
  refine ⟨mem_range.mpr hj,?_⟩
  simp only [triMask,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor]
  grind

lemma bound {e f i j : ℕ} (hed : Disjoint (XT.cell e) (XT.cell f)) (hj : j < 173)
    {x : Pt} (hx : good e f i j x) : (holes i j x).card ≤ 1 := by
  have hh {r : ℕ} (h : r ∈ holes i j x) :
      (r = e ∨ r = f) ∧ x ∈ XT.cell r := by
    obtain ⟨hri,hr⟩ := mem_erase.mp h
    obtain ⟨hr,hn⟩ := mem_sdiff.mp hr
    obtain ⟨hr,hxr⟩ := anc_iff.mp hr
    refine ⟨?_,hxr⟩
    by_contra! h
    exact hn ((bar_iff hj hr).mpr (fun hc => hx.2 r hr hxr hri h.1 h.2 hc.symm))
  rw [Finset.card_le_one]
  intro a ha b hb
  rcases hh ha with ⟨rfl|rfl,hxa⟩
  · rcases hh hb with ⟨rfl|rfl,hxb⟩
    · rfl
    · exact (disjoint_left.mp hed hxa hxb).elim
  · rcases hh hb with ⟨rfl|rfl,hxb⟩
    · exact (disjoint_left.mp hed hxb hxa).elim
    · rfl
end Geo

open Geo
theorem good_uniq {e f i j : ℕ} (hed : Disjoint (XT.cell e) (XT.cell f))
    (hi : i < 173) (hj : j < 173) (hd : Disjoint (XT.cell i) (XT.cell j))
    {x y z : JC.Pt} (hx : good e f i j x) (hy : good e f j i y) (hz : good e f i j z) : x = z := by
  by_contra hne
  have tx : x ∈ tiny i := cell_tiny hi ▸ hx.1
  have tz : z ∈ tiny i := cell_tiny hi ▸ hz.1
  rcases one_free hi hx hy hz hne with h|h|h
  · exact hne ((forced hi hj hd hx.1 h).1 z tz (bound hed hj hz))
  · exact hne ((forced hi hj hd hz.1 h).1 x tx (bound hed hj hx)).symm
  · exact hne ((forced hj hi hd.symm hy.1 h).2 x tx z tz (bound hed hj hx) (bound hed hj hz))

end XT
end
end

section
noncomputable section
namespace XT

theorem split_small {e f : ℕ} {d m : JC.Pt → ℝ}
    (hed : Disjoint (XT.cell e) (XT.cell f)) (hp : JC.pos d m) (ha : XT.ok e f d m)
    (ht : JC.tot d = 0) (hs : XT.split e f d) : XT.small m :=
  split_of_uniqueness (@good_uniq) hed hp ha ht hs

end XT
end
end

section
namespace XT
open JC Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
lemma cert0 : (List.range' 0 10).all cert = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
lemma cert10 : (List.range' 10 10).all cert = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
lemma cert20 : (List.range' 20 10).all cert = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
lemma cert30 : (List.range' 30 10).all cert = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
lemma cert40 : (List.range' 40 10).all cert = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
lemma cert50 : (List.range' 50 10).all cert = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
lemma cert60 : (List.range' 60 10).all cert = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
lemma cert70 : (List.range' 70 10).all cert = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
lemma cert80 : (List.range' 80 10).all cert = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
lemma cert90 : (List.range' 90 10).all cert = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
lemma cert100 : (List.range' 100 10).all cert = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
lemma cert110 : (List.range' 110 10).all cert = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
lemma cert120 : (List.range' 120 10).all cert = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
lemma cert130 : (List.range' 130 10).all cert = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
lemma cert140 : (List.range' 140 10).all cert = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
lemma cert150 : (List.range' 150 10).all cert = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
lemma cert160 : (List.range' 160 10).all cert = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
lemma cert170 : (List.range' 170 3).all cert = true := by decide +kernel

theorem checked : (List.range 173).all cert = true := by
  have h : List.range 173 = List.range' 0 10 ++
      List.range' 10 10 ++
      List.range' 20 10 ++
      List.range' 30 10 ++
      List.range' 40 10 ++
      List.range' 50 10 ++
      List.range' 60 10 ++
      List.range' 70 10 ++
      List.range' 80 10 ++
      List.range' 90 10 ++
      List.range' 100 10 ++
      List.range' 110 10 ++
      List.range' 120 10 ++
      List.range' 130 10 ++
      List.range' 140 10 ++
      List.range' 150 10 ++
      List.range' 160 10 ++
      List.range' 170 3 := by decide +kernel
  rw [h]
  simp only [List.all_append,cert0,cert10,cert20,cert30,cert40,cert50,cert60,cert70,cert80,cert90,cert100,cert110,cert120,cert130,cert140,cert150,cert160,cert170]
  rfl
end XT
end

section
namespace XT
open Finset JC
variable {e f j z w : ℕ} {d m : Pt → ℝ}

lemma exc_large (d : Pt → ℝ) (j : ℕ) (he : 173 ≤ e) : exc d j e = 0 := by
  exact ite_eq_right fun h => (not_lt.mpr he) h.1

set_option maxRecDepth 8000 in
lemma not_denom : ∀ j ∈ range 173, ∀ z ∈ block 3, u j z ≠ denom := by decide +kernel

lemma both_large (hj : j ∈ range 173) (hne : e ≠ f) (h : focus d j e f)
    (he : 173 ≤ e) (hf : 173 ≤ f) (hz : z ∈ block 3)
    (hr : reading d z = tot d ∨ reading d z = 0) : d = 0 := by
  have hb := exc_large d j he
  have hc := exc_large d j hf
  apply XT.recover h _ hb hc
  have hx := eqn hne h hz
  rw [hb,hc,mul_zero,mul_zero,add_zero,add_zero] at hx
  rcases hr with h1|h1
  · rw [h1,← sub_eq_zero,← sub_mul] at hx
    apply (mul_eq_zero.mp hx).resolve_left
    exact sub_ne_zero.mpr (by exact_mod_cast not_denom j hj z hz)
  rw [h1,mul_zero] at hx
  exact (mul_eq_zero.mp hx).resolve_left (by exact_mod_cast nonzero_main j hj z hz)

lemma skip_or (hne : e ≠ f) (h : focus d j e f) (ht : tot d = 0)
    (he : exc d j e ≠ 0) (hf : exc d j f ≠ 0)
    (h2 : as2 j z w) (hz : z ∈ block 3) (hw : w ∈ block 3)
    (hz0 : reading d z = 0) (hw0 : reading d w = 0) :
    skip j z w e f = true ∨ skip j z w f e = true := by
  have h1 := zero_eqn hne h hz hz0
  have h3 := zero_eqn hne h hw hw0
  rw [ht,mul_zero,zero_add] at h1 h3
  exact test_eq (Bool.and_eq_true_iff.mp h2).1 (exc_valid he) (exc_valid hf) hne
    (parallel he h1 h3)

lemma swap_ok (ha : ok e f d m) : ok f e d m :=
  fun r hr => ha r ⟨hr.1,hr.2.2.1,hr.2.1,hr.2.2.2⟩
lemma swap_live {r : ℕ} (hr : live e f d r) : live f e d r := ⟨hr.1,hr.2.2.1,hr.2.1,hr.2.2.2⟩
end XT
end

section
noncomputable section
namespace XT
open Finset JC

private lemma connects_from {i k : ℕ} {x : Pt} (hi : i < 173) (hx : x ∈ XT.cell i)
    (hy : x ∈ XT.cell k) (p : Pt → Bool) (hp : p x = true) : connects i k p = true := by
  rw [DualCut.cell_mem] at hx hy
  have h := (row_mem (by omega : i < 177) x).mpr hx
  rw [JC.row,ite_eq_left hi,mem_cell_data] at h
  obtain ⟨_,l,hl,he⟩ := h
  have hd : decodePt (token i l) = x := by
    rw [he]
    apply Fin.ext
    simp [decodePt,Nat.mod_eq_of_lt x.isLt]
  refine List.any_eq_true.mpr ⟨l,List.mem_range.mpr (mem_range.mp hl),?_⟩
  simp [hd,hx,hy,hp]

lemma skip_small {e f j z w a b : ℕ} {d m : JC.Pt → ℝ}
    (hed : Disjoint (XT.cell e) (XT.cell f)) (hp : JC.pos d m) (ha : XT.ok e f d m)
    (ht : JC.tot d = 0) (h : ∀ r < 173, live e f d r → r = select j r)
    (he : exc d j e ≠ 0) (hf : exc d j f ≠ 0) (_hz : z ∈ JC.block 3) (_hw : w ∈ JC.block 3)
    (hab : a ≠ b) (hla : live e f d a) (hlb : live e f d b)
    (ha' : a ∈ JC.block 3) (hb' : b ∈ JC.block 3)
    (haz : a ≠ z) (haw : a ≠ w) (hbz : b ≠ z) (hbw : b ≠ w)
    (hs : skip j z w e f = true) : XT.small m := by
  rw [skip,Bool.or_eq_true] at hs
  rcases hs with hs|hs
  · obtain ⟨l,_,hl⟩ := List.any_eq_true.mp hs
    simp only [Bool.and_eq_true,beq_iff_eq,and_true] at hl
    exact (disjoint_left.mp hed (DualCut.cell_mem.mpr hl.1) (DualCut.cell_mem.mpr hl.2)).elim
  obtain ⟨hge,hn⟩ := Bool.and_eq_true_iff.mp hs
  have hne : grp e ≠ grp f := bne_iff_ne.mp hge
  have rev {i k r : ℕ} (hr : live i k d r) : live k i d r :=
    ⟨hr.1,hr.2.2.1,hr.2.1,hr.2.2.2⟩
  obtain ⟨hi,hli⟩ := reply h ht he hf hne
  obtain ⟨hk,hlk⟩ := reply (fun r hr hl => h r hr (rev hl)) ht hf he hne.symm
  refine pinch hp ha hli (rev hlk) hla hlb hi hk (mem_Ico.mp ha').1 (mem_Ico.mp hb').1 hab ?_
  intro x hx hy
  have no (c : ℕ) (hcz : c ≠ z) (hcw : c ≠ w) : line 3 x ≠ c := by
    intro hc
    have hconn := connects_from hi hx hy (fun x => line 3 x != z && line 3 x != w)
      (by simp [hc,hcz,hcw])
    simp [hconn] at hn
  exact ⟨no a haz haw,no b hbz hbw⟩

end XT
end
end

section
noncomputable section
namespace XT
open JC Finset

-- Three trial points per line suffice, including the four long colour lines.
private def trial (x : Pt) (g : Fin 4) (j : Fin 3) : Pt :=
  if g.val < 3 then JC.other x g j else
  let n := line 3 x
  if n = 173 then ![0,4,8] j else if n = 174 then ![10,17,22] j else
  if n = 175 then ![1,2,5] j else ![3,6,9] j

set_option synthInstance.maxSize 500 in
set_option maxRecDepth 5000 in
private lemma trial_ok : ∀ x : Pt, ∀ g h : Fin 4, g < h →
    ∃ a b : Fin 3, let y := trial x g a; let z := trial x h b
    x ≠ y ∧ x ≠ z ∧ line g x = line g y ∧ line h x = line h z ∧
    ∀ k : Fin 4, line k y ≠ line k z := by
  decide +kernel

private lemma find_pts (x : Pt) (u v : Fin 4) (hu : u ≠ v) :
    ∃ y z : Pt, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ∀ r < 177, r ≠ line u x → r ≠ line v x →
      ((x.val ∈ row r ↔ y.val ∈ row r) ∨ (x.val ∈ row r ↔ z.val ∈ row r)) := by
  have aux : ∀ i j : Fin 4, i ≠ j → ∃ g h : Fin 4, g < h ∧
      ∀ k : Fin 4, k ≠ i → k ≠ j → k = g ∨ k = h := by decide
  obtain ⟨g,h,hgh,hh⟩ := aux u v hu
  obtain ⟨a,b,hx,hy,ha,hb,hd⟩ := trial_ok x g h hgh
  refine ⟨trial x g a,trial x h b,hx,hy,fun e => hd g (congrArg (line g) e),?_⟩
  intro r hr hrs hrt
  let k : Fin 4 := ⟨grp r,grp_lt _⟩
  simp only [row_mem hr]
  by_cases he : line k x = r
  · rcases hh k (fun h => hrs (by rw [← h];exact he.symm))
        (fun h => hrt (by rw [← h];exact he.symm)) with hk|hk
    · exact Or.inl (iff_of_true he ((show line k x = line k (trial x g a) by rw [hk];exact ha).symm.trans he))
    · exact Or.inr (iff_of_true he ((show line k x = line k (trial x h b) by rw [hk];exact hb).symm.trans he))
  · by_cases ha' : line k (trial x g a) = r
    · exact Or.inr (iff_of_false he (fun h => hd k (ha'.trans h.symm)))
    · exact Or.inl (iff_of_false he ha')

private def wt (x y z : ℕ) (a b : ℝ) (j : ℕ) : ℝ :=
  (if j = x then a else 0) + (if j = y then b else 0) + (if j = z then 1 else 0)

private lemma bal (x y z : ℕ) (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (a b : ℝ) (U : Finset ℕ) :
    balance U (wt x y z a b) = (if x ∈ U then -a else a) +
      (if y ∈ U then -b else b) + (if z ∈ U then -1 else 1) := by
  let u (i : ℕ) (c : ℝ) := if i ∈ U then -c else c
  trans ∑ i ∈ D, ((if i = x then u i a else 0) + (if i = y then u i b else 0) +
    (if i = z then u i 1 else 0))
  · apply sum_congr rfl
    intro i _
    unfold wt u
    split_ifs <;> ring
  · simp only [sum_add_distrib,sum_ite_eq',hx,hy,hz,ite_true,u]

private lemma build (e f x y z : ℕ) (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hs : ∀ r < 177, r ≠ e → r ≠ f →
      ((x ∈ row r ↔ y ∈ row r) ∨ (x ∈ row r ↔ z ∈ row r))) : result e f := by
  have hc : ({x,y,z} : Finset ℕ).card = 3 := by simp [hxy,hxz,hyz]
  have support (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      (D.filter fun i => 0 < wt x y z a b i) = {x,y,z} := by
    ext i
    rw [mem_filter]
    by_cases hi : i = x
    · subst i; simp [wt,hx,hxy,hxz,ha]
    by_cases hj : i = y
    · subst i; simp [wt,hy,hi,hyz,hb]
    by_cases hk : i = z
    · subst i; simp [wt,hz,hi,hj]
    simp [wt,hi,hj,hk]
  have weight' (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : weight (wt x y z a b) := by
    refine ⟨fun i _ => ?_,(support a b ha hb ▸ hc.ge : 3 ≤ (D.filter fun i => 0 < wt x y z a b i).card)⟩
    unfold wt
    split_ifs <;> linarith
  refine ⟨wt x y z 4 3,wt x y z 2 5,⟨weight' _ _ (by norm_num) (by norm_num),
    weight' _ _ (by norm_num) (by norm_num),⟨x,hx,?_⟩,?_⟩,?_⟩
  · norm_num [wt,hxy,hxz]
  · intro U hU
    obtain ⟨hf,hU⟩ := mem_erase.mp hU
    obtain ⟨he,hU⟩ := mem_erase.mp hU
    rw [H_image] at hU
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hU
    have h := hs r (mem_range.mp hr) (fun h => he (congrArg row h)) (fun h => hf (congrArg row h))
    rw [bal _ _ _ hx hy hz,bal _ _ _ hx hy hz]
    rcases h with h|h <;> simp only [h] <;> split_ifs <;> norm_num
  · rw [filter_or,support _ _ (by norm_num) (by norm_num),support _ _ (by norm_num) (by norm_num),
      union_idempotent,hc]
    decide

theorem corner (e f : ℕ) (he : e < 177) (hf : f < 177) (hne : e ≠ f)
    (hm : ¬ Disjoint (XT.cell e) (XT.cell f)) : XT.result e f := by
  clear he hf
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp hm
  have hxe := (mem_filter.mp hx).2
  have hxf := (mem_filter.mp hy).2
  let u : Fin 4 := ⟨grp e,grp_lt _⟩
  let v : Fin 4 := ⟨grp f,grp_lt _⟩
  have huv : u ≠ v := fun h => hne (hxe.symm.trans ((congrArg (fun g : Fin 4 => line g x) h).trans hxf))
  obtain ⟨y,z,hxy,hxz,hyz,ha⟩ := find_pts x u v huv
  exact build e f x.val y.val z.val (mem_range.mpr x.isLt) (mem_range.mpr y.isLt)
    (mem_range.mpr z.isLt) (fun h => hxy (Fin.ext h)) (fun h => hxz (Fin.ext h))
    (fun h => hyz (Fin.ext h)) (fun r hr hre hrf => ha r hr
      (fun h => hre (h.trans hxe)) (fun h => hrf (h.trans hxf)))

end XT
end
end

section
noncomputable section
namespace XT
open Finset JC

private lemma disjoint_result (sound : ∀ e f : ℕ, e < 177 → f < 177 → e ≠ f →
    Disjoint (XT.cell e) (XT.cell f) → ∀ d m : JC.Pt → ℝ, JC.pos d m →
    XT.ok e f d m → d ≠ 0 → XT.small m)
    (e f : ℕ) (he : e ∈ range 177) (hf : f ∈ range 177) (hne : e ≠ f)
    (hd : Disjoint (XT.cell e) (XT.cell f)) (w v : ℕ → ℝ)
    (hwv : collision ((H.erase (row e)).erase (row f)) w v) : result e f := by
  refine ⟨w,v,hwv,?_⟩
  obtain ⟨hw,hv,⟨i,hi,hneq⟩,hs⟩ := hwv
  let d : Pt → ℝ := fun j => w j.val - v j.val
  let m : Pt → ℝ := fun j => w j.val + v j.val
  have hp : pos d m := polar_pos w v hw.1 hv.1 hw.2
  have hn : d ≠ 0 := fun h => hneq (sub_eq_zero.mp (congrFun h ⟨i,mem_range.mp hi⟩))
  have hk : ok e f d m := by
    rintro r ⟨hr,hre,hrf,hdr⟩
    have hr' := mem_range.mpr hr
    have h1 : row r ≠ row e := fun h => hre (@row_injective r hr' e he h)
    have h2 : row r ≠ row f := fun h => hrf (@row_injective r hr' f hf h)
    have h3 : row r ∈ H := by rw [H_image];exact mem_image_of_mem row hr'
    exact (reading_orth hr w v (hs _ (mem_erase.mpr ⟨h2,mem_erase.mpr ⟨h1,h3⟩⟩))).resolve_left hdr
  have h := sound e f (mem_range.mp he) (mem_range.mp hf) hne hd d m hp hk hn
  unfold small at h
  rw [← card_image_of_injective _ (Fin.val_injective (n := 171))] at h
  refine le_trans (card_le_card ?_) h
  intro x hx
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  refine mem_image.mpr ⟨⟨x,mem_range.mp hx⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
  exact hx'.elim (fun h => add_pos_of_pos_of_nonneg h (hv.1 x hx))
    (fun h => add_pos_of_nonneg_of_pos (hw.1 x hx) h)

end XT
end

namespace XT
theorem finish (sound : ∀ e f : ℕ, e < 177 → f < 177 → e ≠ f →
    Disjoint (XT.cell e) (XT.cell f) → ∀ d m : JC.Pt → ℝ, JC.pos d m →
    XT.ok e f d m → d ≠ 0 → XT.small m) :
  (open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let D := Finset.range 171
let tape : ℕ := 28909130065363589940378769380178242605963801500926375613279547741418311631938536238484260256027709690487399551283567147631629599043244397044646018938410129130422655221269790849745482387284177593992302011068400732346266456358572011624251469484379390577978019585792297794639172766306851433070970475199572450327100560581036369836931443663009823367666850489308542227658522616775960384338823771191503617273436925122836687897686165554685600295902662276055705833424102417353514153707000572002419421512369303731723071612667607976469312121512504160129159566222391732301699881804105496446245435927708787532072497141480383066235272006951654883818677244287573591876463442064544908689820725566321042813635790525023862872384984365209477469437552654082761542477326312394415300299280180614928859466523451196042438867661999573601358591046384559313589118685010791612177482690644788289325223573316624396764286956961629049078217186946810653386496001580964013947879229216984358693247100468101063043582858396585539198682652298622385859279541183047032969598932969369527645500652730495078761210960920143389025359258407414598973709643983404715123951543338266742966989763628411500861998516474815607682134607238429772363992932177672668267064324983964187801249230449871069150028
let cell := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 3, (tape / 2^(24*i + 8*j)) % 256 = x+1
let base := (Finset.range 173).image cell
let palette : ℕ := 7922698951187365427906264538397875280285811307519989030984959713236994608607843884172669261073012799720
let group := fun j : ℕ => D.filter fun x => (palette / 2^(2*x)) % 4 = j
let H := base ∪ (Finset.range 4).image group
let collision := fun (R : Finset (Finset ℕ)) (w v : ℕ → ℝ) =>
  good D w ∧ good D v ∧ (∃ x ∈ D, w x ≠ v x) ∧
    (∀ U ∈ R, sq D U w = sq D U v)
H.card = 177 ∧ ∀ E ∈ H, ∀ F ∈ H, E ≠ F →
  let R := (H.erase E).erase F
  (∃ w v, collision R w v) → ∃ w v, collision R w v ∧
    (D.filter fun x => 0 < w x ∨ 0 < v x).card ≤ 4) := by
  refine ⟨JC.family_size.2,?_⟩
  intro E hE F hF hne
  change E ∈ JC.H at hE
  change F ∈ JC.H at hF
  rw [JC.H_image] at hE hF
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hE
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hF
  have hn : e ≠ f := fun h => hne (congrArg JC.row h)
  change (∃ w v, collision ((JC.H.erase (JC.row e)).erase (JC.row f)) w v) → result e f
  rintro ⟨w,v,h⟩
  by_cases hd : Disjoint (XT.cell e) (XT.cell f)
  · exact disjoint_result sound e f he hf hn hd w v h
  exact corner e f (Finset.mem_range.mp he) (Finset.mem_range.mp hf) hn hd
end XT
end

section
namespace XT
open Finset JC
set_option maxRecDepth 6000 in
theorem sound (e f : ℕ) (_he : e < 177) (_hf : f < 177) (hne : e ≠ f)
    (hed : Disjoint (XT.cell e) (XT.cell f)) (d m : Pt → ℝ) (hp : JC.pos d m)
    (ha : XT.ok e f d m) (hd : d ≠ 0) : XT.small m := by
  by_cases hs : XT.split e f d
  · apply split_small hed hp ha _ hs
    obtain ⟨i,hi,j,_,hij,li,lj⟩ := hs
    exact total_disj hp ha li lj hi hij
  obtain ⟨j,hj,h⟩ := reps hs
  change focus d j e f at h
  have chk : cert j := List.all_eq_true.mp checked j (List.mem_range.mpr (mem_range.mp hj))
  rcases choices hne hp ha with ⟨⟨z,hz,hr⟩,ee,ff⟩|⟨⟨z,hz,hr⟩,ee,ff⟩|
      ⟨z,hz,w,hw,hzw,hz0,hw0,hcase⟩|⟨z,hz,w,hw,t,ht,hzw,hwt,hz0,hw0,ht0⟩
  · exact (hd (both_large hj hne h ee ff hz (.inl hr))).elim
  · exact (hd (both_large hj hne h ee ff hz (.inr hr))).elim
  · have h2 := certified2 chk hz hw hzw
    have he := nz_left hj hne h hd h2 hz hw hz0 hw0
    have hf := nz_left hj hne.symm (flip h) hd h2 hz hw hz0 hw0
    rcases hcase with ee|ff|⟨ht,a,ha',b,hb',hab,hla,hlb,haz,haw,hbz,hbw⟩
    · exact (he (exc_large d j ee)).elim
    · exact (hf (exc_large d j ff)).elim
    rcases skip_or hne h ht he hf h2 hz hw hz0 hw0 with hskip|hskip
    · exact skip_small hed hp ha ht h he hf hz hw hab hla hlb ha' hb' haz haw hbz hbw hskip
    exact skip_small hed.symm hp (swap_ok ha) ht (flip h) hf he hz hw hab (swap_live hla)
      (swap_live hlb) ha' hb' haz haw hbz hbw hskip
  exact (triple_false hj hne h hd chk hz hw ht hzw hwt hz0 hw0 ht0).elim
end XT

theorem Conjectures.TriangleLogSaving.Jx13 : (open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let D := Finset.range 171
let tape : ℕ := 28909130065363589940378769380178242605963801500926375613279547741418311631938536238484260256027709690487399551283567147631629599043244397044646018938410129130422655221269790849745482387284177593992302011068400732346266456358572011624251469484379390577978019585792297794639172766306851433070970475199572450327100560581036369836931443663009823367666850489308542227658522616775960384338823771191503617273436925122836687897686165554685600295902662276055705833424102417353514153707000572002419421512369303731723071612667607976469312121512504160129159566222391732301699881804105496446245435927708787532072497141480383066235272006951654883818677244287573591876463442064544908689820725566321042813635790525023862872384984365209477469437552654082761542477326312394415300299280180614928859466523451196042438867661999573601358591046384559313589118685010791612177482690644788289325223573316624396764286956961629049078217186946810653386496001580964013947879229216984358693247100468101063043582858396585539198682652298622385859279541183047032969598932969369527645500652730495078761210960920143389025359258407414598973709643983404715123951543338266742966989763628411500861998516474815607682134607238429772363992932177672668267064324983964187801249230449871069150028
let cell := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 3, (tape / 2^(24*i + 8*j)) % 256 = x+1
let base := (Finset.range 173).image cell
let palette : ℕ := 7922698951187365427906264538397875280285811307519989030984959713236994608607843884172669261073012799720
let group := fun j : ℕ => D.filter fun x => (palette / 2^(2*x)) % 4 = j
let H := base ∪ (Finset.range 4).image group
let collision := fun (R : Finset (Finset ℕ)) (w v : ℕ → ℝ) =>
  good D w ∧ good D v ∧ (∃ x ∈ D, w x ≠ v x) ∧
    (∀ U ∈ R, sq D U w = sq D U v)
H.card = 177 ∧ ∀ E ∈ H, ∀ F ∈ H, E ≠ F →
  let R := (H.erase E).erase F
  (∃ w v, collision R w v) → ∃ w v, collision R w v ∧
    (D.filter fun x => 0 < w x ∨ 0 < v x).card ≤ 4) := by
  exact XT.finish XT.sound
end
