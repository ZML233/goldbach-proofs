import Mathlib
namespace Jnine
open Finset
open scoped Classical
noncomputable section
def good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
def sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
def robust := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
def D := Finset.range 80
def parts := fun (P : Finset (Finset (Finset ℕ))) (B L : Finset (Finset ℕ)) =>
  P.card = 3 ∧ (∀ A ∈ P, A.card = 20 ∧ (∀ U ∈ A, U ⊆ D ∧ U.card = 4) ∧
    (∀ x ∈ D, ∃! U, U ∈ A ∧ x ∈ U)) ∧
  B = P.biUnion id ∧ B.card = 60 ∧
  (∀ U ∈ B, ∀ V ∈ B, U ≠ V → (U ∩ V).card ≤ 1) ∧
  L.card = 120 ∧ (∀ V ∈ L, V.card = 2 ∧ ∃ U ∈ B, V ⊆ U) ∧
  (∀ U ∈ B, ∀ x ∈ U, ∃! V, V ∈ L ∧ V ⊆ U ∧ x ∈ V)
def test3 := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)).card
def test4 := fun (H : Finset (Finset ℕ)) =>
  ∀ W ∈ D.powerset, W.card = 4 → ∀ E ∈ H,
    3 ≤ (W.filter fun x => ∃ U ∈ H.erase E,
      W ∩ U = {x} ∨ W \ U = {x}).card
def criterion (B L : Finset (Finset ℕ)) := ∀ U ∈ B, ∀ d : ℕ → ℝ, (∑ x ∈ D, d x) = 0 →
    (∀ V ∈ L, ¬ V ⊆ U → (∑ x ∈ V, d x) = 0) → ∀ x ∈ D, d x = 0
variable {P : Finset (Finset (Finset ℕ))} {B L H : Finset (Finset ℕ)}
theorem signed (f : ℕ → ℝ) {U : Finset ℕ} (hu : U ⊆ D) :
    (∑ x ∈ D, if x ∈ U then -f x else f x) = (∑ x ∈ D, f x) - 2*∑ x ∈ U, f x := by
  rw [← sum_sdiff hu,← sum_sdiff hu (f := f)]
  have a : (∑ x ∈ D \ U, if x ∈ U then -f x else f x) = ∑ x ∈ D \ U, f x :=
    sum_congr rfl fun x h => ite_eq_right (mem_sdiff.mp h).2
  have b : (∑ x ∈ U, if x ∈ U then -f x else f x) = -∑ x ∈ U, f x := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun x h => ite_eq_left h
  rw [a,b]; ring

theorem cut {U : Finset ℕ} {w v : ℕ → ℝ} (hu : U ⊆ D) (hs : sq D U w = sq D U v) :
    (∑ x ∈ D, (w x - v x)) = 2*(∑ x ∈ U, (w x - v x)) ∨
    (∑ x ∈ D, (w x + v x)) = 2*(∑ x ∈ U, (w x + v x)) := by
  unfold sq at hs
  rw [signed w hu,signed v hu,sq_eq_sq_iff_eq_or_eq_neg] at hs
  simp only [sum_sub_distrib,sum_add_distrib]
  rcases hs with h|h
  · left;linarith
  · right;linarith
theorem jyPerturb {H : Finset (Finset ℕ)} (hr : robust D H)
    (E : Finset ℕ) (he : E ∈ H) (V : Finset ℕ) (_hv : V ∈ H) (vs : V ⊆ D)
    (vc : V.card = 2) (d : ℕ → ℝ) (hd : (∑ x ∈ D, d x) = 0)
    (hz : ∀ U ∈ H.erase E, U ≠ V → (∑ x ∈ U, d x) = 0)
    (hs : ∀ U ∈ H, U ⊆ D) : ∀ x ∈ D, d x = 0 := by
  have dc : D.card = 80 := card_range _
  generalize D = D at *
  let M := (∑ x ∈ D, |d x|) + 1
  have mp : 0 < M := by
    have : 0 ≤ ∑ x ∈ D, |d x| := sum_nonneg fun i _ => abs_nonneg _
    unfold M
    linarith
  let m := fun i => M + (if i ∈ V then 38*M else 0)
  have lt : ∀ i ∈ D, |d i| < m i := by
    intro i hi
    have hi' : |d i| ≤ ∑ x ∈ D, |d x| :=
      single_le_sum (f := fun x => |d x|) (fun _ _ => abs_nonneg _) hi
    have : |d i| < M := by unfold M; linarith
    unfold m
    split <;> linarith
  have filt (U : Finset ℕ) (hu : U ⊆ D) : D.filter (· ∈ U) = U := by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp (fun h => hu h))
  have bal : (∑ i ∈ D, m i) = 2 * ∑ i ∈ V, m i := by
    have a : (∑ i ∈ V, m i) = ∑ _i ∈ V, (M + 38*M) :=
      sum_congr rfl fun i hi => by simp [m, hi]
    rw [a]
    simp only [m, sum_add_distrib, ← sum_filter, filt V vs, sum_const, vc, nsmul_eq_mul]
    simp [dc]
    <;> ring
  have gg (f : ℕ → ℝ) (hf : ∀ i ∈ D, 0 < f i) : good D f := by
    refine ⟨fun i hi => (hf i hi).le, ?_⟩
    rw [filter_true_of_mem hf]
    simp [dc]
  have eq := hr E he (fun i => m i + d i) (fun i => m i - d i)
    (gg _ fun i hi => by linarith [(abs_lt.mp (lt i hi)).1])
    (gg _ fun i hi => sub_pos.mpr (abs_lt.mp (lt i hi)).2)
  have form (U : Finset ℕ) (hu : U ⊆ D) (f : ℕ → ℝ) :
      sq D U f = ((∑ i ∈ D, f i) - 2 * ∑ i ∈ U, f i)^2 := by
    unfold sq
    congr 1
    rw [← filt U hu, sum_filter, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    by_cases h : i ∈ U <;> simp [hi, h] <;> ring
  have same : ∀ U ∈ H.erase E, sq D U (fun i => m i + d i) = sq D U (fun i => m i - d i) := by
    intro U hu
    have sub := hs U (mem_of_mem_erase hu)
    rw [form U sub, form U sub, sum_add_distrib (s := D) (f := m) (g := d), sum_add_distrib (s := U) (f := m) (g := d),
      sum_sub_distrib, sum_sub_distrib, hd]
    by_cases e : U = V
    · subst U
      rw [bal]
      ring
    · rw [hz U hu e]
      ring
  intro i hi
  linarith [eq same i hi]
private lemma partitionTotal (T : Finset ℕ) (C : Finset (Finset ℕ)) (d : ℕ → ℝ)
    (sub : ∀ W ∈ C, W ⊆ T) (uni : ∀ x ∈ T, ∃! W, W ∈ C ∧ x ∈ W) :
    (∑ W ∈ C, ∑ x ∈ W, d x) = ∑ x ∈ T, d x := by
  have e (W) (hw : W ∈ C) : (∑ x ∈ W, d x) = ∑ x ∈ T, if x ∈ W then d x else 0 := by
    rw [← sum_filter,show T.filter (fun x => x ∈ W) = W by
      ext x; simp only [mem_filter];exact ⟨And.right,fun h => ⟨sub W hw h,h⟩⟩]
  rw [sum_congr rfl e,sum_comm]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨W,⟨hw,hxw⟩,un⟩ := uni x hx
  rw [sum_eq_single_of_mem W hw,if_pos hxw]
  exact fun V hv ne => if_neg fun h => ne (un V ⟨hv,h⟩)

theorem forward (hp : parts P B L) (hr : robust D (B ∪ L)) : criterion B L := by
  intro U hu d hd hz
  obtain ⟨_,pa,pb,_,inter,_,pl,pu⟩ := hp
  have bp (W) (hw : W ∈ B) : W ⊆ D ∧ W.card = 4 := by
    rw [pb] at hw
    obtain ⟨A,ha,hw⟩ := mem_biUnion.mp hw
    exact (pa A ha).2.1 W hw
  have bz (W) (hw : W ∈ B) (ne : W ≠ U) : (∑ x ∈ W, d x) = 0 := by
    let C := L.filter (fun V => V ⊆ W)
    have uni (x) (hx : x ∈ W) : ∃! V, V ∈ C ∧ x ∈ V := by
      obtain ⟨V,⟨a,b,c⟩,u⟩ := pu W hw x hx
      exact ⟨V,⟨mem_filter.mpr ⟨a,b⟩,c⟩,fun Y hy =>
        u Y ⟨(mem_filter.mp hy.1).1,(mem_filter.mp hy.1).2,hy.2⟩⟩
    rw [← partitionTotal W C d (fun _ h => (mem_filter.mp h).2) uni]
    refine sum_eq_zero fun V hv => ?_
    obtain ⟨a,b⟩ := mem_filter.mp hv
    refine hz V a fun c => ?_
    have := (card_le_card (show V ⊆ W ∩ U from fun i hi => mem_inter.mpr ⟨b hi,c hi⟩)).trans
      (inter W hw U hu ne)
    rw [(pl V a).1] at this
    omega
  have all (W) (hw : W ∈ B) : (∑ x ∈ W, d x) = 0 := by
    by_cases e : W = U
    · subst W
      have u := hu
      rw [pb] at u
      obtain ⟨A,ha,ua⟩ := mem_biUnion.mp u
      change U ∈ A at ua
      have eq := partitionTotal D A d (fun W hw => ((pa A ha).2.1 W hw).1) (pa A ha).2.2
      rw [hd,sum_eq_single_of_mem U ua] at eq
      · exact eq
      · exact fun V hv ne => bz V (by rw [pb];exact mem_biUnion.mpr ⟨A,ha,hv⟩) ne
    exact bz W hw e
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by rw [(bp U hu).2];decide)
  obtain ⟨E,⟨he,es,_⟩,_⟩ := pu U hu x hx
  have ec := (pl E he).1
  have uc := (bp U hu).2
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (U \ E).card by rw [card_sdiff_of_subset es,uc,ec];decide)
  obtain ⟨V,⟨hv,vs,yv⟩,_⟩ := pu U hu y (mem_sdiff.mp hy).1
  have vc := (pl V hv).1
  have ev : E ≠ V := fun e => (mem_sdiff.mp hy).2 (e.symm ▸ yv)
  have dis : Disjoint E V := by
    apply disjoint_left.mpr
    intro z ze zv
    exact ev ((pu U hu z (es ze)).unique ⟨he,es,ze⟩ ⟨hv,vs,zv⟩)
  have cover : E ∪ V = U := eq_of_subset_of_card_le (union_subset es vs)
    (by rw [card_union_of_disjoint dis,ec,vc,uc])
  apply jyPerturb hr E (mem_union_right _ he) V (mem_union_right _ hv) (vs.trans (bp U hu).1) vc d hd
  · intro W hw ne
    obtain ⟨n,m⟩ := mem_erase.mp hw
    rcases mem_union.mp m with a|a
    · exact all W a
    apply hz W a
    intro s
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < W.card by rw [(pl W a).1];decide)
    have q := pu U hu z (s hz)
    have zz := s hz
    rw [← cover] at zz
    rcases mem_union.mp zz with b|b
    · exact n (q.unique ⟨a,s,hz⟩ ⟨he,es,b⟩)
    exact ne (q.unique ⟨a,s,hz⟩ ⟨hv,vs,b⟩)
  · intro W hw
    rcases mem_union.mp hw with a|a
    · exact (bp W a).1
    obtain ⟨Y,b,c⟩ := (pl W a).2
    exact c.trans (bp Y b).1
lemma bp9 (hp : parts P B L) {U} (hu : U ∈ B) : U ⊆ D ∧ U.card = 4 := by
  rw [hp.2.2.1] at hu
  obtain ⟨A,ha,h⟩ := mem_biUnion.mp hu
  exact (hp.2.1 A ha).2.1 U h

lemma ba9 (hp : parts P B L) {A} (ha : A ∈ P) : A ⊆ B := by
  intro U hu
  rw [hp.2.2.1]
  exact mem_biUnion.mpr ⟨A,ha,hu⟩

lemma blockDisj9 (hp : parts P B L) {A} (ha : A ∈ P) {U V : Finset ℕ}
    (hu : U ∈ A) (hv : V ∈ A) (hne : U ≠ V) : Disjoint U V := by
  refine disjoint_left.mpr fun x hx hy => hne ?_
  exact ((hp.2.1 A ha).2.2 x ((bp9 hp (ba9 hp ha hu)).1 hx)).unique ⟨hu,hx⟩ ⟨hv,hy⟩

lemma parUnique9 (hp : parts P B L) {A C : Finset (Finset ℕ)} (ha : A ∈ P) (hc : C ∈ P)
    {U : Finset ℕ} (hu : U ∈ A) (hv : U ∈ C) : A = C := by
  by_contra h
  have hh : B ⊆ (P.erase A).biUnion id ∪ A.erase U := by
    intro V hV
    rw [hp.2.2.1] at hV
    obtain ⟨F,hf,hv'⟩ := mem_biUnion.mp hV
    by_cases e : V = U
    · subst V
      exact mem_union_left _ (mem_biUnion.mpr ⟨C,mem_erase.mpr ⟨Ne.symm h,hc⟩,hv⟩)
    by_cases g : F = A
    · subst F;exact mem_union_right _ (mem_erase.mpr ⟨e,hv'⟩)
    exact mem_union_left _ (mem_biUnion.mpr ⟨F,mem_erase.mpr ⟨g,hf⟩,hv'⟩)
  have b := (card_le_card hh).trans (card_union_le _ _)
  have a := card_biUnion_le (s := P.erase A) (t := id)
  have e : (∑ F ∈ P.erase A, (id F).card) = 40 := by
    rw [sum_congr (f := fun F : Finset (Finset ℕ) => (id F).card) (show P.erase A = P.erase A from rfl) (g := fun _ => 20) (fun F hF => (hp.2.1 F (mem_erase.mp hF).2).1),
      sum_const,card_erase_of_mem ha,hp.1]
    decide
  rw [e] at a
  rw [hp.2.2.2.1,card_erase_of_mem hu,(hp.2.1 A ha).1] at b
  omega

def pairs9 (L : Finset (Finset ℕ)) (U : Finset ℕ) := L.filter fun V => V ⊆ U

lemma subparts9 (hp : parts P B L) {U} (hu : U ∈ B) :
    ∀ x ∈ U, ∃! V, V ∈ pairs9 L U ∧ x ∈ V := by
  intro x hx
  obtain ⟨V,⟨a,b,c⟩,u⟩ := hp.2.2.2.2.2.2.2 U hu x hx
  exact ⟨V,⟨mem_filter.mpr ⟨a,b⟩,c⟩,fun Y hy =>
    u Y ⟨(mem_filter.mp hy.1).1,(mem_filter.mp hy.1).2,hy.2⟩⟩

lemma pc9 (hp : parts P B L) {U} (hu : U ∈ B) : (pairs9 L U).card = 2 := by
  have e := partitionTotal U (pairs9 L U) (fun _ => 1) (fun _ h => (mem_filter.mp h).2) (subparts9 hp hu)
  simp only [sum_const,nsmul_eq_mul,mul_one,(bp9 hp hu).2] at e
  rw [sum_congr rfl (g := fun _ => (2:ℝ)) (fun V h =>
      by rw [(hp.2.2.2.2.2.2.1 V (mem_filter.mp h).1).1];norm_num),sum_const,nsmul_eq_mul] at e
  norm_num at e
  exact_mod_cast (show ((pairs9 L U).card:ℝ) = 2 by linarith)
lemma pairUnique9 (hp : parts P B L) {U V E : Finset ℕ} (hu : U ∈ B) (hv : V ∈ B)
    (he : E ∈ L) (eu : E ⊆ U) (ev : E ⊆ V) : U = V := by
  by_contra h
  have q := (card_le_card (show E ⊆ U ∩ V from fun x hx => mem_inter.mpr ⟨eu hx,ev hx⟩)).trans
    (hp.2.2.2.2.1 U hu V hv h)
  rw [(hp.2.2.2.2.2.2.1 E he).1] at q
  omega

lemma pairDisj9 (hp : parts P B L) {A} (ha : A ∈ P) {U Q V W : Finset ℕ}
    (hu : U ∈ A) (hq : Q ∈ A) (hv : V ∈ L) (hw : W ∈ L) (vu : V ⊆ U) (wq : W ⊆ Q)
    (hne : V ≠ W) : Disjoint V W := by
  by_cases k : U = Q
  · subst Q
    refine disjoint_left.mpr fun x hx hy => hne ?_
    exact (hp.2.2.2.2.2.2.2 U (ba9 hp ha hu) x (vu hx)).unique ⟨hv,vu,hx⟩ ⟨hw,wq,hy⟩
  exact (blockDisj9 hp ha hu hq k).mono vu wq

lemma active9 (hp : parts P B L) (d : ℕ → ℝ) (ht : (∑ x ∈ D, d x) = 0)
    (E : Finset ℕ)
    (dis : ∀ V ∈ L, V ≠ E → (∑ x ∈ V, d x) ≠ 0 →
      ∀ W ∈ L, W ≠ E → Disjoint V W → (∑ x ∈ W, d x) = 0)
    {A} (ha : A ∈ P) {Q V : Finset ℕ} (hq : Q ∈ A) (hv : V ∈ L) (vq : V ⊆ Q)
    (ve : V ≠ E) (hn : (∑ x ∈ V, d x) ≠ 0) :
    E ∈ L ∧ ∃ U ∈ A, E ⊆ U := by
  by_contra h
  have only (U) (hu : U ∈ A) (W) (hw : W ∈ pairs9 L U) (ne : W ≠ V) :
      (∑ x ∈ W, d x) = 0 := by
    obtain ⟨hl,hs⟩ := mem_filter.mp hw
    apply dis V hv ve hn W hl (fun e => h ⟨e ▸ hl,U,hu,e ▸ hs⟩)
    exact pairDisj9 hp ha hq hu hv hl vq hs ne.symm
  have flat (U) (hu : U ∈ A) := partitionTotal U (pairs9 L U) d (fun _ h => (mem_filter.mp h).2)
    (subparts9 hp (ba9 hp ha hu))
  have k := partitionTotal D A d (fun U hu => (bp9 hp (ba9 hp ha hu)).1) (hp.2.1 A ha).2.2
  rw [ht,sum_eq_single_of_mem Q hq] at k
  · rw [← flat Q hq,sum_eq_single_of_mem V (show V ∈ pairs9 L Q from mem_filter.mpr ⟨hv,vq⟩) (only Q hq)] at k
    exact hn k
  · intro U hu ne
    rw [← flat U hu]
    refine sum_eq_zero fun W hw => only U hu W hw ?_
    rintro rfl
    exact ne (pairUnique9 hp (ba9 hp ha hu) (ba9 hp ha hq) hv (mem_filter.mp hw).2 vq)
set_option maxRecDepth 4000 in
theorem small (h3 : test3 D H) (h4 : test4 H) (E : Finset ℕ) (he : E ∈ H) (sub : ∀ U ∈ H, U ⊆ D)
    (w v : ℕ → ℝ) (hw : good D w) (hv : good D v)
    (hs : ∀ U ∈ H.erase E, sq D U w = sq D U v)
    (ht : (∑ x ∈ D, (w x - v x)) = 0)
    (hc : (D.filter fun x => 0 < w x + v x).card ≤ 4) : ∀ i ∈ D, w i = v i := by
  classical
  let d := fun i => w i - v i
  let m := fun i => w i + v i
  change (∑ i ∈ D, d i) = 0 at ht
  have nn (i) (hi : i ∈ D) : 0 ≤ m i := add_nonneg (hw.1 i hi) (hv.1 i hi)
  obtain ⟨W,hW,wd,wc⟩ := exists_subsuperset_card_eq (filter_subset _ D) hc (by simp [D])
  have outside (i) (hi : i ∈ D) (h : i ∉ W) : d i = 0 ∧ m i = 0 := by
    have h' : ¬ 0 < w i + v i := fun a => h (hW (mem_filter.mpr ⟨hi,a⟩))
    dsimp [m,d]
    constructor <;> linarith [hw.1 i hi,hv.1 i hi]
  let A := W.filter fun x => ∃ U ∈ H.erase E, W ∩ U = {x} ∨ W \ U = {x}
  have ac : 3 ≤ A.card := h4 W (mem_powerset.mpr wd) wc E he
  have aw : A ⊆ W := filter_subset _ _
  have few : (W \ A).card ≤ 1 := by rw [card_sdiff_of_subset aw];omega
  have sides (U) (hu : U ∈ H.erase E) :
      ∀ R : Finset ℕ, R = U ∨ R = D \ U →
      R ⊆ D ∧ ((∑ i ∈ R, d i) = 0 ∨ (∑ i ∈ D, m i) = 2 * ∑ i ∈ R, m i) := by
    have ud := sub U (mem_erase.mp hu).2
    have hc' : (∑ i ∈ D, d i) = 2 * (∑ i ∈ U, d i) ∨ (∑ i ∈ D, m i) = 2 * ∑ i ∈ U, m i :=
      cut ud (hs U hu)
    intro R hr
    rcases hr with rfl|rfl
    · refine ⟨ud,?_⟩
      rcases hc' with h|h
      · left;linarith
      · exact Or.inr h
    · refine ⟨sdiff_subset,?_⟩
      rcases hc' with h|h
      · left;linarith [sum_sdiff (f := d) ud]
      · right;linarith [sum_sdiff (f := m) ud]
  have heavy (x) (hx : x ∈ A) (hd : d x ≠ 0) : (∑ i ∈ D, m i) = 2*m x := by
    obtain ⟨_,U,hu,t⟩ := mem_filter.mp hx
    have ex : ∃ R, (R = U ∨ R = D \ U) ∧ W ∩ R = {x} := by
      rcases t with t|t
      · exact ⟨U,Or.inl rfl,t⟩
      · refine ⟨D \ U,Or.inr rfl,?_⟩
        rw [← t]
        ext i
        simp only [mem_inter,mem_sdiff]
        exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,wd h.1,h.2⟩⟩
    obtain ⟨R,hr,eq⟩ := ex
    obtain ⟨rd,alt⟩ := sides U hu R hr
    have sumR (f : ℕ → ℝ) (z : ∀ i ∈ D, i ∉ W → f i = 0) : ∑ i ∈ R, f i = f x := by
      rw [← sum_subset (inter_subset_right (s₁ := W)) (fun i hi h => z i (rd hi) (fun a => h (mem_inter.mpr ⟨a,hi⟩))),eq,sum_singleton]
    rw [sumR d (fun i h a => (outside i h a).1),sumR m (fun i h a => (outside i h a).2)] at alt
    exact alt.resolve_left hd
  have diff (x) (hx : x ∈ D) (hd : d x ≠ 0) : ∃ y ∈ D, y ≠ x ∧ d y ≠ 0 := by
    by_contra h
    apply hd
    rw [← ht]
    symm
    apply sum_eq_single x
    · intro y hy hyx
      by_contra hh
      exact h ⟨y,hy,hyx,hh⟩
    · exact fun e => (e hx).elim
  have memW (x) (hx : x ∈ D) (hd : d x ≠ 0) : x ∈ W := by
    by_contra h
    exact hd (outside _ hx h).1
  have third (x y : ℕ) : ∃ z ∈ D, z ≠ x ∧ z ≠ y ∧ 0 < m z := by
    by_contra h
    have ss : (D.filter fun i => 0 < w i) ⊆ ({x,y} : Finset ℕ) := by
      intro i hi
      obtain ⟨a,b⟩ := mem_filter.mp hi
      by_contra k
      apply h
      exact ⟨i,a,fun e => k (by simp [e]),fun e => k (by simp [e]),add_pos_of_pos_of_nonneg b (hv.1 i a)⟩
    have cc := (hw.2.trans (card_le_card ss)).trans (card_insert_le _ _)
    simp at cc
  have strict (x : ℕ) (hx : x ∈ D) (y : ℕ) (hy : y ∈ D) (hne : y ≠ x) : m x + m y < ∑ i ∈ D, m i := by
    obtain ⟨z,hz,zx,zy,pos⟩ := third x y
    have ss : ({z,y,x} : Finset ℕ) ⊆ D := insert_subset_iff.mpr ⟨hz,insert_subset_iff.mpr ⟨hy,singleton_subset_iff.mpr hx⟩⟩
    have c := sum_le_sum_of_subset_of_nonneg (f := m) ss (fun i hi _ => nn i hi)
    simp [zx,zy,hne] at c
    linarith
  have zeroA (x) (ha : x ∈ A) : d x = 0 := by
    by_contra dx
    have hx := wd (aw ha)
    have mx := heavy x ha dx
    obtain ⟨y,hy,yx,dy⟩ := diff x hx dx
    have exc (i : ℕ) (hi : i ∈ D) (ix : i ≠ x) (di : d i ≠ 0) : i ∈ W \ A := by
      refine mem_sdiff.mpr ⟨memW i hi di,fun ia => ?_⟩
      linarith only [mx,heavy i ia di,strict x hx i hi ix]
    obtain ⟨z,hz,zx,zy,pos⟩ := third x y
    obtain ⟨U,hU,V,hV,uv⟩ := one_lt_card.mp (h3 y hy x hx z hz yx zy.symm zx.symm)
    have ex : ∃ R ∈ H.erase E, (y ∈ R ↔ x ∉ R) ∧ (y ∈ R ↔ z ∉ R) := by
      by_cases a : U = E
      · exact ⟨V,mem_erase.mpr ⟨a ▸ uv.symm,(mem_filter.mp hV).1⟩,(mem_filter.mp hV).2⟩
      · exact ⟨U,mem_erase.mpr ⟨a,(mem_filter.mp hU).1⟩,(mem_filter.mp hU).2⟩
    obtain ⟨R,hr,r1,r2⟩ := ex
    have side : ∃ S, (S = R ∨ S = D \ R) ∧ x ∈ S ∧ z ∈ S ∧ y ∉ S := by
      by_cases a : y ∈ R
      · exact ⟨D \ R,Or.inr rfl,mem_sdiff.mpr ⟨hx,r1.mp a⟩,mem_sdiff.mpr ⟨hz,r2.mp a⟩,fun k => (mem_sdiff.mp k).2 a⟩
      · exact ⟨R,Or.inl rfl,not_not.mp (a ∘ r1.mpr),not_not.mp (a ∘ r2.mpr),a⟩
    obtain ⟨S,sr,sx,sz,sy⟩ := side
    obtain ⟨sd,alt⟩ := sides R hr S sr
    rcases alt with h|h
    · apply dx
      rw [← h]
      symm
      apply sum_eq_single x
      · intro i hi ix
        by_contra di
        have eq := card_le_one.mp few i (exc i (sd hi) ix di) y (exc y hy yx dy)
        exact sy (eq ▸ hi)
      · exact fun e => (e sx).elim
    · have ss : ({z,x} : Finset ℕ) ⊆ S := insert_subset_iff.mpr ⟨sz,singleton_subset_iff.mpr sx⟩
      have c := sum_le_sum_of_subset_of_nonneg (f := m) ss (fun i hi _ => nn i (sd hi))
      simp [zx] at c
      linarith
  intro i hi
  apply sub_eq_zero.mp
  change d i = 0
  by_contra di
  obtain ⟨y,hy,yi,dy⟩ := diff i hi di
  exact yi (card_le_one.mp few y (mem_sdiff.mpr ⟨memW y hy dy,fun e => dy (zeroA y e)⟩)
    i (mem_sdiff.mpr ⟨memW i hi di,fun e => di (zeroA i e)⟩))
set_option maxRecDepth 4000 in
theorem total (hp : parts P B L) (E : Finset ℕ) (he : E ∈ B ∪ L)
    (w v : ℕ → ℝ) (hw : good D w) (hv : good D v)
    (hs : ∀ U ∈ (B ∪ L).erase E, sq D U w = sq D U v) :
    (∑ x ∈ D, (w x - v x)) = 0 := by
  classical
  let m := fun i => w i + v i
  let d := fun i => w i - v i
  have nn (i) (hi : i ∈ D) : 0 ≤ m i := add_nonneg (hw.1 i hi) (hv.1 i hi)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (D.filter fun x => 0 < w x).card by exact lt_of_lt_of_le (by decide) hw.2)
  obtain ⟨hi,pi⟩ := mem_filter.mp hi
  have pos : 0 < ∑ x ∈ D, m x := by
    refine lt_of_lt_of_le (show 0 < m i from add_pos_of_pos_of_nonneg pi (hv.1 i hi)) ?_
    exact single_le_sum nn hi
  have ep : E.Nonempty := by
    apply card_pos.mp
    rcases mem_union.mp he with e|e
    · rw [(bp9 hp e).2];decide
    · rw [(hp.2.2.2.2.2.2.1 E e).1];decide
  obtain ⟨x,hx⟩ := ep
  have xd : x ∈ D := by
    rcases mem_union.mp he with e|e
    · exact (bp9 hp e).1 hx
    · obtain ⟨U,hu,eu⟩ := (hp.2.2.2.2.2.2.1 E e).2
      exact (bp9 hp hu).1 (eu hx)
  obtain ⟨A,ha⟩ := card_pos.mp (show 0 < P.card by rw [hp.1];decide)
  obtain ⟨R,⟨hr,xr⟩,_⟩ := (hp.2.1 A ha).2.2 x xd
  change (∑ i ∈ D, d i) = 0
  by_contra contra
  have big (U) (hu : U ∈ A.erase R) : (∑ i ∈ D, m i) ≤ 2 * ∑ i ∈ U, m i := by
    obtain ⟨ur,ua⟩ := mem_erase.mp hu
    have ub := ba9 hp ha ua
    have ud := (bp9 hp ub).1
    have xu : x ∉ U := fun a => disjoint_left.mp (blockDisj9 hp ha ua hr ur) a xr
    by_contra! hh
    have eq (V) (vh : V ∈ B ∪ L) (vu : V ⊆ U) :
        (∑ i ∈ V, d i) = ∑ i ∈ U, d i := by
      have both (W) (wh : W ∈ B ∪ L) (wu : W ⊆ U) : (∑ i ∈ D, d i) = 2 * ∑ i ∈ W, d i := by
        have ne : W ≠ E := fun e => xu (wu (e.symm ▸ hx))
        apply (cut (Subset.trans wu ud) (hs W (mem_erase.mpr ⟨ne,wh⟩))).resolve_right
        change (∑ i ∈ D, m i) ≠ 2 * ∑ i ∈ W, m i
        have a := sum_le_sum_of_subset_of_nonneg (f := m) wu (fun i h _ => nn i (ud h))
        linarith only [hh,a]
      linarith only [both U (mem_union_left _ ub) (Subset.refl U),both V vh vu]
    have a := partitionTotal U (pairs9 L U) d (fun _ h => (mem_filter.mp h).2) (subparts9 hp ub)
    rw [sum_congr rfl (g := fun _ => ∑ i ∈ U, d i) (fun V (h : V ∈ pairs9 L U) =>
      eq V (mem_union_right _ (mem_filter.mp h).1) (mem_filter.mp h).2),sum_const,pc9 hp ub,two_nsmul] at a
    have ne : U ≠ E := fun e => xu (e.symm ▸ hx)
    have b := cut ud (hs U (mem_erase.mpr ⟨ne,mem_union_left _ ub⟩))
    change (∑ i ∈ D, d i) = 2 * (∑ i ∈ U, d i) ∨ (∑ i ∈ D, m i) = 2 * ∑ i ∈ U, m i at b
    rcases b with b|b
    · apply contra;linarith only [a,b]
    · exact hh.ne' b
  have bound := sum_le_sum big
  rw [sum_const,card_erase_of_mem hr,(hp.2.1 A ha).1,nsmul_eq_mul] at bound
  simp only [two_mul] at bound
  rw [sum_add_distrib (s := A.erase R) (f := fun U => ∑ i ∈ U, m i) (g := fun U => ∑ i ∈ U, m i)] at bound
  have rest := sum_erase_add A (fun U => ∑ i ∈ U, m i) hr
  rw [partitionTotal D A m (fun U h => (bp9 hp (ba9 hp ha h)).1) (hp.2.1 A ha).2.2] at rest
  have rn : 0 ≤ ∑ i ∈ R, m i := sum_nonneg fun i h => nn i ((bp9 hp (ba9 hp ha hr)).1 h)
  rw [show (((20-1 : ℕ) : ℝ)) = 19 by norm_num] at bound
  linarith only [bound,rest,rn,pos]
set_option maxHeartbeats 1400000 in
theorem partners (hp : parts P B L) (A : Finset (Finset ℕ)) (ha : A ∈ P)
    (U : Finset ℕ) (hu : U ∈ A) (x : ℕ) (hx : x ∈ U) :
    ∃ y z : ℕ, y ≠ z ∧ y ∈ D ∧ z ∈ D ∧ y ∉ U ∧ z ∉ U ∧ {x,y} ∈ L ∧ {x,z} ∈ L ∧
      ∀ T ∈ B ∪ L, x ∈ T → (∃ W ∈ A, x ∈ W ∧ T ⊆ W) ∨ y ∈ T ∨ z ∈ T := by
  obtain ⟨pc,pa,pb,bc,inter,_,pl,pu⟩ := hp
  have pp : (P.erase A).card = 2 := by rw [card_erase_of_mem ha,pc]
  obtain ⟨C,F,_,pe⟩ := card_eq_two.mp pp
  have cp := (mem_erase.mp (show C ∈ P.erase A by rw [pe];simp)).2
  have fp := (mem_erase.mp (show F ∈ P.erase A by rw [pe];simp)).2
  have bp : B = A ∪ (C ∪ F) := by
    rw [pb,← insert_erase ha,pe]
    simp
  have ac := (pa A ha).1
  have cc := (pa C cp).1
  have fc := (pa F fp).1
  rw [bp] at bc
  have le := card_union_le C F
  have le' := card_union_le A (C ∪ F)
  have cf := card_union_eq_card_add_card.mp (show (C ∪ F).card = C.card + F.card by omega)
  have af := card_union_eq_card_add_card.mp (show (A ∪ (C ∪ F)).card = A.card + (C ∪ F).card by omega)
  have xd := ((pa A ha).2.1 U hu).1 hx
  obtain ⟨Y,⟨yc,xy⟩,yu⟩ := (pa C cp).2.2 x xd
  obtain ⟨Z,⟨zf,xz⟩,zu⟩ := (pa F fp).2.2 x xd
  have ub : U ∈ B := by rw [bp];simp [hu]
  have yb : Y ∈ B := by rw [bp];simp [yc]
  have zb : Z ∈ B := by rw [bp];simp [zf]
  have uy : U ≠ Y := fun e => disjoint_left.mp af hu (mem_union_left _ (e.symm ▸ yc))
  have uz : U ≠ Z := fun e => disjoint_left.mp af hu (mem_union_right _ (e.symm ▸ zf))
  have yz : Y ≠ Z := fun e => disjoint_left.mp cf yc (e.symm ▸ zf)
  have pick (T : Finset ℕ) (ht : T ∈ B) (xt : x ∈ T) :
      ∃ y, x ≠ y ∧ y ∈ T ∧ ({x,y} : Finset ℕ) ∈ L := by
    obtain ⟨V,⟨vl,vt,xv⟩,_⟩ := pu T ht x xt
    have two := (pl V vl).1
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (V.erase x).card by rw [card_erase_of_mem xv,two];decide)
    obtain ⟨ne,yv⟩ := mem_erase.mp hy
    refine ⟨y,ne.symm,vt yv,?_⟩
    have eq : ({x,y} : Finset ℕ) = V := eq_of_subset_of_card_le
      (by simp [insert_subset_iff,xv,yv]) (by simp [two,ne.symm])
    rwa [eq]
  obtain ⟨y,ny,yy,yl⟩ := pick Y yb xy
  obtain ⟨z,nz,zz,zl⟩ := pick Z zb xz
  have avoid (W T : Finset ℕ) (hw : W ∈ B) (ht : T ∈ B) (ne : W ≠ T)
      (wx : x ∈ W) (tx : x ∈ T) (a : ℕ) (na : x ≠ a) (at' : a ∈ T) : a ∉ W := by
    intro aw
    have sub : ({x,a} : Finset ℕ) ⊆ W ∩ T := by simp [insert_subset_iff,wx,tx,at',aw]
    have q := (card_le_card sub).trans (inter W hw T ht ne)
    simp [na] at q
  refine ⟨y,z,fun e => avoid Y Z yb zb yz xy xz z nz zz (e ▸ yy),
    ((pa C cp).2.1 Y yc).1 yy,((pa F fp).2.1 Z zf).1 zz,
    avoid U Y ub yb uy hx xy y ny yy,avoid U Z ub zb uz hx xz z nz zz,yl,zl,?_⟩
  intro T ht xt
  have common (W : Finset ℕ) (hw : W ∈ B) (xw : x ∈ W) (tw : T ⊆ W)
      (e : T = W ∨ T ∈ L) : (∃ W ∈ A, x ∈ W ∧ T ⊆ W) ∨ y ∈ T ∨ z ∈ T := by
    have inc (a : ℕ) (aw : a ∈ W) (al : ({x,a} : Finset ℕ) ∈ L) : a ∈ T := by
      rcases e with rfl|l
      · exact aw
      have eq := (pu W hw x xw).unique (show T ∈ L ∧ T ⊆ W ∧ x ∈ T from ⟨l,tw,xt⟩)
        (show ({x,a} : Finset ℕ) ∈ L ∧ ({x,a} : Finset ℕ) ⊆ W ∧ x ∈ ({x,a} : Finset ℕ) from
          ⟨al,by simp [insert_subset_iff,xw,aw],by simp⟩)
      rw [eq];simp
    rw [bp] at hw
    rcases mem_union.mp hw with w|w
    · exact Or.inl ⟨W,w,xw,tw⟩
    rcases mem_union.mp w with w|w
    · exact Or.inr (Or.inl (inc y ((yu W ⟨w,xw⟩).symm ▸ yy) yl))
    exact Or.inr (Or.inr (inc z ((zu W ⟨w,xw⟩).symm ▸ zz) zl))
  rcases mem_union.mp ht with b|b
  · exact common T b xt (Subset.refl T) (Or.inl rfl)
  obtain ⟨W,hw,tw⟩ := (pl T b).2
  exact common W hw (tw xt) tw (Or.inr b)
set_option maxHeartbeats 2000000 in
theorem rectangle (hp : parts P B L) (h4 : test4 (B ∪ L)) (A : Finset (Finset ℕ)) (ha : A ∈ P)
    (U Q E V : Finset ℕ) (hu : U ∈ A) (hq : Q ∈ A) (hneq : U ≠ Q)
    (he : E ∈ L) (hv : V ∈ L) (eu : E ⊆ U) (vq : V ⊆ Q)
    (d : ℕ → ℝ) (hd : ∀ x ∈ D, x ∉ U → x ∉ V → d x = 0)
    (hn : (∑ x ∈ V, d x) ≠ 0)
    (hz : ∀ W ∈ L, W ≠ E → W ≠ V → (∑ x ∈ W, d x) = 0) : False := by
  have pa := hp.2.1 A ha
  have us := (pa.2.1 U hu).1
  have qs := (pa.2.1 Q hq).1
  have dis : ∀ {i}, i ∈ U → i ∈ Q → False :=
    fun {i} a b => hneq ((pa.2.2 i (us a)).unique ⟨hu,a⟩ ⟨hq,b⟩)
  have vc := (hp.2.2.2.2.2.2.1 V hv).1
  have pair : ∀ a b, a ∈ D → b ∈ D → a ∉ U → b ∉ Q →
      {a,b} ∈ L → d a + d b = 0 := by
    intro a b _ _ na nb h
    have ne : a ≠ b := fun e => by
      have := (hp.2.2.2.2.2.2.1 _ h).1
      simp [e] at this
    have t := hz _ h (fun e => na (eu (e ▸ (show a ∈ ({a,b} : Finset ℕ) by simp))))
      (fun e => nb (vq (e ▸ (show b ∈ ({a,b} : Finset ℕ) by simp))))
    simpa [ne] using t
  obtain ⟨x,hx,dx⟩ : ∃ x ∈ V, d x ≠ 0 := by
    by_contra! h
    exact hn (sum_eq_zero h)
  have nx : x ∉ U := fun h => dis h (vq hx)
  obtain ⟨y,z,ne,yd,zd,ny,nz,hy,hz',_⟩ := partners hp A ha Q hq x (vq hx)
  have aux : ∀ b ∈ D, b ∉ Q → ({x,b} : Finset ℕ) ∈ L → b ∈ U ∧ d b ≠ 0 := by
    intro b bd bn bh
    have p := pair x b (qs (vq hx)) bd nx bn bh
    have dn : d b ≠ 0 := fun e => dx (by linarith)
    exact ⟨by by_contra h; exact dn (hd b bd h (fun g => bn (vq g))), dn⟩
  obtain ⟨yu,dy⟩ := aux y yd ny hy
  obtain ⟨zu,dz⟩ := aux z zd nz hz'
  have all : ∀ b ∈ U, d b ≠ 0 → ∀ i ∈ V, ({i,b} : Finset ℕ) ∈ L := by
    intro b bu db
    obtain ⟨p,q,pq,pd,qd,np,nq,hp',hq',_⟩ := partners hp A ha U hu b bu
    have step : ∀ a ∈ D, a ∉ U → ({b,a} : Finset ℕ) ∈ L → a ∈ V := by
      intro a ad an ah
      have eq := pair a b ad (us bu) an (fun g => dis bu g) (by rwa [pair_comm])
      by_contra av
      have := hd a ad an av
      exact db (by linarith)
    have e : ({p,q} : Finset ℕ) = V := eq_of_subset_of_card_le
      (by intro i hi; simp at hi; rcases hi with rfl|rfl; exact step _ pd np hp'; exact step _ qd nq hq') (by simp [vc,pq])
    rw [← e]
    intro i hi
    rw [pair_comm]
    simp at hi
    rcases hi with rfl|rfl <;> assumption
  have meet : ∀ i ∈ V, ∀ T ∈ B ∪ L, i ∈ T → T ⊆ Q ∨ y ∈ T ∨ z ∈ T := by
    intro i iv
    obtain ⟨a,b,ab,_,_,an,bn,_,_,ht⟩ := partners hp A ha Q hq i (vq iv)
    have h : ∀ T ∈ B ∪ L, i ∈ T → T ⊆ Q ∨ a ∈ T ∨ b ∈ T := by
      intro T t it
      rcases ht T t it with ⟨W,wa,iw,tw⟩|g
      · rw [(pa.2.2 i (qs (vq iv))).unique ⟨hq,vq iv⟩ ⟨wa,iw⟩] <;> exact Or.inl tw
      · exact Or.inr g
    have get : ∀ c ∈ U, d c ≠ 0 → c = a ∨ c = b := by
      intro c cu dc
      have ic : i ≠ c := fun e => dis (e.symm ▸ cu) (vq iv)
      rcases h {i,c} (mem_union_right _ (all c cu dc i iv)) (by simp) with w|w|w
      · exact (dis cu (w (by simp))).elim
      · simp at w
        rcases w with rfl|rfl
        · exact False.elim (an (vq iv))
        · exact Or.inl rfl
      · simp at w
        grind
    have gy := get y yu dy
    have gz := get z zu dz
    intro T t it
    specialize h T t it
    grind
  let W := insert y (insert z V)
  have yn : y ∉ V := fun h => ny (vq h)
  have zn : z ∉ V := fun h => nz (vq h)
  have ws : W ⊆ D := by
    intro i hi
    simp [W] at hi
    rcases hi with rfl|rfl|g
    · exact yd
    · exact zd
    · exact qs (vq g)
  have wc : W.card = 4 := by simp [W,ne,yn,zn,vc]
  have h := h4 W (mem_powerset.mpr ws) wc V (mem_union_right _ hv)
  have ub : U ∈ B := hp.2.2.1.symm ▸ mem_biUnion.mpr ⟨A,ha,hu⟩
  have qb : Q ∈ B := hp.2.2.1.symm ▸ mem_biUnion.mpr ⟨A,ha,hq⟩
  have lim : ∀ i ∈ V, ∀ T ∈ (B ∪ L).erase V, ¬ (W ∩ T = {i} ∨ W \ T = {i}) := by
    intro i iv T tt t
    obtain ⟨tv,tm⟩ := mem_erase.mp tt
    have iw : i ∈ W := by simp [W,iv]
    have yi : y ≠ i := fun e => ny (e.symm ▸ vq iv)
    have zi : z ≠ i := fun e => nz (e.symm ▸ vq iv)
    rcases t with t|t
    · have it := (mem_inter.mp (t.symm ▸ (mem_singleton_self i) : i ∈ W ∩ T)).2
      have nt : ∀ j ∈ W, j ∈ T → j = i := fun j jw jt =>
        mem_singleton.mp (t ▸ (mem_inter.mpr ⟨jw,jt⟩ : j ∈ W ∩ T))
      rcases meet i iv T tm it with sub|g|g
      · rcases mem_union.mp tm with tb|tl
        · have eq : T = Q := eq_of_subset_of_card_le sub (by
            have b := hp.2.2.1 ▸ tb
            obtain ⟨a,ap,ta⟩ := mem_biUnion.mp b
            rw [(pa.2.1 Q hq).2,((hp.2.1 a ap).2.1 T ta).2])
          have sv : V ⊆ {i} := fun j jv => mem_singleton.mpr
            (nt j (by simp [W,jv]) (eq.symm ▸ vq jv))
          have := card_le_card sv
          simp [vc] at this
        · exact tv ((hp.2.2.2.2.2.2.2 Q qb i (vq iv)).unique ⟨tl,sub,it⟩ ⟨hv,vq,iv⟩)
      · exact yi (nt y (by simp [W]) g)
      · exact zi (nt z (by simp [W]) g)
    · have inc : ∀ j ∈ W, j ≠ i → j ∈ T := by
        intro j jw ji
        by_contra jt
        exact ji (mem_singleton.mp (t ▸ (mem_sdiff.mpr ⟨jw,jt⟩ : j ∈ W \ T)))
      have yt := inc y (by simp [W]) yi
      have zt := inc z (by simp [W]) zi
      obtain ⟨R,rB,tr⟩ : ∃ R ∈ B, T ⊆ R := by
        rcases mem_union.mp tm with tb|tl
        · exact ⟨T,tb,Subset.rfl⟩
        · exact (hp.2.2.2.2.2.2.1 T tl).2
      have ru : R = U := by
        by_contra e
        have c := hp.2.2.2.2.1 R rB U ub e
        have s : ({y,z} : Finset ℕ) ⊆ R ∩ U := by
          intro j hj
          simp at hj
          rcases hj with rfl|rfl
          · exact mem_inter.mpr ⟨tr yt,yu⟩
          · exact mem_inter.mpr ⟨tr zt,zu⟩
        have := (card_le_card s).trans c
        simp [ne] at this
      have sv : V ⊆ {i} := by
        intro j jv
        apply mem_singleton.mpr
        by_contra ji
        exact dis (ru ▸ tr (inc j (by simp [W,jv]) ji)) (vq jv)
      have := card_le_card sv
      simp [vc] at this
  have hi : (W.filter fun i => ∃ T ∈ (B ∪ L).erase V,
      W ∩ T = {i} ∨ W \ T = {i}) ⊆ ({y,z} : Finset ℕ) := by
    intro i hi
    obtain ⟨iw,T,tt,t⟩ := mem_filter.mp hi
    simp [W] at iw
    simp
    exact iw.elim Or.inl fun g => g.elim Or.inr fun j => (lim i j T tt t).elim
  have := h.trans (card_le_card hi)
  simp [ne] at this
set_option maxHeartbeats 1300000 in
theorem backward (hp : parts P B L) (h3 : test3 D (B ∪ L)) (h4 : test4 (B ∪ L))
    (hc : criterion B L) : robust D (B ∪ L) := by
  intro E he w v hw hv hs
  let d := fun x => w x - v x
  let m := fun x => w x + v x
  have ht : (∑ x ∈ D, d x) = 0 := total hp E he w v hw hv hs
  have pl := hp.2.2.2.2.2.2.1
  have sub (U) (hu : U ∈ B ∪ L) : U ⊆ D := by
    rcases mem_union.mp hu with h|h
    · exact (bp9 hp h).1
    · obtain ⟨Q,hq,s⟩ := (pl U h).2
      exact s.trans (bp9 hp hq).1
  have nn (x) (hx : x ∈ D) : 0 ≤ m x := add_nonneg (hw.1 x hx) (hv.1 x hx)
  have bal (U) (hu : U ∈ B ∪ L) (ne : U ≠ E) (h : (∑ x ∈ U, d x) ≠ 0) :
      (∑ x ∈ D, m x) = 2 * ∑ x ∈ U, m x := by
    refine (cut (sub U hu) (hs U (mem_erase.mpr ⟨ne,hu⟩))).resolve_left ?_
    change ¬ (∑ x ∈ D, d x) = 2 * ∑ x ∈ U, d x
    rw [ht];exact Ne.symm (mul_ne_zero (by norm_num) h)
  have cover (U V : Finset ℕ) (hu : U ∈ B ∪ L) (hv : V ∈ B ∪ L) (dj : Disjoint U V)
      (a : (∑ x ∈ D, m x) = 2 * ∑ x ∈ U, m x)
      (b : (∑ x ∈ D, m x) = 2 * ∑ x ∈ V, m x) :
      ∀ x ∈ D, x ∉ U → x ∉ V → m x = 0 := by
    intro x hx xu xv
    have t : insert x (U ∪ V) ⊆ D := insert_subset_iff.mpr ⟨hx,union_subset (sub U hu) (sub V hv)⟩
    have r := sum_le_sum_of_subset_of_nonneg (f := m) t (fun i hi _ => nn i hi)
    rw [sum_insert (by simp [xu,xv]),sum_union dj] at r
    linarith [nn x hx]
  by_cases short : (D.filter fun x => 0 < m x).card ≤ 4
  · exact small h3 h4 E he sub w v hw hv hs ht short
  have dis : ∀ V ∈ L, V ≠ E → (∑ x ∈ V, d x) ≠ 0 →
      ∀ W ∈ L, W ≠ E → Disjoint V W → (∑ x ∈ W, d x) = 0 := by
    intro V hv ve hn W hw we dj
    by_contra h
    have r := cover V W (mem_union_right _ hv) (mem_union_right _ hw) dj
      (bal V (mem_union_right _ hv) ve hn) (bal W (mem_union_right _ hw) we h)
    apply short
    have t : (D.filter fun x => 0 < m x) ⊆ V ∪ W := by
      intro x hx
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      by_contra hu
      simp only [mem_union,not_or] at hu
      exact hx'.ne' (r x hx hu.1 hu.2)
    exact (card_le_card t).trans ((card_union_le _ _).trans (by rw [(pl V hv).1,(pl W hw).1]))
  obtain ⟨U,hu,eu⟩ : ∃ U ∈ B, E ⊆ U := by
    rcases mem_union.mp he with h|h
    · exact ⟨E,h,Subset.rfl⟩
    · exact (pl E h).2
  suffices hh : ∀ V ∈ L, ¬ V ⊆ U → (∑ x ∈ V, d x) = 0 by
    exact fun x hx => sub_eq_zero.mp (hc U hu d ht hh x hx)
  intro V hV nv
  by_contra hn
  have ve : V ≠ E := fun h => nv (h.symm ▸ eu)
  obtain ⟨Q,hQ,vq⟩ := (pl V hV).2
  have un : U ≠ Q := fun e => nv (e.symm ▸ vq)
  obtain ⟨A,ha,hq⟩ := mem_biUnion.mp (show Q ∈ P.biUnion id by rw [← hp.2.2.1];exact hQ)
  change Q ∈ A at hq
  obtain ⟨hel,R,hr,er⟩ := active9 hp d ht E dis ha hq hV vq ve hn
  have hua : U ∈ A := (pairUnique9 hp (ba9 hp ha hr) hu hel er eu) ▸ hr
  have zero (W) (hw' : W ∈ L) (we : W ≠ E) (wv : W ≠ V) : (∑ x ∈ W, d x) = 0 := by
    by_contra h
    obtain ⟨F,hF,wf⟩ := (pl W hw').2
    obtain ⟨C,hc',hf⟩ := mem_biUnion.mp (show F ∈ P.biUnion id by rw [← hp.2.2.1];exact hF)
    change F ∈ C at hf
    obtain ⟨_,S,hS,es⟩ := active9 hp d ht E dis hc' hf hw' wf we h
    have uc : U ∈ C := (pairUnique9 hp (ba9 hp hc' hS) hu hel es eu) ▸ hS
    have fa : F ∈ A := (parUnique9 hp hc' ha uc hua) ▸ hf
    exact h (dis V hV ve hn W hw' we (pairDisj9 hp ha hq fa hV hw' vq wf wv.symm))
  have uq := blockDisj9 hp ha hua hq un
  have ud : (∑ x ∈ U, d x) ≠ 0 := by
    intro h
    have other (F) (hf : F ∈ A) (fu : F ≠ U) (W) (hw' : W ∈ pairs9 L F) (wv : W ≠ V) :
        (∑ x ∈ W, d x) = 0 := by
      obtain ⟨p,t⟩ := mem_filter.mp hw'
      exact zero W p (fun e => fu (pairUnique9 hp (ba9 hp ha hf) hu hel (e ▸ t) eu)) wv
    have flat (F) (hf : F ∈ A) := partitionTotal F (pairs9 L F) d (fun _ h => (mem_filter.mp h).2)
      (subparts9 hp (ba9 hp ha hf))
    have k := partitionTotal D A d (fun F hf => (bp9 hp (ba9 hp ha hf)).1) (hp.2.1 A ha).2.2
    rw [ht,sum_eq_single_of_mem Q hq] at k
    · rw [← flat Q hq,sum_eq_single_of_mem V (show V ∈ pairs9 L Q from mem_filter.mpr ⟨hV,vq⟩) (other Q hq un.symm)] at k
      exact hn k
    · intro F hf ne
      by_cases f : F = U
      · exact f.symm ▸ h
      rw [← flat F hf]
      refine sum_eq_zero fun W hw' => other F hf f W hw' ?_
      rintro rfl
      exact ne (pairUnique9 hp (ba9 hp ha hf) hQ hV (mem_filter.mp hw').2 vq)
  have une : U ≠ E := by
    intro h
    have t := (bp9 hp hu).2
    rw [h,(pl E hel).1] at t
    omega
  have cv := cover U V (mem_union_left _ hu) (mem_union_right _ hV) (uq.mono_right vq)
    (bal U (mem_union_left _ hu) une ud) (bal V (mem_union_right _ hV) ve hn)
  refine rectangle hp h4 A ha U Q E V hua hq un hel hV eu vq d ?_ hn zero
  intro x hx xu xv
  have a := cv x hx xu xv
  unfold m at a
  unfold d
  linarith [hw.1 x hx,hv.1 x hx]
end
end Jnine

theorem Conjectures.TriangleLogSaving.Jy09 : (open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let robust := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
let D := Finset.range 80
let parts := fun (P : Finset (Finset (Finset ℕ))) (B L : Finset (Finset ℕ)) =>
  P.card = 3 ∧ (∀ A ∈ P, A.card = 20 ∧ (∀ U ∈ A, U ⊆ D ∧ U.card = 4) ∧
    (∀ x ∈ D, ∃! U, U ∈ A ∧ x ∈ U)) ∧
  B = P.biUnion id ∧ B.card = 60 ∧
  (∀ U ∈ B, ∀ V ∈ B, U ≠ V → (U ∩ V).card ≤ 1) ∧
  L.card = 120 ∧ (∀ V ∈ L, V.card = 2 ∧ ∃ U ∈ B, V ⊆ U) ∧
  (∀ U ∈ B, ∀ x ∈ U, ∃! V, V ∈ L ∧ V ⊆ U ∧ x ∈ V)
let test3 := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)).card
let test4 := fun (H : Finset (Finset ℕ)) =>
  ∀ W ∈ D.powerset, W.card = 4 → ∀ E ∈ H,
    3 ≤ (W.filter fun x => ∃ U ∈ H.erase E,
      W ∩ U = {x} ∨ W \ U = {x}).card
∀ P B L, parts P B L →
  let H := B ∪ L
  test3 D H → test4 H →
  (robust D H ↔ ∀ U ∈ B, ∀ d : ℕ → ℝ, (∑ x ∈ D, d x) = 0 →
    (∀ V ∈ L, ¬ V ⊆ U → (∑ x ∈ V, d x) = 0) → ∀ x ∈ D, d x = 0)) := by
  dsimp only
  intro P B L hp h3 h4
  exact ⟨Jnine.forward hp, Jnine.backward hp h3 h4⟩
