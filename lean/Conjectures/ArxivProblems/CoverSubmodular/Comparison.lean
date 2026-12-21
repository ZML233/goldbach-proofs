import Conjectures.ArxivProblems.CoverSubmodular.Colours

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

structure Cut (α : Type) where
  F : Finset α
  P : Finset α
  Y : Finset α
  deriving Fintype
namespace Cut
variable {c : Cut α} {r : Rank α} {s : Scale} {X T : Finset α}
def base (c : Cut α) := c.Y ∪ c.P
def Fits (c : Cut α) (X : Finset α) := X ∩ c.F = c.Y ∧ c.P ⊆ X \ c.F
def cell (c : Cut α) (X : Finset α) := (X \ c.F) \ c.P
def Valid (s : Scale) (r : Rank α) (c : Cut α) := r.cl c.Y = c.F ∧
  0 < r.gap c.F ∧ Disjoint c.P c.F ∧ (c.P.card : ℝ) ≤ s.d * r.gap c.F
def Has (s : Scale) (r : Rank α) (c : Cut α) (X : Finset α) :=
  c.Fits X ∧ (r.contract c.F).Dense s.L₁ (X \ c.F)
lemma Valid.flat (h : c.Valid s r) : r.Flat c.F := by
  rw [← h.1]
  exact r.flat_cl _
lemma Valid.sub (h : c.Valid s r) : c.Y ⊆ c.F := by
  rw [← h.1]; exact r.subset_cl _
lemma Fits.sub (h : c.Fits X) : c.base ⊆ X :=
  union_subset (h.1 ▸ inter_subset_left) (h.2.trans sdiff_subset)
lemma Fits.trace (h : c.Fits X) (v : c.Valid s r) : r.Trace X c.F :=
  (congrArg r.cl h.1).trans v.1
lemma Valid.fits (h : c.Valid s r) : c.Fits c.base := by
  have ha := h.sub
  have hb := disjoint_left.mp h.2.2.1
  unfold Fits base
  grind
lemma Fits.rest (h : c.Fits X) : c.P ∪ c.cell X = X \ c.F :=
  union_sdiff_of_subset h.2
lemma Fits.back (h : c.Fits X) : c.base ∪ c.cell X = X := by
  unfold base
  rw [union_assoc,h.rest,← h.1]
  grind
def Free (c : Cut α) (T : Finset α) : Prop := Disjoint T (c.F ∪ c.P)
lemma cells (c : Cut α) (X : Finset α) : c.Free (c.cell X) := by
  rw [Free,disjoint_left]
  unfold cell
  grind
lemma Free.base_dis (h : c.Free T) (v : c.Valid s r) : Disjoint c.base T :=
  (Disjoint.mono_right (union_subset_union v.sub Subset.rfl) h).symm
lemma Free.sub (h : c.Free T) {U : Finset α} (hu : U ⊆ T) : c.Free U :=
  Disjoint.mono_left hu h
lemma Free.restore (h : c.Free T) (v : c.Valid s r) :
    c.Fits (c.base ∪ T) ∧ c.cell (c.base ∪ T) = T ∧ (c.base ∪ T) \ c.F = c.P ∪ T := by
  have ha := v.sub
  have hb := disjoint_left.mp v.2.2.1
  have hc := disjoint_left.mp h
  unfold Fits base cell
  grind
lemma Has.count (h : c.Has s r X) (v : c.Valid s r) :
    3 * (X \ c.F).card ≤ 4 * (c.cell X).card := by
  have hk := h.2.outside v.flat
  have hj := v.2.2.2
  unfold Scale.L₁ at hk
  have hm : (16:ℝ)*c.P.card ≤ (X \ c.F).card := by linarith
  have hn : 16*c.P.card ≤ (X \ c.F).card := by exact_mod_cast hm
  rw [cell,card_sdiff_of_subset h.1.2]
  omega
end Cut

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

open Real
lemma cheap_label {k m : ℕ} (hk : 3*k ≤ 4*m) :
    (1/4:ℝ)^m ≤ exp (-(k:ℝ)/8192) / (2:ℝ)^k := by
  have he : exp ((k:ℝ)/8192)^2 ≤ (2:ℝ)^k := by
    rw [← exp_nat_mul,show ((2:ℕ):ℝ)*(k/8192) = k * (1/4096:ℝ) by push_cast; ring,exp_nat_mul]
    apply pow_le_pow_left₀ (exp_pos _).le
    have hh := odds_hi (show (0:ℝ) ≤ 1/4096 by norm_num) (by norm_num)
    rw [odds_eq (by norm_num : (0:ℝ) ≤ 1/4096)] at hh
    linarith
  rw [neg_div,exp_neg,one_div,inv_pow,div_eq_mul_inv,mul_comm,← mul_inv,inv_le_inv₀ (by norm_num) (by positivity)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ((2:ℝ)^k)^2)
    _ = (2:ℝ)^(3*k) := by rw [← pow_mul,← pow_add]; congr 1; omega
    _ ≤ (2:ℝ)^(4*m) := pow_le_pow_right₀ (by norm_num) hk
    _ = _ := by rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,← pow_mul]; congr 1; omega
namespace Cut
variable {s : Scale} {r : Rank α} {M X : Finset α}
lemma budget (hr : s.Room r) (hs : r.supp ⊆ M) (hd : r.Dense s.d X)
    (hc : ((X ∩ M).card : ℝ) ≤ s.R^20) (I : Finset (Cut α))
    (hi : ∀ c ∈ I, Valid s r c ∧ Has s r c X) :
    ∑ c ∈ I, (1/4:ℝ)^(c.cell X).card ≤ 1/4096 := by
  have h : ∀ c ∈ I, c.F ∈ r.cuts X := fun c h =>
    mem_grp.mpr ⟨(hi c h).2.1.trace (hi c h).1,(hi c h).1.2.1⟩
  rw [← sum_fiberwise_of_maps_to h]
  apply le_trans _ (Scale.cut_budget hr hs hd le_rfl hc)
  refine sum_le_sum fun F hf => ?_
  let J := I.filter fun c => c.F = F
  let k := (X \ F).card
  have hj : J.card ≤ (2:ℕ)^k := by
    rw [show (2:ℕ)^k = (X \ F).powerset.card from (card_powerset _).symm]
    apply card_le_card_of_injOn Cut.P
    · intro c h
      obtain ⟨h1,h2⟩ := mem_filter.mp h
      exact mem_powerset.mpr (h2 ▸ (hi c h1).2.1.2)
    · intro a ha b hb he
      obtain ⟨ha,ea⟩ := mem_filter.mp ha
      obtain ⟨hb,eb⟩ := mem_filter.mp hb
      have ha' := (hi a ha).2.1.1
      have hb' := (hi b hb).2.1.1
      cases a; cases b
      simp_all only
  apply le_trans (b := ∑ _c ∈ J, exp (-(k:ℝ)/8192)/(2:ℝ)^k)
  · apply sum_le_sum
    intro c hc
    obtain ⟨h1,h2⟩ := mem_filter.mp hc
    exact cheap_label (by unfold k; rw [← h2]; exact (hi c h1).2.count (hi c h1).1)
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact_mod_cast hj
end Cut

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

namespace Cut
variable {s : Scale} {r : Rank α} {M : Finset α}
def Dest (s : Scale) (r : Rank α) (D : Finset α → Prop) (X : Finset α) :=
    D X ∧ r.Dense s.d X
def bill (s : Scale) (r : Rank α) (D : Finset α → Prop)
    (u : Law (Finset α)) (c : Cut α) :=
  ∑ X ∈ (grp (Dest s r D)).filter (fun X => Has s r c X),
    u.w X * (1/4:ℝ)^(c.cell X).card
lemma bill_nn (s : Scale) (r : Rank α) (D : Finset α → Prop)
    (u : Law (Finset α)) (c : Cut α) : 0 ≤ bill s r D u c :=
  sum_nonneg fun X _ => mul_nonneg (u.nn _) (by positivity)
lemma gather (hr : s.Room r) (hs : r.supp ⊆ M) (D : Finset α → Prop)
    (hc : ∀ X, D X → ((X ∩ M).card : ℝ) ≤ s.R^20)
    (u : Law (Finset α)) (P : Finset α → Prop)
    (Q : Cut α → Finset α → Prop)
    (h : ∀ X, P X → ∃ c, Valid s r c ∧ Q c X)
    (pay : ∀ c, Valid s r c → u.mass (Q c) ≤ 2 * bill s r D u c) :
    u.mass P ≤ (1/2048) * u.mass (fun X => D X ∧ r.Full X) := by
  let I := grp (Valid s r)
  let B := grp (Dest s r D)
  have hu : u.mass P ≤ ∑ c ∈ I, u.mass (Q c) :=
    u.unions I Q fun X hX => by
      obtain ⟨c,hc,hq⟩ := h X hX
      exact ⟨c,mem_grp.mpr hc,hq⟩
  have hsum : (∑ c ∈ I, bill s r D u c) ≤ (1/4096) * u.mass (Dest s r D) := by
    unfold bill
    simp_rw [sum_filter]
    rw [sum_comm,Law.mass,mul_sum]
    refine sum_le_sum fun X hX => ?_
    rw [← sum_filter,← mul_sum,mul_comm (1/4096 : ℝ)]
    have hx := mem_grp.mp hX
    exact mul_le_mul_of_nonneg_left (budget hr hs hx.2 (hc X hx.1) _
      (fun c hc => ⟨mem_grp.mp (mem_filter.mp hc).1,(mem_filter.mp hc).2⟩)) (u.nn _)
  have hv : u.mass (Dest s r D) ≤ u.mass (fun X => D X ∧ r.Full X) :=
    u.mono fun X hx => ⟨hx.1,hx.2.full s.dpos⟩
  have hw := hu.trans (sum_le_sum (fun c hh => pay c (mem_grp.mp hh)))
  rw [← mul_sum] at hw
  linarith
variable {c : Cut α} {u : Law (Finset α)} {z : ℝ}
def send (s : Scale) (r : Rank α) (D : Finset α → Prop) (c : Cut α) (T : Finset α) :=
  c.Free T ∧ D (c.base ∪ T) ∧ (r.contract c.F).Dense s.L₁ (c.P ∪ T)
def keep (s : Scale) (r : Rank α) (D : Finset α → Prop) (c : Cut α) (T : Finset α) :=
  send s r D c T ∧ r.Dense s.d (c.base ∪ T)
def price (s : Scale) (r : Rank α) (D : Finset α → Prop) (c : Cut α) (b : ℝ) :=
  ∑ T ∈ grp (send s r D c), b^T.card
lemma fund (v : Valid s r c) (D : Finset α → Prop) (hu : u.Balanced z) :
    u.w c.base * (∑ T ∈ grp (keep s r D c), (odds z / 4)^T.card) ≤ bill s r D u c := by
  unfold bill
  rw [mul_sum]
  apply sum_le_sum_of_injOn (fun T => c.base ∪ T)
  · intro U hU V hV e
    exact ((mem_grp.mp hU).1.1.restore v).2.1.symm.trans
      ((congrArg c.cell e).trans ((mem_grp.mp hV).1.1.restore v).2.1)
  · intro X hX
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hX
    obtain ⟨⟨hf,hd,hh⟩,he⟩ := mem_grp.mp ht
    obtain ⟨a,_,b⟩ := hf.restore v
    exact mem_filter.mpr ⟨mem_grp.mpr ⟨hd,he⟩,a,by rw [b]; exact hh⟩
  · intro T ht
    have h := (mem_grp.mp ht).1.1
    rw [hu _ _ (h.base_dis v),(h.restore v).2.1,div_pow,div_pow]
    exact le_of_eq (by ring)
  · exact fun X _ _ => mul_nonneg (u.nn _) (by positivity)
end Cut

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

namespace Cut
variable {s : Scale} {r : Rank α} {M X : Finset α} {D : Finset α → Prop}
    {b : ℝ} {c : Cut α}
def Good (s : Scale) (r : Rank α) (D : Finset α → Prop) (b : ℝ) (X : Finset α) :=
  D X ∧ ∀ c, Valid s r c → c.Fits X → 1 ≤ price s r D c b
lemma good_down (s : Scale) (r : Rank α) (hd : Down D) (hb : 0 ≤ b) :
    Down (Good s r D b) := by
  intro X Z hx hz
  refine ⟨hd hx hz.1,?_⟩
  intro c v h
  let c' : Cut α := ⟨c.F,c.P,Z ∩ c.F⟩
  have h' : c'.Fits Z := ⟨rfl,h.2.trans (sdiff_subset_sdiff hx Subset.rfl)⟩
  have v' : Valid s r c' := ⟨(h.trace v).mono hx,v.2⟩
  apply (hz.2 _ v' h').trans
  apply sum_le_sum_of_subset_of_nonneg _ (fun T _ _ => pow_nonneg hb _)
  intro T ht
  obtain ⟨a,e,f⟩ := mem_grp.mp ht
  have hy : c.Y ⊆ c'.Y := by rw [← h.1]; exact inter_subset_inter hx Subset.rfl
  exact mem_grp.mpr ⟨a,hd (union_subset_union (union_subset_union hy Subset.rfl)
    Subset.rfl) e,f⟩
lemma get_repair (h : Good s r D b X) (hn : ¬r.Full X) :
    ∃ c, Valid s r c ∧ r.Inside s.d c.base c.F ∧ 1 ≤ price s r D c b ∧ X = c.base := by
  obtain ⟨F,ht,hg,hc,hi⟩ := r.dense_split s.dpos.le hn
  let c : Cut α := ⟨F,X \ F,X ∩ F⟩
  have v : Valid s r c := ⟨ht,hg,sdiff_disjoint,hc⟩
  have he : c.Fits X := ⟨rfl,Subset.rfl⟩
  have e : X = c.base := by
    change X = X ∩ F ∪ X \ F
    grind
  exact ⟨c,v,e ▸ hi,h.2 c v he,e⟩
lemma repair {z : ℝ} {u : Law (Finset α)} (hu : u.Balanced z)
    (v : Valid s r c) (h : r.Inside s.d c.base c.F)
    (hp : 1 ≤ price s r D c (odds z/16)) : u.w c.base ≤ bill s r D u c := by
  apply (le_mul_of_one_le_right (u.nn _) hp).trans
  apply le_trans _ (fund v D hu)
  apply mul_le_mul_of_nonneg_left _ (u.nn _)
  have he : grp (send s r D c) = grp (keep s r D c) := by
    apply grp_ext
    intro T
    refine ⟨fun hh => ⟨hh,?_⟩,fun hh => hh.1⟩
    exact h.glue s.dpos.le s.dL hh.2.2 (inter_subset_left.trans subset_union_left)
      (union_subset_union (subset_union_right) Subset.rfl)
  unfold price
  rw [he]
  exact sum_le_sum fun T _ => pow_le_pow_left₀ (div_nonneg (odds_nn _) (by norm_num))
    (by linarith [odds_nn z]) _
lemma good_bound {u : Law (Finset α)} {z : ℝ} (hu : u.Balanced z)
    (hr : s.Room r) (hs : r.supp ⊆ M)
    (hc : ∀ X, D X → ((X ∩ M).card : ℝ) ≤ s.R^20) :
    u.mass (Good s r D (odds z / 16)) ≤ 2 * u.mass (fun X => D X ∧ r.Full X) := by
  let G := Good s r D (odds z/16)
  have ha := gather hr hs D hc u (fun X => G X ∧ ¬r.Full X)
    (fun c X => r.Inside s.d c.base c.F ∧ 1 ≤ price s r D c (odds z/16) ∧ X = c.base)
    (fun X h => get_repair h.1 h.2) (by
      intro c v
      by_cases h : r.Inside s.d c.base c.F ∧ 1 ≤ price s r D c (odds z/16)
      · have e := repair hu v h.1 h.2
        simp only [Law.mass,grp,h.1,h.2,true_and,filter_eq',mem_univ,ite_true,sum_singleton]
        linarith [u.nn c.base]
      · have he : grp (fun X => r.Inside s.d c.base c.F ∧
            1 ≤ price s r D c (odds z/16) ∧ X = c.base) = ∅ := by
          ext X
          simp
          tauto
        rw [Law.mass,he,sum_empty]
        exact mul_nonneg (by norm_num) (bill_nn ..))
  have hb : u.mass (fun X => G X ∧ r.Full X) ≤ u.mass (fun X => D X ∧ r.Full X) :=
    u.mono fun X h => ⟨h.1.1,h.2⟩
  change u.mass G ≤ _
  rw [u.split_event G r.Full]
  linarith [u.pos (fun X => D X ∧ r.Full X)]
end Cut

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

namespace Cut
variable {s : Scale} {r : Rank α} {M X T : Finset α} {c : Cut α}
    {D : Finset α → Prop} {b : ℝ} {β : Type} [Fintype β] [DecidableEq β]
def Source (s : Scale) (r : Rank α) (D : Finset α → Prop) (c : Cut α) (T : Finset α) :=
  c.Free T ∧ D (c.base ∪ T) ∧ r.Dense s.L (c.base ∪ T)
lemma Source.colour (h : Source s r D c T) (v : Valid s r c) (hd : Down D)
    (χ : α → β) (i : β) (hh : r.Dense s.L₁ (part (c.base ∪ T) χ i)) :
    keep s r D c (part T χ i) := by
  have ht : part T χ i ⊆ T := filter_subset _ _
  have hi : part (c.base ∪ T) χ i ⊆ c.base ∪ part T χ i := by
    intro x hx
    simp only [mem_part,mem_union] at *
    tauto
  have h1 := hh.mono le_rfl hi
  have h2 := h.1.sub ht
  have h3 := h1.contract_cut c.F
  rw [(h2.restore v).2.2] at h3
  exact ⟨⟨h2,hd (union_subset_union Subset.rfl ht) h.2.1,h3⟩,h1.mono s.dL Subset.rfl⟩
lemma weak_pay (l : Link α) (hr : s.Room r) (hs : r.supp ⊆ M)
    (hd : Down D) (hc : ∀ X, D X → ((X ∩ M).card : ℝ) ≤ s.R^20)
    (v : Valid s r c) (hp : price s r D c (odds (l.p/8)/16) ≤ 1) :
    l.b.mass (fun X => D X ∧ r.Dense s.L X ∧ c.Fits X) ≤ 2 * bill s r D l.b c := by
  let B := grp (Source s r D c)
  have hpre : l.b.mass (fun X => D X ∧ r.Dense s.L X ∧ c.Fits X) ≤
      l.b.w c.base * ∑ C ∈ B, odds l.t^C.card := by
    rw [Law.mass,mul_sum]
    apply sum_le_sum_of_injOn c.cell
    · intro X hX Y hY e
      exact (mem_grp.mp hX).2.2.back.symm.trans
        ((congrArg (c.base ∪ ·) e).trans (mem_grp.mp hY).2.2.back)
    · intro T hT
      obtain ⟨X,hX,rfl⟩ := mem_image.mp hT
      obtain ⟨hx,hg,hfit⟩ := mem_grp.mp hX
      exact mem_grp.mpr ⟨c.cells _,by rw [hfit.back]; exact ⟨hx,hg⟩⟩
    · intro X hX
      rw [← l.law_b c.base (c.cell X) ((c.cells X).base_dis v),
        (mem_grp.mp hX).2.2.back]
    · exact fun T _ _ => mul_nonneg (l.b.nn _) (pow_nonneg (odds_nn _) _)
  have hw := partition_one (0 : Fin 1024) (by simp) B (odds_nn _)
    (div_nonneg (odds_nn _) (by norm_num)) l.odds_price
    (keep s r D c) (send s r D c) hp (by
      intro C hC
      have he := mem_grp.mp hC
      refine ⟨_,colour_success (β := Fin 1024) (by simp)
        hr hs he.2.2 (hc _ he.2.1),?_⟩
      intro χ hχ
      exact ⟨he.colour v hd χ _ (hχ _),fun i => (he.colour v hd χ i (hχ i)).1⟩)
  have h := (mul_le_mul_of_nonneg_left hw (l.b.nn c.base)).trans (fund v D l.law_b)
  linarith
lemma bad_bound (l : Link α) (hr : s.Room r) (hs : r.supp ⊆ M)
    (hd : Down D) (hc : ∀ X, D X → ((X ∩ M).card : ℝ) ≤ s.R^20) :
    l.b.mass (fun X => D X ∧ r.Dense s.L X ∧ ¬Good s r D (odds (l.p/8)/16) X) ≤
      1/2048 * l.b.mass (fun X => D X ∧ r.Full X) := by
  apply gather hr hs D hc l.b _
    (fun c X => (D X ∧ r.Dense s.L X ∧ c.Fits X) ∧ price s r D c (odds (l.p/8)/16) ≤ 1)
  · rintro X ⟨hx,hg,hb⟩
    have hn : ¬∀ c, Valid s r c → c.Fits X → 1 ≤ price s r D c (odds (l.p/8)/16) :=
      fun h => hb ⟨hx,h⟩
    push Not at hn
    obtain ⟨c,v,hf,hp⟩ := hn
    exact ⟨c,v,⟨hx,hg,hf⟩,hp.le⟩
  · intro c v
    by_cases h : price s r D c (odds (l.p/8)/16) ≤ 1
    · exact (l.b.mono fun X hX => hX.1).trans (weak_pay l hr hs hd hc v h)
    · have ha : l.b.mass (fun _ => False) = 0 := by simp [Law.mass,grp]
      apply le_trans (l.b.mono (Q := fun _ => False) fun _ hX => h hX.2)
      rw [ha]
      exact mul_nonneg (by norm_num) (bill_nn ..)
end Cut

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

/-- The bad-colouring contribution can be absorbed against the probability
of success at the very same forcing, avoiding accumulation over peel steps. -/
lemma dense_comparison {s : Scale} {r : Rank α} {M : Finset α} (l : Link α)
    (hr : s.Room r) (hs : r.supp ⊆ M)
    (D : Finset α → Prop) (hd : Down D) (hk : ∀ X, D X → l.K X)
    (hc : ∀ X, D X → ((X ∩ M).card : ℝ) ≤ s.R^20) :
    l.b.mass (fun X => D X ∧ r.Dense s.L X) ≤
      4 * (l.a.mass (fun X => D X ∧ r.Full X))^2 +
      1/2048 * l.b.mass (fun X => D X ∧ r.Full X) := by
  let G := Cut.Good s r D (odds (l.p/8)/16)
  have hg : Down G := Cut.good_down s r hd (div_nonneg (odds_nn _) (by norm_num))
  have h1 := l.decay G hg (fun X h => hk X h.1)
  have h2 := Cut.good_bound l.law_a hr hs hc
  have h3 := Cut.bad_bound l hr hs hd hc
  have h4 := l.b.union (P := fun X => D X ∧ r.Dense s.L X) (Q := G)
    (R := fun X => D X ∧ r.Dense s.L X ∧ ¬G X) (by
      intro X h
      by_cases h' : G X
      · exact Or.inl h'
      · exact Or.inr ⟨h.1,h.2,h'⟩)
  have h5 := pow_le_pow_left₀ (l.a.pos G) h2 2
  unfold G at *
  linarith

end
end LegalLinks
