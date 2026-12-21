import Conjectures.ArxivProblems.CoverSubmodular.Comparison

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

open Real
def attempt (r : Rank α) (u : Law (Finset α)) (D : Finset α → Prop) (T : Finset α) :=
  u.mass (fun X => D (X ∪ T) ∧ r.Full (X ∪ T))
structure Board (α : Type) [DecidableEq α] [Fintype α] where
  l : Link α
  f : FieldData α
  same : f.p = l.p
  legal : ∀ x ∈ f.M, l.K {x}

namespace Board
variable (b : Board α)
def Patch (D : Finset α → Prop) (T X : Finset α) :=
  D (X ∪ T) ∧ b.f.r.Peel b.f.s.L T (X ∪ T)
def wt (D : Finset α → Prop) (T : Finset α) :=
  b.l.b.mass (fun X => b.Patch D T X ∧ (b.f.r.contract T).Full X)
def score (D : Finset α → Prop) (T : Finset α) :=
  b.f.s.R ^ (50*T.card) * b.wt D T
def more (T : Finset α) := ((b.f.M \ T).powerset).erase ∅
lemma price_top : pick b.l.t ≤ b.f.p := b.same.symm ▸ (pick_top b.l.tp.le).trans b.l.hi
lemma exposed : Exposure b.f.p b.l.t b.f.M b.l.b b.l.K := by
  rw [b.same]
  exact b.l.exposure b.legal
lemma free_exposed : Exposure b.f.p b.l.t b.f.M (draw b.l.t univ) (fun _ => True) := by
  rw [b.same]
  exact b.l.exposure_free _
lemma wt_zero (D : Finset α → Prop) : b.wt D ∅ = attempt b.f.r b.l.b D ∅ := by
  unfold wt attempt
  apply Law.mass_congr
  intro X
  simp [Patch,b.f.r.peel_empty]
lemma wt_nn (D : Finset α → Prop) (T : Finset α) : 0 ≤ b.wt D T := b.l.b.pos _
lemma wt_rare {D : Finset α → Prop} (hk : ∀ X, D X → b.l.K X)
    (T : Finset α) : b.f.s.R^(1024*T.card) * b.wt D T ≤ 1 := by
  have hsub : ∀ X, b.Patch D T X → b.l.K X :=
    fun X hx => b.l.down subset_union_left (hk _ hx.1)
  by_cases ht : T.card = 0
  · rw [ht,mul_zero,pow_zero,one_mul,← b.l.unit_b]
    exact b.l.b.mono fun X hx => hsub X hx.1
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (b.f.s.rp (1024*T.card)).le)
    (b.f.rare_bound b.exposed (Nat.pos_of_ne_zero ht))
  exact b.l.b.mono fun X hx => ⟨hsub X hx.1,(hx.1.2.down subset_union_left).rare b.f.s.posL.le⟩
lemma dropped (D : Finset α → Prop) (T : Finset α) :
    b.l.b.mass (fun X => (b.Patch D T X ∧ (b.f.r.contract T).Full X) ∧
      ¬ (b.f.r.contract T).Dense b.f.s.L X) ≤
    ∑ W ∈ b.more T, (pick b.l.t)^W.card * b.wt D (T ∪ W) := by
  let R := fun W X => b.Patch D (T ∪ W) X ∧ (b.f.r.contract (T ∪ W)).Full X
  apply le_trans (b.l.b.unions (b.more T) (fun W X => W ⊆ X ∧ R W X) ?_)
  · apply sum_le_sum
    intro W hw
    rw [b.l.law_b.force]
    apply le_of_eq
    congr 1
    apply Law.mass_congr
    intro X
    simp only [Patch,R,Rank.contract_full,
      show X ∪ W ∪ (T ∪ W) = X ∪ (T ∪ W) by grind]
  rintro X ⟨⟨⟨hD,hp⟩,hf⟩,hn⟩
  have hfull := (b.f.r.contract_full _ _).mp hf
  have hn' : ¬(b.f.r.contract T).Dense b.f.s.L (X ∪ T) := by
    intro h
    apply hn
    intro F hh
    have htf := ((b.f.r.contract_flat _ _).mp hh).2
    have he := h F hh
    rwa [show (X ∪ T) \ F = X \ F by grind] at he
  obtain ⟨W,hw,hnw,hs,hnew⟩ := hp.step hfull subset_union_right b.f.s.posL.le hn'
  have hs' := hs.trans (sdiff_subset_sdiff b.f.support Subset.rfl)
  have he : X ∪ (T ∪ W) = X ∪ T := by grind
  have hW : W ⊆ X := by grind
  refine ⟨W,mem_erase.mpr ⟨hnw.ne_empty,mem_powerset.mpr hs'⟩,hW,?_⟩
  simp only [R,Patch,Rank.contract_full,he]
  exact ⟨⟨hD,hnew⟩,hfull⟩
end Board

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

open Real
lemma Scale.tiny_sum (s : Scale) {M : Finset α} {p : ℝ} (hp : 0 ≤ p)
    (hm : M.card * p ≤ s.R^8) :
    ∑ W ∈ M.powerset.erase ∅, (p/s.R^50)^W.card ≤ 1/4 := by
  have hs : 0 ≤ p/s.R^50 := div_nonneg hp (s.rp _).le
  have h : (M.card:ℝ)*(p/s.R^50) ≤ 1/8 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (s.rp 50) (by norm_num),one_mul]
    apply (mul_le_mul_of_nonneg_right hm (by norm_num : (0:ℝ) ≤ 8)).trans
    exact (mul_le_mul_of_nonneg_left (show 8 ≤ s.R by linarith [s.large])
      (s.rp 8).le).trans ((pow_succ _ _).symm.le.trans (s.powers (by decide)))
  have ht := mul_nonneg (Nat.cast_nonneg (α := ℝ) M.card) hs
  have hi := odds_hi ht (by linarith)
  rw [odds_eq ht] at hi
  have he := sum_exp_sub M hs
  rw [← add_sum_erase _ _ (mem_powerset.mpr (empty_subset M)),card_empty,pow_zero] at he
  linarith
namespace Board
variable (b : Board α) {D : Finset α → Prop} {T : Finset α}
lemma control_more (ht : T ⊆ b.f.M) (h : ∀ W ⊆ b.f.M, b.score D W ≤ b.score D T) :
    ∑ W ∈ b.more T, (pick b.l.t)^W.card * b.wt D (T ∪ W) ≤ (1/4) * b.wt D T := by
  have hm := (mul_le_mul (Nat.cast_le.mpr (card_le_card
    (show b.f.M \ T ⊆ b.f.M from sdiff_subset))) b.price_top
    (pick_nn _) (Nat.cast_nonneg _)).trans b.f.light
  apply le_trans _ (mul_le_mul_of_nonneg_right (b.f.s.tiny_sum (pick_nn _) hm) (b.wt_nn D T))
  rw [sum_mul]
  refine sum_le_sum ?_
  intro W hw
  have hs := mem_powerset.mp (mem_erase.mp hw).2
  have hd : Disjoint T W := by
    rw [disjoint_left]
    exact fun x hx hw => (mem_sdiff.mp (hs hw)).2 hx
  have h1 := h (T ∪ W) (union_subset ht (hs.trans sdiff_subset))
  unfold score at h1
  rw [card_union_of_disjoint hd,Nat.mul_add,pow_add,mul_assoc] at h1
  have h2 := le_of_mul_le_mul_left h1 (b.f.s.rp _)
  rw [div_pow,← pow_mul,div_mul_eq_mul_div,le_div_iff₀ (b.f.s.rp _),mul_assoc,
    mul_comm (b.wt D (T ∪ W))]
  exact mul_le_mul_of_nonneg_left h2 (pow_nonneg (pick_nn _) _)
lemma control_best (hd : Down D) (hk : ∀ X, D X → b.l.K X)
    (hc : ∀ X, D X → ((X ∩ b.f.M).card : ℝ) ≤ b.f.s.R^20)
    (ht : T ⊆ b.f.M) (h : ∀ W ⊆ b.f.M, b.score D W ≤ b.score D T) :
    b.wt D T ≤ 8 * (attempt b.f.r b.l.a D T)^2 := by
  have hdown : Down (b.Patch D T) := fun _ _ hh hx =>
    ⟨hd (union_subset_union hh Subset.rfl) hx.1,
      hx.2.down (union_subset_union hh Subset.rfl)⟩
  have hs : ∀ X, b.Patch D T X → D X := fun X hx => hd subset_union_left hx.1
  have h1 := dense_comparison b.l (b.f.room.contract T)
    ((b.f.r.contract_supp _).trans b.f.support) (b.Patch D T)
    hdown (fun X hx => hk X (hs X hx)) (fun X hx => hc X (hs X hx))
  have h2 := (b.dropped D T).trans (b.control_more ht h)
  have h3 : b.l.a.mass (fun X => b.Patch D T X ∧ (b.f.r.contract T).Full X) ≤
      attempt b.f.r b.l.a D T :=
    b.l.a.mono fun X hx => ⟨hx.1.1,(b.f.r.contract_full _ _).mp hx.2⟩
  have h4 := b.l.b.union
    (P := fun X => b.Patch D T X ∧ (b.f.r.contract T).Full X)
    (Q := fun X => b.Patch D T X ∧ (b.f.r.contract T).Dense b.f.s.L X)
    (R := fun X => (b.Patch D T X ∧ (b.f.r.contract T).Full X) ∧
      ¬ (b.f.r.contract T).Dense b.f.s.L X) (by
      intro X hx
      by_cases hd : (b.f.r.contract T).Dense b.f.s.L X
      · exact Or.inl ⟨hx.1,hd⟩
      · exact Or.inr ⟨hx,hd⟩)
  have h5 := pow_le_pow_left₀ (b.l.a.pos _) h3 2
  have hn := b.wt_nn D T
  unfold wt at *
  linarith
end Board

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

open Real
lemma peel_interpolate (s : Scale) (m : ℕ) {u a k e : ℝ}
    (hu : 0 ≤ u) (ha : 0 ≤ a) (hk : 0 ≤ k)
    (hlow : u ≤ 8*a^2) (hra : s.R^(1024*m)*u ≤ 1)
    (hup : a ≤ k^2*s.R^(96*m)*e^4) :
    s.R^(50*m)*u ≤ 8*k^3*e^6 := by
  have h := hlow.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hup 2)
    (by norm_num : (0:ℝ) ≤ 8))
  have h1 : s.R^(776*m)*u ≤ 1 :=
    (mul_le_mul_of_nonneg_right (s.powers (by omega)) hu).trans hra
  have h2 := pow_le_pow_left₀ hu h 3
  apply (pow_le_pow_iff_left₀ (mul_nonneg (s.rp _).le hu) (by positivity) (by decide : 4 ≠ 0)).mp
  calc
    _ = s.R^(200*m) * u^3 * u := by rw [mul_pow,← pow_mul]; ring
    _ ≤ s.R^(200*m) * (8*(k^2*s.R^(96*m)*e^4)^2)^3 * u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (s.rp _).le) hu
    _ = 8^3*k^12*e^24 * (s.R^(776*m)*u) := by
      rw [show 776*m=200*m+96*m*6 by omega,pow_add,pow_mul s.R (96*m)]
      ring
    _ ≤ 8^3*k^12*e^24 := mul_le_of_le_one_right (by positivity) h1
    _ ≤ _ := by
      have he := mul_nonneg (pow_nonneg hk 12) (even_two.pow_nonneg e)
      have hp : 0 ≤ k^12*e^24 := by positivity
      linarith
namespace Board
lemma peeled (b : Board α) {D : Finset α → Prop} (hd : Down D)
    (hk : ∀ X, D X → b.l.K X)
    (hc : ∀ X, D X → ((X ∩ b.f.M).card : ℝ) ≤ b.f.s.R^20)
    {k e : ℝ} (hkn : 0 ≤ k)
    (hu : ∀ T ⊆ b.f.M, attempt b.f.r b.l.a D T ≤ k^2*b.f.s.R^(96*T.card)*e^4) :
    attempt b.f.r b.l.b D ∅ ≤ 8*k^3*e^6 := by
  obtain ⟨T,ht,hmax⟩ := exists_max_image b.f.M.powerset (b.score D) (powerset_nonempty _)
  have h := hmax ∅ (mem_powerset.mpr (empty_subset _))
  rw [score,card_empty,mul_zero,pow_zero,one_mul,b.wt_zero] at h
  have hs := mem_powerset.mp ht
  exact h.trans (peel_interpolate b.f.s T.card (b.wt_nn D T) (b.l.a.pos _) hkn
    (b.control_best hd hk hc hs (fun W hw => hmax W (mem_powerset.mpr hw)))
    (b.wt_rare hk T) (hu T hs))
end Board

end
end LegalLinks
