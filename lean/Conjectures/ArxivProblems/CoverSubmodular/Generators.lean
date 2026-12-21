import Conjectures.ArxivProblems.CoverSubmodular.Links

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

variable {ι κ : Type} [Fintype ι]
lemma ordered_pairs (I : Finset κ) (a : κ → ℝ) (ha : ∀ i, 0 ≤ a i) (n : κ → ℕ) :
    (∑ i ∈ I, a i)^2 ≤
      2 * ∑ i ∈ I, ∑ j ∈ I, if n i ≤ n j then a i * a j else 0 := by
  rw [sq,sum_mul]
  conv_lhs => simp only [mul_sum]
  rw [two_mul]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have hh := mul_nonneg (ha i) (ha j)
  rw [mul_comm (a j)]
  split_ifs <;> first | omega | linarith
lemma Law.pair_bound (u : Law ι) (I : Finset κ) (w : κ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (n : κ → ℕ) (A : ι → Prop) (P : κ → ι → Prop) :
    2 * (∑ i ∈ I, w i * u.mass (fun X => A X ∧ P i X)) ≤
      2 * u.mass A + ∑ i ∈ I, w i *
        ∑ j ∈ I, if n i ≤ n j then w j * u.mass (fun X => P i X ∧ P j X) else 0 := by
  simp only [Law.mass_ite,mul_sum,ite_sum_zero]
  rw [sum_comm]
  conv_rhs => rhs; arg 2; ext; rw [sum_comm]
  rw [sum_comm (s := I) (t := univ), ← sum_add_distrib]
  apply sum_le_sum
  intro X _
  let a := fun i => if P i X then w i else 0
  have hp := ordered_pairs I a (fun i => ite_nonneg (hw i) le_rfl) n
  have he : ∀ i, ∀ j, w i * (if n i ≤ n j then w j *
      (if P i X ∧ P j X then u.w X else 0) else 0) =
      (if n i ≤ n j then a i * a j else 0) * u.w X := by
    intro i j
    unfold a
    split_ifs <;> first | (exfalso; tauto) | ring
  simp_rw [he,← sum_mul]
  by_cases hX : A X
  · have ho : 2 * ∑ i ∈ I, a i ≤
      2 + ∑ i ∈ I, ∑ j ∈ I, if n i ≤ n j then a i*a j else 0 := by
      nlinarith [sq_nonneg ((∑ i ∈ I,a i) - 2)]
    have eh : ∀ i, 2 * (w i * (if A X ∧ P i X then u.w X else 0)) =
        2 * a i * u.w X := by
      intro i
      by_cases h : P i X <;> simp [a,hX,h,mul_assoc]
    simp_rw [eh,← sum_mul,← mul_sum,if_pos hX]
    simpa only [add_mul] using mul_le_mul_of_nonneg_right ho (u.nn X)
  · have hn : 0 ≤ ∑ i ∈ I, ∑ j ∈ I, if n i ≤ n j then a i * a j else 0 := by
      linarith [sq_nonneg (∑ i ∈ I,a i)]
    simpa [hX] using mul_nonneg hn (u.nn X)

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

open Real
lemma gen_eval (A Y : Finset α) {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p)
    (hx' : x ≤ 1) (hb : A.card*(x*p) ≤ Y.card) :
    ∑ Z ∈ A.powerset, x^Z.card * p^(Z \ Y).card ≤ (8:ℝ)^Y.card := by
  let f := fun v => if v ∈ Y then x else x*p
  have he (Z : Finset α) : ∏ v ∈ Z, f v = x^Z.card * p^(Z \ Y).card := by
    have hv : (∏ v ∈ Z, f v) = ∏ v ∈ Z, x * (if v ∈ Z \ Y then p else 1) := by
      apply prod_congr rfl
      intro v h
      by_cases hy : v ∈ Y <;> simp [f,h,hy]
    rw [hv,prod_mul_distrib,
      prod_ite_mem,inter_eq_right.mpr sdiff_subset,prod_const,prod_const]
  simp_rw [← he]
  rw [← prod_one_add,← prod_inter_mul_prod_sdiff A Y]
  have h1 : (∏ v ∈ A ∩ Y, (1 + f v)) = (1+x)^(A ∩ Y).card := by
    rw [← prod_const]
    exact prod_congr rfl fun v h => by simp [f,(mem_inter.mp h).2]
  have h2 : (∏ v ∈ A \ Y, (1 + f v)) = (1+x*p)^(A \ Y).card := by
    rw [← prod_const]
    exact prod_congr rfl fun v h => by simp [f,(mem_sdiff.mp h).2]
  rw [h1,h2]
  have h3 : (1+x)^(A ∩ Y).card ≤ 2^Y.card :=
    (pow_le_pow_left₀ (by positivity) (by linarith : 1+x ≤ 2) _).trans
      (pow_le_pow_right₀ (by norm_num) (card_le_card inter_subset_right))
  have h4 : (1+x*p)^(A \ Y).card ≤ 4^Y.card := by
    have ha := mul_nonneg hx hp
    apply (pow_le_pow_right₀ (show 1 ≤ 1+x*p by linarith) (card_le_card
      (show A \ Y ⊆ A from sdiff_subset))).trans
    apply (pow_ex (by linarith) A.card).trans
    apply (exp_le_exp.mpr hb).trans
    rw [← mul_one (Y.card:ℝ),exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
  exact (mul_le_mul h3 h4 (by positivity) (by positivity)).trans_eq
    (by rw [← mul_pow]; norm_num)
lemma gen_tail (A Y : Finset α) {x p w : ℝ} (hx : 0 < x) (hp : 0 ≤ p)
    (hx' : x ≤ 1) (hb : A.card*(x*p) ≤ Y.card) (hw : 0 ≤ w) (hw' : w ≤ x) :
    ∑ Z ∈ A.powerset, (if Y.card ≤ Z.card then w^Z.card * p^(Z \ Y).card else 0)
      ≤ (w/x * 8)^Y.card := by
  rw [mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left (gen_eval A Y hx.le hp hx' hb)
    (pow_nonneg (div_nonneg hw hx.le) _))
  rw [mul_sum]
  refine sum_le_sum fun Z _ => ?_
  split
  · next h =>
    have hn := pow_le_pow_of_le_one (div_nonneg hw hx.le) ((div_le_one hx).mpr hw') h
    apply le_trans _ (mul_le_mul_of_nonneg_right hn (by positivity :
      0 ≤ x^Z.card * p^(Z \ Y).card))
    rw [← mul_assoc,← mul_pow,div_mul_cancel₀ _ hx.ne']
  · positivity

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

namespace Link
variable (l : Link α)
def actual := l.b.trim l.K
lemma both (Y Z : Finset α) :
    l.actual.mass (fun X => Y ⊆ X ∧ Z ⊆ X) ≤
      pick l.t^Y.card * pick l.t^(Z \ Y).card := by
  rw [actual,Law.mass_trim]
  have h := l.law_b.drop (Y ∪ Z) l.down
  have he : (Y ∪ Z).card = Y.card + (Z \ Y).card := by
    have ha := card_union_add_card_inter Y Z
    have hb := card_sdiff_add_card_inter Z Y
    rw [inter_comm] at hb
    omega
  rw [l.unit_b,mul_one,he,pow_add] at h
  simpa only [union_subset_iff] using h
lemma sum_both {A Y : Finset α} {I : Finset (Finset α)}
    (hi : I ⊆ A.powerset) {x w : ℝ} (hx : 0 < x)
    (hx' : x ≤ 1) (hb : A.card*(x*pick l.t) ≤ Y.card) (hw : 0 ≤ w) (hw' : w ≤ x) :
    ∑ Z ∈ I, (if Y.card ≤ Z.card then
      w^Z.card*l.actual.mass (fun X => Y ⊆ X ∧ Z ⊆ X) else 0) ≤
      pick l.t^Y.card * (w/x * 8)^Y.card := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (gen_tail A Y hx (pick_nn _) hx' hb hw hw')
    (pow_nonneg (pick_nn _) _))
  rw [mul_sum]
  apply le_trans (b := ∑ Z ∈ I, pick l.t^Y.card *
    (if Y.card ≤ Z.card then w^Z.card * pick l.t^(Z \ Y).card else 0))
  · refine sum_le_sum fun Z _ => ?_
    split
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (l.both Y Z) (pow_nonneg hw _)
    · simp
  · have := pick_nn l.t
    exact sum_le_sum_of_subset_of_nonneg hi (by intro Z _ _; split <;> positivity)
lemma total_price {A : Finset α} {I : Finset (Finset α)} (hi : I ⊆ A.powerset)
    {x w q : ℝ} (hx : 0 < x) (hx' : x ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ x)
    (hp : w/x * 8 ≤ ((2:ℝ)^80)⁻¹) (hq : w * pick l.t * ((2:ℝ)^80)⁻¹ = q)
    (hb : ∀ Y ∈ I, A.card*(x*pick l.t) ≤ Y.card)
    (P : Finset α → Prop)
    (hy : ∀ Y ∈ I, pick l.t^Y.card * ((2:ℝ)^(80*Y.card))⁻¹ ≤
      l.b.mass (fun X => (P X ∧ Y ⊆ X) ∧ l.K X)) :
    ∑ Y ∈ I, q^Y.card ≤ 2 * l.b.mass (fun X => P X ∧ l.K X) := by
  have h1 : ∑ Y ∈ I, q^Y.card ≤
      ∑ Y ∈ I, w^Y.card * l.actual.mass (fun X => P X ∧ Y ⊆ X) := by
    apply sum_le_sum
    intro Y hY
    rw [actual,Law.mass_trim]
    apply le_trans _ (mul_le_mul_of_nonneg_left (hy Y hY) (pow_nonneg hw _))
    rw [pow_mul,← inv_pow,← mul_assoc,← mul_pow,← mul_pow,hq]
  have h2 := l.actual.pair_bound I (fun Y => w^Y.card) (fun Y => pow_nonneg hw _)
    card P (fun Y X => Y ⊆ X)
  have h3 : (∑ Y ∈ I, w^Y.card *
        ∑ Z ∈ I, if Y.card ≤ Z.card then w^Z.card*
          l.actual.mass (fun X => Y ⊆ X ∧ Z ⊆ X) else 0) ≤ ∑ Y ∈ I, q^Y.card := by
    apply sum_le_sum
    intro Y hY
    have h4 := l.sum_both hi hx hx' (hb Y hY) hw hw'
    apply (mul_le_mul_of_nonneg_left h4 (pow_nonneg hw _)).trans
    rw [← mul_assoc,← mul_pow,← mul_pow,← hq]
    exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg hw l.bp.le)
      (mul_nonneg (div_nonneg hw hx.le) (by norm_num)))
        (mul_le_mul_of_nonneg_left hp (mul_nonneg hw l.bp.le)) _
  have he : l.actual.mass P = l.b.mass (fun X => P X ∧ l.K X) :=
    l.b.mass_trim _ _
  rw [he] at h2
  linarith
end Link

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

open Real
set_option maxRecDepth 8192 in
lemma budget_numbers {q d L p t : ℝ} (hq : 0 < q) (hd : 1 ≤ d) (hl : 1 ≤ L)
    (ht : 0 < t) (hp : p ≤ 4*t) (hm : t ≤ p)
    (hb : 2^310 * d*q*L ≤ p) :
    ∃ x w : ℝ, 0 < x ∧ x ≤ 1 ∧ 0 ≤ w ∧ w ≤ x ∧
      w/x * 8 ≤ ((2:ℝ)^80)⁻¹ ∧ w*t*((2:ℝ)^80)⁻¹ = q ∧
      ∀ a k B : ℝ, 0 ≤ k → 0 ≤ B → a ≤ B*d*k → p*B ≤ 2^101*L → a*(x*t) ≤ k := by
  let c := 2^101*d*L
  have hd' : 0 < d := by linarith
  have hl' : 0 < L := by linarith
  have h1 : 1 ≤ c := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hd) hl
  have hc : 0 < c := by linarith
  let w := 2^80*q/t
  have h2 : w/c⁻¹ * 8 ≤ ((2:ℝ)^80)⁻¹ := by
    unfold w c
    rw [div_inv_eq_mul,← one_div]
    field_simp
    have hn : (2:ℝ)^266 * (d*q*L) ≤ 2^310 * d*q*L := by
      rw [← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by decide : 266 ≤ 310))
          hd'.le) hq.le) hl'.le
    have ee : (2:ℝ)^266 * (d*q*L) = 4*(2^261*q*d*L*8) := by
      rw [show 266 = 261+5 by rfl,pow_add]
      ring
    rw [ee] at hn
    linarith only [hn,hb,hp]
  refine ⟨c⁻¹,w,inv_pos.mpr hc,(inv_le_one₀ hc).mpr h1,
    by unfold w; positivity,?_,h2,?_,?_⟩
  · apply (div_le_one (inv_pos.mpr hc)).mp
    linarith [(inv_le_one₀ (show 0 < (2:ℝ)^80 by positivity)).mpr (by norm_num)]
  · unfold w
    field_simp
  intro a k B hk hB ha hbp
  apply (mul_le_mul_of_nonneg_right ha (mul_nonneg (inv_pos.mpr hc).le ht.le)).trans
  have he : t*B ≤ 2^101*L := (mul_le_mul_of_nonneg_right hm hB).trans hbp
  have hle : B * d * t ≤ c := by unfold c; linarith [mul_le_mul_of_nonneg_right he hd'.le]
  field_simp
  linarith [mul_le_mul_of_nonneg_right hle hk]

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

namespace Rank
variable {r : Rank α} {d : ℕ} {X Y S : Finset α}
lemma bounded_gain (hd : ∀ x, r {x} ≤ d) (S Y : Finset α) :
    r (Y ∪ S) ≤ r S + d*Y.card := by
  induction Y using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    have h := r.subm {x} (T ∪ S)
    rw [singleton_union] at h
    rw [insert_union,card_insert_of_notMem hx,Nat.mul_succ]
    have := hd x
    omega
lemma Gen.outside {T : Finset α} (h : (r.contract S).Gen T) :
    T ⊆ univ \ S := by
  intro x hx
  have he := h.supp hx
  rw [Rank.supp,contract_cl,empty_union] at he
  exact sdiff_subset_sdiff Subset.rfl (r.subset_cl S) he
lemma Gen.disjoint_core (h : (r.contract S).Gen Y) : Disjoint Y S :=
  disjoint_left.mpr fun x hx hs => (mem_sdiff.mp (h.outside hx)).2 hs
lemma Gen.price_size (h : (r.contract S).Gen Y) (hd : ∀ x, r {x} ≤ d) :
    r.gap S ≤ d*Y.card := by
  have he := bounded_gain hd S Y
  rw [show r (Y ∪ S) = r univ from (r.contract_full _ _).mp h.1] at he
  unfold gap
  omega
lemma gen_room {m : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d)
    (hh : ∀ x, r {x} ≤ d) (hz : r ∅ = 0)
    (hgen : ∀ E, r.Gen E → E.card ≤ m-1) :
    (r univ:ℝ)+1 ≤ 2^20 * (d:ℝ)*m := by
  obtain ⟨E,_,he⟩ := Full.extract (r := r) (X := univ) rfl
  have h1 := bounded_gain hh ∅ E
  rw [union_empty,show r E = r univ from he.1,hz,zero_add] at h1
  have h2 := Nat.mul_le_mul_left d (show E.card+1 ≤ m by have := hgen E he; omega)
  rw [Nat.mul_succ] at h2
  have h3 : (r univ:ℝ) + 1 ≤ d*(m:ℝ) :=
    by exact_mod_cast (show r univ + 1 ≤ d*m by omega)
  rw [mul_assoc]
  exact h3.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
end Rank
namespace Link
variable (l : Link α) {s : Scale} {r : Rank α} {S Y : Finset α}
lemma choose_board (hr : s.Room r) (hk : ∀ E, r.Gen E → l.K E)
    (hs : (r.restrict S).Strong (s.B l.p) S) (hg : (r.contract S).Gen Y) :
    ∃ b : Board α, b.l = l ∧ Disjoint Y b.f.M ∧
      (∀ E, b.f.r.Gen E → b.l.K (Y ∪ E)) ∧
      (∀ X, b.f.r.Full X → r.Full (X ∪ Y)) := by
  have hp := s.base_pos l.pos
  obtain ⟨u,M,hM,hm,hc,ht,hleg,hgen,hfull⟩ := Rank.dense_minor hp hs hg
  have htop : (r univ:ℝ) + 1 ≤ s.R := hr
  have h1 : u.Full M := hm.full hp
  have h2 : s.Room (u.restrict M) := by
    rw [Scale.Room,Rank.restrict_eval,univ_inter]
    exact (add_le_add_left (Nat.cast_le.mpr ((u.le_top _).trans ht)) _).trans hr
  have h3 : M.card*l.p ≤ s.R^8 := by
    have hc' : (M.card:ℝ) ≤ s.B l.p * (r univ:ℝ) := by exact_mod_cast hc
    apply (mul_le_mul_of_nonneg_right hc' l.pos.le).trans
    rw [mul_comm _ l.p,← mul_assoc,pow_succ s.R 7]
    exact mul_le_mul (s.coarse l.pos l.cap) (by linarith) (Nat.cast_nonneg _) (s.rp 7).le
  let f : FieldData α := ⟨s,u.restrict M,l.p,M,l.pos,l.cap,u.restrict_supp M,
    hm.restrict hp,h2,h3⟩
  have h4 : ∀ x ∈ M, l.K {x} := by
    intro x hx
    obtain ⟨E,he,hx⟩ := hleg x hx
    exact l.down (singleton_subset_iff.mpr hx) (hk E he)
  refine ⟨⟨l,f,rfl,h4⟩,rfl,Disjoint.mono_right hM hg.disjoint_core,?_,?_⟩
  · intro E hE
    exact hk _ (hgen E (Rank.gen_restrict h1 hE))
  · intro X hx
    change (u.restrict M).Full X at hx
    rw [Rank.Full,Rank.restrict_eval,Rank.restrict_eval,univ_inter] at hx
    have hfull' : u.Full X := (Rank.Full.mono (X := X ∩ M)
      (show u.Full (X ∩ M) from hx.trans h1) inter_subset_left)
    exact (hfull _ hfull').mono (by grind)
end Link

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

namespace Link
variable (l : Link α) {s : Scale} {r : Rank α} {S Y : Finset α}
lemma seed (hr : s.Room r) (hk : ∀ E, r.Gen E → l.K E)
    (hs : (r.restrict S).Strong (s.B l.p) S) (hg : (r.contract S).Gen Y)
    (hn : 1 ≤ Y.card) :
    pick l.t^Y.card * ((2:ℝ)^(80*Y.card))⁻¹ ≤
      l.b.mass (fun X => (r.Full X ∧ Y ⊆ X) ∧ l.K X) := by
  obtain ⟨b,he,hy,hleg,hfull⟩ := l.choose_board hr hk hs hg
  subst l
  rw [b.l.b.mass_congr (Q := fun X => Y ⊆ X ∧ (b.l.K X ∧ r.Full X))
    (fun X => by tauto),b.l.law_b.force]
  exact mul_le_mul_of_nonneg_left ((b.success hy hn hleg).trans (b.l.b.mono
    fun X hx => ⟨hx.1,hfull _ hx.2⟩)) (pow_nonneg b.l.bp.le _)
lemma no_seed (hr : s.Room r) (hk : ∀ E, r.Gen E → l.K E)
    (hs : (r.restrict S).Strong (s.B l.p) S) (hg : (r.contract S).Gen ∅) :
    1 ≤ 2 * l.b.mass (fun X => r.Full X ∧ l.K X) := by
  obtain ⟨b,he,_,_,hfull⟩ := l.choose_board hr hk hs hg
  subst l
  have h1 := b.f.not_full b.exposed
  have h2 := b.l.b.union (P := b.l.K) (Q := fun X => b.l.K X ∧ ¬b.f.r.Full X)
    (R := fun X => r.Full X ∧ b.l.K X) (by
      intro X hx
      by_cases hh : b.f.r.Full X
      · exact Or.inr ⟨by simpa using hfull X hh,hx⟩
      · exact Or.inl ⟨hx,hh⟩)
  rw [b.l.unit_b] at h2
  linarith
set_option maxRecDepth 8192 in
lemma cover {d : ℕ} (hr : s.Room r) (hk : ∀ E, r.Gen E → l.K E)
    (hd : 1 ≤ d) (hh : ∀ x, r {x} ≤ d) {q : ℝ} (hq : 0 < q)
    (hb : 2^310 * (d:ℝ) * q * Real.log s.R ≤ l.p) :
    1 ≤ 2*l.b.mass (fun X => r.Full X ∧ l.K X) ∨
    ∃ I : Finset (Finset α), ∅ ∉ I ∧ (∀ E, r.Gen E → ∃ T ∈ I, T ⊆ E) ∧
      (∑ T ∈ I, q^T.card) ≤ 2*l.b.mass (fun X => r.Full X ∧ l.K X) := by
  obtain ⟨S,hc,hs⟩ := r.split_core (s.B l.p)
  let I := grp ((r.contract S).Gen)
  by_cases hi : ∅ ∈ I
  · exact Or.inl (l.no_seed hr hk hs (mem_grp.mp hi))
  right
  refine ⟨I,hi,?_,?_⟩
  · intro E hE
    obtain ⟨T,ht,hg⟩ := Rank.Full.extract
      ((r.contract_full S E).mpr (hE.1.mono subset_union_left))
    exact ⟨T,mem_grp.mpr hg,ht⟩
  obtain ⟨x,w,hx,hx',hw,hw',hp,he,hmax⟩ :=
    budget_numbers hq (by exact_mod_cast hd : (1:ℝ) ≤ d) s.logs.le l.bp
      (by linarith [l.lo,pick_bottom l.tp.le l.tcap]) ((pick_top l.tp.le).trans l.hi) hb
  have hI : I ⊆ (univ \ S).powerset := fun Y hy =>
    mem_powerset.mpr (Rank.Gen.outside (mem_grp.mp hy))
  apply l.total_price hI hx hx' hw hw' hp he _ r.Full
  · exact fun Y hY => l.seed hr hk hs (mem_grp.mp hY)
      (card_pos.mpr (nonempty_iff_ne_empty.mpr (fun hh => hi (hh ▸ hY))))
  intro Y hy
  have hY : (r.contract S).Gen Y := mem_grp.mp hy
  have ha := hc.trans (Nat.mul_le_mul_left _ (hY.price_size hh))
  rw [← Nat.mul_assoc] at ha
  exact hmax _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast ha)
    (s.base_up l.pos l.cap)
end Link

end
end LegalLinks
