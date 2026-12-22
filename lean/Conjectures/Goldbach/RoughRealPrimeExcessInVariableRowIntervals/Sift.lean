import Conjectures.Goldbach.RoughRealPrimeExcessInVariableRowIntervals.Core

noncomputable section
open Finset
open scoped Classical
namespace PEx

variable {N : ℕ} {z : ℝ} {F : Finset ℕ} {l h : ℕ → ℕ}
private lemma large {d q p:ℕ} (hd:d ∈ D N z) (hq:q ∈ Q N d)
    (hp:p∈(d*q).primeFactors) : p≤q := by
  rw [RR.split_pf (mem_filter.mp hd).2.1.ne_zero (mem_filter.mp hq).2.1,mem_insert] at hp
  exact hp.elim (fun he=>he.le) (fun hm=>((mem_filter.mp hq).2.2.2 p hm).le)

theorem end_le (hF:F ⊆ D N z) :
    (∑ d ∈ F, ((edge N l h d).card:ℝ)) ≤
    (((range N).filter (fun n:ℕ => (N:ℝ)<(n:ℝ)+RR.gap N)).card:ℝ) := by
  simp only [← Nat.cast_sum,←card_sigma,Nat.cast_le]
  apply card_le_card_of_injOn (fun a : Σ _ : ℕ, ℕ => a.1 * a.2)
  · intro a ha
    obtain ⟨hi,hc⟩ := mem_filter.mp (mem_sigma.mp ha).2
    exact mem_filter.mpr ⟨mem_range.mpr (mem_filter.mp (mem_filter.mp hi).1).2.2.1,hc⟩
  · rintro ⟨d,q⟩ ha ⟨e,p⟩ hb heq
    change d*q = e*p at heq
    have hd : d ∈ D N z := hF (mem_sigma.mp ha).1
    have he : e ∈ D N z := hF (mem_sigma.mp hb).1
    have hq : q ∈ Q N d := (mem_filter.mp (mem_filter.mp (mem_sigma.mp ha).2).1).1
    have hp : p ∈ Q N e := (mem_filter.mp (mem_filter.mp (mem_sigma.mp hb).2).1).1
    have hqp := (mem_filter.mp hq).2.1
    have hpp := (mem_filter.mp hp).2.1
    have hqp' : q=p := le_antisymm
      (large he hp (by rw [←heq,RR.split_pf (mem_filter.mp hd).2.1.ne_zero hqp]
                       exact mem_insert_self ..))
      (large hd hq (by rw [heq,RR.split_pf (mem_filter.mp he).2.1.ne_zero hpp]
                       exact mem_insert_self ..))
    subst p
    obtain rfl := Nat.eq_of_mul_eq_mul_right hqp.pos heq
    rfl

theorem sift {a g δ:ℝ} (ha:0<a) (ha':a<1/4) (hg:0<g) (hg':g<1/4) (hδ:0<δ) :
    ∃ M:ℕ, ∀ N:ℕ, M≤N → 4≤N → Even N → ∀ z:ℝ, (N:ℝ)^a ≤ z →
    ∀ (l h:ℕ → ℕ) (F:Finset ℕ), F ⊆ D N z → (∀ d ∈ F, (Q N d).Nonempty) →
    Real.log N / RR.S N * (∑ d∈F,∑ q∈core N l h d,RR.H g N (N-d*q)) ≤
      (1/g+δ)*(∑ d∈F,((I N l h d).card:ℝ))+δ*N/Real.log N := by
  obtain ⟨M,hM⟩:=Conjectures.Goldbach.RoughVariablePrimeRowsSieve
    Conjectures.Goldbach.RoughFixedRadiusSieveRectangle a g ha ha' hg hg' δ hδ
  refine ⟨M,?_⟩
  intro N hN hn he z hz l h F hF hne
  let u:=fun d=>RR.bot (core N l h d)
  let v:=fun d=>RR.top (core N l h d)
  have hw : ∀ d∈F, row a N d ∧ 0≤(1:ℝ) ∧ (1:ℝ)≤1 ∧
      ∀ q∈RR.Q u v d,box a N q ∧ ((d*q:ℕ):ℝ)+RR.gap N≤N := by
    intro d hd
    obtain ⟨q,hq⟩ := hne d hd
    refine ⟨(geom hn hz (hF hd) hq).1,zero_le_one,le_rfl,?_⟩
    rw [show RR.Q u v d = core N l h d from span_eq N d l h]
    intro p hp
    obtain ⟨hi,hc⟩ := mem_filter.mp hp
    exact ⟨(geom hn hz (hF hd) (mem_filter.mp hi).1).2,hc⟩
  have main : Real.log N / RR.S N *
      (∑ d∈F,(1:ℝ)*∑ q∈RR.Q u v d,RR.H g N (N-d*q)) ≤
      (1/g+δ)*(∑ d∈F,(1:ℝ)*((RR.Q u v d).card:ℝ))+δ*N/Real.log N :=
    hM N hN he F u v (fun _=>1) hw
  simp only [one_mul,u,v,span_eq] at main
  exact main.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (sum_le_sum fun d _ => Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (by positivity)) _)
