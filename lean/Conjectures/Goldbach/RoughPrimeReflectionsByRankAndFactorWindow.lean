import Mathlib
import Conjectures.Goldbach.RoughFixedRadiusSieveRectangle
import Conjectures.Goldbach.RoughVariablePrimeRowsSieve

/-!
SPDX-License-Identifier: Apache-2.0
Prime reflections in a squarefree factor window.
Split off the largest prime. The remaining factors index disjoint prime
intervals, to which the verified rectangle and variable-row sieves apply.
-/

noncomputable section
namespace RR
open Finset
open scoped Classical
def C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
def S (N:ℕ) := 2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))
def D (N T:ℕ) := (Icc 1 T).filter (fun d => Squarefree d ∧ d.Coprime N)
def ψ (d:ℕ) := ∏ p ∈ d.primeFactors, ((p:ℝ)-2)
def Z (N T:ℕ) := ∑ k ∈ D N T, (ψ k)⁻¹
def H (g:ℝ) (N m:ℕ) :=
  let R := ⌊(N:ℝ)^g⌋₊
  let c := fun d : ℕ => (ArithmeticFunction.moebius d:ℝ)*(d.totient:ℝ)/Z N R *
    ∑ k ∈ (D N R).filter (fun k => d ∣ k), (ψ k)⁻¹
  (∑ d ∈ (D N R).filter (fun d => d ∣ m), c d)^2
def E (N:ℕ) (u v:ℝ) (J:Finset ℕ) := (Ico 2 N).filter (fun n : ℕ =>
  Squarefree n ∧ n.primeFactors.card ∈ J ∧
  ∀ p : ℕ, p ∈ n.primeFactors → u ≤ (p:ℝ) ∧ (p:ℝ) ≤ v)
def Good (u v:ℝ) (J:Finset ℕ) (d q:ℕ) : Prop :=
  2≤d ∧ Squarefree d ∧ d.primeFactors.card+1 ∈ J ∧
  (∀p∈d.primeFactors,u≤(p:ℝ) ∧ (p:ℝ)≤v ∧ p<q) ∧ q.Prime ∧ u≤(q:ℝ) ∧ (q:ℝ)≤v
def gap (N:ℕ) := (N:ℝ)/(Real.log N)^3
def box (N d:ℕ) := (N:ℝ)^(3/20:ℝ)≤d ∧ (d:ℝ)≤(N:ℝ)^(1-(3/20:ℝ))
def row (N d:ℕ) := box N d ∧ (N:ℝ)^(3/20:ℝ)≤(d.minFac:ℝ)
def Q (l h:ℕ→ℕ) (d:ℕ) := (Icc (l d) (h d)).filter Nat.Prime
end RR
end

noncomputable section
namespace RR
open Finset

lemma split_pf {d q : ℕ} (hd:d≠0) (hq:q.Prime) :
    (d*q).primeFactors = insert q d.primeFactors := by
  rw [Nat.primeFactors_mul hd hq.ne_zero,hq.primeFactors,union_comm,singleton_union]

theorem split_n {N n:ℕ} {u v:ℝ} {J:Finset ℕ} (hj:∀j∈J,2≤j) (hn:n∈E N u v J) :
    ∃ d q:ℕ, Good u v J d q ∧ d*q=n := by
  obtain ⟨hi,hs,hj',hw⟩:=mem_filter.mp hn
  have hcard:=hj _ hj'
  have hn':n.primeFactors.Nonempty:=card_pos.mp (by omega)
  let q:=n.primeFactors.max' hn'
  have hq:q∈n.primeFactors:=max'_mem _ _
  obtain ⟨hp,hdiv,_⟩:=Nat.mem_primeFactors.mp hq
  let d:=n/q
  have he:d*q=n:=Nat.div_mul_cancel hdiv
  have hd:d≠0:=by intro e;rw [e,zero_mul] at he;exact hs.ne_zero he.symm
  have ht:n.primeFactors=insert q d.primeFactors:=he ▸ split_pf hd hp
  have hh:Squarefree (d*q):=he.symm ▸ hs
  obtain ⟨hco,hsd,_⟩:=Nat.squarefree_mul_iff.mp hh
  have hnot:q∉d.primeFactors:=fun h=> (hp.coprime_iff_not_dvd.mp hco.symm) (Nat.mem_primeFactors.mp h).2.1
  rw [ht,card_insert_of_notMem hnot] at hj' hcard
  have hdp:d.primeFactors.Nonempty:=card_pos.mp (by omega)
  have hd2:2≤d:=Nat.nonempty_primeFactors.mp hdp
  refine ⟨d,q,⟨hd2,hsd,hj',?_,hp,hw q hq⟩,he⟩
  intro p h
  have hmem:p∈n.primeFactors:=ht.symm ▸ mem_insert_of_mem h
  refine ⟨(hw p hmem).1,(hw p hmem).2,lt_of_le_of_ne (le_max' _ _ hmem) ?_⟩
  rintro rfl
  exact hnot h

theorem join_n {N d q:ℕ} {u v:ℝ} {J:Finset ℕ} (h:Good u v J d q) (hlt:d*q<N) :
    d*q∈E N u v J := by
  obtain ⟨hd,hs,hj,hw,hq,hlo,hhi⟩:=h
  have hnot:q∉d.primeFactors:=fun hm=>lt_irrefl _ (hw q hm).2.2
  have hco:d.Coprime q:=(hq.coprime_iff_not_dvd.mpr fun ht=>hnot
    (Nat.mem_primeFactors.mpr ⟨hq,ht,hs.ne_zero⟩)).symm
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hd.trans (Nat.le_mul_of_pos_right _ hq.pos),hlt⟩,
    Nat.squarefree_mul_iff.mpr ⟨hco,hs,hq.squarefree⟩,?_,?_⟩
  · rw [split_pf hs.ne_zero hq,card_insert_of_notMem hnot];exact hj
  · intro p hp
    rw [split_pf hs.ne_zero hq,mem_insert] at hp
    rcases hp with rfl | hp
    · exact ⟨hlo,hhi⟩
    · exact ⟨(hw p hp).1,(hw p hp).2.1⟩

lemma factor_max {d q p:ℕ} {u v:ℝ} {J:Finset ℕ} (h:Good u v J d q)
    (hp:p∈(d*q).primeFactors) : p≤q := by
  rw [split_pf h.2.1.ne_zero h.2.2.2.2.1,mem_insert] at hp
  exact hp.elim (fun he=>he.le) (fun hm=>(h.2.2.2.1 p hm).2.2.le)

theorem uniq {d q e p:ℕ} {u v:ℝ} {J:Finset ℕ} (h:Good u v J d q) (k:Good u v J e p)
    (eq:d*q=e*p) : d=e ∧ q=p := by
  have hq:=h.2.2.2.2.1
  have hp:=k.2.2.2.2.1
  have he:q=p:=le_antisymm
    (factor_max k (by rw [←eq,split_pf h.2.1.ne_zero hq];exact mem_insert_self ..))
    (factor_max h (by rw [eq,split_pf k.2.1.ne_zero hp];exact mem_insert_self ..))
  subst p
  exact ⟨Nat.eq_of_mul_eq_mul_right hq.pos eq,rfl⟩

end RR
end

noncomputable section
namespace RR
open Finset

theorem geom {N d q:ℕ} {u v:ℝ} {J:Finset ℕ} (hN:4≤N) (hu:(N:ℝ)^(3/20:ℝ)≤u)
    (h:Good u v J d q) (hlt:d*q<N) : row N d ∧ box N q := by
  obtain ⟨hd,hs,_,hw,hp,hlo,_⟩:=h
  have hm:d.minFac ∈ d.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd d,hs.ne_zero⟩
  have hmin:=hu.trans (hw _ hm).1
  have hd' : (N:ℝ)^(3/20:ℝ)≤(d:ℝ):=hmin.trans (Nat.cast_le.mpr
    (Nat.le_of_dvd (by omega) (Nat.minFac_dvd d)))
  have hq:=hu.trans hlo
  have hmul:(d:ℝ)*(q:ℝ)≤N:=by exact_mod_cast hlt.le
  have hn:0<(N:ℝ):=by positivity
  have upper (a b:ℝ) (ha:0≤a) (hb:(N:ℝ)^(3/20:ℝ)≤b) (hab:a*b≤(N:ℝ)) :
      a≤(N:ℝ)^(1-(3/20:ℝ)) := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hn (3/20:ℝ))
    rw [←Real.rpow_add hn,sub_add_cancel,Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left hb ha).trans hab
  exact ⟨⟨⟨hd',upper _ _ (by positivity) hq hmul⟩,hmin⟩,
    hq,upper _ _ (by positivity) hd' (by rwa [mul_comm])⟩

end RR
end

noncomputable section
namespace RR
open Finset
open scoped Classical
open ChenG3SwitchedUpper

theorem weight_one {N m:ℕ} {g:ℝ} (hN:4≤N) (he:Even N) (hg:0<g) (hp:m.Prime)
    (hm:(N:ℝ)^g < (m:ℝ)) : H g N m=1 := by
  obtain ⟨x,hx⟩ := he
  subst N
  let R := ⌊((x+x:ℕ):ℝ)^g⌋₊
  have hR : 1 ≤ R := Nat.le_floor (by simpa only [Nat.cast_one] using (Real.one_le_rpow
    (by exact_mod_cast (show 1 ≤ x+x by omega)) hg.le))
  have hr : R < m := Nat.floor_lt (by positivity) |>.mpr hm
  have hd : (Dset (x+x) R).filter (fun d => d ∣ m) = {1} := by
    ext d
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hd, hdiv⟩
      have hle := (mem_Dset_iff.mp hd).2.1
      exact (hp.eq_one_or_self_of_dvd d hdiv).resolve_right (by omega)
    · rintro rfl
      exact ⟨one_mem_Dset hR, one_dvd _⟩
  change (∑ d ∈ (Dset (x+x) R).filter (fun d => d ∣ m), lambda (x+x) R d)^2 = 1
  rw [hd, sum_singleton, lambda_one hR, one_pow]

theorem series_min : ∃ c:ℝ,0<c ∧ ∀N:ℕ, c ≤ S N := by
  have hC : C = PrimeSimplex.universalFactor := PrimeSimplex.const_factor
  have h : 0 < C := hC.symm ▸ PrimeSimplex.uf_pos
  refine ⟨2*C, by positivity, fun N => ?_⟩
  exact le_mul_of_one_le_right (by positivity) (PrimeSimplex.divisor_one_le N)

end RR
end

noncomputable section
namespace RR
open Finset Filter

theorem ends {c ε:ℝ} (hc:0<c) (he:0<ε) : ∃ M:ℕ, ∀ N:ℕ, M≤N →
    (N:ℝ)^(1/4:ℝ)<gap N ∧ ∀ A:Finset ℕ, (∀ n∈A,n<N) →
    Real.log N * ((A.filter (fun n:ℕ => (N:ℝ)<(n:ℝ)+gap N)).card:ℝ) ≤ c * (ε*N/Real.log N) := by
  have ht : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsmall := (isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ) (by norm_num : (0:ℝ)<3/4)).bound
    (by norm_num : (0:ℝ)<1/2)
  apply eventually_atTop.mp
  filter_upwards [ht.eventually hsmall, ht.eventually (eventually_gt_atTop 0),
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_gt_atTop (1/(c*ε)))] with N hs hn hl
  change 0<(N:ℝ) at hn
  change 1/(c*ε)<Real.log N at hl
  have hl0 : 0<Real.log N := lt_trans (by positivity) hl
  constructor
  · change ‖Real.log N ^ ((3:ℕ):ℝ)‖ ≤ (1/2:ℝ) * ‖(N:ℝ)^(3/4:ℝ)‖ at hs
    rw [Real.rpow_natCast, Real.norm_eq_abs, abs_of_pos (by positivity), Real.norm_eq_abs,
      abs_of_pos (by positivity)] at hs
    unfold gap
    rw [lt_div_iff₀ (by positivity)]
    calc
      _ < (N:ℝ)^(1/4:ℝ) * (N:ℝ)^(3/4:ℝ) :=
        mul_lt_mul_of_pos_left (by linarith [show 0<(N:ℝ)^(3/4:ℝ) by positivity]) (by positivity)
      _ = (N:ℝ) := by rw [← Real.rpow_add hn]; norm_num
  · intro A hA
    have hcard : (A.filter (fun n:ℕ => (N:ℝ)<(n:ℝ)+gap N)).card ≤ (Icc 1 ⌊gap N⌋₊).card := by
      refine card_le_card_of_injOn (fun n => N-n) ?_ ?_
      · intro n h
        obtain ⟨ha,hb⟩ := mem_filter.mp h
        have hlt := hA n ha
        refine mem_Icc.mpr ⟨Nat.sub_pos_of_lt hlt, Nat.le_floor ?_⟩
        rw [Nat.cast_sub hlt.le]
        linarith
      · intro n hn m hm e
        have h₁ := hA n (mem_filter.mp hn).1
        have h₂ := hA m (mem_filter.mp hm).1
        change N-n=N-m at e
        omega
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
    refine (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hcard).trans
      (Nat.floor_le (by unfold gap; positivity))) hl0.le).trans ?_
    have hL := (div_lt_iff₀ (mul_pos hc he)).mp hl
    unfold gap
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hL.le hn.le]

end RR
end

noncomputable section
namespace RR

theorem assemble {L X c s e a h b y g:ℝ} (hl:0 < L) (hx:0 ≤ X) (hc:0 < c) (hs:c ≤ s)
    (he:0 < e) (_ha:0 ≤ a) (hh:h ≤ y+b) (hb:L*b ≤ c*(e/2*X/L)) (hg:g=1/(4+e/2))
    (hi:L/s*y ≤ (1/g+e/2)*a+e/2*X/L) : L*h ≤ s*((4+e)*a+e*X/L) := by
  rw [hg,one_div_one_div,show (4:ℝ)+e/2+e/2=4+e by ring,div_mul_eq_mul_div] at hi
  have hy:=(div_le_iff₀ (hc.trans_le hs)).mp hi
  have hb':=hb.trans (mul_le_mul_of_nonneg_right hs (by positivity))
  refine (mul_le_mul_of_nonneg_left hh hl.le).trans ?_
  rw [mul_add]
  exact (add_le_add hy hb').trans_eq (by ring)

theorem exponent {e:ℝ} (he:0 < e) : 0 < (1:ℝ)/(4+e/2) ∧ (1:ℝ)/(4+e/2) < 1/4 :=
  ⟨by positivity,one_div_lt_one_div_of_lt (by norm_num) (by linarith)⟩

end RR
end

noncomputable section
namespace RR
open Finset
open scoped Classical
def core (N:ℕ) (u v:ℝ) (J:Finset ℕ) :=
  (E N u v J).filter fun n : ℕ => (n:ℝ)+gap N≤N
def qs (N:ℕ) (u v:ℝ) (J:Finset ℕ) (d:ℕ) :=
  (range N).filter fun q => Good u v J d q ∧ d*q<N ∧ ((d*q:ℕ):ℝ)+gap N≤N
def rows (N:ℕ) (u v:ℝ) (J:Finset ℕ) :=
  (range N).filter fun d => (qs N u v J d).Nonempty
def bot (s:Finset ℕ) := if h:s.Nonempty then s.min' h else 0
def top (s:Finset ℕ) := if h:s.Nonempty then s.max' h else 0
theorem interval {N d:ℕ} {u v:ℝ} {J:Finset ℕ} (hd:d∈rows N u v J) :
    Q (fun e => bot (qs N u v J e)) (fun e => top (qs N u v J e)) d = qs N u v J d := by
  have hn:=(mem_filter.mp hd).2
  simp only [Q,bot,top,dite_eq_left hn]
  ext q
  rw [mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨hl,hh⟩,hp⟩
    obtain ⟨_,⟨h1,h2,h3,h4,_,h5,_⟩,_⟩:=mem_filter.mp (min'_mem _ hn)
    obtain ⟨hN,hG,hlt,hc⟩:=mem_filter.mp (max'_mem _ hn)
    have hmul:=Nat.mul_le_mul_left d hh
    refine mem_filter.mpr ⟨mem_range.mpr (hh.trans_lt (mem_range.mp hN)),
      ⟨h1,h2,h3,?_,hp,h5.trans (Nat.cast_le.mpr hl),(Nat.cast_le.mpr hh).trans hG.2.2.2.2.2.2⟩,
      hmul.trans_lt hlt, (add_le_add_left (Nat.cast_le.mpr hmul) _).trans hc⟩
    intro p h
    obtain ⟨a,b,c⟩:=h4 p h
    exact ⟨a,b,c.trans_le hl⟩
  · intro h
    exact ⟨⟨min'_le _ q h, le_max' _ q h⟩,(mem_filter.mp h).2.1.2.2.2.2.1⟩

theorem by_rows {N:ℕ} {u v:ℝ} {J:Finset ℕ} (hj:∀j∈J,2≤j) (f:ℕ→ℝ) :
    (∑ d∈rows N u v J, ∑ q∈qs N u v J d,f (d*q)) = ∑ n∈core N u v J, f n := by
  rw [sum_sigma']
  apply sum_bij (fun a _ => a.1 * a.2)
  · intro a ha
    obtain ⟨_,hg,hn,hc⟩:=mem_filter.mp (mem_sigma.mp ha).2
    exact mem_filter.mpr ⟨join_n hg hn,hc⟩
  · rintro ⟨d,q⟩ ha ⟨e,p⟩ hb h
    obtain ⟨rfl,rfl⟩:=uniq (mem_filter.mp (mem_sigma.mp ha).2).2.1
      (mem_filter.mp (mem_sigma.mp hb).2).2.1 h
    rfl
  · intro n hn
    obtain ⟨he,hc⟩:=mem_filter.mp hn
    obtain ⟨d,q,hg,rfl⟩:=split_n hj he
    have hlt:=(mem_Ico.mp (mem_filter.mp he).1).2
    have h1:d*q≥d:=Nat.le_mul_of_pos_right d hg.2.2.2.2.1.pos
    have h2:d*q≥q:=Nat.le_mul_of_pos_left q (by have:=hg.1;omega)
    have hq:q∈qs N u v J d:=mem_filter.mpr ⟨mem_range.mpr (h2.trans_lt hlt),hg,hlt,hc⟩
    exact ⟨⟨d,q⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (h1.trans_lt hlt),q,hq⟩,hq⟩,rfl⟩
  · intros; rfl
end RR
end

noncomputable section
namespace RR
open Finset
open scoped Classical
theorem sift {g δ:ℝ} (hg:0<g) (hg':g<1/4) (hδ:0<δ) :
    ∃ M:ℕ, ∀ N:ℕ, M≤N → 4≤N → Even N → ∀ (u v:ℝ) (J:Finset ℕ),
    (N:ℝ)^(3/20:ℝ)≤u → (∀j∈J,2≤j) →
    Real.log N / S N * (∑ n∈core N u v J,H g N (N-n)) ≤
      (1/g+δ)*((E N u v J).card:ℝ)+δ*N/Real.log N := by
  obtain ⟨M,hM⟩:=Conjectures.Goldbach.RoughVariablePrimeRowsSieve
    Conjectures.Goldbach.RoughFixedRadiusSieveRectangle (3/20) g (by norm_num) (by norm_num) hg hg' δ hδ
  refine ⟨M,?_⟩
  intro N hN hn he u v J hu hj
  let F:=rows N u v J
  let l:=fun d=>bot (qs N u v J d)
  let z:=fun d=>top (qs N u v J d)
  have hw : ∀ d∈F, row N d ∧ 0≤(1:ℝ) ∧ (1:ℝ)≤1 ∧
      ∀ q∈Q l z d,box N q ∧ ((d*q:ℕ):ℝ)+gap N≤N := by
    intro d hd
    obtain ⟨q,hq⟩:=(mem_filter.mp hd).2
    obtain ⟨_,ha,hb,_⟩:=mem_filter.mp hq
    refine ⟨(geom hn hu ha hb).1,zero_le_one,le_rfl,?_⟩
    change ∀ p∈Q (fun e => bot (qs N u v J e)) (fun e => top (qs N u v J e)) d,_
    rw [interval hd]
    intro p hp
    obtain ⟨_,ha,hb,hc⟩:=mem_filter.mp hp
    exact ⟨(geom hn hu ha hb).2,hc⟩
  have main : Real.log N / S N *
      (∑ d∈F,(1:ℝ)*∑ q∈Q l z d,H g N (N-d*q)) ≤
      (1/g+δ)*(∑ d∈F,(1:ℝ)*((Q l z d).card:ℝ))+δ*N/Real.log N :=
    hM N hN he F l z (fun _=>1) hw
  have tr (f:ℕ→ℝ) : (∑ d∈F, ∑ q∈Q l z d,f (d*q)) = ∑ n∈core N u v J, f n := by
    refine Eq.trans ?_ (by_rows hj f)
    refine sum_congr rfl fun d hd => ?_
    rw [show Q l z d=qs N u v J d from interval hd]
  have ht:=tr (fun _=>1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at ht
  simp only [one_mul] at main
  rw [tr (fun n=>H g N (N-n)),ht] at main
  exact main.trans (add_le_add_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (card_le_card (filter_subset _ _))) (by positivity)) _)
end RR
end

noncomputable section
namespace RR
open Finset
open scoped Classical

theorem hits {N:ℕ} {u v g:ℝ} {J:Finset ℕ} (hn:4≤N) (he:Even N) (hg:0<g) (hg':g<1/4)
    (hgap:(N:ℝ)^(1/4:ℝ)<gap N) :
    (((E N u v J).filter (fun n => (N-n).Prime)).card:ℝ) ≤ (∑ n∈core N u v J,H g N (N-n)) +
    (((E N u v J).filter (fun n:ℕ => (N:ℝ)<(n:ℝ)+gap N)).card:ℝ) := by
  unfold core
  rw [← sum_boole, ← sum_boole, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun n h => ?_
  by_cases hsmall : (n:ℝ)+gap N ≤ N
  · rw [ite_eq_left hsmall, ite_eq_right (not_lt.mpr hsmall), add_zero]
    split
    next hp =>
      have hlt := (mem_Ico.mp (mem_filter.mp h).1).2
      have hgN : (N:ℝ)^g < ((N-n:ℕ):ℝ) := by
        rw [Nat.cast_sub hlt.le]
        refine (Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast (show 1 ≤ N by omega)) hg'.le).trans_lt ?_
        linarith
      exact (weight_one hn he hg hp hgN).ge
    next => unfold H; exact sq_nonneg _
  · rw [ite_eq_right hsmall, ite_eq_left (lt_of_not_ge hsmall), zero_add]
    split <;> simp

end RR
end

open RR Finset in
theorem Conjectures.Goldbach.RoughPrimeReflectionsByRankAndFactorWindow : (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let S := fun N : ℕ => 2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, 4 ≤ M ∧ ∀ N ≥ M, Even N →
    ∀ (u v : ℝ) (J : Finset ℕ), (N:ℝ) ^ (3/20:ℝ) ≤ u → u ≤ v →
    (∀ j ∈ J, 2 ≤ j) →
    let L := Real.log (N:ℝ)
    let E : Finset ℕ := (Finset.Ico 2 N).filter (fun n : ℕ =>
      Squarefree n ∧ n.primeFactors.card ∈ J ∧
      ∀ p : ℕ, p ∈ n.primeFactors → u ≤ (p:ℝ) ∧ (p:ℝ) ≤ v)
    L * ((E.filter (fun n => (N-n).Prime)).card:ℝ) ≤
      S N * ((4+ε)*(E.card:ℝ) + ε*(N:ℝ)/L)) := by
  classical
  intro C₀ S₀ ε hε
  have hδ:0<ε/2:=by positivity
  obtain ⟨hg,hg'⟩:=exponent hε
  obtain ⟨c,hc,hs⟩:=series_min
  obtain ⟨A,hA⟩:=ends hc hδ
  obtain ⟨B,hB⟩:=sift hg hg' hδ
  refine ⟨max 4 (max A B),le_max_left _ _,?_⟩
  intro N hN he u v J hu _hv hj L T
  have hn:4≤N:=by omega
  have hl:0<Real.log N:=Real.log_pos (by exact_mod_cast (show 1<N by omega))
  obtain ⟨hgap,hb⟩:=hA N (by omega)
  have htail:=hb (RR.E N u v J) (fun _ h => (mem_Ico.mp (mem_filter.mp h).1).2)
  have hi:=hB N (by omega) hn he u v J hu hj
  exact assemble hl (Nat.cast_nonneg N) hc (hs N) hε (Nat.cast_nonneg _)
    (hits (u:=u) (v:=v) (J:=J) hn he hg hg' hgap) htail rfl hi
