import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterLongParity
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterCofactorSkew

open scoped BigOperators
open Finset MvPolynomial
open GlynnAntiDiagonal (Edge perfect matchingSign)

namespace StarterSignedCoeff
noncomputable section
open Classical
variable {m : ℕ}

def toPair : Edge (m*2) ↪ Sym2 (Fin (m*2)) :=
  ⟨StarterLong.asPair (p:=m*2+1),StarterLong.asPair_inj⟩

def toPairs (M : Finset (Edge (m*2))) : Finset (Sym2 (Fin (m*2))) := M.map toPair

theorem arcs_toPairs (M : Finset (Edge (m*2))) :
    StarterLong.arcs (p:=m*2+1) (toPairs M)=M := by
  ext e
  rw [StarterLong.mem_arcs]
  change toPair e∈M.map toPair ↔ _
  simp

theorem toPairs_arcs (A : Finset (Sym2 (Fin (m*2)))) (h : StarterResearch.isStarter (m*2+1) A) :
    toPairs (StarterLong.arcs (p:=m*2+1) A)=A := by
  ext e
  constructor
  · rintro he
    obtain ⟨x,hx,rfl⟩ := mem_map.mp he
    exact StarterLong.mem_arcs.mp hx
  · intro he
    obtain ⟨x,y,ne,rfl⟩ := LecCross.sympair (h.1 e he)
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact mem_map.mpr ⟨⟨(x,y),lt⟩,StarterLong.mem_arcs.mpr he,rfl⟩
    · have he' : s(y,x)∈A := Sym2.eq_swap ▸ he
      exact mem_map.mpr ⟨⟨(y,x),gt⟩,StarterLong.mem_arcs.mpr he',Sym2.eq_swap⟩

theorem class_short (e : Edge (m*2)) :
    (StarterCofactor.edgeClass e).val+1=StarterLong.short (p:=m*2+1) m e := by
  let g := StarterCofactor.rawGap e
  have hb := StarterCofactor.gap_range e
  have hg : g=StarterLong.gap (p:=m*2+1) e := rfl
  change (min g (m*2+1-g)-1)+1 = _
  rw [StarterLong.short,← hg]
  by_cases h : m<g
  · rw [min_eq_right (by omega),if_pos h]
    omega
  · rw [min_eq_left (by omega),if_neg h]
    omega

def classIndex (M : Finset (Edge (m*2))) : Fin m→₀ℕ :=
  ∑ e∈M,Finsupp.single (StarterCofactor.edgeClass e) 1

def target : Fin m→₀ℕ := Finsupp.equivFunOnFinite.symm (fun _ => 1)

theorem classIndex_apply (M : Finset (Edge (m*2))) (i : Fin m) :
    classIndex M i = ∑ e∈M, if StarterCofactor.edgeClass e=i then 1 else 0 := by
  simp only [classIndex,Finset.sum_apply',Finsupp.single_apply]

theorem perfect_arcs (A : Finset (Sym2 (Fin (m*2)))) (h : StarterResearch.isStarter (m*2+1) A) :
    perfect (StarterLong.arcs (p:=m*2+1) A) := by
  intro i
  have hi : i∈(StarterLong.arcs (p:=m*2+1) A).biUnion StarterLong.endSet := by
    obtain ⟨g,hg,hig⟩ := h.2.2.1 i
    obtain ⟨a,b,ne,rfl⟩ := LecCross.sympair (h.1 g hg)
    rcases lt_or_gt_of_ne ne with hab|hab
    · exact mem_biUnion.mpr ⟨⟨(a,b),hab⟩,StarterLong.mem_arcs.mpr hg,(StarterLong.mem_endSet _ _).2 hig⟩
    · exact mem_biUnion.mpr ⟨⟨(b,a),hab⟩,StarterLong.mem_arcs.mpr
        (by change s(b,a)∈A; rwa [Sym2.eq_swap]),(StarterLong.mem_endSet _ _).2
        (by change i∈s(b,a); rwa [Sym2.eq_swap])⟩
  obtain ⟨e,he,hm⟩ := mem_biUnion.mp hi
  have ev : GlynnAntiDiagonal.incident e i := by
    simpa [StarterLong.endSet,GlynnAntiDiagonal.incident,eq_comm] using hm
  refine ⟨e,⟨he,ev⟩,?_⟩
  intro f ⟨hf,hv⟩
  by_contra neq
  have vv : i∈StarterLong.asPair f := by simpa [StarterLong.asPair,GlynnAntiDiagonal.incident,
    Sym2.mem_iff,eq_comm] using hv
  exact h.2.1 _ (StarterLong.mem_arcs.mp hf) _ (StarterLong.mem_arcs.mp he)
    (fun eq => neq (StarterLong.asPair_inj eq)) i ⟨vv,(StarterLong.mem_endSet _ _).mp hm⟩

theorem classIndex_arcs [Fact (m*2+1).Prime] (A : Finset (Sym2 (Fin (m*2))))
    (h : StarterResearch.isStarter (m*2+1) A) :
    classIndex (StarterLong.arcs (p:=m*2+1) A)=target := by
  ext i
  rw [classIndex_apply]
  change _ = 1
  have hi : i.val+1∈Icc 1 m := mem_Icc.mpr ⟨by omega,by have := i.isLt; omega⟩
  obtain ⟨e,he,eh⟩ := StarterLong.short_surj rfl h hi
  have ee : StarterCofactor.edgeClass e=i := by
    apply Fin.ext; have := class_short e; omega
  let g (f : Edge (m*2)) : ℕ := if StarterCofactor.edgeClass f=i then 1 else 0
  change (∑ f∈StarterLong.arcs (p:=m*2+1) A,g f) = 1
  calc
    _ = g e := by
      apply sum_eq_single_of_mem e he
      intro f hf hfne
      apply if_neg
      intro eg
      have cs := (class_short f).symm.trans (congrArg (fun z : Fin m => z.val+1) eg)
      exact hfne (StarterLong.short_inj h hf he (cs.trans eh.symm))
    _ = _ := by simp [g,ee]

theorem classIndex_exists (M : Finset (Edge (m*2))) (h : classIndex M=target) (i : Fin m) :
    ∃ e∈M,StarterCofactor.edgeClass e=i := by
  by_contra hc
  have hc' (e : Edge (m*2)) (he : e∈M) : StarterCofactor.edgeClass e≠i :=
    fun h => hc ⟨e,he,h⟩
  have e := congrArg (fun f : Fin m→₀ℕ => f i) h
  rw [classIndex_apply] at e
  change _=1 at e
  rw [sum_eq_zero (fun e he => if_neg (hc' e he))] at e
  omega

theorem toPairs_starter [Fact (m*2+1).Prime] (M : Finset (Edge (m*2))) (hM : perfect M)
    (hc : classIndex M=target) : StarterResearch.isStarter (m*2+1) (toPairs M) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨e,_,rfl⟩ := mem_map.mp hx
    exact fun h => e.prop.ne (Sym2.mk_isDiag_iff.mp h)
  · intro x hx y hy ne i ⟨ha,hb⟩
    obtain ⟨e,he,rfl⟩ := mem_map.mp hx
    obtain ⟨f,hf,rfl⟩ := mem_map.mp hy
    obtain ⟨g,_,uniq⟩ := hM i
    have hv (q : Edge (m*2)) : i ∈ toPair q ↔ GlynnAntiDiagonal.incident q i := by
      change i∈s(q.val.1,q.val.2) ↔ _
      simp [Sym2.mem_iff,GlynnAntiDiagonal.incident,eq_comm]
    have ee := uniq e ⟨he,(hv e).mp ha⟩
    have ff := uniq f ⟨hf,(hv f).mp hb⟩
    exact ne (congrArg toPair (ee.trans ff.symm))
  · intro v
    obtain ⟨e,⟨he,hv⟩,_⟩ := hM v
    exact ⟨toPair e,mem_map.mpr ⟨e,he,rfl⟩,by
      change v∈s(e.val.1,e.val.2)
      simpa [Sym2.mem_iff,GlynnAntiDiagonal.incident,eq_comm] using hv⟩
  · intro d hd
    have dv := ZMod.val_lt d
    have dp := ZMod.val_pos.mpr hd
    let a := min d.val (m*2+1-d.val)
    have ha : 1 ≤ a ∧ a ≤ m := by
      unfold a
      by_cases h : d.val ≤ m
      · rw [min_eq_left (by omega)]
        omega
      · rw [min_eq_right (by omega)]
        omega
    let i : Fin m := ⟨a-1,by omega⟩
    obtain ⟨e,he,hec⟩ := classIndex_exists M hc i
    have es : StarterLong.short (p:=m*2+1) m e=a := by
      have h := (class_short e).symm
      rw [hec] at h
      change _ = a-1+1 at h
      omega
    have dd := StarterLong.oriented_short (m:=m) (p:=m*2+1) e
    rw [es] at dd
    let x := (StarterLong.orient (p:=m*2+1) m e).1
    let y := (StarterLong.orient (p:=m*2+1) m e).2
    have mem : s(x,y)∈toPairs M := StarterLong.orient_mem (m:=m)
      ((arcs_toPairs M).symm ▸ he)
    have diff : (a:ZMod (m*2+1))=(x.val:ZMod (m*2+1))+1-((y.val:ZMod (m*2+1))+1) := by
      simpa [x,y,StarterSingle.nonzeroEmb,Nat.cast_add] using dd
    by_cases h : d.val ≤ m
    · have eq : (a:ZMod (m*2+1))=d := by
        dsimp [a]
        rw [min_eq_left (by omega),ZMod.natCast_zmod_val]
      exact ⟨x,y,mem,diff.symm.trans eq⟩
    · have eq : (a:ZMod (m*2+1))= -d := by
        dsimp [a]
        rw [min_eq_right (by omega),Nat.cast_sub dv.le,ZMod.natCast_self,zero_sub,ZMod.natCast_zmod_val]
      refine ⟨y,x,Sym2.eq_swap ▸ mem,?_⟩
      rw [← neg_sub,← diff,eq,neg_neg]


theorem cross_map_iff (P : Finset (Edge (m*2))) :
    (∃ a b c d : Fin (m*2), a<b ∧ b<c ∧ c<d ∧ s(a,c)∈P.map toPair ∧ s(b,d)∈P.map toPair) ↔
      GlynnAntiDiagonal.crossPair P := by
  constructor
  · rintro ⟨a,b,c,d,h₁,h₂,h₃,hac,hbd⟩
    obtain ⟨e,he,ec⟩ := mem_map.mp hac
    obtain ⟨f,hf,fd⟩ := mem_map.mp hbd
    let g : Edge (m*2) := ⟨(a,c),h₁.trans h₂⟩
    let k : Edge (m*2) := ⟨(b,d),h₂.trans h₃⟩
    have e' : e=g := toPair.injective ec
    have f' : f=k := toPair.injective fd
    exact ⟨g,e' ▸ he,k,f' ▸ hf,h₁,h₂,h₃⟩
  · rintro ⟨e,he,f,hf,h₁,h₂,h₃⟩
    exact ⟨e.val.1,f.val.1,e.val.2,f.val.2,h₁,h₂,h₃,mem_map.mpr ⟨e,he,rfl⟩,mem_map.mpr ⟨f,hf,rfl⟩⟩

theorem sign_toPairs (M : Finset (Edge (m*2))) :
    StarterResearch.starterSign (m*2+1) (toPairs M) = matchingSign (R:=ℤ) M := by
  unfold StarterResearch.starterSign matchingSign toPairs
  congr 1
  rw [Finset.powersetCard_map,Finset.filter_map,Finset.card_map]
  congr 1
  apply Finset.filter_congr
  intro P hP
  exact cross_map_iff P

def edgeSign {R : Type*} [CommRing R] (e : Edge (m*2)) : R :=
  if StarterCofactor.rawGap e ≤ m then 1 else -1

theorem prod_edgeSign {R : Type*} [CommRing R] (M : Finset (Edge (m*2))) :
    (∏ e∈M,edgeSign (R:=R) e) =
      (-1:R)^((M.filter (fun e => m<StarterCofactor.rawGap e)).card) := by
  unfold edgeSign
  have h (e : Edge (m*2)) :
      (if StarterCofactor.rawGap e ≤ m then (1:R) else -1) =
        if m<StarterCofactor.rawGap e then (-1:R) else 1 := by by_cases h:m<StarterCofactor.rawGap e <;> simp [h,not_le]
  simp_rw [h]
  rw [← prod_filter,prod_const]

theorem long_sign [Fact (m*2+1).Prime] {R : Type*} [CommRing R]
    (M : Finset (Edge (m*2))) (h : StarterResearch.isStarter (m*2+1) (toPairs M)) :
    (∏ e∈M,edgeSign (R:=R) e) = (-1:R)^(m*(m-1)/2) := by
  have hl := StarterLong.long_parity rfl h
  unfold StarterLong.longCount at hl
  rw [arcs_toPairs] at hl
  rw [prod_edgeSign,neg_one_pow_eq_pow_mod_two ((M.filter (fun e => m<StarterCofactor.rawGap e)).card),
    neg_one_pow_eq_pow_mod_two (m*(m-1)/2)]
  exact congrArg (fun n : ℕ => (-1:R)^n) hl

theorem edgeWeight_poly {R : Type*} [CommRing R] (e : Edge (m*2)) :
    StarterCofactor.edgeWeight (R:=MvPolynomial (Fin m) R) X e =
      monomial (Finsupp.single (StarterCofactor.edgeClass e) 1) (edgeSign (R:=R) e) := by
  unfold StarterCofactor.edgeWeight edgeSign
  by_cases h : StarterCofactor.rawGap e ≤ m <;> simp [h,MvPolynomial.X]

theorem term_coeff {R : Type*} [CommRing R] (M : Finset (Edge (m*2))) :
    (matchingSign (R:=MvPolynomial (Fin m) R) M *
      ∏ e∈M,StarterCofactor.edgeWeight (R:=MvPolynomial (Fin m) R) X e).coeff target =
        if classIndex M=target then matchingSign (R:=R) M * ∏ e∈M,edgeSign (R:=R) e else 0 := by
  have sg : matchingSign (R:=MvPolynomial (Fin m) R) M = C (matchingSign (R:=R) M) := by
    simp [matchingSign]
  have hm : (∏ e∈M,StarterCofactor.edgeWeight (R:=MvPolynomial (Fin m) R) X e) =
      monomial (classIndex M) (∏ e∈M,edgeSign (R:=R) e) := by
    unfold classIndex
    simp_rw [edgeWeight_poly]
    exact (monomial_sum_prod M _ _).symm
  rw [sg,hm,coeff_C_mul,coeff_monomial,mul_ite,mul_zero]

theorem signed_starter_as_coeff [Fact (m*2+1).Prime] :
    (GlynnAntiDiagonal.expansion
      (StarterCofactor.edgeWeight (R:=MvPolynomial (Fin m) (ZMod (m*2+1))) X)).coeff target =
       (-1:ZMod (m*2+1))^(m*(m-1)/2) * (StarterResearch.signedStarterCount (m*2+1):ZMod (m*2+1)) := by
  classical
  unfold GlynnAntiDiagonal.expansion
  rw [coeff_sum]
  simp_rw [term_coeff]
  rw [← sum_filter]
  unfold StarterResearch.signedStarterCount
  rw [Int.cast_sum,mul_sum]
  refine sum_bij (fun M _ => toPairs M) ?_ ?_ ?_ ?_
  · intro M h
    obtain ⟨hM,hc⟩ := mem_filter.mp h
    exact StarterResearch.mem_starters.mpr (toPairs_starter M (mem_filter.mp hM).2 hc)
  · intro A _ B _ h
    exact map_inj.mp h
  · intro A hA
    let h := StarterResearch.mem_starters.mp hA
    exact ⟨StarterLong.arcs (p:=m*2+1) A,mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,perfect_arcs A h⟩,classIndex_arcs A h⟩,toPairs_arcs A h⟩
  · intro M h
    obtain ⟨hM,hc⟩ := mem_filter.mp h
    have hs := toPairs_starter M (mem_filter.mp hM).2 hc
    have hsg := sign_toPairs M
    have hsc : (StarterResearch.starterSign (m*2+1) (toPairs M):ZMod (m*2+1)) =
        matchingSign (R:=ZMod (m*2+1)) M := by
      rw [hsg]
      simp [matchingSign]
    rw [hsc,long_sign M hs]
    exact mul_comm _ _


end
end StarterSignedCoeff
