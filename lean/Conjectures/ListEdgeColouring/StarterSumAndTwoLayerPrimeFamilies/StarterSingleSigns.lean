import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterSigns
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterSingleLayer

open scoped Classical BigOperators
open Finset
open StarterResearch

namespace StarterSingle

variable {p : ℕ} [Fact p.Prime]

noncomputable def rankRotate (t : ZMod p) : Equiv.Perm (Fin (p+1)) :=
  (singleEquiv p).trans ((vertexTranslate t).trans (singleEquiv p).symm)

theorem rankRotate_spec (t : ZMod p) (i : Fin (p+1)) :
    singleOrder p (rankRotate t i) = vertexTranslate t (singleOrder p i) := by
  change singleEquiv p (rankRotate t i) = vertexTranslate t (singleEquiv p i)
  simp [rankRotate]

theorem rankRotate_add (t u : ZMod p) :
    rankRotate (t+u) = rankRotate t * rankRotate u := by
  apply Equiv.ext
  intro i
  apply (singleOrder p).injective
  simp only [Equiv.Perm.mul_apply,rankRotate_spec]
  cases (singleOrder p i) <;> simp [add_assoc]

theorem rankRotate_zero : rankRotate (0:ZMod p) = 1 := by
  apply Equiv.ext
  intro i
  apply (singleOrder p).injective
  simp only [Equiv.Perm.one_apply,rankRotate_spec]
  cases (singleOrder p i) <;> simp

theorem rankRotate_pow (t : ZMod p) (n : ℕ) : (rankRotate t)^n = rankRotate (n • t) := by
  induction n with
  | zero => rw [zero_nsmul,pow_zero,rankRotate_zero]
  | succ n hn => rw [pow_succ,hn,succ_nsmul,rankRotate_add]

theorem rankRotate_unit_sign (hp : Odd p) (t : ZMod p) :
    (Equiv.Perm.sign (rankRotate t) : ℤ) = 1 := by
  apply sign_of_odd_order _ hp
  rw [rankRotate_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,rankRotate_zero]

theorem zval_equiv (i : Fin p) : (ZMod.finEquiv p i).val=i.val := by
  cases p with
  | zero => exact Fin.elim0 i
  | succ p => rfl

theorem rankRotate_values (t : ZMod p) (i : Fin (p+1)) :
    (rankRotate t i).val = if i.val < p then (i.val+t.val) % p else i.val := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have h : rankRotate t (Fin.last p) = Fin.last p := by
      apply (singleOrder p).injective
      simp [rankRotate_spec]
    simp [h]
  · let k := (ZMod.finEquiv p).symm (t + ZMod.finEquiv p j)
    have h : rankRotate t j.castSucc=k.castSucc := by
      apply (singleOrder p).injective
      simp [rankRotate_spec,k]
    have hk := zval_equiv k
    simp only [k,RingEquiv.apply_symm_apply,ZMod.val_add,zval_equiv] at hk
    simp only [h,Fin.val_castSucc,j.isLt,ite_eq_left]
    exact hk.symm.trans (by rw [Nat.add_comm])

theorem rotate_cross (t : ZMod p) (P : Finset (Edge p)) :
    LecCross.Cross (Subtype.val : Edge p → Sym2 (Vertex p)) (singleOrder p) (translate t P) ↔
    LecCross.Cross (Subtype.val : Edge p → Sym2 (Vertex p))
      ((rankRotate t)⁻¹.toEmbedding.trans (singleOrder p)) P := by
  let o := singleOrder p
  let o' := (rankRotate t)⁻¹.toEmbedding.trans o
  have hV (i : Fin (p+1)) : vertexTranslate t (o' i) = o i := by
    change vertexTranslate t (singleOrder p ((rankRotate t)⁻¹ i)) = singleOrder p i
    rw [← rankRotate_spec]
    simp
  have h (e : Edge p) (i j : Fin (p+1)) :
      (edgeTranslate t e).val = s(o i,o j) ↔ e.val = s(o' i,o' j) := by
    change e.val.map (vertexTranslate t) = s(o i,o j) ↔ _
    rw [← hV i,← hV j,← Sym2.map_mk]
    exact (Sym2.map.injective (vertexTranslate t).injective).eq_iff
  change LecCross.Cross (Subtype.val : Edge p → Sym2 (Vertex p)) o (translate t P) ↔
    LecCross.Cross (Subtype.val : Edge p → Sym2 (Vertex p)) o' P
  constructor
  · rintro ⟨a,b,c,d,hab,hbc,hcd,e,he,f,hf,hE,hF⟩
    obtain ⟨e',he',rfl⟩ := mem_map.mp he
    obtain ⟨f',hf',rfl⟩ := mem_map.mp hf
    exact ⟨a,b,c,d,hab,hbc,hcd,e',he',f',hf',(h e' a c).mp hE,(h f' b d).mp hF⟩
  · rintro ⟨a,b,c,d,hab,hbc,hcd,e,he,f,hf,hE,hF⟩
    exact ⟨a,b,c,d,hab,hbc,hcd,edgeTranslate t e,mem_map.mpr ⟨e,he,rfl⟩,
      edgeTranslate t f,mem_map.mpr ⟨f,hf,rfl⟩,(h e a c).mpr hE,(h f b d).mpr hF⟩

theorem rotate_MS (t : ZMod p) (M : Finset (Edge p)) :
    LecCross.MS (Subtype.val : Edge p→Sym2 (Vertex p)) (singleOrder p) (translate t M) =
    LecCross.MS (Subtype.val : Edge p→Sym2 (Vertex p))
      ((rankRotate t)⁻¹.toEmbedding.trans (singleOrder p)) M := by
  exact matching_sign_transport_cross Subtype.val _ _ M (edgeTranslate t).toEmbedding (rotate_cross t)
 

theorem spoke_zero_formula : (spoke (0:ZMod p)).val =
    s(singleOrder p (Fin.castSucc (0 : Fin p)),singleOrder p (Fin.last p)) := by
  have h₀ : singleOrder p (Fin.castSucc (0 : Fin p)) = some 0 := by
    rw [singleOrder_finite,map_zero]
  rw [h₀,singleOrder_inf]
  exact Sym2.eq_swap

theorem sign_translated_spoke (hp : Odd p) {M : Finset (Edge p)} (hM : perfect M)
    (h0 : spoke 0 ∈ M) (t : ZMod p) :
    LecCross.MS (Subtype.val : Edge p→Sym2 (Vertex p)) (singleOrder p) (translate t M) =
      (-1 : ℤ)^t.val * LecCross.MS (Subtype.val : Edge p→Sym2 (Vertex p)) (singleOrder p) M := by
  rw [rotate_MS]
  have hAct : univ.map (singleOrder p) =
      LecCross.Act (Subtype.val : Edge p→Sym2 (Vertex p)) univ := by
    rw [singleOrder_map,complete_active]
  apply sign_single_rotation p t.val (ZMod.val_lt t) (fun e => e.prop) hAct
    ((perfect_iff_pm M).mp hM) (rankRotate t) (rankRotate_values t) (rankRotate_unit_sign hp t)
  intro e he i j hij hj hE
  have hj' : j=Fin.last p := Fin.ext hj
  subst j
  have heNone : (none : Vertex p) ∈ e.val := by simp [hE,Sym2.mem_iff]
  obtain ⟨e0,_,hU⟩ := hM (none : Vertex p)
  have heSp : e = spoke (0:ZMod p) := (hU _ ⟨he,heNone⟩).trans (hU _ ⟨h0,by simp⟩).symm
  have hh : (Fin.castSucc (0:Fin p)) < Fin.last p := by
    have hp := (Fact.out : p.Prime).pos
    change 0<p
    exact hp
  have hi := (LecCross.ord_inj hij hh (hE.symm.trans (heSp ▸ spoke_zero_formula (p:=p)))).1
  rw [hi]
  rfl

theorem translate_inj_spoke {M : Finset (Edge p)} (hM : perfect M) (h0 : spoke 0∈M) :
    Function.Injective (fun t : ZMod p => translate t M) := by
  intro t u h
  have hT : spoke t∈translate t M := mem_map.mpr ⟨spoke 0,h0,by simp⟩
  have hU : spoke u∈translate t M := by
    change translate t M = translate u M at h
    rw [h]
    exact mem_map.mpr ⟨spoke 0,h0,by simp⟩
  obtain ⟨e,_,he⟩ := translate_perfect t hM (none : Vertex p)
  exact spoke_inj ((he _ ⟨hT,by simp⟩).trans (he _ ⟨hU,by simp⟩).symm)

theorem sum_val_nat : (∑ t : ZMod p, t.val) = p*(p-1)/2 := by
  rw [← Fintype.sum_equiv (ZMod.finEquiv p).toEquiv (fun i : Fin p => i.val)
    (fun t : ZMod p => t.val) (fun i => (zval_equiv i).symm)]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i),Finset.sum_range_id]

theorem sign_spoke_orbit (hp : Odd p) {M : Finset (Edge p)} (hM : perfect M)
    (h0 : spoke 0∈M) :
    LecCross.factorizationSign (Subtype.val : Edge p→Sym2 (Vertex p)) (singleOrder p)
      (univ.image (fun t : ZMod p => translate t M)) =
    (-1 : ℤ)^((p-1)/2) * LecCross.MS (Subtype.val : Edge p→Sym2 (Vertex p)) (singleOrder p) M := by
  unfold LecCross.factorizationSign
  rw [prod_image (fun i _ j _ h => translate_inj_spoke hM h0 h)]
  simp_rw [sign_translated_spoke hp hM h0]
  rw [prod_mul_distrib,Finset.prod_pow_eq_pow_sum,prod_const,card_univ,ZMod.card p,sum_val_nat]
  have hh : p*(p-1)/2 = p*((p-1)/2) := by
    apply Nat.mul_div_assoc
    obtain ⟨m,hm⟩ := hp
    exact ⟨m,by omega⟩
  rw [hh,pow_mul,Odd.neg_one_pow hp]
  obtain ⟨m,hm⟩ := hp
  have hPower (z : ℤ) (hz : z*z = 1) : z^p=z := by
    rw [hm,pow_add,pow_mul,pow_two,hz,one_pow,pow_one,one_mul]
  rw [hPower _ (LecCross.square_ms _ _ _)]


end StarterSingle
