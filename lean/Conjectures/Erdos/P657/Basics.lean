import Mathlib

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from ThVerg, open-math-agents PR 330503, Erdős 657.
https://github.com/ThVerg/open-math-agents/blob/a54e93325ec039af055f540cb08535eec0e81702/proofs/Erdos657.erdos_657.lean
Apache-2.0. Port to 4.36.0 by quietsmile with Codex. Changed module
boundaries, symbols, and the interface for isosceles triangles and distances.
-/
/-! # Erdős 657

Suppose a set with no isosceles triangle determines at most C n distances.
The predicate Dt includes zero in the list, increasing C by one. Counting
congruent quadruples bounds every subset A on a line or circle by
|A|^13 ≤ n^11 for large n (ke.j). Finite-scale growth excludes this
configuration (DF.s). The last lemma ke.x lets the constant tend to infinity.

The progression estimate follows [Kelley and Meka](https://arxiv.org/abs/2302.05537)
as developed by [Bloom and Sisask](https://arxiv.org/abs/2302.07211).
The incidence argument builds on work of Székely and
[Mathialagan](https://arxiv.org/abs/1912.01883).
-/
noncomputable section
open scoped Classical
def distanceSet (A : Finset (EuclideanSpace ℝ (Fin 2))) : Finset ℝ :=
  A.offDiag.image fun p => dist p.1 p.2
def distinctDistances (A : Finset (EuclideanSpace ℝ (Fin 2))) := (distanceSet A).card
def Set.IsIsoscelesFree (S : Set (EuclideanSpace ℝ (Fin 2))) :=
  ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → ∀ ⦃c⦄, c ∈ S →
    a ≠ b → a ≠ c → b ≠ c → dist a b ≠ dist a c
section
variable{α β:Type*}{s:Finset α}{t:Finset β}{p:α->Prop}[DecidablePred p]{a:α}{z:α×β}
lemma YD:s.filter p⊆s:=Finset.filter_subset ..
lemma YE:(s.filter p).card<=s.card:=Finset.card_filter_le ..
lemma YG{w:Finset α}[DecidableEq α]:(s∪w).card<=s.card+w.card:=Finset.card_union_le ..
lemma YM{p q:Prop}(h:p)(z:p->q:=by intro x;simpa using x):q:=z h
lemma YQ{p q:Prop}(h:p)(z:p->q:=by intro x;grind):q:=z h
lemma YU{a b c:Nat}(u:0<c)(h:c*a<=c*b):a<=b:=Nat.le_of_mul_le_mul_left h u
lemma YV{a b c:Nat}(u:0<c)(h:a*c<=b*c):a<=b:=Nat.le_of_mul_le_mul_right h u
lemma YW{a b:Nat}(h:b≠0):a<=a^b:=Nat.le_self_pow h _
lemma YY{p q r s:Prop}(h:p)(k:q)(l:r)(z:p->q->r->s:=by intro;intro;intro;linarith):s:=z h k l
lemma ZA(h:a∈s.filter p):a∈s:=(Finset.mem_filter.mp h).1
lemma ZB(h:a∈s.filter p):p a:=(Finset.mem_filter.mp h).2
lemma ZD(h:a∈s)(l:p a):a∈s.filter p:=Finset.mem_filter.mpr ⟨h,l⟩
lemma ZE(h:z∈s×ˢ t):z.1∈s:=(Finset.mem_product.mp h).1
lemma ZH(h:z∈s×ˢ t):z.2∈t:=(Finset.mem_product.mp h).2
lemma ZL(h:z.1∈s)(l:z.2∈t):z∈s×ˢ t:=Finset.mem_product.mpr ⟨h,l⟩
lemma ZV{u:Finset α}[DecidableEq α](h:a∈s\u):a∈s:=(Finset.mem_sdiff.mp h).1
lemma Zk{u:Finset α}[DecidableEq α](h:a∈s\u):a∉u:=(Finset.mem_sdiff.mp h).2
end
lemma Zz{p q:Prop}(h:p)(g:p->q:=by intro;omega):q:=g h
lemma Qh{p q:Prop}(h:p)(g:p->q:=by intro a;exact_mod_cast a):q:=g h
lemma Yk{p q:Prop}(h:p)(g:p->q:=by intro;linarith):q:=g h
lemma Yz{p q r:Prop}(h:p)(l:q)(g:p->q->r:=by intro;intro;omega):r:=g h l
lemma YA{p q r:Prop}(h:p)(l:q)(g:p->q->r:=by intro;intro;linarith):r:=g h l
lemma XO{p:Prop}(h:p:=by omega):p:=h
lemma JR{p:Prop}(h:p:=by ring):p:=h
lemma XD{p:Prop}(h:p:=by decide):p:=h
lemma bP{p:Prop}(h:p:=by positivity):p:=h
lemma QG{p:Prop}(h:p:=by grind):p:=h
lemma ZS{p:Prop}(h:p:=by simp):p:=h
lemma hN{p:Prop}(h:p:=by norm_num):p:=h
lemma XL{p:Prop}(h:p:=by linarith):p:=h
lemma QA{p:Prop}(h:p:=by aesop):p:=h
lemma XB{p:Prop}(h:p:=by bound):p:=h
lemma XG{p:Prop}(h:p:=by gcongr):p:=h
lemma ZZ{a b c d:Nat}(u:b<=c)(x:a=b:=by ring)(y:c=d:=by ring):a<=d:=x.trans_le<|u.trans_eq y
lemma ZY{a b c d:Nat}(u:a<=b)(v:c<=d)(x:b=c:=by ring):a<=d:=(u.trans_eq x).trans v
lemma ZX{a b c:Nat}(u:b<=c)(x:a=b:=by ring):a<=c:=x.trans_le u
lemma ZW{a b c:Nat}(u:a<=b)(x:b=c:=by ring):a<=c:=u.trans_eq x
lemma ZU{a b c:Nat}(u:a<=b):c*a<=c*b:=Nat.mul_le_mul_left _ u
lemma ZT{a b c:Nat}(u:a<=b):a*c<=b*c:=Nat.mul_le_mul_right _ u
lemma ZQ{a b c:Nat}(u:a<=b):a^c<=b^c:=Nat.pow_le_pow_left u _
lemma ZK{A B:Type}[DecidableEq B]{s:Finset A}{f:A->B}{p:B->Prop}{b:B}(h:b∈s.image f)(k:∀a∈s,p<|f a):p b:=by obtain⟨a,u,rfl⟩:=Finset.mem_image.mp h;exact k a u
lemma ZJ{a b:Prop}(h:a)(k:b):a/\b:=⟨h,k⟩
lemma ZI{a b c:Prop}(h:a)(k:b)(l:c):a/\b/\c:=⟨h,k,l⟩
lemma ZG{A:Type}{p:A->Prop}(x:A)(h:p x):∃y,p y:=⟨x,h⟩
lemma jN{p:Prop}(h:p:=by nlinarith):p:=h
open Insert renaming insert->nI
open MulZeroClass renaming mul_zero->MZ,zero_mul->Mz


open Bool renaming false_eq_true->KB
open Classical renaming byContradiction->Uy,choose_spec->ZC
open Complex renaming normSq_eq_norm_sq->ox,norm_real->cr,abs_re_le_norm->Hx,norm_le_abs_re_add_abs_im->Jx,sub_im->Kx,sub_re->Nx,mul_conj->Ej,norm_conj->Gj,normSq_apply->Ky,abs_im_le_norm->Ox,ofReal_ne_zero->oZ,norm_natCast->oe,ofReal_injective->Jj,conj_ofReal->oJ,mul_im->XC,exp->CB,ofReal_one->CW,ofReal_sub->VC,mul_re->qx,conj_I->JI,ofReal_re->YC,exp_add->jC,ext->kC,conj_eq_iff_real->Oj,I_sq->KI,exp_nat_mul->yx,ofReal_inj->Kj,ofReal_pow->kR,I_ne_zero->UI,conj_im->Cq,conj_re->Cz,add_im->zx,add_re->QL
open Equiv renaming swap->EV,swap_apply_of_ne_of_ne->EW,sum_comp->qU
open Filter renaming eventually_ge_atTop->Fy,atTop->QT,eventually_gt_atTop->KT,eventually_atTop->VT,Tendsto->WT
open Fin renaming sum_univ_succ->Ov,ext->VH
open Finset renaming filter->f0,image->i0,biUnion->b0,erase->e0,offDiag->d0,Nonempty->n0,mem_filter->FN,card_le_card->fc,mem_product->fp,mem_image->JF,filter_subset->KF,mem_image_of_mem->QF,card_le_card_of_injOn->Fo,sum_le_sum->ft,filter_subset_filter->UF,mem_biUnion->DU,mem_union_right->FR,mul_sum->VF,mem_union_left->Vf,sum_card_fiberwise_eq_card_filter->fF,card_union_le->cu,mem_offDiag->KD,card_image_of_injOn->Fj,sum_congr->nN,card_filter_add_card_filter_not->cA,card_product->Fa,mem_range->FV,card_filter_le->XF,card_image_of_injective->Dj,card_image_le->Xd,sum_add_distrib->sS,disjoint_left->iJ,card_filter->FW,card_pos->FZ,sum_le_sum_of_subset->Xf,product_subset_product->fb,sum_const->Fq,image_subset_iff->Yg,card_insert_of_notMem->IM,mem_insert->Ym,card_biUnion_le->UL,sum_fiberwise_of_maps_to->Vw,mem_erase->Ys,sum_comm->YF,sdiff_subset->Yd,mem_insert_self->Yr,not_nonempty_iff_eq_empty->fy,card_sdiff_add_card_eq_card->Kq,exists_max_image->Qx,card_range->Yc,mem_insert_of_mem->Yt,expect_eq_sum_div_card->Kv,insert_subset->Zi,sum_le_sum_of_subset_of_nonneg->Zg,filter_true_of_mem->Yi,sum_product->Zc,sum_filter_add_sum_filter_not->Zr,mem_union->ZF,card_insert_le->je,mem_inter->jF,mem_sigma->Zt,inter_subset_left->jb,mem_singleton->jg,sum_mul->Zl,expect_le_expect->Vx,mem_sdiff->qF,expect_const->Wx,card_le_one->vi,expect_sub_distrib->Xx,image_mono->ja,subset_union_right->jh,eq_empty_of_forall_notMem->iQ,sum_sub_distrib->ji,insert_erase->xF,mem_powerset->Zw,offDiag_card->QD,card_union_of_disjoint->Hj,expect_add_distrib->Yx,card_erase_of_mem->zF,strongInductionOn->EO,card_sigma->xi,sum_filter->kF,exists_min_image->Ux,expect_congr->Zx,filter_mem_eq_inter->Oq,inter_subset_right->Zh,mul_expect->jx,card_univ->Yv,one_lt_card->qi,card_le_mul_card_image->fB,erase_subset->zb,induction_on->DW,inter_eq_left->Uq,card_le_card_sdiff_add_card->GB,mem_of_mem_erase->fJ,sum_mul_sq_le_sq_mul_sq->Xq,card_eq_sum_card_image->Vq,card_le_univ->QU,card_sdiff_of_subset->Iz,expect_comm->ux,inter_eq_right->Wq,sum_eq_zero->Jz,expect_le->vx,erase_ssubset->JV,card_empty->Vy,inter_comm->OY,univ->JZ,union_subset->DK,prod_mul_distrib->KU,sum_empty->Yy,sum_sdiff->HZ,image_image->JG,two_lt_card_iff->KZ,mem_Icc->QI,sum_div->xv,card_singleton->FJ,sum_boole->KV,empty_subset->Ae,notMem_empty->WM,image_id->UB,mem_univ->UE,two_lt_card->UH,filter_false_of_mem->EZ,expect_mul->UK,prod_const->UO,sum_insert->UV,subset_union_left->iB,image->K,filter->l,card_le_card->w,mul_sum->T,range->fC,exists_le_of_le_expect->nx,mem_add->CF,mem_sub->Ib,sum_image->Dg,expect_sum_comm->Ax,card_erase_add_one->Bo,card_le_mul_card_image_of_maps_to->Eg,sum_product'->Jo,subset_univ->Gv,le_expect->Rx,card_biUnion->BU,sum_ite_mem->Om,min'_mem->gF,erase_eq_of_notMem->Bq,mem_singleton_self->Kf,min'_le->ks,forall_mem_image->Kg,sum_range_succ->Rr,add_subset_add->uu,card_image_iff->Vr
open Finsupp renaming equivFunOnFinite->KO
open Fintype renaming card_fin->yf,card->yD,card_fun->yF,sum_equiv->yq,not_linearIndependent_iff->nY,card_coe->Xy,card_prod->Zy
open Function renaming Injective->uj,comp_def->OQ
open Int renaming lt_floor_add_one->IH,floor_le->IJ,card_Icc->IQ,cast_sub->IU
open Matrix renaming smul_apply->xm,mul_apply->xM,mul_smul->xL,smul_mul->KM,mul_assoc->VM,dotProduct_mulVec->rx,adjugate_fin_three_of->Mf,transpose_mul->xT,mulVec_mulVec->VV,mulVec->xV,isUnit_iff_isUnit_det->UD,det_smul->Mq
open Multiset renaming toFinset_card_le->QM,mem_toFinset->UM
open MvPolynomial renaming induction_on->vy,aeval->vY,funext->vX,eval->MY,eval_C->vP,monomial->Mj
open Nat renaming mul_le_mul_right->nA,mul_le_mul_left->NU,pow_le_pow_left->Nw,pow_le_pow_right->NW,le_of_mul_le_mul_left->NO,le_of_mul_le_mul_right->NN,mul_le_mul->NB,le_self_pow->NS,le_mul_of_pos_left->NI,cast_nonneg->NH,add_le_add->NJ,pow_le_pow_iff_left->NK,le_mul_of_pos_right->NQ,add_le_add_right->NZ,mul_pos->NX,add_le_add_left->Nj,pos_of_mul_pos_left->NY,lt_floor_add_one->Nz,lt_pow_succ_log_self->NV,cast_pow->Ny,le_div_iff_mul_le->JN,cast_ofNat->KN,zero_le->zl,floor_le->QN,succ_le_succ->XN,le_add_right->VN,log_mono_right->YN,cast_one->qe,lt_two_pow_self->Yw,div_lt_iff_lt_mul->Qv,eq_zero_or_pos->zo,pow_lt_pow_right->qw,lt_succ_of_le->ZN,le_add_left->qa,lt_succ_self->ju,mul_div_le->Uv,le_succ->Nc,mul_comm->xu,log->xo,pow_log_le_self->Zp,mod_add_div->Xv,pos_of_ne_zero->Nf,zero_lt_of_lt->zL,find_spec->yi,lt_mul_div_succ->qv,mul_lt_mul_of_pos_right->qf,sqrt_le'->qL,sqrt_pos->qP,succ_mul->aU,sub_le->EY,lt_of_mul_lt_mul_left->Ez,div_pos->jv,find->DZ,cast_add->Dz,eq_zero_of_le_zero->zz,log_lt_of_lt_pow->IX,find_min'->IZ,find_min->aF,le_of_lt_succ->GV,succ_pos->EU,div_le_self->Jk,lt_succ_iff->KA,mul_lt_mul_of_pos_left->KJ,cast_succ->KY,reduceSub->AS,cast_sub->OV,pow_pos->QE,pow_lt_pow_left->aw,add_sub_cancel->QQ,cast_injective->Qj,log_zero_right->gZ,lt_succ_sqrt'->Zq,succ_le_of_lt->QY,sqrt->aQ,cast_zero->Qz,card_Icc->YI,cast_mul->aC,cast_le->IW,log_pow->VK,odd_iff->VO
open Polynomial renaming eq_C_of_derivative_eq_zero->yN,eval_C->yM,derivative->yv,eq_zero_of_natDegree_lt_card_of_eval_eq_zero->zO,eval_mul->yL,natDegree_add_le_of_degree_le->yG,natDegree_mul_le->yO,derivative_mul->yV,card_roots'->yI,mem_roots->yA,eval_X->yX,derivative_mul->PV,derivative->yl,derivative_C_mul->yt,derivative_pow->yT,derivative_X->ya
open Prod renaming fst->QP,ext->Ix,snd->UP,swap->XP
open Real renaming norm_eq_abs->Jq,log->VR,pi_lt_four->WR,norm_of_nonneg->XR,sqrt_sq_eq_abs->Yq,log_le_sub_one_of_pos->rS,sqrt->gq,log_pow->YR,sq_sqrt->wq,log_div->gV,log_mul->ZR
open Set renaming InjOn->Ij,range->VS,Icc->XI,mem_biUnion->UU,Ioo->XS
open scoped Finset
open Finset Filter
open scoped Classical ComplexConjugate BigOperators Pointwise EuclideanGeometry Topology
alias⟨Qk,QH⟩:=FN
alias⟨QJ,QK⟩:=JF
alias⟨QV,Xa⟩:=fp
alias⟨Xj,Xk⟩:=DU
alias⟨Xm,Xo⟩:=abs_le
alias⟨Xr,XA⟩:=qF
alias⟨XE,XH⟩:=FZ
alias⟨XJ,XK⟩:=KD
alias⟨XM,XQ⟩:=FV
alias⟨XT,XU⟩:=iJ
alias⟨XV,XW⟩:=sub_ne_zero
alias⟨XX,XY⟩:=sub_nonneg
lemma XZ{a b c:Nat}(h:a<=b):c*a<=c*b:=ZU h
lemma Zj{a b c:Nat}(h:a<=b):a*c<=b*c:=ZT h

alias LE.le.t:=LE.le.trans
alias Eq.s:=Eq.symm
alias Eq.t:=Eq.trans
alias LE.le.tq:=LE.le.trans_eq
alias LT.lt.te:=LT.lt.trans_le
alias LT.lt.ng:=LT.lt.not_ge
alias Finset.eN:=Finset.eq_empty_or_nonempty
alias LE.le.tl:=LE.le.trans_lt
alias LT.lt.t:=LT.lt.trans
alias Ne.s:=Ne.symm
alias Or.rl:=Or.resolve_left
alias Filter.Tendsto.e:=Filter.Tendsto.eventually
alias Or.rr:=Or.resolve_right
alias Equiv.j:=Equiv.injective
alias Finset.mi:=Finset.exists_max_image
end
