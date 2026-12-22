import Conjectures.Erdos.P657.Iteration

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from ThVerg, open-math-agents PR 330503, Erdős 657.
https://github.com/ThVerg/open-math-agents/blob/a54e93325ec039af055f540cb08535eec0e81702/proofs/Erdos657.erdos_657.lean
Apache-2.0. Port to 4.36.0 by quietsmile with Codex. Changed module
boundaries, symbols, and the interface for isosceles triangles and distances.
-/
noncomputable section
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
namespace Nr
open Sw
open GK
open Complex (I)
open DG
open Sl
open Sw.Mt hiding PC
open Dv
open Cr.Ns
open Cr.PR Cr.Hr
open Cr.Wr (fq)
namespace Cr
namespace Ck
open Fl
open Wt hiding PC
variable{z:Type*}{A:Finset z}{F:Finset Real}{n:Nat}
open Mo Vl
variable{p:Complex}
open Bl
abbrev X(o:z->Nat)b(u:∀i∈A,0<o i)(s:∀i∈A,o i<=n)F(M:Monotone F)(P:∀j,0<j->0<F j):=let T:=fC<|lg n;(by
 let p i:=xo 2<|o i;let W j:={i∈A|p i=j};let e(i)(H:i∈A):p i∈T:=XQ<|KA.2<|YN<|s i H;let⟨j,J,h⟩:=Qx T (λj=>∑i∈W j,F (o i)) ⟨0,XQ<|lP n⟩;let l(i)(H:i∈W j):2^j<=o i/\o i<2*2^j:=by rw[<-ZB H,<-pow_succ'];grind[Zp,NV]
 let O:=by let O:=Ur _ _ h;rw[Yc]at O;exact(Vw e<|λi=>F<|o i).ge.t O
 exact⟨2^j,bP,W j,YD,by by_contra! a;rw[a,Yy,MZ]at O;exact(sum_pos QG b).ng O,l,O.t<|XZ<|Ur _ _<|λi H=>M QG⟩:∃k:Nat,0<k/\∃S⊆A,(n0 S)/\(∀i∈S,k<=o i/\o i<2*k)/\∑i∈A,F (o i)<=lg n*(#S*F (2*k)))
end Ck
namespace Bl
open Fl
open Wt hiding PC
variable{ι κ:Type*}{A S I:Finset ι}{J:Finset κ}{P X Y V:Finset Complex}{D E:Finset Real}{x y z:Complex}{s:Real}{k n m L H M r q i T:Nat}{c:Nat×Nat}{f:MC}{G:Finset MC}{t:Qd}
open Mo
variable{χ:Complex}{τ:TR}{L₁:Finset<|Nat×Nat}{w:Nat}
open Vl
def RV(q:Nat)(c:Nat×Nat):Complex:=⟨q,c.1⟩
def sP(q:Nat)(c:Nat×Nat):Complex:=RV q c/‖RV q c‖
def lN q c x:=(sP q c*x).re
def La q c x:=(sP q c*x).im
theorem rB(q:Nat)c:(q:Real)<=‖RV q c‖:=(le_abs_self _).t<|Hx<|RV q c
lemma sU(l:0<q)c:‖sP q c‖=1:=by let h:0<‖RV q c‖:=(XB:0<(q:Real)).te<|rB ..;rw[sP,norm_div,cr,XR h.le,div_self h.ne']
lemma LS(o:0<q)(p:tB q c x)(O:tB q c y):(q:Real)*|La q c x-La q c y|<=2:=let Z:=‖RV q c‖;let l:0<Z:=(XB:0<(q:Real)).te<|rB ..;(mul_le_mul_of_nonneg_right (rB q c) bP).t<|by rw[(by unfold La sP;rw[<-Kx,<-mul_sub,div_mul_eq_mul_div,Complex.div_ofReal_im];congr 1;simp[XC,Kx,Nx,RV,aO];ring:La q c x-La q c y=(aO q c x-aO q c y)/Z),abs_div,abs_of_pos l,mul_div_cancel₀ _ l.ne'];exact Tl o p O
abbrev ao(o:0<q)(l:fR T ‖x-y‖)(d:(q:Real)*|La q c x-La q c y|<=M):=let F:=(λa b=>(by rw[<-mul_sub,norm_mul,(sU o c),one_mul]:‖(sP q c)*a-(sP q c)*b‖=_));show(q:Real)^2*|‖x-y‖-(|_|)|<=(T:Real)^20*(M:Real)^2 by let h:=XY (by simpa[<-F x y,Nx,lN]using Hx<|sP q c*x-sP q c*y:|lN q c x-lN q c y|<=‖x-y‖);let p:=pow_le_pow_left₀ bP d 2;rw[mul_pow,sq_abs]at p;rw[abs_of_nonneg h];calc _<=_:=mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h l) bP
 _=(T:Real)^20*((q:Real)^2*(‖x-y‖*(‖x-y‖-|lN q c x-lN q c y|))):=JR
 _<=_:=mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (by nlinarith[(by rw[<-F,Complex.sq_norm,Ky,Nx,Kx];simp[lN,La,sq]:‖x-y‖^2=(lN q c x-lN q c y)^2+(La q c x-La q c y)^2),sq_abs<|lN q c x-lN q c y,mul_nonneg (abs_nonneg<|lN q c x-lN q c y) h]) bP).t p) ZS
def cx(x y:Complex):=x.re*y.im-x.im*y.re
lemma rM(h:‖χ‖=1)x y:cx (χ*x) (χ*y)=cx x y:=by unfold cx;simp;linear_combination(x.re*y.im-x.im*y.re)*(by rw[<-Ky,ox,h,one_pow]:χ.re*χ.re+χ.im*χ.im=1)
theorem CQ x y:‖x‖*|y.im|<=|cx x y|+|x.im| *(|y.re|+|y.im|):=by linarith[(by rw[<-abs_mul,<-abs_mul,show x.re*y.im=cx x y+x.im*y.re by rw[cx];ring];exact abs_add_le ..:|x.re| *|y.im|<=|cx x y|+|x.im| *|y.re|),mul_le_mul_of_nonneg_right (Jx x)<|abs_nonneg y.im]
abbrev km(h:Sc X E n T q)l o:=show‖x-y‖<=8 from(norm_sub_le ..).t<|YA (h.UN x l)<|h.UN y o
def nw(q T:Nat)c x y:=(q:Real)*|La q c x-La q c y|<=((T^21:Nat):Real)
theorem Tt(h:Sc X E n T q)(l:x∈pQ X q c)(o:y∈pQ X q c):nw q T c x y:=(LS (qs h) (Qk l).2 (Qk o).2).t<|by exact_mod_cast(ma h (u:=2).t<|YW ZS)
def TK(q:Nat)(c:Nat×Nat)(x:Complex):ℤ:=⌊(q:Real)^2*lN q c x⌋
def g(q T:Nat)r:=let Z:=(iX (q^2) r:ℤ);Icc (Z-(T:ℤ)^63)<|Z+(T:ℤ)^63
def tk q T r:=g q T r∪K Neg.neg (g q T r)
def rD(D:Finset Real)(J:Real->Finset ℤ)i:={r∈D|i∈J r}
def Js D J(w:Complex->ℤ)y x:=‖y-x‖∈rD D J (w y-w x)
lemma ck q T r l:l∈tk q T r↔(iX (q^2) r:ℤ)-T^63<=|l|/\|l|<=(iX (q^2) r:ℤ)+T^63:=by simp[tk,g,ZF,JF,QI];rcases le_total 0 l with o|o;exact QG;exact(abs_of_nonpos o)▸QG
theorem oI(l:s∈dP E T):0<s:=pos_of_mul_pos_right (zero_lt_one.te (Qk l).2) ZS
abbrev RH(h:Sc X E n T q) l(d:nw q T c x y):=let Y:=‖x-y‖;let L:=lN q c;show Js (dP E T) (tk q T) (TK q c) x y by
 refine QH ⟨l,(ck ..).2 ?_⟩;let o:=ao (qs h) (Qk l).2 d;rw[Ny,<-pow_mul,<-pow_add]at o;let O:(q:Real)^2*|Y-(|L x-L y|)|<=(T:Real)^62:=o;rw[<-abs_of_nonneg<|sq_nonneg (q:Real),<-abs_mul,mul_sub]at O;let Z:(T:Real)^62+2<=(T:Real)^63:=by let C:3*T^62<=T^63:=(Zj<|ma h).tq JR;exact_mod_cast(by have:=pow_pos (pos h) 62;omega)
 let p:=QN (bP:0<=((q^2:Nat):Real)*Y);let a:=Nz<|((q^2:Nat):Real)*Y;rw[Ny]at p a;rw[iX];exact Qh (by constructor<;>linarith[Xm O,Xm<|show|((q:Real)^2*|L x-L y|)-(|((TK q c x-TK q c y:ℤ):Real)|)|<=1 by rw[<-abs_of_nonneg<|sq_nonneg (q:Real),<-abs_mul];refine(abs_abs_sub_abs_le_abs_sub ..).t ?_;unfold TK;rw[IU];exact Xo ⟨YA (IJ<|(q:Real)^2*L x)<|IH<|(q:Real)^2*L y,YA (IJ<|(q:Real)^2*L y)<|IH<|(q:Real)^2*L x⟩]:(⌊(q:Real)^2*Y⌋₊:Real)-(T:Real)^63<=|((TK q c x-TK q c y:ℤ):Real)|/\|((TK q c x-TK q c y:ℤ):Real)|<=(⌊(q:Real)^2*Y⌋₊:Real)+(T:Real)^63)
structure GA(D:Finset Real)(J:Real->Finset ℤ)(n H q:Nat):Prop where
 pos:∀r∈D,0<r
 card:#D<=H*n
 wt:∀r:Real,#(J r)<=H
 cS:∀i:ℤ,q^2*#(rD D J i)<=H*n
section
variable(h:Sc X E n T q)
include h
theorem Tk s:#(tk q T s)<=T^64:=by
 let l:#(g q T s)<=2*T^63+1:=by rw[g,IQ,Int.toNat_le];push_cast;omega
 let o:6*T^63<=T^64:=(Zj<|ma h).tq JR;have:=pow_pos (pos h) 63;exact YG.t<|(NJ l<|Xd.trans l).t XO
theorem qt i:q^2*#(rD (dP E T) (tk q T) i)<=T^564*n:=by
 let L:=rD (dP E T) (tk q T) i;let Y:=iX<|q^2;let O:#(K Y L)<=2*T^63+1:=by refine Wr.sR λu o a p=>?_;apply ZK o;intro x e;apply ZK p;intro y Q;grind[(ck ..).1 (Qk e).2,(ck ..).1 (Qk Q).2]
 let B(u)(_:u∈K Y L):q^2*#{z∈L|Y z=u}<=T^500*n:=(XZ<|fc<|UF _<|show L⊆E from YD.t YD).t<|h.qt u;let l:=Ur _ _ B;rw[<-VF,fF,Yi<|λz Z=>QF _ Z]at l;let:3*T^63<=T^64:=(Zj<|ma h).tq JR;exact l.t<|(Zj<|O.t (by have:=pow_pos (pos h) 63;omega:_<=T^64)).tq<|by rw[<-mul_assoc,<-pow_add]
end
def j X E q T c:={z∈(LO (pQ X q c) E)|fR T<|LK z}
def ok X E n T q c:=n<=T^4*q*#(pQ X q c)/\T^15*q^2*#(j X E q T c)<=n^2/\T^40*q^4*#(nt X q (T^500) c)<=n^4
def aK X E n T q L:=l (ok X E n T q) (mS q)\L
theorem ec(f:ι->Nat)(l:0< m)(o:T^10*H*(∑i∈A,f i)<=q^2*m):T^10*#{i∈A|m<H*f i}<=q^2:=by let V:={i∈A|m<H*f i};let h:=lower V _<|λi d=>(ZB d).le;rw[<-VF]at h;apply YV l;rw[mul_assoc];refine(XZ<|h.t<|XZ<|Xf<|YD).t ?_;rwa[<-mul_assoc]
section
variable(h:Sc X E n T q)
include h
abbrev oS:=show T^162*(∑c∈mS q,#(_))<=n^2 from let F:={z∈(LO X E)|fR T<|LK z};let p(c:Nat×Nat)(z:PC):=tB q c z.1/\tB q c z.2;let O(c):j X E q T c⊆l (p c) F:=λz a=>let⟨a,d⟩:=Qk a;let⟨o,B⟩:=QV<|ZA a;QH ⟨ZD (QH ⟨ZL (pS o)<|pS B,(Qk a).2⟩) d,ZB o,ZB B⟩;let C (z)(a:z∈F):#{c∈(mS q)|p c z}<=T^21:=shared h le_rfl h.Wi YD QG QG (Qk a).2;le_trans (XZ<|ft λc _=>fc<|O c)<|by rw[SW _ _ p];exact(XZ<|(Ur _ _ C).t<|Zj YE).t<|(le_of_eq JR).t h.LO
theorem Iv(d:T^10*#L₁<=q^2):T^9*#({c∈(mS q)|n<=T^4*q*#(pQ X q c)}\aK X E n T q L₁)<=q^2:=by let U:={c∈(mS q)|n^2<T^15*q^2*#(j X E q T c)};let V:={c∈(mS q)|n^4<T^40*q^4*#(nt X q (T^500) c)};let C:T^10*#U<=q^2:=ec _ (pow_pos (Np h) 2)<|(le_of_eq (JR:_=q^2*(T^25*∑c∈mS q,#(j X E q T c)))).t<|XZ<|(Zj<|up h).t<|oS h;let K:T^10*#V<=q^2:=ec _ (pow_pos (Np h) 4)<|(le_of_eq (JR:_=q^2*(T^50*q^2*∑c∈mS q,#(nt X q (T^500) c)))).t<|XZ<|(Zj<|Zj<|up h).t h.r;refine(XZ<|fc (t:=L₁∪U∪V) ?_).t ?_;intro c l;let O:=Qk<|ZV l;simp only[ZF,U,V,FN,O.1,true_and];by_contra B;push Not at B;exact Zk l<|XA ⟨QH ⟨O.1,O.2,B.1.2,B.2⟩,B.1.1⟩;linarith only[C,K,d,NU (T^10)<|cu L₁ U,NU (T^10)<|cu (L₁∪U) V,nA #(L₁∪U∪V) ((Zj<|ma h).tq JR:3*T^9<=T^10)]
theorem Eh(C:c∈mS q)(p:ok X E n T q c):T^4*#(LO (pQ X q c)<|dP E T)<=#(pQ X q c)^2:=by
 let Y:=pQ X q c;let U:=Y×ˢ Y;let K:#(LO Y<|dP E T)<=(∑x∈Y,#(nR X q T c x))+#(j X E q T c):=by let V:={z∈U|¬fR T (LK z)};rw[<-(by rw[show V={z∈U|¬fR T ‖z.1-z.2‖}from rfl,FW,Zc,YF];simp only[nR,Y,FW]:#V=∑x∈Y,#(nR X q T c x))];refine le_trans (fc ?_) YG;intro z l;let Q:=Qk l;by_cases d:fR T<|LK z;exact FR _<|ZD (ZD Q.1<|λm=>Q.2<|QH QG) d;exact QG
 let O:=Ur Y _<|λx _=>nB h le_rfl h.Wi C x;rw[<-VF]at O;let Z:=pos h;let o:=qs h;let N:=2*(T^4*q)^2;apply YU (bP:0<N);rw[<-mul_assoc];refine(NB (by exact(JR:N*T^4=2*T^12*q^2)▸Zj ((Zj<|ma h).t<|(pow_succ' T 12).ge.t<|up h):_<=T^15*q^2) K).t ?_;rw[mul_add,mul_assoc 2,<-mul_pow];exact(NJ ((by apply YU<|pow_pos (pos h) 3;exact YA (NU q O)<|nA n ((uP h C).t<|Zj<|up h:q*#Y<=T^3*n):_<=_).t<|Nw p.1 2)<|p.2.1.t<|Nw p.1 2).tq JR
end
def AF Y D:=∀x∈Y,8*#(mI Y D x)<=#Y
def kD(D:Finset Real)(t:TR)x:=‖x-t.1.1‖∈D/\‖x-t.1.2‖∈D/\‖x-t.2‖∈D
def fK Y D t:=l (kD D t) Y
theorem Mi{p q}[DecidablePred p][DecidablePred q]:#{x∈I|¬(p x/\q x)}<=#{x∈I|¬p x}+#{x∈I|¬q x}:=le_trans (fc QG) YG
theorem Rh{p}[DecidablePred p](h:8*#{x∈I|¬p x}<=4*#I):#I<=2*#(l p I):=Zz<|cA (s:=I) p
theorem fU{S}(p:ι×κ->Prop)[DecidablePred p](h:∀i∈I,#S<=2*#{x∈S|p (i,x)}):#I*#S<=2*#(l p<|I×ˢ S):=by simpa only[FW,Zc,<-VF]using(Sw.lower _ _ h)
def dS(Y:Finset Complex)(D:Finset Real):={z∈({z∈(Y×ˢ Y)|Sq z∈D}×ˢ Y)|‖z.2-z.1.1‖∈D/\‖z.2-z.1.2‖∈D}
theorem Sb(h:τ∈dS Y (dP D T)):τ∈tI Y:=let⟨d,O⟩:=QV (Qk h).1;let⟨d,o⟩:=Qk d;let⟨l,B⟩:=QV d;ZL (XK<|ZI l B<|let C:=oI o;λp=>by simp[Sq,p]at C) O
lemma Ga(h:AF Y D):#Y^3<=4*#(dS Y D):=by let L:={z∈(Y×ˢ Y)|Sq z∈D};linarith only[nA #Y (by let l:=Sw.lower Y _<|λx o=>Rh<|(h x o).t<|NI _ ZS;rw[FW,Zc,YF];simp only[FW,<-VF]at l;grind[Sq]:#Y*#Y<=2*#L),show#L*#Y<=2*#(dS Y D)by apply fU;exact λz Z=>let B:=QV<|ZA Z;(Rh<|le_trans (XZ<|Mi)<|by rw[mul_add];simpa[mI]using(show 8*#(mI Y D z.1)+8*#(mI Y D z.2)<=4*#Y by linarith[h z.1 B.1,h z.2 B.2])).t<|XZ<|fc λ_ o=>QH<|Qk o]
def cb X:=b0 (tI X)<|λt=>b0 (fT X t)<|λf=>ig (nv f) X
def pE Y D J w z:=l (Js D J w z) Y
def rH(Y V:Finset Complex)D J w:={z∈V|2<=#(pE Y D J w z)}
def th Y V D J w:=∑z∈rH Y V D J w,#(pE Y D J w z)^3
def vT X Y D J w(t:TR):={z∈(cb X)|t∈tI (pE Y D J w z)}
def fe(T:Nat):=T^3000*(T^500)^531
theorem Gm(h:Y⊆X):dS Y D⊆dS X D:=UF _ XG
theorem Tm(h:Y⊆X):tI Y⊆tI X:=by apply fb _ h;intro t p;grind[XJ p]
def Ln D J(p:Real×Real):=b0 (J p.1×ˢ J p.2)<|λi=>rD D J<|i.2-i.1
def eT X(T:Nat)(t:Qd):=t∈qd X/\#(fx X t)<=T^531
theorem FC(B:∀f∈G,Mt.UN f)(p:∀f∈G,eT X T<|sN f t):#G<=T^531:=by
 rcases G.eN with l|⟨f,o⟩;simp[l];let O:=B f o;let a g:=comp g<|nv f;let C:uj a:=λi j h=>let Q(x):=congrArg (λg=>At g<|At f x) h;by simp[a,Ac,uN O]at Q;exact eo zero_ne_one (Q 0)<|Q 1
 exact(Fo a (λg d=>(mf<|qn (p _ o).1).2 ⟨(B _ d).comp O.nv,by rw[(by rfl:a g=_),SD,Ud O];exact(p g d).1⟩) C.injOn).t (p _ o).2
open Sw.Circle
theorem Bh{s}{S:Finset TR}(Q:S⊆tI P)(F:∀t∈S,#{f∈(fT P t)|sn f t∈S}<=k)(h:∀t∈S,Ei t=Ei s)(W:s∈S):#S<=2*k:=by
 let G(t:TR):Finset MC:={Mt.pX t.1 s.1};let R(t)(l:t∈S)(f)(o:f∈G t):Mt.UN f:=YQ<|pU (TN<|Q l)<|congrArg QP<|h _ l;let C:=rp S G sn;let he:(∑x∈S,#(G x))<=#C*k:=(by
  rw[<-xi];refine cB (λt:Σ _:TR,MC=>sn t.2 t.1) (λi hi=>QF _ hi) λy Y=>?_;obtain⟨⟨x,g⟩,X,rfl⟩:=QJ Y;let⟨X,B⟩:=Zt.1 X;let h:=R _ X _ B;exact(Fo (λt=>comp (nv t.2) g) (by rintro⟨z,f⟩T;let⟨T,l⟩:=Qk T;let⟨Z,v⟩:=Zt.1 T;let n:=R _ Z _ v;apply(λt l f o K=>QH ⟨(mF<|TN<|Q l).2 ⟨o,Q K⟩,K⟩:∀x∈S,∀g:MC,UN g->sn g x∈S->g∈(λt=>{f∈(fT P t)|sn f t∈S}) x) _ X _<|n.nv.comp h;change sn f z=sn g x at l;rwa[SN,<-l,uD n]) λ⟨z,f⟩T⟨w,d⟩j l=>let⟨T,b⟩:=Qk T;let Z:=Zt.1 T;let⟨j,c⟩:=Qk j;let⟨hw,D⟩:=Zt.1 j;have H:=R _ Z.1 _ Z.2;have m(a):At (nv f) a=At (nv d) a:=by let m:=congrArg (λu=>At u<|At (nv g) a) l;simp[Ac,rO h] at m;exact m
    have A:=Ii H (R _ hw _ D:UN d)<|eo zero_ne_one (m 0)<|m 1;by subst d;rw[<-uD H z,b.t c.s,uD H]).t<|F x X);let hh:#C<=2:=by
  let V:=C;let r:=s.1.1;let u:Lb:=(r,‖s.2-r‖);let J:=s.1.2;let v:Lb:=(J,‖s.2-J‖);let hv (t)(l:t∈V):t.1=s.1/\ps u t.2/\ps v t.2:=by
   obtain⟨⟨q,f⟩,O,rfl⟩:=QJ l;let⟨O,o⟩:=Zt.1 O;let p:=R _ O _ o;let K:sD f q.1=s.1:=by rw[(jg.1 o:f=Mt.pX q.1 s.1),pD<|TN<|Q O]
   let eB:At f q.1.1=r:=congrArg QP K;let eD:At f q.1.2=J:=congrArg UP K;let U:=congrArg UP<|h q O;exact⟨K,by change ‖At f q.2-r‖=‖s.2-r‖;rw[<-eB,pR p,show ‖q.2-q.1.1‖=‖s.2-r‖ from congrArg QP U,eB],by change ‖At f q.2-J‖=‖s.2-J‖;rw[<-eD,pR p,show ‖q.2-q.1.2‖=‖s.2-J‖ from congrArg UP U,eD]⟩
  change #V<=2;rw[<-Fj<|λ_ h _ g=>Ix QG];apply tP (λe=>TN (Q W)<|congrArg QP e:u≠v);intro y hy;apply ZK hy;exact λt l=>(hv _ l).2
 exact(le_of_eq (by simp[G]:#S=∑t∈S,#(G t))).t<|he.t<|Zj hh
end Bl
namespace Ck
open Fl
open Wt hiding PC
variable{X:Finset Complex}{E:Finset Real}{y:Complex}{n H q T:Nat}{t:Qd}
section
open Mo Vl Bl
def uM(q:Nat):=Icc (-12*(q:ℤ)^2)<|12*(q:ℤ)^2
theorem i(h:Sc X E n T q)(Y:y∈cb X):‖y‖<=5:=by let⟨t,a,m⟩:=Xj Y;let⟨f,o,m⟩:=Xj m;apply ZK m;intro x b;let⟨o,u⟩:=(mF<|TN a).1 o;let A:=h.UN _<|ZH a;let B:‖At f t.2‖<=1:=h.UN _<|ZH u;let O:=norm_sub_le x<|At f t.2;rw[<-rO o x]at O;rw[pR o]at O;rw[rO o]at O;exact(norm_le_norm_sub_add _ t.2).t<|Yk<|h.UN x b
end
variable{W:Nat}
open Mo
variable{u:Nat}
open Vl Bl
structure SC(n W u q H:Nat):Prop where
 bg:10^18<=W
 e:lg n<=W
 ma:W^100000<=u
 PW:u^100000<=q
 s:q^20<=n^3
 o:n^3<=(2*q)^20
 fT:n<=u*q*H
 tT:u*q*H<=2*n
theorem SC.wp(h:SC n W u q H):0<W:=Zz h.bg
theorem SC.b(h:SC n W u q H):W<=u:=(YW ZS).t h.ma
theorem SC.d(h:SC n W u q H):u<=q:=(YW ZS).t h.PW
lemma SC.up(h:SC n W u q H):0<u:=h.wp.te h.b
lemma SC.qp(h:SC n W u q H):0<q:=h.up.te h.d
theorem SC.np(h:SC n W u q H):0<n:=Nf λe=>by have:=h.s;rw[e]at this;exact(pow_pos h.qp 20).ng this
end Ck
namespace Sh
open Tr (Tp)
variable{k n:Nat}{i:PC}{B W:Nat}{H u:Nat}{w:Complex->ℤ}{q:Nat}
def SJ(B:Finset Complex)(w:Complex->ℤ)i:={y∈B|w y=i}
def JC B w k:=∀i,RB (SJ B w i) k
def fe n:=4*8134944*lg n
lemma oV(h:Ck.SC n W u q H):2*fe n<=W^2/\128*(40*lg n+1024*(lg n)^2*fe n)<=W^4:=by rw[fe];let p:=h.e;let V:128*(40*lg n+1024*(lg n)^2*(4*8134944*lg n))<=128*(40*W+1024*W^2*(4*8134944*W)):=XG;constructor;linarith[nA W h.bg,p];linarith[NS (XD:3≠0) W,nA (W^3) h.bg]
end Sh
namespace Br
open Sh Bl Ck
variable{A Y:Finset Complex}{k n C:Nat}{D:Finset Real}{w:Complex->ℤ}{q l h t a b u H W M:Nat}{y:Complex}{i:ℤ}{j:Real->Finset ℤ}
def iG A(D:Finset Real)(j:Real->Finset ℤ)(w:Complex->ℤ)i:={z∈(A×ˢ D)|i-w z.1∈j z.2}
theorem mr{c:Circle.Lb}:c∈iG A D j w i↔c.1∈A/\c.2∈rD D j (i-w c.1):=by simp[iG,rD,FN,fp,and_assoc]
theorem RD(g:w y=i):#(pE A D j w y)<=#{z∈(iG A D j w i)|Circle.ps z y}:=Fo (λx=>(x,‖y-x‖)) (λx c=>let⟨c,f⟩:=Qk c;g▸QH ⟨mr.2<|ZJ c f,rfl⟩) ZS
def SA A Y(w:Complex->ℤ)i:={z∈(Cs.span A Y)|w z.1+w z.2=i}
def bL A Y w q:=∑i∈uM q,#(br<|SA A Y w i)
def TG(w:Complex->ℤ)(z:PC):=(‖z.1-z.2‖,w z.1-w z.2)
def lk(A Y:Finset Complex)D j w:={z∈(Y×ˢ A)|Js D j w z.1 z.2}
theorem lB(h:GA D j n W q)A Y w:#((lk A Y D j w).image<|TG w)<=W^2*n:=by
 let V:=(lk A Y D j w).image<|TG w;let p(z)(m:z∈V):z.1∈D/\z.2∈j z.1:=by obtain⟨x,K,rfl⟩:=QJ m;exact Qk (Qk K).2
 exact(cB QP QG λr _=>(Fo UP (by intro z f;grind[Qk f])<|λ_ h _ g e=>QG).t<|h.wt r).t<|(Zj h.card).tq JR
def cx(z:PC×PC):PC×PC:=((z.1.2,z.2.1),(z.1.1,z.2.2))
theorem bG(c:0<C)(h:C<=M):∃k:Nat,0<k/\C*k<=M/\M<=2*C*k:=let k:=M/C;let p:=jv h c;⟨k,p,Uv ..,(qv _ c).le.trans<|(NU C (XO:k+1<=2*k)).tq JR⟩
theorem bQ(h:SC n W u q H)i(c:i<=100000:=by decide):W^i<=q:=((pow_le_pow_right₀ (show 1<=W from h.wp) c).t h.ma).t h.d
theorem bu(h:SC n W u q H):q^6*u^1000<=n:=(NK (XD:3≠0)).1<|by rw[mul_pow,<-pow_mul,<-pow_mul];exact(XZ ((pow_le_pow_right₀ (show 1<=u from h.up) (by decide : 1000*3<=100000)).t<|h.PW.t<|YW XD:u^(1000*3)<=q^2)).t<|(le_of_eq JR).t h.s
lemma tY(h:SC n W u q H)j(c:j<=10^18:=by decide):j<=W:=c.t h.bg
theorem U(h:SC n W u q H)j i t(c:j<=10^18:=by decide)(e:i<t:=by decide):j*W^i<=W^t:=(Zj<|tY h j c).t<|(pow_succ' W i).ge.t<|NW h.wp e
structure GG(n W a b l k:Nat):Prop where
 pos:0<k
 lo:W^6*n*a*k<=b*l^2
 hi:b*l^2<=2*(W^6*n*a)*k
 lr:a^2<=W^11*k*l
 fT:a<=W^11*k
end Br
namespace MS
variable{A B:Finset Complex}{L:Finset PC}{p x y z v c h o:Complex}{l f:PC}{k n m t r W:Nat}{U J:Type*}
def lG(l:PC):=‖l.1‖=1/\l.2+l.1*conj l.2=0
def u(l:PC)x:=x-l.1*conj x=l.2
def mK A l:=#(f0 (u l) A)
def db(x:Complex):=x/conj x
def tH(x d:Complex):PC:=(d,x-d*conj x)
def rY x y:=tH x<|db<|y-x
def bS(y z:Complex):PC:=let Z:=-db (y-z);(Z,y-Z*conj z)
theorem UT(h:‖x‖=1):x*conj x=1:=by rw[Ej,ox,h];simp
theorem dN(h:x≠0):‖db x‖=1:=by simp[db,h]
lemma dR x:db x*conj x=x:=by by_cases h:x=0;simp[h];exact div_mul_cancel₀ _<|YM h
theorem LG x(d:‖h‖=1):lG<|tH x h:=by refine ZJ d ?_;simp[tH,map_sub,map_mul];linear_combination-x*UT d
theorem oN x y:u (rY x y) x:=rfl
theorem Ot x y:u (rY x y) y:=let Z:=y-x;by change y-db Z*conj y=x-db Z*conj x;grind[dR Z]
theorem unique(P:u l x)(H:u f x)(i:u l y)(j:u f y)(d:x≠y):l=f:=by grind[u,starRingEnd]
theorem bF y z:z-(bS y z).1*conj y=(bS y z).2:=let e:=dR<|y-z;by grind[bS]
lemma bY y z:bS y z=bS z y:=by
 let h:(bS z y).1=(bS y z).1:=by change-((z-y)/conj (z-y))=_;rw[<-neg_sub y z,map_neg,neg_div_neg_eq];rfl
 exact Ix h.s<|(bF y z).s.t<|h▸rfl
theorem bq(i:y≠z):lG<|bS y z:=by let H:‖(bS y z).1‖=1:=(norm_neg _).t<|dN QG;refine ZJ H ?_;let d:=(bS y z).1;let Z:=y-d*conj z;change Z+d*conj Z=0;rw[map_sub,map_mul,starRingEnd_self_apply];let e:z-d*conj y=Z:=bF y z;linear_combination-e-z*UT H
lemma od(e:u (bS y z) p):(bS y z).1*conj (z-p)=y-p:=by rw[map_sub];let H:p-(bS y z).1*conj p=y-(bS y z).1*conj z:=e;linear_combination H
def X(o:Complex)(l:PC):Complex:=l.2-o+l.1*conj o
lemma Ol(H:lG l)o:X o l+l.1*conj (X o l)=0:=by rw[X,map_add,map_mul,map_sub,starRingEnd_self_apply];linear_combination H.2+o*UT H.1
theorem oi(H:∀l∈L,lG l)(d:∀l∈L,X o l≠0):Ij (X o) (L:Set PC):=λl D m j e=>by grind[X,Ol,mul_right_cancel₀,add_left_cancel]
lemma Og(A:Finset Complex)(L:Finset PC):∃o:Complex,(∀a∈A,a-o≠0)/\∀l∈L,X o l≠0:=by
 let⟨t,Z⟩:=(K (λl=>((l.1-1)/(I*(1+l.1))).re) L).exists_notMem;let v:=1+t*I;let w(l)(H:l∈L):v-l.1*conj v≠0:=λe=>by simp[v,map_one,map_mul,oJ,JI]at e;grind[mul_div_cancel_right₀,UI,MZ,YC]
 let⟨r,i⟩:=((K (λa=>(a/v).re) A)∪(K (λl=>(l.2/(v-l.1*conj v)).re) L)).exists_notMem;exact⟨r*v,λx C e=>i<|Vf _<|QK ⟨x,C,by rw[sub_eq_zero.1 e,mul_div_cancel_right₀ _<|λh=>by have:=congrArg Complex.re h;simp[v]at this,YC]⟩,λl H e=>by rw[X,map_mul,oJ]at e;exact i<|FR _<|QK ⟨l,H,by rw[(by linear_combination e:l.2=(r:Complex)*(v-l.1*conj v)),mul_div_cancel_right₀ _ QG,YC]⟩⟩
lemma Pd(H:lG l)(d:u l x)o:‖X o l-(x-o)‖=‖x-o‖:=by let e:x-l.1*conj x=l.2:=d;rw[norm_sub_rev,(by grind[X]:x-o-X o l=l.1*conj (x-o)),norm_mul,H.1,one_mul,Gj]
lemma iP(H:x≠0)(d:y≠0)(e:‖y-x‖=‖x‖):‖x⁻¹-y⁻¹‖=‖y⁻¹‖:=by rw[(by field_simp:x⁻¹-y⁻¹=(y-x)/(x*y)),norm_div,e,norm_mul,norm_inv];field_simp
section
open Nr.Sw.Circle
def wH(z:Complex):Circle.Lb:=(z,‖z‖)
lemma mw{D:Finset U}{E:Finset J}(p:U->J->Prop)c(v:J->Complex)(q:Ij c (D:Set U))(s:Ij v (E:Set J))(M:∀y∈E,v y≠0)(Z:∀x∈D,∀y∈E,p x y->‖v y-c x‖=‖c x‖)(K:0<k):k^2*(∑y∈E,#{x∈D|p x y})<=2*k^2*#D+6*#E*k^3+4*#D^2:=let V:=i0 v E;let T:=i0 (λx=>wH<|c x) D;let F(u)(m:u∈T):ps u 0:=by obtain⟨x,_,rfl⟩:=QJ m;simp[ps,wH]
 let w(y)(m:y∈V):y≠0:=YQ<|QJ m;let d:=(let B:=V;let n:∀u∈T,0<=u.2:=(λu P=>by obtain⟨x,_,rfl⟩:=QJ P;exact norm_nonneg _);let Q:∀x∈B,∀y∈B,x≠y->#{u∈T|ps u x/\ps u y}<=1:=(λx j y H=>let a:=w _ j;let Y:=w _ H;λq=>by apply vi.2;intro u e v V;let⟨e,i,j⟩:=Qk e;let⟨V,H,d⟩:=Qk V;by_contra w;let D:#({x,y,0}:Finset Complex)<=2:=tP w QG;simp[q,a,Y]at D);(by
  let⟨r⟩:=HR B T;let D(b):1*k^2*(∑u∈T,#(r.Ht b u))<=1*k^2*#T+3*1^2*#B*k^3+2*#T^2:=by refine AA.x ((XD:0<1)) K (λu _ i C=>(r.V.1 C).1) ?_ (λ_ _ H _ V=>r.lU n H V)<|λ_ H _ V=>r.Cy n H V;intro i j K;by_cases d:j<#B;exact le_trans (fc λu H=>let⟨H,C,d⟩:=Qk H;QH ⟨H,(r.V.1 C).2.1,(r.V.1 d).2.1⟩)<|Q _ (r.mb i XO) _ (r.mb j d)<|λe=>(r.b i j K d).ne QG;rw[EZ<|λu _ h=>d (r.V.1 h.2).1,Vy];exact zl _
  let q:=NU (1*k^2)<|ft (s:=T) λu _=>r.y u;rw[sS,mul_add]at q;exact q.t<|(NJ (D true)<|D false).t<|le_of_eq JR:1*k^2*(∑u∈T,#(f0 (ps u) B))<=2*1*k^2*#T+6*1^2*#B*k^3+4*#T^2));by rw[Fj<|λ_ h _ g e=>q h g<|congrArg QP e,Fj s,Dg<|λ_ h _ g e=>q h g<|congrArg QP e] at d;simp at d;refine(XZ ?_).t d;exact(SW D E p)▸ft λx j=>Fo v (λy H=>ZD QG<|Z _ j _ QG QG)<|s.mono YD
end
theorem PZ(D:12<=t)(i:m*t<=n)(w:∀k:Nat,0<k->k^2*n<=2*k^2*r+6*m*k^3+4*r^2):t^2*n<=4*t^2*r+4608*r^2:=by let⟨k,e,H,d⟩:=Br.bG bP D;apply YU<|pow_pos e 2;grind[nA (r^2)<|Nw d 2,NU (t^2) (by linarith[w k e,nA (k^2)<|(NU m H).t i]:k^2*n<=4*k^2*r+8*r^2)]
abbrev rL j H d:=(by let⟨o,w,O⟩:=Og A L;exact PZ j (lower _ _ d) λk i=>mw _ _ _ ZS (oi H O) O (λ_ _ _ m s=>Pd QG s o) i:t^2*(∑l∈L,mK A l)<=_)
abbrev RI{p:PC->Complex->Prop}(s:12<=t)d(P:∀l∈L,∀z∈A,p l z->u l z)(i:∀z∈A,t<=#{l∈L|p l z}):=let⟨o,H,Z⟩:=Og A L;PZ s (lower _ _ i) λk j=>mw p (λl=>(X o l)⁻¹) (λz=>(z-o)⁻¹) (λ_ h _ g e=>oi d Z h g QG) ZS QG (by grind[iP,Pd]) j
def i(B:Finset Complex):=K (λz=>bS z.1 z.2) B.offDiag
def tJ A B t:={l∈(i B)|t<=mK A l/\#A<(mK A l)^2}
def sT A B t:={l∈(i B)|t<=mK A l/\(mK A l)^2<=#A}
def AP(L:Finset PC)x:={l∈L|u l x}
lemma lW(H:l∈i B):lG l:=ZK H λ_z d=>bq (XJ d).2.2
lemma wm(d:y∈B)(e:z∈B)(H:y≠z):bS y z∈i B:=QK QA
lemma AI A L:(∑p∈A,#(AP L p))=∑l∈L,mK A l:=(SW L A u).s
abbrev SK(A B:Finset Complex)(V:24<=t)(F:#A<=n)(Y:40000<=W)C:=show t*(∑l∈sT A B t,(mK A l)^2)<=W^2*#A^2 by let L:=sT A B t;rcases L.eN with H|h;grind[sT];let d(l)(m:l∈L):=ZB m;let⟨r,R,g,i,P,j,Z⟩:=Ck.X (mK A) h QG (λ_ _=>YE.t F) (λs=>s^2) (λ_ _ h=>Nw h 2)<|λ_ h=>pow_pos h _;let⟨l,H⟩:=P;let Q:=(d _<|i H).1;let D:=j _ H;calc _<=_:=XZ Z
 _<=2*r*(W*(#g*(2*r)^2)):=NB XO<|Zj C
 _=8*W*(r^2*(#g*r)):=JR
 _<=_:=XZ (by linarith only[(NU (r^2)<|lower g _<|λx M=>(j x M).1),(rL (XO:12<=r) (L:=g) (A:=A) (λ_ w=>lW<|ZA<|i w)<|λ_ w=>(j _ w).1),nA #A ((Nw D.1 2).t (d _<|i H).2)]:_<=4612*#A^2)
 _=36896*W*#A^2:=JR
 _<=_:=Zj<|by rw[sq];gcongr;omega
abbrev e:=Complex->Complex->Finset Complex
variable{C:e}
def eg(C:e)l y p:=u l p/\¬u l y/\db (y-p)∈C p l.1
def oF C A l y:=f0 (eg C l y) A
def Ad(C:e)A l:=b0 (f0 (u l) A)<|λp=>K (tH p) {h∈(C p l.1)|‖h‖=1}
def aD(C:e)(A B:Finset Complex)l t:={y∈B|t<=#(oF C A l y)}
theorem tC C A l y:#(oF C A l y)<=#{f∈(Ad C A l)|u f y}:=let d(p)(m:p∈oF C A l y):y≠p:=by let⟨_,h,g,_⟩:=Qk m;intro rfl;exact g h
 Fo (λp=>rY p y) (λp P=>let⟨i,h,g,f⟩:=Qk P;QH ⟨Xk ⟨p,QG,QF _<|QH ⟨f,dN QG⟩⟩,Ot ..⟩) λp P q s e=>by change rY p y=rY q y at e;let H:=ZB P;by_contra j;exact H.2.1<|unique (oN p y) H.1 (e.s▸oN ..) (ZB s).1 j▸Ot p y
def Ha C A B t l:=∑y∈aD C A B l t,#(oF C A l y)
def qt C A B t:=∑l∈sT A B t,Ha C A B t l
end MS
namespace Pw
variable{B:Finset Complex}{L:Finset PC}{p x y h:Complex}{k r:Nat}{b α:Type*}{d s:Complex}
open MS
def Rv(B:Finset Complex)d:={z∈(B×ˢ B)|z.1/z.2=d}
def oM B r:={d∈(K (λz=>z.1/z.2)<|B×ˢ B)|r<=#(Rv B d)}
def sa B r d:=if d∈oM B r then(∅:Finset Complex)else(Rv B d).image QP
def hC B r s:=let V:=sa B r;oM B r∪b0 B (λz=>b0 (V<|s/z)<|λu=>b0 (V<|s/z)<|λv=>K (λw=>v/w)<|V<|s/u)
def Mw B r s:=K (λd=>d*s)<|hC B r s
abbrev ai(j:x∈B)(w:y∈B)H i:=(by rw[sa,ite_eq_right i];exact QK ⟨(x,y),QH QA,rfl⟩:x∈sa B r d)
theorem U B r d:#(sa B r d)<=r:=by rw[sa];split_ifs with h;simp;exact Xd.trans<|le_of_not_gt λe=>h<|let⟨p,P⟩:=XE<|(zl _).tl e;QH ⟨QK ⟨p,(Qk P).1,(Qk P).2⟩,e.le⟩
theorem uA{E}[DecidableEq α]{F:b->Finset α}(h:∀i,#(F i)<=k):#(b0 E F)<=#E*k:=UL.trans<|Ur _ _ QG
theorem mZ(H:0<r)(i:#B<=r^4)s:#(Mw B r s)<=2*r^7:=by rw[two_mul];exact Xd.trans<|YG.t<|NJ (let a:=H;by let H:=lower (oM B r) _<|λd m=>(Qk m).2;unfold Rv at H;rw[fF]at H;let j:=H.t YE;rw[Fa,<-sq]at j;exact jN)<|le_trans (uA (k:=r*(r*r)) λz=>le_trans (uA λu=>le_trans (uA<|λ_=>Xd.trans<|U ..)<|Zj<|U ..)<|Zj<|U ..)<|(Zj i).tq JR
def c(p x y:Complex):=(x-p)/(y-p)
variable{w:Complex}{E:Bool}{V:Circle.Lb}
def Ra(w x:Complex):=(w*x).im/(w*x).re
lemma eR(hw:w≠0)(H:(w*x).re≠0)(i:(w*y).re≠0):db x=db y↔Ra w x=Ra w y:=by unfold db Ra;let Q:=conj x;rw[div_eq_div_iff (by simpa using(by rintro rfl;simp at H))<|by simpa using(by rintro rfl;simp at i),(by rw[map_mul,map_mul,(JR:w*x*(conj w*conj y)=w*conj w*(x*conj y)),(JR:w*y*(conj w*Q)=w*conj w*(y*Q))];simp_all:x*conj y=y*Q↔(w*x)*conj (w*y)=(w*y)*conj (w*x)),div_eq_div_iff H i];simp[Complex.ext_iff,qx,XC,Cz,Cq];grind
def WS w h:=∃x:Complex,(w*x).re≠0/\-db x=h
def se(w h:Complex):Real:=if e:WS w h then Ra w (Classical.choose e)else 0
def oE w(E:Bool)h:=if E then-(se w h)else se w h
abbrev m W H:=(by rw[se,dite_eq_left ⟨x,H,rfl⟩];exact(eR W QG H).1 QG:se w (-db x)=Ra w x)
lemma sv(W:w≠0)V E(h:Circle.X w x≠Circle.X w y):t w V E y-t w V E x=-oE w E (bS x y).1*(xC w V y-xC w V x):=by unfold oE t xC;cases E<;>simp only[KB,ite_false,ite_true,neg_neg,(by change se w (-db (x-y))=_;rw[m W<|by rw[mul_sub,Nx];exact XW h,Ra,mul_sub,Nx,Kx];rfl:se w (bS x y).1=(Circle.Y w x-Circle.Y w y)/(Circle.X w x-Circle.X w y))]<;>field_simp[XW h]<;>ring
def field L p:=K QP<|AP L p
def g w E L p d:=#{c∈(field L p)|oE w E c<oE w E d}
def ix w E L p r d:=g w E L p d/r^4
def Z w E L p r k:={d∈(field L p)|WS w d/\ix w E L p r d=k}
def tx(w:Complex)(E:Bool)(L:Finset PC)(r:Nat):e:=λp d=>Mw (Z w E L p r<|ix w E L p r d) r d
abbrev ER j h:=show g w E L p x<g w E L p y from card_lt_card<|⟨λz H=>YQ<|Qk H,λe=>lt_irrefl _ (Qk<|e<|QH<|ZJ j h).2⟩
theorem ay(W:w≠0)(R:0<r)E L p k:#(Z w E L p r k)<=r^4:=by
 rw[<-Yc<|r^4];let Q:=g w E L p;refine Fo (λd=>Q d % r^4) (λ_ _=>XQ<|Nat.mod_lt _ bP) λx j y D G=>?_;let⟨j,H,n⟩:=Qk j;let⟨D,i,J⟩:=Qk D;let O:=by change Q x % r^4=Q y % r^4 at G;rw[ix]at n J;exact(Xv _<|r^4).s.t<|by rw[G,n,<-J,Xv]
 let c:oE w E x=oE w E y:=le_antisymm ?_ ?_;obtain⟨x,H,rfl⟩:=H;obtain⟨y,i,rfl⟩:=i;rw[(eR W H i).2<|by cases E<;>simpa[oE,m W H,m W i]using c];exact le_of_not_gt λh=>(ER D h).ne O.s;exact le_of_not_gt λh=>(ER j h).ne O
end Pw
namespace Dk
section
open MS Pw
variable{B X Y:Finset Complex}
section
variable{w:Complex}
def Bf w(X Y:Finset Complex):=∀x∈X,∀y∈Y,Circle.X w x<Circle.X w y
def Vi w(B X:Finset Complex):=let Z:=Circle.X w;∀x∈X,∀y∈X,∀z∈B,Z x<Z z->Z z<Z y->z∈X
lemma order(K:Ij (Circle.X w) (B:Set Complex)):∃T:Finset<|Finset Complex,#B<=5*#T+4/\(∀X∈T,X⊆B/\#X=5/\Vi w B X)/\∀X∈T,∀Y∈T,X≠Y->Bf w X Y\/Bf w Y X:=by
 let⟨p,U,u,o⟩:=Circle.eU K;let I:=fC<|#B/5;let D(i:Nat):=Ico (5*i)<|5*i+5;let F(i:Nat):=i0 p<|D i;let H(i)(m:i∈I)(j)(h:j∈D i):j<#B:=Yz (XM m)<|mem_Ico.1 h;let r(i)(m:i∈I):#(F i)=5:=by rw[(rfl:F i=i0 p _),Fj<|λj L l P G=>YQ<|lt_trichotomy j l];simp[D]
 let S(i j)(J:j∈I)(W:i<j):Bf w (F i)<|F j:=by intro x d y f;apply ZK d;intro a A;grind
 let G(i)(M:i∈I)(j)(J:j∈I)(W:i<j):F i≠F j:=λh=>let⟨x,d⟩:=XE (by rw[r i M];decide:0<#(F i));lt_irrefl _<|S _ _ J W _ d _<|h▸d;refine⟨i0 F I,?_,?_,?_⟩;rw[Fj<|λi M j J e=>QG,Yc];omega;intro X v;apply ZK v;exact λi M=>⟨Yg.2<|λ_ m=>U _<|H _ M _ m,r _ M,λx d y f z Z g k=>by obtain⟨a,A,rfl⟩:=QJ d;obtain⟨b,q,rfl⟩:=QJ f;rw[u]at Z;obtain⟨c,V,rfl⟩:=QJ Z;exact QF _<|mem_Ico.2 ⟨QG,QG⟩⟩;intro X d Y f Q;obtain⟨i,M,rfl⟩:=QJ d;obtain⟨j,J,rfl⟩:=QJ f;exact QG
end
variable{x y w:Complex}{t:Nat}{E:Bool}{V:Circle.Lb}{U:Finset Circle.Lb}
abbrev PK:=Σ _:Circle.Lb,Finset Complex
def Mk w E B V:=l (Circle.a w E V) B
structure Ly(w:Complex)(E:Bool)(B:Finset Complex)(U:Finset Circle.Lb)(T:Finset PK):Prop where
 z:w≠0
 mono:Ij (Circle.X w) (B:Set Complex)
 ring:∀s∈T,s.1∈U
 pQ:∀s∈T,s.2⊆Mk w E B s.1
 h:∀s∈T,#s.2=5
 j:∀s∈T,Vi w (Mk w E B s.1) s.2
 split:∀s∈T,∀e∈T,s.1=e.1->s≠e->Bf w s.2 e.2\/Bf w e.2 s.2
variable{s d:PK}{T:Finset PK}(h:Ly w E B U T)
include h
theorem Ly.ID(S:s∈T):s.2⊆B:=(h.pQ _ S).t YD
abbrev Ly.a S(M:x∈s.2):=ZB<|h.pQ _ S M
abbrev Ly.on S M:=show‖x-s.1.1‖=s.1.2 from(h.a S M).1
abbrev Ly.r(S:s∈T)M a(D:x≠y):=show _≠_ from λe=>D<|h.mono (h.ID S M) (h.ID S a) e
abbrev Ly.xD S b O M(a:x∈d.2):=by by_contra n;rcases h.split s S d b (Ix O<|(h.on S M).s.t<|O.s▸h.on b a) n with D|D;exact lt_irrefl _<|D _ M _ a;exact lt_irrefl _<|D _ a _ M
abbrev Ly.center(S:s∈T)M a(D:x≠y):=let Z:=-(db<|x-y);(let p:=s.fst.1;(let H:(x-p)*conj (x-p)=(y-p)*conj (y-p):=by rw[Ej,ox,(h.on S M).t (h.on S a).s,Ej,ox]
 by rw[map_sub]at H;change p-Z*conj p=x-Z*conj y;grind[dR<|x-y]:u (bS x y) p))
end
open MS Pw
variable{A B Y:Finset Complex}{L R:Finset PC}{x y w:Complex}{l f:PC}{t r:Nat}{E:Bool}{U:Finset Circle.Lb}{C:e}{s d:PK}{T:Finset PK}
def hH(R:Finset PC)(s:PK):=∃l∈MS.i s.2,l∈R
def gp w E L r(s:PK):=let Q:=ix w E L s.1.1 r;∃l∈MS.i s.2,∃f∈MS.i s.2,Q l.1<Q f.1
def pr(U:Finset Circle.Lb)L:=∑V∈U,#(AP L V.1)
def CV(U:Finset Circle.Lb)L r:=∑V∈U,#(AP L V.1)/r^4
section
variable(h:Ly w E B U T)
include h
theorem Ly.V(S:s∈T)(H:l∈MS.i s.2):∃x∈s.2,∃y∈s.2,Circle.X w x<Circle.X w y/\bS x y=l:=by obtain⟨⟨x,y⟩,P,rfl⟩:=QJ H;let⟨D,O,a⟩:=XJ P;rcases lt_or_gt_of_ne (h.r S D O a)with e|e;exact QG;exact⟨y,O,x,D,e,bY ..⟩
theorem Ly.b(S:s∈T)(D:l∈MS.i s.2):u l s.1.1:=by obtain⟨⟨x,y⟩,P,rfl⟩:=QJ D;let⟨M,a,O⟩:=XJ P;exact h.center S M a O
theorem Ly.lt(S:s∈T)(M:d∈T)(H:s.1=d.1)(b:Bf w s.2 d.2)(c:l∈MS.i s.2)(F:f∈MS.i d.2):oE w E l.1<oE w E f.1:=by obtain⟨x,j,y,a,D,rfl⟩:=h.V S c;obtain⟨z,Z,u,i,O,rfl⟩:=h.V M F;exact let e:=s.fst;let g:=h.z;let k:=h.a S j;let m:=h.a S a;let p:=H.s▸h.a M Z;let q:=H.s▸h.a M i;let r:=(b _ a _ Z).le;let Z:=Circle.X w e.1;by by_contra! h;exact gR ((cE m).t (cE p).s) (by unfold xC;linarith) (cd m) (cd p) (Ni ((cE k).t (cE m).s) (sub_lt_sub_right D Z)<|sv g e E D.ne).2<|(add_le_add_right (mul_le_mul_of_nonneg_right (neg_le_neg h)<|cd p) _).tl (Ni ((cE p).t (cE q).s) (sub_lt_sub_right O Z)<|sv g e E O.ne).1
end
def n C A t x y:=if mK A (bS x y)<t then f0 (u<|bS x y) A else if#(oF C A (bS x y) x)<t then oF C A (bS x y) x else∅
theorem PQ C A t x y:#(n C A t x y)<=t:=by rw[n];split_ifs with h h;exact h.le;exact h.le;simp
def Vh C A t(s:PK):=∃x∈s.2,∃y∈s.2,x≠y/\s.1.1∈n C A t x y
def iu C A B(L:Finset PC)t(s:PK):=∃l∈L,∃x∈s.2,x∈aD C A B l t/\s.1.1∈oF C A l x
def PA C A B L t:=∑l∈L,Ha C A B t l
abbrev Ly.o(h:Ly w E B U T) ms W(b:∀x∈s.2,∀y∈s.2,x≠y->bS x y∈L)(J:¬gp w E L r s):=let K:=s.1.1;show∃x∈s.2,∃y∈s.2,x≠y/\eg (tx w E L r) (bS x y) x K by let hp(x)(mx:x∈s.2):x≠K:=XV<|norm_pos_iff.1<|(h.on ms mx).s▸W;let bZ:=ix w E L K r;let⟨k,v⟩:=(by rcases(MS.i s.2).eN with D|⟨f,O⟩;simp_all;exact⟨bZ f.1,λl m=>le_antisymm (le_of_not_gt λe=>J ⟨_,O,_,m,e⟩)<|le_of_not_gt λe=>J ⟨_,m,_,O,e⟩⟩:∃k,∀l∈MS.i s.2,bZ l.1=k);let F(x)(mx:x∈s.2)(y)(my:y∈s.2)(e:x≠y):(bS x y).1∈Z w E L K r k:=QH ⟨(QF _<|QH ⟨b _ mx _ my e,h.center ms mx my e⟩),⟨x-y,by rw[mul_sub,Nx];exact XW<|h.r ms mx my e,rfl⟩,v _<|wm mx my e⟩;let B:=Z w E L s.fst.1 r k;let X:=s.snd;let p:=s.fst.1;let G:∀x∈X,∀y∈X,x≠y->u (bS x y) p:=λ_ m _ n=>h.center ms m n;let⟨x,mx,y,my,e,I⟩:∃x∈X,∃y∈X,x≠y/\db (x-p)∈Mw B r (bS x y).1:=(by
 let f:=(X.equivFinOfCardEq<|h.h _ ms).symm;let z i:=(f i).1;let H (i):z i∈X:=(f i).2;let n {i j}(h:i≠j):z i≠z j:=λe=>h<|f.j<|Subtype.ext e;let s i j:=(bS (z i)<|z j).1;let d i j:=c p (z i)<|z j;let D (i j k:Fin 5)(O:i≠k:=by decide)(V:j≠k:=by decide):s i k/s j k=d i j:=(let a:=z k;(by
  unfold c;conv_rhs=>rw[<-od<|G _ (H i) _ (H k)<|n O,<-od<|G _ (H j) _ (H k)<|n V]
  exact(mul_div_mul_right _ _ (by simpa only[ne_eq,map_eq_zero] using XW<|hp _<|H k:conj (a-p)≠0)).s:_=c p (z i) (z j)));let w (i j:Fin 5)(h:i≠j:=by decide):s i j∈B:=QG
 suffices ∃i j:Fin 5,i≠j/\d i j∈hC B r (s i j) by let⟨i,j,h,m⟩:=this;exact⟨_,H i,_,H j,n h,QK ⟨_,m,(let a:=z i;(by let i:=od (by rw[bY];exact(G _ (H i) _ (H j)<|n h));rw[bY] at i;unfold db c;change _=_/conj (a-p);by_cases q:a=p;simp[q];apply(eq_div_iff<|by simpa only[ne_eq,map_eq_zero] using XW q).2;rw[mul_assoc,i,div_mul_cancel₀ _<|XW<|hp _<|H j]:c p a (z j)*(bS a<|z j).1=_))⟩⟩
 by_cases h:d 0 1∈oM B r;exact⟨0,1,XD,Vf _ h⟩;by_cases g:d 2 3∈oM B r;exact⟨2,3,XD,Vf _ g⟩;exact⟨0,2,XD,FR _<|Xk ⟨s 1 2,w 1 2,by rw[D 0 1 2];exact Xk ⟨s 0 3,ai (w 0 3) (w 1 3) (D 0 1 3) h,Xk ⟨s 0 4,ai (w 0 4) (w 1 4) (D 0 1 4) h,by rw[(by change(bS ..).1/(bS ..).1=_;rw[bY (z 0)<|z 2,bY (z 0)<|z 3];exact D 2 3 0:s 0 2/s 0 3=d 2 3)];exact QK ⟨s 2 4,ai (w 2 4) (w 3 4) (D 2 3 4) g,D 0 2 4⟩⟩⟩⟩⟩);exact⟨x,mx,y,my,e,h.center ms mx my e,(let H:=e;λe=>H<|sub_left_inj.1<|e.t (bF x y).s),by unfold tx;grind[wm]⟩
def Fe A Y B U w E t r:=let Z:=sT A Y t;pr U (MS.tJ A Y t)+CV U Z r+PA (tx w E Z r) A B Z t
variable(h:Ly w E B U T)
include h
lemma Ly.cS(O:∀V∈U,V.1∈A)(F:∀V∈U,0<V.2)(J:B⊆Y)t r:#T<=Fe A Y B U w E t r+#(f0 (Vh (tx w E (sT A Y t) r) A t) T):=by
 let X:=sT A Y t;let L:=X;let C:=tx w E L r;let f:=Vh C A t;let p:=hH<|MS.tJ A Y t;let H:T⊆f0 p T∪f0 (gp w E L r) T∪f0 (iu C A B L t) T∪f0 f T:=by
  intro s m;let D:=h.ring s m;let P:=O _ D;let g:=F _ D;let k:=J;let K:let C:=tx w E X r
   p s\/gp w E X r s\/Vh C A t s\/iu C A B X t s:=(by dsimp only;by_cases a:p s;exact Or.inl a;right;by_cases H:gp w E X r s;exact Or.inl H;right;by_cases c:Vh (tx w E X r) A t s;exact Or.inl c;right;let D(x)(M:x∈s.2)(z)(Z:z∈s.2):=(λD=>(by
    let b:t<=mK A (bS x z):=by refine le_of_not_gt λe=>c ⟨x,M,z,Z,D,?_⟩;rw[n,ite_eq_left e];exact QH ⟨P,h.center m M Z D⟩
    let O:=wm (k<|h.ID m M) (k<|h.ID m Z) D;exact QH ⟨O,b,le_of_not_gt λh=>a ⟨_,wm M Z D,QH ⟨O,b,h⟩⟩⟩:bS x z∈X));let⟨x,M,y,j,e,J⟩:=h.o m g D H;let O:=D x M y j e;let K:=ZD P J;exact⟨_,O,x,M,ZD (h.ID m M)<|le_of_not_gt λeB=>c ⟨_,M,_,j,e,by rwa[n,ite_eq_right (Qk O).2.1.not_gt,ite_eq_left eB]⟩,K⟩);simp
  tauto
 exact(fc H).t (YG.t (NZ (YG.t (NJ (YG.t (NJ (let R:=tJ A Y t;by choose! f D using λs (S:s∈(f0 (hH R) T))=>show ∃l∈MS.i s.2,l∈R from(Qk S).2;unfold pr;rw[<-xi];refine Fo (λs=>⟨s.1,f s⟩) (λs S=>let i:=ZA S;Zt.2 ⟨h.ring _ i,QH ⟨(D s S).2,h.b i (D s S).1⟩⟩) ?_;intro s S d M e;let H:=congrArg (λz:Σ _:Circle.Lb,PC=>z.1) e;let a:=ZA S;let O:=ZA M;let c:=(D s S).1;have b:=(D d M).1;rw[<-(QG:f s=f d)] at b;by_contra o;rcases h.split _ a _ O H o with v|v;exact lt_irrefl _<|h.lt a O H v c b;exact lt_irrefl _<|h.lt O a H.s v b c) ((by
 let G:=f0 (gp w E L r) T;let N:=ix w E L;choose! f F g o b using λs (S:s∈G)=>show ∃l∈MS.i s.2,∃f∈MS.i s.2,N s.1.1 r l.1<N s.1.1 r f.1 from(Qk S).2;let c (s:PK):=N s.1.1 r (f s).1;let j {s d}(S:s∈G)(M:d∈G)(D:s.1=d.1)(O:Bf w s.2 d.2):c s<c d:=(b s S).te<|by unfold c;rw[<-D];exact Nat.div_le_div_right<|fc λz H=>QH ⟨(Qk H).1,(Qk H).2.te<|(h.lt (Qk S).1 (Qk M).1 D O (o _ S)<|F _ M).le⟩
 let I (V:Circle.Lb):=fC<|#(AP L V.1)/r^4;rw[(show CV U L r=#(U.sigma I) by simp[CV,xi,I])];refine Fo (λs=>⟨s.1,c s⟩) (λs S=>Zt.2 ⟨h.ring _ (Qk S).1,XQ<|(b s S).te<|Nat.div_le_div_right<|YE.t Xd⟩) λs S d M e=>?_;let D:=congrArg (λz:Σ _:Circle.Lb,Nat=>z.1) e;let a:=congrArg (λz:Σ _:Circle.Lb,Nat=>z.2) e;by_contra J;rcases h.split _ (Qk S).1 _ (Qk M).1 D J with v|v;·exact(j S M D v).ne a
 exact(j M S D.s v).ne a.s):_)))<|by
  have H (s)(m:s∈(f0 (iu C A B L t) T)):∃l∈L,∃x∈s.2,x∈aD C A B l t/\s.1.1∈oF C A l x:=(Qk m).2;choose! f u x O D hp using H;let Q (l):=(aD C A B l t).sigma<|oF C A l;rw[<-(by simp[Q,PA,Ha,xi]:#(L.sigma Q)=PA C A B L t)];exact Fo (λs=>⟨f s,x s,s.1.1⟩) (λs m=>Zt.2 QG) λs S d M e=>let D:x s=x d:=QG;h.xD (Qk S).1 (Qk M).1 QG (O _ S) QG)) _))
end Dk
namespace KL
open MS Pw Dk
variable{A B Y:Finset Complex}{x y w:Complex}{k t r:Nat}{E:Bool}{U:Finset Circle.Lb}{C:e}{s:PK}{T:Finset PK}
def kp C A t(s:PK)(Y:Finset Complex):=∃x∈s.2,∃y∈s.2,x≠y/\s.1.1∈n C A t x y/\x∈Y/\y∈Y/\∀z∈Y,z∈s.2->z=x\/z=y
open AA
variable{I:Circle.Rw Y U}
def px C A t x y:=n C A t x y∪n C A t y x
def sE(I:Circle.Rw Y U)E C A t:={e∈(ed U<|I.Ht E)|e.1.1∈px C A t (I.p<|AA.d.a e) (I.p<|AA.d.b e)}
lemma dw(I:Circle.Rw Y U)(h:Ly I.w E B U T)(W:Y⊆B)(S:s∈T)(K:kp C A t s Y):∃e∈sE I E C A t,e.1=s.1/\I.p (AA.d.a e)∈s.2:=by let V:=Circle.X I.w;let⟨x,F,y,Z,J,o,M,v,q⟩:∃x∈s.2,∃y∈s.2,V x<V y/\s.1.1∈px C A t x y/\x∈Y/\y∈Y/\∀z∈Y,z∈s.2->z=x\/z=y:=(by let⟨x,D,y,O,g,o,M,v,q⟩:=K;rcases lt_or_gt_of_ne (h.r S D O g)with e|e;exact⟨_,D,_,O,e,Vf _ o,M,v,q⟩;exact⟨_,O,_,D,e,FR _ o,v,M,QG⟩);let L(z)(m:z∈Y):∃i<#Y,I.p i=z:=YQ I.ve;obtain⟨i,u,rfl⟩:=L _ M;obtain⟨j,P,rfl⟩:=L _ v;refine⟨⟨s.1,i,j⟩,ZD (md.2 ⟨h.ring _ S,I.V.2 ⟨u,h.a S F⟩,I.V.2 ⟨P,h.a S Z⟩,(lt_of_not_ge λe=>J.ng<|I.mono e u),?_⟩) o,rfl,F⟩;intro l G H;by_contra! c;let K:=I.V.1 G;let D:=I.b _ _ H K.1;let O:=I.b _ j c P;let R:=I.mb l K.1;rcases q _ R (h.j s S (I.p i) F (I.p j) Z _ (QH QG) D O)with e|e;exact D.ne<|congrArg _ e.s;exact QG
theorem GS{u c}(h:Circle.GD w u B)(D:c⊆u)(O:Y⊆B):Circle.GD w c Y:=λ_ m _ n a _ g=>h _ (D m) _ (D n) a _<|O g
def nb w E B U:=∑V∈U,#(Mk w E B V)
lemma BM(v:w≠0)(o:Ij (Circle.X w) (B:Set Complex))(c:Circle.GD w U B)(O:∀V∈U,V.1∈A)(D:∀V∈U,0<V.2)(F:B⊆Y)(u:0<t)(K:0<k)(r:Nat)(E:Bool):t*k^2*nb w E B U<=t*k^2*(5*Fe A Y B U w E t r+4*#U)+1920*t^2*#B*k^3+320*#U^2:=by let⟨T,h,H⟩:=((by
  choose D h using λV:Circle.Lb=>order (B:=Mk w E B V)<|o.mono YD;exact⟨U.sigma D,⟨v,o,λ_ m=>(Zt.1 m).1,QG,QG,QG,QG⟩,let a:=ft (s:=U) λV _=>(h V).1;by rw[xi];rwa[sS,<-VF,Fq,smul_eq_mul,mul_comm _ 4]at a⟩):∃T:Finset PK,Ly w E B U T/\(∑V∈U,#(Mk w E B V))<=5*#T+4*#U);unfold nb;linarith only[NU (t*k^2) H,NU (5*t*k^2)<|h.cS O D F t r,((let a:=D;let b:=tx w E (sT A Y t) r;show t*k^2*#(l (Vh b A t) T)<=32*(12*t^2*#B*k^3+2*#U^2)by
 let⟨Y,D,S⟩:∃Y⊆B,#(l (Vh b A t) T)<=32*#{s∈T|kp b A t s Y}:=(by
 let G:=l (Vh b A t) T;let Q:=kp b A t;let H (s)(m:s∈G):=(let b:=h.ID (Qk m).1;let c:=h.h _ (Qk m).1;show #B.powerset<=32*#(l (Q s) B.powerset) by
 let⟨x,o,y,q,F,P⟩:=(Qk m).2;let H:#(B \ s.2).powerset<=#(l (Q s) B.powerset):=by
   refine Fo (λV=>nI x<|nI y V) ?_ ?_;intro V v;let O:=Zw.1 v;refine QH ⟨QG,x,o,y,q,F,P,Yr ..,Yt<|Yr ..,?_⟩;intro z Z h;rcases Ym.1 Z with rfl|e;exact Or.inl rfl;rcases Ym.1 e with rfl|e;exact Or.inr rfl;exact QG;let D (V)(m:V∈(B \ s.2).powerset):nI x (nI y V) \ s.2=V:=by let O:=Zw.1 m;apply Finset.ext;intro z;simp;constructor;rintro⟨rfl|rfl|m,h⟩;exact False.elim<|h o;exact False.elim<|h q;exact m;exact QG
   exact λV m L n e=>QG
 refine le_trans ?_<|XZ H;rw[card_powerset,card_powerset,Iz b,c,(XD:32=2^5),<-pow_add];have:=fc b;rw[(XO:5+(#B-5)=#B)]);let O:=lower G _ H;rw[<-VF,SW G _ Q] at O;let N:=powerset_nonempty B;let⟨Y,u,M⟩:=Qx B.powerset (λY=>#{s∈G|Q s Y}) N;refine⟨Y,Zw.1 u,NN ?_<|XH N⟩;let D:=O.t<|XZ<|Ur _ _ M;rw[mul_left_comm,mul_comm #B.powerset] at D;exact D.t<|Zj<|XZ<|fc<|UF _ YD);let⟨p,P,O,q⟩:=Circle.eU (B:=Y)<|h.mono.mono D;let I:Circle.Rw Y U:=⟨w,h.z,GS c Subset.rfl D,p,P,O,q⟩;have J:=fc D;let C:=sE I E b A t;calc _<=32*(t*#C*k^2):=ZW<|XZ<|S.t<|XZ<|by choose! f F O c using λs (S:s∈{s∈T|kp b A t s Y})=>dw I h D (Qk S).1 (Qk S).2;refine Fo f F ?_;intro s S d D e;let H:=c _ S;rw[e] at H;exact h.xD (Qk S).1 (Qk D).1 QG H<|c _ D
 _<=_:=le_trans (le_trans (by gcongr;omega)<|ZU<|show(2*t)*#C*k^2<=12*t^2*#Y*k^3+2*#U^2 by let G:=ed U<|I.Ht E;let D:C⊆G:=YD;let v:AA.d.j G #Y:=AA.vD<|λ_ _ _ h=>(I.V.1 h).1;let O:=λV h=>(a V h).le;exact(En.CN XO K (by intro i j;refine le_trans (Fo (λe=>e.1.1) ?_ ?_) (by rw[two_mul];exact YG.t<|NJ (PQ ..)<|PQ ..:#(px b A t (I.p i)<|I.p j)<=2*t);intro e c;let⟨c,D,O⟩:=Qk c;rw[<-D,<-O];exact(Qk c).2;intro e c f F h;let⟨c,D,O⟩:=Qk c;let⟨F,H,o⟩:=Qk F;let q:=(I.V.1 (md.1 (Qk c).1).2.1).2.1;let u:=(I.V.1 (md.1 (Qk F).1).2.1).2.1;unfold Circle.ps at q u;change e.1.1=f.1.1 at h;rw[D,h] at q;rw[H] at u;exact Ee (Ix h<|q.s.t u) (D.t H.s)<|O.t o.s) (v.sub D)<|(dG<|λ_ _ m _ n=>I.lU O m n).sub D).t<|(Nj ((let a:=C;let b:=lf<|I.k E;ft λi _=>fc<|UF _<|fb (UF _ D)<|UF _ D).t<|TT<|λ_ m _ n=>I.Cy O m n) _).tq JR) XG))]
end KL
end Cr
end Nr
end
