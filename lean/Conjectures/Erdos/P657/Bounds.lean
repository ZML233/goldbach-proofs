import Conjectures.Erdos.P657.Powers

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
open Cr.Gr Cr.Gl
namespace Cr
open Real
namespace Tn
variable{P A B X U:Finset Complex}{D:Finset Real}{a x y z t:Complex}{r s h:Real}{n C T k:Nat}{α I:Type}
lemma pP{α I}{A}{B}(H:(n0 B)){r:α->I->Prop}[∀x,DecidablePred<|r x][∀y,DecidablePred<|λx=>r x y](h:∀x∈A,T<=k*#(l (r x) B)):∃b∈B,#A*T<=k*#B*#{x∈A|r x b}:=let d{n}{w:I->Nat}(h:n<=k*∑a∈B,w a):∃a∈B,n<=k*#B*w a:=(let⟨a,H,b⟩:=Qx B w H;⟨a,H,h.t<|by rw[mul_assoc];exact XZ<|by simpa using ft b⟩);d<|le_trans (le_of_eq ZS)<|le_trans (ft h)<|le_of_eq<|by simp only[<-VF,FW];rw[YF]
def Z(U:Finset Complex)r:=∀x∈U,∀y∈U,‖x-y‖<=r
theorem Qp{c}(p:0<c)(J:0<s):∃k:Nat,∀(A:Finset Complex)(x:Complex)(r:Real),0<r->(∀y∈A,‖y-x‖<=c*r)->∃U⊆A,#A<=k*#U/\Z U (s*r):=by
 let⟨B,_,l,g⟩:=(isCompact_closedBall (0:Complex) c).finite_cover_balls (XB:0<s/2);let G(z:Complex)(o:‖z‖<=c):∃t∈l.toFinset,‖z-t‖<s/2:=by simpa[Metric.mem_ball,dist_eq_norm]using g<|YM o
 refine⟨#l.toFinset,?_⟩;intro A x r H h;let f:=λy:Complex=>(y-x)/r;let F(y)(i:y∈A):1<=1*#{t∈l.toFinset|‖f y-t‖<s/2}:=by rw[one_mul];exact XH<|let⟨t,q,w⟩:=G (f y) (by rw[norm_div,cr,XR H.le];exact(div_le_iff₀ H).2<|h y i);⟨t,QG⟩
 let⟨t,_,Y⟩:=pP (let⟨t,h,_⟩:=G 0<|YM p.le;QG) F;rw[mul_one,one_mul]at Y;refine⟨_,YD,Y,?_⟩;intro y i z o;let g:=norm_sub_le_norm_sub_add_norm_sub (f y) t<|f z;rw[norm_sub_rev t]at g;let h:‖f y-f z‖<=s:=YA (ZB i)<|ZB o;rw[<-sub_div,sub_sub_sub_cancel_right,norm_div,cr,XR H.le]at h;exact(div_le_iff₀ H).1 h
def Bw P n T s:=∃A⊆P,∃B⊆P,∃a∈A,∃b∈B,a≠b/\n<=T*#A/\n<=T*#B/\Z A (s*‖b-a‖)/\Z B (s*‖b-a‖)
theorem Z.u(H:Z A r)(h:r<=s):Z A s:=λx c y f=>(H x c y f).t h
theorem Jw(C:Nat)(hs:0<s):∃T:Nat,∀n>6,∀P D,Dt P D n C->Bw P n T s:=by let X:=(0:Real);let⟨k,hk⟩:=Qp (hN:X<1) (hN:X<1/8);let⟨j,hj⟩:=Qp (hN:X<2) (bP:0<s/2);let K:=2*k;let L:=6*K*C;refine⟨K*j+L*j,?_⟩;intro n hn P D q;let H:0<n:=XO;let⟨r,hr,⟨c,hc⟩,Q⟩:∃r:Real,0<r/\(∃x,n<=2*#{y∈P|‖y-x‖<=r})/\∀x∈P,n<=2*#{y∈P|r<=‖y-x‖}:=(by
 let G:=λr=>∃x:Complex,n<=2*#{y∈P|‖y-x‖<=r};have hc:=q.iE;have c:(n0<|f0 G D):=have f:=XE (XO:0<#P);let⟨x,i⟩:=f;let⟨y,H,h⟩:=Qx P (λz=>‖z-x‖) f;⟨_,QH ⟨q.cQ y H x i,x,by rw[Yi h];omega⟩⟩;let r:=(f0 G D).min' c;let⟨F,h⟩:=Qk<|gF _ c;change G r at h;refine⟨r,?_,h,?_⟩
 · rcases(q.pos r F).eq_or_lt with g|g;·let⟨x,i⟩:=h;let N:={y∈P|‖y-x‖=r};have M:{y∈P|‖y-x‖<=r}⊆N:=λy H=>QH ⟨ZA H,(Qk H).2.antisymm<|g ▸ norm_nonneg _⟩;have:=(fc M).t (le_trans (fc (t:={x}) λy H=>have c:=(Qk H).2;jg.2<|sub_eq_zero.1<|norm_eq_zero.1<|c.t g.s) ZS:#N<=3);omega
   exact g
 intro x i;by_contra! h;let A:={y∈P|¬r<=‖y-x‖};have f:n<=2*#A:=by have c:=cA (s:=P)<|λy=>r<=‖y-x‖;unfold A;omega
 let⟨y,H,h⟩:=Qx A (λz=>‖z-x‖)<|XE XO;let⟨H,hg⟩:=Qk H;exact hg<|ks _ _<|QH ⟨q.cQ y H x i,x,f.t<|XZ<|fc (QG)⟩);let⟨A,G,hA,F⟩:=hk {y∈P|‖y-c‖<=r} c r hr ZS;let J:=G.t<|KF ..;let w:n<=K*#A:=QG;let⟨x,O⟩:=XE<|NY<|H.te w;rw[one_div,inv_mul_eq_div] at F;let N:=J O;let⟨d,Z,hr',Y,f,hu,h⟩:=(let B:={y∈P|r<=‖y-x‖};let l:=H;let ub:=KF ..;let m:=Q x N;let p:∀y∈B,r<=‖y-x‖:=QG;(let R (b:Complex)(d:Real):=∃y∈A,‖y-b‖=d;let W (b)(h:b∈B):#A<=3*#(f0 (R b) D):=Eg (f:=λy=>‖y-b‖) (λy H=>QH ⟨q.cQ y (J H) b<|ub h,y,H,rfl⟩) 3 λd _=>le_trans (Fo (t:={d}) (λz=>‖z-b‖) (λ_ u=>QG) λ_ u _ v=>q.d b (ub h) _ QG _ QG) ZS;let⟨d,_,W⟩:=pP (show(n0 D) from⟨_,q.cQ x N x N⟩) (r:=R) W;let Y:={b∈B|R b d};let H:n<=6*K*C*#Y:=by apply NO _ l;exact ZW<|ZY (NB m w)<|(XZ<|W.t<|Zj<|XZ q.ma:2*K*(#B*#A)<=2*K*(3*(C*n)*#Y))
 let h (b)(h:b∈Y):r<=2*d/\∀a∈A,d/2<=‖b-a‖/\‖b-a‖<=2*d:=by
  let⟨m,y,H,i⟩:=Qk h;rw[norm_sub_rev] at i;let hm:r<=2*d:=by linarith[p b m,norm_sub_le_norm_sub_add_norm_sub b y x,F y H x O]
  refine⟨hm,λa w=>?_⟩
  constructor<;>linarith[norm_sub_le_norm_sub_add_norm_sub b y a,norm_sub_le_norm_sub_add_norm_sub b a y,F y H a w,F a w y H]
 let⟨b,m⟩:=XE<|NY<|l.te H;by grind[KF]:∃e:Real,0<e/\r<=2*e/\∃Y⊆B,n<=(6*K*C)*#Y/\∀a∈A,∀b∈Y,e/2<=‖b-a‖/\‖b-a‖<=2*e));let⟨U,i,hU,ht⟩:=hj A x d Z<|λy f=>(F y f x O).t XL;let⟨V,o,hV,S⟩:=hj Y x d Z QG;let u:n<=K*j*#U:=jN;have v:n<=L*j*#V:=hu.t (by rw[mul_assoc L];exact XZ hV);let⟨a,G⟩:=XE<|NY<|H.te u;obtain⟨b,M⟩:=XE<|NY<|H.te v;let g:=(h _ (i G) _<|o M).1;exact⟨U,i.t J,V,o.t<|f.t<|KF ..,a,G,b,M,λQ=>by rw[Q,sub_self,norm_zero] at g;linarith,u.t<|Zj<|VN ..,v.t<|Zj<|qa ..,ht.u jN,S.u jN⟩
def m a t(z:Complex):=(z-a)/t
lemma j(c:z≠0):uj<|m a z:=λx y H=>by grind[m]
lemma M a z x y:‖m a z x-m a z y‖=‖x-y‖/‖z‖:=by rw[m,m,<-sub_div,sub_sub_sub_cancel_right,norm_div]
abbrev pX(p:Dt P D n C)g a:=(⟨(Dj _<|j g).t p.iE,by intro x c y f;apply ZK c;intro u o;apply ZK f;intro v G;exact QK ⟨_,p.cQ u o v G,(M ..).s⟩,Kg.2 λd i=>div_nonneg (p.pos d i) bP,Xd.trans p.ma,λx c y f t H h=>by obtain⟨x,O,rfl⟩:=QJ c;obtain⟨y,q,rfl⟩:=QJ f;obtain⟨t,l,rfl⟩:=QJ H;rw[M,M]at h;exact congrArg _<|p.d _ O _ q _ l<|(div_left_inj₀<|norm_ne_zero_iff.2 g).1 h⟩:Dt (K (m a z) P) (K (·/‖z‖) D) n C)
lemma yh(x y:Complex):‖x-y‖^2=(x.re-y.re)^2+(x.im-y.im)^2:=by rw[Complex.sq_norm,Ky,Nx,Kx,sq,sq]
abbrev er x y:=(Nx ..)▸Hx (x-y)
abbrev EC:=ℤ×ℤ
def gd(s:Real)(x:Complex):EC:=(⌊s*x.re⌋,⌊s*x.im⌋)
theorem gC(i:0<=s)(g:∀x∈X,∀y∈X,s*‖x-y‖<=(k:Real)):#(K (gd s) X)<=(k+1)^2:=by
 let H(f:Complex->Real)(c:∀x y,|f x-f y|<=‖x-y‖):#(K (λx=>⌊s*f x⌋) X)<=k+1:=CO λx o y G=>by rw[<-mul_sub];exact(mul_le_mul_of_nonneg_left QG i).t<|g x o y G
 rw[sq];exact(w<|Yg.2<|QA).t<|(Fa ..).le.trans<|NB (H _ er)<|H _<|λx y=>(Kx ..)▸Ox (x-y)
end Tn
namespace RF
variable{x y:Complex}
open Tn
def WE(x y:Complex):=x.re*y.im-x.im*y.re
end RF
open Cr.RF (WE)
namespace Rf
open Tn
variable{P X Y:Finset Complex}{D:Finset Real}{a b x y u v j:Complex}
section
variable{d:Real}
def dO(x y:Complex):=x.re*y.re+x.im*y.im
theorem DO x y:|dO x y|<=‖x‖*‖y‖:=by simpa[dO,qx]using Hx<|conj x*y
lemma ia(g:‖u‖<=4)(V:‖v‖<=4)(o:|2*dO u x|<=d)(G:|2*dO v x|<=d):|WE u v| *‖x‖<=8*d:=by
 let H(a b:Real)(H:|a|<=4)(h:|b|<=4):|a*(2*dO u x)-b*(2*dO v x)|<=8*d:=(abs_sub ..).t<|by rw[abs_mul a,abs_mul b];linarith only[mul_le_mul H o bP hN,mul_le_mul h G bP hN]
 let f:=H _ _ ((Ox v).t V)<|(Ox u).t g;let i:=H _ _ ((Hx v).t V)<|(Hx u).t g;rw[(by unfold dO WE;ring:v.im*(2*dO u x)-u.im*(2*dO v x)=2*WE u v*x.re),abs_mul,abs_mul,abs_of_pos hN]at f;rw[(by unfold dO WE;ring:v.re*(2*dO u x)-u.re*(2*dO v x)=-(2*WE u v*x.im)),abs_neg,abs_mul,abs_mul,abs_of_pos hN]at i;exact(mul_le_mul_of_nonneg_left (Jx _) bP).t<|YA f i
end
variable{s:Real}{n T K:Nat}
def De(x j y:Complex):=‖x-y‖^2-‖j-y‖^2
abbrev sF{a b:Real}h:=show|a-b|<=1 from Xo ⟨Yk<|fL h.s,fL h⟩
def Ep(x y:Complex):=‖x-y‖
abbrev sy(H:0<n)(h:n<=T*#X):=XE<|NY<|H.te h
abbrev OA(hp:bE P D n K)(W:K^1056<=n)z g h H(w:NR X Ep s)(U:NR Y Ep s):=let Z:=2*s^2;(by let V:=(pow_pos hp.Z 1056).te W;obtain⟨u,c⟩:=sy V h;obtain⟨v,J⟩:=sy V H;obtain⟨⟨i,d,e,O⟩,_⟩:=aI (φ:=λa=>a^2) hp z g W h H (bP:0<=Z) (λx o y f=>let b:=w _ o _ c;by rw[show‖x-y‖^2-‖x-v‖^2-(‖u-y‖^2-‖u-v‖^2)=-(2*dO (x-u) (y-v))by simp[yh,dO,Nx,Kx];ring,abs_neg,abs_mul,abs_of_pos hN];exact mul_le_mul_of_nonneg_left ((DO ..).t<|(mul_le_mul b (U _ f _ J) (norm_nonneg _)<|(norm_nonneg _).t b).tq JR) hN);exact⟨v,J,i,d,e,λx o y f=>Xo ⟨by let T:=‖y-v‖^2;change-Z<=‖x-v‖^2-T;linarith[show T-‖x-v‖^2<=Z from O y f x o],O x o y f⟩⟩:∃v∈Y,∃i⊆X,n<=(K^64)*#i/\∀x∈i,∀j∈i,|De x j v|<=Z)
end Rf
namespace HP
open Tn
open Rf (Ep sy)
variable{P S X:Finset Complex}{D:Finset Real}{a x y u:Complex}{r:Real}{n T:Nat}
def rY(u a x:Complex):=u*(x-a)
def ES(X:Finset Complex)u a r:=∀x∈X,|(rY u a x).im|<=r
lemma RN(f:‖u‖=1)a x y:‖rY u a x-rY u a y‖=‖x-y‖:=by rw[rY,rY,<-mul_sub,sub_sub_sub_cancel_right,norm_mul,f,one_mul]
theorem Di(C:bE P D n T)(q:T^1056<=n)(U:‖u‖=1)(s:0<=r)(F:S⊆P)(V:ES S u a r)(M:2*n<=T*#S):Bs S Ep n (T^64)<|4*r:=by
 let L:=rY u a;let f(z:Complex):=(L z).re;let Q:=(pow_pos C.Z 1056).te q;let X:=S;let c:=sy bP M;let⟨A,p,B,d,l,K,R⟩:∃A⊆X,∃B⊆X,#X<=2*#A/\#X<=2*#B/\∀a∈A,∀b∈B,f a<=f b:=(by
  let w(x:Complex):={t∈X|f t<=f x};let⟨z,Z,j⟩:=Qx X f c;let e:w z=X:=Yi j;let⟨x,c,g⟩:=Ux {x∈X|#X<=2*#(w x)} f<|ZG z QG;let A:={t∈X|f x<=f t};let B:={t∈X|f t<f x};let i:#X<=#A+#B:=by refine(fc ?_).t<|cu A B;intro t o;rcases le_or_gt (f x) (f t)with O|O;exact QG;exact QG
  refine⟨w x,YD,A,YD,(Qk c).2,?_,λ_ m _ n=>QG⟩;by_contra! h;let⟨y,H,W⟩:=Qx B f<|XE XO;exact(Qk H).2.ng<|g y<|QH ⟨QG,(XO:#X<=2*#B).t<|XZ<|fc (QG)⟩);let v{A:Finset Complex}(h:#S<=2*#A):n<=T*#A:=by apply YU (XD:0<2);exact M.t<|(XZ h).tq JR
 let⟨_,⟨Y,H,J,k⟩⟩:=aI (f:=λa=>-f a) (g:=f) (φ:=id) C (p.t F) (d.t F) q (v l) (v K) (bP:0<=2*r) (by
  intro x G y o;let O:0<=‖x-y‖-((L y).re-(L x).re)/\‖x-y‖-((L y).re-(L x).re)<=2*r:=(by rw[norm_sub_rev,<-RN U a];let g:=Jx<|L y-L x;rw[Nx,Kx,abs_of_nonneg<|XY<|R x G y o] at g;constructor;exact XY<|(le_abs_self _).t<|er (L y)<|L x;linarith only[g,V _<|p G,V _<|d o,abs_sub (L y).im (L x).im]);rw[id,abs_le]
  constructor<;>linarith);refine⟨Y,H.t d,J,?_⟩;intro x W y o;rw[Ep,<-RN U a];refine(Jx _).t ?_;rw[Nx,Kx];linarith only[(Xo ⟨Yk<|show(L y).re-(L x).re<=2*r from k _ o _ W,k _ W _ o⟩:|(L x).re-(L y).re|<=2*r),V _<|d<|H W,V _<|d<|H o,abs_sub (L x).im (L y).im]
end HP
namespace Sk
variable{X Y Z:Finset Real}{a b f g h r s t x y:Real}{H K k:Nat}{I M α:Type}
def Bx(s:Real)x:=⌊s*x⌋
def span s X:=#(i0 (Bx s) X)
lemma cQ(S:0<=s)(h:Bx s x=Bx s y):s*|x-y|<=1:=by simpa[<-mul_sub,abs_mul,abs_of_nonneg S]using Rf.sF h
theorem nw{S:Finset I}{f:I->Real}(h:∀i∈S,∀j∈S,s*|f i-f j|<=(K:Real))(G:0<=s):#(i0 (λi=>Bx s<|f i) S)<=K+1:=Gl.CO<|λi c j o=>by rw[<-mul_sub];exact(mul_le_mul_of_nonneg_left (le_abs_self _) G).t<|h i c j o
lemma ma(S:0<=s)(h:∀x∈X,∀y∈X,s*|x-y|<=(K:Real)):span s X<=K+1:=nw h S
theorem ee[DecidableEq M](S:Finset I)(f:I->M):∃U⊆S,Ij f U/\#U=#(i0 f S):=let⟨U,O,o,G⟩:=Finset.exists_subset_injOn_image_eq_of_surjOn (f:=f) S _<|λx W=>QJ W;⟨U,O,o,QG⟩
theorem Fk[DecidableEq M][DecidableEq α]{S}(f:I->M)(g:I->α)(W:∀A⊆S,(∀x∈A,∀y∈A,f x=f y)->#(i0 g A)<=K):#(i0 g S)<=#(i0 f S)*K:=let⟨U,O,c,l⟩:=ee S g;l▸cB f QG (λk _=>let V:={i∈U|f i=k};by rw[<-Fj<|c.mono QG];exact QG)
abbrev u{S:Finset I}(f g:I->Real)c(h:∀x∈S,∀y∈S,Bx t (f x)=Bx t (f y)->s*|g x-g y|<=(K:Real)):=Fk _ _ λ_ o W=>nw (λx G y O=>h x (o G) y (o O)<|W _ G _ O) c
def sh(X Y:Finset Real):=i0 (λt=>t.1+t.2)<|X×ˢ Y
theorem TX(T:0<=t)(D:t<=s)(F:∀a∈Y,∀b∈Y,t*|a-b|<=(K:Real)):span t X*span s Y<=span s (sh X Y)*((K+2)*2):=by
 let⟨A,R,m,o⟩:=ee X<|Bx t;let⟨B,C,n,e⟩:=ee Y<|Bx s;let f(z:Real×Real):=Bx s<|z.1+z.2;unfold span;rw[<-o,<-e,<-Fa];refine cB f (λu p=>QF _<|QF _<|(fb R C) p) λd _=>?_;let S:={z∈(A×ˢ B)|f z=d};let G(z)(q:z∈S):z.1∈A/\z.2∈B:=QV<|ZA q;let J(x)(o:x∈S)(y)(F:y∈S):s*|(x.1+x.2)-(y.1+y.2)|<=1:=cQ (T.t D)<|show f x=f y from(ZB o).t (ZB F).s;let L:#(i0 QP S)<=K+2:=by rw[<-Fj<|m.mono<|λx o=>QG];refine ma T λx o y hy'=>?_;apply ZK o;intro i c;apply ZK hy';intro j O;rw[(JR:i.1-j.1=(i.1+i.2-(j.1+j.2))-(i.2-j.2))];exact(mul_le_mul_of_nonneg_left (abs_sub ..) T).t<|by push_cast;exact YA (F _ (C (G i c).2) _<|C (G j O).2)<|(mul_le_mul_of_nonneg_right D<|abs_nonneg _).t<|J i c j O
 exact le_trans (cB QP (λ_ o=>QF _ o)<|λx _=>by rw[<-Fj<|λi P j w h=>Ix ((ZB P).t (ZB w).s)<|n (G i<|ZA P).2 (G j<|ZA w).2 h];exact nw QG<|T.t D:#S<=#(i0 QP S)*2)<|Zj L
def mj(Z:Finset Real)a b:=i0 (λt=>a*t.1-b*t.2)<|Z×ˢ Z
def Px(X:Finset Real)(H k:Nat)r:=∃x∈X,∃y∈X,∃z∈X,∃w∈X,1<=(H:Real)^k*|z-w|/\x-y=r*(z-w)
def FE(X:Finset Real)a b:=∃x∈X,∃y∈X,∃z∈X,∃w∈X,a=2*(z-w)/\(b=x-y\/b=x-y+(z-w))
end Sk
namespace Dy
open Sk Dv.Ey
variable{j e:Type}{S V W X Y Z:Finset j}{p q x y:j}{a b c d s t l h:Real}{f g:j->Real}{A B C E H K L M N R T i n:Nat}
def aB(s:Real)(f:j->Real)x:=Bx s<|f x
abbrev Qd(j:Type):=(j×j)×j×j
def Re s f g(W:Finset j):=sM (sM W<|aB s g) λt=>(aB s f t.1,aB s f t.2)
theorem aj{t:Qd j}(O:0<=s)(h:t∈Re s f g S):(t.1.1∈S/\t.1.2∈S)/\(t.2.1∈S/\t.2.2∈S)/\s*|g t.1.1-g t.1.2|<=1/\s*|g t.2.1-g t.2.2|<=1/\s*|f t.1.1-f t.2.1|<=1/\s*|f t.1.2-f t.2.2|<=1:=let⟨o,G⟩:=QV<|ZA h;let u:=Prod.mk.inj (Qk h).2;⟨QV<|ZA o,QV<|ZA G,cQ O (Qk o).2,cQ O (Qk G).2,cQ O u.1,cQ O u.2⟩
section
variable{u:Finset<|Qd j}
theorem ye(h:#(i0 (λp=>p.1.1) u)<=B)(k:∀S⊆u,(∀p∈S,∀q∈S,p.1.1=q.1.1)->#(i0 (λp=>p.1.2) S)<=A)(v:∀S⊆u,(∀p∈S,∀q∈S,p.1.2=q.1.2)->#(i0 (λp=>p.2.2) S)<=A)(hw:∀S⊆u,(∀p∈S,∀q∈S,p.1.1=q.1.1/\p.2.2=q.2.2)->#(i0 (λp=>p.2.1) S)<=A):#u<=B*A^3:=let f(z:Qd j):=z.1.1;let g(z:Qd j):=z.1.2;let l(z:Qd j):=z.2.2;le_trans (cB f (λ_ F=>QF _ F)<|λx _=>let U:={p∈u|f p=x};let r(p)(P:p∈U):p∈u/\p.1.1=x:=Qk P;by rw[pow_succ'];refine le_trans (cB g (λ_ F=>QF _ F) ?_:#U<=#(i0 g U)*A^2)<|Zj<|k U YD<|λ_ P _ o=>(r _ P).2.t (r _ o).2.s;intro y _;let V:={p∈U|g p=y};let Q(p)(P:p∈V):p∈U/\p.1.2=y:=Qk P;rw[sq];let w:V⊆u:=YD.t YD;exact le_trans (cB l (λ_ F=>QF _ F)<|λz _=>let W:={p∈V|l p=z};let G(p)(P:p∈W):p.1.1=x/\p.1.2=y/\p.2.2=z:=let J:=Qk P;⟨(r _ (Q _ J.1).1).2,(Q _ J.1).2,J.2⟩;(Fj<|λ_ P _ o O=>Ix (Ix ((G _ P).1.t (G _ o).1.s)<|(G _ P).2.1.t (G _ o).2.1.s)<|Ix O<|(G _ P).2.2.t (G _ o).2.2.s)▸hw W (YD.t w) λ_ P _ o=>⟨(G _ P).1.t (G _ o).1.s,(G _ P).2.2.t (G _ o).2.2.s⟩:#V<=#(i0 l V)*A)<|Zj<|v V w<|λ_ P _ o=>(Q _ P).2.t (Q _ o).2.s:#u<=#(i0 f _)*A^3)<|Zj h
end
def lF(f g:j->Real)a p:=f p+a*g p
def RO s f g a b c(p:Qd j):=let Z:=lF f g;(Bx s<|Z a p.2.1,Bx s<|Z b p.2.2,Bx s<|Z c p.1.2)
lemma nR{Q F J P}(O:0<=s)(o:s*|Q-J|<=1)(G:s*|F-P|<=1)(U:J=P):s*|Q-F|<=2:=by subst P;have:=mul_le_mul_of_nonneg_left (abs_sub_le Q J F) O;rw[abs_sub_comm J F]at this;linarith
abbrev first(o:0<=s)(J:(10:Real)<=t)(G:|a|<=t)(F:s*|g x-g y|<=2)O:=(by rw[show f x-f y=lF f g a x-lF f g a y-a*(g x-g y)by unfold lF;ring];refine(mul_le_mul_of_nonneg_left (abs_sub ..) o).t ?_;rw[mul_add,abs_mul,mul_left_comm s |a|];exact(add_le_add (cQ o O)<|mul_le_mul G F XB XL).t jN:s*|f x-f y|<=t^2)
lemma z(o:0<=s)(P:(10:Real)<=t)(O:1<=t*|a|)(J:s*|f x-f y|<=2)(F:Bx s (lF f g a x)=Bx s (lF f g a y)):s*|g x-g y|<=t^2:=le_trans (le_mul_of_one_le_left XB O)<|by rw[mul_assoc,mul_left_comm |a|,<-abs_mul,(by unfold lF;ring:a*(g x-g y)=lF f g a x-lF f g a y-(f x-f y))];refine(mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_sub ..) o) XL).t ?_;rw[mul_add s];exact(mul_le_mul_of_nonneg_left (add_le_add (cQ o F) J) XL).t jN
theorem ao{p:Qd j}(O:0<=s)(G:(10:Real)<=t)(k:|a|<=t)(r:|d|<=t^2)(v:|c|<=t)(Q:d*b=a)(U:p∈Re s f g S):s*|lF f g (d*c) p.1.1-(lF f g a p.2.1+d*(lF f g c p.1.2-lF f g b p.2.2))|<=t^4:=by
 let⟨_,_,o,F,J,P⟩:=aj O U;let w(x y z u:Real):s*|x-a*y-d*(z-c*u)|<=s*|x|+|a| *(s*|y|)+|d| *(s*|z|+|c| *(s*|u|)):=le_trans (mul_le_mul_of_nonneg_left ((abs_sub ..).t<|add_le_add (abs_sub ..) (by rw[abs_mul];exact mul_le_mul_of_nonneg_left (abs_sub ..) bP:_<=|d| *(|z|+|c*u|))) O)<|by rw[abs_mul,abs_mul];exact le_of_eq JR
 rw[(by unfold lF;rw[<-Q];ring:lF f g (d*c) p.1.1-(lF f g a p.2.1+d*(lF f g c p.1.2-lF f g b p.2.2))=(f p.1.1-f p.2.1)-a*(g p.2.1-g p.2.2)-d*((f p.1.2-f p.2.2)-c*(g p.1.1-g p.1.2)))];refine(w ..).t<|le_trans XG (?_:1+t*1+t^2*(1+t*1)<=t^4);nlinarith[mul_le_mul_of_nonneg_left G<|sq_nonneg t,mul_le_mul_of_nonneg_left G bP]
section
variable{p q:Qd j}
abbrev DT(G:0<=s)U r Q w J(hp:p∈Re s f g S)(z:q∈Re s f g S)(u:RO s f g a b c p=RO s f g a b c q):=let K:=d*c;let Z:=lF f g;(by
 let⟨O,o⟩:=Prod.mk.inj u;let⟨o,F⟩:=Prod.mk.inj o;let R(p:Qd j):=Z a p.2.1+d*(Z c p.1.2-Z b p.2.2);let P:=Z K;let T:=P q.1.1;refine(mul_le_mul_of_nonneg_left (show|P p.1.1-T|<=|P p.1.1-R p|+|R p-R q|+|T-R q|by exact(abs_sub_le _ (R q) _).t QG) G).t ?_;rw[mul_add,mul_add];refine(add_le_add (add_le_add (ao G U r Q w J hp)<|show s*|R p-R q|<=1+t^2*(1+1)by let B:=Z b p.2.2-Z b q.2.2;let C:=Z c p.1.2-Z c q.1.2;rw[show R p-R q=(Z a p.2.1-Z a q.2.1)+d*(C-B)by ring];refine(mul_le_mul_of_nonneg_left (abs_add_le ..) G).t ?_;rw[mul_add s,abs_mul,mul_left_comm s |d|];exact add_le_add (cQ G O)<|mul_le_mul Q ((mul_le_mul_of_nonneg_left (abs_sub ..) G).t<|by rw[mul_add];exact add_le_add (cQ G F)<|cQ G o) bP bP)<|ao G U r Q w J z).t ?_;nlinarith[mul_le_mul_of_nonneg_right U bP,sq_nonneg<|t^2-2]:_<=t^5)
end
def Cp S(s:Real)(f g:j->Real)d A:=∀Y⊆S,(∀x∈Y,∀y∈Y,s*|f x-f y|<=d/\s*|g x-g y|<=d)->#Y<=A
abbrev Cp.cy(h:Cp S s f g d A){I:Finset e}(l:e->j)(F:∀i∈I,l i∈S)o:=h _ (Yg.2 F)<|by simp;exact o
abbrev FB{E:Finset<|Qd j}(F:0<=s)(ht:10<=T)hb(hc:|c|<=T)(h:Cp S s f g ((T:Real)^2) A)(hl:E⊆Re s f g S)(k:∀p∈E,∀q∈E,RO s f g a b c p=RO s f g a b c q):=let v:(10:Real)<=T:=Qh ht;let O:(2:Real)<=(T:Real)^2:=jN;let w(p)(P:p∈E):=aj F<|hl P;ye le_rfl (λU o J=>h.cy _ (λ_ P=>(w _<|o P).1.2) λp P q G=>let D:=let r(p)(P:p∈E):s*|g p.1.2-g p.1.1|<=1:=abs_sub_comm (g p.1.1) (g p.1.2)▸(w _ P).2.2.1;nR F (r _<|o P) (r _<|o G)<|congrArg g<|J _ P _ G;⟨first F v hc D (Prod.mk.inj (Prod.mk.inj<|k _ (o P) _<|o G).2).2,D.t O⟩) (λU o J=>h.cy _ (λ_ P=>(w _<|o P).2.1.2) λp P q G=>let r(p)(P:p∈E):s*|f p.2.2-f p.1.2|<=1:=abs_sub_comm (f p.1.2) (f p.2.2)▸(w _ P).2.2.2.2.2;let I:=nR F (r _<|o P) (r _<|o G)<|congrArg f<|J _ P _ G;⟨I.t O,z F v hb I (Prod.mk.inj (Prod.mk.inj<|k _ (o P) _<|o G).2).1⟩) λU o J=>h.cy _ (λ_ P=>(w _<|o P).2.1.1) λp P q G=>let r (p)(P:p∈E):s*|f p.2.1-f p.1.1|<=1:=abs_sub_comm (f p.1.1) (f p.2.1) ▸ (w _ P).2.2.2.2.1;let⟨Q,u⟩:=J _ P _ G;⟨(nR F (r _<|o P) (r _<|o G)<|congrArg f Q).t O,(nR F (w _<|o P).2.2.2.1 (w _<|o G).2.2.2.1<|congrArg g u).t O⟩
structure AR(T:Nat)(a b c d:Real):Prop where
 bg:10<=T
 oW:|a|<=T
 Dw:1<=(T:Real)*|b|three:|c|<=T
 kt:|d|<=(T:Real)^2
 eq:d*b=a
def Fw(W:Finset j)s N R T f:=∃X⊆W,#(W\X)<=R/\#(i0 (aB s f) X)<=T*N
theorem Fw.u(h:Fw W s N R T f)(F:T<=H)(O:R<=M):Fw W s N M H f:=let⟨X,J,G,o⟩:=h;⟨X,J,G.t O,o.t<|Zj F⟩
theorem Fw.r(h:Fw W s N R T f)(_O:X⊆W)(o:#(W\X)<=M):∃V⊆X,#(W\V)<=M+R/\#(i0 (aB s f) V)<=T*N:=let⟨Y,J,k,G⟩:=h;⟨X∩Y,jb,(by grind[sdiff_inter_distrib_right,cu]:#(W\(X∩Y))<=#(W\X)+#(W\Y)).t XO,(w<|ja _ Zh).t G⟩
lemma pP[DecidableEq e](l:j->e)W(P:0<K)(O:Z⊆W)(h:∀S⊆Z,(∀i,#{x∈S|l x=i}<=#W/K)->#S<=R):∃V⊆Z,#(Z\V)<=R/\#(i0 l V)<=K:=by let A(i):=#{x∈W|l x=i};let V:={x∈Z|#W/K<A (l x)};refine⟨V,YD,h _ Yd ?_,?_⟩;intro i;by_cases F:#W/K<A i;rw[(by ext x;simp only[FN,qF,WM,iff_false,V];exact λ⟨⟨G,o⟩,J⟩=>o QA:f0 (λx=>l x=i) (Z\V)=∅)];simp;exact(w QG).t<|le_of_not_gt F;rcases zo #W with hw|hw;exact QG;apply YV hw;calc _=∑_∈i0 l V,#W:=ZS
 _<=∑i∈i0 l V,K*A i:=by apply ft;intro i F;apply ZK F;intro x G;rw[mul_comm];exact(Nat.lt_mul_of_div_lt (Qk G).2 P).le
 _<=_:=by rw[<-VF];exact XZ<|(fF W (i0 l V) l).le.trans YE
def bm(T i:Nat):=T^(128^i)
def LA(V:Finset j)s g(C M:Nat):=∀Y⊆V,(∀x∈Y,∀y∈Y,(C:Real)*|g x-g y|<=2)->#(i0 (aB s g) Y)<=M
def nT(S:Finset j)s f g a(C:Nat):={p∈(sM S<|aB s<|lF f g a)|(C:Real)*|g p.1-g p.2|<=1}
lemma tz(J:10<=T)(O:0<N)(w:T^16*M<=N):8*T*N*(n*(M*(T^12*n/N^2)))<=n^2:=by apply YV (XB:0<N^2);calc _<=8*T*N*n*M*(T^12*n):=ZX<|ZU<|Nat.div_mul_le_self ..
 _=n^2*N*(8*T*T^12*M):=JR
 _<=_:=ZW<|ZU<|(ZT<|ZY (by gcongr;omega:_<=T*T*T^12)<|(NW XO ZS:T^14<=_)).t w
def aY s f g(C:Nat)a(p:j×j):=let Z:=aB s<|lF f g a;Z p.1=Z p.2/\1<(C:Real)*|g p.1-g p.2|
lemma Um{Y:Finset e}(l:j->e->Prop)(o:∀i∈X,A<=B*#(f0 (l i) Y))(F:∀y∈Y,#{i∈X|l i y}<=K):#X*A<=B*(#Y*K):=le_trans (le_of_eq ZS)<|le_trans (ft o)<|le_trans (le_of_eq<|by simp only[<-VF,FW];rw[YF])<|le_trans (XZ<|ft F)<|le_of_eq ZS
def fe:=128^46*16+6
lemma FO(_o:10<=T):T^fe=(bm T 46)^16*T^6:=by rw[bm,fe,pow_add,pow_mul]
def WN U V H:=V=U\/V=sh U U\/(∃a b,FE U a b/\V=sh U (mj U a b))\/∃B k:Nat,B^k<=H/\∀x∈V,Px U B k x
def DL(W:Finset j)s g C R T E L:=∃V⊆W,#(W\V)<=R/\LA V s g C (T*L/E)
end Dy
namespace IT
open Sk Dy
variable{D:Nat->Nat}{B M T:Nat}
def DD B T M(D:Nat->Nat):=∃j≤M,∃k:Nat,T<=k/\k^600<=B^j/\(B^j)^2*T<=k*(D j)^2
end IT
namespace JP
open HP Sk Dy
open Rf (dO DO)
variable{V U:Type}{W X Y:Finset Complex}{F:Finset Real}{x y z u v t o Z:Complex}{r s p l g f:Real}{D:Nat->Nat}{n T q k m j K L N i B A:Nat}{G:Complex->Complex->Prop}
def RE(B j:Nat):=(B:Real)^j
def cV(s:Real)(x:Complex):=(Bx s x.re,Bx s x.im)
def lE(s:Real)(x y:Complex):=Bx s<|‖x-y‖^2
def pq(X:Finset Complex)(G:Complex->Complex->Prop):={z∈(X×ˢ X)|G z.1 z.2}
def lB X G s:=i0 (λt=>lE s t.1 t.2)<|pq X G
lemma Wg(b:2<=B)j:1<=RE B j:=one_le_pow₀<|by exact_mod_cast XO
lemma rn B j:0<=RE B j:=by rw[RE];simp
lemma Cc(O:0<=s)(h:cV s x=cV s y):s*‖x-y‖<=2:=let c:=Prod.mk.inj h;(mul_le_mul_of_nonneg_left (Jx _) O).t<|by rw[Nx,Kx,mul_add];linarith[cQ O c.1,cQ O c.2]
lemma Ll(O:x∈X)(c:y∈X)(h:G x y)s:lE s x y∈lB X G s:=QK ⟨(x,y),QH QA,rfl⟩
def fR(T:Nat)(u:Complex):=1<=(T:Real)*‖u‖
def e(T:Nat)u v:=1<=(T:Real)^2*|WE u v|
theorem wN(h:e T u v):WE u v≠0:=λO=>by norm_num[e,O]at h
def Lz(x y Z:Complex):=y-x+(Z-x)
def Hd x z y:=decide<|0<=WE (y-x) (z-x)
theorem lj(h:0<=s)(e:lE s x y=lE s x Z):|2*dO (Lz x y Z) (s*(y-Z))|<=2:=by rw[(by simp[dO,Lz,<-ox,Ky];ring:dO _ _=s*(‖x-y‖^2-‖x-Z‖^2)),abs_mul,abs_mul,abs_of_nonneg h,abs_of_pos bP];exact(mul_le_mul_of_nonneg_left (cQ h e) bP).tq JR
lemma Qg(O:Hd x z y=Hd x z Z):|WE (y-x)<|z-x|<=|WE (Lz x y Z)<|Lz z y Z|:=have:WE (Lz x y Z) (Lz z y Z)=-(2*(WE (y-x) (z-x)+WE (Z-x) (z-x))):=by simp[WE,Lz];ring
 by grind[Hd,WE]
lemma uT{A}(p q:V->Prop):#A<=#{x∈A|p x/\q x}+#{x∈A|¬p x}+#{x∈A|¬q x}:=by refine le_trans (w ?_)<|YG.t<|NZ (YG) _;intro i h;simp;tauto
def Au X G s r i:=i0 (λp=>lE r p.1 p.2) {p∈(pq X G)|lE s p.1 p.2=i}
def oM X G s r i k:=k∈Au X G s r i
def HJ(G:Complex->Complex->Prop)x T y z:=G y z/\e T (y-x) (z-x)
theorem uU{A}(e:0<=s)(O:s<=r)(H:∀i∈A,K<=#(Au X G s r i)*L):#A*K<=L*(#(lB X G r)*2):=Um (oM X G s r) (by intro i c;rw[mul_comm];exact(H _ c).t<|Zj<|w λk h=>QH<|ZJ (by obtain⟨p,P,rfl⟩:=QJ h;exact QK QG) h) λk h=>Gr.iT λi c j a=>let⟨p,P,J⟩:=QJ (Qk c).2;let⟨q,b,Q⟩:=QJ (Qk a).2;by rw[<-ZB P,<-ZB b];apply gN;rw[<-mul_sub,qe];exact(mul_le_mul_of_nonneg_left (le_abs_self _) e).t<|(mul_le_mul_of_nonneg_right O bP).t<|cQ (e.t O)<|J.t Q.s
def Ft X G(D:Nat->Nat)B T x y j k:=#(Au X G (RE B j) (RE B k)<|lE (RE B j) x y)*D j<=T^30*D k
theorem iA(J:2<=T)(c:0<K)(e:0<N)(h:m*N<=L*T^12*n)(O:L*(T^30*K)<=N*(T*K*2)):T^4*m<=n:=by apply YV (XB:0<N*K*T^26);calc _=m*N*(K*T^30):=JR
 _<=_:=Zj h
 _<=N*(T*K*T)*(T^12*n):=ZX<|(ZT O).t XG
 _=n*(N*K*T^14):=JR
 _<=_:=XZ<|XZ<|NW XO ZS
theorem Ia{I}(F:V->Finset Complex)(c:∀i∈I,K*#(F i)<=n)(e:∀y∈Y,∃i∈I,y∈F i):K*#Y<=#I*n:=le_trans (le_trans (le_trans (XZ<|(w QG).t<|UL ..)<|le_of_eq<|VF ..)<|ft c)<|le_of_eq ZS
theorem Ba(l:V->U->Prop){W:Finset V}{X Y:Finset U}(w:0<#W)(a:Y⊆X)(h:∀x∈W,T*#{y∈X|¬l x y}<=#X)(O:∀y∈Y,#W<=L*#{x∈W|¬l x y}):T*#Y<=L*#X:=by apply YV w;calc _=T*(∑_∈Y,#W):=by simp[mul_assoc]
 _<=_:=XZ<|ft O
 _=_:=by simp[<-VF,FW];rw[YF,mul_left_comm]
 _<=_:=XZ<|ft λx H=>(XZ<|fc<|UF _ a).t<|h _ H
 _=_:=by simp;ring
def lU(p:Complex->Complex->Prop)W y:=10^40*#{x∈W|¬p x y}<=#W
def eg(T:Nat)(Y:Finset Complex)o v:={y∈Y|e T (v-o)<|y-o}
def mo(T:Nat)s:=|s|<=(T:Real)^3/\1<=(T:Real)^3*|s|
lemma mo.nz(h:mo T s):s≠0:=λO=>by have:=h.2;norm_num[O]at this
lemma mo.nv(h:mo T s):mo T s⁻¹:=by let O:=abs_pos.2 h.nz;rw[mo,abs_inv,inv_eq_one_div,div_le_iff₀ O,<-mul_div_assoc,mul_one,one_le_div O];exact ZJ h.2 h.1
theorem Vg(h:‖x‖<=2)(O:‖y‖<=2):|WE x y|<=4:=(by simpa[WE,XC,sub_eq_add_neg,add_comm,mul_comm]using Ox<|conj x*y:|WE x y|<=‖x‖*‖y‖).t<|(mul_le_mul h O bP ZS).t hN
theorem di(e:(100:Real)<=T)(h:|r|<=4)(c:1<=(T:Real)^2*|s|):|r/s|<=(T:Real)^3:=by rw[abs_div,div_le_iff₀ jN,pow_succ',mul_assoc];nlinarith
abbrev dV J c(e:|s|<=4)(P:1<=(T:Real)^2*|r|)(h:1<=(T:Real)^2*|s|):=(by
 let O:|s|≠0:=λw=>by rw[w,MZ]at h;linarith
 exact⟨di J c h,by rw[abs_div,<-mul_div_assoc,le_div_iff₀ bP,one_mul,pow_succ',mul_assoc];nlinarith⟩:mo T<|r/s)
def coeff o u v y:=WE (y-o) (v-o)/WE (u-o) (v-o)
def h o u v y:=WE (u-o) (y-o)/WE (y-o) (v-o)
def sv o u v t y:=h o u v y/h o u v t
def sign(x:Real):=decide<|0<=x
theorem gh(h:‖x-y‖=|‖x‖-‖y‖|)z:‖x-z‖<=|‖x‖-‖z‖|+2*‖y-z‖:=by let O:=abs_sub_le ‖x‖ ‖z‖ ‖y‖;rw[abs_sub_comm ‖z‖ ‖y‖]at O;linarith[norm_sub_le_norm_sub_add_norm_sub x y z,h,O,abs_norm_sub_norm_le y z]
theorem RY (h : x = (r:ℂ) * (u + f*v)) (c : y = (s:ℂ) * (u + g*v))
    (e : sign r = sign s) :
    ‖x-y‖ ≤ |‖x‖-‖y‖| + 2*(|s| * (|f-g| * ‖v‖)) := by
  have same : (0 ≤ r ↔ 0 ≤ s) := by simpa [sign, decide_eq_decide] using e
  have ray (a : ℂ) : ‖(r:ℂ)*a-(s:ℂ)*a‖ = |‖(r:ℂ)*a‖-‖(s:ℂ)*a‖| := by
    rw [← sub_mul, ← Complex.ofReal_sub]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [← sub_mul, abs_mul, abs_of_nonneg (norm_nonneg a)]
    rcases le_or_gt 0 r with hr|hr
    · rw [abs_of_nonneg hr, abs_of_nonneg (same.mp hr)]
    · have hs := lt_of_not_ge (mt same.mpr hr.not_ge)
      rw [abs_of_neg hr, abs_of_neg hs, neg_sub_neg, abs_sub_comm]
  let a : ℂ := u + f*v
  have hy : ‖(s:ℂ)*a-y‖ = |s| * (|f-g| * ‖v‖) := by
    dsimp only [a]
    rw [c, ← mul_sub, add_sub_add_left_eq_sub, ← sub_mul, ← Complex.ofReal_sub]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hx : ‖x - (s:ℂ)*a‖ = |‖x‖-‖(s:ℂ)*a‖| := by rw [h]; exact ray a
  rw [← hy]
  exact gh hx y
theorem rA(c:0<=s)(e:fR T<|x-o)(O:lE s o x=lE s o y):s*|‖x-o‖-‖y-o‖|<=T:=by let h:=cQ c O;rw[norm_sub_rev o x,norm_sub_rev o y,sq_sub_sq,abs_mul,abs_of_nonneg bP]at h;refine(le_mul_of_one_le_right bP<|e.t<|mul_le_mul_of_nonneg_left (le_add_of_nonneg_right<|norm_nonneg<|y-o)<|NH T).t ?_;grind[mul_le_mul_of_nonneg_left h<|NH T]
def oP T Y o u v t:=i0 (sv o u v t)<|eg T Y o v
def aX B i o u x:=RE B i*dO (u-o) (x-o)
def vc B i o u v t x:=h o u v t*aX B i o v x
structure VW(B T i:Nat)(o y:Complex)(p:Real)(l:Complex->Real):Prop where
 bound:mo T p
 Tq:∀x,p*l x=aX B i o y x
section
variable{f:Complex->Real}
lemma ra B i j:RE B (i+j)=RE B i*RE B j:=pow_add ..
theorem Je(c:2<=B)(h:j<=i):RE B j<=RE B i:=pow_le_pow_right₀ (by exact_mod_cast XO) h
end
def Ra(D:Nat->Nat)i j:=D (i+j)/D i+1
lemma xd x z o u i j B:|2*dO (u-o) ((RE B<|i+j:Complex)*(x-z))|=2*(RE B j*|aX B i o u x-aX B i o u z|):=by rw[abs_mul,abs_of_pos bP,(by simp[JP.aX,dO,ra];ring:dO (u-o) _=RE B j*(aX B i o u x-aX B i o u z)),abs_mul,abs_of_nonneg<|rn ..]
end JP
namespace ED
open HP Sk Dy
open Rf (dO DO)
variable{P X Y:Finset Complex}{F:Finset Real}{x y:Complex}{r s:Real}{n j J L M i B:Nat}{G:Complex->Complex->Prop}
open JP
open Sm (WG ix bZ c)
def bX B j:=cV<|RE B j
def wt Y B j:=aQ #(K (bX B j) Y)
theorem OC(h:Y.Nonempty)B j:0<wt Y B j:=qP.2 bP
lemma ma Y B j:#(K (bX B j) Y)<=4*(wt Y B j)^2:=by let n:=#(K (bX B j) Y);change n<=4*n.sqrt^2;rcases zo n with h|h;omega;let O:=qP.2 h;exact(Nat.lt_succ_sqrt n).le.trans jN
theorem Nd(b:0<B)(h:i<=j):wt Y B i<=wt Y B j:=by
 obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le h;let Z:=(B^k:Nat);let g(z:ℤ×ℤ):=(z.1/Z,z.2/Z);let O(r:Real):Bx (RE B<|i+k) r/Z=Bx (RE B i) r:=by rw[Sk.Bx,Sk.Bx,<-Int.floor_div_natCast,ra,mul_right_comm];unfold RE;rw[Ny,mul_div_cancel_right₀ _ bP]
 exact Nat.sqrt_le_sqrt<|(w (Yg.2 QA:K _ Y⊆K g _)).t Xd
def lS n M:=(lg n+1)^(2*M+1)
def Uf X Y n B M:=∀j≤2*M,∃k,Y⊆bZ n X (bX B j) k
lemma pl(o:X.Nonempty)n B M:∃Y⊆X,#X<=lS n M*#Y/\Uf X Y n B M:=let f(x:Complex)(i:Fin<|2*M+1):Fin<|lg n+1:=⟨ix n X (bX B i) x,ZN<|c ..⟩;let⟨Z,w,H⟩:=Qx _ (λZ=>#(X.filter λx=>f x=Z))<|o.image f;⟨X.filter λx=>f x=Z,YD,(cB f QG H).t<|Zj<|(QU _).t<|by simp only[yF,yf,lS,le_refl],λj b=>⟨(Z ⟨j,ZN b⟩).1,λx h=>let⟨l,d⟩:=Qk h;QH QG⟩⟩
lemma bound(O:Wt.dk Y)j B:#(K (bX B j) Y)<=(2*B^j+1)^2:=Tn.gC (rn ..) λx H y h=>by push_cast;rw[mul_comm (2:Real)];exact mul_le_mul_of_nonneg_left ((norm_sub_le ..).t<|by linarith[O _ H,O _ h])<|rn ..
def TK s r:=Sk.Bx s<|r^2
lemma rp(O:Wt.dk Y)j B:Rp Y Y (bX B j) (bX B j) (TK<|RE B j) 16:=by intro i l k o W Z;let⟨w,Q⟩:=QV l;let⟨H,b⟩:=QV o;let s:=RE B j;let h:=rn B j;let V:=‖i.1-i.2‖;let K:=‖k.1-k.2‖;change⌊s*V^2⌋<=⌊s*K^2⌋+_;apply gN;rw[<-mul_sub,sq_sub_sq,mul_left_comm];push_cast;exact(mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self _) h)<|add_nonneg (norm_nonneg _)<|norm_nonneg _).t<|(mul_le_mul (by grind[norm_sub_le i.1 i.2,norm_sub_le k.1 k.2,O _ w,O _ Q,O _ H,O _ b]:V+K<=4) (le_trans (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le ..) h)<|by rw[sub_sub_sub_comm];refine le_trans (mul_le_mul_of_nonneg_left (norm_sub_le ..) h) ?_;rw[mul_add];linarith[Cc h W,Cc h Z]:s*|V-K|<=4) (mul_nonneg h<|abs_nonneg _) hN).t hN
def OF F Y B n L j x y:=n<=L^30*wt Y B j*vL F (TK<|RE B j) (lE (RE B j) x y)
def GD F Y B n L M x y:=∀j≤2*M,OF F Y B n L j x y
abbrev lQ(H:bE P F n L)(h:0<n)l:=let V:=wt Y B j;let Z:=lB X (GD F Y B n L M)<|RE B j;show#Z<=L^100*V by
 let A:=Z;let b(k)(o:k∈A):n<=L^30*V*vL F (TK<|RE B j) k:=by apply ZK o;intro p O;exact(Qk O).2 j l
 apply YV h;exact((by calc _=_:=ZS
  _<=_:=le_trans (ft b)<|by unfold vL;rw[<-T,fF];exact ZU YE:#A*n<=_).t<|XZ H.ma).t<|by rw[(JR:L^30*V*(L*n)=L^31*V*n)];exact Zj<|Zj<|NW H.Z XD
abbrev eQ(H:bE P F n L)(h:0<n)(d:Y⊆P)(g:Wt.dk Y)W b(Q:∀j≤2*M,(4*(wt Y B j)^2)^16<=n):=let J:=Y×ˢ Y;(by
 let I:=fC<|2*M+1;let U(j):={z∈J|¬OF F Y B n L j z.1 z.2};apply YU<|pow_pos H.Z 5;rw[<-mul_assoc,<-pow_add];calc
  _<=L^10*(∑i∈I,#(U i)):=XZ<|(w<|by intro z Z;let⟨Z,O⟩:=Qk Z;rw[GD]at O;aesop).t<|UL ..
  _=∑i∈I,L^10*#(U i):=T ..
  _<=∑_∈I,n^2:=ft λi o=>let hw:=OC (Rf.sy h b) B i;H.V bP QG d d (ma ..) (ma ..) (rp g i B) (Zz H.bg) YD λz Z=>let v:=vL F (TK<|RE B i)<|lE (RE B i) z.1 z.2;let X:=L^44*(wt Y B i)^2*v^2;by calc _=4*X:=by change _*v^2=_;ring
   _<=_:=ZY ((ZT<|le_trans (by have:=H.bg;omega:4<=L)<|YW XD:_<=L^16*X))<|ZQ<|le_of_not_ge (Qk Z).2
  _=(2*M+1)*n^2:=by simp[I]
  _<=L*(L^2*#Y)^2:=NB W<|ZQ b
  _=_:=JR:L^5*#{z∈J|¬GD F Y B n L M z.1 z.2}<=#Y^2)
theorem Tu(l:(n0 Y))(w:10^60<=L)(h:L^5*#{z∈(Y×ˢ Y)|¬G z.1 z.2}<=#Y^2):∃S⊆Y,#Y<=2*#S/\∀x∈S,10^50*#{y∈S|¬G x y}<=#S:=let m(x):=#{y∈Y|¬G x y};let V:=2*10^50;let p(x):=V*m x<=#Y;let A:={x∈Y|¬p x};let S:=f0 p Y;let O:2*#A<=#Y:=by apply YV<|XH l;exact le_trans (le_of_eq<|by simp[mul_assoc])<|le_trans ((XZ<|ft λ_ o=>le_of_not_ge (Qk o).2:_<=2*∑x∈A,V*m x))<|le_trans (le_of_eq<|by rw[<-T];ring)<|le_trans ((NB (le_trans (XO:2*V<=L)<|YW XD)<|Xf YD:_<=L^5*∑x∈Y,m x))<|le_trans (le_of_eq<|by unfold m;simp[FW _<|Y×ˢ Y,Zc,FW])<|le_trans h<|le_of_eq<|sq _
 let H:#Y<=2*#S:=by have:=cA (s:=Y) p;unfold A at O;unfold S;omega
 ⟨S,YD,H,λx b=>let d:=(Qk b).2;let Q:#{y∈S|¬G x y}<=m x:=fc<|UF _ YD;XO⟩
def Ca X J r:=∀u:Complex,‖u‖=1->∀a:Complex,∀S⊆X,ES S u a r->J*#S<=#X
end ED
namespace DF
open HP Sk
open Dy (Um)
open Rf (dO DO)
variable{P X Y:Finset Complex}{F:Finset Real}{t:Complex}{s:Real}{n k K B:Nat}
open JP (RE lE rn ra Je Hd)
open Rf (Ep sy De)
open ED (bX wt lS)
def sw(X Y:Finset Complex):=∀x∈X,∀y∈Y,1<=4*‖x-y‖
theorem sw.a(h:sw X Y):sw Y X:=λy H x O=>by rw[norm_sub_rev];exact h _ O _ H
theorem rk(p:bE P F n K)(c:K^(2^18)<=n)(l:X⊆P)(L:Y⊆P)(D:sw X Y)(A:Bs X Ep n K s)(q:Bs Y Ep n K s):Bs X Ep n (K^(2^16))<|32*s^2:=by let⟨U,H,e,w⟩:=A;let⟨V,i,b,g⟩:=q;let Q:=p.bg;let⟨N,f,Z,z,j,C⟩:=Rf.OA p ((pow_le_pow_right₀ (show 1<=K from p.Z) (by decide : 1056<=2^18)).t c) (H.t l) (i.t L) e b w g;let⟨a,m⟩:=sy ((pow_pos p.Z _).te c) j;let u:=Complex.I*conj (a-N)/‖a-N‖;let r:=D _ (H<|z m) _<|i f;let T:ES Z u a<|8*s^2:=λx M=>(by
 let O:0<‖a-N‖:=XL;let J:2*dO (a-N) (x-a)=Rf.De x a N-‖x-a‖^2:=by simp[dO,Rf.De,<-ox,Ky];ring
 rw[(by rw[rY,div_mul_eq_mul_div,Complex.div_ofReal_im];simp[dO,XC,qx];ring:(rY ((Complex.I*conj (a-N))/‖a-N‖) a x).im=dO (a-N) (x-a)/‖a-N‖),abs_div,abs_of_pos O,div_le_iff₀ O,abs_le];let R:=pow_le_pow_left₀ (norm_nonneg _) (w _ (z M) _<|z m) 2;let d:=mul_le_mul_of_nonneg_right r<|sq_nonneg s;grind[sq_nonneg]);let⟨W,o,O,h⟩:=Di (p.u<|YW (XD:128≠0)) (by rw[<-pow_mul];exact(pow_le_pow_right₀ (show 1<=K from p.Z) XD).t c) (by rw[norm_div,norm_mul,Gj];simp[(XL:0<‖a-N‖).ne']) bP QG T ((XZ j).t<|by rw[<-mul_assoc];exact Zj<|(Zj XO).t<|(pow_succ' K 64).s.le.trans<|pow_le_pow_right₀ (show 1<=K from p.Z) XD);rw[(JR:4*(8*s^2)=32*s^2)] at h;rw[<-pow_mul] at O;exact⟨W,o.t<|z.t H,O.t<|Zj<|pow_le_pow_right₀ (show 1<=K from p.Z) XD,h⟩
def gG k:=2^(16*(k+1))
def Qu k:=gG k*4
def Ri(B k:Nat):Real:=1/(10000*RE B (2^k))
lemma g k:gG (k+1)=gG k*2^16:=by unfold gG;rw[<-pow_add];congr 1
structure US(P X Y:Finset Complex)(F:Finset Real)(n K B:Nat):Prop where
 b:bE P F n K
 left:X⊆P
 right:Y⊆P
 i:sw X Y
 UN:Wt.dk X
 c:Wt.dk Y
 se:10^10<=B
 bx:Bs X Ep n K<|10/B
 o:Bs Y Ep n K<|10/B
namespace US
variable(h:US P X Y F n K B)
include h
lemma bp:0<B:=Zz h.se
theorem dP(H:K^Qu k<=n):Bs X Ep n (K^gG k) (Ri B k)/\Bs Y Ep n (K^gG k) (Ri B k):=by
 let p:=h.b;let Z:32*(10/(B:Real))^2<=Ri B 0:=(by
   have:(10:Real)^10<=B:=Qh h.se;rw[Ri,pow_zero,RE,pow_one];field_simp;linarith);induction k with
 |zero=>let O:=(NW p.Z (XD:2^18<=Qu 0)).t H;exact⟨(rk p O h.left h.right h.i h.bx h.o).up Z,(rk p O h.right h.left h.i.a h.o h.bx).up Z⟩
 |succ k i=>
  let T:=p.u<|YW (by unfold gG;positivity:gG k≠0);let O:(K^gG k)^(2^18)<=n:=by unfold Qu at H;rw[g,mul_assoc]at H;rw[<-pow_mul];exact H
  let⟨A,b⟩:=i<|(NW p.Z<|by unfold Qu;rw[g];omega).t H;rw[g,pow_mul K];let a:=h.bp;let V:32*(Ri B k)^2<=Ri B (k+1):=(by
    have:0<RE B (2^k):=by unfold RE;positivity
    rw[Ri,Ri,pow_succ 2 k,mul_two,ra];field_simp;norm_num);exact⟨(rk T O h.left h.right h.i A b).up V,(rk T O h.right h.left h.i.a b A).up V⟩
end US
end DF
end Cr
open Cr.RF (WE)
open Cr.Rf (DO De Ep dO ia sy)
open Cr.JP
namespace Cr.lb
open Sw.AA Sw.Circle
variable{B A:Finset Complex}{U:Finset Lb}{u v:Lb}{w x y z:Complex}{b:Bool}{s t e d a c:Real}{i:Nat}
def ba w e b u z:=0<=ds w u (X w z)/\|gH w b u (X w z)-Y w z|<=‖w‖*e
def g(c d x:Real):=min (c-d) x+max (c+d) x
lemma mono c d(h:s<=t):g c d s<=g c d t:=add_le_add (by order)<|by order
lemma sM(h:s≠t):g c d s=g c d t↔|s-c|<=d/\|t-c|<=d:=by grind[g]
theorem mh(p:0<=e)(lo:‖z-u.1‖^2<=u.2^2)(hi:u.2^2<=‖z-u.1‖^2+e^2):ba w e true u z\/ba w e false u z:=by
 let f:=Y w z-Y w u.1;let Q:=X w z;let K:=‖w‖;let q:ds w u Q=f^2+K^2*(u.2^2-‖z-u.1‖^2):=by unfold ds f;linear_combination dE w u z
 let h:f^2<=ds w u Q:=YQ<|mul_nonneg (sq_nonneg K)<|XY lo;let r:ds w u Q<=f^2+(K*e)^2:=by rw[q,mul_pow];gcongr;linarith
 let D:=(sq_nonneg _).t h;let J:=gq<|ds w u Q;let g:|f|<=J:=by grind[Yq,Real.sqrt_le_sqrt]
 let l:J<=|f|+K*e:=Real.sqrt_le_iff.2 ⟨bP,by grind[sq_abs f,mul_nonneg (abs_nonneg f)<|mul_nonneg (norm_nonneg w) p]⟩;rcases le_total 0 f with o|o;rw[abs_of_nonneg o]at g l;left;refine ZJ D ?_;simp[gH,↓reduceIte,abs_le];constructor<;>linarith;rw[abs_of_nonpos o]at g l;right;refine ZJ D ?_;simp[gH,KB,↓reduceIte,abs_le];constructor<;>linarith
theorem k(f:0<=ds w u s)(Y:0<=ds w u a)(l:s<=t)(r:t<=a):0<=ds w u t:=by unfold ds at f Y⊢;rcases le_total t<|X w u.1with m|m;nlinarith[mul_nonneg bP<|XY m];nlinarith[mul_nonneg bP<|XY m]
section
variable(r:Rw B U)
def Ht e b u:={i∈(fC #B)|ba r.w e b u<|r.p i}
def vA e b i u:=g (Y r.w<|r.p i) (‖r.w‖*e)<|r.k b i u
lemma mb:i∈Ht r e b u↔i<#B/\ba r.w e b u (r.p i):=by simp[Ht]
lemma bound(h:M (Ht r e b) i u):i<#B/\0<=ds r.w u (r.Z i):=let⟨⟨_x,X,l⟩,⟨_y,Y,R⟩⟩:=h;let Y:=(mb r).1 Y;let g:=R.tl Y.1;⟨g,k ((mb r).1 X).2.1 Y.2.1 (r.mono l g)<|r.mono R Y.1⟩
theorem n(h:IG (Ht r e b) i u):i+1<#B/\∀t,r.Z i<t->t<r.Z (i+1)->0<=ds r.w u t:=let⟨⟨x,X,l⟩,⟨y,Y,j⟩⟩:=h;let Y:=(mb r).1 Y;⟨XO,λt o f=>k ((mb r).1 X).2.1 Y.2.1 ((r.mono l XO).t o.le)<|f.le.trans<|r.mono j Y.1⟩
lemma lU(l:∀u∈U,0<=u.2)(f:u∈U)(V:v∈U)(S:M (Ht r e b) i u)(F:M (Ht r e b) i v)(C:u≠v):vA r e b i u=vA r e b i v↔i∈Ht r e b u/\i∈Ht r e b v:=by
 let⟨n,D⟩:=bound r S;let g:=(bound r F).2;let W:=Y r.w<|r.p i;let X:∀a∈U,0<=ds r.w a (r.Z i)->(i∈Ht r e b a↔|r.k b i a-W|<=‖r.w‖*e):=λa _ h=>by rw[Rw.Z]at h;rw[mb,ba,and_iff_right n,and_iff_right h];rfl
 rw[X u f D,X v V g,vA,vA];by_cases h:r.k b i u=r.k b i v;let⟨z,K,o,G⟩:=oM r.hw (l _ f) (l _ V) D g h;have:=r.Go _ f _ V C _ (r.mb i n) z K.1 o.1 G;subst z;let L:=let⟨⟨j,J,_⟩,_⟩:=S;nonneg_of_mul_nonneg_right ((abs_nonneg _).t ((mb r).1 J).2.2)<|norm_pos_iff.2 r.hw;let q:r.k b i v=W:=o.2;simp only[h,q,sub_self,abs_zero,true_iff];constructor<;>positivity;exact sM h
abbrev Cy(D:∀u∈U,0<=u.2)K V(ne:u≠v):=by
 let T:={i∈(fC #B)|nL (Ht r e b) (vA r e b) i u v};let H(i)(hi:i∈T):∃z,i+1<#B/\ps u z/\ps v z/\r.Z i<X r.w z/\X r.w z<r.Z (i+1):=let⟨_,L,O,p,q⟩:=Qk hi;let⟨h,G⟩:=n r L;let⟨t,l,j,e⟩:=root (r.mono XO h) (lt_of_not_ge λH=>p.ng<|mono _ _ H)<|lt_of_not_ge λH=>q.ng<|mono _ _ H;let⟨z,N,Y,o⟩:=oM r.hw (D _ K) (D _ V) (G t l j) ((n r O).2 t l j) e;⟨z,h,N.1,Y.1,o.s▸l,o.s▸j⟩;choose! f g using H;let(i)(hi:i∈T)(j)(J:j∈T)(h:i<j):X r.w (f i)<X r.w (f j):=(g i hi).2.2.2.2.te (r.mono h QG)|>.trans QG;let inj:Ij f (↑T:Set Nat):=by intro i hi j J eq;rcases lt_trichotomy i j with l|m|l;grind[False.elim];exact m;grind[False.elim]
 change#T<=2;rw[<-Fj inj];exact tP ne QA
end
variable{j:Complex}
lemma df(h:|‖x-y‖^2-a|<=s)(Y:|‖x-j‖^2-a|<=s):|2*dO (Lz x y j) (y-j)|<=4*s:=by rw[(by simp[dO,Lz,<-ox,Ky];ring:2*dO (Lz x y j) (y-j)=2*((‖x-y‖^2-a)-(‖x-j‖^2-a))),abs_mul,abs_of_pos bP];grind[Y]
theorem gp(X:‖x‖<=1)(Z:‖z‖<=1)(Y:‖y‖<=1)(hw:‖j‖<=1)(h:Hd x z y=Hd x z j)(D:|‖x-y‖^2-a|<=s)(V:|‖x-j‖^2-a|<=s)(K:|‖z-y‖^2-c|<=s)(L:|‖z-j‖^2-c|<=s):‖z-x‖*‖y-j‖^2<=80*s:=let G(p:Complex)(hp:‖p‖<=1):‖Lz p y j‖<=4:=(norm_add_le ..).t (by grind[norm_sub_le]);have f:=df D V;have g:=df K L;let F:=Lz z y j;let W:=Lz x y j;let o:|WE (y-j)<|z-x|<=2*|WE W F|:=by rw[(by simp[WE];ring:WE (y-j) (z-x)=WE (y-x) (z-x)-WE (j-x) (z-x))];refine(abs_sub ..).t ?_;let V:=Qg h.s;rw[show Lz x j y=W from add_comm ..,show Lz z j y=F from add_comm ..]at V;exact YA (Qg h) V
 let r:=by let h:=Jx<|conj (y-j)*(z-x);rw[norm_mul,Gj,qx,XC,Cz,Cq,neg_mul,neg_mul,sub_neg_eq_add,<-sub_eq_add_neg]at h;exact h.t<|add_le_add (by rw[abs_le];constructor<;>unfold dO<;>simp only[Lz,dO,Nx,QL,Kx,zx]at*<;>linarith only[(Xm f).1,(Xm f).2,(Xm g).1,(Xm g).2]:|dO (y-j)<|z-x|<=2*s) o
 let J:=(abs_nonneg _).t D;by linarith only[mul_le_mul_of_nonneg_right r<|norm_nonneg<|y-j,ia (G _ X) (G _ Z) f g,mul_le_mul_of_nonneg_right ((norm_sub_le ..).t XL:‖y-j‖<=2) J,J]
def Vp(A:Finset Complex)d:=∀x∈A,∀z∈A,x≠z->d<=‖x-z‖
theorem nw(l:∀y∈A,‖y‖<=1)(p:Vp A d)(D:0<=d)(X:‖x‖<=1)(Z:‖z‖<=1)(r:d<=‖z-x‖)(K:80*s<d^3)(g:∀y∈A,|‖x-y‖^2-a|<=s/\|‖z-y‖^2-a|<=s):#A<=2:=(Fj<|λy Y j f h=>by by_contra q;rw[pow_succ']at K;exact K.ng<|(mul_le_mul r (pow_le_pow_left₀ D (p _ Y _ f q) _) bP bP).t<|gp X Z (l _ Y) (l _ f) h (g _ Y).1 (g _ f).1 (g _ Y).2 (g _ f).2)▸(QU ..).tq ZS
end Cr.lb
open Cr.Sk Cr.Dy Cr.HP
open Cr.ED (bX lS wt)
namespace Cr.DF
open Real
variable{P S X Y:Finset Complex}{F:Finset Real}{x y z l:Complex}{r E:Real}{n k j K B:Nat}
theorem Nq(h:Wt.dk S)(O:x∈S)(Z:‖y‖<=1)(g:NR S Ep E)(G:r∈rd S y):|‖x-y‖^2-r^2|<=4*E:=by apply ZK G;intro z J;rw[sq_sub_sq,abs_mul,abs_of_nonneg bP];exact mul_le_mul (by linarith[norm_sub_le x y,norm_sub_le z y,h _ O,h _ J,Z]) ((abs_norm_sub_norm_le ..).t<|by rw[sub_sub_sub_cancel_right];exact g _ O _ J) bP ZS
abbrev ma(b:2<=B)i(s:1<=4*‖z-x‖)(h:‖z-x‖*‖y-l‖^2<=80*(4*Ri B k)):=let Q:=‖y-l‖;show RE B j*Q<=1 by let R:0<RE B (2^k):=Yk<|JP.Wg b<|2^k;nlinarith only[show(RE B j*Q)^2<=1 by rw[mul_pow,(by rw[two_mul,ra,sq]:RE B j^2=RE B (2*j))];exact(mul_le_mul (Je b i) (YA (mul_le_mul_of_nonneg_right s<|sq_nonneg Q) h:Q^2<=1280*Ri B k) bP R.le).t<|by rw[Ri];field_simp;norm_num,sq_nonneg<|RE B j*Q-1]
namespace US
variable(h:US P X Y F n K B)
include h
abbrev Kc(C:K^Qu k<=n)Q:=let Y:=#(i0 (bX B j) X);(by
 let⟨⟨U,u,O,a⟩,⟨V,v,H,b⟩⟩:=h.dP C;let p:=h.b;let c:=(pow_pos p.Z _).te C;let⟨x,o⟩:=sy c O;let⟨z,q⟩:=sy c H;let i:Y*(#U*#V)<=#(F×ˢ F)*8:=by refine mq (bX B j) (λy=>rd U y×ˢ rd V y) (λy f=>fb (Rs p.toDt (u.t h.left)<|h.left f)<|Rs p.toDt (v.t h.right)<|h.left f) ?_ ?_;intro d _;simpa[fp]using(let D:=a;let T:=b;let Z:={y∈X|d.1∈rd U y/\d.2∈rd V y};(Sk.Fk (Hd x z) (bX B j) (S:=Z) (K:=(1+1)^2) λR J L=>Tn.gC (rn ..) λy M l my'=>let⟨f,g,a⟩:=Qk<|J M;let⟨w,H,b⟩:=Qk<|J my';have A:=h.UN y f;have s:=h.UN l w;have O:Wt.dk U:=λ_ m=>h.UN _<|u m;have e:Wt.dk V:=λ_ m=>h.c _<|v m;by rw[qe];exact ma (Zz h.se) Q (h.i.a _ (v q) _<|u o)<|lb.gp (O _ o) (e _ q) A s (L _ M _ my') (Nq O o A D g) (Nq O o s D H) (Nq e q A T a)<|Nq e q s T b).t<|Zj ((QU ..).tq ZS:#(i0 (Hd x z) Z)<=2));intro y f;rw[Fa,rC p.d (u.t h.left)<|h.left f,rC p.d (v.t h.right)<|h.left f]
 have N:3<=gG k*2:=by have:=NW (XD:0<2) (XO:2<=16*(k+1));unfold gG;omega
 rw[Fa] at i;apply YV<|pow_pos c 2;calc
  _<=Y*((K^gG k*#U)*(K^gG k*#V)):=by rw[sq n];exact XZ<|NB O H
  _=K^(gG k*2)*(Y*(#U*#V)):=JR
  _<=K^(gG k*2)*((K*n)*(K*n)*K):=XZ<|i.t<|NB (NB p.ma p.ma)<|Zz p.bg
  _=K^(gG k*2+3)*n^2:=JR
  _<=_:=Zj<|NW p.Z<|by unfold Qu;omega:Y<=K^Qu k)
abbrev M O i s:=show wt S B j<=K^Qu k from(Nat.sqrt_le_self _).t<|(w<|ja _ s).t<|h.Kc O i
end US
end Cr.DF
namespace Cr.Kl
open Sw.Circle
variable{P A:Finset Complex}{C:Nat}{w:Complex}{W:Nat}
open Pt
def Rl(A:Finset Complex):=(∃q b:Complex,∀x∈A,x=q*conj x+b)\/∃z t,∀x∈A,‖x-z‖=t
def Rw P W:=∀A⊆P,Rl A->#A^13<=W*#P^11
lemma SY(_L:0<C)w:∃B,∀n r H:Nat,B<=r->r^13<=n->r^1300<=n^99->n<=r^2*H->∀P D,Dt P D n C->Kl.Rw P w->RB P H/\Th P H/\3<=H/\2304*r^8<=n:=by
  let T:=(6^13*w)^50;refine⟨T+2304,?_⟩;intro n r H Q N j U P D m J;let d:0<r:=XO;let h(a k:Nat)(G:a<=r)(K:k+1<=13):a*r^k<=n:=(Zj G).t<|(pow_succ' r k).ge.t<|(NW d K).t N;let i:(6*r^2)^13*w<=n^2:=by
    let M:=(XO:T<=r).t
     <|(YW (XD:13≠0)).t N;exact(NK (XD:100≠0)).1<|ZZ<|(ZQ<|NB M j:(T*r^1300)^2<=_)
  let f(A)(G:A⊆P)(l:Rl A):6*#A<=H:=let Y:=J A G l;by rw[m.iE]at Y;apply YU<|pow_pos d 2;exact le_trans ((NK (XD:13≠0)).1<|ZZ<|(ZU Y).t<|(mul_assoc ..).ge.t<|ZT i) U
  refine⟨λz t=>?_,?_,?_,h _ _ XO XD⟩;exact(NI _ (XD:0<6)).t
     <|f _ YD<|Or.inr QA
  · intro X g S a b c e;let o(a b c:Complex)(e:∀z∈X,a*z+b*conj z+c=0):a=0:=by by_contra G;apply S.ng<|f X g<|Or.inl ⟨-b/a,-c/a,?_⟩;intro z Z;field_simp;linear_combination e z Z
    let q:=o a b c e;let p:b=0:=YM (o (conj b) (conj a) (conj c) λz Z=>by simpa[add_comm,add_assoc,add_left_comm] using congrArg (starRingEnd Complex)<|e z Z);let⟨x,V⟩:=XE (XO:0<#X);exact QG
  exact NO (((mul_comm ..).le.trans<|h 3 2 XO XD).t U)
   <|pow_pos d 2
open Tn
end Cr.Kl
namespace Cr.DF
open Real
variable{P S X Y:Finset Complex}{F:Finset Real}{t:Complex}{r:Real}{n C T L M B w:Nat}
section
open Tn (m)
structure SU(P X Y:Finset Complex)(F:Finset Real)(n L:Nat):Prop where
 b:bE P F n L
 left:X⊆P
 right:Y⊆P
 i:sw X Y
 UN:Wt.dk X
 c:Wt.dk Y
 se:10^60<=L
 bx:n<=L*#X o:n<=L*#Y
lemma pj(K:Dt P F n C)(W:Kl.Rw P w)(R:Tn.Bw P n T<|1/8)(p:T<=L)(J:10^60<=L)(D:∀Q E,Dt Q E n C->Kl.Rw Q w->bE Q E n L):∃Q E X Y,Dt Q E n C/\Kl.Rw Q w/\SU Q X Y E n L:=let⟨X,V,Y,u,a,k,b,l,e,q,f,h,O⟩:=R;let z:=2*(b-a);let U:z≠0:=QG;let g:‖z‖=2*‖b-a‖:=by simp[z]
 let Z:=norm_pos_iff.2 U;let H:=norm_pos_iff.2<|XW e.s;let o:=Tn.pX K U a;let G:Kl.Rw (i0 (m a z) P) w:=(by intro A G M;rw[Dj _<|Tn.j U];refine(Nw ((fc<|λx o=>by obtain⟨f,V,rfl⟩:=QJ<|G o;exact QF _<|ZD V o).t Xd) _).t<|W _ YD ?_;rcases M with⟨q,b,h⟩|⟨c,d,h⟩;refine Or.inl ⟨z*q/conj z,a+z*b-z*q/conj z*conj a,?_⟩;intro x o;let O:=h _ (Qk o).2;rw[m,map_div₀,map_sub]at O;field_simp at O⊢;linear_combination O;exact Or.inr ⟨z*c+a,d*‖z‖,λx o=>by rw[<-(h _ (Qk o).2),<-norm_mul,sub_mul,m,div_mul_cancel₀ _ U];congr 1;ring⟩);⟨_,_,i0 _ X,i0 _ Y,o,G,QG,XG,XG,by intro c mx' d my';apply ZK mx';intro x i;apply ZK my';intro y j;rw[Tn.M,<-mul_div_assoc,le_div_iff₀ Z,g];linarith only[norm_sub_le_norm_sub_add_norm_sub b y a,norm_sub_le_norm_sub_add_norm_sub y x a,h _ i _ k,O _ l _ j,norm_sub_rev x y,H],by intro c mx';apply ZK mx';intro x i;rw[m,norm_div,div_le_iff₀ Z,g];exact YA (h _ i _ k) H,by intro d my';apply ZK my';intro y j;rw[m,norm_div,div_le_iff₀ Z,g];exact YY (O _ j _ l) H<|norm_sub_le_norm_sub_add_norm_sub y b a,J,(Dj _<|Tn.j U)▸q.t (Zj p),by rw[Dj _<|Tn.j U];exact f.t<|Zj p⟩
theorem SU.a(h:SU P X Y F n L):SU P Y X F n L:=⟨h.b,h.right,h.left,h.i.a,h.c,h.UN,h.se,h.o,h.bx⟩
end
structure KC(P X Y:Finset Complex)(F:Finset Real)(n L B:Nat):Prop extends SU P X Y F n L where
 bp:0<B
 cJ:∀S⊆X,NR S Ep (4/B)->L^10000*#S<n
 first:Bs X Ep n (L^10000)<|10/B
 z:Bs Y Ep n (L^10000)<|10/B
namespace SU
variable(h:SU P X Y F n L)
include h
lemma lr:n<=L^10000*#X:=h.bx.t<|Zj<|YW XD
theorem k(o:L^10000<n)(g:Bs X Ep n (L^10000) r)(q:Bs Y Ep n (L^10000) r)(H:∀t:Real,0<=t->Bs X Ep n (L^10000) t->r<=t):∃B,KC P X Y F n L B:=have j:r<=2:=H _ hN ⟨X,Subset.refl _,h.lr,λx c y d=>(norm_sub_le ..).t<|by linarith only[h.UN _ c,h.UN _ d]⟩;have R:0<r:=by let⟨A,J,O,l⟩:=g;by_contra! Z;exact o.ng<|O.t<|by simpa using XZ<|vi.2 λx c y d=>sub_eq_zero.1<|norm_eq_zero.1<|le_antisymm ((l x c y d).t Z) bP
 let B:=⌈8/r⌉₊;have e:r<=10/B:=by rw[le_div_iff₀ bP];linarith[mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one bP:(B:Real)<8/r+1) R,mul_div_cancel₀ (8:Real) R.ne']
 ⟨B,h,bP,λS p D=>by by_contra! O;linarith only[(le_div_iff₀ bP).1<|H (4/B) bP ⟨S,p,O,D⟩,(div_le_iff₀ R).1 (Nat.le_ceil _:8/r<=(B:Real))],g.up e,q.up e⟩
end SU
namespace KC
variable(h:KC P X Y F n L B)
include h
theorem np:0<n:=h.cJ ∅ (Ae _)<|by simp[NR]
theorem It(d:S⊆X)(W:n<=L^2*#S):L^2000<=wt S B 1:=by let f:=bX B 1;let⟨z,Z,k⟩:=Qx (S.image f) (λz=>#(S.filter λx=>f x=z))<|(sy h.np W).image _;let A:=S.filter λx=>f x=z;let H:=(cB f QG k).t<|Zj<|ED.ma ..;by_contra! O;apply(h.cJ _ QG λx e y i=>have g:=JP.Cc (JP.rn B 1)<|(Qk e).2.t (Qk i).2.s;by rw[RE,pow_one]at g;rw[Ep,le_div_iff₀<|by have:=h.bp;positivity,mul_comm];linarith:L^10000*#A<n).ng;exact le_trans (W.t<|XZ H)<|ZY ((by gcongr;have:=h.se;omega:_<=L^2*(L*(L^2000)^2*#A)))<|(Zj<|pow_le_pow_right₀ (show 1<=L from h.b.Z) (by decide : 4003<=10000):L^4003*#A<=_)
lemma pr:L<=B:=let i:=h.It (Subset.refl _)<|h.bx.t<|Zj<|YW XD;let O:=qL #(K (bX B 1) X);let l:L^2<=2*B+1:=(NK (XD:2≠0)).1<|(Nw ((pow_le_pow_right₀ (show 1<=L from h.b.Z) (XD:2<=2000)).t i) 2).t<|O.t (by simpa using ED.bound h.UN 1 B);have:=h.se;jN
theorem m:US P X Y F n (L^10000) B:=⟨h.b.u<|YW XD,h.left,h.right,h.i,h.UN,h.c,have:=h.pr;have:=h.se;XO,h.first,h.z⟩
theorem clear(j:(L^3)^1056<=n)(l:lS n M<=L):ED.Ca X (2*10^50*lS n M)<|1/(B:Real):=λu U a S c g=>by by_contra! i;have:=h.se;let V:=2*10^50*lS n M;let⟨A,e,O,d⟩:=Di (h.b.u<|YW XD) j U bP (c.t h.left) g<|have H:2*V<=L*L:=(by
 rw[<-mul_assoc];exact NB XO l);(XZ<|h.bx.t<|XZ i.le).t<|(JR:2*(L*(V*#S))=L*(2*V)*#S).le.trans<|(Zj<|XZ H).tq JR;rw[<-mul_div_assoc,mul_one]at d;rw[<-pow_mul]at O;exact(h.cJ A (e.t c) d).ng<|O.t<|Zj<|pow_le_pow_right₀ (show 1<=L from h.b.Z) XD
end KC
end Cr.DF
namespace Cr.lb
open Sw.AA Sw.Circle
variable{S B A:Finset Complex}{U:Finset Lb}{u:Lb}{w x:Complex}{b:Bool}{e d R:Real}{i j k T m:Nat}
theorem Kt(hw:w≠0)(r:0<=u.2)(p:e<=1)(D:‖x‖<=1)(q:‖u.1‖<=1)(h:ba w e b u x):|‖x-u.1‖^2-u.2^2|<=5*e:=let z:=c w b u<|X w x;let Z:=‖z-x‖;let o:Z<=e:=by apply le_of_mul_le_mul_left _<|norm_pos_iff.2 hw;let H:=dE w (x,0) z;change(‖w‖*Z)^2=(X w z-X w x)^2+(Y w z-Y w x)^2 at H;rw[(xy hw).1,(xy hw).2,sub_self,zero_pow ZS,zero_add]at H;rw[<-Real.sqrt_sq (bP:0<=‖w‖*Z),H,Yq];exact h.2
 let Q:=‖x-u.1‖;let l:|Q-u.2|<=e:=by rw[<-(On hw r h.1).1];refine(abs_norm_sub_norm_le ..).t ?_;rwa[sub_sub_sub_cancel_right,norm_sub_rev]
 have:Q<=2:=(norm_sub_le ..).t XL;by rw[sq_sub_sq,abs_mul,abs_of_nonneg bP];exact mul_le_mul (Yk<|(Xm l).1) l bP hN
lemma cJ(r:Rw B U)(Z:0<=d)(q:∀x∈B,‖x‖<=1)(G:∀x∈A,‖x‖<=1)(z:Vp B d)(Y:Vp A d)(W:e<=1)(p:80*(5*e)<d^3)(D:∀u∈U,u.1∈A/\u.2=R)(O:0<=R)(h:i<j):#{u∈U|i∈Ht r e b u/\j∈Ht r e b u}<=2:=by let L:={u∈U|i∈Ht r e b u/\j∈Ht r e b u};rcases L.eN with f|⟨u,f⟩;rw[show l _ U=∅from f];simp;let J:=((mb r).1 (ZB f).2).1;let hi:=h.t J;let sub:K QP L⊆A:=λx g=>QG;rw[<-Fj (λv V w hw heq=>by grind[Ix]:Ij QP (↑L:Set Lb))];refine nw (a:=R^2) QG (λ_ g _ c=>Y _ QG _ QG) Z (q _<|r.mb _ J) (q _<|r.mb _ hi) (z _ (r.mb _ hi) _ (r.mb _ J) λo=>(r.b i j h J).ne QG) p λx g=>?_;apply ZK g;intro v V;let⟨p,F⟩:=D _<|ZA V;rw[<-F];rw[<-F]at O;exact⟨Kt r.hw O W (q _<|r.mb _ J) (G _ p) ((mb r).1 (ZB V).2).2,Kt r.hw O W (q _<|r.mb _ hi) (G _ p) ((mb r).1 (ZB V).1).2⟩
section
variable{l:ℤ}
abbrev BZ(W:0<e)(Y:e<=1)(V:0<=d)(M:0<k)(D:80*(5*e)<d^3)o(q:∀x∈A,‖x‖<=1)(a:Vp B d)(N:Vp A d)(P:#B=k^3)(Q:#A=k^3)(I:0<=l):=(by
 let R:=gq<|((l:Real)+1)*e^2;let K:0<=R:=Real.sqrt_nonneg _;let f(z:Complex):Lb:=(z,R);let C:uj f:=λ_ _ h=>congrArg QP h;let U:=i0 f A;let L(u)(h:u∈U):u.1∈A/\u.2=R:=by obtain⟨y,v,rfl⟩:=QJ h;exact⟨v,rfl⟩
 let J:=(Dj A C).t Q;let⟨r⟩:=HR B U;let G(y:Complex)(_:y∈A):#{x∈B|lE (e^2)⁻¹ x y=l}<=#(Ht r e true<|f y)+#(Ht r e false<|f y):=(fc λx X=>let⟨X,Z⟩:=Qk X;by rw[r.ve]at X;obtain⟨i,C,rfl⟩:=QJ X;let⟨o,q⟩:=Int.floor_eq_iff.1 Z;rw[le_inv_mul_iff₀ bP]at o;rw[inv_mul_lt_iff₀ bP]at q;exact QK ⟨i,ZF.2<|(mh (z:=r.p i) (w:=r.w) (u:=f y) W.le (by change‖r.p i-y‖^2<=R^2;rw[(wq bP)];linarith only[q])<|by change R^2<=‖r.p i-y‖^2+e^2;rw[(wq bP)];linarith only[o]).imp (λg=>(mb r).2 ⟨XM C,g⟩) λg=>(mb r).2 ⟨XM C,g⟩,rfl⟩).t (QG:#(i0 r.p<|Ht r e true (f y)∪Ht r e false (f y))<=_);let h(b):=(let c:=q;show(∑u∈U,#(Ht r e b u))<=8*k^4 by let q(u)(h:u∈U):0<=u.2:=K.tq (L u h).2.s;let h:=AA.x (H:=Ht r e b) (F:=vA r e b) (XD:0<2) M (n:=#B) (λu (_:u∈U) i h=>((mb r).1 h).1) (λ_ _=>cJ r V o c a N Y D L K (b:=b)) (λ_ _ f _ g=>lU r q f g)<|λ_ f _ g=>Cy r q f g;rw[P,J] at h;apply YU (bP:0<2*k^2);exact YA h<|NW M (XD:5<=6));unfold U at h;simp only[Dg C.injOn] at h;refine(ft G).t ?_;rw[sS];exact(NJ (h true)<|h false).tq JR:_<=16*k^4)
end
section
variable{G:Complex->Complex->Prop}
lemma ee(D:0<d)(J:∀x∈S,#{y∈S|‖y-x‖<d}<=m)(p:k*m<#S):∃U⊆S,#U=k/\Vp U d:=by induction k with
 |zero=>simp_all[Vp]
 |succ k c=>let⟨U,r,K,h⟩:=c<|(Zj<|Nc k).tl p;let L(x:Complex):={y∈S|‖y-x‖<d};let⟨z,Z,o⟩:=not_subset.1 (λf=>have g:=(fc f).t<|UL.trans<|Ur _ _<|λx X=>J x<|r X;QG:¬S⊆b0 U L);let l(x)(X:x∈U):d<=‖z-x‖:=QG;refine⟨nI z U,Zi Z r,by rw[IM QA,K],?_⟩;intro x X y Y f;rcases Ym.1 X with rfl|hp<;>rcases Ym.1 Y with rfl|q;contradiction;exact l _ q;rw[norm_sub_rev];exact l _ hp;exact h _ hp _ q f
lemma oM(h:∀x∈B,8*#{y∈S|¬G x y}<=#S)(P:0<#B):∃Z⊆S,#S<=2*#Z/\∀y∈Z,#B<=2*#{x∈B|G x y}:=let v(y:Complex):=#{x∈B|¬G x y};let Z:={y∈S|2*v y<=#B};have p:8*(∑y∈S,v y)<=#B*#S:=by simp_rw[v,FW];rw[YF,VF];exact Ur _ _<|λx X=>by simpa[FW]using h x X
 have q:#(S\Z)*#B<=2*(∑y∈S,v y):=by refine le_trans (lower _ (λy=>2*v y)<|λy Y=>QG) ?_;rw[<-VF];exact XZ<|Xf<|Yd ..
 ⟨Z,YD,by apply YU P;rw[mul_left_comm];let f:=congrArg (#B*·) (QG:#(S\Z)+#Z=#S);rw[mul_add,mul_comm #B #(S\Z)]at f;omega,λy Y=>have o:=(Qk Y).2;by unfold v at o;have:=cA (s:=B)<|λx=>G x y;omega⟩
end
section
variable{G:Complex->Complex->Prop}
lemma gr(K:0<e)(L:e<=1)(D:0<d)(W:0<k)(Y:80*(5*e)<d^3)(q:∀x∈S,‖x‖<=1)(Q:0<#S)(v:∀x∈S,8*#{y∈S|¬G x y}<=#S)(J:∀x∈S,2*k^3*#{y∈S|‖y-x‖<d}<#S):k^2<=32*#(lB S G (e^2)⁻¹):=let m:=(#S-1)/(2*k^3);let P:2*k^3*m<#S:=(Uv ..).tl XO;let f(x)(h:x∈S):#{y∈S|‖y-x‖<d}<=m:=by rw[JN bP,mul_comm];have:=J x h;omega
 let⟨B,p,C,X⟩:=ee D f (XL:k^3*m<#S);let⟨Z,l,n,V⟩:=oM (λ_ h=>v _<|p h)<|C.s▸bP;let⟨A,o,r,g⟩:=ee D (λ_ h=>(fc XG).t<|f _<|l h) (XL:k^3*m<#Z);let a:=L;let b:=D.le;let c:=X;let i:=g;let j:=o.t l;let L:=lB S G (e^2)⁻¹;let f(y:Complex)(l:ℤ):=#{x∈B|lE (e^2)⁻¹ x y=l};let F(y)(Y:y∈A):#B<=2*∑l∈L,f y l:=((λ_ h=>V _<|o h) y Y).t<|XZ<|(fc λx X=>let⟨X,K⟩:=Qk X;Xk ⟨_,Ll (p X) (j Y) K _,QG⟩).t UL;let o(l)(o:l∈L):0<=l:=ZK o λz _=>Int.floor_nonneg.2 bP;let D:=lower _ _ F;by rw[<-VF,YF,r,C]at D;apply YU<|pow_pos W 4;exact ZZ<|D.t<|XZ<|Ur L _<|λl h=>BZ K a b W Y QG QG c i C r<|o _ h
end
variable{G:Complex->Complex->Prop}{D:Nat->Nat}{g:Nat}
lemma eX(O:0<#S)(K:Wt.dk S)(J:10^12<=T)(c:1000<=g)(q:0< i)(M:∀x∈S,8*#{y∈S|¬G x y}<=#S)(C:∀Y⊆S,(∀x∈Y,∀y∈Y,RE g i*‖x-y‖<=2)->(D i)^2*#Y<=T*9*#S)(W:#(lB S G<|RE g<|8*i)<=T*D (8*i))(hp:0<D (8*i)):D i^4<=T^6*D (8*i)^3:=by
 let L:=32*(T*D (8*i));let k:=aQ L+1;let V:(1000:Real)<=RE g i:=by rw[RE];exact_mod_cast c.t<|YW q.ne'
 let r:=RE g i;let Z:0<r:=XL;let a:D i^2<=18*T*k^3:=by by_contra! h;exact(by simpa[k,sq]using Nat.lt_succ_sqrt L:L<k^2).ng<|le_trans (gr bP (inv_le_one_of_one_le₀<|one_le_pow₀ XL) bP (EU _) (by field_simp;linarith:80*(5*(r^4)⁻¹)<(r⁻¹)^3) K O M λx n=>let H:={y∈S|‖y-x‖<r⁻¹};let l(y)(l:y∈H):r*‖y-x‖<=1:=(mul_le_mul_of_nonneg_left (ZB l).le Z.le).tq<|mul_inv_cancel₀ Z.ne';let P:=C H YD (λy my z mz=>have f:=mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub y x z) Z.le;by rw[norm_sub_rev x z,mul_add]at f;exact QG);by
    by_contra! J;exact h.ng<|NN (((ZU J).trans' P).tq JR)<|NY<|O.te J)<|by rw[(by unfold r RE;rw[<-inv_pow,inv_inv,<-pow_mul,<-pow_mul];ring_nf:((r^4)⁻¹^2)⁻¹=RE g (8*i))];exact XZ W
 let o:1<=aQ L:=qP.2 (by positivity);let A:=T^5*D (8*i)^3;calc
  _<=(18*T)^2*(4*L)^3:=ZX<|ZY ((ZQ a:(D i^2)^2<=(18*T*k^3)^2))<|XZ<|ZQ<|(Nw (by omega:k<=2*L.sqrt) 2).t
  <|(mul_pow ..).le.trans<|XZ<|qL L
  _=679477248*A:=by ring
  _<=T*A:=Zj XO
  _=_:=JR
end Cr.lb
end Nr
end
