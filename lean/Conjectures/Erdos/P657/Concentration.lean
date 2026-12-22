import Conjectures.Erdos.P657.Bounds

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
open Cr.RF (WE)
open Cr.Rf (DO De Ep dO ia sy)
open Cr.JP
open Cr.Sk Cr.Dy Cr.HP
open Cr.ED (bX lS wt)
namespace Cr
open Real
namespace UC
variable{ι:Type}{P S W X Y U:Finset Complex}{F:Finset Real}{a x y z u t o y':Complex}{r s f:Real}{D:Nat->Nat}{n C T k m j K J L R M i B A:Nat}{G:Complex->Complex->Prop}
structure Pf(X:Finset Complex)(G:Complex->Complex->Prop)(D:Nat->Nat)(B M T:Nat):Prop where
 bg:10^60<=T
 TM:2*M+1<=T
 base:100<=B
 UN:Wt.dk X
 Lu:∀u:Complex,‖u‖=1->∀a:Complex,∀S⊆X,ES S u a (1/B)->10^50*#S<=#X
 pos:0<D 0
 mono:∀i j,i<=j->j<=2*M->D i<=D j
 mY:∀j≤2*M,T^2*(D j)^2<=#X tc:∀j≤2*M,#(i0 (cV<|RE B j) X)<=T*(D j)^2
 cJ:∀j≤2*M,∀(C:Nat)(Y),Y⊆X->(∀x∈Y,∀y∈Y,RE B j*‖x-y‖<=C)->(D j)^2*#Y<=T*(C+1)^2*#X
 bA:∀x∈X,10^50*#{y∈X|¬G x y}<=#X LU:∀j≤2*M,#(lB X G<|RE B j)<=T*D j
namespace Pf
variable(h:Pf X G D B M T)
include h
lemma ea:(100:Real)<=B:=Qh h.base
lemma bp:0<B:=Zz h.base
lemma ge:2<=B:=Zz h.base
theorem Z:0<T:=Zz h.bg
theorem dp(O:j<=2*M):0<D j:=h.pos.te<|h.mono 0 j XO O
theorem xp:0<#X:=(NX (pow_pos h.Z _)<|pow_pos h.pos _).te<|h.mY 0 bP
lemma dist(O:x∈X)(Z:y∈X):‖x-y‖<=2:=(norm_sub_le ..).t<|by grind[h.UN _ O,h.UN _ Z]
lemma nB x:10^50*#{y∈X|¬JP.fR B (y-x)}<=#X:=h.Lu 1 ZS x _ YD λy O=>by rw[rY,one_mul];have:=h.bp;refine(Ox _).t<|(le_div_iff₀ XB).2 ?_;rw[mul_comm];exact le_of_not_ge (Qk O).2
theorem ag(H:JP.fR B u)x:10^50*#{y∈X|¬e B u (y-x)}<=#X:=let O:0<‖u‖:=lt_of_not_ge λO=>have:=mul_nonpos_of_nonneg_of_nonpos (NH B) O;(XL:¬(1:Real)<=B*‖u‖) H;have:=h.bp;h.Lu (conj u/‖u‖) (by simp[O.ne']) x _ YD λy g=>by rw[show(rY (conj u/‖u‖) x y).im=WE u (y-x)/‖u‖by simp[rY,div_mul_eq_mul_div,Complex.div_ofReal_im,WE,XC,sub_eq_add_neg],abs_div,abs_of_pos O,div_le_div_iff₀ O bP];apply le_of_mul_le_mul_left _ (bP:(0:Real)<B);exact le_trans QG<|((le_of_not_ge (Qk g).2).t H).tq JR
end Pf
theorem wR(c:0<B)(h:i<=j)(H:lE (RE B j) x y=lE (RE B j) x y'):lE (RE B i) x y=lE (RE B i) x y':=by
 obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le h;let O(z):lE (RE B<|i+k) x z/(B^k:Nat)=lE (RE B i) x z:=by rw[lE,Sk.Bx,lE,Sk.Bx,<-Int.floor_div_natCast,ra,mul_right_comm];unfold RE;rw[Ny,mul_div_cancel_right₀ _ bP]
 rw[<-O,<-O y',H]
namespace Pf
variable(h:Pf X G D B M T)
include h
theorem Wh{A}(hi:i+3<=j)(p:j<=2*M)(q:x∈X)(d:Y⊆X)(I:∀y∈Y,JP.fR B (y-x)/\lE (RE B j) x y∈A):∃Z⊆Y,#Y<=2*#Z/\∃f:Complex->ℤ×ℤ×Bool,#(i0 f Z)<=#A*T^2*D (i+3)/\∀y∈Z,∀w∈Z,f y=f w->lE (RE B j) x y=lE (RE B j) x w/\RE B i*‖y-w‖<=1:=by
 let R:=HJ G x B;let he(y)(c:y∈Y):#X<=2*#(f0 (R y) X):=by let H:=uT (A:=X) (G y)<|λz=>e B (y-x)<|z-x;let hg:=h.bA y<|d c;let hh:=h.ag (I _ c).1 x;simp[R,HJ]at*;omega
 let⟨z,g,H⟩:=Qx X (λz=>#{y∈Y|R y z})<|XE h.xp;let Z:={y∈Y|R y z};let f y:=(lE (RE B j) x y,lE (RE B<|i+3) z y,Hd x z y);refine⟨Z,YD,NN ((Um R he H).tq<|by change 2*(#X*#Z)=_;ring) h.xp,f,by refine(fc (Yg.2 λy m=>Xa ⟨QG,ZL (by change lE (RE B<|i+3) z y∈_;rw[lE,norm_sub_rev];exact Ll QG g (ZB m).1 _)<|UE _⟩:i0 f Z⊆A×ˢ lB X G (RE B<|i+3)×ˢ (JZ:Finset Bool))).t ?_;rw[Fa,Fa,Yv,Fintype.card_bool];exact(XZ<|NB (h.LU _<|hi.t p) (have:=h.bg;XO:2<=T)).tq JR,?_⟩;intro y m w n eq;let⟨V,Q⟩:=Prod.mk.inj eq;let Q:=Prod.mk.inj Q;let O:=(let a:=rn ..;(by let b (v)(l:v∈X):‖Lz v y w‖<=4:=(norm_add_le ..).t<|YA (h.dist (d (Qk m).1) l)<|h.dist (d (Qk n).1) l;let H:=Rf.ia (b _ q) (b _ g) (lj a<|wR h.bp hi V)<|lj a Q.1;rw[norm_mul,cr,Jq,abs_of_nonneg a] at H;refine(le_mul_of_one_le_left bP<|((ZB m).2).t<|mul_le_mul_of_nonneg_left (Qg Q.2)<|sq_nonneg _).t ?_;rw[mul_assoc,pow_succ];exact mul_le_mul_of_nonneg_left (H.trans (show (8:Real)*2≤(B:Real) by linarith only [h.ea])) (sq_nonneg (B:Real)):(RE B<|i+3)*‖y-w‖<=(B:Real)^3));refine⟨V,le_of_mul_le_mul_left ?_ (have:=h.bp;bP:0<(B:Real)^3)⟩;rw[ra,mul_comm<|RE B i,mul_assoc] at O;rwa[mul_one]
abbrev tz{A:Finset ℤ}(H:i+3<=j)c g d(Q:∀y∈Y,JP.fR B (y-x)/\lE (RE B j) x y∈A):=let W:=#A*T^3*D j*#X;let V:=(D i)^2;show#Y*V<=#A*T^4*D j*#X by let⟨Z,w,O,f,b,e⟩:=h.Wh H c g d Q;calc _<=2*(#Z*V):=(Zj O).tq JR
 _<=_:=XZ<|((by refine(Zj<|cB f (λ_ m=>QF _ m) (k:=T*(1+1)^2*#X/V)<|λl _=>(JN<|pow_pos (h.dp (XO:i<=2*M)) 2).2<|by rw[mul_comm];refine h.cJ i (XO:i<=2*M) _ _ (YD.t<|w.t d) ?_;aesop).t ?_;rw[mul_assoc];exact XZ<|Nat.div_mul_le_self ..:_<=#(image f Z)*(T*(1+1)^2*#X))).t<|Zj<|b.t<|XZ<|h.mono _ _ H c
 _=8*W:=JR
 _<=T*W:=Zj<|Zz h.bg
 _=_:=JR
end Pf
def JL F(G:Complex->Complex->Prop)(D:Nat->Nat)B j n T x y:=let Z:=RE B<|j+3;G x y/\JP.fR B (y-x)/\(D j)^2*vL F (ED.TK Z) (lE Z x y)<=T^10*D (j+3)*n
namespace Pf
abbrev Xg(h:Pf X G D B M T)(hp:bE P F n T)(V:0<n)g Q:=let R:=D<|j+3;let Z:=#{y∈X|¬JL F G D B j n T x y};show 10^48*Z<=#X by
 let s:=RE B<|j+3;let A:={z∈(lB X G s)|T^10*R*n<(D j)^2*vL F (ED.TK s) z};let Y:={y∈X|JP.fR B (y-x)/\lE s x y∈A};let H:=h.tz (Y:=Y) (A:=A) le_rfl g Q YD<|λ_ m=>(Qk m).2;let q:T*#Y<=#X:=by let b:=h.dp (XO:j<=2*M);let e:=h.Z;apply YV (bP:0<(D j)^2*T*n);calc _=#Y*(D j)^2*(T^2*n):=JR
  _<=#A*T^4*R*#X*(T^2*n):=Zj H
  _=#A*(T^6*R*n)*#X:=JR
  _<=#A*(T^10*R*n)*#X:=by gcongr;decide
  _<=_:=(Zj (by calc _=∑_∈A,T^10*R*n:=ZS
  _<=∑z∈A,(D j)^2*vL F (ED.TK s) z:=ft λ_ m=>(ZB m).le
  _<=_:=by unfold vL;rw[<-VF,fF];exact XZ<|YE.t hp.ma:_<=(D j)^2*(T*n))).tq JR
 let l:Z<=#Y+#{y∈X|¬JP.fR B (y-x)}+#{y∈X|¬G x y}:=by refine le_trans (w ?_)<|YG.t<|NZ YG _;intro y O;let O:=Qk O;by_cases c:G x y;by_cases d:JP.fR B<|y-x;exact Vf _<|Vf _<|QH ⟨O.1,d,ZD (Ll Q O.1 c _)<|lt_of_not_ge<|λH=>O.2 ⟨c,d,H⟩⟩;exact Vf _ QG;exact FR _<|ZD O.1 c
 have:=h.bA x Q;have:=h.nB x;have:=(Zj h.bg).t q;omega
end Pf
def JT(W:Finset Complex)s o:=∀x∈W,s*‖x-o‖<=2
namespace Pf
abbrev aH(h:Pf X G D B M T)(O:Y⊆X)(Z:Y.Nonempty)g:=(let l:=cV<|RE B j;let⟨z,q,V⟩:=Qx (Y.image l) (λz=>#(Y.filter λx=>l x=z))<|Z.image _;let⟨o,b,c⟩:=QJ q;⟨Y.filter λx=>l x=z,YD,⟨o,QG⟩,(cB l QG V).t<|Zj<|(w XG).t<|h.tc j g,λx d y O=>by grind[Cc,rn]⟩:∃W⊆Y,W.Nonempty/\#Y<=T*(D j)^2*#W/\∀x∈W,JT W (RE B j) x)
end Pf
def QC(U:Finset Complex)z(r s:Real)(f:Complex->ι):=∀x∈U,∀y∈U,f x=f y->lE s z x=lE s z y/\r*‖x-y‖<=1
theorem HX(O:0<=r)(Z:0<=s)(h:r*‖x‖<=1)(k:s*‖y‖<=2):r*s*dO x y<=2:=(mul_le_mul_of_nonneg_left ((le_abs_self _).t<|DO x y) bP).t<|by rw[mul_mul_mul_comm];exact(mul_le_mul h k XB ZS).t ZS
theorem NM(Q:0<n)(V:100<=T)(d:n<=T*J)(H:J<=T*k^2*K)(c:J<=2*(T*k^2*L))(g:K<=4*i)(w:L<=2*j)(O:i*j<=2*m):n^2<T^5*k^4*m:=let b:=NY<|Q.te d;let e:0<k:=by by_contra! h;rw[zz h]at H;omega
 let l:0< m:=by by_contra! h;have:=Nat.mul_eq_zero.1<|zz<|O.t XO;grind
 let Z:=T^4*k^4*m;by calc _<=16*T^4*k^4*(i*j):=ZW<|((Nw d 2).tq<|sq _).t<|NB (ZU<|H.t<|ZU g)<|ZU<|c.t<|ZU<|ZU w
  _<=16*T^4*k^4*(2*m):=XZ O
  _=32*Z:=JR
  _<T*Z:=qf XO bP
  _=_:=JR
abbrev bL(H:0<J)(h:T^47*k^16*K^3*L<=J^4)O:=let Z:=(T^5*k^4)^4*T^4*(T*K*T^2*L);(by apply YU<|pow_pos H 4;exact ZX<|ZY ((ZU<|Nw O 2:Z*(J^2*m)^2<=Z*(T^10*K*n)^2))<|ZT h:Z*m^2<=n^2)
structure UR(X P:Finset Complex)(F:Finset Real)(G:Complex->Complex->Prop)(D:Nat->Nat)(n B M T:Nat):Prop extends Pf X G D B M T where
 b:bE P F n T
 sub:X⊆P
 yp:n<=T*#X ma:∀j≤2*M,(T*D j*T^2*D j)^16<=n
namespace UR
variable(h:UR X P F G D n B M T)
include h
abbrev sf(hi:i+3<=j+3)(hk:k<=2*M)(he:i+k=j+3)H:=let Y:=RE B<|j+3;show(D j)^4<=T^47*(D k)^16*(D<|j+3)^3*D (i+3)by
 let hn:=h.xp.te<|h.b.card h.sub;let p:=JL F G D B j n T;let b:∀x∈X,10^48*#{y∈X|¬p x y}<=#X:=(λ_ m=>h.Xg h.b hn H m);let⟨W,hw,V,Q,x,hx,y,hy,hw',hv',ht,hs,hc⟩:∃W⊆X,∃V⊆X,∃x∈W,∃y∈V,#X<=T*(D k)^2*#W/\#X<=2*(T*(D k)^2*#V)/\JT W (RE B k) x/\JT V (RE B k) y/\∀z∈V,p x z/\lU p W z:=(by
   let⟨W,Q,⟨o,d⟩,he,hc⟩:=h.aH (Subset.refl _) (XE h.xp) hk;let q:=lU p W;let Y:={y∈X|p o y/\q y};let hy:#X<=2*#Y:=by have:=Ba p (Y:={y∈X|¬q y}) QG YD QA<|λy hy=>le_of_not_ge (Qk hy).2;let O:=uT (A:=X) (p o) q;let H:=b _<|Q d;unfold Y;omega
   let⟨V,hv,⟨y,c⟩,O,H⟩:=h.aH (Y:=Y) YD (XE<|Zz h.xp) hk;exact⟨W,Q,V,QG,o,d,y,c,he,XO,QG,H y c,QG⟩);let W':=W.filter λz=>p z y;let hz:W'⊆W:=KF ..;let ha (z)(m:z∈W'):JP.fR B (z-y)/\lE Y y z∈lB X G Y:=by let⟨hm,hg,hf,_⟩:=Qk m;grind[JP.fR,lE,norm_sub_rev,Ll]
 let hb (z)(m:z∈V):JP.fR B (z-x)/\lE Y x z∈lB X G Y:=⟨(hc _ m).1.2.1,Ll (hw hx) (Q m) (hc _ m).1.1 _⟩;let⟨U,hu,hu',f,hf,N⟩:=h.Wh hi H (Q hy) (hz.t hw) ha;let⟨Z,c,hz'',g,hg,h₂⟩:=h.Wh hi H (hw hx) Q hb;let O:=hu.t hz;let hr:=by let hl:=(let b:JT U (RE B k) x:=(λz m=>ht _<|O m);let r:JT Z (RE B k) y:=(λz m=>hs _<|c m);λ(E:QC U y (RE B i) (RE B<|i+k) f)(I:QC Z x (RE B i) (RE B<|i+k) g)=>show Rp U Z f g (ED.TK<|RE B<|i+k) 10 by rw[ra] at E I⊢;intro u m v n e l;let⟨N,h⟩:=QV m;let O:=QV n;exact(let c:=u.1;let d:=u.2;let j:=v.1;let p:=v.2;let q:=RE B i;let t:=RE B k;let w:=rn ..;let z:=rn ..;let A:=E _ N _ O.1 e;let C:=I _ h _ O.2 l;(by have hh {o u v:Complex}(h:lE (q*t) o u=lE (q*t) o v):q*t*(‖o-u‖^2-‖o-v‖^2)<=1:=(mul_le_mul_of_nonneg_left (le_abs_self _) bP).t<|cQ (mul_nonneg w z) h;apply gN;rw[<-mul_sub,(show ‖c-d‖^2-‖j-p‖^2=‖y-c‖^2-‖y-j‖^2+(‖x-d‖^2-‖x-p‖^2)+2*dO (j-c) (d-y)+2*dO (p-d) (j-x) by simp[dO,<-ox,Ky];ring)];push_cast;linarith[hh A.1,hh C.1,HX w z (by rw[norm_sub_rev];exact A.2)<|r _ h,HX w z (by rw[norm_sub_rev];exact C.2)<|b _ O.1]:lE (q*t) c d<=lE (q*t) j p+(10:Nat))));rw[he] at hl;exact hl N h₂
 let hw'':#W<=4*#U:=let hh:#W<=2*#W':=(by grind[lU,cA]);XO;let L:=U×ˢ Z;have h₃:#U*#Z<=2*#(L.filter λz=>p z.1 z.2):=(by calc _=∑ _∈Z,#U:=by simp[mul_comm]
  _<=∑y∈Z,2*#(U.filter λx=>p x y):=ft λy hy=>have he:=fc<|UF (λx=>¬p x y) O;have O:=(λz m=>(hc _<|c m).2) y hy;by unfold lU at O;have:=cA (s:=U)<|λx=>p x y;omega
  _=_:=by rw[<-VF,FW _ L,Zc,YF (s:=U)];simp only[FW]);let hm:=nA (D<|i+3)<|nA (T^2)<|h.LU _ H;let hs':=h.dp H;let hs'':=h.dp<|hi.t H;let hc':=h.Z;by_contra! d;apply(NM hn (Zz h.bg:100<=T) h.yp hw' hv' hw'' hz'' h₃).ng;exact h.b.V bP
  ((Nw (XZ<|h.mono _ _ hi H) _).t<|h.ma _ H)
  (O.t<|hw.t h.sub) (c.t<|Q.t h.sub) (hf.t hm) (hg.t hm) hr (Zz h.bg) (KF ..)<|λa m=>bL (h.dp (XO:j<=2*M)) d.le (ZB m).2.2
lemma jm(H:T^47*(D 64)^16<=R)(hi:64<=i)(w:i+48<=2*M)(g:R^4*D i<=D (i+24)):(R^2)^4*D (i+24)<=D (i+24+24):=by
 let Q(k:Nat)(V:k<=8):R^k*D (i+24)<=D (i+24+3*k):=by induction k with
  |zero=>simp|succ k ih=>
   let j:=i+24+3*k;let b:0<D i:=h.dp XO;let O:R*D j<=D (j+3):=by apply(NK (XD:3≠0)).1;apply YU (have:=h.dp (XO:64<=2*M);have:=h.Z;have:=lt_of_lt_of_le bP H;bP:0<R*D i);calc _=R^4*D i*(D j)^3:=JR
    _<=_:=ZW<|le_trans (ZY (Zj<|g.t<|h.mono (i+24) j (by omega) XO)<|(h.sf (i:=j-61) (by omega) (XO:64<=2*M) (by omega)<|show j+3<=2*M by unfold j;omega))<|NB (Zj H)<|h.mono (j-61+3) i (by omega) XO
   rw[pow_succ',mul_assoc,show i+24+3*(k+1)=j+3 by omega];exact(XZ<|ih XO).t O
 rw[<-pow_mul];exact Q 8 le_rfl
theorem c(O:T^47*(D 64)^16<=R)(hi:64<=i)(Z:R^4*D i<=D (i+24))(g:i+24*k+24<=2*M):(R^(2^k))^4*D (i+24*k)<=D (i+24*k+24):=by induction k with
 |zero=>simpa|succ k ih=>rw[pow_succ 2 k,pow_mul R,(JR:i+24*(k+1)=i+24*k+24)];exact h.jm (O.t<|YW ZS) XO XO XO
end UR
end UC
namespace DF
variable{P X Y:Finset Complex}{F:Finset Real}{n L M B H:Nat}
namespace KC
theorem gu(h:KC P X Y F n L B)(T:2*M+1<=L)(R:lS n M<=L)(d:L^100<=H)(o:H^1000<=n)(e:∀Y⊆X,∀j≤2*M,wt Y B j<=H):∃S⊆X,∃Y⊆X,n<=L^2*#Y/\∃G,UC.UR S P F G (wt Y B) n B M<|L^100:=by
 have p:=h.b;have x:=h.left;have i:=h.UN;have N:=h.se;have l:=h.pr;have O:=h.np;have ht':=(NS ZS L).t d;have z:=h.clear (by
  rw[<-pow_mul];exact(pow_le_pow_right₀ (show 1<=L from p.Z) (by decide: 3*1056<=100*1000)).t
  <|(pow_mul ..).le.trans<|(ZQ d).t o) R;let⟨Y,y,k,W⟩:=ED.pl (Rf.sy O h.bx) n B M;have c:n<=L^2*#Y:=by rw[sq,mul_assoc];exact h.bx.t<|XZ<|k.t<|Zj R
 have E:=Rf.sy O c;have f:=ED.eQ (B:=B) p O (y.t x) (λ_ h=>i _<|y h) T c
 <|λj J=>(ZQ<|NB (XO:4<=H)
   <|Nw (e Y y j J) 2).t (by
     rw[(JR:(H*H^2)^16=H^48)];exact(NW XO XD).t o);let⟨S,w,A,q⟩:=ED.Tu E N f;have b:=w.t y;have K:n<=2*L^2*#S:=jN;have r:2*n<=L^100*#S:=by
  have g:4*L^2<=L^100:=(Zj XO).t
  <|(pow_succ' L 2).s.le.trans<|NW p.Z XD;exact(XZ K).t<|jN
 have f:=NS (XD:100≠0) L;refine⟨S,b,Y,y,c,ED.GD F Y B n L M,⟨⟨N.t f,T.t f,XO,λ_ m=>i _<|b m,?_,ED.OC E _ _,λ_ _ h _=>ED.Nd XO h,?_,?_,?_,q,λ_ h=>ED.lQ p O h⟩,p.u f,b.t x,XO,?_⟩⟩;intro u i a U Q h;apply YU (by unfold lS;positivity:0<2*lS n M);exact(JR:2*lS n M*(10^50*U.card)=2*10^50*lS n M*U.card).le.trans
  <|(z u i a U (Q.t b) h).t<|k.t<|(XZ A).tq JR;intro j J;apply YV (have:=p.Z;bP:0<2*L^2);have g:=e Y y j J;apply le_trans _<|K.tq<|mul_comm ..;calc
   _<=H^2*H^2*(H*H^2):=by gcongr;omega
   _=H^7:=JR
   _<=_:=(NW (XO:0<H) XD).t o;exact λj _=>(fc<|ja _ w).t<|(ED.ma Y B j).t<|Zj XO;exact λj J C V Z E=>((let s:=O;let t:=p.card x;let⟨k,O⟩:=W _ J;(Zj<|(qL _).t<|Sm.M s t O).t<|(Sm.i t<|(Z.t w).t O).iE.t<|Zj<|Tn.gC (rn ..) E)).t
  <|(XZ r).tq JR;intro j J;have g:=e Y y j J;calc
  _<=(H*H*H^2*H)^16:=XG
  _=H^80:=JR
  _<=_:=(NW (XO:0<H) XD).t o
end KC
end DF
namespace DJ
open Dv.Ey
variable{I:Type}{S V W Z:Finset I}{p:I}{a b c d e r s t h:Real}{f g:I->Real}{A B C D E H K L M N R T i j:Nat}
lemma cS(h:AR H a b c d)(hT:10<=T)(O:0<=r)(o:s=r*(H:Real)^5)(w:Cp S s f g ((H:Real)^2) A)(Y:∀i,#{x∈S|aB r (lF f g<|d*c) x=i}<=B)(u:#(i0 (aB s f) S)<=K)(k:#(i0 (aB s g) S)<=K)(v:#(i0 (aB s<|lF f g a) S)<=K)(X:#(i0 (aB s<|lF f g b) S)<=K)(hc:#(i0 (aB s<|lF f g c) S)<=K):#S^4<=K^7*((T^5+1)*B*A^3):=by
 have J:0<=s:=o.s▸bP;let R(a):=i0 (aB s<|lF f g a) S;have he(p)(P:p∈Re s f g S):RO s f g a b c p∈R a×ˢ(R b×ˢ R c):=let G:=aj J P;Xa ⟨QF _ G.2.1.1,Xa ⟨QF _ G.2.1.2,QF _ G.1.2⟩⟩;rw[(JR:K^7=K^4*K^3),mul_assoc];refine(by
  let L:=sM S<|aB s g;let F(z:I×I):=(aB s f z.1,aB s f z.2);let G:#(i0 F L)<=K^2:=le_trans (fc<|show i0 F L⊆i0 (aB s f) S×ˢ i0 (aB s f) S from(Yg.2 λz hz=>let⟨a,b⟩:=QV (Qk hz).1;QG))<|by rw[Fa,<-sq];exact ZQ u
  exact le_trans (le_trans (ZX<|ZQ<|(cL S _).t<|ZT k)<|le_of_eq<|mul_pow ..)<|(XZ ((cL L F).t<|Zj G:#L^2<=K^2*#(Re s f g S))).tq JR:_<=_).t<|XZ<|(cB (RO s f g a b c) he ?_).t<|Zj (by rw[Fa,Fa];exact(NB v<|NB X hc).tq JR);intro z _;let E:={i∈(Re s f g S)|RO s f g a b c i=z};have n (p)(P:p∈E)(q)(Q:q∈E):=(Qk P).2.t (Qk Q).2.s;let l:=aB r<|lF f g<|d*c;have ht:#(i0 l<|i0 (λp=>p.1.1) E)<=1+1:=by refine Sk.nw ?_ O;intro x U y hy;apply ZK U;intro p P;apply ZK hy;intro q Q;rw[qe];have hp':=h.bg;apply le_of_mul_le_mul_left _ (bP:(0:Real)<(H:Real)^5);rw[mul_one,<-mul_assoc,mul_comm _ r,<-o];exact DT J (Qh h.bg) h.oW h.kt h.three h.eq (Qk P).1 (Qk Q).1 QG
 exact(FB J h.bg h.Dw h.three w YD n).t<|Zj<|(cB l QG<|λ_ _=>(fc<|UF _<|Yg.2 λ_ e=>(aj J (Qk e).1).1.1).t<|Y _).t<|Zj<|ht.t<|Zz (bP:0<T^5)
theorem sR(h:AR H a b c d)(ht:10<=T)(G:0<=r)(o:s=r*(H:Real)^5)(hn:0<N)(hr:#W<=T*R)(hu:Cp W s f g ((H:Real)^2)<|T^12*#W/N^2)(hf:Fw W s N R T f)(hg:Fw W s N R T g)(ha:Fw W s N R T<|lF f g a)(hb:Fw W s N R T<|lF f g b)(z:Fw W s N R T<|lF f g c):Fw W r N (6*R) (T^64)<|lF f g<|d*c:=by
 let⟨X,x,hx',hx''⟩:=hf;let⟨Y,hy,hy',hy''⟩:=hg.r x hx';let K:=hy.t x;let⟨P,hp,hp',m⟩:=ha.r K hy';let⟨Q,y,hq',F⟩:=hb.r QG hp';let⟨Z,hz,hz',hz''⟩:=z.r (by order) hq';let U:=hz.t<|y.t<|hp.t K;let⟨V,k,hv',J⟩:=pP (aB r<|lF f g<|d*c) W
  (have:0<T:=by omega
   bP:0<T^64*N) U (R:=R) λS q he=>by apply YU (XO:0<T);let O{l:I->Real}{D:Finset I}(h:S⊆D)(z:#(i0 (aB s l) D)<=T*N):=(fc<|ja _ h).t z;let u:=q.t hz;let v:=u.t y;let w:=v.t hp;exact((let n:=#W;show T*(#S)<=n by let L:=T^54*N^7;apply(NK (XD:4≠0)).1;apply YU (by unfold L;positivity:0<L);rw[mul_pow];calc
    _<=L*(T^4*((T*N)^7*(T^6*(n/(T^64*N))*(T^12*n/N^2)^3))):=XZ<|XZ<|(cS h ht G o (λ_ hl=>hu _<|hl.t<|q.t U) he QG (O w hy'') (O v m) (O u F)<|O q hz'').t<|XZ<|Zj<|Zj<|by rw[pow_succ];nlinarith[(bP:0<T^5)]
    _=_:=by unfold L;ring
    _<=n*(T^12*n)^3*(T^7*N^7):=Zj<|NB (Nat.div_mul_le_self ..)<|ZQ<|Nat.div_mul_le_self ..
    _<=_:=ZX<|(ZT<|ZT<|NW (XO)<|XD:T^43*N^7*n^4<=_))).t hr
 exact⟨V,k.t U,have:=Kq U;have:=Kq k;have:=Kq<|k.t U;XO,J⟩
def WI(W:Finset I)(s:Real)(N R T B:Nat)f:=∀r:Real,s<=r->r<=s*(B:Real)^Dy.fe->Fw W r N R T f
structure uH(W:Finset I)(s:Real)(N R T B:Nat)(f g:I->Real):Prop where
 bg:10<=B
 mY:10<=T
 pos:0<N
 se:0<s
 eJ:#W<=T*R
 ve:∀p:Real,|p|<=1->Cp W s (lF f g p) g ((B:Real)^Dy.fe) (T^12*#W/N^2)
 m:WI W s N R T B g
 zero:WI W s N R T B<|lF f g 0
 oW:WI W s N R T B<|lF f g 1
 fH:∃a:Real,|a|<=B/\1<=(B:Real)*|a|/\1<=(B:Real)*|a-1|/\WI W s N R T B (lF f g a)
theorem BW(G:10<=T)(o:i<=j):bm T i<=bm T j:=NW XO<|NW ZS o
namespace uH
variable(P:uH W s N R T B f g)
include P
lemma base i:B<=bm B i:=by simpa[bm]using BW P.bg<|zl i
lemma lr i:(10:Real)<=bm B i:=by exact_mod_cast P.bg.t<|P.base i
def Ft(_m:uH W s N R T B f g)i(a:Real):=|a|<=bm B i/\∀r:Real,s<=r->r*bm B i<=s*(B:Real)^Dy.fe->Fw W r N (6^i*R) (bm T i) (lF f g a)
lemma up(o:i<=j)(h:P.Ft i a):P.Ft j a:=let G:(bm B i:Real)<=bm B j:=by exact_mod_cast BW P.bg o
 ⟨h.1.t G,λr O m=>(h.2 r O<|(mul_le_mul_of_nonneg_left G<|P.se.le.trans O).t m).u (BW P.mY o)<|Zj<|NW XD o⟩
abbrev x i G(m:WI W s N R T B<|lF f g a):=(P.up bP<|by simp[Ft,bm,pow_zero,pow_one,one_mul];exact⟨G,λr o O=>m r o<|(le_mul_of_one_le_right (P.se.le.trans o) (by exact_mod_cast(Zz P.bg):(1:Real)<=B)).t O⟩:P.Ft i a)
abbrev U i:=P.x i ZS P.zero
abbrev o i:=P.x i (by exact_mod_cast(Zz P.bg)) P.oW
abbrev Xs(w:T<=H)(n:s<=r)J(m:a<=(B:Real)^Dy.fe):=show Cp W r (lF f g e) g a<|H^12*#W/N^2from λY z F=>(P.ve e J Y z λx U y O=>let⟨o,G⟩:=F _ U _ O;⟨(mul_le_mul_of_nonneg_right n bP).t<|o.t m,(mul_le_mul_of_nonneg_right n bP).t<|G.t m⟩).t XG
end uH
abbrev Jy J z u n v(X:Cp W s f g (B^2)<|T^12*#W/N^2)(hv:LA V s g C M)(G:V⊆W)(hy:#(W\V)<=R)(he:4*R<=#W)(O:|a|<=B)(hf:Fw W s N R T<|lF f g a):=let K:=f0 (aY s f g C a)<|W×ˢ W;show#W^2<=8*T*N*#K by
 let⟨S,o,he',hc⟩:=hf.r G hy;let L:=sM S<|aB s<|lF f g a;have hw:=o.t G;have hd:#L<=#(nT S s f g a C)+#K:=by rw[<-cA<|λp=>(C:Real)*|g p.1-g p.2|<=1];apply Nj;exact fc λp hp=>let⟨hp,hh⟩:=Qk hp;let⟨hp,hr⟩:=Qk hp;QH ⟨QG,hr,lt_of_not_ge hh⟩
 linarith only[show#W^2<=4*(T*N)*#L by have:=Kq hw;calc _<=(2*#S)^2:=ZQ XO
  _=4*#S^2:=JR
  _<=_:=ZW<|ZU<|(cL S _).t<|ZT hc,(XZ<|let b:=T^12*#W/N^2;let c:=O;let d:=hw;let l:=o;let Z:=nT S s f g a C;show#Z<=#W*(M*b)by let L:=Z;let E:=aB s<|lF f g a;have o(p)(P:p∈L):p.1∈S/\p.2∈S/\E p.1=E p.2/\(C:Real)*|g p.1-g p.2|<=1:=let⟨hl,O⟩:=Qk P;let⟨hz,o⟩:=Qk hl;QG;refine cB QP QG λx _=>?_;let Y:={p∈L|p.1=x};let U:=i0 UP Y;have r:Ij UP (Y:Set<|I×I):=λi r j G e=>QG;rw[<-Fj r];have w(y)(h:y∈U):y∈S/\E x=E y/\(C:Real)*|g x-g y|<=1:=QG;refine(cB (aB s g) QG ?_:#U<=#(i0 _ U)*b).t<|Zj<|hv U QG (by grind[abs_sub_comm,Dy.nR]);intro k _;apply X _ QG;intro p P q Q;have O:(10:Real)<=B:=Qh u;have hg:=cQ J<|(Qk P).2.t (Qk Q).2.s;exact⟨first J O c (XL:s*|g p-g q|<=2)<|(w _ QG).2.1.s.t (w _ QG).2.1,hg.t jN⟩).t<|tz z n v,NU (8*T*N) hd]
section
variable{U:Finset Real}
theorem xt(J:0<=r)(o:r*C=s)(w:10<=T)(z:10<=B)(Y:0<N)(u:T^16*M<=N)(k:Cp W s f g ((B:Real)^2)<|T^12*#W/N^2)(l:LA V s g C M)(n:V⊆W)(q:#(W\V)<=R)(v:4*R<=#W)(hw:0<#W)(hf:∀a∈U,|a|<=B/\Fw W s N R T (lF f g a)):span r U<=8*T*N*(2*1+1):=by let⟨D,O,x,y⟩:=ee U<|Bx r;apply YV (bP:0<#W^2);let o:=Um _ (λa G=>Jy (o▸mul_nonneg J (NH _)) w z Y u k l n q v QG QG)<|λp _=>(by
 rw[<-Fj<|x.mono<|QG];have G:=o▸mul_nonneg J (NH _);exact Sk.ma J λa F b z=>let⟨X,hh⟩:=ZB F;(le_mul_of_one_le_right bP hh.le).t<|by push_cast;let L(a):=lF f g a p.1-lF f g a p.2;let K:=g p.1-g p.2;rw[show r*|a-b| *(C*|K|)=s*(|a-b| *|K|)by rw[<-o];ring,<-abs_mul,show(a-b)*K=L a-L b by unfold L lF;ring];refine(mul_le_mul_of_nonneg_left (abs_sub ..) G).t ?_;rw[mul_add];exact(add_le_add (cQ G X)<|cQ G (ZB z).1).t hN:#{a∈D|aY s f g C a p}<=2+1);rw[y,Fa]at o;exact o.tq JR
end
lemma next T i:bm T (i+1)=((bm T i)^2)^64:=by unfold bm;rw[<-pow_mul,<-pow_mul,pow_succ]
lemma se(m:0<s)(G:s<=r)(O:1<=t)(o:r*(t^2)^64<=s*a):s<=r*(t^2)^5/\r*(t^2)^5*t<=s*a/\(t^2)^2<=a:=by let P:=m.te G;refine⟨G.t<|le_mul_of_one_le_right P.le<|one_le_pow₀<|one_le_pow₀ O,by rw[mul_assoc,<-pow_mul,<-pow_succ];rw[<-pow_mul]at o;exact(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ O XD) P.le).t o,?_⟩;apply le_of_mul_le_mul_left _ m;exact(mul_le_mul G (pow_le_pow_right₀ (one_le_pow₀ O) XD) bP P.le).t o
namespace uH
variable(P:uH W s N R T B f g)
include P
abbrev FY(hp:P.Ft i e)(z:|e|<=1)(q:P.Ft i a)w(v:P.Ft i c)(hu:1<=(bm B i:Real)*|b-e|)(y:d*(b-e)=a-e):=show P.Ft (i+1)<|e+d*(c-e)by
 let j:=bm B i;let k:=P.bg.t<|P.base i;let⟨Y,F⟩:AR (j^2) (a-e) (b-e) (c-e) d/\|e+d*(c-e)|<=((j^2)^64:Nat):=(by
  let Q:=(j:Real)^2;let F:(10:Real)<=j:=Qh k;let O:(j:Real)+1<=Q:=by unfold Q;nlinarith
  let hf:=(abs_sub ..).t<|(add_le_add q.1 z).t O;let hg:=(abs_sub ..).t<|(add_le_add v.1 z).t O;have w:1<=Q*|b-e|:=hu.t<|mul_le_mul_of_nonneg_right XL<|abs_nonneg _;have Y:|d|<=Q^2:=(le_mul_of_one_le_right (abs_nonneg d) w).t<|by rw[mul_left_comm,<-abs_mul,y,sq];exact mul_le_mul_of_nonneg_left hf XL
  rw[Ny,Ny];exact⟨by refine⟨jN,?_,?_,?_,?_,y⟩<;>rw[Ny]<;>assumption,(abs_add_le ..).t<|by rw[abs_mul];apply le_trans<|add_le_add z<|mul_le_mul Y hg (abs_nonneg _)<|sq_nonneg _;exact(by nlinarith[(one_le_pow₀ XL:1<=Q^3)]:_<=Q^4).t<|pow_le_pow_right₀ XL XD⟩);refine⟨F.tq<|by rw[next],?_⟩;intro r X hm;rw[next,Ny,Ny] at hm;have n:(1:Real)<=bm B i:=Yk<|P.lr i;let⟨o,O,U⟩:=DJ.se P.se X n hm;let H:=bm T i;have m:=NS (XD:2≠0) H;have G:=(by simpa[H,bm] using BW P.mY<|zl i:T<=H).t m;have l (x)(h:P.Ft i x):Fw W (r*((bm B i:Real)^2)^5) N (6^i*R) (H^2)<|lF (lF f g e) g<|x-e:=by rw[(show lF (lF f g e) g (x-e)=lF f g x by funext x;unfold lF;ring)];exact(h.2 _ o O).u m le_rfl
 have J:=sR Y (P.mY.t G) (P.se.le.trans X) QG P.pos (P.eJ.t<|NB G<|NI _ bP) (P.Xs G o z<|by rw[Ny];exact U) ((hp.2 _ o O).u m le_rfl) ((P.m _ o<|(le_mul_of_one_le_right (P.se.le.trans o) n).t O).u G<|NI _ bP) (l a q) (l b w)<|l c v;rw[(by funext x;unfold lF;ring:lF (lF f g e) g (d*(c-e))=lF f g (e+d*(c-e))),(JR:6*(6^i*R)=6^(i+1)*R)] at J;rw[next];exact J
abbrev Ra(G:P.Ft i a)(m:P.Ft i b)U O:=by simpa using P.FY (P.U i) ZS G m (P.o i) (YM U) (d:=d)<|YM O
abbrev Y(G:P.Ft i a)(m:P.Ft i b):=by
 simpa using P.FY (P.U i) ZS G (P.o i) m
  (by simpa using(by linarith[P.lr i]:(1:Real)<=bm B i)) (d:=a) ZS
theorem Ng i(F:3<=i):P.Ft i<|-1:=let⟨x,U,m,n,J⟩:=P.fH;let G(i:Nat):=P.x i U J;let O(i:Nat)(r:Real)(w:1<=(B:Real)*|r|):1<=(bm B i:Real)*|r|:=w.t<|mul_le_mul_of_nonneg_right (by exact_mod_cast P.base i)<|abs_nonneg _;P.up F<|P.Ra (P.FY (P.o 1) ZS (P.Y (G 0)<|G 0) (G 1) (P.U 1) (O _ _ n) (d:=x+1) JR) (G 2) (O _ _ m) JR
abbrev X m(J:P.Ft i a):=by let h:=P.FY (P.o i) ZS (P.U i) (P.Ng i m) J (by norm_num;linarith[P.lr i]) (d:=1/2) JR;rwa[(JR:1+1/2*(a-1)=(1+a)/2)]at h
abbrev n hi o:=show P.Ft (i+2) (1+a)from P.Ra (P.X hi o) (P.X hi<|P.U i) (by simp;linarith[P.lr<|i+1]) JR
abbrev neg m o:=(by simpa using P.Y (P.Ng i m) o:P.Ft (i+1)<|-a)
abbrev Ua(hi:3<=i)o(J:P.Ft i b)(G:1/2<=|a|):=(let O:=P.Ra J o (by nlinarith[P.lr i]) (d:=b/a)<|div_mul_cancel₀ _ (by grind[abs_zero]);by grind[P.Y (P.up (XO:i<=i+3) o)<|P.n XO O]:P.Ft (i+4)<|a+b)
abbrev add(hi:3<=i)o J:=(by by_cases z:1/2<=|a|;exact P.up XO<|P.Ua hi o J z;grind[P.neg XO<|P.n XO<|P.neg XO<|P.Ua XO (P.n hi o) (P.up XO J)<|YA (neg_le_abs a)<|le_abs_self<|1+a]:P.Ft (i+10)<|a+b)
lemma sub(hi:3<=i)(o:P.Ft i a)(J:P.Ft i b):P.Ft (i+11)<|a-b:=YQ<|P.add XO (P.up XO o)<|P.neg hi J
variable{U:Finset Real}
theorem Wm(h:∀a∈U,P.Ft 0 a)(G:r∈sh U U):P.Ft 46 r:=by obtain⟨⟨x,y⟩,O,rfl⟩:=QJ G;exact P.up XO<|P.add le_rfl (P.up ZS<|h _ (QV O).1)<|P.up ZS<|h _ (QV O).2
theorem Xn(h:∀a∈U,P.Ft 0 a)(O:FE U a b)(Q:r∈sh U (mj U a b)):P.Ft 46 r:=by obtain⟨⟨p,q⟩,hp,rfl⟩:=QJ Q;obtain⟨⟨j,l⟩,J,rfl⟩:=QJ (QV hp).2;let⟨hj,J⟩:=QV J;obtain⟨x,X,y,hy,z,hz,w,hw,rfl,O⟩:=O;have G{u}(hu:u∈U)(i:Nat):=P.up (zl i)<|h u hu;have k:=P.sub le_rfl (G hz 3)<|G hw 3;have v:=P.sub le_rfl (G X 3)<|G hy 3;exact P.add XD QG<|P.sub XD (P.Y (P.up XO<|P.Y (YQ<|P.n (i:=12) XD<|P.o _) k) QG)<|P.Y (by rcases O with rfl|rfl;exact P.up XD v;exact P.add XD v k) QG
end uH
variable{U Z:Finset Real}
theorem Xc(o:10<=B):(bm B 46:Real)^2<=(B:Real)^Dy.fe:=by exact_mod_cast(by unfold bm Dy.fe;rw[<-pow_mul];exact NW XO ZS)
theorem uH.cy(P:uH W s N R T B f g)(hs:0<=r)(Q:r*C=s)(hd:0<D)(m:T^Dy.fe*D<=E)(hf:L<=N*D)(hn:N*D<=T*L)(hr:4*(6^46*R)<=#W)(hw:0<#W)(hv:DL W s g C R T E L)(F:∀a∈U,|a|<=B/\WI W s N R T B (lF f g a))(l:WN U Z B):span r Z*D<=T^Dy.fe*L:=by
 let n:=P.mY;let v:T<=bm T 46:=by simpa[bm]using BW P.mY (XD:0<=46)
 let⟨V,hV,hv',hm⟩:=hv;have q:#(W\V)<=6^46*R:=hv'.t<|NI _ bP;let Y:=(bm T 46)^16;let X:=T*L/E;have J:Y*X<=N:=(by apply YV (bP:0<T*D);calc _=X*(Y*T*D):=JR
  _<=X*E:=XZ<|le_trans (Zj<|(FO n).s▸XZ (YW (XD:6≠0))) m
  _<=T*(N*D):=(Nat.div_mul_le_self (T*L) E).t<|XZ hf
  _=_:=JR);have hp:8*bm T 46*N*(2*1+1)*D<=T^Dy.fe*1*L:=(let ht':0<T:=XO;by rw[FO n];calc _=8*(2*1+1)*bm T 46*(N*D):=JR
  _<=T^2*1*Y*(T*L):=NB (NB (by nlinarith[Nw n 2])<|YW (XD:16≠0)) hn
  _=Y*T^3*1*L:=JR
  _<=_:=by gcongr;decide);rw[mul_one<|T^Dy.fe] at hp;let M:=Xc P.bg;refine(Zj<|xt hs Q (n.t v) (P.bg.t<|P.base 46) P.pos J (by simpa only[(by funext x;simp[lF]:lF f g 0=f)] using P.Xs v le_rfl (e:=0) ZS M) hm hV q hr hw ?_).t hp;let G (a)(h:a∈U):P.Ft 0 a:=P.x _ (F a h).1 (F a h).2;intro x O;let hg:P.Ft 46 x:=by rcases l with rfl|rfl|⟨a,b,m,rfl⟩|⟨B,k,J,hx'⟩;exact P.up XD<|G _ O;exact P.Wm G O;exact P.Xn G m O;let⟨x,hx,y,q,z,l,w,hw,Q,m⟩:=(hx' x O);have o {u}(F:u∈U):=P.up (XD:0<=3)<|G u F;exact P.up (XD:15<=46)<|P.Ra (P.sub le_rfl (o hx)<|o q) (P.sub le_rfl (o l)<|o hw) (Q.t<|mul_le_mul_of_nonneg_right (by exact_mod_cast J.t<|P.base 14)<|abs_nonneg _) m.s
 exact⟨hg.1,hg.2 s le_rfl<|mul_le_mul_of_nonneg_left ((le_self_pow₀ (Yk<|P.lr 46) (XD:2≠0)).t M) P.se.le⟩
end DJ
end Cr
end Nr
end
