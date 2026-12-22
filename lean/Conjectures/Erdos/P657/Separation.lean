import Conjectures.Erdos.P657.Concentration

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
namespace Gk
variable{ι:Type}{S W X Y U:Finset Complex}{x y z u v t o:Complex}{r s p l:Real}{D:Nat->Nat}{C T k j M i B A H:Nat}{G:Complex->Complex->Prop}
open UC (Pf)
structure ab(X:Finset Complex)(G:Complex->Complex->Prop)(D:Nat->Nat)(B M T:Nat):Prop extends Pf X G D B M T where
 f:D 0<=T
 sf:∀i<2*M,D (i+1)<=T*D i
lemma SF(J:0<B)(hi:i+k=j)(h:RE B j*r<=(B:Real)^k):RE B i*r<=1:=by apply le_of_mul_le_mul_left _ (XB:(0:Real)<(B:Real)^k);rw[<-hi,ra,mul_comm<|RE B i,mul_assoc]at h;rwa[mul_one]
namespace ab
variable(h:ab X G D B M T)
include h
lemma n(g:i<=2*M)(O:j<=i+k)(P:j<=2*M):D j<=T^k*D i:=by by_cases c:i<=j;obtain⟨l,rfl⟩:=Nat.exists_eq_add_of_le c;exact(by clear O c;induction l with
 |zero=>simp|succ l J=>rw[<-add_assoc,pow_succ',mul_assoc];exact(h.sf _ XO).t<|XZ<|J XO:D (i+l)<=T^l*D i).t<|Zj<|NW h.Z XO;exact(h.mono j i XO g).t<|NI _<|pow_pos h.Z _
lemma cS(J:j<=2*M)(O:Y⊆X)(g:∀x∈Y,∀y∈Y,RE B j*‖x-y‖<=(B:Real)^k):(D j)^2*#Y<=T^(2*k+2)*#X:=by
 let w:=h.bg;let c:(D<|j-k)^2*#Y<=T^2*#X:=by rcases le_total k j with Z|Z;refine(h.cJ (j-k) XO 1 Y O<|λx P y O=>?_).t<|Zj<|(sq T).s▸XZ XO;rw[qe];exact SF h.bp QG<|g _ P _ O;rw[Nat.sub_eq_zero_of_le Z];exact NB (ZQ h.f) XG
 exact(Zj<|Nw (h.n (i:=j-k) (k:=k) XO XO J) 2).t<|by
  rw[mul_pow,mul_assoc];exact(XZ c).tq JR
lemma tz{A}(J:j<=2*M)(P:x∈X)(n:Y⊆X)(g:∀y∈Y,JP.fR B (y-x)/\lE (RE B j) x y∈A):#Y*D j<=#A*T^12*#X:=by
 let c:=h.n (k:=3) (i:=j-3) XO XO J;by_cases Q:3<=j;apply YV<|h.dp J;calc _=#Y*(D j)^2:=JR
  _<=_:=XZ<|ZQ c
  _=_:=JR
  _<=#A*T^4*D j*#X*T^6:=Zj<|h.toPf.tz XO J P n g
  _=#A*T^10*#X*D j:=JR
  _<=_:=by have:=h.Z;gcongr;decide
 rw[Nat.sub_eq_zero_of_le XO]at c;rcases Y.eN with O|⟨y,O⟩;simp[O];rw[mul_comm #Y];exact NB (c.t<|(XZ h.f).t<|(pow_succ T 3).s.le.trans<|(NW h.Z XO).t<|NI _ (QG)) XG
end ab
structure av(X:Finset Complex)(G:Complex->Complex->Prop)(D:Nat->Nat)(B M T:Nat)(x y:Complex):Prop where
 a:JP.fR B<|y-x
 Go:G x y
 fI:∀j k,j<=k->k<=2*M->Ft X G D B T x y j k
namespace ab
theorem oM(h:ab X G D B M T)(J:x∈X):10^48*#{y∈X|¬av X G D B M T x y}<=#X:=by
 let Z:=fC<|2*M+1;let I:={i∈(Z×ˢ Z)|i.1<=i.2};let F(i:Nat×Nat):={y∈X|JP.fR B (y-x)/\G x y/\¬Ft X G D B T x y i.1 i.2};let Y:={y∈X|JP.fR B (y-x)/\G x y/\¬av X G D B M T x y};let q:#I<=T^2:=YE.t (by rw[Fa,Yc,<-sq];exact ZQ h.TM);let g:T^4*#Y<=#I*#X:=by
  refine Ia F (λi hi=>let a:=i.2;let b:=i.1;let c:=ZB hi;let d:a<=2*M:=(?_);by let e:=RE B b;let A:={i∈(lB X G e)|T^30*D a<#(Au X G e (RE B a) i)*D b};refine iA (Zz h.bg) (h.dp d) (h.dp<|c.t d) (h.tz (c.t d) J YD ?_)<|(uU (A:=A) (rn B b) (show e<=RE B a from pow_le_pow_right₀ (by exact_mod_cast(Zz h.base)) c) QG).t<|XZ<|Zj<|h.LU a d;intro y Q;let⟨Q,V,f,g⟩:=Qk Q;exact⟨V,ZD (Ll J Q f _)<|lt_of_not_ge g⟩) ?_;grind[GV];intro y O;let⟨O,V,f,K⟩:=Qk O;let n:¬∀i k,i<=k->k<=2*M->Ft X G D B T x y i k:=by tauto
  push Not at n;let⟨i,k,hi,L,N⟩:=n;exact⟨(i,k),QG,QG⟩
 have:=(ZT<|Nw h.bg 2).t (by apply YU<|pow_pos h.Z 2;grind[g.t<|Zj q]:T^2*#Y<=#X);have:#{y∈X|¬av X G D B M T x y}<=#Y+#{y∈X|¬JP.fR B (y-x)}+#{y∈X|¬G x y}:=by refine le_trans (w ?_)<|YG.t<|NZ YG _;intro y O;simp only[ZF,Y,FN] at O⊢;tauto
 have:=h.bA x J;have:=h.nB x;omega
end ab
def SJ(X W:Finset Complex)G D B M T y:={x∈W|av X G D B M T x y}
structure QR(X:Finset Complex)(G:Complex->Complex->Prop)(D:Nat->Nat)(B M T i:Nat)(W Y:Finset Complex)(o:Complex):Prop extends ab X G D B M T where
 se:i<=M
 sub:W⊆X
 MF:o∈W
 Fx:#X<=T*(D i)^2*#W tT:∀x∈W,∀y∈W,RE B i*‖x-y‖<=2
 pI:Y⊆X
 uh:#X<=2*#Y RW:∀y∈Y,av X G D B M T o y
 kc:∀y∈Y,10^40*#(W\SJ X W G D B M T y)<=#W
namespace ab
variable(h:ab X G D B M T)
include h
end ab
namespace QR
variable(h:QR X G D B M T i W Y o)
include h
theorem sy(J:v∈Y):#X<=3*#(eg B Y o v):=by let p(y):=e B (v-o)<|y-o;have:=(ZU<|w<|UF (λy=>¬p y) h.pI).t<|h.ag (h.RW v J).a o;have:=h.uh;have:=cA (s:=Y) p;change#X<=3*#(f0 p Y);omega
abbrev choose(J:S⊆Y)(Z:#X<=4*#S)(P:u∈Y)(Q:v∈Y):=(by
 let g(x)(O:x∈Y):10^50*#{y∈S|¬e B (x-o) (y-o)}<=#X:=(XZ<|w<|UF _<|J.t h.pI).t<|h.ag (h.RW x O).a o;let R:=g _ P;have:=g _ Q;have:=h.xp;by_contra! n;have:#S<=#{y∈S|¬e B (u-o) (y-o)}+#{y∈S|¬e B (v-o) (y-o)}:=by refine le_trans (w ?_) YG;intro x O;by_cases c:e B (u-o)<|x-o;exact FR _<|ZD O<|n x O c;exact QG
 omega:∃t∈S,e B (u-o) (t-o)/\_)
abbrev Up:=(have:=h.xp;let⟨v,J⟩:=XE (Zz h.uh:0<#Y);have:=h.sy J;let⟨u,c⟩:=XE (XO:0<#(eg B Y o v));let O:eg B Y o v⊆Y:=YD;let X:=O c;let⟨t,n,P,_⟩:=h.choose O XO X X;let⟨w,hw,Q,R⟩:=h.choose O XO X<|O n;⟨v,J,u,c,t,n,w,hw,P,Q,R⟩:∃v∈Y,∃u∈eg B Y o v,∃t∈eg B Y o v,∃w∈eg B Y o v,e B (u-o) (t-o)/\e B (u-o) (w-o)/\_)
end QR
structure BI(X:Finset Complex)(G:Complex->Complex->Prop)(D:Nat->Nat)(B M T i:Nat)(W Y:Finset Complex)(o u v t:Complex):Prop extends QR X G D B M T i W Y o where
 m:v∈Y
 a:u∈eg B Y o v
 diag:t∈eg B Y o v
 gL:e B (u-o)<|t-o
 EX:∃w∈eg B Y o v,e B (u-o) (w-o)/\e B (t-o) (w-o)
namespace BI
variable(h:BI X G D B M T i W Y o u v t)
include h
theorem center:o∈X:=h.sub h.MF
omit h in
lemma Go (_ctx : BI X G D B M T i W Y o u v t)(O:y∈eg B Y o v):y∈Y:=ZA O
abbrev PO O:=(h.pI<|h.Go O:y∈X)
omit h in
lemma rb (_ctx : BI X G D B M T i W Y o u v t)(O:y∈eg B Y o v):e B (y-o)<|v-o:=let a:=ZB O;by grind[WE,e]
abbrev iE(O:y∈eg B Y o v):=h.dist (h.PO O) h.center
abbrev vr:=h.dist (h.pI h.m) h.center
abbrev Bd(O:y∈eg B Y o v):=Vg (h.iE O) h.vr
abbrev Ge O:=show mo B (JP.coeff o u v y)from dV h.ea (h.Bd O) (h.Bd h.a) (h.rb O)<|h.rb h.a
lemma sV:mo B<|JP.h o u v t:=dV h.ea (Vg (h.iE h.a)<|h.iE h.diag) (h.Bd h.diag) h.gL<|h.rb h.diag
abbrev Nm O:=(by rw[JP.sv,div_eq_mul_inv,abs_mul,(XD:(6:Nat)=3+3),pow_add];exact mul_le_mul (di h.ea (Vg (h.iE h.a)<|h.iE O)<|h.rb O) h.sV.nv.1 bP ZS:|JP.sv o u v t y|<=(B:Real)^6)
omit h in
lemma c (_ctx : BI X G D B M T i W Y o u v t):JP.sv o u v t u=0:=by simp[JP.sv,JP.h,WE,mul_comm]
lemma diagonal:JP.sv o u v t t=1:=div_self h.sV.nz
lemma eX(Z:y∈eg B Y o v):y-o=(JP.coeff o u v y:Complex)*((u-o)+(JP.sv o u v t y:Complex)*((JP.h o u v t:Complex)*(v-o))):=by rw[<-mul_assoc _,<-Complex.ofReal_mul,JP.sv,div_mul_cancel₀ _ h.sV.nz];have:=wN<|h.rb h.a;have:=wN<|h.rb Z;apply kC<;>simp[JP.coeff,JP.h]<;>field_simp<;>
 simp[WE]<;>ring
abbrev Sr(J:y∈eg B Y o v)(Z:z∈eg B Y o v)(g:e B (z-o)<|y-o):=show 1<=(B:Real)^8*|_-JP.sv o u v t z|by let d:=JP.sv o u v t y-JP.sv o u v t z;have O:=one_le_mul_of_one_le_of_one_le (h.rb h.a) g;let W:=v-o;rw[mul_mul_mul_comm,<-abs_mul,(by have:=wN<|h.rb J;have:=wN<|h.rb Z;unfold d JP.sv;rw[sub_mul,div_mul_cancel₀ _ h.sV.nz,div_mul_cancel₀ _ h.sV.nz];grind[JP.h,WE]:WE (u-o) W*WE (z-o) (y-o)=d*JP.h o u v t*WE (y-o) W*WE (z-o) W),abs_mul,abs_mul,abs_mul]at O;exact O.t<|(mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h.sV.1 bP) (h.Bd J) bP bP) (h.Bd Z) bP bP) bP).t<|(le_of_eq (JR:_=(B:Real)^7*|d| *(4*4))).t<|(mul_le_mul_of_nonneg_left (by linarith[h.ea]:(4:Real)*4<=B) bP).tq JR
theorem gv:JP.VW B B i o v (JP.h o u v t)⁻¹<|JP.vc B i o u v t:=⟨h.sV.nv,λ_=>inv_mul_cancel_left₀ h.sV.nz _⟩
end BI
namespace QR
variable(h:QR X G D B M T i W Y o)
include h
variable{l:Complex->Real}
abbrev m(g:JP.VW B B i o y p l)(J:j<=i)P R:=let K:=i+j;show|(2*|p| *(RE B j*|l x-l z|)-RE B K*|‖x-y‖^2-‖z-y‖^2|)|<=8 by
 let a:=RE B j*(2*p*(l x-l z));let b:=RE B K*(‖z-y‖^2-‖x-y‖^2);let O:a-b=RE B K*(‖x-o‖^2-‖z-o‖^2):=by unfold a b;rw[(λx z=>(by rw[mul_assoc,mul_sub,g.Tq,g.Tq];simp[JP.aX,dO,<-ox,Ky];ring:2*p*(l x-l z)=RE B i*((‖z-y‖^2-‖x-y‖^2)+(‖x-o‖^2-‖z-o‖^2)))),ra];ring
 have n:|a-b|<=8:=by rw[O,abs_mul,abs_of_nonneg<|rn ..];exact(have O(y)(Z:y∈W):RE B K*|‖y-o‖^2|<=4:=by rw[abs_of_nonneg<|sq_nonneg _,ra];refine(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Je h.ge J)<|rn ..)<|sq_nonneg _).t ?_;rw[<-sq,<-mul_pow];exact(pow_le_pow_left₀ (mul_nonneg (rn ..)<|norm_nonneg _) (h.tT _ Z _ h.MF) 2).t hN
  (mul_le_mul_of_nonneg_left (abs_sub ..)<|rn ..).t<|by rw[mul_add];exact YA (O x P)<|O z R)
 have c:=(abs_abs_sub_abs_le_abs_sub a b).t n;rw[abs_mul,abs_of_nonneg<|rn ..,abs_mul,abs_mul,abs_of_pos (hN:(0:Real)<2),abs_mul<|RE B K,abs_of_nonneg<|rn ..,abs_sub_comm<|‖z-y‖^2,mul_left_comm]at c;exact c
theorem g(w:JP.VW B B i o y p l)(V:y∈Y)(I:j+4<=i)(hk:k<=j)(b:U⊆SJ X W G D B M T y)(c:0<=s)(hs':s<=RE B j)(q:k=0\/∀x∈U,∀z∈U,RE B k*|l x-l z|<=2):#(i0 (aB s l) U)*D (i+k)<=T^40*D (i+j):=by
 let f (m)(x):=lE (RE B<|i+m) x y;have hw:U⊆W:=b.t YD;have E:i+(j+4)<=2*M:=Zz h.se;let a:=i+(k-4);have K:#(i0 (f<|k-4) U)<=8+1:=by refine Sk.nw ?_<|rn ..;intro x J z O;push_cast;by_cases L:k<=4;rw[Nat.sub_eq_zero_of_le L,add_zero,sq_sub_sq,abs_mul,abs_of_nonneg<|add_nonneg (norm_nonneg _)<|norm_nonneg _,mul_left_comm];exact(mul_le_mul (add_le_add (h.dist (h.sub<|hw J)<|h.pI V)<|h.dist (h.sub<|hw O)<|h.pI V) (show RE B i*|‖x-y‖-‖z-y‖|<=2 by apply le_trans<|mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le ..)<|rn ..;rw[sub_sub_sub_cancel_right];exact h.tT _ (hw J) _<|hw O) (mul_nonneg (rn ..)<|abs_nonneg _) hN).t hN;exact(SF h.bp (XO:a+4=i+k)<|(by let F:=h.ea;linarith only[((Xm<|h.m w (XO:k<=i) (hw J)<|hw O).1),mul_le_mul w.bound.1 (q.rl XO _ J _ O) (mul_nonneg (rn ..)<|abs_nonneg _) bP,F,pow_le_pow_right₀ (XL:(1:Real)<=B) (XD:1<=3),mul_le_mul_of_nonneg_right F (bP:0<=(B:Real)^3)])).t hN
 have N:#(i0 (f<|j+4) U)<=#(i0 (f<|k-4) U)*(T^30*D (i+(j+4))/D a):=by refine Fk _ _ λA d w=>?_;rcases A.eN with R|⟨x,J⟩;simp[R];have c:i0 (f<|j+4) A⊆Au X G (RE B a) (RE B<|i+(j+4)) (f (k-4) x):=Yg.2 λz O=>(w _ J _ O).s▸QK ⟨(z,y),QH ⟨QH ⟨Xa ⟨h.sub<|hw<|d O,h.pI V⟩,(Qk<|b<|d O).2.Go⟩,rfl⟩,rfl⟩;exact(fc c).t<|(JN<|h.dp XO).2<|(ZB<|b<|d J).fI a (i+(j+4)) XO E
 have hf:#(i0 (aB s l) U)<=#(i0 (f<|j+4) U)*(1+1):=by
  refine Sk.u (λx=>‖x-y‖^2) l c λx J z O eq=>?_;rw[qe];exact(mul_le_mul_of_nonneg_right hs'<|abs_nonneg _).t
  <|SF h.bp rfl<|by
    let q:=rn B<|j+4;refine(le_mul_of_one_le_left bP w.bound.2).t ?_;rw[mul_assoc,pow_succ (B:Real) 3];exact mul_le_mul_of_nonneg_left ((show |p| *(RE B (j+4)*|l x-l z|)<=5 by exact YA ((Xm<|h.m w I (hw J)<|hw O).2)<|cQ (rn ..) eq).t<|Yk h.ea) bP
 let e:=T^30*D (i+(j+4))/D a;let r:=D<|i+j;calc
  _<=((8+1)*e*(1+1))*(T^4*D a):=NB (hf.t<|Zj<|N.t<|Zj K)<|h.n (i:=a) (k:=4) (j:=i+k) XO XO XO
  _=18*T^4*(e*D a):=JR
  _<=18*T^4*(T^30*(T^4*r)):=XZ
  <|(Nat.div_mul_le_self ..).t<|XZ<|h.n (i:=i+j) (k:=4) XO XO E
  _=18*T^38*r:=JR
  _<=T*T^38*r:=by gcongr;have:=h.bg;omega
  _=T^39*r:=JR
  _<=_:=Zj<|NW h.Z XD
lemma bL:#W<=T^100*(#W/10^40):=by let c:=h.bg.t (by apply YU<|NX h.Z<|pow_pos (h.dp (Zz h.se:i<=2*M)) 2;exact(le_of_eq (JR:_=T^2*(D i)^2)).t<|(h.mY _<|Zz h.se).t h.Fx:T<=#W);exact le_trans XO<|Zj<|h.bg.t<|YW XD
theorem rJ(J:j<=i):D (i+j)<=JP.Ra D i j*D i/\JP.Ra D i j*D i<=2*D (i+j):=let O:i+j<=2*M:=by have:=h.se;omega
 ⟨(Nat.lt_mul_of_div_lt (ju _)<|h.dp XO).le,by rw[JP.Ra,add_mul,one_mul,two_mul];exact NJ (Nat.div_mul_le_self ..)<|h.mono _ _ XO O⟩
theorem DI(Q:JP.VW B B i o y p l)(c:y∈Y)(J:j+4<=i)(P:k<=j)(R:0<=s)(O:s<=RE B j)(n:T^100<=H):DL W s l (B^k) (#W/10^40) H (D<|i+k)<|D<|i+j:=by refine⟨SJ X W G D B M T y,YD,Zz<|h.kc _ c,?_⟩;intro U w g;exact(JN<|h.dp (Zz h.se:i+k<=2*M)).2<|(h.g Q c J P w R O QA).t<|Zj<|(NW h.Z XO).t n
end QR
namespace BI
variable(h:BI X G D B M T i W Y o u v t)
include h
end BI
namespace ab
abbrev kT(h:ab X G D B M T)[DecidableEq ι]{A:Finset ι}J(w:Y⊆X)(p:Complex->ι)(hp:∀y∈Y,p y∈A)(g:∀y∈Y,∀z∈Y,p y=p z->RE B j*‖y-z‖<=(B:Real)^C):=let Z:=T^(2*C+2)*#X;(by refine(Zj<|cB p hp (k:=Z/(D j)^2)<|λl _=>(JN<|pow_pos (h.dp J) 2).2<|by rw[mul_comm];refine h.cS J QG ?_;aesop).t ?_;rw[mul_assoc];exact XZ<|Nat.div_mul_le_self ..:#Y*(D j)^2<=#A*Z)
end ab
namespace BI
lemma ve(h:BI X G D B M T i W Y o u v t)(b:j+A<=i)(c:100<=A)(hp:|p|<=1):Dy.Cp W (RE B j) (lF (JP.aX B i o u) (JP.vc B i o u v t) p) (JP.vc B i o u v t) ((B:Real)^A)<|(T^A)^12*#W/(JP.Ra D i<|j+A)^2:=by
 intro S d e;have J:(D<|i+(j+A))^2*#S<=T^(2*(4*A)+2)*#X:=by
  refine h.cS (Zz h.se) (d.t h.sub) λx n z q=>?_;have V:(B:Real)^A<=(↑(B^A:Nat):Real)^2:=by exact_mod_cast NS (XD:2≠0)<|B^A
  let⟨L,hr'⟩:=e x n z q;have E:=(let H:=B^A;let K:=L.t V;let w:=hr'.t V;show RE B (i+j)*‖x-z‖<=(H:Real)^3 by
   have I:=h.ea;have L:1<=(B:Real)^3:=one_le_pow₀ XL;let N:=(B:Real)^3*(H:Real)^2;have J:|WE (u-o)<|v-o| *‖(RE B<|i+j:Complex)*(x-z)‖<=8*(4*N):=by apply Rf.ia ((h.iE h.a).t hN)<|h.vr.t hN;rw[xd];linarith only[(let s:=RE B j;let f:=aX B i o u;let g:=vc B i o u v t;let a:=rn ..;(by rw[show f x-f z=lF f g p x-lF f g p z-p*(g x-g z) by unfold lF;ring];refine(mul_le_mul_of_nonneg_left (abs_sub ..) a).t ?_;rw[mul_add,abs_mul,mul_left_comm s |p|,two_mul];exact add_le_add K<|(mul_le_of_le_one_left XB hp).t w:s*|f x-f z|<=2*(↑H^2))),le_mul_of_one_le_left (sq_nonneg (H:Real)) L];rw[xd];linarith only[((le_mul_of_one_le_left (mul_nonneg (rn ..)<|abs_nonneg _) h.sV.2).t<|by unfold JP.vc at w;rw[<-mul_sub,abs_mul,mul_left_comm] at w;rw[mul_assoc];exact mul_le_mul_of_nonneg_left w bP:RE B j*|JP.aX B i o v x-JP.aX B i o v z|<=N),(bP:0<=N)]
   rw[norm_mul,cr,Jq,abs_of_nonneg<|rn ..] at J;refine(le_mul_of_one_le_left (mul_nonneg (rn ..)<|norm_nonneg _)<|h.rb h.a).t ?_;rw[mul_assoc];exact(mul_le_mul_of_nonneg_left J<|sq_nonneg _).t<|by linarith only[(mul_le_mul_of_nonneg_right (by
    nlinarith only[show(B:Real)^6<=H by exact_mod_cast(NW h.bp XO).t<|NW h.bp c,mul_le_mul_of_nonneg_right I (bP:0<=(B:Real)^5),(bP:0<=(B:Real)^5)]:32*(B:Real)^5<=H) (sq_nonneg (H:Real)))]);rw[<-add_assoc,ra,mul_right_comm];exact(mul_le_mul_of_nonneg_right E<|rn ..).tq<|by unfold RE;push_cast;ring
 apply(JN<|by unfold JP.Ra;positivity).2;apply YV<|pow_pos (h.dp (Zz h.se:i<=2*M)) 2;calc _<=4*((D<|i+(j+A))^2*#S):=ZZ<|ZU<|Nw (h.rJ b).2 2
  _<=_:=XZ<|J.t<|XZ h.Fx
  _=4*T^(2*(4*A)+2)*T*#W*(D i)^2:=JR
  _<=_:=Zj<|Zj<|by calc _<=T*T^(2*(4*A)+2)*T:=by gcongr;have:=h.bg;omega
   _=T^(8*A+4):=JR
   _<=T^(A*12):=NW h.Z XO
   _=_:=pow_mul ..
end BI
theorem Wu(h:100<=H):100<=H*Dy.fe:=h.t<|NQ _<|by unfold Dy.fe;omega
namespace BI
variable(h:BI X G D B M T i W Y o u v t)
include h
theorem Wi{l}(w:JP.VW B B i o y p l)(J:y∈Y)(V:j+H*Dy.fe+4<=i)(a:100<=H):DJ.WI W (RE B j) (JP.Ra D i<|j+H*Dy.fe) (#W/10^40) (T^(H*Dy.fe)) (B^H) l:=by intro r b O;let c:r<=RE B (j+H*Dy.fe):=O.tq ?_;refine⟨SJ X W G D B M T y,YD,Zz<|h.kc _ J,?_⟩;apply YV<|h.dp (Zz h.se:i<=2*M);rw[mul_assoc<|T^(H*Dy.fe)];exact(h.g w J V bP (Subset.refl _) ((rn ..).t b) c ZS).t<|NB ((NW h.Z XO).t<|NW h.Z<|Wu a) (h.rJ XO).1;rw[ra,Ny,<-pow_mul];rfl
abbrev RO J c{r}(R:r∈JP.oP B Y o u v t):=(by apply ZK R;intro y O;exact⟨(h.Nm O).t<|by exact_mod_cast NW h.bp XO,h.Wi (⟨h.Ge O,λx=>by unfold lF JP.vc JP.aX;rw[h.eX O];simp[dO];ring⟩) (h.Go O) J c⟩:|r|<=((B^H:Nat):Real)/\DJ.WI W (RE B j) (JP.Ra D i<|j+H*Dy.fe) (#W/10^40) (T^(H*Dy.fe)) (B^H) (lF (JP.aX B i o u) (JP.vc B i o u v t) r))
end BI
def NC(B T C i:Nat)(D:Nat->Nat)U:=0∈U/\1∈U/\(∀r∈U,|r|<=(B:Real)^6)/\(∀j≤ i,D j<=T^100*span (RE B j) U)/\∀j k H K:Nat,100<=H->k+H*C<=K->j+K<=i->T^(H*C)*D i<=D (i+k)->∀V,WN U V (B^H)->span (RE B j) V*D i<=T^(H*C)*D (i+(j+K))
def Dx:Nat:=Dy.fe^2+Dy.fe+100
namespace BI
variable(h:BI X G D B M T i W Y o u v t)
include h
end BI
namespace ab
theorem dZ(h:ab X G D B M T)(hi:i<=M):∃U,NC B T Dx i D U:=by let⟨W,Y,o,hp⟩:=(let⟨W,O,⟨o,c⟩,F,hg⟩:=h.toPf.aH (Subset.refl _) (XE h.xp) (XO:i<=2*M);let p(x y):=av X G D B M T x y;let q:=lU p W;let Y:={y∈X|p o y/\q y};⟨W,Y,o,h,hi,O,c,F,QA,YD,have J:=Ba p (X:=X) (Y:={y∈X|¬q y}) (W:=W) QG YD (λx hx=>h.oM<|O hx)<|λy n=>le_of_not_ge (Qk n).2;have h₁:=uT (A:=X) (p o) q;have g:10^48*#{y∈X|¬p o y}<=#X:=h.oM<|O c;by unfold Y;omega,QG,λy n=>by rw[show W \ SJ X W G D B M T y={x∈W|¬p x y} by ext x;simp[SJ,p];tauto];exact(Qk n).2.2⟩:∃W Y o,QR X G D B M T i W Y o);let⟨v,hv,u,hu,t,Q,w,c,O,I,J⟩:=hp.Up;let P:BI X G D B M T i W Y o u v t:=⟨hp,hv,hu,Q,O,w,c,I,J⟩;exact⟨_,(let a:=P;by
 refine⟨QK ⟨u,a.a,a.c⟩,QK ⟨t,a.diag,a.diagonal⟩,by intro r hr;apply ZK hr;exact λy n=>a.Nm n,λj hj=>let b:=a;let d:j<=2*M:=(by have:=a.se;omega:j<=2*M);by let s:=RE B j;let U:=eg B Y o v;let Z:=JP.oP B Y o u v t;let p (y):=(lE s o y,Bx s<|JP.sv o u v t y,JP.sign<|JP.coeff o u v y);let Q (y)(n:y∈U):p y∈lB X G s×ˢ i0 (Bx s) Z×ˢ (JZ:Finset Bool):=Xa ⟨Ll b.center (b.PO n) (b.RW y<|b.Go n).Go _,Xa ⟨QF _<|QF _ n,UE _⟩⟩;let R:=b.kT (C:=8) d (λ_ m=>b.PO m) p Q (by
  intro y O w c eq;let⟨ha,g⟩:=Prod.mk.inj eq;let⟨g,L⟩:=Prod.mk.inj g;exact let a:=rn ..;by have P:=JP.RY (b.eX O) (b.eX c) L;rw[sub_sub_sub_cancel_right,norm_mul,cr,Jq] at P;refine(mul_le_mul_of_nonneg_left P a).t ?_;rw[mul_add,mul_left_comm s 2,mul_left_comm s |JP.coeff o u v w|,<-mul_assoc s];refine(add_le_add (JP.rA a (b.RW y<|b.Go O).a ha)<|mul_le_mul_of_nonneg_left (mul_le_mul (b.Ge c).1 (mul_le_mul (cQ a g) (mul_le_mul b.sV.1 b.vr bP bP) bP hN) bP bP) hN).t ?_;have hi:=b.ea;have Q:=pow_le_pow_right₀ (XL:(1:Real)<=B) (XD:1<=6);have:=mul_le_mul_of_nonneg_right hi (bP:0<=(B:Real)^6);have h₇:=pow_le_pow_right₀ (XL:(1:Real)<=B) (XD:7<=8);linarith);rw[Fa,Fa,Yv,Fintype.card_bool] at R;let ht:=b.bg;apply YV<|NX (b.dp d) b.xp;calc _<=3*(T*D j*(span s Z*2)*(T^18*#X)):=ZX<|le_trans (((ZT<|b.sy b.m).tq<|mul_assoc ..).t<|ZU R)<|ZU<|NB (ZT<|b.LU j d) le_rfl
  _=(6*T^19)*span s Z*(D j*#X):=JR
  _<=_:=Zj<|Zj<|(Zj XO).t<|(pow_succ' T 19).s.le.trans<|NW b.Z XD,?_⟩;intro j k H K e hk hj F V hv;have J:H*(Dy.fe+1)<=H*Dx:=XZ (by unfold Dx;omega);rw[mul_add,mul_one] at J;have Q:=NW a.Z<|Wu e;have c:j+k+H*Dy.fe+4<=i:=XO;have P:(T^(H*Dy.fe))^Dy.fe<=T^(H*Dx):=by rw[<-pow_mul];exact NW a.Z<|by rw[mul_assoc,<-sq];exact XZ<|by unfold Dx;omega
 let⟨O,g⟩:=a.rJ (XO:j+k+H*Dy.fe<=i);exact((show DJ.uH W (RE B<|j+k) _ (#W/10^40) (T^(H*Dy.fe)) (B^H) _ _ by
 let F:=NW a.Z<|Wu e;let ht:=NS (XD:100≠0) T;let I:=NS (XO:H≠0) B;refine⟨Zz a.base,Zz a.bg,by unfold JP.Ra;positivity,by have:=a.bp;unfold RE;positivity,a.bL.t<|Zj F,λp hp=>by rw[Ny,<-pow_mul];exact a.ve XO (Wu e) hp,a.Wi a.gv a.m c e,(a.RO c e<|QK ⟨u,a.a,a.c⟩).2,(a.RO c e<|QK ⟨t,a.diag,a.diagonal⟩).2,?_⟩;let⟨w,hw,ha,I⟩:=a.EX;let L:=a.RO c e<|QF (JP.sv o u v t) hw;let hl:(B:Real)^8<=((B^H:Nat):Real):=by exact_mod_cast NW a.bp (XO:8<=H)
 let O:=a.Sr hw a.a ha;have f:=a.Sr hw a.diag I;rw[a.c,sub_zero] at O;rw[a.diagonal] at f;exact⟨_,L.1,O.t<|mul_le_mul_of_nonneg_right hl<|abs_nonneg _,f.t<|mul_le_mul_of_nonneg_right hl<|abs_nonneg _,L.2⟩:_).cy (rn B j) (by rw[Ny,ra];rfl:RE B j*(↑(B^k:Nat):Real)=RE B (j+k)) (a.dp (Zz a.se:i<=2*M)) ((Zj P).t F) O (g.t<|Zj<|(Zz a.bg:2<=T).t<|(NS ZS T).t Q) XO (XH<|ZG o a.MF) (a.DI a.gv a.m c XO (rn ..) (Je a.ge XO) Q) (λ_ m=>a.RO c e m) hv).t<|NB P<|a.mono _ _ XO<|Zz a.se)⟩
end ab
end Gk
namespace GF
variable{D:Nat->Nat}{a b d i j k r B C L M Q T:Nat}
open Gk
structure HU(B T C M L:Nat)(D:Nat->Nat):Prop where
 bg:10<=T
 base:100<=B
 c:0<C
 s:100*C<=L
 g:32*L<=M
 pos:0<D 0
 f:D 0<=T
 mono:∀i j,i<=j->j<=M->D i<=D j
 n:∀{i j k},i<=M->j<=i+k->j<=M->D j<=T^k*D i
 eX:∀i,0< i->8*i<=M->D i^4<=T^6*D (8*i)^3
 x:T^(10000*C)<=D L
 Tq:∀i≤M,∃U,NC B T C i D U
def X T C L(D:Nat->Nat)i:=T^(100*C)*D i<=D (i+2*L)
namespace HU
variable(h:HU B T C M L D)
include h
theorem Z:0<T:=Zz h.bg
theorem lp:0<L:=Yz h.s h.c
lemma bp:0<B:=Zz h.base
theorem dp(H:i<=M):0<D i:=h.pos.te<|h.mono 0 i XO H
abbrev m hi(s:j+k+100*C<=i)f:=(by let⟨U,_,_,_,o,u⟩:=h.Tq i hi;calc _<=T^100*(span (RE B j) U*D i):=ZW<|ZU<|o _ XO
 _<=_:=XZ<|u j k 100 _ le_rfl le_rfl XO f U<|Or.inl rfl
 _=_:=by rw[pow_add,mul_assoc]
 _<=_:=Zj<|NW h.Z<|Zz h.c:D i*D j<=T^(200*C)*D (i+(j+(k+100*C))))
lemma nR(o:32*L<=a)(x:a<=M):∃i,4*L<=i/\i<=a/\a<=i+28*L/\X T C L D i:=by induction a,o using Nat.le_induction with
 |base=>let⟨i,hi,s,g⟩:∃i,4*L<=i/\i<=32*L/\X T C L D i:=(by
  by_contra! o;have y:=h.lp;have v(k:Nat)(x:k<=14):D (4*L+2*k*L)<=T^(k*(100*C))*D (4*L):=by induction k with
   |zero=>simp|succ k ih=>have hw:2*k*L<=28*L:=Zj XO;rw[(JR:4*L+2*(k+1)*L=4*L+2*k*L+2*L),aU k<|100*C,add_comm _<|100*C,pow_add,mul_assoc<|T^(100*C)];exact(le_of_not_ge<|o (4*L+2*k*L) XO XO).t<|XZ<|ih XO
  have u:=h.dp (XO:4*L<=M);have s:T^(10000*C)<=D (4*L):=h.x.t<|h.mono _ _ XO XO;have g:T^(10000*C)<=T^(6+1400*C*3):=by apply YV<|pow_pos u 3;exact ZW<|le_trans (ZY (ZT s) (by rw[(JR:32*L=8*(4*L))];exact h.eX _ XO XO:D (4*L)^4<=T^6*D (32*L)^3))<|ZU<|ZQ<|by simpa only[(JR:4*L+2*14*L=32*L),(JR:14*(100*C)=1400*C)]using v 14 le_rfl
  exact(qw (Zz h.bg:1<T)<|Zz h.c).ng g);exact QG
 |succ a o ih=>let⟨i,hi,s,v,g⟩:=ih XO;by_cases hw:a+1<=i+28*L;exact QG;let b:=g;let⟨j,t,u,f⟩:∃j,i<j/\j<=i+2*L/\X T C L D j:=(by
   have g:∃k,T^(100*C)*D i<=D (i+k):=ZG _ b;let k:=DZ g;have W:k<=2*L:=IZ g b;have o:T^(100*C)*D i<=D (i+k):=yi g;have w:=h.c;have v:=h.Z;have J:=h.s;have hp:0<k:=by by_contra! O;rw[(XO:k=0),add_zero] at o;exact(one_mul<|D i).s.le.trans_lt (qf (one_lt_pow₀ (Zz h.bg) XO)<|h.dp XO)|>.not_ge<|o
   refine⟨i+k,XO,XO,?_⟩;unfold X;apply YU<|pow_pos v<|200*C;calc _<=T^(200*C)*(T^(100*C)*(T^(100*C+1)*D i)):=XZ<|XZ<|(h.n (k:=1) XO XO XO).t<|(XZ<|le_of_not_ge<|aF g (XO:k-1<k)).tq JR
    _=D i*T^(400*C+1):=JR
    _<=D i*D L:=XZ<|(NW v XO).t h.x
    _<=_:=h.m XO (XO:L+k+100*C<=i) o
    _<=_:=XZ<|h.mono _ _ XO XO);exact QG
theorem sum(f:a+b<=M)(H:b<=a):D a*D b<=T^(64*L)*D (a+b):=by
 let z:=h.s;let Z:=32*L;by_cases c:Z<=b;let⟨i,e,y,J,u⟩:=h.nR (XO:Z<=a) XO;calc _<=T^(28*L)*D i*(T^Z*D (b-Z)):=NB (h.n XO J XO)<|h.n XO XO XO
  _=T^(60*L)*(D i*D (b-Z)):=JR
  _<=_:=XZ<|(h.m XO XO u).t<|XZ<|h.mono _ _ XO f
  _=_:=by rw[pow_add,mul_assoc]
  _<=_:=Zj<|NW h.Z XO;rw[mul_comm];exact NB ((h.n (k:=b) XO XO XO).t<|(XZ h.f).t<|(pow_succ ..).s.le.trans<|NW h.Z XO)<|h.mono _ _ XO f
theorem Y(hi:i*d<=M):(D d)^i<=T^(64*L*i)*D (i*d):=by induction i with
 |zero=>simpa using(show 1<=D 0 from h.pos)
 |succ i ih=>rw[aU i d]at hi⊢;rcases zo i with rfl|hp;simp;exact NI _<|pow_pos h.Z _;rw[pow_succ,(JR:64*L*(i+1)=64*L*i+64*L),pow_add,mul_assoc];exact(Zj<|ih XO).t<|by rw[mul_assoc];exact XZ<|h.sum hi<|NI _ hp
theorem IE(f:8^k*L<=M):T^(k+10000*C)<=D (8^k*L):=by let u:=h.c;induction k with
 |zero=>exact YM h.x
 |succ k ih=>rw[pow_succ',mul_assoc]at f⊢;let v:=h.lp;apply(NK (XD:3≠0)).1;apply YU<|pow_pos h.Z 6;exact le_trans (le_of_eq<|by rw[pow_add T 6,pow_mul])<|le_trans (NW h.Z XO)<|le_trans (le_of_eq<|pow_mul ..)<|(Nw (ih XO) 4).t<|h.eX _ XB f
lemma de(g:0<d)(f:d<=M):D d<=(T^d)^3:=(h.n XO XO f).t<|(XZ<|h.f.t<|NS g.ne' T).t<|(sq ..).s.le.trans<|NW (pow_pos h.Z _) XD
abbrev U(A:0<a)(v:0<r)c(s:r^(3*r+2)*a<=M):=show∃d,a<=d/\r*d<=M/\T^d<=(D d)^Q/\∀i≤r,D (i*d)<=T^d*(D d)^i by
 by_contra p;have e(k:Nat)(K:k<=3*r+1):∃d,a<=d/\d<=r^k*a/\T^d<=(D d)^Q/\(T^d)^k<=(D d)^r:=by induction k with
  |zero=>exact⟨a,le_rfl,ZS,c,by rw[pow_zero];exact pow_pos (h.dp<|(NI _ bP).t s) _⟩
  |succ k m=>
   let⟨d,f,J,W,o⟩:=m XO;have g:r*d<=r^(k+1)*a:=by rw[pow_succ',mul_assoc];exact XZ J
   have y:¬∀i≤r,D (i*d)<=T^d*(D d)^i:=λu=>p ⟨d,f,g.t<|(Zj<|NW v XO).t s,W,u⟩;push Not at y;let⟨i,H,G⟩:=y;exact⟨i*d,f.t<|NI _<|by by_contra! Z;have:i=0:=XO;rw[this,Mz,pow_zero,mul_one]at G;exact(h.f.t<|(YW (XO:d≠0))).not_gt G,(Zj H).t g,(by
    rw[(by rw[mul_comm i d,pow_mul]:T^(i*d)=_)];exact⟨(Nw W i).t<|by rw[<-pow_mul,mul_comm Q i,pow_mul];exact Nw ((NI _<|pow_pos h.Z d).t G.le) Q,ZX<|ZY (NB (NW (pow_pos h.Z d) H)<|Nw o i)<|ZQ G.le⟩)⟩
 let⟨d,f,J,_,x⟩:=e (3*r+1) le_rfl;have z:=x.t<|Nw (h.de (A.te f)<|J.t<|(Zj<|NW v (XO:3*r+1<=3*r+2)).t s) r;rw[<-pow_mul (T^d) 3] at z;exact(pow_lt_pow_right₀ (one_lt_pow₀ (Zz h.bg:1<T) XO)<|ju _).ng z
end HU
end GF
namespace yR
variable{X Y Z:Finset Real}{a b h r s t x:Real}{H N T i j k m:Nat}
structure la(X:Finset Real)(H T N m:Nat)(accept:Real->Real->Prop):Prop where
 cS:10<=T
 ma:N<=T
 bg:10<=H
 pos:0<N
 norm:∀x∈X,|x|<=H
 Wi:∀j≤ m,N^j<=T*span ((H:Real)^j) X
 pair:∀j≤ m,span ((H:Real)^j) (sh X X)<=T^4*N^j
 f:∀a b,accept a b->span ((H:Real)^m) (sh X<|mj X a b)<=T^4*N^m
section
variable{F:Real->Real->Prop}
lemma la.hp(h:la X H T N m F):0<H:=Zz h.bg
lemma la.ea(h:la X H T N m F):(10:Real)<=H:=Qh h.bg
lemma la.lC(h:la X H T N m F)(D:i<=j)(g:j<=m)(W:span (H^j) (sh X Y)<=T^4*N^j)(P:∀a∈Y,∀b∈Y,(H:Real)^i*|a-b|<=(H:Real)^4):span ((H:Real)^j) Y<=T^12*N^(j-i):=by
 have l:=h.cS;have o:=h.hp;have O:∃t:Real,0<=t/\t<=(H:Real)^j/\N^i<=T^5*span t X/\∀a∈Y,∀b∈Y,t*|a-b|<=(↑(1:Nat):Real):=by by_cases c:4<=i;refine⟨(H:Real)^(i-4),bP,pow_le_pow_right₀ (Yk h.ea) XO,?_,?_⟩;exact le_trans (le_of_eq<|by rw[<-pow_add,Nat.add_sub_of_le c])<|ZW<|NB (ZQ h.ma)<|h.Wi _ XO;intro a O b w;apply le_of_mul_le_mul_left _ (bP:(0:Real)<(H:Real)^4);rw[<-mul_assoc,<-pow_add,Nat.add_sub_of_le c,qe,mul_one];exact(P a O b w);exact⟨0,le_rfl,bP,(ZQ h.ma).t<|(NW XO XO).t<|NQ _<|XH<|(by by_contra! G;have:=h.Wi 0 XO;simp[span,G]at this:X.Nonempty).image _,ZS⟩
 let⟨t,o,J,f,c⟩:=O;apply YU<|pow_pos h.pos i;calc _<=T^5*(T^4*N^j*T^3):=le_trans (le_trans (Zj f)<|le_of_eq<|mul_assoc ..)<|XZ<|(TX o J c).t<|NB W<|(XO:(1+2)*2<=T).t<|YW XD
  _=_:=by
   conv_lhs=>rw[(by rw[<-pow_add,Nat.add_sub_of_le D]:N^j=N^i*N^(j-i))]
   ring
lemma la.uT(h:la X H T N m F)(O:|a|<=4*(H:Real))(o:1<=(H:Real)^k*|a|):∃i≤k,1<=(H:Real)^i*|a|/\(H:Real)^i*|a|<=(H:Real)^2:=by induction k with
 |zero=>exact⟨0,le_rfl,o,by rw[pow_zero,one_mul];nlinarith[h.ea]⟩
 |succ k c=>by_cases W:1<=(H:Real)^k*|a|;grind[c W];exact⟨_,le_rfl,o,by rw[pow_succ',mul_assoc];nlinarith[h.ea]⟩
theorem la.n(h:la X H T N m F)(O:F a b)(D:i<=m)(A:(H:Real)^i*|a|<=(H:Real)^2)(C:|b|<=2*|a|)(J:Z⊆X):span ((H:Real)^m) (mj Z a b)<=T^12*N^(m-i):=by
 let l(x y:Real)(S:x∈Z)(W:y∈Z):(H:Real)^i*|a*x-b*y|<=3*(H:Real)^3:=le_trans (mul_le_mul_of_nonneg_left (abs_sub ..) bP)<|by rw[abs_mul,abs_mul,mul_add,<-mul_assoc,<-mul_assoc];exact(add_le_add (mul_le_mul A (h.norm x<|J S) bP bP)<|mul_le_mul (by linarith only[mul_le_mul_of_nonneg_left C (bP:(0:Real)<=H^i),A]:_<=2*(H:Real)^2) (h.norm y<|J W) bP bP).tq JR
 refine h.lC D le_rfl ((w<|ja _<|ja _<|fb (Subset.refl _)<|ja _ XG).t<|h.f _ _ O) λx S y W=>?_;obtain⟨⟨u,v⟩,U,rfl⟩:=QJ S;obtain⟨⟨z,g⟩,c,rfl⟩:=QJ W;refine(mul_le_mul_of_nonneg_left (abs_sub ..) bP).t ?_;rw[mul_add];let B:=QV c;exact(add_le_add (l _ _ (ZE U)<|ZH U)<|l _ _ B.1 B.2).t<|YA (mul_le_mul_of_nonneg_left h.ea (bP:(0:Real)<=H^3))<|pow_nonneg (NH H:(0:Real)<=H) 3
end
theorem la.V(h:la X H T N m<|FE X)(hm:k+k<=m)(hk:T^30<=N^k)(hp:Px X H k r)(L:|r|<=2)(M:s=0\/s=1):∃t,Px X H k t/\(H:Real)^(m-(k+k))*|(r+s)/2-t|<=1:=by
 let⟨x,hx,y,hy,z,o,w,hw,hl,O⟩:=hp;let a:=2*(z-w);let d:=(r+s)/2;let U:|d|<=2:=QG;have hb:1<=(H:Real)^k*|a|:=by unfold a;rw[abs_mul,abs_of_pos (hN:(0:Real)<2)];linarith
 let⟨i,hi,hu,I⟩:=h.uT (by grind[h.norm z o,h.norm w hw,abs_sub z w]) hb;let hf:FE X a<|a*d:=⟨x,hx,y,hy,z,o,w,hw,rfl,QG⟩;let b:=a*d;let c:=hu;let ha':=I;let l:|b|<=2*|a|:=(by rw[abs_mul,mul_comm];exact mul_le_mul_of_nonneg_right U<|abs_nonneg _);let⟨p,hp,q,hq,u,S,v,W,G,A⟩:∃x∈X,∃y∈X,∃z∈X,∃w∈X,1<=(H:Real)^k*|z-w|/\(H:Real)^m*|a*(x-y)-b*(z-w)|<=1:=(by
  let j:=m-i;have hj:i+j=m:=by unfold j;omega
  let⟨Z,O,he,hc⟩:=ee X<|Bx<|(H:Real)^j;let f(z:Real×Real):=a*z.1-b*z.2;let g(z:Real×Real):=Bx ((H:Real)^m)<|f z;by_contra! hno;have A (S)(M:S⊆Z×ˢ Z)(hg:∀x∈S,∀y∈S,g x=g y):#S<=T^12*N^(j-k)*2:=by
   have hw (x)(o:x∈S):=QV<|M o;have U (x)(o:x∈S)(y)(G:y∈S):(H:Real)^m*|f x-f y|<=1:=cQ bP<|hg _ o _ G;have I:#(i0 UP S)<=T^12*N^(j-k):=by
    have G:i0 UP S⊆X:=Yg.2 λ_ m=>O (hw _ m).2;have hm':=h.pair j XO;rw[<-Fj<|he.mono<|Yg.2 λ_ m=>(hw _ m).2];refine h.lC (XO:k<=j) XO
     ((fc<|ja _<|ja _<|fb (Subset.refl _) G).t hm') ?_;intro u mu v mv;apply ZK mu;intro x o;apply ZK mv;intro y G;have W:=U x o y G;rw[show f x-f y=a*(x.1-y.1)-b*(x.2-y.2) by unfold f;ring] at W;have:=hno x.1 (O (hw _ o).1) y.1 (O (hw _ G).1) x.2 (O (hw _ o).2) y.2<|O (hw _ G).2;exact(lt_of_not_ge<|λe=>(this e).ng W).le.trans<|one_le_pow₀<|Yk h.ea
   refine le_trans (cB UP (λ_ o=>QF _ o) ?_:#S<=#(i0 UP S)*2)<|Zj I;intro z _;rw[<-Fj<|λx o y G e=>Ix (he (hw x<|ZA o).1 (hw y<|ZA G).1 e)
    <|(ZB o).t (ZB G).s];refine Sk.nw (f:=QP) (K:=1) ?_ bP;intro x o y G;have W:=U x (ZA o) y<|ZA G;rw[show f x-f y=a*(x.1-y.1) by dsimp only[f];rw[ZB o,ZB G];ring,abs_mul,<-hj,pow_add,mul_mul_mul_comm] at W;rw[qe];exact(le_mul_of_one_le_left bP c).t W
  have L:#Z*#Z<=T^12*N^j*(T^12*N^(j-k)*2):=by
   rw[<-Fa];exact le_trans (cB g (λz O=>QF g O) λ_ _=>A _ YD λ_ o _ G=>(Qk o).2.t (Qk G).2.s)
   <|Zj<|by simpa only[span,mj,JG,OQ,g,f] using h.n hf (hi.t (XO:k<=m)) ha' l O
  have hw:N^j<=T*#Z:=hc.s ▸ h.Wi j XO;have:=h.cS;apply(show T^30>T^26*2 from by
   rw[(XD:(30:Nat)=26+4),pow_add];exact KJ ((XD:2<10).te
   <|h.cS.t<|YW XD) bP).ng;apply YV (have:=h.pos;bP:0<N^j*N^(j-k));calc
   _<=_:=Zj hk
   _=N^j*N^j:=by rw[mul_left_comm,(by rw[<-pow_add,Nat.add_sub_of_le XO]:N^k*N^(j-k)=N^j)]
   _<=(T*#Z)*(T*#Z):=NB hw hw
   _=T^2*(#Z*#Z):=JR
   _<=_:=(XZ L).tq JR);let o:u-v≠0:=λe=>by rw[e,abs_zero,MZ] at G;norm_num at G
 let J:=u-v;let t:=(p-q)/J;refine⟨t,⟨p,hp,q,hq,u,S,v,W,G,(div_mul_cancel₀ _ o).s⟩,?_⟩;rw[(show a*(p-q)-a*d*J=a*J*(t-d) by rw[show p-q=t*J from(div_mul_cancel₀ _ o).s];ring),abs_mul,abs_mul,abs_sub_comm t d] at A;exact le_trans (le_mul_of_one_le_left bP<|one_le_mul_of_one_le_of_one_le hb G)<|le_trans (le_of_eq<|by change _=(H:Real)^m*(|a| *|u-v| *|d-t|);rw[show(H:Real)^m=(H:Real)^k*H^k*H^(m-(k+k)) by rw[<-pow_add,<-pow_add,Nat.add_sub_of_le hm]];ring) A
abbrev la.d(h:la X H T N m<|FE X)(w:k+k<=m)u F U:=show∃V:Finset Real,(∀r∈V,Px X H k r/\|r|<=2)/\H^(m-(k+k))<=span ((H:Real)^m) V*8 by
 let L:=H^(m-(k+k));have C:0<L:=pow_pos h.hp _;have o:(1:Real)<=H:=Yk h.ea;have v:Px X H k 0:=⟨0,F,0,F,1,U,0,F,by simpa using one_le_pow₀ (n:=k) o,ZS⟩;have A(i:Nat)(B:i∈fC L):∃r,(Px X H k r/\|r|<=2)/\|(i:Real)-L*r|<=3:=let⟨r,E,W,P⟩:=(by
  let t:=(H:Real)^(m-(k+k));have c:0<=t:=by unfold t;positivity
  by_contra! W;have p(j:Nat):∃y∈XI (0:Real) 1,∀r,Px X H k r->|r|<=2->3+j<t*|y-r|:=by induction j with
   |zero=>exact⟨↑i/↑L,⟨bP,(div_le_one bP).2<|by exact_mod_cast(XM B).le⟩,by simpa only[Qz,add_zero]using W⟩
   |succ j ih=>
    let⟨y,o,l⟩:=ih;obtain⟨s,q,G⟩:∃s:Real,(s=0\/s=1)/\2*y-s∈XI (0:Real) 1:=by rcases o with⟨o,hy'⟩;rcases le_total (2*y) 1 with e|e;exact⟨0,Or.inl rfl,by constructor<;>linarith⟩;exact⟨1,Or.inr rfl,by constructor<;>linarith⟩
    refine⟨_,G,?_⟩;intro r E hr';obtain⟨z,J,C⟩:=h.V w u E hr' q;have O:3+j<t*|y-z|:=by rcases le_or_gt |z| 2 with e|e;exact l _ J e;refine lt_of_lt_of_le (l _ v hN)<|mul_le_mul_of_nonneg_left ?_ c;rw[sub_zero,abs_of_nonneg o.1];rcases lt_abs.1 e with e|e;linarith[o.2,neg_le_abs<|y-z];linarith[o.2,le_abs_self<|y-z]
    change t*|(r+s)/2-z|<=1 at C;rw[KY];let K:=(r+s)/2-z;linarith only[mul_le_mul_of_nonneg_left (by have G:=abs_add_le ((2*y-s-r)/2) K;rwa[(JR:(2*y-s-r)/2+K=y-z),abs_div,abs_of_pos (hN:(0:Real)<2)] at G:|y-z|<=|2*y-s-r|/2+|K|) c,C,O,NH j (α:=Real)]
  obtain⟨j,P⟩:=exists_nat_gt t;obtain⟨y,o,l⟩:=p j;have G:=l _ v hN;rw[sub_zero,abs_of_nonneg o.1] at G;linarith[mul_le_of_le_one_right c o.2]:∃r,Px X H k r/\|r|<=2/\(H:Real)^(m-(k+k))*|(↑i/↑L)-r|<=3);⟨r,⟨E,W⟩,by rw[(by field_simp:(i:Real)-L*r=(L:Real)*(i/L-r)),abs_mul,abs_of_pos (bP:(0:Real)<L)];simpa only[L,Ny] using P⟩;choose! f g using A;refine⟨i0 f<|fC L,Kg.2<|λi B=>(g i B).1,?_⟩;unfold span;rw[JG];change L<=_
 conv_lhs=>rw[<-Yc L]
 exact cB (Bx ((H:Real)^m)∘f) (λ_ G=>QF _ G) λz _=>Wr.sR (M:=7) λx G y D=>let⟨G,O⟩:=Qk G;let⟨D,S⟩:=Qk D;have A:(x:Real)<=y+7:=YY ((Xm (g x G).2).2) ((Xm (g y D).2).1)<|(mul_le_mul_of_nonneg_left (le_abs_self _) (NH L:(0:Real)<=L)).t<|(mul_le_mul_of_nonneg_right (by unfold L;push_cast;exact pow_le_pow_right₀ o<|EY ..)<|abs_nonneg _).t<|cQ (x:=f x) (y:=f y) (bP:(0:Real)<=H^m)<|O.t S.s
 by exact_mod_cast A
end yR
namespace GF
variable{U V:Finset Real}{D:Nat->Nat}{d i j k m q r w B C H K L M Q T:Nat}
open Gk
structure QS(B T C M L:Nat)(D:Nat->Nat)(m d Q:Nat):Prop extends HU B T C M L D where
 mY:2<=m
 dP:64*L*(4*m)+100*C+100<=d
 EX:(100*C+64*L)*Q<=d
 TM:4*m*d<=M
 AJ:0<Q
 gr:T^d<=(D d)^Q
 Ur:∀i≤4*m,D (i*d)<=T^d*(D d)^i
namespace QS
variable(h:QS B T C M L D m d Q)
include h
theorem dj:0<d:=Zz h.dP
theorem o(c:i<=4*m):i*d<=M:=(Zj c).t h.TM
theorem np:0<D d:=by simpa using h.dp<|h.o (have:=h.mY;XO:1<=4*m)
theorem Vt:10<=T^d:=h.bg.t<|YW h.dj.ne'
theorem Vh(c:i<=4*m):64*L*i+100<=d:=Yz (NU (64*L) c) h.dP
lemma lower(c:i<=4*m):(D d)^i<=T^d*D (i*d):=(h.Y<|h.o c).t<|Zj<|NW h.Z<|Zz<|h.Vh c
theorem Wi(f:NC B T C (2*m*d) D U)(c:i<=m):(D d)^i<=(T^d)^3*span (((B^d:Nat):Real)^i) U:=by rw[Ny,<-pow_mul (B:Real),mul_comm d i];refine(h.Y<|h.o XO).t<|(XZ<|f.2.2.2.1 (i*d)<|Zj XO).t ?_;rw[<-mul_assoc,<-pow_add,<-pow_mul];exact Zj<|NW h.Z<|Zz<|h.Vh (XO:i<=4*m)
abbrev dn:=h.de h.dj<|by simpa using h.o (have:=h.mY;XO:1<=4*m)
abbrev cy(x:NC B T C (2*m*d) D U)(c:i<=m)s v u(g:T^(H*C)*T^(64*L)<=D (i*d))y:=let Q:=D<|2*m*d;(by let f:=x.2.2.2.2 (j*d) (i*d) H (K*d) v u (by rw[<-add_mul];exact Zj s) (let a:=T^(H*C);by have f:=h.o (XO:2*m+i<=4*m);rw[add_mul]at f;apply YU<|pow_pos h.Z<|64*L;exact(JR:T^(64*L)*(a*Q)=Q*(a*T^(64*L))).le.trans<|(XZ g).t<|h.sum f<|nA d XO) V y;rw[<-add_mul,<-add_mul]at f;rw[Ny,<-pow_mul (B:Real),mul_comm d j];apply YU<|pow_pos h.np<|2*m;calc _<=_:=Zj<|h.lower XO
 _=T^d*(span (RE B<|j*d) V*Q):=by unfold RE;ring
 _<=_:=ZY (ZU<|f.t<|ZU<|h.Ur _ XO)<|ZU<|ZT<|ZU<|ZQ h.dn:span (((B^d:Nat):Real)^j) V<=(T^d)^2*T^(H*C)*((T^d)^3)^K*(D d)^j)
abbrev oW f(u:j<=m)(v:WN U V<|B^100):=let Z:=(D d)^j;let Q:=T^d;(by let s:=h.mY;let g:=h.dP;refine(h.cy f (XO:1<=m) (XO:j+2<=2*m) le_rfl XO (by rw[one_mul,<-pow_add];apply(NK h.AJ.ne').1;rw[<-pow_mul];exact(NW h.Z h.EX).t h.gr) v).t ?_;let o:=NW h.Z (XO:100*C<=d);calc _<=Q^2*T^d*(Q^3)^2*Z:=XG
 _=Q^9*Z:=JR
 _<=_:=by rw[<-pow_mul Q 3];exact Zj<|NW (pow_pos h.Z _) ZS:_<=(Q^3)^4*Z)
theorem SA(f:NC B T C (2*m*d) D U):yR.la U (B^d) ((T^d)^3) (D d) m<|FE U:=by let s (x)(u:x∈U):|x|<=((B^d:Nat):Real):=(f.2.2.1 x u).t (by exact_mod_cast NW h.bp (Zz h.dP:6<=d));exact⟨h.Vt.t<|YW ZS,h.dn,(Yz h.base<|((YW h.dj.ne':B<=B^d))),h.np,s,λ_ o=>h.Wi f o,λi hi=>h.oW f hi<|Or.inr<|Or.inl rfl,λa b g=>h.oW f le_rfl<|Or.inr QG⟩
theorem Fx(o:k=Q*90)(u:q=Q*(k*C+2))(v:r=k*C+3*(q+k*C)+4)(s:k+k<=m)(z:q+k*C<=m):(B^d)^(m-(k+k))<=(T^d)^r*D (m*d):=by let⟨U,V,x,y,S⟩:∃U V,NC B T C (2*m*d) D U/\WN U V (B^(d*k))/\(B^d)^(m-(k+k))<=span (((B^d:Nat):Real)^m) V*8:=(let⟨U,t⟩:=h.Tq _<|h.o (XO:2*m<=4*m);let⟨V,v,f⟩:=(h.SA t).d s (by rw[o,pow_mul<|D d,<-pow_mul];exact ZQ h.gr) t.1 t.2.1;⟨U,V,t,Or.inr<|Or.inr<|Or.inr ⟨B^d,k,(pow_mul B d k).s.le,QG⟩,f⟩);have f:=h.cy x (XO:q<=m) (XO:m+(q+k*C)<=2*m) ((Zz h.dP:100<=d).t<|NQ _<|Zz h.AJ) (le_of_eq JR) (by apply YU<|pow_pos h.Z d;exact ZY ((XZ<|XZ<|NW h.Z<|by have:=h.Vh (Zz h.mY:1<=4*m);omega:_<=T^d*(T^(d*k*C)*T^d)))<|(le_trans (by rw[u,pow_mul<|D d];exact ZQ h.gr)<|h.lower XO:(T^d)^(k*C+2)<=_)) y;exact S.t<|(NB (f.t<|XZ<|h.lower XO) (have:=h.Vt;XO:8<=T^d)).tq<|v.s▸JR
end QS
section
variable{s:Nat}
namespace QS
variable(h:QS B T C M L D m d Q)
include h
end QS
end
theorem Ue(hp:0<w)(n:0<L)(C:Nat):∃M≥32*L,∀{B T:Nat}{D:Nat->Nat},HU B T C M L D->T<=B^w->B<=T^8/\IT.DD B (T^100) M D:=by
 let⟨Q,o⟩:∃Q,Q=8^(64*L)*L:=exists_eq;let⟨k,y⟩:∃k,k=Q*90:=exists_eq;let⟨q,S⟩:∃q,q=Q*(k*C+2):=exists_eq;let⟨r,W⟩:∃r,r=k*C+3*(q+k*C)+4:=exists_eq;let⟨s,J⟩:∃s,s=k+k+w*r:=exists_eq;let⟨m,z⟩:∃m,m=(2*s+w)*600:=exists_eq;let⟨i,hi⟩:∃i,i=64*L*(4*m)+100*C+100+(100*C+64*L)*Q:=exists_eq;let a:=i*Q;let K:=(4*m)^(3*(4*m)+2)*a;let M:=K+32*L;let O:2<=m:=XO;let f:0<Q:=o.s▸bP;let g:0< i:=XO;let p:i<=a:=NQ _ f;let v:K<=M:=VN ..;refine⟨M,qa ..,?_⟩;intro B T D h e;have x:a<=M:=(NI _ bP).t v;obtain⟨d,E,l,N,hw⟩:=h.U (XO:0<a) bP (let b:=g;let c:=o;by
  have o:=h.Z;have g:=h.IE<|c▸(NI _ b).t x;rw[<-c]at g;rw[pow_mul];exact Nw (by apply YU<|pow_pos o<|64*L*i;exact(JR:T^(64*L*i)*T^i=(T^(64*L+1))^i).le.trans<|(Nw ((NW o<|Zz h.c).t g) i).t<|h.Y x) _) v;let u:QS B T C M L D m d Q:=⟨h,O,XO,XO,l,f,N,hw⟩;exact let b:=u;by
  have hw:r<=w*r:=NI _ hp;have o:=b.Fx y S W XO XO;have f:T^d<=(B^d)^w:=(Nw e d).tq JR;have g:T^100<=(B^d)^w:=(NW b.Z<|Zz b.dP).t f;have N:=b.bp;have u:(B^d)^m<=(B^d)^s*D (m*d):=le_trans (le_of_eq<|by rw[<-pow_add,Nat.add_sub_of_le XO])<|le_trans (XZ<|o.t<|Zj<|ZQ f)<|le_of_eq<|by rw[J];ring
  refine⟨(have u:=b.mY;(NK b.dj.ne').1<|(NK (XO:0< m-(k+k)).ne').1<|le_trans o<|ZW<|ZY (XZ<|b.de (NX XO b.dj)<|b.o XO)<|(NW (pow_pos b.Z _) XO:(T^d)^(r+3*m)<=(T^d)^(8*(m-(k+k))))),m*d,b.o XO,(B^d)^(2*s+w),g.t<|NW (pow_pos N _) XO,?_,?_⟩;rw[<-pow_mul<|B^d,<-z,<-pow_mul,mul_comm d m];rw[(JR:B^(m*d)=(B^d)^m)];exact(NB (Nw u 2) g).tq JR
end GF
namespace DF
variable{P X Y:Finset Complex}{F:Finset Real}{D:Nat->Nat}{n T k J L R M B:Nat}{G:Complex->Complex->Prop}
namespace DH
variable(h:UC.UR X P F G D n B M T)
include h
theorem i(z:1000<=B)(j:T^10<=D 1)(hi:8^k<=2*M):T^(k+10)<=D (8^k):=by let O:=h.Z;induction k with
 |zero=>simpa|succ k ih=>rw[pow_succ' 8 k]at hi⊢;let g:=ih XO;let w:=(by
  exact lb.eX h.xp h.UN (Zz h.bg) z bP (λx W=>(Zj XO).t<|h.bA x W) (λY V j=>h.cJ (8^k) XO 2 Y V<|j) (h.LU _ hi)<|h.dp hi);apply(NK (XD:3≠0)).1;apply YU<|pow_pos O 6;exact le_trans (le_of_eq<|by rw[pow_add T 6,pow_mul])<|le_trans (NW O XO)<|le_trans (le_of_eq<|pow_mul ..)<|(Nw g 4).t w
theorem Xe(p:88<=2*M)(q:2*J+24*k+24<=2*M)(f:T<=R)(H:D 0<=T)(a:T^47*D 64^16<=R)(b:D 88<=R)(O:D (2*M)<=R^(2^k))(r:(R^(2^k))^1000<=n):Gk.ab X G D B J<|R^4:=by have e:=f.t<|NS (XD:4≠0) R;have:=h.TM;have W:=h.bg;have s:=h.Z.te f;let Z:=R^(2^k);have u:T<=Z:=f.t<|YW bP;have C:=NS (bP:2^k≠0) R;refine⟨⟨W.t e,(XO:2*J+1<=T).t e,h.base,h.UN,h.Lu,h.pos,λ_ _ l o=>h.mono _ _ l XO,?_,?_,?_,h.bA,?_⟩,H.t e,?_⟩;intro j d;have g:=(h.mono j (2*M) XO le_rfl).t O;apply YU h.Z;exact ZY ((XG:_<=Z*((Z^4)^2*Z^2)))<|(pow_le_pow_right₀ (show 1<=R^(2^k) from pow_pos s _) (XD:11<=1000)).t<|r.t h.yp;exact λj d=>(h.tc j XO).t<|Zj e;exact λj d c Y y g=>(h.cJ j XO c Y y g).t<|Zj<|Zj e;exact λj d=>(h.LU j XO).t<|Zj e;exact λi w=>let m:=XO;let t:=p;let x:=O;by by_cases z:64<=i;by_contra! O;exact(qw (one_lt_pow₀ XO bP) (XD:1<4)).ng<|(NQ _<|h.dp (XO:i+24*k<=2*M)).t<|((h.c a z (O.le.trans<|h.mono _ (i+24) XO XO) XO).t<|(h.mono _ _ XO le_rfl).t x).tq JR;exact(h.mono (i+1) 88 XO XO).t<|b.t<|(YW XD).t<|NQ _<|h.dp (XO:i<=2*M)
end DH
theorem LV J:∃M k z:Nat,88<=2*M/\2*J+24*k+24<=2*M/\4*M<=2^z/\10000*Qu z<=2^k:=by let k:=16*((J+20)+1)+16;refine⟨(J+24*k+100),k,(J+20),XO,XO,by grind[Yw],?_⟩;unfold k Qu gG;rw[pow_add _ _ 16];omega
namespace KC
variable(h:KC P X Y F n L B)
include h
end KC
end DF
end Cr
namespace Dv
end Dv
end Nr
end
