import Conjectures.Erdos.P657.Counts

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
namespace Sl
variable{α:Type*}{A B S T U:Finset α}{C:Finset<|Finset α}
abbrev BQ:=ZMod 2
lemma tW(x:BQ):x+x=0:=by rw[<-two_mul,(XD:(2:BQ)=0),Mz]
def bit(p:Prop):BQ:=if p then 1 else 0
abbrev bC{p q}(h:p↔q):=congrArg bit<|propext h
def Bc(C:Finset<|Finset α):=∀a∈C,∀b∈C,a≠b->Disjoint a b
def base(C:Finset<|Finset α):=b0 C id
@[simp] lemma mm{x}:x∈base C↔∃a∈C,x∈a:=DU
@[simp] lemma bI:base (nI A C)=A∪base C:=by ext x;simp
lemma Bc.r(h:Bc<|nI A C)(c:A∉C):Disjoint A<|base C:=XU λx X a=>let⟨b,d,H⟩:=mm.1 a;XT (h A ZS b QG QG) X H
def tR(C:Finset<|Finset α):=(base C).powerset.filter λT=>∀a∈C,#(a∩T)=1
@[simp] lemma mT:T∈tR C↔T⊆base C/\∀a∈C,#(a∩T)=1:=by simp[tR,FN,Zw]
lemma TC(h:Bc C)(g:T∈tR C):#T=#C:=by calc#T=_:=congrArg _ (by ext x;simp;exact⟨ZS,λX=>let⟨a,H,y⟩:=mm.1<|(mT.1 g).1 X;QG⟩:_=_).s
 _=_:=BU<|λa H b d n=>(h a H b d n).mono jb jb
 _=_:=nN rfl (mT.1 g).2
 _=_:=ZS
abbrev Ti h(c:T∈tR C){x}(X:x∈A):=(by let b:=mT.1 c;refine mT.2 ⟨bI.s▸QG,?_⟩;intro a H;rcases Ym.1 H with rfl|H;rw[show a∩nI x T={x}by ext y;simp;exact⟨λ⟨Y,e⟩=>e.rr<|λk=>XT h Y<|b.1 k,λrfl=>QG⟩,FJ];rw[show a∩nI x T=a∩T by ext y;simp only[jF,Ym];exact and_congr_right λY=>or_iff_right<|λrfl=>XT h X<|mm.2 QG,b.2 _ H]:nI x T∈tR (nI A C))
abbrev Tv h(f:Finset α->BQ):=show∑S∈tR<|nI A C,f S=∑T∈tR C,∑x∈A,f (nI x T)by symm;rw[<-Jo];apply sum_bij _;exact λp P=>Ti h (ZE P)<|ZH P;rintro⟨T,x⟩P⟨U,y⟩q e;let⟨t,X⟩:=QV P;change nI x T=nI y U at e;let g:=λk=>XT h X<|(mT.1<|ZE q).1 k;have:=(Ym.1<|e▸Yr x T).rr g;subst y;let b:=congrArg (λw:Finset α=>e0 w x) e;rw[erase_insert<|λk=>XT h X<|(mT.1 t).1 k,erase_insert g]at b;exact Ix b rfl;exact λS s=>let⟨sub,d⟩:=mT.1 s;let⟨x,X⟩:=card_eq_one.1<|d _<|Yr ..;have H:=jF.1 (by rw[X];simp);⟨(e0 S x,x),ZL (mT.2 ⟨by intro y Y;rw[bI]at sub;exact(ZF.1<|sub<|fJ Y).rl λK=>(Ys.1 Y).1<|jg.1 (QG),λa c=>have:=λk=>XT h H.1<|mm.2 ⟨a,c,k⟩;by rw[(by ext y;exact QG:a∩e0 S x=a∩S),d _<|Yt c]⟩) H.1,xF H.2⟩;exact λ_ _=>rfl
def Bf(U P:Finset α)(t:α->Real)x:={y∈U|if t y<t x then y∉P else y∈P}
def Tg(S:Finset α)x:=if x∈S then e0 S x else nI x S
def pos U(w:α->Real):=l (λa=>0<w a) U
def bn(C:Finset<|Finset α)P:=∀c∈C,2*#(c∩P)+1=#c
def jm(g:Finset α->BQ)(P:Finset α)(x:α):BQ:=g P+g (nI x P)
def oE(C:Finset<|Finset α)A P:=bit<|bn C P/\#A<2*#(A∩P)
lemma pv{w}(h:∀x∈T,w x=0):pos (U\T) w=pos U w:=by grind[pos]
lemma Pr{w}(h:A⊆U):A∩pos U w={x∈A|0<w x}:=by grind[pos]
abbrev Po{w:α->Real}h(z:∀x∈A,w x=0↔x∈T):=show _+#(A∩T)=#A by rw[<-(by ext x;simp only[FN,jF];exact and_congr_right<|z x:l _ A=A∩T),(by rw[Pr h,Pr h,add_assoc,<-Hj<|XU λx X y=>YQ<|(Qk X).2,<-(show l (λx=>¬0<w x) A=l _ A∪l _ A by ext x;simp[le_iff_lt_or_eq,and_or_left]),cA]:#(A∩pos U w)+#(A∩pos U (λx=>-w x))+#{x∈A|w x=0}=#A)]
lemma bf{w}(c:base C⊆U)(b:T∈tR C)(z:∀x∈base C,w x=0↔x∈T):bn C (pos U<|λx=>-w x)↔bn C (pos U w):=forall_congr' λa=>forall_congr' λH=>let s:a⊆_:=λx h=>mm.2 QG;let e:=Po (s.t c) (w:=w) (T:=T) QG;by rw[(mT.1 b).2 a H]at e;omega
lemma Do{w}(c:base C⊆U)(a:A⊆U)(d:Disjoint A<|base C)(o:Odd #A)(t:T∈tR C)(z:∀x∈U,w x=0↔x∈T):oE C A (pos U λx=>-w x)+oE C A (pos U w)=bit (bn C<|pos U w):=by let e:=Po a (w:=w) (T:=T) QG;rw[disjoint_iff_inter_eq_empty.1<|d.mono_right (mT.1 t).1,Vy]at e;let⟨k,K⟩:=o;by_cases h:#A<2*#(A∩pos U w)<;>simp[oE,bit,bf c t (w:=w) QG,(XO:#A<2*#(A∩pos U λx=>-w x)↔¬#A<2*#(A∩pos U w)),h]
lemma cC{P}{x:α}(p:x∉P)B:#(B∩nI x P)=#(B∩P)+if x∈B then 1 else 0:=QG
variable{d:Nat}
abbrev Vc d:=Fin (d+1)->Real
abbrev Ro d:=Vc d→ₗ[Real]Real
variable{F:α->Ro d}
def rX(F:α->Ro d)U:=∀S⊆U,#S<=d+1->∀g:α->Real,∃v,∀x∈S,F x v=g x
def OE(F:α->Ro d)(S:Finset α):Vc d→ₗ[Real](↥S->Real):=LinearMap.pi λi=>F i.1
theorem nE(F:α->Ro d)(s:#S<=d):∃v:Vc d,v≠0/\∀x∈S,F x v=0:=let⟨v,V,n⟩:=Submodule.exists_mem_ne_zero_of_ne_bot<|LinearMap.ker_ne_bot_of_finrank_lt (by simpa using KA.2 s) (f:=OE F S);⟨v,n,λx X=>congrFun (LinearMap.mem_ker.1 V) ⟨x,X⟩⟩
theorem rX.unique(h:rX F U)(u:S⊆U)(s:#S=d+1){v w}(e:∀x∈S,F x v=F x w):v=w:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank<|by simp[Vc,s]).2 (λg=>let⟨v,V⟩:=h S u s.le λx=>if k:x∈S then g ⟨x,k⟩else 0;QA:Function.Surjective<|OE F S)<|funext λi=>e i.1 i.2
def nJ F(S:Finset α):=if h:#S<=d then(nE F h).choose else 0
def EN(F:α->Ro d)S x:=F x<|nJ F S
lemma nS(F:α->Ro d)(s:#S<=d):nJ F S≠0/\∀x∈S,EN F S x=0:=by grind[nJ,EN]
lemma rX.r(h:rX F U)(u:S⊆U)(s:#S=d){x:α}(X:x∈U):EN F S x=0↔x∈S:=by let V:=nS F s.le;refine⟨λz=>?_,λY=>V.2 _ Y⟩;by_contra n;apply V.1;apply h.unique (Zi X u) (by rw[IM n,s]);intro y Y;rw[map_zero];rcases Ym.1 Y with rfl|k;exact z;exact V.2 _ k
def Ko(F:α->Ro d)e S:=(EN F S e)⁻¹•nJ F S
def aX(F:α->Ro d)e S x:=F x<|Ko F e S
lemma Av(F:α->Ro d)e S x:aX F e S x=(EN F S e)⁻¹*EN F S x:=by simp[aX,Ko,EN]
lemma rX.V(h:rX F U)(u:S⊆U)(s:#S=d){e}(H:e∈U)(n:e∉S){x}(X:x∈U):aX F e S x=0↔x∈S:=by simp[Av,mul_eq_zero,inv_eq_zero,h.r u s H,h.r u s X,n]
abbrev rX.b(h:rX F U)u s{e}H n:=(by rw[Av,inv_mul_cancel₀<|(h.r u s H).not.2 n]:aX F e S e=1)
def vS(C:Finset<|Finset α)w:=bit<|bn C<|pos (base C) w
lemma bR w(s:base C⊆U):bit (bn C<|pos U w)=vS C w:=bC<|by apply forall_congr';intro a;apply forall_congr';grind[base,Pr]
abbrev rX.i(h:rX F U)u s{e}H(a:e∉S)(c:base C⊆U)t(z:∀x∈base C,x∈S↔x∈T):=let Y:=base C;show vS C (aX F e S)=vS C (EN F S)by let n:=inv_ne_zero<|(h.r u s H).not.2 a;rcases n.lt_or_gt with n|n;unfold vS;rw[(by ext x;grind[pos,Av,mul_pos_iff]:pos Y (aX F e S)=pos Y (λx=>-EN F S x))];exact bC<|bf XB t λx X=>(h.r u s<|c X).trans<|z x X;rw[vS,(by ext x;simp[pos,Av,mul_pos_iff_of_pos_left n]:pos Y (aX F e S)=pos Y (EN F S))];rfl
def Et(F:α->Ro d)e S C A T x:=jm (oE C A) (pos (A∪base C)<|aX F e<|nI x<|S∪T) x
section
variable{e:α}
abbrev rX.LJ(h:rX F U)(w:S⊆U) hw(u:#S+#C+1=d)(o:Disjoint S<|A∪base C)(l:e∈U)(en:e∉S)(ew:e∉A∪base C)(r:Bc C)(q:Disjoint A<|base C)(O:Odd #A)(n:T∈tR C):=let s{S T}(u:S⊆U)(v)(f:T⊆U)(D:Disjoint T S)(J:e∉S)(K:e∉T)(w:(n0 T)):=(show ∃(a t:α->Real),Ij t (T:Set α)/\∀x∈T,∀y,a y+t x*EN F (nI e S) y=aX F e (nI x S) y by
 obtain⟨r,i⟩:=w;have H (x)(X:x∈T):#(nI x S)=d:=(IM<|XT D X).t v;have c (x)(X:x∈T):e∉nI x S:=by simp[J,show e≠x by rintro rfl;exact K X]
 let a:=aX F e<|nI r S;let b:=EN F<|nI e S;have n:#(nI e S)=d:=(IM J).t v;have L (x)(X:x∈T):b x≠0:=(h.r (Zi l u) n<|f X).not.2<|YQ<|XT D X;let t (x:α):=-a x/b x;have Q (x)(X:x∈T)(y):a y+t x*b y=aX F e (nI x S) y:=by
  have G:Ko F e (nI r S)+t x•nJ F (nI e S)=Ko F e (nI x S):=by
   apply h.unique (Zi l<|Zi (f X) u)
    (by rw[IM<|c x X,H x X]);intro z Z;rw[map_add,map_smul,smul_eq_mul];change a z+t x*b z=aX F e (nI x S) z;rcases Ym.1 Z with rfl|Z
   ·have O:a z=1:=h.b (Zi (f i) u) (H r i) l<|c r i;have o:b z=0:=(nS F n.le).2 _<|Yr ..;rw[O,o,h.b (Zi (f X) u) (H x X) l<|c x X,MZ,add_zero]
   rw[(h.V (Zi (f X) u)
    (H x X) l (c x X)<|Zi (f X) u Z).2 Z];rcases Ym.1 Z with rfl|Y
   ·dsimp [t];rw[div_mul_cancel₀ _<|L z X,add_neg_cancel]
   have m:a z=0:=(h.V (Zi (f i) u)
    (H r i) l (c r i)<|u Y).2<|Yt Y;have o:b z=0:=(nS F n.le).2 _<|Yt Y;rw[m,o,MZ,add_zero]
  have j:=congrArg (F y) G;rw[map_add,map_smul,smul_eq_mul] at j;exact j
 refine⟨a,t,?_,Q⟩;intro x X y Y k;have m:=Q x X y;rw[k,Q y Y] at m;have p:=(h.V (Zi (f Y) u) (H y Y) l (c y Y)<|f Y).2
 <|Yr ..;have q:=(h.V (Zi (f X) u) (H x X) l (c x X)
 <|f Y).1<|m.s.t p;exact QG);show ∑x∈(A∪base C) \ T,Et F e S C A T x=vS C (EN F<|nI e S∪T) by
 let W:=A∪base C;have sub:T⊆W:=(mT.1 n).1.t jh;have f:S∪T⊆U:=DK w<|sub.t hw;have c:e∉S∪T:=λk=>(ZF.1 k).elim en<|λv=>ew<|sub v;have H:#(S∪T)+1=d:=by grind[Hj,TC]
 have D:Disjoint (W \ T)<|S∪T:=XU λx X m=>let⟨k,v⟩:=Xr X;XT o.symm k<|(ZF.1 m).rr v;have g:W \ T⊆U:=Yd.t hw;obtain⟨a,t,hi,p⟩:=s f H g D c (λk=>ew (Xr k).1)<|let⟨k,K⟩:=O;let⟨x,X⟩:=XE (XO:0<#A);⟨x,XA ⟨Vf _ X,λv=>XT q X<|(mT.1 n).1 v⟩⟩;let b:=EN F<|nI e<|S∪T;have I (x)(X:x∈W):b x=0↔x∈T:=by
  unfold b;rw[h.r (Zi l f)
   ((IM c).t H)<|hw X];simp[show x≠e by rintro rfl;exact ew X,XT o.symm X]
 have i (x)(X:x∈W \ T):a x+t x*b x=0:=by
  rw[p x X x];exact(h.V (Zi (g X) f) QG l
   (by simp[c,show e≠x by rintro rfl;exact ew (Xr X).1])<|g X).2
  <|Yr ..
 have j (x)(X:x∈W \ T)(y)(Y:y∈T):a y+t x*b y=0:=by
  rw[p x X y];exact(h.V (Zi (g X) f) ((IM<|XT D X).t H) l
   (by simp[c,show e≠x by rintro rfl;exact ew (Xr X).1])<|hw<|sub Y).2
  <|Yt<|FR _ Y
 let s:=W \ T;let B:=oE C A;let M:∀x∈s,b x≠0:=λx X=>(I x (Xr X).1).not.2 (Xr X).2;let G:=i;have m:_:=(show ∑x∈s,jm B (pos s<|λy=>a y+t x*b y) x=B (pos s<|λy=>-b y)+B (pos s b) by
  let P:=pos s<|λy=>-b y;have j:pos s b=s \ P:=by grind[pos]
  have hp:P⊆s:=KF _ _;rw[j];change _=B P+B (s \ P);rw[<-(show ∑x∈s,(B (Bf s P t x)+B (Tg (Bf s P t x) x))=B P+B (s \ P) by
   let G (S:Finset α):={y∈s|if y∈S then y∉P else y∈P}
   suffices n:∀S:Finset α,S⊆s->(∑x∈S,(B (G {y∈S|t y<t x})+B (Tg (G {y∈S|t y<t x}) x)))=B P+B (G S) by
     have u:G s=s \ P:=by ext;simp[G]
     rw[<-u,<-n s<|Subset.rfl];apply nN rfl;intro x _;have M:Bf s P t x=G {y∈s|t y<t x}:=by ext y;grind[Bf]
     rw[M]
   intro S h
   induction S using EO with
   | _ S ih=>
     rcases S.eN with rfl|o
     · have m:G ∅=P:=by
         ext y;simp only[G,FN,WM,ite_false];exact and_iff_right_of_imp λk=>hp k
       simp[m,tW]
     obtain⟨x,X,max⟩:=S.mi t o;have H:f0 (λy=>t y<t x) S=e0 S x:=by
       ext y;simp only[FN,Ys];exact⟨QG,λ⟨e,Y⟩=>⟨Y,(max y Y).lt_of_ne<|λk=>e<|hi (h Y) (h X) k⟩⟩
     have d:Tg (G<|e0 S x) x=G S:=by have ex:x∈s:=h X;ext y;by_cases ey:y=x;grind[Tg];grind[Tg]
     rw[<-S.add_sum_erase _ X,H,d];have i:(∑ y∈e0 S x,(B (G {z∈S|t z<t y})+B (Tg (G {z∈S|t z<t y}) y)))=B P+B (G<|e0 S x):=by
       rw[<-ih _ (JV X)<|(zb x S).t h];apply nN rfl;intro y Y;have j:=max y<|fJ Y;have e:f0 (λz=>t z<t y) S=f0 (λz=>t z<t y) (e0 S x):=by
         ext z;simp only[FN,Ys];exact QG
       rw[e]
     rw[i,show ∀a b c:BQ,a+b+(c+a)=c+b from QG])];apply nN rfl;intro x X;let V:=pos s<|λy=>a y+t x*b y;have d:e0 (Bf s P t x) x=V:=by ext y;simp only[Bf,V,pos,P,Ys,FN,neg_pos];by_cases h:y∈s;by_cases ey:y=x;subst y;simp[G x X];have i:=G y h;have c:a y+t x*b y=(t x-t y)*b y:=XL;rcases lt_or_gt_of_ne<|λk=>ey<|hi h X k with H|H;simp[ey,h,H,c,mul_pos_iff_of_pos_left<|sub_pos.2 H,not_lt,le_iff_lt_or_eq,Ne.symm<|M y h];simp[ey,h,H.not_gt,c,mul_pos_iff,sub_neg.2 H,(sub_neg.2 H).not_gt];simp[h]
  change jm B V x=B (Bf s P t x)+B (Tg (Bf s P t x) x);rw[<-d];by_cases k:x∈Bf s P t x
  ·rw[jm,Tg,ite_eq_left k,xF k,add_comm]
  ·simp[jm,Tg,k]);rw[pv QG,pv QG,Do jh iB q O n I,bR _ jh] at m;rw[insert_union];exact Eq.trans (nN rfl λx X=>by rw[pv<|j x X];rw[(funext<|p x X)];rfl) m
end
section
variable{e x y:α}
theorem PY A(f:α->α->BQ)(h:∀x∈A,∀y∈A,x≠y->f x y=f y x):∑x∈A,∑y∈e0 A x,f x y=0:=by
 let G:={p∈(A×ˢ A)|p.1≠p.2};rw[<-(sum_involution (λp _=>(p.2,p.1)) (YQ tW) (by exact λ⟨x,y⟩P _ e=>QG) (λ⟨x,y⟩P=>QG) ZS:∑p∈G,f p.1 p.2=0)];rw[kF,Zc];apply nN rfl;intro x _;rw[<-kF];congr 1
 ext y;simp[ne_comm,and_comm]
theorem eV(c:Bc C)(j:Disjoint A<|base C)(b:B∈C)(X:x∈B)(Y:y∈B)(i:T∈tR (e0 C B))(D:Disjoint S<|A∪base C)(m:#S+#C+1=d)(r:x≠y):Et F e S C A (nI x T) y=Et F e S C A (nI y T) x:=by
 let g:=by let h:=Ti (by grind[xF,Bc.r]) i X;rwa[xF b]at h
 let sub:=(mT.1 g).1;let a:=λk=>XT (by grind[xF,Bc.r]) Y<|(mT.1 i).1<|(Ym.1 k).rl r.s;let J:=nI y<|S∪nI x T;let Z(z)(h:z∈J):z∉pos (A∪base C) (aX F e J):=by simp only[pos,FN,Av,(nS F (by rw[IM<|by rw[ZF];exact not_or.2 ⟨(XT D.symm<|FR A<|mm.2 QG),a⟩,Hj<|D.mono_right<|sub.t jh,TC c g,m]:#J=d).le).2 z h,MZ,lt_self_iff_false,and_false,not_false_eq_true]
 unfold Et;rw[(by ext z;simp[J];tauto:nI x (S∪nI y T)=J)];exact let P:=pos (A∪base C) _;let p:=Z y<|Yr ..;let q:=Z x<|Yt<|FR _<|Yr ..;by
  let e (a:Finset α)(H:a∈C):#(a∩nI y P)=#(a∩nI x P):=by rw[cC p,cC q];by_cases h:B=a;subst a;simp[Y,X];let o:=XT<|c B b a H h;simp[o Y,o X]
  unfold jm oE;rw[(by rw[cC p,cC q,ite_eq_right<|(XT j.symm) (mm.2 ⟨B,b,Y⟩),ite_eq_right QG]:#(A∩nI y P)=#(A∩nI x P))];congr 1;exact bC<|and_congr_left'<|by unfold bn;exact QG
end
variable{e:α}
theorem rX.M(h:rX F U)(u:S⊆U)(W:base C⊆U)(s:#S+#C=d)(D:Disjoint S<|base C)(i:e∈U)(n:e∉S)(w:e∉base C)(g:Bc C)(o:∀A∈C,Odd #A):(∑T∈tR C,vS C (EN F<|S∪T))=1:=by induction C using DW generalizing e S with
 |empty=>simp_all[base,tR,vS,bit,bn]|@insert A C l p=>rw[bI]at W D w;rw[IM l,<-add_assoc]at s;let f:=g.r l;let c:=subset_insert A C;let H:=(λa H b m=>g a (c H) b<|c m);let⟨k,K⟩:=(o A ZS);let⟨x,X⟩:=XE (XO:0<#A);rw[(let O:=s;let G:=i;let v:=n;let I:=H;let J:=f;let Z:=o A<|Yr ..;show(∑T∈tR<|nI A C,vS (nI A C) (EN F<|S∪T))=∑T∈tR C,vS C (EN F<|nI e S∪T) by
   rw[Tv J];let g:=Et F e S C A;let f (T)(t:T∈tR C):vS C (EN F<|nI e S∪T)=(∑x∈A,g T x)+∑x∈base C \ T,g T x:=by rw[<-h.LJ u W O D G v w I J Z t];rw[(by
     ext x;simp;let n:x∈A->x∉T:=λk m=>XT J k<|(mT.1 t).1 m
     tauto:(A∪base C) \ T=A∪(base C \ T)),sum_union<|J.mono_right Yd]
   rw[nN rfl f,sS,show(∑T∈tR C,∑x∈base C \ T,g T x)=0 from let r:=J;let s:=O;by
    let f:=Et F e S C A;let l (T:Finset α):base C \ T=b0 C (λB=>B \ T):=by ext x;simp[<-exists_and_right,and_assoc]
    let h (T:Finset α):∑x∈base C \ T,f T x=∑B∈C,∑x∈B \ T,f T x:=by rw[l];exact sum_biUnion<|λJ r G z k=>(I J r G z k).mono Yd Yd
    change ∑T∈tR C,∑x∈base C \ T,f T x=_;simp_rw[h];rw[YF];apply Jz;intro B O;let q:Disjoint B<|base<|e0 C B:=by apply Bc.r _ ZS;rw[xF O];exact I
    let j:=Tv q λT=>∑y∈B \ T,f T y;rw[xF O] at j;rw[j];apply Jz;intro T t;let i (x:α):B \ nI x T=e0 B x:=by
     ext y;simp;let n:y∈B->y∉T:=λY K=>XT q Y<|(mT.1 t).1 K
     tauto
    simp_rw[i];exact PY B (λx=>f<|nI x T) λx X y Y k=>eV I r O X Y t D s k,add_zero];exact nN rfl λT t=>nN rfl λx X=>(show Et F e S C A T x=vS (nI A C) (EN F<|S∪nI x T) by
 let V:=nI x T;have m:=Ti J t X;have H:V⊆A∪base C:=by simpa only[bI] using(mT.1 m).1
 have c:#(S∪V)=d:=by rw[Hj<|D.mono_right H];unfold V;rw[IM<|λk=>XT J X<|(mT.1 t).1 k,TC I t,<-add_assoc,O]
 have n:=DK u<|H.t W;have f:=λk=>(ZF.1 k).elim v<|λv=>w<|H v;have p:x∉pos (A∪base C) (aX F e<|S∪V):=by simp[pos,(h.V n c G f<|W<|Vf _ X).2 QG]
 unfold Et;rw[show nI x (S∪T)=S∪V by unfold V;rw[union_insert],(let P:=pos (A∪base C)<|aX F e<|S∪V;(by
  let e:bn C _↔bn C P:=forall_congr' λa=>forall_congr' λh=>by rw[cC p,ite_eq_right<|λk=>XT J X<|mm.2 ⟨a,h,k⟩,add_zero]
  let H:bn (nI A C) P↔2*#(A∩P)+1=#A/\bn C P:=by simp[bn]
  let⟨k,K⟩:=Z;unfold jm oE;rw[cC p A,ite_eq_left X];grind[bit]:jm (oE C A) P x=bit (bn (nI A C) P)))];exact(bR _<|by rw[bI]).t<|h.i n c G f (by rw[bI];exact W) m<|by rw[bI];exact λa J=>ZF.trans<|or_iff_right<|XT D.symm J).s)];apply p (Zi i u) (jh.t W) _ _<|W<|Vf _ X;simp[show x≠e by intro rfl;exact w<|Vf _ X,XT D.symm<|Vf (base C) X];exact XT f X;exact H;exact λa j=>o a<|Yt j;rw[IM n];omega;exact XU λy Y b=>(Ym.1 Y).elim (λk=>w<|FR _<|k ▸ b)<|λk=>XT D k<|FR _ b
def BS(C:Finset<|Finset α)(w:α->Real):=∀A∈C,2*#{x∈A|0<w x}<=#A/\2*#{x∈A|w x<0}<=#A
theorem vd(W:Finset<|Vc d)(h:∀w∈W,w≠0)(R:Ro d)G(p:0<G):∃L:Ro d,(∀w∈W,L w≠0)/\∀v:Vc d,‖v‖=1->|L v-R v|<=G:=by let J:=half_pos p;induction W using DW generalizing G with
 |empty=>exact⟨R,ZS,QG⟩
 |@insert w W r q=>
  let⟨L,l,f⟩:=q QG (G/2) J;let⟨i,o⟩:=Function.ne_iff.1<|h w<|Yr ..;change w i≠0 at o;let⟨m,b,n⟩:=(Set.Ioo_infinite J).exists_notMem_finset<|K (λx=>-L x/x i)<|nI w W;refine⟨L+m•(LinearMap.proj i),?_,?_⟩;intro z Z c;let g:L z+m*z i=0:=c;by_cases k:z i=0;apply l z QG;simpa[k]using g;exact n QG;intro v V;change|L v+m*v i-R v|<=G;let j:|m*v i|<=G/2:=by rw[abs_mul,abs_of_pos b.1];exact(mul_le_of_le_one_right b.1.le<|by simpa[Jq,V]using norm_le_pi_norm v i).t b.2.le
  exact QG
end Sl
namespace Sl
open Topology
variable{α:Type*}{A B:Finset α}{C:Finset<|Finset α}{d:Nat}{F:α->Ro d}
theorem ib w(g:Nat->α->Real)(h:∀n,BS C<|g n)(t:∀x∈base C,WT (λn=>g n x) QT<|𝓝<|w x):BS C w:=by
 intro A a;let c:∀ᶠ n in QT,∀x∈A,(0<w x->0<g n x)/\(w x<0->g n x<0):=by refine(Finset.eventually_all _).2 ?_;intro x X;let q:=t x<|mm.2 QG;rcases lt_trichotomy 0 (w x)with k|k|k;exact(q.e<|eventually_gt_nhds k).mono QG;simp_all;exact(q.e<|eventually_lt_nhds k).mono QG
 let⟨n,b⟩:=c.exists;let H:=h n A a;exact⟨le_trans (NU 2<|fc QG) H.1,le_trans (NU 2<|fc QG) H.2⟩
lemma Ob[Infinite α](F:α->Ro d)(s:#C=d)(i:Bc C)(o:∀A∈C,Odd #A):∃v:Vc d,v≠0/\BS C (λx=>F x v):=by
 let K:=base C;obtain⟨e,j⟩:=K.exists_notMem;let U(n:Nat):=1/((n:Real)+1);choose G k l using λn=>(let B:=nI e K;show∃G:α->Ro d,rX G B/\∀x∈B,∀v:Vc d,‖v‖=1->|G x v-F x v|<=(U n)by induction B using DW with
   |empty=>exact⟨F,λT h _ g=>QA,ZS⟩
   |@insert x B X ih=>
     obtain⟨G,i,f⟩:=ih;let H:={T∈B.powerset|#T<=d};have c(T)(h:T∈H):#T<=d:=(Qk h).2;obtain⟨L,j,l⟩:=vd (i0 (nJ G) H) (by
       grind[nS]) (F x) (U n) (by positivity);let J(z:α):=if z=x then L else G z;refine⟨J,?_,?_⟩
     · intro S s K g;let Z:=e0 S x;have b:Z⊆B:=QG;obtain⟨v,V⟩:=i _ b ((card_erase_le ..).t K) g;by_cases N:x∈S;· have h:Z∈H:=QH ⟨Zw.2 b,(zF N).s▸XO⟩;let w:=nJ G Z;refine⟨v+((g x-L v)/L w)•w,λy Y=>?_⟩;rw[map_add,map_smul,smul_eq_mul];by_cases k:y=x;subst y;simp only[J,ite_true,div_mul_cancel₀ _<|j w<|QF _ h];ring;have a:=Ys.2<|ZJ k Y;have hw:G y w=0:=(nS G<|c _ h).2 y a;simp[J,k,V _ a,hw]
       refine⟨v,λy Y=>?_⟩;simpa[J,(QG:y≠x)] using V y QG
     ·intro y Y v V;rcases Ym.1 Y with rfl|u;simpa[J] using l v V;simpa[J,show y≠x by rintro rfl;exact X u] using f y u v V);choose u p I using λn=>(let r:=G n;let y:=subset_insert _ _;show ∃v:Vc d,v≠0/\BS C (λx=>r x v) by
  have q:=(k n).M (Ae _) y (YM s) ZS (Yr ..) ZS j i o;simp at q;obtain⟨T,b,I⟩:=(by
   grind[vS,bit,tR,EN,Jz,zero_ne_one]:∃T∈tR C,bn C<|pos K<|EN r T);have D:=(TC i b).t s;exact⟨nJ r T,(nS r D.le).1,λA c=>have hp:=I A c;have a:A⊆K:=λx f=>mm.2 ⟨A,c,f⟩;have z:=Po a (w:=EN r T) (T:=T) λx f=>(k n).r ((mT.1 b).1.t y) D<|y<|a f;by rw[(mT.1 b).2 A c,Pr a,Pr a] at z;simp at z;rw[Pr a] at hp;have le:=(Nc _).t hp.le;refine ZJ le ?_;have eq:=Nat.add_right_cancel<|z.t hp.s;rw[two_mul] at eq;exact(NU 2 (Nat.add_left_cancel eq).le).t le⟩);let v (n:Nat):=‖u n‖⁻¹•u n;have hp (n):0<‖u n‖:=norm_pos_iff.2<|p n;have V (n):‖v n‖=1:=by rw[(rfl:v n=_),norm_smul,Jq,abs_of_pos<|inv_pos.2<|hp n,inv_mul_cancel₀ (hp n).ne']
 have a (n):BS C<|λx=>G n x<|v n:=λA g=>have neg (t:Real):=by simpa using(mul_lt_mul_iff_right₀<|inv_pos.2<|hp n:‖u n‖⁻¹*t<‖u n‖⁻¹*0↔t<0)
  by simpa only[v,map_smul,smul_eq_mul,mul_pos_iff_of_pos_left<|inv_pos.2<|hp n,neg] using I n A g
 obtain⟨z,Z,φ,f,b⟩:=(isCompact_sphere (0:Vc d) 1).tendsto_subseq (x:=v) QA;refine⟨z,(by rintro rfl;simp at Z),ib _ _ (λn=>a<|φ n) ?_⟩;intro x X;simpa[OQ] using(show WT (λn=>G (φ n) x (v<|φ n)-F x (v<|φ n)) QT<|𝓝 0 by rw[tendsto_iff_norm_sub_tendsto_zero];have m:WT U QT<|𝓝 0:=tendsto_one_div_add_atTop_nhds_zero_nat;exact tendsto_of_tendsto_of_tendsto_of_le_of_le ZS (m.comp f.tendsto_atTop) (λn=>norm_nonneg _) λn=>by simpa[Jq] using l (φ n) x (Yt X) (v<|φ n)<|V _).add<|((F x).continuous_of_finiteDimensional.tendsto z).comp b
def Kd(A:Finset α):Finset<|α⊕Finset α:=if Odd #A then K .inl A else nI (.inr A)<|K .inl A
@[simp] lemma pd{x}:Sum.inl x∈Kd A↔x∈A:=by rw[Kd];split<;>simp
@[simp] lemma ph:Sum.inr B∈Kd A↔B=A/\¬Odd #A:=by rw[Kd];split<;>simp_all
lemma pJ(A:Finset α):Odd #(Kd A)/\#(Kd A)<=#A+1:=let h:#(K (@Sum.inl α<|Finset α) A)=_:=Dj A Sum.inl_injective;by grind[Kd]
lemma HM[Infinite α](F:α->Ro d)(i:#C=d)(g:Bc C):∃v:Vc d,v≠0/\BS C (λx=>F x v):=by
 let f:Bc<|K Kd C:=by intro X a Y b y;obtain⟨A,c,rfl⟩:=QJ a;obtain⟨B,j,rfl⟩:=QJ b;refine XU ?_;rintro(x|Z)a b;exact XT (g A c B j QG) (pd.1 a)<|pd.1 b;grind[Kd]
 let⟨v,V,j⟩:=Ob (Sum.elim F<|λ_=>0) ((Dj _<|λX Y e=>by ext x;rw[<-pd,e,pd]).t i) f (by grind[pJ]);refine⟨v,V,λA c=>?_⟩;let h:=j _<|QF Kd c;let M:=@Sum.inl_injective α<|Finset α;let l(P:α⊕Finset α->Prop)[DecidablePred P](k:2*#(f0 P<|Kd A)<=#(Kd A)):=by let H:=(NU 2 (by exact(Dj _ M)▸w λz Z=>QA:#{x∈A|P<|.inl x}<=_)).t k;by_cases m:Odd #A;simpa[Kd,ite_eq_left m,Dj _ M]using H;have:=H.t (pJ A).2;rw[VO]at m;omega
 exact QG
end Sl
namespace GK
open MvPolynomial
abbrev V:=Fin 3->Real
abbrev oy:=MvPolynomial (Fin 3) Real
abbrev Un:=Polynomial Real
def d(v:V):Derivation Real oy oy:=MvPolynomial.mkDerivation Real<|λi=>C<|v i
@[simp] theorem DX v i:d v (X i)=C (v i):=MvPolynomial.mkDerivation_X ..
@[simp] theorem dJ v r:d v (C r)=0:=ZS
lemma Du v p q:d v (p*q)=d v p*q+p*d v q:=by grind[Derivation.leibniz,smul_eq_mul]
@[simp] theorem DA v(n:Nat):d v n=0:=dJ v (n:Real)
lemma Ds v w p:d v (d w p)=d w (d v p):=by induction p using vy with
 |C a=>simp|add p q h Q=>simp[map_add,h,Q]|mul_X p i h=>simp[map_add,DX,h];ring
lemma dv v w p:d (v+w) p=d v p+d w p:=by induction p using vy with
 |C a=>simp|add p q h Q=>simp[map_add,h,Q];ring|mul_X p i h=>simp[DX,h,Pi.add_apply,map_add];ring
lemma DS a v p:d (a•v) p=C a*d v p:=by induction p using vy with
 |C r=>simp|add p q h Q=>simp[map_add,h,Q];ring|mul_X p i h=>simp[DX,h,Pi.smul_apply,smul_eq_mul,map_mul];ring
inductive Bn:oy->Nat->Prop|ct(a:Real):Bn (C a) 0|oO(i:Fin 3):Bn (X i) 1|add{p q:oy}{k:Nat}:Bn p k->Bn q k->Bn (p+q) k|mul{p q:oy}{k l:Nat}:Bn p k->Bn q l->Bn (p*q) (k+l)|mono{p:oy}{k l:Nat}:Bn p k->k<=l->Bn p l
section
variable{p q:oy}{k:Nat}
theorem Bn.zero k:Bn 0 k:=by simpa using(Bn.ct 0).mono bP
abbrev Bn.se h a:=(by simpa[zero_add]using(Bn.ct a).mul h:Bn (C a*p) k)
theorem Bn.Nl(h:Bn p k)(n:Nat):Bn ((n:oy)*p) k:=h.se (n:Real)
lemma Bn.neg(h:Bn p k):Bn (-p) k:=by simpa using h.se<|-1
lemma Bn.sub(P:Bn p k)(h:Bn q k):Bn (p-q) k:=by rw[sub_eq_add_neg];exact P.add h.neg
abbrev Bn.t(P:Bn p 0):=by suffices∀{q:oy}{k:Nat},Bn q k->k=0->∃a:Real,q=C a from this P rfl;intro q k h;induction h with
 |ct a=>exact ZS
 |oO i=>simp|add _ _ H c=>aesop
 |mul _ _ H c=>aesop
 |mono _ _ h=>exact QG
theorem Bn.y v(P:Bn p k):Bn (d v p)<|k-1:=by induction P with
 |ct a=>rw[dJ];exact .zero _
 |oO i=>rw[DX];exact .ct _
 |add _ _ H b=>rw[map_add];exact H.add b
 |@mul p q k l P Q H b=>rw[Du];apply Bn.add;by_cases e:k=0;subst k;obtain⟨a,rfl⟩:=P.t;rw[dJ,Mz];exact .zero _;grind[H.mul Q];by_cases e:l=0;subst l;obtain⟨a,rfl⟩:=Q.t;rw[dJ,MZ];exact .zero _;grind[P.mul b]
 |mono _ _ h=>exact h.mono XO
theorem Bn.dF(h:Bn p k)v:Bn (d v p) k:=(h.y _).mono XO
def al(o v:V):oy→ₐ[Real]Un:=vY<|λi=>Polynomial.C (o i)+Polynomial.X*Polynomial.C (v i)
@[simp] theorem oX o v i:al o v (X i)=Polynomial.C (o i)+Polynomial.X*Polynomial.C (v i):=MvPolynomial.aeval_X ..
@[simp] theorem Ag o v a:al o v (C a)=Polynomial.C a:=ZS
theorem Bn.V(P:Bn p k)o v:(al o v p).natDegree<=k:=by induction P with
 |ct a=>simp|oO i=>rw[oX];exact yG ZS<|yO.trans ZS
 |add _ _ H b=>rw[map_add];exact yG H b
 |mul _ _ H b=>rw[map_mul];exact yO.trans XO
 |mono _ h c=>exact c.t h
lemma eA o v p t:(al o v p).eval t=MY (o+t•v) p:=by induction p using vy with
 |C a=>simp|add p q h Q=>simp[h,Q]|mul_X p i h=>simp[h];exact QG
lemma AN o v p:al o v (d v p)=yv (al o v p):=by induction p using vy with
 |C a=>simp|add p q h Q=>simp[h,Q]|mul_X p i h=>simp[h,yV];ring
theorem aZ{o v}:al o v p=0↔∀t:Real,MY (o+t•v) p=0:=by simp[<-eA];exact⟨QA,λh=>Polynomial.funext QA⟩
lemma AZ{o v}(h:al o v p=0):al o v (d v p)=0:=by rw[AN,h,map_zero]
abbrev es{o v}(h:al o v p=0):=by simpa using aZ.1 h 0
abbrev aS{o v}h(t:Real):=(aZ.2 λu=>by rw[add_assoc,<-add_smul];exact aZ.1 h _:al (o+t•v) v p=0)
abbrev Ar{o v}h a:=(aZ.2 λu=>by rw[smul_smul];exact aZ.1 h _:al o (a•v) p=0)
end
structure Ch where
 F:oy
 m:V
namespace Ch
variable(J:Ch)
def H:=d J.m J.F
def M v p:=J.H*d v p-d v J.F*d J.m p
def sf v(k:Nat)p:=J.H*J.M v p-(k:oy)*J.M v J.H*p
lemma TU v p q:J.M v (p-q)=J.M v p-J.M v q:=by simp[M,map_sub];ring
lemma nM v p q:J.M v (p*q)=J.M v p*q+p*J.M v q:=by simp[M];ring
lemma Ta v w p:J.H*(J.M v (J.M w p)-J.M w (J.M v p))=J.M v J.H*J.M w p-J.M w J.H*J.M v p:=by simp[M,H,map_sub,Ds w v,Ds J.m v,Ds J.m w];ring
lemma u v w k p:J.sf v (k+2) (J.sf w k p)=J.sf w (k+2) (J.sf v k p):=by simp[sf,TU,nM,(λ(v:V)(k:Nat)=>(by simp only[M,DA,MZ,sub_zero]:J.M v k=0)),Dz,KN];grind[J.Ta v w p,J.Ta v w J.H]
lemma td v k p q:J.sf v k (p+q)=J.sf v k p+J.sf v k q:=by grind[sf,M]
lemma tu v k p q:J.sf v k (p-q)=J.sf v k p-J.sf v k q:=by simp[sf,TU];ring
lemma Bt v k l p q:J.sf v (k+l) (p*q)=J.sf v k p*q+p*J.sf v l q:=by simp[sf,nM,Dz];ring
lemma sA v w k p:J.sf (v+w) k p=J.sf v k p+J.sf w k p:=by simp[sf,M,dv];ring
lemma U v a k p:J.sf (a•v) k p=C a*J.sf v k p:=by simp[sf,M,DS];ring
lemma Z k p:J.sf J.m k p=0:=by simp only[sf,M,H];ring
def first v:=-d v J.F
def snd v w:=J.sf v 1<|J.first w
def th u v w:=J.sf u 3<|J.snd v w
lemma c v w:J.snd v w=J.snd w v:=by simp[snd,sf,first,M,H,map_neg,qe,Ds w v,Ds J.m v,Ds J.m w];ring
lemma h u v w:J.th u v w=J.th v u w:=J.u u v 1 _
lemma k u v w:J.th u v w=J.th u w v:=by rw[th,J.c v w];rfl
variable{D k:Nat}{p:oy}{o u v:V}
theorem b(h:Bn J.F D):Bn J.H D:=h.dF _
abbrev Tb h v(P:Bn p k):=show Bn (J.M v p) (D+k)from((J.b h).mul<|P.dF v).sub<|(h.dF v).mul<|P.dF _
abbrev i h v(P:Bn p<|k*D):=show Bn (J.sf v k p) ((k+2)*D)from Bn.sub (((J.b h).mul<|J.Tb h v P).mono jN)<|(((J.Tb h v<|J.b h).Nl k).mul P).mono jN
abbrev n h v w:=show Bn (J.snd v w) (3*D)from J.i h v<|by rw[one_mul];exact(h.dF w).neg
abbrev g h u v w:=show Bn (J.th u v w) (5*D)from J.i h u<|J.n h v w
lemma Y:J.first J.m=-J.H:=rfl
lemma f u v:J.first (u+v)=J.first u+J.first v:=by simp[first,dv];ring
lemma X u a:J.first (a•u)=C a*J.first u:=by simp only[first,DS];ring
lemma Jd u v w:J.snd (u+v) w=J.snd u w+J.snd v w:=J.sA ..
lemma nc u w a:J.snd (a•u) w=C a*J.snd u w:=J.U ..
lemma SV w:J.snd J.m w=0:=J.Z ..
lemma tA u v w x:J.th (u+v) w x=J.th u w x+J.th v w x:=J.sA ..
lemma tS u w x a:J.th (a•u) w x=C a*J.th u w x:=J.U ..
lemma tv v w:J.th J.m v w=0:=J.Z ..
lemma aN(h:al o v J.F=0)k p:al o v (J.sf v k p)=(al o v J.H)^2*yv (al o v p)-(k:Un)*al o v J.H*yv (al o v J.H)*al o v p:=by simp[sf,M,map_sub,map_mul,map_natCast,AZ h,AN];ring
abbrev z h k(P:al o v p=0):=(by rw[J.aN h,P,map_zero];ring:al o v (J.sf v k p)=0)
abbrev y h:=(by rw[first,map_neg,AZ h,neg_zero]:al o v (J.first v)=0)
abbrev e h:=show al o v (J.snd v v)=0 from J.z h 1<|J.y h
abbrev x h:=show al o v (J.th v v v)=0 from J.z h 3<|J.e h
end Ch
def Sn u v w:=∀x:V,∃a b c:Real,x=a•u+b•v+c•w
def Cs F x v w:=al x w F=0/\∀a:Real,w≠a•v
def Bs F D o v:=al o v F=0/\∀p:oy,Bn p (12*D)->(∀(t:Real)(w:V),Cs F (o+t•v) v w->MY (o+t•v) p=0)->al o v p=0
namespace Ch
variable(J:Ch)
def p v w:=let V:=J.snd v;4*(J.th v v v*V w*V w)-6*(V v*J.th w v v*V w)+3*(V v*V v*J.th w w v)
lemma dx v w(a b c:Real):J.snd (a•v+b•w+c•J.m) (a•v+b•w+c•J.m)=C a^2*J.snd v v+2*C a*C b*J.snd v w+C b^2*J.snd w w:=by rw[Jd,nc,SV];simp[J.c v<|_+_,J.c w<|_+_,Jd,nc,SV,J.c w v];ring
theorem fZ{D}(f:Bn J.F D){o v w:V}(s:Sn v w J.m)(a:MY o J.H≠0)(B:Bs J.F D o w):al o w (J.p v w)=0:=by
 let e:=by let X:=J.n f v;refine B.2 _ (((J.b f).mul<|show Bn (J.p v w) (11*D)from Bn.add (Bn.sub (by simpa[KN]using((((J.g f v v v).mul<|X w).mul<|X w).Nl 4).mono XO)<|by simpa[KN]using((((X v).mul<|J.g f w v v).mul<|X w).Nl 6).mono XO)<|by simpa[KN]using((((X v).mul<|X v).mul<|J.g f w w v).Nl 3).mono XO).mono XO) ?_;intro t z Z;rw[map_mul];by_cases h:MY (o+t•w) J.H=0;exact QG;rw[(let j:=o+t•w;let m:=aS B.1 t;(by
  let⟨a,b,c,e⟩:=s z;let A:a≠0:=by intro rfl;let H:=es<|J.y Z.1;rw[e,zero_smul,zero_add,J.f,J.X,J.X,J.Y,map_add,map_mul,map_mul,map_neg,vP,vP,es<|J.y m,MZ,zero_add]at H;exact Z.2 b<|by rw[e,((mul_eq_zero.1 H).rr QG)];simp
  let k:=es<|J.e Z.1;let h:=es<|J.x Z.1;rw[e,J.dx] at k;rw[e,(λv w a b c=>(by
   rw[tA,tS,tv];rw[J.h v _,J.h w _];simp[tA,tS];let h (u z:V):J.th u z (a•v+b•w+c•J.m)=C a*J.th v u z+C b*J.th w u z:=by rw[J.k u z _,J.h u _];simp only[tA,tS,tv];ring
   simp[h,J.h v w,J.k w v w,J.k v v w];ring:J.th (a•v+b•w+c•J.m) (a•v+b•w+c•J.m) (a•v+b•w+c•J.m)=C a^3*J.th v v v+3*C a^2*C b*J.th w v v+3*C a*C b^2*J.th w w v+C b^3*J.th w w w))] at h;simp[map_add,map_mul,map_pow,map_ofNat,vP,es<|J.e m,es<|J.x m,MZ,add_zero] at k h;let O:=MY j<|J.snd v w;let i:a^2*MY j (J.th v v v)+3*a*b*MY j (J.th w v v)+3*b^2*MY j (J.th w w v)=0:=mul_left_cancel₀ A<|by linear_combination h
  simp[p,map_add,map_sub,map_mul,map_ofNat];apply mul_left_cancel₀<|pow_ne_zero 2 A
  linear_combination 4*O^2*i+(-6*a*MY j (J.th w v v)*O+3*(a*MY j (J.snd v v)-2*b*O)*MY j (J.th w w v))*(mul_left_cancel₀ A<|by linear_combination k:a*MY j (J.snd v v)+2*b*O=0):MY j (J.p v w)=0)),MZ]
 rw[map_mul] at e;exact(mul_eq_zero.1 e).rl<|λh=>a<|es h
lemma t{x:V}w{p:oy}k l q(h:MY x p=0):MY x (J.sf w (k+l)<|p*q)=MY x (J.sf w k p)*MY x q:=by rw[J.Bt,map_add,map_mul,map_mul,h];ring
lemma a{x:V}w{p:oy}k l q(h:MY x p=0)(H:MY x (J.sf w k p)=0):MY x (J.sf w (k+l+2)<|J.sf w (k+l)<|p*q)=MY x (J.sf w (k+2)<|J.sf w k p)*MY x q:=by
 rw[J.Bt,J.td,map_add];conv_lhs=>lhs;rw[(XO:k+l+2=k+2+l),J.t w (k+2) l q H]
 rw[(XO:k+l+2=k+(l+2)),J.t w k (l+2) _ h,H];ring
abbrev nm w k(n:Nat)[n.AtLeastTwo]p:=by simpa[KN]using(by simp only[sf,M,Du,DA];ring:J.sf w k (((ofNat(n):Nat):oy)*p)=((ofNat(n):Nat):oy)*J.sf w k p)
lemma FA v w:J.p v w=4*(J.th v v v*(J.snd v w*J.snd v w))-6*(J.snd v v*(J.th w v v*J.snd v w))+3*(J.snd v v*(J.snd v v*J.th w w v)):=by simp[p,mul_assoc]
abbrev FF{o v w}(a:al o v J.F=0)W(e:al o w (J.p v w)=0)(n:MY o (J.snd v w)≠0):=let V:=J.th w v v;let Z:=MY o;(let h:=es<|J.z W 11 e;let H:=es<|J.e a;by simp[J.FA,J.td,J.tu,J.nm,map_add,map_sub,map_mul,map_ofNat]at h;rw[J.t w 5 6 _<|es<|J.x a,J.t w 3 8 _ H,J.t w 3 8 _ H]at h;simp[map_mul,H,show J.sf w 3 (J.snd v v)=V from rfl]at h;grind[mul_left_cancel₀,mul_ne_zero]:2*Z (J.sf w 5<|J.th v v v)*Z (J.snd v w)=3*(Z V)^2)
def SH v u:=let Z:=J.th v v u;2*(J.sf v 5 Z*J.snd v u)-3*(Z*Z)
def bU v u:=J.sf v 7<|J.sf v 5<|J.th v u u
lemma fW w v u:J.sf w 5 (J.th v v u)=J.sf v 5 (J.th v w u):=by rw[th,J.u w v 3,J.h v w u];rfl
abbrev o u v:=(by rw[J.fW,J.k v u v]:J.sf u 5 _=_)
variable{o v w u:V}{a b:Real}
theorem mA(h:al o v J.F=0)(e:w=u+a•v+b•J.m):MY o (J.snd v w)=MY o (J.snd v u):=by rw[J.c v w,e];simp[Jd,nc,SV,map_add,map_mul,es<|J.e h,J.c u v,MZ,add_zero]
theorem Ma(h:al o v J.F=0)(e:w=u+a•v+b•J.m):MY o (J.th w v v)=MY o (J.th v v u):=by simp[e,tA,tS,tv,map_add,map_mul,es<|J.x h,J.h u v,J.k v u v,MZ,add_zero]
abbrev Sz{D}f V(B:Bs J.F D o w)(s:_)(e:w=u+a•v+b•J.m)c n:=(by let h:=J.FF V B.1 (J.fZ f s c B)<|(J.mA V e).trans_ne n;rw[(by simp[e,sA,U,Z,map_add,map_mul,es<|J.z V 5<|J.x V,J.o u v,MZ,add_zero]:MY o _=MY o (J.sf v 5<|J.th v v u)),J.mA V e,J.Ma V e]at h;simp[SH,map_sub,map_mul,map_ofNat];linear_combination h:MY o (J.SH v u)=0)
abbrev BC{D}(f:Bn J.F D)h B(s:_)(e:w=u+a•v+b•J.m)c n T:=let K:=J.bU v u;show MY o K=0 by rw[<-(let V:=h;show MY o (J.sf w 7<|J.sf w 5<|J.th v v v)=MY o K by
 let h:MY o (J.sf v 7<|J.sf u 5<|J.th v v v)=0:=by rw[J.o];exact es<|J.z V 7<|J.z V 5 T
 rw[e];simp[sA,U,Z,td,(λv k a p=>(by simp only[sf,M,Du,dJ];ring:J.sf v k (C a*p)=C a*J.sf v k p)),map_add,map_mul,es<|J.z V 7<|J.z V 5<|J.x V,h,(by rw[J.u u v 5];exact h:MY o (J.sf u 7<|J.sf v 5<|J.th v v v)=0),(by rw[J.o,J.u u v 5,J.fW];rfl:J.sf u 7 (J.sf u 5<|J.th v v v)=K),MZ,add_zero])];exact(let g:=J.fZ f s c B;let i:=(J.mA h e).trans_ne n;let j:=(J.Ma h e).t<|es T;let a:=es<|J.z B.1 13<|J.z B.1 11 g;let b:=es<|J.e h;by simp[J.FA,J.td,J.tu,J.nm,map_add,map_sub,map_mul,map_ofNat]at a;rw[J.a w 5 6 _ (es<|J.x h)<|let H:=J.FF h B.1 g i;QG,J.a w 3 8 _ b j,J.a w 3 8 _ b j]at a;grind)
end Ch
end GK
namespace GK
open Polynomial
variable{p q H:Un}
lemma rN(d:q≠0)(e:yl p*q-p*yl q=0):∃c:Real,p=C c*q:=by
 let g:=gcd p q;let u:=p/g;let v:=q/g;let G:g≠0:=gcd_ne_zero_of_right d;let b:g*u=p:=EuclideanDomain.mul_div_cancel' G<|gcd_dvd_left p q;let a:g*v=q:=EuclideanDomain.mul_div_cancel' G<|gcd_dvd_right p q;let m:IsCoprime u v:=isCoprime_div_gcd_div_gcd d;let i:=m.wronskian_eq_zero_iff.1 (by rw[<-b,<-a,PV,PV]at e;rw[Polynomial.wronskian];apply mul_left_cancel₀<|pow_ne_zero 2 G;linear_combination-e);let V:=yN i.2;refine⟨u.coeff 0/v.coeff 0,?_⟩;rw[<-b,<-a];conv_lhs=>rw[yN i.1]
 conv_rhs=>rhs;rw[V]
 rw[mul_left_comm,<-map_mul,div_mul_cancel₀ _ QG]
def dd(H:Un)(k:Nat)(p:Un):Un:=H^2*yl p-(k:Un)*H*yl H*p
lemma dU H k p q:dd H k (p-q)=dd H k p-dd H k q:=by simp[dd,map_sub];ring
lemma Dp H k p:dd H k (p*H^k)=yl p*H^(k+2):=by cases k with
 |zero=>simp[dd,mul_comm]|succ k=>rw[dd,PV,yT,QQ,map_natCast,pow_succ H k];ring
theorem Dc(a:H≠0){k}(e:dd H k p=0):∃c:Real,p=C c*H^k:=by apply rN<|pow_ne_zero k a;apply mul_left_cancel₀<|pow_ne_zero 2 a;let h:=Dp H k 1;simp[one_mul,derivative_one,Mz,dd]at h e;linear_combination(H^k)*e-p*h
theorem dL(h:H≠0){k}(e:dd H (k+2) (dd H k p)=0):∃a b:Real,p=(C a*X+C b)*H^k:=let⟨a,A⟩:=Dc h e;let⟨b,B⟩:=Dc h (by rw[dU,A,Dp,yt,ya];ring:dd H k (p-C a*X*H^k)=_);QG
theorem dq(d:H≠0){k}(e:dd H (k+2+2) (dd H (k+2)<|dd H k p)=0):∃a b c:Real,p=(C a*X^2+C b*X+C c)*H^k:=let⟨a,b,A⟩:=dL d e;let z:=C (a/2)*X^2+C b*X;by grind[Dc d (by rw[dU,A,Dp,(by simp[z,map_add,yT,ya,pow_one,KN,map_ofNat];linear_combination X*(by rw[<-map_ofNat C 2,<-map_mul];congr 1;ring:(2:Un)*C (a/2)=C a):yl z=C a*X+C b),sub_self]:dd H k (p-z*H^k)=_)]
lemma dX H p k(a:Real):dd H k ((X-C a)*p)=(X-C a)*dd H k p+H^2*p:=by rw[dd,PV,map_sub,ya,derivative_C,dd];ring
theorem dh(d:H≠0)(f:dd H 1 p≠0)(g:2*dd H 5 (dd H 3<|dd H 1 p)*dd H 1 p=3*(dd H 3<|dd H 1 p)^2):∃a b c e:Real,a*e-b*c≠0/\C e*p-C b*H=X*(C a*H-C c*p)/\C a*H-C c*p≠0:=by
 let K:=dd H 1 p;by_cases j:dd H 3 K=0
 · let⟨a,b,P⟩:=dL d j;rw[pow_one]at P;let A:a≠0:=λh=>by subst a;simp at P;grind[dd,yt,qe]
   exact⟨a,b,0,1,by simpa,by rw[P,map_one,map_zero];ring,by simpa using mul_ne_zero (C_ne_zero.2 A) d⟩
 let v:=dd H 3 K;let⟨r,i⟩:∃a:Real,(X-C a)*v+2*K*H^2=0:=(by
  let R:=X*v+2*K*H^2;let w:yl R*v-R*yl v=0:=by simp[R,PV,map_add,ya,yT,pow_one,KN,map_ofNat,derivative_ofNat];grind[dd]
  grind[rN]);let T:=1+2;let⟨a,b,P⟩:=dL d (by
   rw[dX,(XD:3=1+2)];let D(a b:Un):dd H T (a+b)=dd H T a+dd H T b:=by simp[dd,map_add];ring
   rw[D,dX,(λH p k=>(by simp[dd,PV,yT,pow_one,map_ofNat,Dz,KN];ring:dd H (k+2) (H^2*p)=H^2*dd H k p))];linear_combination i:dd H 3 (dd H 1<|(X-C r)*p)=0);rw[pow_one]at P;let n:C a*H-C 1*p≠0:=λh=>by rw[map_one,one_mul,sub_eq_zero]at h;apply f;rw[<-h,dd,yt,qe];ring
 refine⟨a,b,1,-r,?_,?_,n⟩;intro h;apply n;apply mul_left_cancel₀<|X_sub_C_ne_zero r;rw[(XL:b=-a*r),map_mul,map_neg]at P;rw[map_one];linear_combination-P;rw[map_neg,map_one];linear_combination P
end GK
end Nr
end
