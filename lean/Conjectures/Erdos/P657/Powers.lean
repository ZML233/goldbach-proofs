import Conjectures.Erdos.P657.Distribution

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
namespace HL
section
open MS Pw Dk
variable{A B:Finset Complex}{p x y w:Complex}{m t i d l:Nat}{E:Bool}{V:Circle.Lb}{U:Finset Circle.Lb}{F:ℤ->Finset Circle.Lb}{μ:Complex->ℤ}
def o B(μ:Complex->ℤ):=K μ B
structure St(A B:Finset Complex)(μ:Complex->ℤ)(F:ℤ->Finset Circle.Lb)(l d:Nat):Prop where
 center:∀i,∀V∈F i,V.1∈A
 rV:∀i,∀V∈F i,0<V.2
 cJ:∀i x,#{V∈(F i)|V.1=x}<=d
 Dw:2<=l
 f:∀x∈B,l<=#{V∈(F<|μ x)|Circle.ps V x}
lemma dT B μ(p:Complex->Nat):(∑i∈o B μ,∑x∈Sh.SJ B μ i,p x)=∑x∈B,p x:=Vw (λ_ m=>QF _ m) p
abbrev po B μ:=by simpa using dT B μ<|λ_=>1
lemma St.iE(h:St A B μ F l d)i:#(F i)<=#A*d:=Mt.cB QP (h.center i)<|λx _=>h.cJ i x
def Y(U:Finset Circle.Lb)y:={u∈U|Circle.ps u y}
theorem Qa(L:2<=l)(P:∀y∈B,l<=#(Y U y)):#B*l^2<=4*#U^2:=by let p(x:Complex)(z:Circle.Lb×Circle.Lb):=Circle.ps z.1 x/\Circle.ps z.2 x;let T (x)(j:x∈B):l^2<=2*#(f0 (p x) U.offDiag):=(Nw (P _ j) 2).t<|le_trans (by rw[sq,QD];have:=nA #(Y U x) (L.t<|P _ j);omega)<|XZ<|fc (λz h=>let⟨s,G,n⟩:=XJ h;QH ⟨XK ⟨(Qk s).1,(Qk G).1,n⟩,(Qk s).2,(Qk G).2⟩:(d0<|Y U x)⊆f0 (p x) U.offDiag);let H(z)(h:z∈(d0 U)):#{x∈B|p x z}<=2:=Circle.tP (XJ h).2.2 QG;let e:=lower _ _ T;rw[<-VF,SW _ _ p]at e;refine e.t<|(XZ<|Ur _ _ H).t ?_;rw[sq,QD];omega
variable(h:St A B μ F l d)
include h
theorem St.b i(y)(m:y∈Sh.SJ B μ i):l<=#(Y (F i) y):=(ZB m)▸h.f _ (ZA m)
theorem St.pair:#B*l^2<=4*#(o B μ)*(#A*d)^2:=by let s (i)(_:i∈o B μ):#(Sh.SJ B μ i)*l^2<=4*(#A*d)^2:=(Qa h.Dw<|h.b i).t<|XZ<|ZQ<|h.iE i;let e:=Ur _ _ s;rw[<-Zl,po]at e;exact e.tq JR
def oa B μ(F:ℤ->Finset Circle.Lb)w E:=∑i∈o B μ,KL.nb w E (Sh.SJ B μ i) (F i)
end
section
open MS Pw Dk
variable{A B:Finset Complex}{L:Finset PC}{w:Complex}{n m t r W d l a:Nat}{E:Bool}{F:ℤ->Finset Circle.Lb}{μ:Complex->ℤ}
def first(W m a d:Nat):=W*(m*(a*d))
def z(W m a d t r:Nat):=m*d*(W^2*a^2)/(t^2*r^4)
def k W a t r:=W^3*a^2*(t*(2*r^7)+(2*r^7)^2)/t^3
def cS W m a d t r:=first W m a d+z W m a d t r+k W a t r
variable(h:St A B μ F l d)
include h
lemma St.Tf L:(∑i∈o B μ,pr (F i) L)<=#(o B μ)*(d*∑p∈A,#(AP L p)):=Ur _ _<|λi _=>(let a:Complex->Nat:=(λx=>#(AP L x));let b:=h.center i;let c:=h.cJ i;(by classical
 rw[T,<-Vw b];exact ft λy j=>let h(x)(G:x∈{x∈(F i)|QP x=y}):a (QP x)<=a y:=QG;(Ur _ _ h).t<|Zj<|c y:(∑x∈(F i),a (QP x))<=_))
theorem St.Fe(e:w≠0)(T:24<=t)(f:0<r)(O:#A<=n)(H:40000<=W)(s:lg n<=W)E:(∑i∈o B μ,Dk.Fe A B (Sh.SJ B μ i) (F i) w E t r)<=cS W #(o B μ) #A d t r:=by unfold Dk.Fe cS;rw[sS,sS,(λC B μ A t=>(by unfold PA qt;rw[YF];apply nN rfl;grind[Ha,aD,kF,dT]:(∑i∈o B μ,PA C A (Sh.SJ B μ i) (sT A B t) t)=qt C A B t))];refine NJ (NJ ((h.Tf _).t<|(XZ<|XZ<|(by rw[AI];let L:=tJ A B t;rcases L.eN with H|h;grind[tJ];let⟨l,i,e⟩:=Ux L (mK A) h;let⟨_,j,f⟩:=Qk i;let d:=rL (XO:12<=mK A l) (λ_ m=>lW<|ZA<|show _∈L from m) e;nlinarith:_<=_).t<|Zj (XO:4612<=W)).tq<|by unfold HL.first;ring)<|let a:=s;by
 rw[HL.z,JN bP];let L:=sT A B t;let s (i)(_:i∈o B μ):CV (F i) L r*r^4<=pr (F i) L:=by unfold CV pr;rw[Zl];exact ft λ_ _=>Nat.div_mul_le_self ..
 let e:=ft s;rw[<-Zl]at e;rw[mul_comm<|t^2,<-mul_assoc];exact(Zj<|e.t<|h.Tf L).t<|(le_of_eq JR).t<|XZ (by rw[AI,sq,mul_assoc];refine(XZ ?_).t<|SK A B T O H a;rw[VF];exact ft λl d=>(Zj (ZB d).1).tq JR:t^2*(∑p∈A,#(AP (sT A B t) p))<=_)) ?_;rw[k,JN bP,mul_comm];let J:=2*r^7;let b:=λx X=>Mw (Z w E (sT A B t) x r<|ix w E (sT A B t) x r X) r X;let c:(∀p d,#(b p d)<=J):=λ_ _=>mZ f (ay e f ..) _;let D (l)(m:l∈sT A B t):t^2*Ha b A B t l<=4612*(t*J+J^2)*(mK A l)^2:=(by exact(XZ<|ft (s:=aD b A B l t)<|λy _=>tC b A l y).t<|let c:#(Ad b A l)<=mK A l*J:=UL.trans<|Ur _ _<|λp _=>Xd.trans<|YE.t<|c p l.1;(RI XO (λ_ m=>by let⟨p,P,m⟩:=Xj m;exact ZK m λh c=>LG _ (Qk c).2) ZS<|λy m=>(Qk m).2.t<|tC ..).t XG:_<=4*t^2*(mK A l*J)+4608*(mK A l*J)^2).t<|YY (NU (t*mK A l*J) (ZB m).1) (zl<|mK A l^2*J^2)<|zl<|t*J*mK A l^2;let e:=NU t<|ft D;rw[<-VF,<-VF,mul_left_comm t<|4612*_] at e;unfold qt;rw[(JR:t^3=t*t^2),mul_assoc];exact e.t<|(XZ<|SK A B T O H s).t<|(le_of_eq JR).t<|Zj<|Zj<|(Zj (XO:4612<=W)).tq (pow_succ' W 2).s
end
open MS Pw Dk
variable{A B:Finset Complex}{k n m t r W d l a b:Nat}{F:ℤ->Finset Circle.Lb}{μ:Complex->ℤ}
def Bn W a b m d l t r k:=t*k^2*(b*l)<=18*t*k^2*cS W m a d t r+3840*t^2*b*k^3+640*m*(a*d)^2
variable(h:St A B μ F l d)
include h
lemma St.bound(T:24<=t)(R:0<r)(K:0<k)(S:#A<=n)(q:40000<=W)(L:lg n<=W):Bn W #A #B #(o B μ) d l t r k:=by let I:=o B μ;let⟨v,s,p,j⟩:=Circle.CT (b0 I F) B;let b:=Sh.SJ B μ;let C:=oa B μ F v;let Q:=#B*l;let⟨J,g⟩:∃J,Q<=2*C J:=(by
 let O(i)(_:i∈o B μ):#(b i)*l<=KL.nb v true (b i) (F i)+KL.nb v false (b i) (F i):=by let s:=lower _ _<|h.b i;unfold Y at s;rw[SW ..]at s;unfold KL.nb;rw[<-sS];refine s.t<|ft ?_;intro V _;refine le_trans (w ?_) YG;intro x G;let⟨G,P⟩:=Qk G;exact ZF.2<|(Circle.ME P v).imp (λm=>QH ⟨G,m⟩)<|λm=>QH ⟨G,m⟩
 let s:=ft O;rw[<-Zl,po,sS]at s;change Q<=C true+C false at s;by_cases e:Q<=2*C true;exact⟨true,e⟩;exact⟨false,XO⟩);let H(i)(M:i∈I):=KL.BM s (p.mono (KF ..:(b i:Set Complex)⊆B)) (KL.GS j QG YD) (h.center i) (h.rV i) YD (XO:0<t) K r J;let f i:=Dk.Fe A B (b i) (F i) v J t r;let c:=cS W #I #A d t r;change t*k^2*Q<=18*t*k^2*c+3840*t^2*#B*k^3+640*#I*(#A*d)^2;linarith only[by let e:=ft H;simp[sS,<-Zl,<-VF] at e;change t*k^2*C J<=t*k^2*(5*(∑i∈I,f i)+4*∑i∈I,#(F i))+1920*t^2*(∑i∈o B μ,#(b i))*k^3+320*∑i∈I,#(F i)^2 at e;rwa[po] at e,NU (t*k^2) g,NU (t*k^2)<|h.Fe s T R S q L J,NU (t*k^2) (by exact(Ur I _<|λi _=>h.iE i).t<|(NI _ (XO:0<W)).t<|(VN ..).t<|VN ..:_<=c),(Ur I _<|λi _=>Nw (h.iE i) 2)]
end HL
namespace JS
open Br
variable{n W u q H a b m d l t r k i:Nat}
structure M(n W u q H a b m d l:Nat):Prop extends Ck.SC n W u q H where
 mp:0< m
 bp:0<b
 lp:0<l
 p:q*a<=W*n
 X:l<=a
 RX:q^2*d<=W*n
 h:m<=25*q^2
 lB:m*l<=W^40*n
 mY:n^4<=W^2*q^3*b*l^3
 pair:b*l^2<=4*m*(a*d)^2
structure x(W m q t:Nat):Prop where
 rH:24<=t
 hi:W^20*m*t<=q^3
 lo:q^3<=W^21*m*t
 Wi:q<=W^22*t
structure Wn(n W q r:Nat):Prop where
 pos:0<r
 lo:W^300*n<=q^5*r^4
 hi:q^5*r^4<=W^301*n
theorem wd(h:Ck.SC n W u q H):∃r,Wn n W q r:=by
 let L:=W^300*n;let z:=h.np;let w:=h.wp;let s:0<L:=by positivity
 let c:∃r:Nat,L<=q^5*r^4:=ZG L<|(YW XD).t<|NI _<|pow_pos h.qp _;let r:=DZ c;let f:L<=q^5*r^4:=yi c;let p:0<r:=Nf λe=>by rw[e]at f;simp at f;omega
 exact⟨r,p,f,(by by_cases j:r=1;simpa[j,one_pow,mul_one]using((NW h.qp XO).t<|(NQ _<|pow_pos h.up 1000).t<|(bu h).t<|NI _<|pow_pos w 300).t XO;exact(XZ<|Nw (XO:r<=2*(r-1)) 4).t<|(le_of_eq JR).t<|XZ (lt_of_not_ge<|aF c (XO:r-1<r)).le:q^5*r^4<=16*L).t<|(Zj<|Br.tY h 16).tq<|by ring⟩
lemma M.Lv(h:M n W u q H a b m d l):∃t,x W m q t:=by
 let w:=h.wp;let p:=h.mp;let⟨s,z,c,e⟩:=bG bP (by calc _<=q*q^2:=ZY (Zj<|XZ h.h)<|Zj<|(U h.toSC 600 20 21).t<|bQ h.toSC 21
   _=_:=JR:W^20*m*24<=q^3);let V:=24*s;let f:q^3<=W^21*m*V:=e.t<|(le_of_eq JR).t<|Zj<|Zj<|U h.toSC 2 20 21;refine⟨V,XO,by rwa[<-mul_assoc],f,?_⟩;apply YU<|pow_pos h.qp 2;calc _<=25*W^21*(q^2*V):=ZZ<|le_trans f<|ZT<|ZU h.h
  _<=_:=Zj<|U h.toSC 25 21 22
  _=_:=JR
structure Z(l W t k:Nat):Prop where
 pos:0<k
 hi:W^4*t*k<=l
 lo:l<=2*(W^4*t)*k
lemma x.pos(h:x W m q t):0<t:=Zz h.rH
section
variable(h:M n W u q H a b m d l)
include h
section
variable(j:x W m q t)
include j
theorem M.Kc:W^14*t*m*(a*d)^2<=b*l^3:=by apply YU<|NX (pow_pos h.wp 2)<|pow_pos h.qp 6;exact ZX<|ZY ((ZU<|Nw (NB h.p h.RX) 2:W^16*m*t*(q*a*(q^2*d))^2<=_))<|(NB j.hi h.mY).tq JR
lemma M.Ra:∃k,Z l W t k:=let⟨k,K,c,e⟩:=bG (NX (pow_pos h.wp _) j.pos)<|NN (ZW<|le_trans (ZY (ZU h.pair)<|ZT<|ZT<|ZT<|U h.toSC 4 4 14)<|h.Kc j)<|NX h.bp<|pow_pos h.lp 2;⟨k,K,c,e⟩
end
lemma M.first:144*HL.first W m a d<=b*l:=by apply YU<|pow_pos h.wp 46;rw[<-mul_assoc,mul_comm<|W^46];exact(Zj<|(U h.toSC 144 46 47).t<|bQ h.toSC 47).t<|by apply YV<|NX (pow_pos h.qp 3)<|pow_pos h.lp 2;calc _=W*(m*l)*(q*a)*(q^2*d)*(q*l):=by rw[HL.first];ring
 _<=_:=le_trans (NB (NB (NB (XZ h.lB) h.p) h.RX)<|(XZ h.X).t h.p)<|ZZ (ZU h.mY:W^44*n^4<=_)
theorem M.Ss:q*a^2<=W^6*(b*l):=by apply YV<|NX (pow_pos h.qp 3)<|pow_pos h.lp 2;calc _<=(W*n)^2*(W*n)^2:=ZX<|NB (ZQ h.p)<|ZQ<|(ZU h.X).t h.p
 _<=_:=ZZ (ZU h.mY:W^4*n^4<=_)
variable(j:x W m q t)
include j
theorem M.y:n^2*q^3<=W^124*(b*l)*t^2:=by apply YU<|pow_pos h.np 2;calc _<=W^2*(b*l)*(q^3*l)^2:=ZZ (ZU h.mY:q^3*n^4<=_)
 _<=_:=ZW<|ZU<|Nw ((Zj j.lo).t<|(le_of_eq JR).t<|(NU (W^21*t) h.lB).tq JR:q^3*l<=W^61*n*t) 2
lemma M.z(e:Wn n W q r):144*HL.z W m a d t r<=b*l:=by let J:=HL.z W m a d t r;let Z:=q^2*(J*(t^2*r^4));let f:=h.np;let w:=h.wp;let p:=j.pos;apply YU (bP:0<W^130*n*t^2);calc _=144*W^130*n*(t^2*J):=by ring
 _<=_:=Zj<|Zj<|U h.toSC 144 130 300
 _<=_:=Zj e.lo
 _=q^3*Z:=JR
 _<=_:=XZ (by apply YU<|pow_pos h.qp 2;calc _<=_:=XZ<|XZ<|Nat.div_mul_le_self ..
  _=W^2*m*(q^2*d)*(q*a)^2:=JR
  _<=_:=NB (NB (XZ h.h) h.RX)<|ZQ h.p
  _=25*W^5*(q^2*n^3):=JR
  _<=_:=Zj<|U h.toSC 25 5 6
  _=_:=JR:Z<=W^6*n^3)
 _=W^6*n*(n^2*q^3):=JR
 _<=_:=XZ<|h.y j
 _=_:=JR
end
theorem Jc(h:Ck.SC n W u q H)i(c:i<100000:=by decide):W^i<q:=(pow_lt_pow_right₀ (show 1<W from Br.tY h 2) c).te<|bQ h 100000
variable(h:M n W u q H a b m d l)
include h
variable(w:x W m q t)
include w
theorem M.j(g:Wn n W q r)(K:Z l W t k)(x:HL.Bn W a b m d l t r k):False:=by
 let T:=2*r^7;let f:t^3*(b*l)<=72*(W^3*a^2*(t*T+T^2)):=(by
  let e:b*l<=36*HL.cS W m a d t r:=(let V:=t*k^2*(b*l);let c:4*(3840*t^2*b*k^3)<=V:=by calc _=t*k^2*b*(15360*t*k):=JR
    _<=t*k^2*b*(W^4*t*k):=XZ<|Zj<|Zj<|(Br.tY h.toSC 15360).t<|YW XD
    _<=_:=(XZ K.hi).tq<|by ring
   let Y:4*(640*m*(a*d)^2)<=V:=by apply YU<|NX (pow_pos h.wp 14) w.pos;calc _=2560*(W^14*t*m*(a*d)^2):=JR
    _<=_:=XZ<|h.Kc w
    _=2560*b*l*l^2:=JR
    _<=_:=XZ<|Nw K.lo 2
    _=10240*W^8*t*V:=by ring
    _<=_:=Zj<|Zj<|U h.toSC 10240 8 14
   by unfold V at c Y;unfold HL.Bn at x;apply YU<|NX w.pos<|pow_pos K.pos 2;exact YY c Y x);unfold HL.cS at e;let c:b*l<=72*HL.k W a t r:=YY e h.first<|h.z w g;unfold HL.k at c;exact(XZ c).t<|(le_of_eq JR).t<|NU 72<|Nat.div_mul_le_self _<|t^3);let J:=T;let P:=w.pos;rcases le_total J t with e|e;apply(Jc h.toSC 10).ng;apply YV<|pow_pos (h.lp.te h.X) 2;exact h.Ss.t<|(XZ<|NN ((mul_comm ..).le.trans (ZW<|le_trans (ZY (NI _ P) f)<|(by gcongr:_<=72*(W^3*a^2*(t*t+t^2))):t^2*(b*l)<=144*W^3*a^2*t^2))<|pow_pos P _).t<|(le_of_eq JR).t<|Zj<|U h.toSC 144 9 10;apply(let i:=h.toSC;λ(e:q^6<=W^152*r^14)=>by apply(Jc i 7373).ng;apply YV<|pow_pos i.qp 140;calc _=(q^47)^3:=JR
   _<=_:=Nw (by calc _=q^35*(q^6)^2:=JR
    _<=_:=XZ<|Nw e 2
    _=W^304*(q^5*r^4)^7:=JR
    _<=_:=XZ<|Nw g.hi 7
    _=_:=JR:_<=W^2411*n^7) 3
   _=W^7233*(n^3)^7:=JR
   _<=_:=XZ<|Nw i.o 7
   _=W^7233*(2*q)^140:=JR
   _<=_:=XZ<|Nw (nA q<|Br.tY i 2) 140
   _=_:=JR);rw[pow_succ q 5];exact(XZ w.Wi).t<|(le_of_eq JR).t
  <|(NU (W^22) (by apply YU<|pow_pos h.np 2;calc _=n^2*q^3*(q^2*t):=JR
     _<=_:=Zj<|h.y w
     _=W^124*q^2*(t^3*(b*l)):=JR
     _<=_:=XZ f
     _<=_:=XZ<|XZ<|XZ<|NZ (Zj e) _
     _=576*W^127*r^14*(q*a)^2:=by ring
     _<=_:=XZ<|Nw h.p 2
     _=576*W^129*(n^2*r^14):=JR
     _<=_:=Zj<|U h.toSC 576 129 130
     _=_:=JR:q^5*t<=W^130*r^14)).tq JR
end JS
namespace Jt
variable{n W u q H t i T p:Nat}
def PW:Nat:=10^24
def mS n:=2^(xo 2 (n^3)/20)
structure Sa(n q:Nat):Prop where
 h:∃j:Nat,q=2^j
 s:q^20<=n^3
 o:n^3<=(2*q)^20
theorem dY(h:0<n):Sa n<|mS n:=⟨⟨(xo 2<|n^3)/20,rfl⟩,by rw[mS,<-pow_mul];exact(NW bP QG).t<|Zp _ (pow_pos h _).ne',by rw[mS,<-pow_succ',<-pow_mul];exact(NV XO _).le.trans<|NW bP XO⟩
lemma Sa.root(h:Sa n q):∃p,0<p/\q<=p^2/\p^2<=4*q:=by obtain⟨j,rfl⟩:=h.h;exact⟨2^(j/2+1),ZS,by rw[<-pow_mul];exact NW ZS XO,by rw[<-pow_mul,(XD:4=2^2),<-pow_add];exact NW ZS XO⟩
theorem Sa.Wi(h:Sa n q)(e:2<=T)(c:T^PW<=n)i(a:20*(i+1)<=PW:=by decide):T^i<=q:=by apply YU (XD:0<2);apply(NK (XD:20≠0)).1;exact le_trans (le_trans (le_trans (le_trans (ZQ<|Zj e)<|le_of_eq<|by rw[<-pow_succ',<-pow_mul,xu 20])<|(NW XO a).t c)<|YW ZS) h.o
theorem hE(_o:0<n)(P:0<u)(f:0<q)(e:u*q<=n):∃H,n<=u*q*H/\u*q*H<=2*n:=let⟨k,g,h,c⟩:=Br.bG bP e;⟨2*k,c.tq JR,QG⟩
lemma Sa.pos(h:Sa n q):0<q:=by obtain⟨j,rfl⟩:=h.h;simp
lemma Ri(h:Ck.SC n W u q H)(P:p^2<=4*q):(p*u)^1300<=n^99:=by apply(NK (XD:2≠0)).1;calc _=(p^2*u^2)^1300:=by rw[<-mul_pow,pow_right_comm]
 _<=_:=pow_le_pow_left₀ (by positivity) (nA (u^2) P) 1300
 _=(q^20)^65*(4*u^2)^1300:=by rw[mul_comm 4 q,mul_assoc,mul_pow,←pow_mul,show 20*65=1300 by decide]
 _<=_:=NB (Nw h.s 65)<|let z:4*u^2<=u^3:=(Zj<|(Br.tY h 4).t h.b).tq (pow_succ' u 2).s;(pow_le_pow_left₀ (by positivity) z 1300).t<|(pow_mul u 3 1300).ge.t<|(pow_le_pow_right₀ (show 1<=u from h.up) (by decide:3*1300<=100000)).t<|h.PW.t<|(YW (XD:6≠0)).t<|(NQ _<|pow_pos h.up 1000).t<|Br.bu h
 _=n^(3*65+1):=by rw[<-pow_mul,<-pow_succ]
 _<=_:=by rw[<-pow_mul];exact NW h.np XD
end Jt
namespace Gr
variable{ι α I:Type}{P X Y:Finset Complex}{D:Finset Real}{F:Finset PC}{n C T d M b t h k R:Nat}
open Lb
lemma pj{S}[DecidableEq α]{f}(w:#S<=n)(K:#(i0 f S)<=M)(u:0<M):∃g:ι->α×Nat,(∀x,(g x).1=f x)/\#(i0 g S)<=2*M/\∀z,#{x∈S|g x=z}<=n/M+1:=by
  let V(y):={x∈S|f x=y};let l:=n/M+1;let r(y)(x):=if h:x∈V y then((V y).equivFin ⟨x,h⟩).1 else 0;let g(x):=(f x,r (f x) x/l);let J:0<l:=EU _;refine⟨g,λ_=>rfl,?_,?_⟩
  · let H:(i0 g S)⊆i0 (λz=>(z.1,z.2)) ((i0 f S).sigma<|λy=>fC<|#(V y)/l+1):=λz a=>ZK a λx O=>have Q:x∈V (f x):=QH<|ZJ O rfl;QK ⟨⟨f x,r (f x) x/l⟩,Zt.2
        ⟨QF f O,XQ<|ZN<|Nat.div_le_div_right<|by simp[r,Q]⟩,rfl⟩;refine(fc H).t<|Xd.trans ?_;rw[xi];simp[Yc,sS,Fq,mul_one]
    rw[two_mul];exact NJ (by apply YV J;rw[Zl];exact(ft<|λy _=>Nat.div_mul_le_self #(V y) l).t<|(Vq f S).ge.t<|w.t (qv _ u).le) K
  exact λ⟨y,z⟩=>(Fo (λx=>r y x % l)
      (λx _=>XQ<|Nat.mod_lt _ J) λx O c G B=>let⟨O,Z⟩:=Qk O;let⟨G,p⟩:=Qk G;have o:=Prod.mk.inj Z;have A:=Prod.mk.inj p;have U:x∈V y:=QH<|ZJ O o.1;have e:c∈V y:=QH<|ZJ G A.1;have H:=by let h:=o.2;let q:=A.2;rw[o.1] at h;rw[A.1] at q;exact(Nat.div_add_mod ..).s.t ((congrArg₂ (·+·)
        (congrArg (l*·)<|h.t q.s) B).t<|Nat.div_add_mod ..)
    by simp[r,dite_eq_left U,dite_eq_left e] at H;exact congrArg Subtype.val<|(V y).equivFin.j<|VH H).t (Yc _).le
def BF P n b:=∀s:Nat,0<s->s^16<=n->∀L⊆P×ˢ P,s^2*#L<=4*n^2->s^3*(#(br L)+#L)<=b*n^3
section
variable[DecidableEq α][DecidableEq I]{f:Complex->α}{g:Complex->I}
def Lq(F:Finset PC)(f:Complex->α)(g:Complex->I)k:=∀U⊆F,(∀i∈U,∀j∈U,f i.1=f j.1/\g i.2=g j.2)->#(K Sq U)<=k
theorem oM(h:∀z,#{x∈X|f x=z}<=n/M+1)(A:#X<=n)(O:M<=n):M*#(sM X f)<=2*n^2:=let o:#(sM X f)<=#X*(n/M+1):=cB QP (λ_ Z=>(QV (Qk Z).1).1) λz _=>(Fo UP (by intro t l;grind[Qk (Qk l).1])<|λ_ a _ b e=>QG).t<|h<|f z;(XZ o).t<|(le_of_eq JR).t<|(NB A (by rw[mul_add,mul_one];have:=Uv n M;omega:M*(n/M+1)<=2*n)).tq JR
end
def DC P n b:=∀{α I:Type}[DecidableEq α][DecidableEq I]{M k:Nat}{X Y:Finset Complex}{f:Complex->α}{g:Complex->I}{F:Finset PC},0<M->M^16<=n->X⊆P->Y⊆P->#(K f X)<=M->#(K g Y)<=M->F⊆X×ˢ Y->Lq F f g k->#F^4<=b^2*M*n^6*k^2
theorem ob(r:BF P n b)(m:#P=n):DC P n<|64*b:=by
 intro α I hα hβ M k X Y f g F A B O S N hg J hl;let x:=(fc O).tq m;let y:=(fc S).tq m;let⟨c,V,o,uf⟩:=pj x N A;let⟨p,Q,z,ug⟩:=pj y hg A;let l:=(YW ZS).t B;let L:=sM X c∪sM Y p;let G:M*#L<=4*n^2:=le_trans (XZ YG)<|by rw[mul_add];exact(NJ (oM uf x l)<|oM ug y l).tq JR
 let s:=M.sqrt;let hv:=qP.2 A;let Z:s^2<=M:=qL _;let W:M<=4*s^2:=(Zq M).le.trans jN;let hr:=r s hv ((ZQ<|Nat.sqrt_le_self _).t B) L (DK (YD.t XG)<|YD.t XG)<|(Zj Z).t G;let q:Lq F c p k:=λU h K=>hl U h λi H j hj=>let⟨a,b⟩:=K i H j hj;QG;let h:#F^2<=(64*b)*s*n^3*k:=ZW<|ZY (le_trans ((by
  refine(Ho F<|rF c p).t<|NB ?_ ?_;rw[<-Fa];exact cB QP (by intro z G;obtain⟨i,H,rfl⟩:=QJ G;let u:=QV<|J H;exact Xa ⟨QF _ u.1,QF _ u.2⟩) λw _=>let U:={i∈F|(rF c p i).1=w};le_trans (Fo UP (by intro t q;obtain⟨i,H,rfl⟩:=QJ (Qk q).1;exact QF Sq (QG))<|λ_ a _ b e=>QG)<|q U YD<|λi H j o=>Prod.mk.inj<|(Qk H).2.t (Qk o).2.s;let L:=sM X c∪sM Y p;refine le_trans (fc (t:=br L∪L.diag) ?_)<|YG|>.trans (by rw[diag_card]);intro t x;obtain⟨⟨i,j⟩,q,rfl⟩:=QJ x;let⟨q,(e:rF c p i=rF c p j)⟩:=Qk q;let⟨u,v⟩:=QV<|J (QV q).1;let⟨O,V⟩:=QV<|J (QV q).2;simp only[rF,Prod.mk.injEq] at e;have A:(i.1,j.1)∈L:=Vf _<|ZD (ZL u O) e.1.1;rcases eq_or_ne (i.1,j.1) (i.2,j.2) with l|l;exact FR _<|mem_diag.2 ⟨A,l⟩;exact Vf _<|ZD (XK ⟨A,(FR _<|QH ⟨ZL v V,e.1.2⟩),l⟩) e.2))<|(ZT<|ZT<|NB (o.t<|ZU W)<|z.t<|ZU W:_<=(2*(4*s^2))*(2*(4*s^2))*k*(#(br L)+#L)))<|(ZU hr:_<=64*s*k*(b*n^3));exact le_trans ((ZZ<|Nw h 2:_<=(64*b)^2*s^2*n^6*k^2)) XG
structure bE(P:Finset Complex)(D:Finset Real)(n T:Nat):Prop extends Dt P D n T where
 bg:1000<=T
 e:lg n+1<=T
 i:DC P n T
theorem TB(p:Dt P D n C)(h:DC P n b)(S:1000<=T)(O:lg n+1<=T)(G:C<=T)(H:b<=T):bE P D n T:=by refine⟨⟨p.iE,p.cQ,p.pos,p.ma.t<|Zj G,p.d⟩,S,O,?_⟩;intro _ _ _ _ _ _ _ _ _ _ _ f g l o x y z A;exact(h f g l o x y z A).t XG
abbrev bE.u(h:bE P D n T)(f:T<=R):=TB h.toDt h.i (h.bg.t f) (h.e.t f) f f
theorem bE.Z(h:bE P D n T):0<T:=Zz h.bg
lemma bE.card(h:bE P D n T)(x:X⊆P):#X<=n:=(w x).tq h.iE
def pr C n:=10^12*lg n+C
theorem iT{V}(h:∀i∈V,∀j∈V,i<=j+(k:ℤ)):#V<=k+1:=by rcases V.eN with f|f;simp[f];let a:=V.min' f;exact(w (λi H=>QI.2 ⟨ks _ _ H,h i H a<|gF ..⟩:V⊆Icc a (a+k))).t<|by rw[IQ];omega
abbrev gN{x y}(h:x-y<=(k:Real)):=let l:=IH y;let g:=IJ x;Int.le_of_lt_add_one<|by exact_mod_cast(XL:(⌊x⌋:Real)<⌊y⌋+(k:Real)+1)
variable[DecidableEq α][DecidableEq I]{f:Complex->α}{g:Complex->I}{π:Real->ℤ}
def vL D(π:Real->ℤ)z:=#{t∈D|π t=z}
def Rp(X Y:Finset Complex)(f:Complex->α)(g:Complex->I)(π:Real->ℤ)(R:Nat):=∀i∈X×ˢ Y,∀j∈X×ˢ Y,f i.1=f j.1->g i.2=g j.2->π (Sq i)<=π (Sq j)+(R:ℤ)
abbrev bE.V(h:bE P D n T)(j:0<M)(w:M^16<=n)(o:X⊆P)(c:Y⊆P)B K(hw:Rp X Y f g π R)(W:R+1<=T)(S:F⊆X×ˢ Y)(q:∀i∈F,d^4*T^4*M*vL D π (π<|Sq i)^2<=n^2):=show d*#F<=n^2 by
 rcases F.eN with l|l;simp[l];let⟨i,Z,m⟩:=Qx F (λi=>vL D π<|π<|Sq i) l;let k:=vL D π<|π<|Sq i;let e:Lq F f g<|T*k:=λU H J=>by refine(cB π (λx o=>QF π o) ?_).t<|nA k<|(by refine iT λx G y O=>?_;apply ZK G;intro x o;apply ZK O;intro y c;apply ZK o;intro u A;apply ZK c;intro v p;exact hw u QG v QG QG QG:_<=_).t W;intro z r;apply ZK r;intro v q;apply ZK q;intro u A;exact(fc<|UF _<|λx hx'=>ZK hx' λu A=>let a:=QV<|S<|H A;h.cQ _ (o a.1) _<|c a.2).t<|m u<|H A
 apply(NK (XD:4≠0)).1;exact le_trans (le_of_eq<|mul_pow ..)<|ZW<|ZY (ZU<|h.i j w o c B K S e)<|(ZT<|q i Z:_<=n^2*n^6)
end Gr
namespace Gl
variable{M κ α:Type}{P X Y:Finset Complex}{D:Finset Real}{F:Finset PC}{n C T r d m a b h k i:Nat}{v:Complex}
open Gr
section
variable[DecidableEq α][DecidableEq κ]
theorem wg{v:α->Nat}{S}{O}f(g:M->Finset κ)(J:∀i∈S,g i⊆O)(G:∀d∈O,#(K f {i∈S|d∈g i})<=m)(V:∀i∈S,v (f i)<=#(g i)):(∑a∈K f S,v a)<=#O*m:=let Z:=b0 S<|λi=>{f i}×ˢ g i;let H(z:α×κ):z∈Z↔∃i∈S,f i=z.1/\z.2∈g i:=by simp only[Z,DU,fp,jg,eq_comm]
 le_trans (b:=#Z) (let q(a)(A:a∈K f S):v a<=#{z∈Z|z.1=a}:=by apply ZK A;exact λi c=>(V i c).t<|Fo (λd=>(f i,d)) (λd l=>QH QG) ZS
  let y:=ft q;by rw[fF]at y;exact y.t YE)<|cB UP (λz o=>QG) λd l=>(Fo QP (λz o=>QA)<|λ_ a _ b e=>QG).t<|G d l
abbrev mq{S:Finset M}{O:Finset κ}(f:M->α)(g:M->Finset κ)x(l:∀d∈O,#(K f {i∈S|d∈g i})<=m)o:=by simpa using wg (v:=λ_=>k) f g x l o
def rd(X:Finset Complex)z:=K (λx=>‖x-z‖) X
lemma rC(c:Pp P)(x:X⊆P){z}(f:z∈P):#(rd X z)=#X:=Fj<|λ_ m _ e=>QA
theorem Rs(h:Dt P D n C)(f:X⊆P){z}(g:z∈P):rd X z⊆D:=Yg.2<|λ_x m=>h.cQ _ (f m) z g
abbrev CO{A:Finset M}{f:M->Real}(h:∀x∈A,∀y∈A,f x-f y<=(k:Real)):=iT λi c j g=>by obtain⟨x,l,rfl⟩:=QJ c;obtain⟨y,o,rfl⟩:=QJ g;exact gN<|h _ l _ o
lemma fL{a b:Real}(h:⌊a⌋=⌊b⌋):a-b<=1:=by have:=IH a;grind[IJ]
end
def NR(X:Finset Complex)(c:Complex->Complex->Real)r:=∀x∈X,∀y∈X,c x y<=r
def Bs X c n T r:=∃A⊆X,n<=T*#A/\NR A c r
lemma Bs.up{c}{a b}(h:Bs X c n T a)(g:a<=b):Bs X c n T b:=let⟨A,f,l,S⟩:=h;⟨A,f,l,λ_x m _y n=>(S _ m _ n).t g⟩
lemma first c(f:n<=T*#X):∃r:Real,0<=r/\Bs X c n T r/\∀t:Real,0<=t->Bs X c n T t->r<=t:=by let V(A:Finset Complex):=nI (0:Real)<|K (λp=>c p.1 p.2)<|A×ˢ A;let d(A:Finset Complex):=(V A).max'<|insert_nonempty ..;let⟨A,l,G⟩:=Ux {A∈X.powerset|n<=T*#A} d<|ZG X QG;refine⟨d A,le_max' _ _<|Yr ..,⟨A,Zw.1<|ZA l,(Qk l).2,λx j y L=>le_max' (V A) _<|Ym.2<|.inr<|QK ⟨(x,y),QG,rfl⟩⟩,?_⟩;intro t J⟨B,o,f,S⟩;refine(G B QG).t ?_;apply max'_le;intro z Z;rcases Ym.1 Z with rfl|g;exact J;obtain⟨⟨x,y⟩,h,rfl⟩:=QJ g;exact S _ QG _ QG
def p(f:Complex->Real)x y:=f x-f y
def TD(f:Complex->Real)(x:Complex):ℤ:=⌊f x⌋
def Lk(X Y:Finset Complex)(f g:Complex->Real)(φ:Real->Real):=∀x∈X,∀y∈Y,|φ ‖x-y‖-f x-g y|<=2
variable{f g:Complex->Real}{φ:Real->Real}
lemma Lk.symm(h:Lk X Y f g φ):Lk Y X g f φ:=λy o x l=>by rw[norm_sub_rev,sub_right_comm];exact h x l y o
theorem Lk.lB(h:Lk X Y f g φ)(c:bE P D n T)(q:X⊆P)(S:Y⊆P)(U:0<n)(K:Bs Y (p g) n (T^64) 2):#(i0 (TD f) X)<=T^66:=by
 let⟨A,V,Q,R⟩:=K;let L:#(i0 (TD f) X)*#A<=#D*7:=by refine(mq (TD f) (rd A) (λ_ e=>Rs c.toDt (V.t S)<|q e) (?_)<|λ_ e=>(rC c.toDt.d (V.t S)<|q e).ge);intro d _;refine CO λx l z o=>?_;let⟨y,S,e⟩:=QJ (Qk l).2;let⟨w,Z,J⟩:=QJ (Qk o).2;let l:=(Xm<|h x (Qk l).1 y<|V S).1;let o:=(Xm<|h z (Qk o).1 w<|V Z).2;rw[norm_sub_rev,e]at l;rw[norm_sub_rev,J]at o;simp;let j:=R w Z y S;rw[p]at j;linarith
 apply YV U;exact ZW<|le_trans (XZ Q)<|(ZX<|(ZU L).t<|by gcongr;exact c.ma;have:=c.bg;omega:_<=T^64*(T*n*T))
def ik(φ:Real->Real)(i:PC):ℤ:=⌊φ<|Sq i⌋
theorem Lk.Ss(h:Lk X Y f g φ)(Z:#Y<=n)(W:∀z,T^64*#{x∈X|TD f x=z}<=n)(q:F⊆X×ˢ Y)(U:∀i∈F,∀j∈F,ik φ i=ik φ j):T^64*#F<=6*n^2:=by
 refine(Wr.ch UP QG ?_).t<|(nA (6*n) Z).tq JR;intro y _;let a(i:PC):=TD f i.1;let R:#(K a<|{i∈F|i.2=y})<=6:=by refine CO λi c j J=>?_;let L:=Qk c;let⟨B,Q⟩:=Qk J;let l:=QV<|q L.1;let A:=QV<|q B;let o:=(Xm<|h _ l.1 _ l.2).1;let w:=(Xm<|h _ A.1 _ A.2).2;let H:φ ‖i.1-i.2‖-φ ‖j.1-j.2‖<=1:=fL<|U i L.1 j B;rw[L.2]at o H;rw[Q]at w H;norm_num;linarith
 exact le_trans (Wr.ch a QG λz _=>(XZ<|Fo QP (λi c=>let⟨m,e⟩:=Qk c;QG) λi c j J u=>QG).t<|W z)<|Zj R
theorem Hv{I}{π}(h:∀z∈I,n<=d*vL D π z):#I*n<=d*#D:=by let l:=lower _ _ h;unfold vL at l;rw[<-VF,fF]at l;exact l.t<|XZ YE
theorem Lk.e(h:Lk X Y f g φ)(c:bE P D n T)(V:X⊆P)(A:Y⊆P)(Q:T^1056<=n)(J:n<=T*#X)(K:n<=T*#Y)(R:Bs X (p f) n (T^64) 2)(U:Bs Y (p g) n (T^64) 2):Bs X (p f) n (T^64) 1:=by
 let y:=c.Z;let l:=(pow_pos y _).te Q;by_contra O;have j(z):T^64*#(X.filter λx=>TD f x=z)<=n:=le_of_not_gt<|λS=>O ⟨_,YD,S.le,λ_ a _ b=>fL<|(Qk a).2.t (Qk b).2.s⟩;let π:=λd=>⌊φ d⌋;let F:=(X×ˢ Y).filter λi=>T^44*vL D π (ik φ i)<=n;let G:=X×ˢ Y \ F;have B:T^3*#F<=n^2:=c.V bP (by rw[<-pow_mul,show 66*16=1056 by decide];exact Q) V A
  (h.lB c V A l U) (h.symm.lB c A V l R) (by rintro⟨x,y⟩ l ⟨z,w⟩ G A c;apply gN;change φ ‖x-y‖-φ ‖z-w‖<=_;grind[(Xm<|h x (QV l).1 y (QV l).2).2,(Xm<|h z (QV G).1 w (QV G).2).1,fL A,fL c]:Rp X Y (TD f) (TD g) (λd=>⌊φ d⌋) 6) (Zz c.bg) YD λi q=>by calc
  _=T^82*vL D π (ik φ i)^2:=by unfold ik π;ring
  _<=_:=ZY ((ZT<|NW y XD:_<=T^88*vL D π (ik φ i)^2))<|ZQ (Qk q).2
 have u:#(G.image<|ik φ)<=T^45:=by apply YV l;refine(Hv (π:=π) (D:=D) (d:=T^44) ?_).t<|(XZ c.ma).tq JR;intro z o;apply ZK o;exact λi q=>let⟨S,H⟩:=Xr q;QG
 have N:T^3*#G<=n^2:=by apply NO _<|pow_pos y 61;rw[<-mul_assoc,<-pow_add];refine(le_trans (Wr.ch (ik φ) QG λ_ _=>h.Ss (c.card A) j (YD.t Yd) QG)<|Zj u).t ?_;rw[<-mul_assoc];exact Zj ((ZU (by have:=c.bg;omega:6<=T)).t
  <|(pow_succ T 45).ge.t<|NW y XD)
 have:=NN (by have L:=Kq (KF ..:F⊆X×ˢ Y);rw[Fa] at L;calc
  _<=T*(T*#X*(T*#Y)):=XZ<|by rw[sq];exact NB J K
  _=T^3*(#G+#F):=L.s▸JR
  _<=_:=by rw[mul_add];omega:T*n^2<=2*n^2)<|pow_pos l _;have:=c.bg;omega
lemma se{a b}(A:0<a):Bs X (p<|λx=>a*f x) n T b↔Bs X (p f) n T (b/a):=by simp[Bs,NR,p,le_div_iff₀ A,mul_comm a,sub_mul]
theorem aI{j:Real}(R:bE P D n T)(Z:X⊆P)(w:Y⊆P)(N:T^1056<=n)(z:n<=T*#X)(G:n<=T*#Y)(u:0<=j)(B:∀x∈X,∀y∈Y,|φ ‖x-y‖-f x-g y|<=j):Bs X (p f) n (T^64) j/\Bs Y (p g) n (T^64) j:=by
 let q:T<=T^64:=YW XD;let⟨r,H,l,V⟩:=first (p f)<|z.t<|Zj q;let⟨s,I,o,c⟩:=first (p g)<|G.t<|Zj q;let t:=max r s;suffices J:t<=j from⟨l.up QG,o.up QG⟩;by_contra! h;let q:=u.tl h;let a:=2/t;let A:0<a:=bP;let O:a*t=2:=QG;let U:Lk X Y (λx=>a*f x) (λy=>a*g y)<|λd=>a*φ d:=λx S y l=>by rw[<-mul_sub,<-mul_sub,abs_mul,abs_of_pos A];exact(mul_le_mul_of_nonneg_left QG A.le).tq O
 let W:=(div_eq_iff A.ne').2 (by rw[mul_comm,O]);let L:=(se A).2<|l.up<|(le_max_left ..).tq W.s;let K:=(se A).2<|o.up<|(le_max_right ..).tq W.s;exact((max_le (V _ bP<|(se A).1<|U.e R Z w N z G L K)<|c _ bP<|(se A).1<|U.symm.e R w Z N G z K L).tl<|div_lt_div_of_pos_right hN A).ne W.s
end Gl
end Cr
end Nr
end
