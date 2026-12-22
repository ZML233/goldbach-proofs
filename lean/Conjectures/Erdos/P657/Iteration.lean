import Conjectures.Erdos.P657.Growth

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
namespace Wr
open Wt hiding PC
variable{P X:Finset Complex}{D:Finset Real}{n C T q p d M E t:Nat}
section
open Sm (WG)
abbrev It H(B:1024<=T)(g:Wt.Cp X (square d) M)(x:d^2*M<=T*n):=show Pc X d (T^4) n by
 exact λk A f=>let⟨z,y⟩:=Mx X k;⟨_,y,by nlinarith[Nw ((Tf H g z).t<|by calc _<=(3*d)^2*M:=by gcongr;omega
  _<=_:=ZZ<|NB ((XO:9<=T).t<|YW XD:9<=T^3) x:k^2*(WG X _ z)<=T^4*n) 2]⟩
abbrev ET H B(o:0<d)x(A:d<=q^2)(b:Bn X d q T n)(y:Pc X d (T^4) n):=show Pc X (2*d) (T^4) n by
 intro k J h;by_cases U:k<d;exact y _ U h;let⟨z,Z⟩:=Mx X d;let⟨u,f⟩:=Mx X k;let m:=WG X (square k) u;let M:=WG X (square d) z;let W:m<=9*M:=by apply YU<|pow_pos h 2;refine(Tf H Z u).t ?_;calc _<=(3*k)^2*M:=by gcongr;omega
  _=_:=JR
 exact⟨m,f,ZY ((XG:_<=(2*d)^3*(9*M)^2))<|ZY ((XZ<|let a:=b z;(by
  rcases a with a|a;apply YU o;calc _<=T^600*(4*n^2):=ZZ<|Nw a 2
   _<=_:=Zj x;exact ZX<|ZY ((ZT A:d*(d^2*M^2)<=_))<|(Nw a 2).tq JR:_<=4*n^2):648*(d^3*M^2)<=_))<|Zj<|(XD:2592<=((1024:Nat)^4)^2).t<|Nw (Nw B 4) 2⟩
abbrev HA h S(x:1024<=T)(A:lg n<=T)(g:Pc X d (T^4) n)f(o:d<=n):=show HI X d T n from(Hg h S bP g f<|o.t (NV XO n).le).t<|(Zj<|Zj (let B:=Nw x 3;jN:8388608*(lg n+1)<=T^4)).tq JR
def AE X d q T n:=∀k≤d,k<=q->∀z,k^2*WG X (square k) z<=T^301*n
theorem AE.m(H:dk X)(y:1024<=T)(b:Bn X d q T n)(g:AE X d q T n):AE X (2*d) q T n:=by intro k x o z;by_cases U:k<=d;exact g _ U o z;let⟨w,W⟩:=Mx X d;let M:=WG X (square d) w;calc _<=_:=Tf H W z
 _<=(5*d)^2*M:=by gcongr;omega
 _=25*(d^2*M):=JR
 _<=_:=XZ<|by rcases b w with e|e;exact e;calc _<=_:=by rw[sq];gcongr;omega
  _<=_:=e
  _<=_:=by gcongr;exact NQ _<|pow_pos XO _
 _=50*(T^300*n):=JR
 _<=_:=(Zj (XO:50<=T)).tq JR
lemma SU.sf(h:SU P D n C p q T E)(A:T^600<=d)(o:d<=q^2)(H:q^2<=n)(S:X⊆P)(x:dk X)(B:Pc X d (T^4) n)(J:AE X d q T n):∃Y⊆X,T^3*#X<=T^3*#Y+n/\Pc Y (2*d) (T^4) n/\AE Y (2*d) q T n:=let g:=h.bg;let f:=lt_of_lt_of_le bP A;let Y:=X\bA X d q T n;let y:Y⊆X:=Yd;let G:=λz a=>x z<|y a;let b:=Km X d q T n;⟨Y,y,by rw[<-(Kq<|KF ..:#Y+#(bA X d q T n)=#X),mul_add];exact Nj (h.fw f o S x<|HA x ((w S).tq h.b.iE) g h.e B f XO).le _,ET G g f A o b<|λk g f=>let⟨M,o,g⟩:=B k g f;⟨M,λc=>(w XG).t<|o c,g⟩,AE.m G g b<|λk f g z=>(XZ<|w<|UF _ y).t<|J k f g z⟩
end
structure YS(P:Finset Complex)(n T q:Nat):Prop where
 x:∃X⊆P,dk X/\n<=T*#X/\∃s M:Nat,T^600<=s/\s<=q^2/\Wt.Cp X (square s) M/\s^2*M<=T*n
structure RM(P:Finset Complex)(n T q:Nat):Prop where
 finish:∃X⊆P,dk X/\n<=2*T*#X/\AE X q q T n/\HI X (q^2) T n
end Wr
namespace Mo
open Fl
open Wt hiding PC
variable{P X Y U V:Finset Complex}{D E:Finset Real}{x y z:Complex}{n m r q d i j T:Nat}{c:Nat×Nat}
def iX(d:Nat)u:=⌊(d:Real)*u⌋₊
def LD(E:Finset Real)d j:={u∈E|iX d u<=j+2/\j<=iX d u+2}
def Tu E d T n:=∀j,d*fq d E j<=T*n
def tT(X:Finset Complex)(d:Nat):=∀x∈X,∀y∈X,(d:Real)*‖x-y‖<=2
lemma Bi(h:tT X d)(g:x∈X)(l:y∈X):iX d ‖z-x‖<=iX d ‖z-y‖+2:=Wr.Ff bP<|by push_cast;linarith[mul_le_mul_of_nonneg_left (le_trans ((le_abs_self _).t<|abs_norm_sub_norm_le ..)<|by rw[show z-x-(z-y)=y-x by abel])<|NH d,h y l x g]
structure Pm(T n:Nat):Prop where
 bg:1024<=T
 e:lg n<=T
 hH:T^2<=n
lemma cS(h:Pm T n)(g:m<=n^2):mC 2 m<=T^12:=let u:=le_trans (XD:16*Cs.pr 2*8<=1024^9)<|ZQ h.bg;by exact ZW<|ZY ((ZU<|ZQ<|by rcases zo m with rfl|hp;simp[lg];have:=h.bg;omega;refine IX hp.ne'<|lt_of_le_of_lt g ?_;rw[mul_comm 2 T,pow_mul];exact aw (lt_of_lt_of_le (NV (XD:1<2) n)<|NW ZS h.e) ZS:_<=16*Cs.pr 2*(2*T)^3)) (ZT u:_<=T^9*T^3)
lemma lY(h:Pm T n)(o:0<d)(p:d^2*#X<=T*n)(u:Tu E d T n)(J:tT X d)(W:x∈X)(a:∀y∈Y,2<=dg X E y)(v:∀y∈Y,iX d ‖y-x‖=j):d^6*(∑y∈Y,dg X E y^4)<=T^17*n^4*#X:=by let m:=5*T*n/d;let O:m<=n^2:=(Jk ..).t<|(Zj<|(Zj<|Zz h.bg).t<|(sq _).ge.t h.hH).tq (sq n).s;let f(y)(m:y∈Y):=(by unfold dg nG LD;congr 1;ext y;rw[FN];grind[Bi]:dg X (LD E d j) y=dg X E y);let H:=Pt.g (by rw[JN o,mul_comm];exact(Zj<|NS (XD:2≠0) d).t<|p.t<|by rw[mul_assoc];exact NI _ XD) (by rw[one_mul,JN o,mul_comm];exact(let b:=u;by
 let L:=LD E d j;let J(u)(_:u∈K (iX d) L):d*#{z∈L|iX d z=u}<=T*n:=(XZ<|w<|UF _ YD).t<|b u;let f:=Ur _ _ J;rw[<-VF,fF,Yi QG]at f;exact f.t<|(Zj<|by refine Wr.sR (M:=4) λu O v W=>?_;apply ZK O;intro x H;apply ZK W;intro y a;let⟨g,l⟩:=ZB H;let⟨o,p⟩:=ZB a;omega).tq JR):_<=1*m) (B:=Y) QG;calc _<=_:=XZ<|(le_of_eq<|nN rfl QG).t<|H.t<|Zj<|Zj<|cS h O
 _=_:=JR
 _<=T^12*(5*T*n)^2*(T*n)^2*#X:=Zj<|NB (XZ<|Nw (Uv ..) 2)<|Nw p 2
 _=25*T^16*n^4*#X:=JR
 _<=T*T^16*n^4*#X:=by gcongr;have:=h.bg;omega
 _=_:=JR
abbrev fH(h:Pm T n)(l:0<d)w v(H:∀r∈E,r<=2)(o:tT X d)(u:∀y∈Y,2<=dg X E y):=show d^5*(∑y∈Y,dg X E y^4)<=T^18*n^4*#X by rcases X.eN with f|⟨x,p⟩;simp[f,dg,nG];apply YU l;rw[<-mul_assoc,<-pow_succ',<-Vw (λy m=>(let z:=y;let a:=p;show iX d ‖z-x‖∈fC (5*d)by let⟨y,p⟩:=XE<|lt_of_lt_of_le bP<|u y m;let g:(iX d ‖z-y‖:Real)<=d*2:=(QN bP).t<|mul_le_mul_of_nonneg_left (H _ (Qk p).2)<|NH _;let J:=Qh g;grind[Bi o a (ZA p) (z:=z)])) _,VF];refine(Ur _ _<|λj _=>lY h l w v o p QA<|λy m=>(Qk m).2).t ?_;rw[Yc];exact(Zj<|Zj<|show 5<=T by have:=h.bg;omega).tq JR
def cV(X:Finset Complex)d c:={p∈X|square d p=c}
lemma iL D d X y c:cV (nG X D y) d c=nG (cV X d c) D y:=by ext;simp[cV,nG,and_right_comm]
theorem uc(h:X⊆P)(d)(f:Complex->Nat):(∑c∈K (square d) P,∑x∈cV X d c,f x)=∑x∈X,f x:=Vw QG _
abbrev eu(h:X⊆P)(d):=by simpa using uc h d<|λ_=>1
abbrev bj(g:X⊆P)(d):=let Q:=cV X d;(by
 refine Eq.trans ?_<|uc g d<|λx=>(yp X d x)^3;refine nN rfl λc _=>?_;let f(x)(h:x∈Q c):yp X d x=#(Q c):=by rw[yp,ZB h];rfl
 rw[nN rfl QA,Fq,smul_eq_mul];ring:(∑c∈_,#(Q c)^4)=Fl.bL X d)
lemma Rb X E(d)y:Fl.bL (nG X E y) d=∑c∈K (square d) X,dg (cV X d c) E y^4:=by rw[<-bj<|show nG X E y⊆X from YD];simp_rw[iL];rfl
lemma RG X E(d)y:dg X E y=∑c∈K (square d) X,dg (cV X d c) E y:=by rw[dg,<-eu (show nG X E y⊆X from YD) d];simp_rw[iL];rfl
abbrev Ws h l p o b t Y:=let V:=dg X E;(let f y:=2<=V y;by rw[<-Zr Y f _,mul_add];exact NJ (fH h l p o b t QG)<|XZ<|le_trans (ft λy m=>have:¬2<=V y:=QG;by interval_cases V y<;>simp)<|Xf YD:d^5*(∑y∈Y,V y^4)<=T^18*n^4*#X+d^5*(∑y∈Y,V y))
theorem EE(h:Pm T n)(f:0<d)(l:d^5<=n)(H:#X<=n)(p:dk X)(o:∀c,d^2*#(cV X d c)<=T*n)(g:Tu E d T n)(b:∀r∈E,r<=2)(a:#E<=T*n)(u:∀y∈Y,2<=dg X E y):d^5*(∑y∈Y,Fl.bL (nG X E y) d)<=T^19*n^5:=let J:=h.bg;let Z:=T^18;let e:2*T^2<=Z:=calc _<=T*T^2:=by gcongr;omega
 _=T^3:=JR
 _<=_:=NW XO XD;(by let u(c:Nat×Nat):tT (cV X d c) d:=λx f y g=>Wr.cQ p (ZA f) (ZA g)<|(ZB f).t (ZB g).s;let l:=ft (s:=K (square d) X) λc _=>Ws h f (o c) g b (u c) Y;rw[<-VF,sS,<-VF,eu<|Subset.refl _,<-VF,YF]at l;simp_rw[<-Rb]at l;rw[YF]at l;simpa[<-Rb,<-RG]using l:_<=Z*n^4*#X+d^5*(∑y∈Y,dg X E y)).t<|by calc
 _<=Z*n^4*n+n*(2*n^2*(T*n)^2):=NJ (XZ H)<|NB l<|(by
  unfold dg nG;rw[SW Y X _];let h(x:Complex)(_:x∈X):#{y∈Y|‖y-x‖∈E}<=#E*(#X*#E*2):=cB _ (λ_ m=>(Qk m).2) λr _=>(w<|UF _ YD).t<|by simpa using Cs.z u x r
  exact(Ur _ _ h).tq JR:_<=2*#X^2*#E^2).t XG
 _=(Z+2*T^2)*n^5:=JR
 _<=(T*Z)*n^5:=Zj jN
 _=_:=JR
structure Rg(X:Finset Complex)(E:Finset Real)(T n q j:Nat):Prop extends Pm T n where
 s:q=2^j
 fT:q^5<=n
 o:j<=T
 cJ:#X<=n
 dk:Wt.dk X
 u:∀i<j,∀c,(2^i)^2*#(cV X (2^i) c)<=T*n
 h:#E<=T*n
 Ln:∀r∈E,r<=2
 p:∀i<j,Tu E (2^i) T n
theorem Rg.b(h:Rg X E T n q j)(g:∀y∈Y,2<=dg X E y):q^2*(∑y∈Y,∑c∈mS q,(Fl.Z (nG X E y) q c)^4)<=T^37*n^5:=by let J:=h.bg;let o(y:Complex):xo 2 #(nG X E y)<T:=lt_of_le_of_lt (YN<|YE.t h.cJ)<|h.e;let f:=ft (s:=Y)<|λy _=>Va (λp H=>h.dk p<|ZA H) h.s h.o<|o y;rw[<-VF,<-VF,sS]at f;refine f.t ?_;calc
 _<=T^7*T^9*(T^20*n^5+T^20*n^5):=NB (Zj<|(XD:2^70<=1024^7).t<|Nw J 7)<|NJ ((by
  let g:=fH h.toPm (XD:0<1) (by simpa using h.cJ.t<|NI _ bP) (λi=>by rw[one_mul];exact YE.t h.h) h.Ln (λx u y g=>by simp;exact(norm_sub_le ..).t<|YA (h.dk x u)<|h.dk y g) g;rw[one_pow,one_mul]at g;exact g.t<|(XZ h.cJ).tq JR:_<=T^18*n^5).t<|Zj<|NW bP XO)<|let g (k)(f:k∈fC j):∑y∈Y,(2^k)^5*Fl.bL (nG X E y) (2^k)<=T^19*n^5:=by rw[<-VF];let V:=XM f;exact EE h.toPm bP ((Nw ((NW XD V.le).tq h.s.s) 5).t h.fT) h.cJ h.dk (h.u _ V) (h.p _ V) h.Ln h.h g
  by unfold SB;rw[YF];exact(Ur _ _ g).t<|(Zj<|(Yc _).le.trans h.o).tq JR
 _<=_:=ZZ (by gcongr;omega:2*T^36*n^5<=T*T^36*n^5)
variable{f:MC}{G:Finset MC}{t:Qd}
def dm X E t:={y∈(Bk X t)|t∈qd (nG X E y)}
def pQ X q c:=l (tB q c) X
def lf X E:=b0 (qd X)<|dm X E
theorem gD(l:y∈lf X E):2<=dg X E y:=let⟨_t,_,h⟩:=Xj l;ot<|ZE (QV (Qk h).2).1
abbrev Rg.a(h:Rg X E T n q j):=let Q:=dm X E;show _<=_ by let l:=h.b<|λ_ m=>gD m;rw[YF]at l;exact(XZ<|ft<|λc _=>(by let J:=qd<|pQ X q c;let u(t)(l:t∈J):Q t⊆lf X E:=λ_ m=>Xk ⟨t,Ns.qS (KF ..) l,m⟩;let v(y):WG J Q y<=Fl.Z _ q c^4:=le_trans (w λz h=>let h:=Qk h;Ns.aq (qn h.1)<|λx p=>QH ⟨Ns.Ps (Qk h.2).2 p,(Qk<|Ns.Ps h.1 p).2⟩)<|ql _;let o:=ft (s:=lf X E) λy _=>v y;rw[oa]at o;exact le_trans (le_of_eq<|nN rfl λt l=>by rw[Uq.2<|u _ l]) o:(∑t∈qd<|pQ X q c,#(Q t))<=_)).t l
def Cw P T n:=∀r:Nat,∀G:Finset MC,(∀f∈G,Mt.UN f)->(∀f∈G,2<=Ht P P f)->(∀f∈G,n<=r^2*Ht P P f)->#G<=T*r^9
theorem yr(k:1024<=T)(K:T^53<n)(Q:#P=n)(F:Cw P T n)(Z:#V<=T^50*n)(v:∀f∈G,Mt.UN f)(C:∀f∈G,n<=2*T*#(ig (nv f) P∩V)):#G<=T^531:=by
 let U f:=ig (nv f) P;let r:=2*((2*T)^2*T^50);let R:r<=T^53:=(le_of_eq (JR:r=8*T^52)).t
 <|(Zj (XO:8<=T)).tq JR;rcases G.eN with w|h;simp[w];let W(f)(m:f∈G):#(U f)<=n:=((ic (v f m).nv P).t Q).le;let⟨f,J,hw⟩:=Sw.RW h<|pC XO Z W C;let L:={g∈G|n<=r*#(U f∩U g)};let a g:=comp f<|nv g;let l:=v _ J;let O(g)(b:g∈L):Mt.UN<|a g:=l.comp (v _ QG).nv;let o(g)(b:g∈L):n<=r*Ht P P (a g):=((by unfold U a Ht;rw[<-iI l,iR l,iC,OY]:#(U f∩U g)=Ht P P (a g)))▸(Qk b).2;let H:=by apply F;exact λu p=>ZK p λg m=>O _ m;intro u p;apply ZK p;exact λg m=>let C:=o _ m;Ez (XO:r*1<r*Ht P P (a g));intro u p;obtain⟨g,m,rfl⟩:=QJ p;exact(o _ m).t<|Zj<|YW XD
 rw[Fj<|λg mg M A e=>Ii QG QG<|oj l e]at H;exact hw.t<|(NB R<|H.t<|XZ<|ZQ R).tq JR
def mI(X:Finset Complex)(E:Finset Real)x:={y∈X|‖y-x‖∉E}
structure PL(X:Finset Complex)(E:Finset Real)(T n:Nat):Prop where
 mY:n<=T*#X Vm:∀x∈X,8*T*#(mI X E x)<=n
abbrev Tx(h:PL X E T n)(o:U⊆X)u:=let L:=b0 U<|mI X E;by change n<=2*T*#(X\L);linarith[(le_trans (XZ UL)<|by rw[VF];exact(Ur _ _<|λx J=>h.Vm x<|o J).t<|Zj u:8*T*#L<=4*n),h.mY,NU T<|GB (s:=X) (t:=L)]
lemma k(h:PL X E T n)(b:X⊆P)(o:t∈qd X)(p:f∈fx X t):n<=2*T*#(ig (nv f) P∩dm X E t):=let⟨u,a⟩:=(mf<|qn o).1 p;let U:=K (At f)<|Ns.Pn t;(Tx h ((by simp[U,Ns.Pn,sN,sn,sD]:U=Ns.Pn (sN f t))▸Ns.Ps a)<|Xd.trans<|by
 grind[Ns.Pn]).t<|XZ<|Fo _ (λy l=>let H:=Xr l;jF.2 ⟨QF _<|b H.1,QH ⟨Xk ⟨_,QG,QF _ H.1⟩,Ns.aq (qn o) λx v=>ZD (Ns.Ps o v)<|by rw[<-pR u,rO u];exact Uy λe=>H.2<|Xk ⟨_,QF _ v,QH QG⟩⟩⟩) (inj u.nv).injOn
abbrev bound O u(H:#P=n)p w(h:PL X E r n)(v:r<=T)(o:t∈qd X)b:=yr O u H p b (λ_ l=>((mf<|qn o).1 l).1)<|λ_ l=>(k h w o l).t<|Zj<|XZ v
def nt X q T c:={t∈(qd<|pQ X q c)|T^531<#(fx X t)}
abbrev fw(h:Rg X E T n q j)O(p:#P=n)v H w(R:r<=T):=let J:=nt X q T;(by let o(c):#(J c)*(T^50*n)<=∑t∈qd _,#(dm X E t):=le_trans (lower (J c) (λt=>#(dm X E t)) λt l=>le_of_not_gt λu=>(Qk l).2.ng<|bound h.bg O p v H w R (Ns.qS YD (Qk l).1) u.le)<|Xf YD;let l:=ft (s:=mS q) λc _=>o c;rw[<-Zl]at l;let b:=h.bg;let:0<n:=XO;apply YU (bP:0<T^37*n);linarith[(ZU l).t h.a]:T^13*q^2*(∑c∈mS q,#(J c))<=n^4)
end Mo
namespace Vl
open Fl
open Wt hiding PC
variable{P X Y:Finset Complex}{D E:Finset Real}{k n H q d j C T:Nat}{c:Nat×Nat}{t:Qd}
open Mo
structure BJ(P X:Finset Complex)(D:Finset Real)(n C T q j:Nat):Prop where
 b:Dt P D n C
 sub:X⊆P
 UN:dk X
 bg:1024<=T
 e:lg n<=T
 coeff:C<=T
 z:n<=T*#X hH:(T^500)^53<n
 s:q=2^j
 fT:q^5<=n
 i:∀d≤q,∀c,d^2*#(cV X d c)<=T*n
 HA:Wr.HI X (q^2) T n
lemma base(G:Dt P D n C)(J:1024<=T)(L:lg n<=T)(w:C<=T)(B:(T^500)^53<n)(Q:q=2^j)(S:q^5<=n)(u:k^301<=T)(l:2<=k)(h:Wr.RM P n k q):∃X,BJ P X D n C T q j:=let⟨X,K,O,U,z,f⟩:=h.finish;have o:=(Zj l).t<|(sq _).ge.t<|(NW XO XO).t u;⟨X,G,K,O,J,L,w,U.t<|Zj o,B,Q,S,λd p c=>(z _ p p c).t XG,le_trans f<|Zj<|ZQ (XO:k<=T)⟩
namespace BJ
variable(h:BJ P X D n C T q j)
include h
theorem u:#X<=n:=(w h.sub).tq h.b.iE
lemma pos:0<T:=Zz h.bg
theorem Np:0<n:=zL h.hH
theorem cy:#D<=T*n:=h.b.ma.t<|Zj h.coeff
theorem o:j<=T:=by let l:=YN (b:=2)<|h.s.ge.t<|(YW ZS).t h.fT;rw[VK ZS]at l;exact l.t<|(Nc _).t h.e
end BJ
def LV q j:=nI (q^2)<|K (λi=>2^i)<|fC j
def Gc(D:Finset Real)n T q j:={r∈D|r<=2/\∀d∈LV q j,d*fq d D (iX d r)<=T^500*n}
def LO(X:Finset Complex)(E:Finset Real):={z∈(X×ˢ X)|LK z∉E}
def Rj(X:Finset Complex)D n T d:={z∈(X×ˢ X)|¬Wr.tz d (T^10) n D z}
abbrev cI h:=let K:=Gc D n T q j;(by intro l;rcases{r∈K|iX d r=l}.eN with o|⟨r,u⟩;change d*#{r∈K|iX d r=l}<=_;simp[o];let⟨p,rfl⟩:=Qk u;exact(XZ<|w<|UF _ YD).t<|(ZB p).2 _ h:Mo.Tu _ d (T^500) n)
theorem lZ(l:j<=T)(o:2<=T):#(LV q j)<=T^2:=(je ..).t<|let h:#(K (λi=>2^i)<|fC j)<=T:=Xd.trans<|(Yc _).le.trans l;jN
namespace BJ
theorem f(h:BJ P X D n C T q j):T^183*#(LO X<|Gc D n T q j)<=n^2:=by apply YU<|pow_pos h.pos 2;let l:=Ur _ _<|λd o=>(let o:=Wr.wD (F:=Rj X D n T d) (h.cy.t<|Zj<|YW XD) h.Np (le_trans (by rcases Ym.1 o with rfl|e;exact h.HA;obtain⟨i,m,rfl⟩:=QJ e;let o:2^i<=q:=(NW ZS (XM m).le).tq h.s.s;exact Wr.HA h.UN h.u h.bg h.e (λd w l=>let⟨z,O⟩:=Wr.Mx X d;let m:=#(cV X d z);⟨m,O,let p:=Nw ((h.i d (w.le.trans o) z).t<|Zj<|YW XD:d^2*m<=T^4*n) 2;by rw[mul_pow,mul_pow,<-pow_mul]at p;exact(Zj<|NW l (XD:3<=2*2)).t p⟩) ZS<|o.t<|(NS XD _).t h.fT)<|Zj<|Nw (YW XD) _) YD<|λ_ m=>(Qk m).2;jN:T^185*#(Rj X D n T d)<=n^2);rw[<-VF]at l;rw[<-mul_assoc,<-pow_add];exact(XZ<|(w<|λz v=>let⟨m,e⟩:=Qk v;let⟨a,b⟩:=QV m;by by_contra u;apply e;refine QH ⟨(h.b.cQ _ (h.sub a) _<|h.sub b),(norm_sub_le ..).t<|by linarith[h.UN z.1 a,h.UN z.2 b],λd o=>?_⟩;let l:Wr.tz d (T^10) n D z:=Uy λg=>u<|Xk ⟨d,o,ZD m g⟩;rw[Wr.tz] at l;rw[<-pow_mul,show 10*50=500 by decide] at l;exact l).t UL).t<|l.t<|Zj<|lZ h.o<|Zz h.bg
end BJ
lemma Mn X E:(∑x∈X,#(mI X E x))=#(LO X E):=by change _=#{z∈(X×ˢ X)|‖z.1-z.2‖∉E};rw[FW,Zc,YF];simp[mI,FW]
lemma Ku(v:0<n)(f:1024<=T)(w:n<=T*#X)(u:T^4*#(LO X E)<=n^2):∃Y⊆X,PL Y E (T^2) n:=by
 let A:={x∈X|n<8*T^2*#(mI X E x)};let p:=by let l:=lower A _<|λx o=>(ZB o).le;rw[<-VF]at l;exact l.t<|XZ<|(Xf QG).tq<|Mn X E
 let B:2*T*#A<=n:=let l:2*T*(8*T^2)<=T^4:=ZZ (by gcongr;omega:16*T^3<=T*T^3);jN;exact⟨X\A,Yd,by nlinarith[Kq<|show A⊆X from YD],λx o=>let⟨m,e⟩:=Xr o;(XZ<|fc<|UF _ Yd).t<|le_of_not_gt QA⟩
namespace BJ
theorem p(h:BJ P X D n C T q j)(o:Y⊆X):Rg Y (Gc D n T q j) (T^500) n q j:=have l:T<=T^500:=YW XD;⟨⟨h.bg.t l,h.e.t l,(NW (pow_pos h.pos 500) XO).t h.hH.le⟩,h.s,h.fT,h.o.t l,(w o).t h.u,(λz J=>h.UN _<|o J),λi f c=>(XZ<|w<|UF _ o).t<|(h.i _ ((NW XD f.le).tq h.s.s) c).t<|Zj l,YE.t<|h.cy.t<|Zj l,λ_ m=>(Qk m).2.1,λi f=>cI<|Yt<|QF _<|XQ f⟩
end BJ
structure Sc(X:Finset Complex)(E:Finset Real)(n T q:Nat):Prop where
 bg:1024<=T
 e:lg n<=T
 fT:q^5<=n
 Wi:T^40<=q
 UN:dk X
 iE:#X<=n
 z:n<=T^2*#X i:∀d≤q,∀c,d^2*#(cV X d c)<=T*n
 h:#E<=T*n
 qt:Mo.Tu E (q^2) (T^500) n
 LO:T^183*#(Vl.LO X E)<=n^2
 hH:(T^500)^53<n
 f:∀u≥T^500,u^53<n->u^13*q^2*(∑c∈mS q,#(nt X q u c))<=n^4
theorem Sc.r(h:Sc X E n T q):T^100*q^2*(∑c∈mS q,#(nt X q (T^500) c))<=n^4:=(Zj<|Zj<|(pow_le_pow_right₀ (show 1<=T by have:=h.bg;omega) (show 100<=500 by decide)).t<|YW XD).t<|h.f (T^500) le_rfl h.hH
theorem Gx(h:Rg X E T n q j)(o:T<=H)(v:H^53<n):Rg X E H n q j:=let p:=nA n o;⟨⟨h.bg.t o,h.e.t o,(NW (Zz h.bg) ZS).t v.le⟩,h.s,h.fT,h.o.t o,h.cJ,h.dk,λi f c=>(h.u _ f c).t p,h.h.t p,h.Ln,λi f l=>(h.p i f l).t p⟩
end Vl
namespace Bl
open Fl
open Wt hiding PC
variable{X Y:Finset Complex}{E:Finset Real}{x y:Complex}{n r q T:Nat}{c:Nat×Nat}
open Mo
variable{M:Finset<|Nat×Nat}{u v:Nat}
open Vl
def fR(T:Nat)r:=1<=(T:Real)^20*r
def dP E T:=l (fR T) E
lemma pS:pQ X q c⊆X:=YD
theorem cv(h:tB q c x)(l:tB q c y):|Lv (Fl.sv q c.1) q x-Lv (Fl.sv q c.1) q y|<=2:=by rw[lh,lh,<-sub_sub_sub_cancel_right _ _ (c.2:Real)];exact(abs_sub ..).t<|(add_le_add h l).t hN
abbrev nC P(o:c∈mS q)(l:x∈pQ X q c)(H:y∈pQ X q c)(p:⌊eS q x⌋₊=⌊eS q y⌋₊):=(by let⟨L,U⟩:0<=Fl.sv q c.1/\Fl.sv q c.1<=1:=(by rw[Fl.sv];exact⟨bP,div_le_one_of_le₀ (Qh (XM (QV o).1).le) bP⟩);let O:=(Xm<|cv (ZB l)<|ZB H).2;apply Wr.Ff (nO P q _<|pS l).1;unfold Lv at O;grind[mul_le_mul_of_nonneg_left (sF ((eO P q _<|pS l).1) p.s) L]:_<=⌊nr q y⌋₊+3)
abbrev CZ P O(o:Y⊆pQ X q c)(S:∀i,q^2*#(cV X q i)<=T*n):=(by
 let f(i:Complex):=(⌊eS q i⌋₊,⌊nr q i⌋₊% 4);let N:=K (λi=>⌊eS q i⌋₊) Y×ˢ fC 4;let k(i)(B:i∈Y):f i∈N:=QG;let A(i)(_:i∈N):q^2*#{p∈Y|f p=i}<=T*n:=by rcases{p∈Y|f p=i}.eN with h|⟨x,j⟩;simp[h];exact le_trans (XZ<|w λy C=>let e:=Qk j;let⟨p,h⟩:=Qk C;let l:=e.2.t h.s;by simp[f,Prod.mk.injEq]at l;let H:=nC P O (o e.1) (o p) l.1;let g:=nC P O (o p) (o e.1) l.1.s;exact QH ⟨pS<|o p,Ix l.1.s (XO:⌊nr q y⌋₊=⌊nr q x⌋₊)⟩)<|S<|square q x
 let l:=Ur _ _ A;rw[<-VF,fF,Yi k]at l;rwa[show#N=#(K (λi=>⌊eS q i⌋₊) Y)*4 by simp[N],mul_assoc]at l:q^2*#Y<=#(K _ Y)*(4*(T*n)))
section
variable(h:Sc X E n T q)
include h
lemma pos:0<T:=Zz h.bg
lemma ma(l:u<=1024:=by decide):u<=T:=l.t h.bg
lemma up(l:u<=v:=by decide):T^u<=T^v:=NW (pos h) l
lemma qs:0<q:=(pow_pos (pos h) _).te h.Wi
theorem Np:0<n:=(pow_pos (qs h) _).te h.fT
lemma oa:q*n<=T^2*∑c∈mS q,#(pQ X q c):=by unfold pQ;rw[SW];exact(XZ h.z).t<|by rw[mul_left_comm,mul_comm q];exact XZ<|lower X _<|λx o=>let l:=o;let f(i:Nat):=(i,⌊Lv (Fl.sv q i) q x⌋₊);(Yc q).ge.t<|Fo f (λi H=>let o:=XM H;let h:=lV (d:=q) h.UN (s:=Fl.sv q i) (by rw[Fl.sv];positivity)<|div_le_one_of_le₀ (Qh o.le) bP;let p:=let B:=(h.d _ l).2;by dsimp at B;exact Qh B
 ZD (Xa QG)<|by simp[tB,f,<-lh];rw[abs_of_nonneg<|XY<|QN (h _ l).1];grind[Nz<|Lv (Fl.sv q i) q x])<|λ_ _ _ _ e=>QG
abbrev uP o:=(by
 apply YU<|qs h;rw[<-mul_assoc,<-sq];exact(CZ h.UN o (Subset.refl _)<|h.i q le_rfl).t<|(Zj<|by refine le_trans (w ?_) (Yc _).le;intro z W;apply ZK W;intro i H;let l:=((eO h.UN q).d _<|pS H).2;dsimp at l;let O:=Qh l;grind[qs h]).t<|(le_of_eq (JR:3*q*(4*(T*n))=12*(q*T*n))).t<|(Zj<|ma h).tq JR:q*#(pQ X q c)<=T^2*n)
def nR X q T c x:={y∈(pQ X q c)|¬fR T ‖y-x‖}
abbrev nB(l:T<=u)(o:u^40<=q)C x:=let V:=nR X q u c x;show u^18*q*#V<=n by
 let Y:=V;let O(y)(k:y∈Y):(u:Real)^20*|y.re-x.re|<=1:=(mul_le_mul_of_nonneg_left (by simpa using Hx<|y-x) bP).t<|le_of_not_ge (Qk k).2;let H:u^20*#(K (λi=>⌊eS q i⌋₊) Y)<=4*q:=by
  refine(Wr.Pn _ (d:=2*q) ?_).t jN;intro i g j J;apply ZK g;intro a A;apply ZK J;intro b D;let p:=QN (eO h.UN q _<|pS<|ZA A).1;let B:=Nz<|eS q b;let L:=(bP:0<=(u:Real)^20);let S:(u:Real)^20*⌊eS q a⌋₊<=(u:Real)^20*⌊eS q b⌋₊+2*q+(u:Real)^20:=by unfold eS at*;linarith only[mul_le_mul_of_nonneg_left (by linarith only[O a A,O b D,mul_le_mul_of_nonneg_left (le_abs_self<|a.re-x.re) L,mul_le_mul_of_nonneg_left (neg_le_abs<|b.re-x.re) L]:(u:Real)^20*(a.re-b.re)<=2)<|NH q,mul_le_mul_of_nonneg_left p L,mul_le_mul_of_nonneg_left B.le L]
  exact Qh S
 let F:=(pos h).te l;let z:=qs h;apply YU (bP:0<u^2*q);let Z:=NU (u^20)<|CZ h.UN C (show Y⊆pQ X q c from YD)<|λi=>(h.i q le_rfl i).t<|Zj l;let N:=4*(u*n);rw[<-mul_assoc (u^20) _ N]at Z;exact(le_of_eq JR).t<|Z.t<|(Zj H).t<|(le_of_eq (JR:4*q*N=16*(q*u*n))).t<|(Zj<|(Bl.ma h).t l).tq JR
end
def aO(q:Nat)(c:Nat×Nat)(x:Complex):=q*x.im+c.1*x.re
lemma Ul(l:0<q)c x:Lv (Fl.sv q c.1) q x=aO q c x+(q+(c.1:Real)):=by rw[lh];rw[Fl.sv,Fl.hH,aO];field_simp;ring
abbrev Tl(h:0<q)l(o:tB q c y):=(by simpa[Ul h,add_sub_add_right_eq_sub]using cv l o:|aO q c x-aO q c y|<=_)
variable(h:Sc X E n T q)
include h
theorem shared(o:T<=u)(g:u^40<=q)(S:M⊆mS q)(O:∀c∈M,tB q c x)(k:∀c∈M,tB q c y)(F:fR u ‖x-y‖):#M<=u^21:=by
 let C:=x.re-y.re;let N:=(pos h).te o;let D:#(K QP M)<=16*u^20+1:=by refine Wr.sR λi H j J=>?_;apply ZK H;intro c m;apply ZK J;intro d l;let e:=O _ m;let L:1<=4*(u:Real)^20*|C|:=(by
  let O:0<(q:Real):=by exact_mod_cast qs h
  apply le_of_mul_le_mul_left _ O;linarith only[show(4:Real)*u^20<=q by exact_mod_cast((Zj<|(Bl.ma h).t o).t<|(pow_succ' u 20).ge.t<|(NW N (by decide:21<=40)).t g),mul_le_mul_of_nonneg_left (show(q:Real)*‖x-y‖<=2+2*q*|C|by
   let H:=XM (QV<|S m).1;let h:=Jx<|x-y;rw[Kx,Nx]at h;let o:(q:Real)*|x.im-y.im|<=2+q*|C|:=by
    conv_lhs=>lhs;rw[<-abs_of_nonneg<|NH (α:=Real) q]
    rw[<-abs_mul,show(q:Real)*(x.im-y.im)=aO q c x-aO q c y-c.1*C by unfold aO;ring];refine(abs_sub ..).t<|add_le_add (Tl (zL H) e<|k c m) ?_;rw[abs_mul,abs_of_nonneg<|NH _];exact XG
   linarith only[o,mul_le_mul_of_nonneg_left h<|NH q]) (by positivity:0<=(u:Real)^20),mul_le_mul_of_nonneg_left F O.le]);exact_mod_cast(show(c.1:Real)<=d.1+16*(u:Real)^20 by linarith only[le_abs_self<|(c.1:Real)-d.1,mul_le_mul_of_nonneg_left ((by rw[<-abs_mul,show((c.1:Real)-d.1)*C=(aO q c x-aO q c y)-(aO q d x-aO q d y) by unfold aO;ring];exact(abs_sub ..).t<|(add_le_add (Tl (qs h) (O _ m)<|k _ m)<|Tl (qs h) (O _ l)<|k _ l).t<|by norm_num):|(c.1:Real)-d.1| *|C|<=4) (bP:0<=(u:Real)^20),mul_le_mul_of_nonneg_left L<|abs_nonneg<|(c.1:Real)-d.1])
 let L:#M<=#(K QP M)*3:=cB QP QG λw _=>let I:={z∈M|z.1=w};have H:Ij UP (↑I:Set<|Nat×Nat):=λa p b r=>Ix<|(Qk p).2.t (Qk r).2.s;by change #I<=3;rw[<-Fj H];refine Wr.sR λi H j J=>?_;apply ZK H;intro c m;apply ZK J;intro d l;let V:=Xm<|O c QG;let f:=Xm<|O d QG;rw[(Qk m).2] at V;rw[(Qk l).2] at f;exact_mod_cast(show(c.2:Real)<=d.2+2 from by linarith)
 let B:51*u^20<=u^21:=(Zj<|(Bl.ma h).t o).tq JR;have:=pow_pos N 20;omega
end Bl
end Cr
end Nr
end
