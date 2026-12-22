import Conjectures.Erdos.P657.Separation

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
namespace Wr
open Wt hiding PC
variable{C w:Nat}
lemma gK(O:0<C)(w:Nat):∀ᶠ n in QT,∀P D,Dt P D n C->Kl.Rw P w->∀p q T:Nat,0<p->q<=p^2->lg n<=T->(Rd p T)^1300<=n^99->YS P n T q->RM P n T q:=by
 let⟨B,J⟩:=Kl.SY O w;filter_upwards[Sg.z C 100,lT.e<|Fy<|B+C+1024]with n u L;intro P D j l p q T g y A G S;let⟨E,V,W⟩:=u P D j;let f:1024<=T:=XO;let⟨z,F,K,v,m⟩:(Rd p T)^13<=n/\T^331*E*p^13<=n/\T^5<n/\q*T^100<=n/\q^2<=n:=(by
   let r:=Rd p T;have h:0<T:=XO;have B:0<r:=by unfold r Rd;positivity
   have f:r^13<=n:=by apply(NK (XD:100≠0)).1;rw[<-pow_mul,show 13*100=1300 by decide];unfold r;have hp0 : 0 < Rd p T := B;exact G.t<|NW (Nf<|λe=>by rw[e,zero_pow ZS]at G;exact(pow_pos hp0 1300).ng G) XD
   have b:T^331*E*p^13<=n:=by calc _=T^331*p^13*E:=JR
    _<=T^663*p^13*E:=by gcongr;decide
    _=r^13*E:=by unfold r Rd;ring
    _<=_:=by apply(NK (XD:100≠0)).1;rw[mul_pow,<-pow_mul,show 13*100=1300 by decide];unfold r;exact(NB G V).tq JR
   refine⟨f,b,lt_of_lt_of_le (pow_lt_pow_right₀ (show 1<T by omega) (XD:5<663))<|(le_mul_of_one_le_left (Nat.zero_le (T^663)) (show 1<=p^13 from pow_pos g _)).t<|(le_of_eq (by unfold r Rd;ring:p^13*T^663=_)).t f,?_,?_⟩;calc _<=p^13*T^663:=mul_le_mul (y.t<|NW g XD) (pow_le_pow_right₀ (show 1<=T from h) (XD:100<=663)) (Nat.zero_le _) (Nat.zero_le _)
    _=r^13:=by unfold r Rd;ring
    _<=_:=f;exact(Nw y 2).t<|(pow_mul p 2 2).ge.t<|(NW g XO).t<|(ZQ<|NQ _ bP).t f);let R:B<=Rd p T:=(XO:B<=T).t<|(YW (XD:51≠0)).t<|NI _ g;let x:SU P D n C p q T E:=⟨j,f,A,XO,K,y,v,F,((NB ((XD:2*8134944<=1024^3).t<|ZQ f) A).tq (pow_succ T 3).s),λH h=>let⟨a,b,c,d⟩:=J n _ H R z G h P D j l;W _ _ a b c h d⟩;let e:=x;let⟨X,O,j,W,s,M,J,V,B,G⟩:=S.x;let o:=e.bg;let l:=lt_of_lt_of_le bP J;let t:=lg n;let I:=O;let⟨Y,S,L,r,A⟩:∃Y⊆X,T^3*#X<=T^3*#Y+t*n/\Pc Y (min (2^t*s)<|q^2) (T^4) n/\AE Y (min (2^t*s)<|q^2) q T n:=(by induction t with
  |zero=>simp[pow_zero,one_mul,min_eq_left V];exact⟨X,Subset.rfl,XO,It j o B G,(λk o _ z=>ZW<|le_trans (Tf j B z)<|ZY ((by gcongr;omega:_<=(3*s)^2*M))<|NB ((XO:9<=T).t<|NS (XO:300≠0) T) G)⟩
  |succ t l=>
   let⟨Y,y,r,b,O⟩:=l;let d:=min (2^t*s)<|q^2;let⟨Z,G,V,g,o⟩:=e.sf (le_min (J.t<|NI _ bP)<|J.t V) (min_le_right ..) m (y.t I) (λ_ S=>j _<|y S) b O;let f:min (2^(t+1)*s) (q^2)<=2*d:=by unfold d;rw[pow_succ',mul_assoc];omega
   exact⟨Z,G.t y,by rw[add_mul,one_mul];omega,λk x=>g k<|lt_of_lt_of_le x f,λk x=>o k<|x.t f⟩);rw[min_eq_right (m.t<|(NV (XD:1<2) n).le.trans<|NQ _ l:q^2<=2^(lg n)*s)] at r A;let x:dk Y:=λ_ e=>j _<|S e;refine⟨Y,(S.t O),x,?_,λk K=>A k<|K.t<|YW (XD:2≠0),HA x ((fc<|S.t O).tq e.b.iE) o e.e r (l.te V) m⟩;apply YU<|pow_pos (XO:0<T) 2;exact YY (NU (T^2) W) L<|nA n<|(NB (XO:2<=T) e.e).tq (sq T).s
end Wr
namespace Gr
variable{C w:Nat}
open Lb
lemma dK(c:0<C)w:∀ᶠ n in QT,∀P D,Dt P D n C->Kl.Rw P w->BF P n (10^10*lg n):=by
 let⟨K,V⟩:=Kl.SY c w;filter_upwards[Sg.z C 2,Fy<|K^16]with n j J;intro P D p W s R T X d q;let r:=max K s;have y:r^16<=n:=by rcases max_choice K s with h|h<;>simp only[r,h]<;>assumption
 have Q:s<=r:=le_max_right ..;have l:0<r:=R.te Q;have o:s<=n:=(YW ZS).t T;let⟨k,_,a,b⟩:=Br.bG R o;let H:=4*k;have f:2*n<=s*H:=QG;have O:s*H<=4*n:=QG;have g:n<=r^2*H:=(XO:n<=2*n).t<|f.t<|Zj<|Q.t<|YW XD;let⟨u,N,z,t⟩:=V n r H (le_max_left K s) ((NW l XO).t y) ((pow_le_pow_right₀ (show 1<=r from l) (by decide : 1300<=16*99)).t<|(pow_mul r 16 99).le.trans<|ZQ y) g _ _ p W;let⟨x,e,Y⟩:=j _ _ p;have i:s^3*x*r^5<=n:=by apply(NK (XD:2≠0)).1;calc _<=(r^3*x*r^5)^2:=XG
   _=x^2*r^16:=JR
   _<=_:=by rw[sq n];exact NB e y
 have Z:s^3*#X<=4*n^3:=by rw[pow_succ',mul_assoc];exact(NB o q).tq JR
 calc _<=(32*Sg.U n+5)*n^3:=ZW<|ZY (XZ<|NZ (Y H r u N z g t X d<|by apply YU<|pow_pos R 2;rw[<-mul_pow];exact jN) _)<|(XG:2*Sg.U n*(s^2*#X)*(s*H)+(s^3*x*r^5)*n^2+s^3*#X<=2*Sg.U n*(4*n^2)*(4*n)+n*n^2+4*n^3)
  _<=_:=Zj<|by unfold Sg.U lg;omega
end Gr
namespace Af
open Fl
open Wt hiding PC
variable{ι:Type*}{I:Finset ι}{P X Z:Finset Complex}{D E:Finset Real}{x y:Complex}{s:Real}{k n m K r q i j C T:Nat}{c:Nat×Nat}{f:MC}{G:Finset MC}{t:Qd}
open Mo
variable{τ:TR}{L₁:Finset<|Nat×Nat}{w:Nat}
open Vl Bl
def bT K(c:Nat×Nat):=(c.1,c.2/K)
def ba q K c:={d∈(mS q)|bT K d=bT K c}
def zn X q K c:=b0 (ba q K c)<|pQ X q
theorem sZ:zn X q K c⊆X:=λ_x h=>let⟨_,_,a⟩:=Xj h;pS a
lemma wt(O:0<K):#(ba q K c)<=K:=(Fo (λd=>d.2 % K) (λ_ _=>XQ<|Nat.mod_lt _ O) λa o b B p=>let⟨h,l⟩:=Prod.mk.inj<|(Qk o).2.t (Qk B).2.s;by grind[Xv,Ix]).t (Yc K).le
lemma Ek(O:0<K)(p:y∈zn X q K c):|(q:Real)*Fl.hH (Fl.sv q c.1) y-c.2|<=2*K:=by
 let⟨d,H,p⟩:=Xj p;let h:=Prod.mk.inj (Qk H).2;let o:=ZB p;unfold tB at o;rw[h.1]at o;let B:=Xv d.2 K;rw[h.2]at B;let z:=Xv c.2 K;let R:=Nat.mod_lt c.2 O;let l:=Nat.mod_lt d.2 O;let J:(c.2:Real)+1<=d.2+K:=by exact_mod_cast XO
 let a:(d.2:Real)+1<=c.2+K:=by exact_mod_cast XO
 exact QG
def mj X q K c:=tI (pQ X q c)×ˢ zn X q K c
def Ct X q T K c:={t∈(mj X q K c)|T^531<#(fx X t)}
theorem ui:mj X q K c⊆qd X:=fb (Tm pS) sZ
abbrev wX(V:0<K)(h:Rg X E T n q j)Y(hp:#P=n)R O H(u:r<=T):=show T^12*q^2*(∑c∈mS q,#(Ct X q T K c))<=K*n^4 by let l(c):#(Ct X q T K c)*(T^50*n)<=∑t∈mj X q K c,#(dm X E t):=le_trans (lower (Ct X q T K c) (λt=>#(dm X E t)) λt p=>le_of_not_gt λU=>(Qk p).2.ng<|Mo.bound h.bg Y hp R O H u (ui (Qk p).1) U.le)<|Xf YD;let p:=ft (s:=mS q) λc _=>l c;rw[<-Zl]at p;have:=h.bg;have:0<n:=XO;let l:=h.b<|λ_ m=>gD m;let Q:=(NU (q^2) p).t<|XZ<|ft λc _=>(by
 let M:=mj X q K c;have v(t)(B:t∈M):dm X E t⊆lf X E:=λ_ m=>Xk ⟨t,ui B,m⟩;have H(y):WG M (dm X E) y<=(Fl.Z (nG X E y) q c)^3*(∑d∈ba q K c,Fl.Z (nG X E y) q d):=by refine(fc (t:=mj (nG X E y) q K c)<|λz O=>let⟨O,A⟩:=Qk O;let⟨h,l⟩:=QV O;let⟨o,p⟩:=QV (Qk A).2;let⟨d,L,O⟩:=Xj l;Xa ⟨let⟨h,l⟩:=QV h;let⟨o,p⟩:=QV o;let⟨a,b,e⟩:=XJ h;Xa ⟨XK ⟨QH ⟨(XJ o).1,(Qk a).2⟩,QH ⟨(XJ o).2.1,(Qk b).2⟩,e⟩,QH ⟨p,(Qk l).2⟩⟩,Xk ⟨d,L,QH ⟨p,(Qk O).2⟩⟩⟩).t ?_;rw[mj,Fa];exact NB (TI _)<|UL
 have J:=ft (s:=lf X E) λy _=>H y;rw[Sw.oa] at J;exact le_trans (le_of_eq<|nN rfl λt B=>by rw[Uq.2<|v _ B]) J:_<=∑y∈lf X E,(Fl.Z (nG X E y) q c)^3*(∑d∈ba q K c,Fl.Z (nG X E y) q d));rw[YF] at Q;let o:=ft (s:=lf X E) λy _=>(let f:=Fl.Z (nG X E y) q;(let g (c:Nat×Nat)(d:Nat×Nat):=if bT K d=bT K c then(f c)^4 else 0;let O (c:Nat×Nat):(∑d∈mS q,g c d)<=K*(f c)^4:=by unfold g;rw[<-kF,Fq,smul_eq_mul];exact Zj<|wt V
  let H (c:Nat×Nat):(f c)^3*(∑d∈ba q K c,f d)<=(∑d∈mS q,g c d)+(∑d∈mS q,g d c):=by rw[VF,<-sS];apply le_trans _<|Xf<|show ba q K c⊆mS q from YD;apply ft;intro d p;let o:=ZB p;unfold g;rw[ite_eq_left o,ite_eq_left o.s];rcases le_total (f d)<|f c with h|h;exact(XZ h).t (by rw[pow_succ _ 3];omega);exact(Zj<|ZQ h).t<|by rw[pow_succ (f d) 3];omega
  (ft λc _=>H c).t<|by rw[sS,YF (f:=λc d=>g d c)];let l:=ft (s:=mS q) λc _=>O c;rw[<-VF] at l;exact QG:(∑c∈mS q,(f c)^3*_)<=2*K*∑c∈mS q,(f c)^4));rw[<-VF] at o;apply YU (bP:0<T^38*n);linarith only[(Q.t<|XZ o),NU (2*K) l,nA (K*n^5) ((Zj XO).tq (pow_succ' ..).s:2*T^37<=T^38)]
def SQ X n T q K:=T^100*q^2*(∑c∈mS q,#(Ct X q (T^500) K c))<=K*n^4
theorem Jp(g:0<K)(h:BJ P X D n C T q j)(hw:T^40<=q)(J:Cw P (T^500) n):∃Y⊆X,∃E⊆D,Sc Y E n T q/\SQ Y n T q K:=let E:=Gc D n T q j;have o:E⊆D:=YD;let⟨Y,l,A⟩:=Ku h.Np h.bg h.z<|(Zj<|NW h.pos XO).t h.f;have O:=h.pos;⟨Y,l,E,o,⟨h.bg,h.e,h.fT,hw,λp m=>h.UN _<|l m,(fc l).t h.u,A.mY,λd R c=>(XZ<|fc<|UF _ l).t<|h.i _ R c,(fc o).t h.cy,cI<|Yr ..,(XZ<|fc<|UF _<|fb l l).t h.f,h.hH,λu H Q=>Mo.fw (Gx (h.p l) H Q) Q h.b.iE (λr a W o V=>(J r a W o V).t XG) (l.t h.sub) A<|(pow_le_pow_right₀ (show 1<=T from O) XO).t H⟩,have U:=wX g (Gx (h.p l) le_rfl h.hH) h.hH h.b.iE J (l.t h.sub) A<|pow_le_pow_right₀ (show 1<=T from O) XD;le_trans (Zj<|Zj<|(pow_le_pow_right₀ (show 1<=T from O) XO).t<|YW XD) U⟩
abbrev PM(o:0<K)(R:Dt P D n C)z J(O:C<=T)Q(W:q=2^j)g hw B(l:2<=k)h V:=(let⟨_X,p⟩:=base R z J O Q W g B l h;let⟨Y,u,H⟩:=Jp o p hw V;⟨Y,u.t p.sub,H⟩:∃X⊆P,∃E⊆D,Sc X E n T q/\SQ X n T q K)
lemma lC(o:∀c∈L₁,tB q c x)(h:∀c∈L₁,c.1=w):#L₁<=3:=by let H:Ij UP _:=λ_ p _ r=>Ix<|(h _ p).t (h _ r).s;rw[<-Fj H];refine Wr.sR λi H j O=>?_;apply ZK H;intro c m;apply ZK O;intro d l;let B:=Xm<|o c m;let R:=Xm<|o d l;rw[h _ m]at B;rw[h _ l]at R;exact_mod_cast(XL:(c.2:Real)<=d.2+2)
abbrev SR o l(p:tB q c x)(O:y∈zn X q K c):=show|aO q c x-aO q c y|<=3*(K:Real)by let h:=(abs_sub ..).t<|add_le_add p<|Ek l O;rw[sub_sub_sub_cancel_right,<-lh,<-lh,Ul o,Ul o,add_sub_add_right_eq_sub]at h;linarith[h,(Qh l:(1:Real)<=K)]
section
variable(h:Sc X E n T q)(z:0<K)(hw:K*T^40<=q)
include h z hw
abbrev Sr(p:c∈mS q)J(W:y∈zn X q K c)(l:Bl.fR T ‖x-y‖):=let V:=x.re-y.re;show 1<=4*(T:Real)^20*|V|by
 let o:0<(q:Real):=by exact_mod_cast qs h
 apply le_of_mul_le_mul_left _ o;linarith only[show(6:Real)*K*T^20<=q by exact_mod_cast(by rw[mul_comm 6,mul_assoc];exact(NU K<|(Zj<|ma h).t<|(pow_succ' T 20).ge.t<|up h).t hw),mul_le_mul_of_nonneg_left (by
  let H:=XM<|ZE p;let h:=Jx<|x-y;rw[Kx,Nx]at h;let p:(q:Real)*|x.im-y.im|<=3*K+q*|V|:=by
   conv_lhs=>lhs;rw[<-abs_of_nonneg<|NH (α:=Real) q]
   rw[<-abs_mul,show(q:Real)*(x.im-y.im)=aO q c x-aO q c y-c.1*V by unfold aO;ring];refine(abs_sub ..).t<|add_le_add (SR XO z J W) ?_;rw[abs_mul,abs_of_nonneg<|NH _];exact XG
  exact YA p<|mul_le_mul_of_nonneg_left h<|NH q:(q:Real)*‖x-y‖<=3*K+2*q*|V|) (bP:0<=(T:Real)^20),mul_le_mul_of_nonneg_left l o.le]
end
def gP X(E:Finset Real)q T K c:={z∈{z∈(pQ X q c×ˢ zn X q K c)|LK z∉E}|Bl.fR T<|LK z}
section
variable(h:Sc X E n T q)(g:0<K)(hw:K*T^40<=q)
include h g hw
theorem ny:T^162*(∑c∈mS q,#(gP X E q T K c))<=K*n^2:=by let F:={z∈(LO X E)|Bl.fR T<|LK z};let p(c:Nat×Nat)(z:PC):=tB q c z.1/\z.2∈zn X q K c;let O(c):gP X E q T K c⊆l (p c) F:=λz N=>let⟨N,J⟩:=Qk N;let⟨o,B⟩:=QV<|ZA N;QH ⟨QH ⟨QH ⟨ZL (pS o)<|sZ B,(Qk N).2⟩,J⟩,ZB o,B⟩;let Q(z)(N:z∈F):#{c∈(mS q)|p c z}<=K*T^21:=(let a:={c∈mS q|p c z};let b:∀c∈a,tB q c z.1:=QG;let e:∀c∈a,z.2∈zn X q K c:=(λ_ m=>(ZB m).2);let f:=ZB N;by
 have H:#(i0 QP a)<=24*K*T^20+1:=by refine Wr.sR λi M j L=>?_;apply ZK M;intro c m;apply ZK L;intro d N;exact Qh (by grind[le_abs_self<|(c.1:Real)-d.1,mul_le_mul_of_nonneg_left (by rw[<-abs_mul,show((c.1:Real)-d.1)*(z.1.re-z.2.re)=(aO q c z.1-aO q c z.2)-(aO q d z.1-aO q d z.2)by unfold aO;ring];exact(abs_sub ..).t<|(add_le_add (SR (qs h) g (b _ m)<|e _ m)<|SR (qs h) g (b _ N)<|e _ N).tq JR:|(c.1:Real)-d.1| *|z.1.re-z.2.re|<=6*K) (bP:0<=(T:Real)^20),mul_le_mul_of_nonneg_left (Sr h g hw (YD m) (b _ m) (e _ m) f)<|abs_nonneg<|(c.1:Real)-d.1]:(c.1:Real)<=d.1+24*K*(T:Real)^20)
 have p:=cB QP (λ_ m=>QF _ m)<|λw _=>lC (λc m=>b c (Qk m).1)<|λ_ m=>(Qk m).2;have V:75*(K*T^20)<=K*T^21:=(Zj<|ma h).tq JR;linarith[NX g<|pow_pos (pos h) 20]);refine(XZ<|ft λc _=>fc<|O c).t ?_;rw[SW _ _ p];exact(XZ<|(Ur _ _ Q).t<|Zj YE).t<|(le_of_eq JR).t<|NU K h.LO
def cZ X E n T q:=aK X E n T q ∅
def sa X E n T q K:={c∈(cZ X E n T q)|T^13*q*#(zn X q K c)<K*n}
lemma oc:T^7*#(sa X E n T q K)<=q^2:=by
 let I:=sa X E n T q K;let H:I⊆mS q:=λ_ m=>ZA (Xr (Qk m).1).1;let O:T^8*#I<=#(i0 (bT K)<|mS q)*K:=by refine Wr.ch (bT K) (λ_ m=>QF _<|H m) λz _=>?_;let U:={c∈I|bT K c=z};change T^8*#U<=K;rcases U.eN with l|⟨c,p⟩;simp[l];let a:∀d∈U,bT K d=bT K c:=λd o=>(ZB o).t (ZB p).s;let F:=zn X q K c;let J:(∑d∈U,#(pQ X q d))<=#F*3:=(by let O(d)(l:d∈U):pQ X q d⊆f0 (tB q d) F:=λx p=>QH ⟨Xk ⟨d,QH ⟨(show U⊆mS q from YD.t H) l,a d l⟩,p⟩,(Qk p).2⟩;refine(ft λd l=>fc<|O d l).t ?_;rw[SW _ _<|tB q];apply Ur;exact λx _=>lC (w:=c.1) (λd l=>(Qk l).2)<|λd l=>(Prod.mk.inj<|a d (Qk l).1).1);have L:=lower U _<|λd o=>(Qk (Xr (Qk (Qk o).1).1).1).2.1;rw[<-VF]at L;apply YV<|Np h;linarith only[NU (T^8)<|L.t<|XZ J,nA (q*#F) ((Zj<|ma h).tq (pow_succ' ..).s:3*T^12<=T^13),ZB (Qk p).1]
 rw[mul_comm _ K] at O;apply YU (XD:0<65);exact(le_of_eq (mul_assoc ..).s).t<|(Zj<|(Zj<|ma h).tq (pow_succ' ..).s).t<|O.t<|let b:=g;have l:=NU K<|fc (by intro x L;obtain⟨d,o,rfl⟩:=QJ L;exact Xa ⟨(QV o).1,XQ<|ZN<|Nat.div_le_div_right (XM (QV o).2).le⟩:i0 (bT K) (mS q)⊆_);by rw[Fa,Yc,Yc] at l;exact YY l (NU q<|Uv (64*q) K)<|NU q<|(NQ _<|pow_pos (pos h) 40).t hw
end
def o X E n T q K c:=K*n<=T^13*q*#(zn X q K c)/\T^80*q^2*#(gP X E q T K c)<=K*n^2/\T^70*q^4*#(Ct X q (T^500) K c)<=K*n^4
def Go X E n T q K:=l (o X E n T q K)<|cZ X E n T q
abbrev Ai(h:c∈Go X E n T q K):=Qk<|ZV (Qk h).1
abbrev nF(h:Sc X E n T q)(o:0<K)W(J:SQ X n T q K):=by
 let R:=cZ X E n T q;let F:=sa X E n T q K;let U:={c∈(mS q)|K*n^2<T^80*q^2*#(gP X E q T K c)};let V:={c∈(mS q)|K*n^4<T^70*q^4*#(Ct X q (T^500) K c)};let I:=Go X E n T q K;have a:=Np h;have z:T^10*#U<=q^2:=ec _ bP<|(le_of_eq (JR:_=q^2*(T^90*∑c∈mS q,#(gP X E q T K c)))).t<|XZ<|(Zj<|up h).t<|ny h o W;have g:T^10*#V<=q^2:=ec _ bP<|(le_of_eq (JR:_=q^2*(T^80*q^2*∑c∈mS q,#(Ct X q (T^500) K c)))).t<|XZ<|(Zj<|Zj<|up h).t J;have Y:R⊆I∪F∪U∪V:=by intro c l;simp only[ZF,I,F,U,V,Go,sa,FN,((Qk (Xr l).1).1),true_and];by_contra B;push Not at B;exact B.1.1.1 l ⟨B.1.1.2 l,B.1.2,B.2⟩
 have u:q^2<=T^5*#R:=(by
  let f c:=#(pQ X q c);let M:=mS q;let R:=aK X E n T q<|∅;let I:={c∈M|n<=T^4*q*f c};have O:T^2*q^2<=T^6*#I+64*q^2:=by
   have K:T^4*q*(∑c∈M\I,f c)<=64*q^2*n:=by rw[VF];exact(Ur _ _ λc o=>let⟨o,p⟩:=Xr o;QG).t<|Zj<|(fc Yd).t<|by simp[M,mS];exact le_of_eq JR
   apply YV<|Np h;have B:=oa h;rw[<-(HZ YD:(∑c∈M\I,f c)+∑c∈I,f c=∑c∈M,f c)] at B;linarith[show T^4*q*(∑c∈I,f c)<=#I*(T^6*n) by rw[VF];apply Ur;intro c o;rw[mul_assoc];exact(XZ<|uP h<|ZA o).tq JR,K,NU (T^2*q) B]
  change q^2<=T^5*#R;by_contra! l;have Q:=h.bg;linarith[O,NU T<|show T^5*#I<=2*q^2 by exact YY (NU (T^5)<|GB (s:=I) (t:=R)) (((Zj<|up h).t<|Iv h ZS:T^5*#(I \ R)<=q^2)) l,nA (q^2) (jN:2*T+65<=T^2),pow_pos (qs h) 2]);have H:T^7*#U<=q^2:=(Zj<|up h).t z;have Q:T^7*#V<=q^2:=(Zj<|up h).t g;have B:2*T^5<=T^6:=(Zj<|ma h).tq JR;change q^2<=T^6*#I;linarith only[u,oc h o W,H,Q,NU (T^5)<|by exact(fc Y).t<|YG.t<|NZ (YG.t<|NZ YG _) _,nA #I B,nA (#F+#U+#V) ((Zj<|ma h).t<|(pow_succ' T 5).ge.t<|up h:6*T^5<=T^7)]
def Lg(Z:Finset Complex)(E:Finset Real)T x:={y∈Z|‖x-y‖∉E/\Bl.fR T ‖x-y‖}
theorem bk(f:Complex->Nat)(o:0< m)(p:64*(∑x∈X,f x)<=#X*m):4*#(l (λx=>m<16*f x) X)<=#X:=by let V:={x∈X|m<16*f x};let h:=lower V _<|λx J=>(ZB J).le;rw[<-VF]at h;apply YV o;change 4*#V*m<=#X*m;linarith[h.t<|XZ<|Xf<|YD,p]
lemma gA(o:0<K)(p:0<q)(O:x∈zn X q K c)(h:tB q c y):(q:Real)*|La q c x-La q c y|<=3*K:=let l:0<‖RV q c‖:=(XB:0<(q:Real)).te<|rB ..;(mul_le_mul_of_nonneg_right (rB q c) bP).t<|by rw[(by unfold La sP;rw[<-Kx,<-mul_sub,div_mul_eq_mul_div,Complex.div_ofReal_im];congr 1;simp[XC,Kx,Nx,RV,aO];ring:La q c x-La q c y=(aO q c x-aO q c y)/‖RV q c‖),abs_div,abs_of_pos l,mul_div_cancel₀ _ l.ne',abs_sub_comm];exact SR p o h O
theorem oG(O:0<K)(h:‖x‖<=8)(H:‖y‖<=8)(o:(q:Real)*|x.im|<=2)(p:(q:Real)*|y.im|<=3*K):(q:Real)*|cx x y|<=40*K:=(mul_le_mul_of_nonneg_left (abs_sub ..) bP).t<|by rw[abs_mul,abs_mul];linarith[(mul_le_mul ((Hx x).t h) p bP hN),(mul_le_mul ((Hx y).t H) o bP hN),(by exact_mod_cast O:(1:Real)<=K)]
def pa(q K:Nat)(c:Nat×Nat)(x:Complex):ℤ:=⌊((q/K:Nat):Real)^2*lN q c x⌋
section
variable(h:Sc X E n T q)
include h
theorem bw K s:#(tk (q/K) T s)<=T^64:=by
 let l:#(g (q/K) T s)<=2*T^63+1:=by rw[g,IQ,Int.toNat_le];push_cast;omega
 let o:6*T^63<=T^64:=(Zj<|ma h).tq JR;have:=pow_pos (pos h) 63;exact YG.t<|(NJ l<|Xd.trans l).t XO
abbrev bW B Y i:=let Z:=rD (dP E T) (tk (q/K) T) i;show q^2*#Z<=T^565*K^2*n by
 let L:=Z;have U:#(i0 (iX<|q^2) L)<=12*T^63*K^2+1:=by
  refine Wr.sR λu N v O=>?_;apply ZK N;intro x g;apply ZK O;intro y V;have N:=(ck ..).1 (Qk g).2;have O:=(ck ..).1 (Qk V).2;let p:Nat:=q/K;have hp:0<p:=jv Y B;have J:(p:Real)^2*(x-y)<=3*(T:Real)^63:=by
   have l:(iX (p^2) x:Real)<=iX (p^2) y+2*(T:Real)^63:=by exact_mod_cast(Qh (XO:(iX ((q/K)^2) x:ℤ)<=iX ((q/K)^2) y+2*(T:ℤ)^63))
   have hy':=(oI<|ZA V).le;have O:=QN (bP:0<=((p^2:Nat):Real)*y);have M:=Nz<|((p^2:Nat):Real)*x;unfold iX at l;rw[Ny]at l O M;linarith only[O,M,l,(by exact_mod_cast pow_pos (pos h) 63:(1:Real)<=(T:Real)^63)]
  apply Wr.Ff<|have:=oI (Qk g).1;bP;push_cast;rcases le_total x y with o|o;exact(sub_nonpos.2<|mul_le_mul_of_nonneg_left o<|sq_nonneg _).t bP;exact YA (mul_le_mul_of_nonneg_right (by exact_mod_cast Nw ((qv _ B).le.trans<|(NU K<|by change p+1<=2*p;omega).tq JR) 2:(q:Real)^2<=(2*(p:Real)*K)^2)<|XY o)<|mul_le_mul_of_nonneg_right J<|sq_nonneg (K:Real)
 have H (u)(_:u∈i0 (iX<|q^2) L):q^2*#{z∈L|iX (q^2) z=u}<=T^500*n:=(XZ<|fc<|UF _<|show L⊆E from YD.t YD).t<|h.qt u;have a:=Ur _ _ H;rw[<-VF,fF,Yi<|λz J=>QF _ J] at a;exact a.t<|(Zj<|U.t (by exact YA (nA (K^2) ((Zj<|ma h).t<|(pow_succ' _ _).ge.t<|up h:13*T^63<=T^65))<|NX (pow_pos (pos h) 63)<|pow_pos B 2:_<=T^65*K^2)).tq JR
end
abbrev gs X E T q K c:=vT X (pQ X q c) (dP E T) (tk (q/K) T)<|pa q K c
def qI X E n T q K c:=T^30*Bl.fe T*q^3*th (pQ X q c) (cb X) (dP E T) (tk (q/K) T) (pa q K c)<=K*n^4
def Ed X E T q K c t:={x∈(fK (zn X q K c) (dP E T) t)|#(fx X (t,x))<=(T^500)^531}
def pK X E n T q K c:={t∈(dS (pQ X q c)<|dP E T)|K*n<=T^14*q*#(Ed X E T q K c t)/\Bl.fe T*#(gs X E T q K c t)<=K*n}
abbrev pk(m:τ∈pK X E n T q K c):=Sb<|ZA m
theorem pG(m:τ∈pK X E n T q K c):Bl.fR T ‖τ.1.1-τ.1.2‖:=ZB (Qk (QV (Qk (Qk m).1).1).1).2
def wT X T q K c t:={x∈(zn X q K c)|(T^500)^531<#(fx X (t,x))}
theorem SY(h:Sc X E n T q)(R:0<K)(Q:c∈Go X E n T q K)(W:qI X E n T q K c):n^3<=T^20*q^3*#(pK X E n T q K c):=by
 let hk:=R;let b:=Q;let N:=zn X q K c;obtain⟨Y,g,hu,v,p⟩:∃Y⊆pQ X q c,n<=T^6*q*#Y/\AF Y (dP E T)/\∀x∈Y,8*#(mI N (dP E T) x)<=#N:=(by
  obtain⟨O,p⟩:=Ai b;obtain⟨R,F,_⟩:=ZB b;let Z:=N;let A:=pQ X q c;let U:={x∈A|#A<16*#(mI A (dP E T) x)};let V:={x∈A|#Z<16*#(Lg Z E T x)};have e:0<#A:=NY<|(Np h).te p.1;have hb:0<#Z:=NY<|(NX hk<|Np h).te R;have hu:4*#U<=#A:=bk _ e<|by rw[Mn,<-sq];exact(Zj<|(Bl.ma h).t<|YW XD).t<|Eh h O p
  have v:4*#V<=#A:=by
    apply bk _ hb;have H:(∑x∈A,#(Lg Z E T x))=#(gP X E q T K c):=by rw[gP,filter_filter,FW,Zc];simp only[Lg,A,Z,FW,LK];apply nN rfl;intro x _;apply nN rfl;intro y _;by_cases h:‖x-y‖∉E/\Bl.fR T ‖x-y‖<;>simp only[h,↓reduceIte]
    rw[H];apply YU<|NX (pow_pos (pos h) 17)<|pow_pos (qs h) 2;have Q:64*T^17<=T^80:=(Zj<|ma h).t
     <|(pow_succ' T 17).ge.t<|up h;change T^17*q^2*(64*#(gP X E q T K c))<=T^17*q^2*(#(pQ X q c)*#N);exact YY (nA (q^2*#(gP X E q T K c)) Q) F<|NB p.1 R
  let Y:=A \ (U∪V);have g:#A<=2*#Y:=by have:=GB (s:=A) (t:=U∪V);unfold Y;have:=cu U V;omega
  refine⟨Y,Yd,p.1.t<|(XZ g).t ?_,?_,?_⟩
  ·have o:2*T^4<=T^6:=(Zj<|ma h).t
     <|(pow_succ' T 4).ge.t<|up h;exact Yk<|nA (q*#Y) o
  ·intro x l;obtain⟨l,o⟩:=Xr l;have J:=le_of_not_gt λh=>o<|Vf _<|ZD l h;have H:mI Y (dP E T) x⊆mI A (dP E T) x:=UF _ Yd;exact YY (fc H) J g
  intro x l;obtain⟨l,o⟩:=Xr l;exact let a:=le_of_not_gt λh=>o<|FR _<|ZD l h;by
   let V:=b0 (ba q K c)<|λd=>nR X q T d x;let p:mI N (dP E T) x⊆Lg N E T x∪V:=by intro y l;obtain⟨l,o⟩:=Qk l;by_cases B:Bl.fR T ‖y-x‖;refine Vf _<|ZD l ?_;rw[norm_sub_rev];exact⟨λh=>o<|ZD h B,B⟩;obtain⟨d,o,l⟩:=Xj l;exact FR _<|Xk ⟨d,o,ZD l B⟩
   let O:T^18*q*#V<=K*n:=by refine(XZ UL).t ?_;rw[VF];exact(Ur _ _<|λi hi=>nB h le_rfl h.Wi (Qk hi).1 x).t<|Zj<|wt hk
   have J:16*T^13<=T^18:=(Zj<|ma h).t<|(pow_succ' T 13).ge.t<|up h;have Q:16*#V<=#N:=by apply YU<|NX (pow_pos (pos h) 13)<|qs h;exact YY (nA (q*#V) J) O R
   linarith only[(fc p).t YG,a,Q]);obtain⟨e,_,L⟩:=ZB Q;let S:=dS Y<|dP E T;have he:T*n^3<=T^20*q^3*#S:=by have o:T*4<=T^2:=(XZ<|ma h).tq (sq T).s;rw[(JR:T^20*q^3*#S=T^2*(T^6*q)^3*#S)];have M:#Y^3<=4*#S:=Ga v;have l:=Nw hu 3;rw[mul_pow] at l;exact(NU T<|l.t<|XZ M).t<|(le_of_eq JR).t<|Zj<|Zj o
 have B:=lower S _ (λt H=>(show K*n<=(if t∈pK X E n T q K c then 1 else 0)*(K*n)+4*T^13*q*#(wT X T q K c t)+Bl.fe T*#(gs X E T q K c t) by
  by_cases B:t∈pK X E n T q K c
  ·rw[ite_eq_left B,one_mul];omega
  rw[ite_eq_right B,Mz,zero_add];by_cases v:Bl.fe T*#(gs X E T q K c t)<=K*n
  · let F:=lt_of_not_ge λL=>B<|QH ⟨Gm g H,L,v⟩;let M:fK N (dP E T) t⊆Ed X E T q K c t∪wT X T q K c t:=by intro x l;obtain⟨l,p⟩:=Qk l;rcases le_or_gt #(fx X (t,x)) ((T^500)^531) with o|o;exact Vf _<|QH ⟨ZD l p,o⟩;exact FR _<|ZD l o
    let p:=(Rh<|(let Z:=N;let D:=dP E T;show 8*#{x∈Z|¬kD D t x}<=3*#Z by
     let⟨l,R⟩:=QV<|Sb H;let⟨e,B,_⟩:=XJ l;let l:=Mi (I:=Z) (p:=λx=>‖x-t.1.1‖∈D) (q:=λx=>‖x-t.1.2‖∈D/\‖x-t.2‖∈D);exact le_trans (XZ<|(fc λ_ O=>let⟨O,W⟩:=Qk O;QH ⟨O,W⟩).t<|l.t<|NJ (le_refl _)<|Mi (I:=Z) (p:=λx=>‖x-t.1.2‖∈D) (q:=λx=>‖x-t.2‖∈D))<|by unfold mI at p;linarith only[p _ e,p _ B,p _ R]).t<|Zj XD).t<|XZ<|(fc M).t YG;have O:4*T^13*q<=T^14*q:=Zj<|(Zj<|ma h).tq (pow_succ' _ _).s;exact le_trans (YY e (NU (T^13*q) p)<|(Zj O).tl F:K*n<=4*T^13*q*#(wT X T q K c t))<|VN ..
  omega));rw[sS,sS,<-Zl,<-FW,<-VF,<-VF] at B;have l:=fc<|show{t∈S|t∈pK X E n T q K c}⊆pK X E n T q K c from λ_ m=>ZB m;have hw:(∑t∈S,#(wT X T q K c t))<=#(Ct X q (T^500) K c):=(le_trans (Xf<|λ_ m=>Tm g<|Sb m)<|by rw[Ct,mj,FW,Zc];simp only[wT,FW,le_refl]);have o:=B.t<|NJ (NJ (Zj l)<|XZ hw)<|XZ (let a:=pQ X q c;let D:=dP E T;let J:=tk (q/K) T;let w:=pa q K c;show (∑t∈S,#(vT X a D J w t))<=th a (cb X) D J w by
  let V:=rH a (cb X) D J w;let p (t:TR)(z:Complex):=t∈tI (pE a D J w z);let O (t:TR):vT X a D J w t=f0 (p t) V:=Subset.antisymm (λz l=>let⟨l,o⟩:=Qk l;QH ⟨QH ⟨l,ot (QV o).1⟩,o⟩) λ_ l=>QH ⟨(Qk (Qk l).1).1,(Qk l).2⟩;simp_rw[O];rw[SW _ _ p];exact ft λz _=>(fc λ_ h=>(Qk h).2).t<|TI _);have H:T^20*q^3*(4*T^13*q)<=T^70*q^4:=by rw[(JR:T^20*q^3*(4*T^13*q)=4*T^33*q^4)];exact Zj<|(Zj<|ma h).t<|(pow_succ' T 33).ge.t<|up h
 have hg:T^20*q^3*Bl.fe T<=T^30*Bl.fe T*q^3:=by rw[mul_right_comm];exact Zj<|Zj<|up h
 unfold qI at W;apply YV<|NX R<|Np h;have O:=(Zj<|ma h (u:=3)).t he;linarith only[nA (K*n) O,NU (T^20*q^3) o,(Zj H).t L,(Zj hg).t W]
def Y X E n T q K I:=b0 I<|pK X E n T q K
theorem bt:Y X E n T q K L₁⊆tI X:=λ_t l=>let⟨_c,_,h⟩:=Xj l;Tm pS<|pk h
variable(h:Sc X E n T q)
section
include h
abbrev mK H W l(R:∀c∈Go X E n T q K,qI X E n T q K c):=let F:=Go X E n T q K;(let I:=F;let Z:=Y X E n T q K I;let p(c:Nat×Nat)(z:TR):=z∈pK X E n T q K c;let o(c)(O:c∈I):n^3<=T^20*q^3*#(f0 (p c) Z):=(SY h H O<|R c O).t<|XZ<|fc<|λ_ l=>QH ⟨Xk ⟨c,O,l⟩,l⟩;let J(z)(l:z∈Z):#{c∈I|p c z}<=T^21:=let⟨c,_,Q⟩:=Xj l;let o(u)(m:u∈{c∈I|p c z}):=XJ<|ZE<|pk (Qk m).2;shared h le_rfl h.Wi (λu m=>(Ai<|ZA m).1) (λu m=>ZB (o u m).1) (λu m=>ZB (o u m).2.1)<|pG Q;let B:=lower I _ o;by rw[<-VF,SW I Z p]at B;exact NO (ZW<|ZY ((ZT<|nF h H W l:_<=T^6*#I*n^3))<|(ZU<|B.t<|ZU<|Ur Z _ J:_<=T^6*(T^20*q^3*(#Z*T^21))))<|pow_pos (qs h) 2:n^3<=T^47*q*#(Y X E n T q K F))
theorem Sj:q^2*#(i0 Ei<|Y X E n T q K L₁)<=T^1802*n^3:=by
 let L:=i0 Ei<|Y X E n T q K L₁;let Q(z)(l:z∈L):z.2∈E×ˢ E/\z.1∈Ln (dP E T) (tk q T) z.2:=by apply ZK l;intro x O;let⟨c,_,O⟩:=Xj O;let⟨o,l⟩:=QV<|pk O;let⟨p,F,_⟩:=XJ o;let⟨g,R,A⟩:=Qk<|ZA O;let G:=Bl.TK q c;refine⟨Xa ⟨ZA R,ZA A⟩,Xk ⟨(G x.2-G x.1.1,G x.2-G x.1.2),ZL ((Qk<|RH h R<|Tt h l p).2)<|(Qk<|RH h A<|Tt h l F).2,?_⟩⟩;simpa[sub_sub_sub_cancel_left,Js,Ei,Sq]using(RH h (Qk<|ZE g).2<|Tt h p F)
 let U:=T^600;let V(p)(_:p∈E×ˢ E):q^2*#{z∈L|z.2=p}<=U^3*n:=by refine le_trans (XZ<|Fo QP ?_ ?_)<|let a:GA (dP E T) (tk q T) n U q:=⟨λ_ m=>oI m,YE.t<|h.h.t<|Zj<|YW XD,λr=>(Tk h r).t<|up h,λi=>(qt h i).t<|Zj<|up h⟩;(by refine(XZ UL).t ?_;rw[VF];refine(Ur _ _<|λi _=>a.cS _).t ?_;rw[Fa];exact(Zj<|NB (a.wt _)<|a.wt _).tq JR:q^2*#(Ln (dP E T) (tk q T) p)<=_);intro z l;grind;exact λz l x O H=>QG
 let J:=Ur _ _ V;rw[<-VF,fF,Yi QA,Fa] at J;exact J.t<|(Zj<|NB h.h h.h).tq<|by rw[<-pow_mul];ring
end
variable(U:0<K)
include h U
theorem RO(ht:τ∈pK X E n T q K c)(l:Mt.UN f)(O:sn f τ∈Y X E n T q K L₁):K*n<=T^14*q*#{y∈(gs X E T q K c τ)|eT X (T^500)<|sN f (τ,y)}:=by let⟨e,_,p⟩:=Xj O;refine(Qk p).2.1.t<|XZ<|Fo (At<|nv f) ?_ (inj l.nv).injOn;intro x o;refine QH ⟨(let hs:=p;by
 let⟨o,hl⟩:=Qk (Qk o).1;let⟨he,hz⟩:=QV<|pk ht;let⟨J,hb,hn⟩:=XJ he;let⟨p,O,_⟩:=XJ (QV<|pk hs).1;have hm:At (nv f) (sn f τ).1.1∈pQ X q c:=by change At (nv f) (At f _)∈_;rwa[uN l]
 have hh (y)(hy:y∈pQ X q c)(hd:‖x-At f y‖∈dP E T):y∈pE (pQ X q c) (dP E T) (tk (q/K) T) (pa q K c) (At (nv f) x):=by let d:=(sn f τ).1.2;let g:=nv f;let i:=U;let k:=p;let m:=O;let r:=(show At (nv f) (sn f τ).1.2∈pQ X q c by change At (nv f) (At f _)∈_;rwa[uN l]);let s:=o;have hu:(q:Real)*|La q c (At g x)-La q c y|<=((T^21*K:Nat):Real):=(by
  let U:=i;let L:=r;let F:(q:Real)*|La q c (At g x)-La q c (At g d)|<=(T:Real)^20*(80*K):=(by
  let u:=sP q e;let M:=sP q c*g.1;let i:=((sn f τ).1.1)-d;let z:=x-d;have B:‖u‖=1:=sU (qs h) _;have hv:‖M‖=1:=by unfold M;rw[norm_mul,sU<|qs h,show ‖g.1‖=1 from l.nv,one_mul]
  have hz:‖z‖<=8:=km h (sZ s)<|pS m;have hw (y):(M*(y-d)).im=La q c (At g y)-La q c (At g d):=by unfold La M At;rw[<-Kx,<-mul_sub,add_sub_add_right_eq_sub,<-mul_sub,mul_assoc]
  have hm:(q:Real)*|(M*i).im|<=2:=by unfold i;rw[hw];exact LS (qs h) (Qk hm).2 (Qk L).2
  have H:=oG U (by rw[norm_mul,B,one_mul];exact(km h (pS k)<|pS m)) (by rw[norm_mul,B,one_mul];exact hz) (by unfold u i;rw[mul_sub,Kx];exact LS (qs h) (Qk k).2 (Qk m).2:(q:Real)*|(u*i).im|<=2) (show (q:Real)*|(u*z).im|<=3*K by unfold u z;rw[mul_sub,Kx];exact gA U (qs h) s (Qk m).2);rw[rM B,<-rM hv] at H;have k:|(M*z).re|+|(M*z).im|<=16:=have H:‖M*z‖<=8:=by rw[norm_mul,hv,one_mul];exact hz
   by linarith[Hx<|M*z,Ox<|M*z]
  rw[<-hw];exact(le_mul_of_one_le_left bP<|pG hs).t<|by rw[mul_assoc];exact mul_le_mul_of_nonneg_left (by have r:=mul_le_mul_of_nonneg_left (CQ (M*i)<|M*z)<|NH (α:=Real) q;rw[norm_mul,hv,one_mul] at r;linarith only[H,r,show(1:Real)<=K by exact Qh U,mul_le_mul hm k bP hN]) bP);rw[<-sub_add_sub_cancel _<|La q c<|At g d];exact(mul_le_mul_of_nonneg_left (abs_add_le ..) bP).t<|(mul_add ..).le.trans<|(add_le_add F<|LS (qs h) (Qk r).2 (Qk hy).2).t<|by exact_mod_cast(YA ((Zj<|(Zj<|ma h).tq (pow_succ' ..).s:82*T^20*K<=T^21*K))<|NX (pow_pos (pos h) 20) i));let V:=(q/K:Nat);refine QH ⟨hy,(let a:=At (nv f) x;let b:=i;let j:=?_;show Js (dP E T) (tk (q/K) T) (pa q K c) a y by
   refine QH ⟨j,(ck ..).2 ?_⟩;let o:=ao (qs h) (Qk j).2 hu;let N:=lN q c;let O:(V:Real)^2*|‖a-y‖-(|N a-N y|)|<=(T:Real)^62:=by apply le_of_mul_le_mul_left _<|sq_pos_of_pos (bP:0<(K:Real));rw[<-mul_assoc,<-mul_pow];rw[aC,Ny] at o;exact(mul_le_mul_of_nonneg_right (pow_le_pow_left₀ bP (by exact_mod_cast Uv q K) 2)<|abs_nonneg _).t<|o.tq JR
   rw[<-abs_of_nonneg<|sq_nonneg (V:Real),<-abs_mul,mul_sub] at O;let F:(T:Real)^62+2<=(T:Real)^63:=by let J:3*T^62<=T^63:=(Zj<|ma h).tq (pow_succ' ..).s;exact_mod_cast(by have:=pow_pos (pos h) 62;omega)
   let p:=QN (bP:0<=(((q/K)^2:Nat):Real)*‖a-y‖);have L:=Nz<|(((q/K)^2:Nat):Real)*‖a-y‖;rw[Ny] at p L;unfold iX;rw[Ny];exact_mod_cast (show (⌊(V:Real)^2*‖a-y‖⌋₊:Real)-(T:Real)^63<=|((pa q K c a-pa q K c y:ℤ):Real)|/\|((pa q K c a-pa q K c y:ℤ):Real)|<=(⌊(V:Real)^2*‖a-y‖⌋₊:Real)+(T:Real)^63 by constructor<;>linarith[Xm O,Xm<|show |((V:Real)^2*|N a-N y|)-(|((pa q K c a-pa q K c y:ℤ):Real)|)|<=1 by rw[<-abs_of_nonneg<|sq_nonneg (V:Real),<-abs_mul];refine(abs_abs_sub_abs_le_abs_sub ..).t ?_;unfold pa;rw[IU];exact Xo ⟨by linarith[IJ<|(V:Real)^2*N a,IH<|(V:Real)^2*N y],by linarith[IJ<|(V:Real)^2*N y,IH<|(V:Real)^2*N a]⟩]))⟩;rwa[<-pR l,rO l]
 exact QH ⟨Xk ⟨_,Tm pS<|pk ht,Xk ⟨_,(mF hn).2 ⟨l,Tm pS<|pk hs⟩,QF _<|sZ o⟩⟩,Xa ⟨XK ⟨hh _ J hl.1,hh _ hb hl.2.1,hn⟩,hh _ hz hl.2.2⟩⟩),?_⟩;change eT X (T^500) (sn f τ,At f<|At (nv f) x);rw[rO l];exact⟨Xa ⟨bt O,sZ (Qk (Qk o).1).1⟩,(Qk o).2⟩
theorem tX(Q:τ∈Y X E n T q K L₁)(a:∀f∈G,Mt.UN f)(J:∀f∈G,sn f τ∈Y X E n T q K L₁):T^2986*#G<=q:=by let⟨c,_,H⟩:=Xj Q;let L:=gs X E T q K c τ;let p(f:MC)(x:Complex):=eT X (T^500)<|sN f (τ,x);let o:=lower _ _<|λf l=>RO h U H (a f l)<|J f l;rw[<-VF,SW G L p]at o;refine NN ?_<|NX U<|Np h;rw[mul_assoc];refine(XZ<|o.t<|XZ<|Ur _ _<|λy _=>FC (X:=X) (T:=T^500) (t:=(τ,y)) (λf l=>a f (Qk l).1)<|λf l=>(Qk l).2).t ?_;rw[(JR:T^2986*(T^14*q*(#L*(T^500)^531))=q*(T^3000*(T^500)^531*#L))];exact XZ (ZB H).2
theorem Fh:T^2986*#(Y X E n T q K L₁)<=#(i0 Ei<|Y X E n T q K L₁)*(2*q):=by
 let R:=Y X E n T q K L₁;let Z:=T^2986;let B(r)(_:r∈i0 Ei R):Z*#{t∈R|Ei t=r}<=2*q:=by
  let V:={t∈R|Ei t=r};rcases V.eN with J|⟨t,O⟩;change Z*#V<=_;simp[J];let p:V⊆tI X:=YD.t bt;let l(u)(H:u∈V):#{f∈(fT X u)|sn f u∈V}<=q/Z:=by rw[JN<|pow_pos (pos h) _,mul_comm];exact tX h U (ZA H) (by grind[mF,TN]) QA
  exact(XZ<|Bh p l QG O).t<|(mul_left_comm ..).le.trans<|XZ<|Uv ..
 let l:=Ur _ _ B;rwa[<-VF,fF,Yi<|λz o=>QF _ o]at l
abbrev Ou W p:=let Z:=T^2986;(by
 by_contra! l;let J:=qs h;let B:=Np h;let R:=Y X E n T q K<|Go X E n T q K;let O:Z<=2*T^1849:=NN (ZW<|ZY (XZ<|XZ<|mK h U W p l)<|ZY ((XZ<|Fh h U:T^47*q^2*(Z*#R)<=_))<|(XZ<|Sj h:T^47*(2*q)*(q^2*#(i0 Ei R))<=_)) (bP:0<q*n^3);let H:3*T^1849<=Z:=(Zj<|ma h).t<|(pow_succ' T 1849).ge.t<|up h;have:=pow_pos (pos h) 1849;omega:∃c∈_,¬qI X E n T q K c)
end Af
namespace Fz
open Sh Bl Br
open Ck (SC uM)
variable{A B X Y:Finset Complex}{k n T J r:Nat}{D:Finset Real}{w:Complex->ℤ}{q l h t u H W:Nat}{x y:Complex}{i:ℤ}{j:Real->Finset ℤ}
structure Dm(A B:Finset Complex)(D:Finset Real)(J:Real->Finset ℤ)(w:Complex->ℤ)(n W u q H l:Nat):Prop extends SC n W u q H where
 BR:SC n (W^50) u q H
 a:GA D J n (W^50) q
 hR:#D<=W*n
 wt:∀r,#(J r)<=W
 iE:#A<=n
 mY:n<=W*q*#A fw:q*#A<=W*n
 lB:∀x∈A,∀y∈B,w x+w y∈uM q
 Dw:2<=l
 lv:(n0 B)
 f:∀y∈B,l<=#(pE A D J w y)lr:W^20*n^4<=W*q^3*#B*l^3
section
variable(Z:Dm A B D j w n W u q H l)
include Z
theorem DR:l<=#A:=let⟨y,c⟩:=Z.lv;(Z.f y c).t YE
theorem Oo:0<#A:=lt_of_lt_of_le (Zz Z.Dw)<|DR Z
theorem Jc:W^16*n*#A^3<=#B*l^3:=by apply YU<|NX Z.wp<|pow_pos Z.qp 3;exact ZZ<|ZY ((XZ<|Nw Z.fw 3:_<=W^17*n*(W*n)^3)) Z.lr
theorem gg:∃k,GG n W #A #B l k/\5*#A<=k:=let P:=Oo Z;let s:=Z.np;let o:=Z.wp;let f:10*W^6*n*#A^2<=#B*l^2:=by apply YV (have:=Z.Dw;XO:0<l);exact ZW<|ZY (NB (ZT<|ZT<|U Z.toSC 10 6 16)<|DR Z)<|Jc Z
 let⟨k,K,e,c⟩:=bG bP<|(NQ _ bP).t QG;let z:5*#A<=k:=by apply YU (bP:0<2*(W^6*n*#A));exact QG
 ⟨k,⟨K,e,c,by apply YU<|NX s P;calc _<=l*(#B*l^2):=ZZ<|(ZT<|NI _<|pow_pos o _).t<|Jc Z
  _<=_:=ZY (ZU c)<|ZU<|ZT<|ZT<|U Z.toSC 2 6 11,(by omega:#A<=k).t<|NI _ bP⟩,z⟩
end
section
open Fl (mS)
open Mo (pQ)
open Vl (Sc)
open Af
variable{K:Nat}{E:Finset Real}{c:Nat×Nat}
lemma ni(f:0<q)(c)(g:‖x‖<=5):|pa q K c x|<=6*(q:ℤ)^2:=by
 have e:=Hx<|sP q c*x;rw[norm_mul,sU f,one_mul]at e;let V:|lN q c x|<=5:=e.t g;let W:=(q/K:Nat);let T:=sq_nonneg (W:Real);let s:=mul_le_mul_of_nonneg_left (Xm V).1 T;let G:=mul_le_mul_of_nonneg_left (Xm V).2 T;let z:=IJ<|(W:Real)^2*lN q c x;let o:=IH<|(W:Real)^2*lN q c x;let P:(1:Real)<=q^2:=by exact_mod_cast pow_pos f 2
 let p:(W:Real)^2<=(q:Real)^2:=by exact_mod_cast Nw (Jk q K) 2
 unfold Af.pa;exact_mod_cast(QG:|(⌊(W:Real)^2*lN q c x⌋:Real)|<=6*(q:Real)^2)
theorem Ui(h:Sc X E n T q)(p:¬Af.qI X E n T q K c):∃l:Nat,2<=l/\∃B⊆cb X,(n0 B)/\(∀y∈B,l<=#(pE (pQ X q c) (dP E T) (tk (q/K) T) (pa q K c) y))/\K*n^4<=T^268532*q^3*#B*l^3:=let Q:=tk (q/K) T;let V:=Bl.rH (pQ X q c) (cb X) (dP E T) Q<|pa q K c;let d y:=#(pE (pQ X q c) (dP E T) Q (pa q K c) y);let s:K*n^4<T^30*Bl.fe T*q^3*∑y∈V,d y^3:=lt_of_not_ge p;let g(y)(m:y∈V):2<=d y:=(Qk m).2;let⟨l,p,B,o,Z,e,z⟩:=Ck.X d (by by_contra! e;simp[e]at s) (λ_ m=>lt_of_lt_of_le (XD:0<2)<|g _ m) (λ_ _=>YE.t<|(fc pS).t h.iE) (λi=>i^3) (λ_ _ h=>ZQ h)<|λ_ h=>bP;let⟨y,f⟩:=Z;⟨l,(by have:=(g _<|o f).tl (e _ f).2;omega),B,o.t YD,QG,QG,s.le.trans<|(XZ<|z.t<|Zj h.e).t<|by unfold Bl.fe;exact(le_of_eq (JR:_=8*(T^268531*q^3*#B*l^3))).t<|(Zj<|Bl.ma h).tq JR⟩
end
theorem Sf{o}(K:Tw o)(F:JC Y w k)A(i:ℤ):Cs.m (i0 (wS o)<|SA A Y w i) #A<|#A+k:=by
 have R(z:Complex):RB (A∪SJ Y w (i-w z))<|#A+k:=λc r=>by rw[filter_union];exact YG.t<|NJ (XF _ _)<|F ..
 have P(c):∃z,o z=c:=let⟨f,M⟩:=K.k ⟨0,0,c⟩;⟨f 0,by simpa using(M 0).s⟩
 constructor;refine⟨A,i0 o A,le_rfl,Xd,?_⟩;intro z Z;apply ZK Z;intro x g;rcases ZF.1 (ZA g)with g|g;exact QA;exact QA;intro y c r;obtain⟨z,rfl⟩:=P y;refine(fc ?_).t<|R z c r;intro x g;obtain⟨m,e,rfl⟩:=QJ<|ZA g;let⟨e,Z⟩:=Qk e;obtain⟨m,p,rfl⟩:=QJ e;refine ZD ?_<|(Qk g).2;obtain⟨e,C⟩:=Qk p;rcases ZF.1 e with e|e;exact Vf _ (QV e).1;exact FR _<|ZD ((QV e).1) (by rw[<-(K.inj Z),eq_sub_iff_add_eq];exact C);intro x c r;obtain⟨z,rfl⟩:=P c;refine(fc ?_).t (Xd.trans<|R x z r:#(i0 o _)<=_);intro y V;let⟨V,G⟩:=Qk V;obtain⟨m,e,rfl⟩:=QJ V;obtain⟨e,g⟩:=Qk e;obtain⟨m,p,rfl⟩:=QJ e;change‖o m.2-o z‖=r at G;rw[K.j]at G;refine QK ⟨m.2,ZD ?_ G,rfl⟩;obtain⟨e,C⟩:=Qk p;rcases ZF.1 e with e|e;exact FR _<|ZD QG (by rw[<-g,eq_sub_iff_add_eq,add_comm];exact C);exact QG
theorem Hk(h:Dm A B D j w n W u q H l)(c:Y⊆B)(e:4*#A*(W^50*n)<=q^2*l*k)(p:5*#A<=k)(g:∀i,#(SA A Y w i)<=k^2):Br.bL A Y w q<=2*W^2*#A*#B*k:=by refine(ft λi _=>(let a:JC Y w k:=(by
  intro i x r;let V:={y∈(SJ Y w i)|‖y-x‖=r};let U:=e0 (iG A D j w i) (x,r);let p(y:Complex)(c:Circle.Lb):=Circle.ps c y;let s (y)(m:y∈V):l<=2*#(f0 (p y) U):=let⟨m,e⟩:=Qk (Qk m).1;have:=((h.f _<|c m).t<|RD e).t<|(fc (by intro c g;by_cases e:c=(x,r);exact Ym.2<|Or.inl e;let⟨g,P⟩:=Qk g;exact QG:f0 (p y) (iG A D j w i)⊆nI (x,r) (f0 (p y) U))).t<|je ..;have:=h.Dw;XO;let o(c)(m:c∈U):#{y∈V|p y c}<=2:=Circle.tP (Ys.1 m).1 QA;let f:=lower _ _ s;rw[<-VF,SW V U p]at f;apply YU (NX (pow_pos h.qp _)<|Zz h.Dw:0<q^2*l);exact(le_of_eq (JR:q^2*l*#V=q^2*(#V*l))).t<|(XZ<|f.t<|XZ<|(Ur _ _ o).t<|Zj<|fc<|zb ..).t<|(le_of_eq JR).t<|(NU 4<|Wr.ch QP (λ_ m=>(mr.1 m).1) λx _=>(XZ<|Fo UP (by intro c f;rw[<-(Qk f).2];exact(mr.1 (Qk f).1).2)<|λ_ h _ g e=>QG).t<|h.a.cS<|i-w x).t<|(le_of_eq JR).t e);(by
 let Z:xo 2 (2*n)+1<=2*lg n:=by by_cases C:n=0;simp[C,lg];rw[mul_comm,Nat.log_mul_base ZS C];unfold lg;omega
 exact(fc<|λz c=>PR.hR ti c<|(Cs.LM ti (Sf ti a A i) (fI ti c).1).t<|XZ h.iE).t<|(Cs.fm (N:=2*k) ti (λ_ f=>Sf f a A i) XO QG).t<|(XZ Z).tq<|by unfold Sh.fe;ring:_<=Sh.fe n*#(SA A Y w i)*k))).t ?_;rw[<-Zl,<-VF];exact(Zj<|NB ((NI _ (XD:0<2)).t (oV h.toSC).1)<|(by unfold SA;rw[fF];exact YE.t<|Cs.na ..:_<=_).t<|XZ<|fc c).tq JR
theorem cn(h:Dm A B D j w n W u q H l)(e:Y⊆B)(s:∀i,W^40*n*#(SJ Y w i)<=#B*l):2*#Y<#B:=by
 by_contra! c;let⟨k,g,z⟩:=gg h;let p:=((let e:=(Nw (by simpa only[lk,pE,FW,Zc]using(lower _ _<|λy m=>h.f y<|e m)) 2).t<|(Lb.cL _<|TG w).t<|NB (lB (q:=0) ⟨h.a.pos,h.hR,h.wt,ZS⟩ A Y w) (by
   let P:uj Br.cx:=λ⟨⟨a,b⟩,⟨e,d⟩⟩⟨⟨p,q⟩,⟨r,s⟩⟩e=>by grind[Br.cx]
   refine(Fo Br.cx ?_ P.injOn).t UL;rintro⟨⟨y,x⟩,⟨O,z⟩⟩N;let⟨N,K⟩:=Qk N;let⟨g,c⟩:=QV N;let⟨g,f⟩:=Qk g;let⟨R,C⟩:=QV g;let⟨M,Z⟩:=QV (Qk c).1;let Q:=congrArg QP K;let S:w y-w x=w O-w z:=congrArg UP K;exact Xk ⟨_,h.lB x C O<|e M,QH ⟨XK ⟨QH ⟨Vf _<|Xa ⟨C,M⟩,rfl⟩,QH ⟨FR _<|Xa ⟨R,Z⟩,(XO:w y+w z=w x+w O)⟩,λe=>(XV<|norm_pos_iff.1<|h.a.pos _ (Qk f).1) (congrArg QP e.s)⟩,(norm_sub_rev x y).t Q⟩⟩:_<=Br.bL A Y w q);(Zj<|Nw c 2).t QG:#B^2*l^2<=4*W^2*n*Br.bL A Y w q)).t<|XZ<|Hk h e (ZW<|ZY (XZ<|XZ h.mY)<|ZY (XZ g.lr:4*W^51*q*#A^2<=_)<|(Zj<|(U h.toSC 4 62 63).t<|bQ h.toSC 63:4*W^62*(q*l*k)<=_)) z (λi=>by apply YU<|NX (pow_pos h.wp 40) h.np;apply YV (show 0<l by have:=h.Dw;omega);calc _<=_:=Zj (let d:=W^40*n;show d*#(SA A Y w i)<=2*#A*(#B*l) by
  let V:={z∈(A×ˢ Y)|w z.1+w z.2=i};let p:d*#V<=#A*(#B*l):=Wr.ch QP QG λx _=>(XZ<|Fo UP (λz h=>let⟨h,f⟩:=Qk h;QH ⟨QG,by
    rw[<-f,eq_sub_iff_add_eq,add_comm];exact QG⟩) λ_ h _ g e=>QG).t<|s<|i-w x;refine(XZ<|(fc (by intro z h;let⟨h,f⟩:=Qk h;rcases ZF.1 h with h|h;exact QG;exact FR _<|QK ⟨z.swap,QG,rfl⟩:SA A Y w i⊆V∪i0 XP V)).t<|YG.t<|Nj Xd _).t ?_;rw[mul_add];exact(NJ p p).tq JR)
  _=2*#A*(#B*l^2):=JR
  _<=_:=XZ g.hi
  _=4*W^6*n*k*#A^2:=JR
  _<=_:=XZ g.lr
  _=4*W^17*(n*k^2*l):=JR
  _<=_:=Zj<|U h.toSC 4 17 40
  _=_:=JR);exact(show W^6<=8*W^4 by let V:=h.np;let N:=Oo h;let o:=XH h.lv;let K:=g.pos;apply YV (bP:0<n*#A*k*#B);exact ZZ<|ZY (ZT g.lo) p).not_gt<|(U h.toSC 8 4 5).tl<|qw (Br.tY h.toSC 2) XD
section
open HL (St)
open JS (M wd)
variable{μ:Complex->ℤ}
theorem oU(h:Dm A B D j μ n W u q H l)(g:Y⊆B):#(HL.o Y μ)<=25*q^2:=by let⟨x,f⟩:=XE<|Oo h;refine(Fo (λi=>μ x+i) ?_ ZS).t (by rw[uM,IQ,Int.toNat_le];push_cast;have:=pow_pos (show(0:ℤ)<q by exact Qh<|SC.qp h.toSC) 2;omega:#(uM q)<=_);intro z p;apply ZK p;exact λy c=>h.lB _ f _<|g c
theorem ND(h:Dm A B D j μ n W u q H l):False:=by let⟨Y,f,o,z⟩:∃Y⊆B,#B<=2*#Y/\#(Y.image μ)*l<=W^40*n:=(by
 let p i:=W^40*n*#(SJ B μ i)<=#B*l;let V:=B.filter λy=>p<|μ y;let Y:=B.filter λy=>¬p (μ y);let z:2*#V<#B:=by refine cn h YD ?_;intro i;rcases(SJ V μ i).eN with c|⟨y,f⟩;simp[c];let g:=Qk f;rw[<-g.2];exact(XZ<|fc<|UF _ YD).t (QG:p<|μ y)
 let o:#V+#Y=#B:=cA _;exact⟨Y,YD,XO,let G(i)(m:i∈Y.image μ):#B*l<=W^40*n*#(SJ B μ i):=by grind[lt_of_not_ge]
 let e:=lower _ _ G;by unfold Sh.SJ at e;rw[<-VF,fF]at e;apply YV<|XH h.lv;exact(le_of_eq JR).t<|e.t<|XZ YE⟩);let g:St A Y μ (Br.iG A D j μ) l<|W^50*n/q^2:=(⟨λ_ _ m=>(Br.mr.1 m).1,λ_ _ m=>h.a.pos _ (Qk (Br.mr.1 m).2).1,λi x=>by rw[JN<|pow_pos h.qp _,mul_comm];exact(XZ<|Fo UP (by intro c f;rw[<-(Qk f).2];exact(Br.mr.1 (Qk f).1).2)<|λ_ h _ g e=>QG).t<|h.a.cS<|i-μ x,h.Dw,λx m=>(h.f _<|f m).t<|Br.RD rfl⟩);let P:0<#Y:=Zz<|XH h.lv;let V:M n (W^50) u q H #A #Y #(HL.o Y μ) (W^50*n/q^2) l:=⟨h.BR,(XH<|(XE P).image μ),P,Zz h.Dw,h.fw.t<|Zj<|YW XD,DR h,Uv ..,oU h f,z.t<|Zj<|Nw (YW XD) _,((NI _<|pow_pos h.wp 20).t<|h.lr.t<|(Zj<|XZ o).t<|(le_of_eq JR).t<|Zj<|Zj<|Zj (by rw[<-pow_mul];simpa using U h.toSC 2 1 100:2*W<=(W^50)^2)),g.pair⟩;let⟨r,e⟩:=wd h.BR;let⟨t,c⟩:=V.Lv;let⟨k,K⟩:=V.Ra c;exact V.j c e K<|g.bound c.rH e.pos K.pos h.iE (Br.tY h.BR _) h.BR.e
end
open Mo (pQ)
open Vl (Sc)
open Af
variable{E:Finset Real}
lemma cQ(h:Sc X E n T q)(C:T^268532=W)(s:SC n (W^50) u q H)(Z:SQ X n T q<|W^20):False:=by let J:=Bl.pos h;have o(i:Nat)(M:i<=268532:=by decide):T^i<=W:=(pow_le_pow_right₀ (show 1<=T from J) M).tq C;have z:=(YW (XD:268532≠0)).tq C;have P:=J.te z;have e:W<=W^50:=YW XD;have g:SC n W u q H:=⟨(XD:10^18<=1024^6).t<|(ZQ h.bg).t<|o 6,h.e.t z,(ZQ e).t s.ma,s.PW,s.s,s.o,s.fT,s.tT⟩;have V:=pow_pos P 20;let⟨c,O,U⟩:=Ou h V ((XZ<|o 40).t<|(pow_succ W 20).ge.t<|bQ g 21) Z;let⟨l,N,B,K,p,Q,f⟩:=Ui h U;have G:#(dP E T)<=W*n:=YE.t<|h.h.t<|Zj z;let Y:=tk (q/W^20) T;have F(r):#(Y r)<=W:=(bw h _ r).t<|o 64;have b:GA (dP E T) Y n (W^50) q:=⟨λ_ m=>Bl.oI m,G.t<|Zj e,λr=>(F r).t e,λi=>(bW h V (bQ g 20) i).t<|Zj<|by rw[<-pow_mul];exact(Zj<|o 565).t<|(pow_succ' W 40).ge.t<|NW P XD⟩;exact ND (A:=pQ X q c) (B:=B) (μ:=pa q (W^20) c) ⟨g,s,b,G,F,(fc pS).t h.iE,(Ai O).2.1.t<|Zj<|Zj<|o 4,(uP h (Ai O).1).t<|Zj<|o 2,λx mx y my=>let a:=W^20;let g:=Xm<|ni (K:=a) (qs h) c<|(h.UN _<|pS mx).t ZS;let o:=Xm<|ni (K:=a) (qs h) c<|Ck.i h<|K my;QI.2 ⟨XL,XL⟩,N,p,Q,f.t<|Zj<|Zj<|Zj C.le⟩
end Fz
namespace Jt
variable{n q C T w:Nat}
theorem Sa.d(h:Sa n q)(z:1024<=T)(x:lg n<=T)(y:T^PW<=n):∃W u H,Ck.SC n (W^50) u q H/\(T^301)^268532=W:=by
 let W:=(T^301)^268532;let u:=(W^50)^100000;have b:0<T:=XO;have zW:T^301<=W:=YW (XD:268532≠0);have wW:W<=W^50:=YW (XD:50≠0);have a:T<=W:=(YW (XD:301≠0)).t<|YW XD;have a:T<=W^50:=a.t<|YW XD;have g:u^100000<=q:=by unfold u W;simp only[<-pow_mul];exact h.Wi XO y _
 have o:=b.te<|a.t<|YW (XD:100000≠0);have G:u*q<=n:=by apply(NK (XD:3≠0)).1;exact(Nw ((Zj<|(YW XD).t g).tq (sq q).s) 3).t<|(pow_mul q 2 3).ge.t<|(NW h.pos XD).t h.s
 let⟨H,e,f⟩:=hE ((NX o h.pos).te G) o h.pos G;refine⟨W,u,H,⟨?_,x.t a,le_rfl,g,h.s,h.o,e,f⟩,rfl⟩;exact(le_trans (XD:10^18<=1024^6)<|ZQ z).t<|(pow_le_pow_right₀ (show 1<=T from b) (XD:6<=301)).trans (zW.trans wW)
theorem FK(z:0<C)w:∀ᶠ n in QT,∀P D,Dt P D n C->Kl.Rw P w->∀k:Nat,lg n<=k->k^PW<=n->¬Wr.YS P n k (mS n):=by
 filter_upwards[Wr.gK z w,Pt.nH C PW,lT.e<|Fy<|C+1024,KT (0:Nat)]with n i l N I;intro P D a U k S V A;let⟨E,B,z⟩:=l P P D a a;let T:=max k E;have o:1024<=k:=XO;have y:k<=T:=le_max_left ..;have G:T^PW<=n:=by rcases max_choice k E with x|x;simpa only[T,x]using V;simpa only[T,x]using B
 let q:=mS n;have s:Sa n q:=dY I;let⟨W,u,H,c,b⟩:=s.d XO XO G;let⟨p,d,Q,R⟩:=s.root;have f:k<=T^301:=y.t<|YW XD;have v:T^301<=u:=(YW XD).t<|b.le.trans<|(YW XD).t c.b;have O:=Ri c R;have hg : Wr.Rd p k<=p*u:=XZ ((ZQ y).t<|(NW bP XD).t v:k^51<=u);have Z : (Wr.Rd p k)^1300<=n^99 := (pow_le_pow_left₀ (Nat.zero_le _) hg 1300).trans O;have M:=i P D a U p q k d Q S Z A;have L:q^5<=n:=(NW s.pos XO).t<|(NQ _<|pow_pos c.up 1000).t<|Br.bu c;have x:(T^301)^40<=q:=(ZQ v).t<|(NW c.up XD).t c.PW;have zz : (T^301)^268532<=u:=b.le.trans ((YW (XD:50≠0)).trans c.b);have Y:(T^301)^500<=u:=(pow_le_pow_right₀ (show 1<=T^301 from Yz c.up (o.t f)) (XD:500<=268532)).trans zz;have J:=have v:E<=(T^301)^500:=(show E<=T from le_max_right k E).trans ((YW (XD:301≠0)).trans (YW (XD:500≠0)));λr F m e g=>(z r F m e g).t<|Zj v;let⟨j,K⟩:=s.h;let⟨X,_,F,_,h,Z⟩:=Af.PM (pow_pos (b▸have:=o.t f;bP:0<W) 20) a (o.t f) (S.t f) XO ((ZQ Y).tl<|lt_of_not_ge λe=>(Nw e 3).not_gt<|by rw[<-pow_mul];exact lt_of_lt_of_le (pow_lt_pow_right₀ (show 1<u from Yz c.bg c.b) (XD:53*3<100000))<|c.PW.t<|(YW XD).t c.s) K L x (ZQ y) (XO:2<=k) M J;exact Fz.cQ h b c Z
end Jt
end Cr
end Nr
end
