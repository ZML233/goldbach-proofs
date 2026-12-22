import Conjectures.Erdos.P657.ConfigurationsBound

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
namespace Cr.DF
open Real
variable{P X:Finset Complex}{D:Nat->Nat}{n C T q M B H w:Nat}{G:Complex->Complex->Prop}
theorem We(h:Gk.ab X G D B M T)(J:n<=T*#X)(f:X⊆P)(Y:#X<=n)(u:IT.DD B (T^100) M D)(Z:B^M<=q^2):∃k:Nat,T<=k/\k<=B^M/\Wr.YS P n k q:=by
 let⟨j,K,k,Q,O,i⟩:=u;have g:=(NS ZS T).t Q;have o:0<B:=Zz h.base;have e:=NW o K;let⟨z,U⟩:=Wr.Mx X<|B^j;refine⟨k,g,(YW (XD:600≠0)).t<|O.t e,X,f,h.UN,J.t<|Zj g,_,_,O,e.t Z,U,?_⟩;let V:={x∈X|Wt.square (B^j) x=z};have p:(D j)^2*#V<=T*(2+1)^2*#X:=h.cJ j XO 2 V YD λx f y l=>have e:=Wr.cQ h.UN QG QG<|(Qk f).2.t (Qk l).2.s;by simpa only[RE,KN,Ny]using e
 have c:T*(2+1)^2<=T^100:=by exact(NU T<|Zz h.bg).t<|(sq _).s.le.trans<|NW h.Z XD
 have a:=NX (pow_pos h.Z 100)<|pow_pos (h.dp (XO:j<=2*M)) 2;change(B^j)^2*#V<=_;apply YV a;exact ZZ<|NB i<|p.t<|NB c Y
theorem HQ(h:Gk.ab X G D B M T)(g:1000<=B)(e:100*Gk.Dx<=H)(p:32*H<=M)(o:T^(10000*Gk.Dx)<=D H):GF.HU B T Gk.Dx M H D:=by refine⟨Zz h.bg,XO,by unfold Gk.Dx;omega,e,p,h.pos,h.f,λ_ _ O f=>h.mono _ _ O XO,λa b c=>h.n XO b XO,?_,o,λ_ m=>h.dZ m⟩;intro i e K;exact lb.eX h.xp h.UN (Zz h.bg) g e (λx u=>by linarith[h.bA x u]) (λY v l=>h.cJ i XO 2 Y v (l)) (h.LU _ XO)<|h.dp XO
theorem Fk:∃M d:Nat,∀{P X Y:Finset Complex}{F:Finset Real}{n L:Nat},SU P X Y F n L->2*M+1<=L->lS n M<=L->L^d<=n->∃k:Nat,L<=k/\k^Jt.PW<=n/\Wr.YS P n k (Jt.mS n):=by
 let⟨A,I⟩:∃A,A=100*47+10000*Qu 8*16:=ZS;have ha':0<A:=XO;let⟨i,hi⟩:∃i,i=A*4*(10000*Gk.Dx):=ZS;have hl:100*Gk.Dx<=8^i:=have K:=NI (10000*Gk.Dx) (bP:0<A*4);(XO:100*Gk.Dx<=i).t<|Yw.le.trans<|ZQ XD;let⟨J,hJ,hf⟩:=GF.Ue (bP:0<A*4) (bP:0<8^i) Gk.Dx;let⟨M,k,m,hm,W,R,hk⟩:=LV J;let d:=10001+A*2^k*1000+A*4*8*J*Jt.PW;refine⟨M,d,?_⟩;intro P X Y F n L h ht hr hn;have hp:=h.b.Z;have hv:=h.se;have Q(j:Nat)(R:j<=d):=(pow_le_pow_right₀ (show 1<=L from hp) R).t hn;have e:L^10000<n:=(pow_lt_pow_right₀ (show 1<L by omega) (XD:10000<10001)).te<|Q _ (by unfold d;omega);let H:=e;let⟨U,V,B,Z⟩:_:=(by let⟨r,R,c,e⟩:=Gl.first Ep h.lr;let⟨s,i,d,g⟩:=Gl.first Ep h.a.lr;rcases le_total s r with O|O;exact⟨X,Y,h.k H c (d.up O) e⟩;exact⟨Y,X,h.a.k H d (c.up O) g⟩:∃X Y B,KC P X Y F n L B);let c:=V;let t:=Z;let a:=W;let b:((L^A)^(2^k))^1000<=n:=(by rw[<-pow_mul,<-pow_mul];exact Q _<|by unfold d;simp only[mul_assoc];omega);let⟨S,z,D,G,f,O,g⟩:∃S⊆P,∃D G,n<=L^(A*4)*#S/\Gk.ab S G D B J (L^(A*4))/\∀i,8^i<=2*M->(L^100)^(i+10)<=D (8^i):=(by
  have p:=t.b.Z;have C:L^100<=L^A:=NW p XO;have H:((L^A)^(2^k))<=n:=(YW (XD:1000≠0)).t b;have w:(L^10000)^Qu m<=((L^A)^(2^k)):=by rw[<-pow_mul];exact(NW p hk).t<|Nw (YW XO) _
  have e(c)(y:c⊆U)(j)(O:j<=2*M):wt c B j<=((L^A)^(2^k)):=(t.m.M (w.t H) XO y).t w;let⟨S,W,c,y,d,G,g⟩:=t.gu (H:=((L^A)^(2^k))) ht hr (C.t<|YW bP) b e;have v:(L^10000)^Qu 8<=L^A:=by rw[<-pow_mul];exact NW p XO
  have l (j)(O:2*j<=2^8):wt c B j<=(L^10000)^Qu 8:=t.m.M (v.t<|(YW bP).t H) O y;have O:(L^100)^47*wt c B 64^16<=L^A:=(XZ<|ZQ<|l _ XD).t<|by rw[<-pow_mul,<-pow_mul,<-pow_mul,<-pow_add];exact NW p<|by simpa only[mul_assoc] using I.ge
  have V:=t.se;rw[pow_mul L A];exact⟨S,g.sub,_,G,g.yp.t<|Zj<|C.t<|YW XD,DH.Xe g hm a C (((NK (XD:2≠0)).1<|(qL _).t<|by simpa using ED.bound (Y:=c) (λ_ m=>t.UN _<|y m) 0 B).t<|(XO:3<=L).t<|YW XD) O ((l _ XD).t v) (e _ y _ le_rfl) b,λ_ O=>DH.i g (Zz t.pr) (by rw[<-pow_mul];exact(pow_le_pow_right₀ (show 1<=L from p) (XD:100*10<=2000)).t<|t.It y d) O⟩);have hb:=Z.pr;have hw:0<8^i:=bP;have hc:(L^(A*4))^(10000*Gk.Dx)<=D (8^i):=le_trans (by rw[<-pow_mul,<-pow_mul,<-hi];exact NW hp XO)<|g i XO;let⟨v,x⟩:=hf (HQ O XO hl hJ hc) XG;have K:(B^J)^Jt.PW<=n:=(ZQ<|Nw v J).t<|by simp only[<-pow_mul];exact Q _<|by unfold d;simp only[mul_assoc];omega
 obtain⟨r,l,o,p⟩:=We O f z (h.b.card z) x (by have x:=NS (XO:J≠0) B;have u:=(Jt.dY Z.np).Wi (XO:2<=B^J) K 1;rw[pow_one] at u;exact u.t<|YW XD);exact⟨r,(YW bP).t l,(ZQ o).t K,p⟩
abbrev s g w:=show∀ᶠ n in QT,∀P D,Dt P D n C->Kl.Rw P w->False by let⟨M,d,p⟩:=Fk;let⟨T,K⟩:=Tn.Jw C (hN:(0:Real)<1/8);let Z:=T+10^60+2*M+1;let L(n):=Z+Gr.pr C n+lS n M;filter_upwards[Jt.FK g w,(by filter_upwards[dK g w]with n g;exact λP D p W=>TB p (ob (g P D p W) p.iE) (by unfold pr lg;omega) (by unfold pr lg;omega) (by unfold pr;omega)<|by unfold pr;omega:∀ᶠ n in QT,∀P D,Dt P D n C->Kl.Rw P w->bE P D n (pr C n)),(((Ml.ct Z).add<|((Ml.ct<|10^12).mul Ml.e).add<|Ml.ct C).add<|(Ml.e.add<|Ml.ct 1).pow _).ma d,KT 6]with n l j J z;intro P F u R;let⟨o,E,X,Y,v,W,h⟩:=pj u R (K n z P F u) (by unfold L;omega:T<=L n) (by unfold L;omega)<|λo E a b=>(j o E a b).u (by unfold L;omega);let⟨k,f,O,e⟩:=p h (by unfold L;omega) (by unfold L;omega) J;exact l o E v W k (Zz h.b.e) O e
end Cr.DF
namespace Cr.ke
open Sw.Circle
variable{P A:Finset Complex}{D:Finset Real}{n k C r:Nat}{f:MC}{W:Nat}{V:Finset Complex}
lemma FM(B:Dt P D n C)(p:A⊆P)(i:2<=#A)(J:Kl.Rl A):∃(f:Complex->MC)(o:Complex)(V:Finset Complex),#V<=#D*2/\∀x∈A,UN (f x)/\At (f x) x=o/\∀y∈A,At (f x) y∈V:=by
 let⟨o,m⟩:=XE (XO:0<#A)
 suffices∃f:Complex->MC,(∀x∈A,UN (f x)/\At (f x) x=o)/\∀(V:Finset Complex),(∀v∈V,∃x∈A,∃y∈A,At (f x) y=v)->∀d:Real,(∀v∈V,‖v-o‖=d)->#V<=2 by
  let⟨f,h,e⟩:=this;let V:=K (λt=>At (f t.1) t.2)<|A×ˢ A;have H(v)(G:v∈V):∃x∈A,∃y∈A,At (f x) y=v:=by obtain⟨⟨x,y⟩,S,rfl⟩:=QJ G;exact QG
  exact⟨f,o,V,cB (λv=>‖v-o‖) (by intro v G;obtain⟨x,c,y,O,rfl⟩:=H _ G;rw[<-(h x c).2,pR (h x c).1];exact B.cQ _ (p O) _<|p c) λd _=>e _ QG d
  <|λv G=>(Qk G).2,λx c=>⟨(h x c).1,(h x c).2,λy O=>QK ⟨(x,y),Xa<|ZJ c O,rfl⟩⟩⟩
 rcases J with⟨q,b,h⟩|⟨z,t,h⟩;refine⟨λx=>SF<|o-x,λx _=>ZS,λV e d H=>let k:∀x∈V,x=q*conj x+b:=?_;by
  let m (x)(g:x∈V):(x-o)*(x-b-q*conj o)=q*(d:Complex)^2:=by grind[H x g,oD (u:=(o,d)) (x:=x)<|H x g,k x g]
  let F (x)(g:x∈V)(y)(Y:y∈V)(j:x≠y):x+y=o+b+q*conj o:=by grind[mul_left_cancel₀]
  by_contra! h;grind[UH.1 h]⟩;intro v G;obtain⟨x,c,y,O,rfl⟩:=e _ G;rw[ah,map_add,map_sub];linear_combination h y O+h o m-h x c;have S:t≠0:=let⟨x,c,y,O,l⟩:=qi.1 i;λS=>have Q (a)(i:a∈A):=sub_eq_zero.1<|norm_eq_zero.1<|(h a i).t S;l<|(Q _ c).t (Q _ O).s;let j:=o-z;let f (x:Complex):=Mt.tn (j/(x-z)) z;have F (x)(c:x∈A):UN<|f x:=by change ‖j/(x-z)‖=1;rw[norm_div,h _ c,h _ m,div_self S]
 refine⟨f,λx c=>ZJ (F x c) ?_,λV e d H=>tP (u:=(o,d)) (v:=(z,t)) (λe=>norm_ne_zero_iff.1 QG<|sub_eq_zero.2<|congrArg QP e) ?_⟩;simp only[f,Mt.tn,At];linear_combination div_mul_cancel₀ j<|norm_ne_zero_iff.1<|(h x c).trans_ne S;intro v G;refine⟨H v G,?_⟩;obtain⟨x,c,y,O,rfl⟩:=e _ G;exact(congrArg (λw=>‖At (f x) y-w‖) (by simp[At,f,Mt.tn]:_=_).s).t
 <|(pR (F _ c) _ _).t<|h _ O
theorem U(H:A⊆P){S:Finset Qd}(J:S⊆qd A)(T:∀t∈S,#(fx P t)<=k){f:Complex->MC}{o}(F:∀x∈A,UN (f x)/\At (f x) x=o/\∀y∈A,At (f x) y∈V):#S<=#V^3*k:=by
 let g(t:Qd):=f t.1.1.1;let l(t:Qd):=sN (g t) t;have d(t)(h:t∈S):UN (g t)/\l t∈((({o}:Finset Complex)×ˢ V)×ˢ V)×ˢ V:=let⟨c,m⟩:=QV<|J h;let⟨p,i⟩:=QV c;let⟨j,r,q⟩:=F _ (XJ p).1;⟨j,Xa ⟨Xa ⟨Xa ⟨jg.2 r,q _ (XJ p).2.1⟩,q _ i⟩,q _ m⟩⟩
 have B(z:Qd):#{t∈S|l t=z}<=k:=by rcases{t∈S|l t=z}.eN with h|⟨t,G⟩;simp[h];obtain⟨h,rfl⟩:=Qk G;exact(w λu c=>let c:=Qk c;have Q:sN (comp (nv<|g u)<|g t) t=u:=by rw[SD,<-show sN (g u) u=sN (g t) t from c.2,Ud (d _ c.1).1]
  QK ⟨_,(mf<|qn<|J h).2 ⟨(d u c.1).1.nv.comp (d t h).1,Q.s▸qS H (J c.1)⟩,Q⟩).t<|(Xd (f:=λa=>sN a t)).t<|T _ h
 exact(cB l (λt h=>(d t h).2)<|λz _=>B z).tq<|by simp only[Fa,FJ];ring
abbrev Z(hp:Dt P D n C)c(G:2<=#A)(o:DD P n C W)(J:2<=n)(w:4*mC (C+1) n*n<=r*#A):=by
 let l:={z∈(qd A)|#(fx P z)<=Tj C n W r};let X:=qd A\l;let hw(z)(h:z∈X):r*n<=#(Bk P z):=by let⟨h,d⟩:=Xr h;exact(XZ<|NI _<|mP C n).t<|(let a:=o;let b:z∈({z∈(qd P)|(Tj C n W r)<#(fx P z)}):=ZD (qS c h) QG;by
  let⟨b,l⟩:=Qk b;by_contra! G;apply(aw l (XD:8≠0)).ng;refine NN ?_<|pow_pos (XO:0<n) 15;have c:ch C*(16*Cs.pr C)^15<=(bs C)^8:=(Nc _).t<|YW XD;have o:r^15<=r^16:=by rcases zo r with a|a;simp[a];exact NW a XD
  calc _<=_:=(by
   let j:=a;have d(f)(c:f∈fx P z):UN f:=((mf<|qn b).1 c).1;have o:#(K nv<|fx P z)=#(fx P z):=Fj λ_ e _ g=>Ii (d _ e)<|d _ g;let a:=K nv<|fx P z;let b:∀f∈a,UN f:=(λg l=>by obtain⟨f,c,rfl⟩:=QJ l;exact(d f c).nv);have G:#a^8*n^15<=ch C*(lg n)^41*#(b0 a<|λf=>ig f P)^15*W^8:=(by rcases a.eN with c|c;simp[c];obtain⟨G,Y,o,d,l⟩:=cn (iS hp b) J c<|Uo (iS hp b)<|o.le.trans<|(XF _ _).t<|(XF _ _).t<|(Cr.RW hp _).t<|NS (XD:3≠0) n;exact le_trans (le_trans l<|XZ<|ZQ<|Ak j XO hp.iE (λf u=>b f<|Y u) o d)<|le_of_eq<|by unfold ch mC;ring);rw[o] at G;exact G)
   _<=_:=Zj<|XZ<|Nw G.le 15
   _=ch C*(16*Cs.pr C)^15*(lg n)^86*W^8*r^15*n^15:=by unfold mC;ring
   _<=_:=Zj<|NB (Zj<|NB c<|NW (lP n) (XD:86<=88)) o
   _=_:=by unfold Tj;ring)
 let U:4*#X<=#A^4:=by have:=mP (C+1) n;apply YU (bP:0< mC (C+1) n*n^2);calc _<=#X*(r*n)*#A:=ZZ<|(ZT w:4*mC (C+1) n*n*(#X*n)<=_)
  _<=_:=ZW<|ZT<|(lower X _ hw).t<|(Xf Yd).t<|Pt.mK hp c
 let i:#X+#l=#(qd A):=Kq YD;change #A^4<=4*#l;have:=qb rfl G;omega
def cS C n:=4*(C*2)^3*(bs C*(lg n)^11)*(8*mC (C+1) n)^2
lemma j C:∀ᶠ n in QT,∀P D,Dt P D n C->Kl.Rw P 1:=by
 have d:Ml<|cS C:=((Ml.ct<|4*(C*2)^3).mul<|(Ml.ct<|bs C).mul<|Ml.e.pow 11).mul<|((Ml.ct 8).mul<|(Ml.ct _).mul<|Ml.e.pow 3).pow 2;filter_upwards[Aq.oV d C 13 1,Fy 2]with n l q;intro P D hp A c g;rw[hp.iE,one_mul];by_cases J:2<=#A;let⟨W,hw,o,h⟩:=l P D hp;rw[pow_one]at h;apply(NK (XD:6≠0)).1;calc _=(#A^6)^13:=JR
  _<=_:=Nw (let E:=o;let Y:=q;by
   let r:=4*mC (C+1) n*(n/#A+1);let⟨f,o,V,u,a⟩:=FM hp c J g;have q:=U c YD (ZS:∀z∈{z∈(qd A)|#(fx P z)<=Tj C n W r},#(fx P z)<=Tj C n W r) a;calc _=#A^4*#A^2:=JR
    _<=_:=Zj<|(Z hp c J E Y<|by unfold r;rw[mul_assoc _<|n/#A+1];exact XZ ((Qv bP).1 XO).le).t<|NU 4 q
    _=4*#V^3*(bs C*(lg n)^11*W)*(r*#A)^2:=by unfold Tj;ring
    _<=_:=NB (Zj<|NU 4<|Nw (u.t<|Zj hp.ma) 3)<|Nw (by
    have:=(w c).t hp.iE.le;unfold r;rw[mul_assoc];exact(XZ (by rw[add_mul,one_mul];have:=Nat.div_mul_le_self n #A;omega:_<=2*n)).tq JR:r*#A<=8*mC (C+1) n*n) 2
    _=_:=by unfold cS;ring) 13
  _=(cS C n*W)^13*(n^5)^13:=mul_pow ..
  _<=_:=ZW<|ZT h;exact(ZQ (XO:#A<=1)).t<|by rw[one_pow];exact Nat.one_le_pow _ _ XO
lemma x:∃f:ℕ->ℝ,WT f QT QT/\∀n:ℕ,∀A:Finset (EuclideanSpace ℝ (Fin 2)),#A=n->(A:Set (EuclideanSpace ℝ (Fin 2))).IsIsoscelesFree->f n*(n:ℝ)<=(distinctDistances A:ℝ):=let R(n)(P:Finset (EuclideanSpace ℝ (Fin 2))):=#P=n/\(P:Set (EuclideanSpace ℝ (Fin 2))).IsIsoscelesFree;let c(C:ℕ):∀ᶠ n in QT,∀P,R n P->C*n<distinctDistances P:=by filter_upwards[j<|C+1,DF.s (C:=C+1) XO 1,KT 0]with n h c S;intro P hp;by_contra! o;let d:=b (Complex.orthonormalBasisOneI.repr.symm.toIsometryEquiv) XO hp.1 hp.2 o;exact QG
 let⟨f,G,O⟩:=(let cS:=distinctDistances;(by
  let M(n:Nat):={m:Nat|m=n*n\/∃X,R n X/\cS X=m};let a(n:Nat):=sInf<|M n;refine⟨λn=>(a n:Real)/n,tendsto_atTop.2 ?_,?_⟩
  · intro r;let⟨C,g⟩:=exists_nat_gt r;filter_upwards[c C,KT C]with n i e;apply g.le.trans;rw[le_div_iff₀<|by exact_mod_cast zL e];suffices C*n<=a n by exact_mod_cast this
    apply le_csInf<|show(M n).Nonempty from⟨_,Or.inl rfl⟩;rintro m(rfl|⟨X,d,rfl⟩);exact Zj e.le;exact(i X d).le
  intro n X d;rcases zo n with rfl|e;simp;rw[div_mul_cancel₀ _ bP];exact_mod_cast Nat.sInf_le (s:=M n) QG:∃f:Nat->Real,WT f QT QT/\∀n:Nat,∀X,R n X->f n*(n:Real)<=cS X));QA
end Cr.ke
end Nr
end
