import Conjectures.Erdos.P657.Geometry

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
namespace Cr.Cs
open Sw.Mt (MC At UN cB inj)
variable{P B Q:Finset Complex}{D:Finset Real}{S:Finset Real}{L:Finset PC}{k N n l t a b C:Nat}{u:V}{x y:PC}{w c:Complex}{T:Complex->Complex}{F:Finset MC}{g:MC}{φ:Real->PC}
structure m(L:Finset PC)(n b:Nat):Prop where
 ve:∃P Q:Finset Complex,#P<=n/\#Q<=n/\∀x∈L,x.1∈P\/x.2∈Q
 j:∀w c:Complex,∀r:Real,#{z∈(K QP {z∈L|z.2=w})|‖z-c‖=r}<=b
 h:∀w c:Complex,∀r:Real,#{z∈(K UP {z∈L|z.1=w})|‖z-c‖=r}<=b
def span(P B:Finset Complex):=P×ˢ B∪B×ˢ P
theorem na P B:#(span P B)<=2*#P*#B:=YG.t<|by rw[Fa,Fa];exact le_of_eq JR
lemma nf P(q:RB B b)(h:Tw T):m (K (wS T)<|span P B) #P<|#P+b:=by
 let H:RB (P∪B)<|#P+b:=λc r=>by rw[filter_union];exact YG.t<|NJ YE<|q ..
 constructor;refine⟨P,K T P,le_rfl,Xd,?_⟩;intro z Z;apply ZK Z;intro x X;rcases ZF.1 X with X|X;exact Or.inl (QV X).1;exact QA;intro w c r;refine(fc ?_).t<|H c r;intro z Z;obtain⟨y,Y,rfl⟩:=QJ<|ZA Z;obtain⟨x,X,rfl⟩:=QJ<|ZA Y;refine ZD ?_<|(Qk Z).2;rcases ZF.1 X with X|X;exact Vf _ (QV X).1;exact FR _ (QV X).1;intro w c r;let⟨f,p⟩:=h.k ⟨0,0,c⟩;refine(fc ?_).t (Xd.trans<|H (f 0) r:#(K T _)<=_);intro z Z;let⟨Z,e⟩:=Qk Z;obtain⟨y,Y,rfl⟩:=QJ Z;obtain⟨x,X,rfl⟩:=QJ<|ZA Y;change‖T x.2-c‖=r at e;rw[<-(by simpa using(p 0).s:T (f 0)=c),h.j]at e;refine QK ⟨x.2,ZD ?_ e,rfl⟩;rcases ZF.1 X with X|X;exact FR _<|ZH X;exact Vf _<|ZH X
theorem Z{q}S(f g:q->Complex)(o:∀t∈S,f t∈P\/g t∈Q)(p:∀z,#{t∈S|f t=z}<=a)(V:∀z,#{t∈S|g t=z}<=a):#S<=#P*a+#Q*a:=let H(F:q->Complex)(X:Finset Complex)(h:∀z,#{t∈S|F t=z}<=a):#{t∈S|F t∈X}<=#X*a:=cB F ZS<|λz _=>(fc<|UF _ YD).t<|h _;(fc QG).t<|YG.t<|NJ (H f P p)<|H g Q V
theorem iF(h:m L n b){U}(o:U⊆L)(e:Ij QP (U:Set PC))(p:Ij UP (U:Set PC)):#U<=2*n:=let⟨P,Q,r,q,f⟩:=h.ve;let H:=Z U QP UP (λt H=>f _<|o H) (λz=>vi.2<|λx X y Y=>e QG QG QG)<|λz=>vi.2<|λx X y Y=>p QG QG QG;XO
theorem rf(o:u 0=0)(h:sL x u y):FL u≠0/\FL u*conj (y.1-x.1)=conj (FL u)*(y.2-x.2):=let⟨t,h,l,a,f,e⟩:=h;let H:=SL o e;⟨H▸mul_ne_zero (oZ.2 f) (Mr h),by rw[<-H,(eE h).1,(eE h).2];simp;ring⟩
lemma pL(h:m L n b)(H:u 0=0)x:#(f0 (sL x u) L)<=2*n:=iF h XB (by intro y Y z Z e;grind[TH (x:=x) H]) λy Y z Z e=>let⟨q,p⟩:=rf H (Qk Y).2;by rw[e]at p;exact Ix (sub_left_inj.1<|(starRingEnd Complex).injective<|mul_left_cancel₀ q<|p.t (rf H QG).2.s) e
lemma U{f:Real->Complex}{e:Real->Real}(o:∀t∈S,e t≠0)(q:FT S<|λt=>e t)(p:FT S<|λt=>e t*f t):(∃w,∀t∈S,f t=w)\/∀w,#{t∈S|f t=w}<=2:=by by_cases W:∀w,#{t∈S|f t=w}<=2;exact .inr W;push Not at W;let⟨w,W⟩:=W;let⟨A,B,C,q⟩:=q;let⟨d,r,s,p⟩:=p;let h(z)(Z:z∈K Complex.ofReal ({t∈S|f t=w})):(d-A*w)*z^2+(r-B*w)*z+(s-C*w)=0:=QG;let⟨J,M,j⟩:=tZ (by rwa[Dj _ Jj]) h;left;exact⟨w,λt H=>mul_left_cancel₀ (oZ.2<|o t H)<|by linear_combination p t H-w*(q t H)+(t:Complex)^2*J+(t:Complex)*M+j⟩
abbrev nU(h:m L n b)(s:∀t∈S,φ t∈L)o{e:Real->Real}H p G(J:FT S<|λt=>e t*(φ t).2):=show#S<=4*n+b by rcases U H p G with⟨w,hw⟩|K;exact(let c:=o;le_trans (Fo (λt=>(φ t).2) (λt H=>ZD (QF _ QG)<|(hw _ H)▸(Md<|c _ H).s)<|λt H s o f=>iM c H o (QG))<|h.h w x.2 ‖w-x.1‖).t XO;rcases U H p J with⟨w,hw⟩|V;exact(let c:=o;le_trans (Fo (λt=>(φ t).1) (λt H=>ZD (QF _ QG)<|(hw _ H)▸Md (c _ H))<|λt H s o f=>iM c H o (QG))<|h.j w x.1 ‖w-x.2‖).t XO;let⟨P,Q,O,M,r⟩:=h.ve;let q:=Z S _ _ (λt q=>r _<|s _ q) K V;omega
theorem CK(h:m L n b)(W:4*n+b<=N):Lm L N/\¬My DG.pos vl L (2*N):=by constructor;exact λx _ u f=>(pL h f x).t XO;rintro⟨x,X,S,φ,G,e,K|r⟩;let⟨u,f,o⟩:=K;let p:=(fc<|λy Y=>ZK Y λt H=>QH ⟨(e t H).1,t,(e t H).2,o t H⟩).t<|pL h f x;rw[Fj<|iM<|λt H=>(e t H).2]at p;omega;let p:#S<=4*n+b:=(by
 let⟨u,v,J,V,A,B,C,G⟩:=r;let l:=λt:Real=>-(A*t^2+B*t+C)/2;let s:∀t∈S,l t≠0/\(l t:Complex)*(DG.tn (φ t)-DG.tn x)=FL u+(t:Complex)*FL v:=λt H=>let⟨z,Z,f⟩:=G t H;have p:=congrFun f 0;by simp only[Pi.smul_apply,Pi.add_apply,smul_eq_mul,vz,J,V,zero_add,add_zero,mul_one,MZ]at p;subst z;refine ZJ Z ?_;have:=congrArg FL f;grind[DG.tn,FL,fa,fl,fv]
 let q:FT S<|λt=>l t:=by refine⟨-(A:Complex)/2,-(B:Complex)/2,-(C:Complex)/2,λt _=>?_⟩;unfold l;push_cast;ring
 let⟨a,b,c,f⟩:=q;exact nU h (λt H=>(e t H).1) (λt H=>(e t H).2) (λt H=>(s t H).1) ⟨a,b,c,f⟩ ⟨a*x.1-FL v,b*x.1-FL u+I*FL v,c*x.1+I*FL u,λt H=>by linear_combination(l t:Complex)*(eE<|(λt H=>(e t H).2) t H).1+(-(t:Complex)+I)*(s t H).2+x.1*(f t H)⟩<|⟨a*x.2-FL v,b*x.2-FL u-I*FL v,c*x.2-I*FL u,λt H=>by linear_combination(l t:Complex)*(eE<|(λt H=>(e t H).2) t H).2+(-(t:Complex)-I)*(s t H).2+x.2*(f t H)⟩);omega
abbrev LM(h:Tw T)(H:m (K (wS T) L) n b)f:=let Z:=Sl.Ht T L g;(let e(j)(J:j∈K (wS T) Z):At g j.1=j.2:=by apply ZK J;intro p q;exact(Qk q).2
 by exact(Dj _ h.b)▸iF H (image_subset_image YD) (λi o j J h=>Ix h<|by rw[<-e i o,<-e j J,h]) (λi o j J h=>Ix (inj f<|by rw[e i o,e j J,h]) h):#Z<=2*n)
abbrev si(h:Tw T)(r:m (i0 (wS T) L) n b)(W:4*n+b<=N)(M:#L<=N^2)K e(p:∀g∈F,UN g)(o:∀g∈F,g.1≠1)(O:∀g∈F,k<=#(Sl.Ht T L g)):=let H:#(i0 (wS T) L)=#L:=Dj _ h.b;let R:=CK r W;by simpa only[H,Fj<|λf q g G=>tj QG QG QG<|o _ G]using ir R.1 (by intro z Z;apply ZK Z;intro g G;exact(O _ G).t<|MA h QG QG L:Sl.Rc DG.pos vl _ (i0 Gs F) k) K e XO R.2
lemma fM{r}(h:Tw T)(R:∀W,Tw W->m (K (wS W) L) n b)(q:4*n+b<=N)(J:#L<=N^2)(p:∀g∈F,UN g)(o:∀g∈F,#(Sl.Ht T L g)<=2^r):∑g∈F,#(d0<|Sl.Ht T L g)<=8134944*#L*N*r:=by induction r generalizing F with
 |zero=>apply le_of_eq;grind[Sl.Ht,pow_zero,QD,Jz,Nat.sub_eq_zero_of_le,nA]
 |succ r X=>let O(g):=2^r<#(Sl.Ht T L g);let A:=f0 O F;let H:=X (λg e=>p g<|ZA e)<|λg e=>not_lt.1 (Qk e).2;let k:=2^r+1;let c:=A;let G:=q;let M:=(have:0<2^r:=bP;XO:2<=2^r+1);let d:∀g∈c,UN g:=λg e=>p g<|ZA e;let j:∀g∈c,k<=#(Sl.Ht T L g):=λg e=>(Qk e).2;let f:#c*k^2<=2033736*#L*N:=(by
  rcases c.eN with V|⟨g,p⟩;simp[V];let q:k<=N:=(j g p).t<|(LM h (R _ h)<|d g p).t XO;let B:={f∈c|¬f.1≠1};let r:=si h (R _ h) G J M q QA (λf H=>(Qk H).2)<|λf H=>j f<|ZA H;let e:#(K (-·) B)*k^2<=1016868*#L*N:=by
   refine si h.neg (R _ h.neg) G J M q (λa o=>ZK o λf H=>by simpa[UN]using d f (Qk H).1) ?_ ?_;intro a o;apply ZK o;exact λf H=>by norm_num[(not_not.1 (Qk H).2)]
   intro a o;apply ZK o;exact λf H=>(j _ (Qk H).1).t<|fc λi U=>QH ⟨(Qk U).1,by change At (-f) i.1=-T i.2;rw[<-(Qk U).2];simp[At];ring⟩
  rw[Dj _ neg_injective] at e;rw[<-(cA _:#({f∈c|f.1≠1})+#B=#c),add_mul];exact QG);let s:∑g∈A,#(d0<|Sl.Ht T L g)<=8134944*#L*N:=ZW<|le_trans (le_trans (le_trans (ft λg e=>by rw[QD,<-sq];exact(EY ..).t<|ZQ<|o _<|ZA e)<|le_of_eq<|(by simp;ring:∑Y∈A,(2^(r+1))^2=_))<|(by gcongr;omega:4*(#A*(2^r)^2)<=_))<|(XZ f:4*(#A*(2^r+1)^2)<=_);rw[<-Zr F O];exact QG
lemma fm{J}(h:Tw T)(r:∀q,Tw q->m (K (wS q) L) n b)(o:4*n+b<=N)(p:#L<=N^2):#(Sl.mc T L J)<=8134944*#L*N*(xo 2 J+1):=by let H(z)(Z:z∈Sl.mc T L J):∃g:MC,UN g/\z∈(d0<|Sl.Ht T L g)/\#(Sl.Ht T L g)<=J:=(Qk Z).2;choose! f e using H;refine(fc<|λz Z=>Xk ⟨f z,QF _ Z,(e z Z).2.1⟩).t<|UL.trans<|fM h r o p (λg G=>YQ<|QJ G) ?_;grind[NV]
open Sw.Circle (Lb ps tP)
def ed(P B:Finset Complex)(D:Finset Real):={z∈(P×ˢ B)|z.1≠z.2/\Mt.Sq z∈D}
theorem M w(h:l<=dg P D c):l-1<=dg (e0 P w) D c:=by unfold dg at*;rw[(by ext z;simp[nG,and_assoc]:nG _ D c=e0 (nG P D c) w)];by_cases W:w∈nG P D c;rw[zF W];omega;rw[Bq W];omega
lemma z(h:∀c∈B,l<=dg P D c)w r:#{c∈B|‖c-w‖=r}*(l-1)<=#P*#D*2:=le_trans (le_trans (by rw[<-smul_eq_mul,<-Fq];exact ft<|λc H=>M w<|h _<|ZA H)<|(by rw[Ic];exact ft λu f=>tP (QG:u≠(w,r))<|QA:∑c∈{c∈B|‖c-w‖=r},dg _ D c<=_))<|(by rw[Fq,smul_eq_mul,Fa];exact Zj<|Zj<|fc<|zb w P:∑_u∈e0 P w×ˢ D,2<=_)
def RW(L:Finset PC)r:={z∈L|Mt.Sq z=r}
def pq L D:=b0 D<|λr=>RW L r×ˢ RW L r
abbrev Rt(J:RB B b)G(K:#(span P B)<=N^2):=let Q:=span P B;show#(pq (ed P B D) D)<=8134944*#Q*N*lg (2*#P)from le_trans (Fo (λz=>((z.1.1,z.2.2),(z.1.2,z.2.1))) (λ⟨⟨a,u⟩,⟨c,v⟩⟩Z=>let⟨r,_,Z⟩:=Xj Z;let⟨X,Y⟩:=QV Z;let⟨X,M⟩:=Qk X;let⟨Y,V⟩:=Qk Y;let⟨X,o,_⟩:=Qk X;let⟨Y,_⟩:=Qk Y;let h:(a,v)∈Q:=Vf _ (QG);let H:(u,c)∈Q:=FR _ (QG);let f:=pX (a,u) (v,c);let p:UN f:=pU o<|(M.t V.s).t<|norm_sub_rev ..;QH ⟨XK<|ZI h H QG,f,p,XK ⟨QH ⟨h,congrArg QP<|pD o _⟩,QH ⟨H,congrArg UP<|pD o _⟩,QG⟩,LM ti (nf P J ti) p⟩) (Function.LeftInverse.injective (g:=λz:PC×PC=>((z.1.1,z.2.1),(z.2.2,z.1.2)))<|λ_=>rfl).injOn)<|fm ti (λ_ g=>nf P J g) G K
abbrev rG(h:∀c∈B,l<=dg P D c)(q:RB B b)H(f:2*#P*#B<=N^2):=show(#B*(l-1))^2<=#D*(8134944*(2*#P*#B)*N*lg (2*#P))by let e:=na P B;exact(Nw (by rw[ed,FW,Zc,YF,<-smul_eq_mul,<-Fq];exact ft λc H=>(M c<|h c H).t<|by rw[dg,nG,<-FW];exact fc<|λw j=>QH ⟨QG,QG,by simpa[Mt.Sq,norm_sub_rev w c]using(Qk j).2⟩:_<=#(ed P B D)) 2).t<|(let L:=ed P B D;(by
 rw[(by rw[pq,BU];simp[sq];intro r _ s _ H;exact XU λz Z p=>H<|(Qk (QV Z).1).2.s.t (Qk (QV p).1).2:#(pq L D)=∑r∈D,#(RW L r)^2),<-(show(∑r∈D,#(RW L r))=#L by unfold RW;rw[fF,Yi<|λx Z=>(mem_filter.mp Z).right.right])];grind[sq_sum_le_card_mul_sum_sq]:_<=_)).t<|XZ<|(Rt q H<|e.t f).t XG
def RT(P B:Finset Complex)(D:Finset Real)l k:=∀{b N:Nat},RB B b->4*#P+(#P+b)<=N->2*#P*#B<=N^2->(#B*(l-1))^2<=#D*(k*(2*#P*#B)*N*lg (2*#P))
def WG k C:=k*2*7*2*(C+1)
theorem LW(h:0<n):lg (2*n)<=2*lg n:=by unfold lg;rw[xu 2,Nat.log_mul_base XO h.ne'];omega
def FO k C:=16*(4*(WG k C)^2+(C+1)^2)
lemma FH(O:RT P B D l k)(h:∀c∈B,l<=dg P D c)(K:2<=l)(r:#D<=C*#P):#B*l^4<=FO k C*#P^5*(lg #P)^2:=by
 rcases B.eN with H|H;simp[H];let M:=XH H;let⟨c,j⟩:=H;let p:=(h c j).t YE;let f:0<#P:=XO;let V:=#B;let Z:=(#P)*V;let⟨s,q,o⟩:∃s:Nat,Z<=s^2/\s^2<=4*(#P)*V:=(⟨2*Z.sqrt,by let h:0<Z.sqrt:=bP;exact(Zq _).le.trans XB,by rw[mul_pow,show(2:Nat)^2=4 from rfl,mul_assoc,sq];exact XZ<|Nat.sqrt_le _⟩);let W:=l-1;let J:#B*W^4<=(4*(WG k C)^2+(C+1)^2)*#P^5*(lg #P)^2:=by
  rcases le_total ((C+1)*#P^2) (s*W)with e|e;exact let n:=#P;let d:=WG k C;by refine NO ?_ M;calc _=(V*(l-1)^2)^2:=JR
   _<=(d*n^2*s*lg n)^2:=Nw ((show#B*W^2<=WG k C*#P^2*s*lg #P by
    let j:#P<=s:=NN (by calc _=1*#P^2:=JR
      _<=(C+1)*#P^2:=XB
      _<=_:=e
      _<=s*#P:=XZ XO) f;refine NO ?_ M;calc _=(#B*W)^2:=JR
     _<=_:=(O (λw p=>NN ((z h w p).t jN) XO:RB B<|2*s) XO<|by grind[NB _ q])
     _<=((C+1)*#P)*(k*(2*#P*#B)*(7*s)*(2*lg #P)):=NB XB<|XZ<|LW f
     _=_:=by rw[WG];ring)) _
   _=(d*n^2*lg n)^2*s^2:=JR
   _<=(d*n^2*lg n)^2*(4*n*V):=XB
   _=V*(4*d^2*n^5*(lg n)^2):=JR
   _<=_:=QG
  let n:=#P;let b:=l-1;refine NO ?_ f;calc _=n*V*b^2*b^2:=JR
   _<=s^2*b^2*n^2:=NB XB<|ZQ XO
   _=(s*b)^2*n^2:=JR
   _<=((C+1)*n^2)^2*n^2:=XB
   _=n*((C+1)^2*n^5*1^2):=JR
   _<=_:=XZ<|NB XB<|ZQ<|by unfold lg;omega
 calc _<=#B*(2*W)^4:=XZ<|ZQ XO
  _=16*(#B*W^4):=JR
  _<=_:=XZ J
  _=_:=by rw[FO,<-mul_assoc,<-mul_assoc]
def pr C:=FO 8134944 C
abbrev fH h e(H:#D<=C*#P):=show#B*l^4<=pr C*#P^5*(lg #P)^2 from FH (λ{_ _}o f s=>rG h o f s) h e H
end Cr.Cs
namespace Cr
section
open Sw.Circle
variable{P:Finset Complex}{D:Finset Real}{n l C h R:Nat}{u:Lb}{w x z:Complex}{e:Bool}
section
variable{G Y j J U W c:Real}
theorem Ni(S:G^2+Y^2=j^2+J^2)(X:G<j)(M:J-Y=c*(j-G)):G+c*Y<0/\0<j+c*J:=by
 let V:=j+c*J;let Z:=G+c*Y;let H:Z+V=0:=by grind[mul_left_cancel₀]
 let h:Z<V:=by nlinarith[X,mul_nonneg (sq_nonneg c)<|XY X.le,congrArg (λz=>c*z) M]
 constructor<;>linarith
theorem gR(S:j^2+J^2=U^2+W^2)(X:j<=U)(d:0<=J)(f:0<=W)(p:0<j+c*J)(o:U+c*W<0):False:=by
 rcases le_total 0 c with H|H;let g:U<0:=Yk<|mul_nonneg H f;linarith[mul_le_mul_of_nonneg_left (jN:J<=W) H];·let g:0<j:=YQ<|mul_nonpos_of_nonpos_of_nonneg H d;linarith[mul_le_mul_of_nonpos_left (jN:W<=J) H]
end
def xC w(u:Lb)z:=X w z-X w u.1
def t w(u:Lb)(e:Bool)z:=let Z:=Y w z-Y w u.1;if e then Z else-Z
abbrev cE(M:a w e u z):=by let J:=‖z-u.1‖;let h:(xC w u z-xC w u u.1)^2+(t w u e z-t w u e u.1)^2=(‖w‖*J)^2:=(by rw[dE w (u.1,0)];grind[xC,t]);rwa[(by simp[xC]:xC w u u.1=0),(by simp[t]:t w u e u.1=0),sub_zero,sub_zero,show J=u.2 from M.1]at h
theorem cd(M:a w e u z):0<=t w u e z:=by let H:=M.2;let h:=Real.sqrt_nonneg<|ds w u<|X w z;grind[gH,t]
section
open AA
end
lemma kt(p:#P=n)(c:2<=l)x:dg P D x<2^(lg n)*l:=(YE.t p.le).tl<|(NV (XD:1<2) n).te XB
variable{Q:Finset Complex}{f:MC}{p:PC}
lemma RW(H:Dt Q D n C)p:#(MV Q p)<=n:=by
 refine Xd.trans ?_;rw[<-H.iE];conv_rhs=>rw[<-mul_one #Q]
 exact cB QP QG λx o=>(Fo UP (by intro q c;grind[Sq,norm_sub_rev])<|by intro q c z Z e;grind[Ix]).t<|H.d.pI o<|Sq p
def Pn(P Q:Finset Complex)f:={x∈P|At f x∈Q}
def Ht P Q f:=#(ig f P∩Q)
lemma pc P Q(d:UN f):#(Pn P Q f)=Ht P Q f:=by rw[<-Dj _<|inj d];congr 1;grind[Pn,ig]
open Cs
variable{J:Type*}{I:Finset J}{j:J->Finset Complex}
theorem ur(g:#P=n)(d:#D<=C*n)(h:∀i∈I,∀x∈j i,∀y∈j i,‖x-y‖∈D)(o:∀i∈I,l<=#(j i∩P))(G:2<=l):#(b0 I j)*l^4<=pr C*n^5*(lg n)^2:=by subst n;exact fH (λx c=>let⟨i,H,c⟩:=Xj c;(o i H).t<|fc<|λy Y=>QH QG) G d
abbrev uF g(o:#D<=C*n)h(M:∀i∈I,n<=R*#(j i∩P))d(O:R<n):=let V:=b0 I j;(let l:=(n-1)/R+1;let G(i)(H:i∈I):l<=#(j i∩P):=(Qv d).2 (by rw[mul_comm];have:=M i H;omega);NN (by calc _<=#V*(R*l)^4:=XZ<|Nw (YQ<|(Qv d).1<|show(n-1)/R<l from ju _) _
 _<=_:=ZZ<|(ZU<|ur g o h G<|XN<|jv XO d:R^4*(#V*l^4)<=_))<|pow_pos (d.t O) 4:#V<=pr C*n*R^4*(lg n)^2)
abbrev Fp(H:Dt P D n C)(M:Dt Q D n C){F:Finset MC}(S:∀f∈F,UN f)(o:∀f∈F,n<=R*Ht Q P f)O G:=by refine uF H.iE H.ma ?_ o O G;intro f d x V y Y;apply ZK V;intro a c;apply ZK Y;intro b B;rw[pR QG];exact M.cQ _ c _ B
end
namespace Ns
open Sw.Circle
variable{P A B:Finset Complex}{D:Finset Real}{n t l i j C J h:Nat}{x y z:Complex}{e:Bool}{Q:Finset Complex}{f:MC}{K W H:Nat}{R:Qd}{M E:Nat}{V:Finset Complex}{F:Finset MC}{X:Type*}{I:Finset X}{r:X->Finset Complex}
def sC C n:=4000000000*(C+1)*n*lg n
theorem LQ(o:t<=n^4)(_k:0<n):lg (2*t)<=8*lg n:=by by_cases m:0<t;let S:lg t<=lg (n^4):=XN<|YN o;let c:=mL n n;let d:=mL (n*n)<|n*n;rw[(JR:n^4=n*n*(n*n))]at S;have:=Cs.LW m;omega;rw[(XO:t=0),MZ];have:=lP n;rw[lg,gZ];omega
abbrev dB(d:#D<=C*n)O v(S:(n0 V))c:=show t^2<=sC C n*#V by
 by_cases k:2<=t;refine NO ?_<|pow_pos (XH S) 2;calc _<=#V^2*(2*(t-1))^2:=XZ<|ZQ XO
  _=4*(#V*(t-1))^2:=JR
  _<=_:=XZ<|Cs.rG c (b:=#V) (N:=6*#V) (λ_ _=>YE) XO<|Yk<|zl<|#V^2
  _<=4*((C*n)*(8134944*(2*#V*#V)*(6*#V)*(8*lg n))):=XZ<|NB d<|XZ<|LQ v O
  _=#V^2*((4*8134944*2*6*8)*C*n*lg n*#V):=JR
  _<=_:=by rw[sC];gcongr<;>omega
 let L:=lP n;exact(Nw (XO:t<=1) 2).t<|by rw[sC];exact QY bP
def AT(V:Finset Complex)(D:Finset Real):=∀x∈V,∀y∈V,‖x-y‖∈D
def tc(V:Finset Complex)D j:={A∈V.powerset|#A<=j/\AT A D}
theorem mM:A∈tc V D j↔A⊆V/\#A<=j/\AT A D:=by simp[tc,FN,Zw]
lemma TV(h:∀A⊆V,(n0 A)->∃x∈A,#(tc (nG A D x) D j)<=K):#(tc V D<|j+1)<=1+#V*K:=by let Q:=j+1;induction V using EO with
 |_ V q=>rcases V.eN with d|d;exact d▸YE.t ZS;let⟨x,o,G⟩:=h V XB d;refine(by refine(w<|show tc V D Q⊆tc (e0 V x) D Q∪i0 (nI x) (tc (nG V D x) D j)from ?_).t QG;intro A d;let G:=mM.1 d;by_cases k:x∈A;apply FR;exact QK ⟨e0 A x,mM.2 ⟨λy c=>QH QA,(zF k).s▸XO,λa d b m=>G.2.2 _ QG _ QG⟩,xF k⟩;exact Vf _<|mM.2 QG:_<=_).t<|(NJ (q _ (JV o) QG) G).tq ?_;rw[add_assoc,<-aU,Nat.succ_eq_add_one,(Bo o)]
def next(K M:Nat):=min M (K*M).sqrt
theorem nX(d:0<K)(c:0<M):0<next K M:=lt_min c bP
theorem nq K M:(next K M)^2<=K*M:=(Nw (min_le_right ..) 2).t<|qL _
abbrev TS k w(v:#V<=n^4)(o:#V<=M)(U:0<M)(m:0<E)(q:∀A:Finset Complex,#A<=n^4->#A<=next (sC C n) M->#(tc A D j)<=E):=(by
 exact le_trans (TV (K:=E) λA g G=>let⟨x,L,h⟩:=Ux A (dg A D) G;let Z:#(nG A D x)<=#V:=YE.t XG;⟨x,L,q _ XO<|le_min XO<|Nat.le_sqrt.2<|by rw[<-sq];exact(dB k w ((fc g).t v) G h).t<|XZ<|(fc g).t o⟩)<|YA (NX U m)<|nA E o:_<=2*M*E)
theorem fu(h:H^2<=K*M)(e:E^2<=K*H)(j:J^2<=K*E):(M*H*E*J)^8<=K^17*M^15:=by let V:=M^8*H^8;calc _=V*E^8*(J^2)^4:=JR
 _<=V*E^8*(K*E)^4:=XG
 _=V*K^4*(E^2)^6:=JR
 _<=V*K^4*(K*H)^6:=XG
 _=M^8*K^10*(H^2)^7:=JR
 _<=M^8*K^10*(K*M)^7:=XG
 _=_:=JR
def Pn(z:Qd):Finset Complex:={z.1.1.1,z.1.1.2,z.1.2,z.2}
lemma Ps(h:R∈qd P):Pn R⊆P:=let O:=QV h;let G:=QV O.1;let⟨d,o,_⟩:=XJ G.1;λx c=>by grind[Pn]
theorem aq(h:R.1.1.1≠R.1.1.2)(S:Pn R⊆P):R∈qd P:=ZL (ZL (XK ⟨S<|by simp[Pn],S<|by simp[Pn],h⟩)<|S<|by simp[Pn])<|S<|by simp[Pn]
theorem qS(h:P⊆Q):qd P⊆qd Q:=λ_ c=>aq (qn c)<|(Ps c).t h
def cH V D:={z∈(qd V)|AT (Pn z) D}
lemma qC(S:P⊆V)(m:AT P D):qd P⊆cH V D:=λ_z c=>ZD (qS S c)<|λ_ d _ k=>m _ (Ps c d) _<|Ps c k
lemma qb(c:#P=n)(d:2<=n):n^4<=2*#(qd P):=by rw[qd,tI,Fa,Fa,QD,c];linarith[nA (n^2) (have:=nA n d;XO:n*n<=2*(n*n-n))]
theorem mQ(hp:#P=n)(Y:#D<=C*n)j(g:2<=l)(Z:∀x∈B,l<=dg P D x)(G:∀x∈B,dg P D x<2^j*l):(∑x∈B,(dg P D x)^4)<=16*Cs.pr C*n^5*(lg n)^2*j:=by induction j generalizing B l with
 |zero=>simp[iQ λx c=>(Z x c).not_gt<|by simpa using G x c]|succ j ih=>let T:={x∈B|2*l<=dg P D x};let S:T⊆B:=KF _ _;let O:=Cs.fH Z g (C:=C) (by rwa[hp]);rw[hp]at O;rw[<-HZ S];linarith only[ih (B:=T) (l:=2*l) XO QG QG,O,(by exact(Ur _ _ (b:=(2*l)^4) λx c=>let⟨c,u⟩:=Xr c;ZQ QG).t<|Zj<|w Yd:(∑x∈B\T,(dg P D x)^4)<=_)]
def mC C n:=16*Cs.pr C*(lg n)^3
abbrev Fs k d c:=((mQ k d (lg n) le_rfl c<|λx _=>kt k le_rfl x).tq<|by rw[mC];ring:(∑x∈B,(dg P D x)^4)<=mC C n*n^5)
def IC(I:Finset X)(r:X->Finset Complex)(z:Qd):={i∈I|z∈qd (r i)}
def CD(I:Finset X)r z:=b0 (IC I r z) r
structure Sy(I:Finset X)(r:X->Finset Complex)(D:Finset Real)(n C:Nat):Prop where
 iE:∀i∈I,#(r i)=n
 cQ:∀i∈I,AT (r i) D
 ma:#D<=C*n
lemma nR(h:Sy I r D n C)(o:R∈qd P)(c:y∈CD I r R):R∈qd (nG P D y):=let⟨i,k,c⟩:=Xj c;aq (qn o)<|λ_ d=>ZD (Ps o d)<|h.cQ i (Qk k).1 _ c _<|Ps (Qk k).2 d
def lD(I:Finset X)r V D n W:={z∈(cH V D)|#(CD I r z)<=4*W*n}
def AB(I:Finset X)r n W:=∀i∈I,(∑z∈qd<|r i,#(CD I r z))<=W*n^5
def Dx C:=16384^8*(4000000000*(C+1))^17
theorem mP C n:0< mC C n:=by have:=lP n;rw[mC,Cs.pr,Cs.FO];positivity
theorem RZ(h:Sy I r D n C)(v:AB I r n W)(q:2<=n)(L:0<W)(S:∀i∈I,r i⊆V)(k:(n0 I))(w:#V<=n^4):∃G⊆I,(n0 G)/\#(b0 G r)<=4*W*n/\(#I)^8*n^15<=Dx C*(lg n)^17*#V^15*#G^8:=by
 let c:0<n:=by omega
 let⟨G,m,o,d,O⟩:∃G⊆I,(n0 G)/\#(b0 G r)<=4*W*n/\#I*n^4<=4*#(cH V D)*#G:=(by
  let A:=lD I r V D n W;let o:=by let c:=lower I _ (λi k=>show _ by
   let A:=lD I r V D n W;let B:=qd (r i) \ A;exact show n^4<=4*#{z∈A|z∈qd (r i)} from by linarith only[qb (h.iE i k) q,show 4*#B<=n^4 by refine NO ?_ (show 0<W*n from NX L XO);linarith only[show #B*(4*W*n)<=W*n^5 by refine le_trans (lower B (λz=>#(CD I r z)) ?_) ((Xf Yd).t (v i k));intro z c;let⟨c,m⟩:=Xr c;exact le_of_not_gt λG=>m (QH ⟨qC (S i k) (h.cQ i k) c,G.le⟩)],show #B+#{z∈A|z∈qd (r i)}=#(qd (r i)) by rw[Oq,OY];exact QG]);rw[<-T,SW I A _] at c;exact c
  let S:0<#I*n^4:=bP;let⟨z,Z,d⟩:=Qx A (λz=>#(IC I r z)) (by by_contra Y;grind[fy.1 Y,Yy]);let G:=IC I r z;let c:#I*n^4<=4*#(cH V D)*#G:=by refine o.t ?_;rw[mul_assoc];exact XZ ((Ur _ _ d).t (Zj (XF ..)))
  exact⟨G,KF ..,XE QG,(Qk Z).2,c⟩);refine⟨G,m,o,d,?_⟩;let⟨i,k⟩:=k;let U:=lt_of_lt_of_le c ((h.iE i k).s.le.trans (fc (S i k)));refine NO ?_ (pow_pos c 17);calc _=(#I*n^4)^8:=by ring
  _<=_:=Nw O _
  _=4^8*#(cH V D)^8*#G^8:=by ring
  _<=_:=Zj (XZ (show #(cH V D)^8<=4096^8*(sC C n)^17*#V^15 by refine(Nw (by
   exact le_trans (fc (show cH V D⊆b0 (tc V D 4) qd from (by intro z c;let⟨c,o⟩:=Qk c;exact Xk ⟨Pn z,mM.2 ⟨Ps c,(by refine(je ..).t ?_;refine XN ((je ..).t ?_);refine XN ((je ..).t ?_);simp),o⟩,aq (qn c) XB⟩))) (UL.trans (Ur _ _ (λA d=>(ql _).t (Nw (mM.1 d).2.1 4)))):#(cH V D)<=#(tc V D 4)*4^4) 8).t ?_;rw[mul_pow];exact(Zj ((let M:=#V;let b:=h.ma;let e:=c;show #(tc V D 4)^8<=16^8*(sC C n)^17*M^15 by
   let K:=sC C n;let H:=next K M;let E:=next K H;let J:=next K E;let q:0<K:=by have:=lP n;unfold K sC;positivity
   let c:=nX q U;let d:=nX q c;let G:=nX q d;refine le_trans (Nw (TS b e w le_rfl U (by positivity) λ_ o k=>TS b e o k c (by positivity) λ_ o k=>TS b e o k d (by positivity) λ_ o k=>TS b e o k G (by decide) λA _ _=>(let a:=A;show #(tc a D 0)<=1 by refine vi.2 ?_;intro A d B k;let c {A}(h:A∈tc a D 0):A=∅:=card_eq_zero.1 (zz (mM.1 h).2.1);exact QG)) _) ?_;change _<=16^8*K^17*M^15;rw[show 2*M*(2*H*(2*E*(2*J*1)))=16*(M*H*E*J) by ring,mul_pow,mul_assoc (16^8)];exact XZ (fu (nq K M) (nq K H) (nq K E))))).tq (by ring)))
  _=_:=by unfold sC Dx;ring
abbrev cn(h:Sy I r D n C)c k d:=let V:=CD I r;RZ h (λi k=>let P:=r i;by let B:=b0 (qd P) V;let S:∀z∈qd P,V z⊆B:=λz c y o=>Xk ⟨z,c,o⟩;let O(y)(o:y∈B):2<=dg P D y:=let⟨z,c,d⟩:=Xj o;ot<|ZE (QV<|nR h c d).1;let w(y)(Y:y∈B):WG (qd P) V y<=(dg P D y)^4:=(fc<|by grind[nR]).t<|ql _;let G:=(ft w).t<|Fs (h.iE i k) h.ma O;rw[oa]at G;exact le_trans (le_of_eq<|nN rfl λz c=>by rw[Uq.2<|S _ c]) G) c (mP C n) (λi k _ o=>Xk ⟨i,k,o⟩) k d
theorem Uo(h:Sy I r D n C)(c:#I<=n^3):#(b0 I r)<=n^4:=UL.trans<|(Ur _ _<|λi d=>(h.iE i d).le).t<|(Zj c).tq JR
theorem iS(k:Dt P D n C)(d:∀f∈F,UN f):Sy F (λf=>ig f P) D n C:=by refine⟨λf c=>(ic QG P).t k.iE,?_,k.ma⟩;intro f c x G y O;apply ZK G;intro a o;apply ZK O;intro b m;rw[pR QG];exact k.cQ _ o _ m
theorem fw(v:Dt P D n C)(w:#Q=n)(S:∀f∈F,UN f)(q:∀f∈F,2<=Ht Q P f):#F<=n^3:=(fc<|λf c=>let m:=q f c;by rw[<-pc _ _ QG]at m;let⟨a,o,b,k,d⟩:=qi.1 m;let Z:=Qk o;let⟨k,O⟩:=Qk k;exact Xk ⟨(a,b),QG,(Mv d).2 ⟨S f c,XK ⟨Z.2,O,(inj QG).ne d⟩⟩⟩).t<|UL.trans<|(Ur _ _<|λp _=>Cr.RW v p).t<|(Zj (by exact w▸OL _:#(d0 Q)<=n^2)).tq JR
def fe C:=Dx C*Cs.pr C^15
def DD P n C W:=∀F:Finset MC,(∀f∈F,UN f)->(∀f∈F,n<=8*mC C n*HT P f)->#F<=W
abbrev Ak(h:DD P n C W)w(m:#P=n)(c:∀f∈F,UN f)d(L:#(b0 F<|λf=>ig f P)<=4*mC C n*n):=let Q:=mC C n;(by
 let q(f)(p:f∈F):ig f P⊆(b0 F<|λf=>ig f P):=λz Z=>Xk ⟨f,p,Z⟩;let k:=pC w L (λf p=>by rw[ic<|c f p,m]) (λf p=>by rw[one_mul,Uq.2<|q f p,ic<|c f p,m]);rw[(JR:2*(1^2*(4*Q))=8*Q)]at k;let⟨f,d,v⟩:=Sw.RW d k;let O:#(i0 _ {g∈F|n<=8*Q*#(ig f P∩ig g P)})<=W:=by refine h _ (λa o=>ZK o λg p=>(c f d).nv.comp<|c g (Qk p).1) λa o=>?_;apply ZK o;intro g p;rw[qh<|c f d];exact(Qk p).2
 rw[Dj _<|oj (c _ d).nv]at O;exact v.t<|XZ O:_<=_)
def ch C:=Dx C*(128*Cs.pr C)^8
lemma bc(k:Dt P D n C)(h:UN f)(G:y∈ig (nv f) P)(o:x∈P)(c:At f x∈P):x∈nG P D y:=by apply ZK G;exact λu d=>QH<|ZJ o<|by rw[<-pR h,rO h];exact k.cQ _ d _ c
end Ns
namespace Pt
open Sw.Circle
variable{P B:Finset Complex}{D:Finset Real}{n t j C r T h:Nat}{y z:Complex}{Q:Finset Complex}{f:MC}{I:Qd}{M Z:Nat}{V:Finset Complex}{F:Finset MC}
open Ns
variable{S:Finset Complex}{η:Set Qd}
def ed(V:Finset Complex)(D:Finset Real):={z∈(V×ˢ V)|‖z.1-z.2‖∈D}
abbrev EB(O:#D<=C*n)(q:0<n)o(d:sC C n*#V<=T^2):=show#(ed V D)<=2*T*#V by induction V using EO with
 |_ V u=>rcases V.eN with h|h;simp[ed,h];let⟨x,G,l⟩:=Ux V (dg V D) h;let c:=w<|zb x V;refine(let N:=nG V D x;(w (by rintro⟨y,z⟩h;let⟨h,e⟩:=Qk h;let⟨c,d⟩:=QV h;by_cases h:y=x;subst y;exact FR _<|Vf _<|Xa ⟨Kf _,QH<|ZJ d e⟩;by_cases k:z=x;subst z;exact FR _<|FR _<|Xa ⟨QH ⟨c,by rwa[norm_sub_rev]⟩,Kf _⟩;exact Vf _<|QH<|ZJ QG e:ed V D⊆ed (e0 V x) D∪(({x}×ˢ N)∪(N×ˢ{x})))).t<|YG.t<|Nj (YG.tq<|by simp[dg,N,two_mul]) _:#(ed V D)<=#(ed (e0 V x) D)+2*dg V D x).t<|(NJ (u (e0 V x) (JV G) (c.t o)<|(XZ c).t d)<|XZ<|(NK (XD:2≠0)).1<|(dB O q o h l).t d).tq ?_;rw[<-Nat.mul_succ,Nat.succ_eq_add_one,Bo G]
theorem g(w:#S<=n)(l:#D<=C*n)(H:∀x∈B,2<=dg S D x):∑x∈B,(dg S D x)^4<=mC (C+1) n*n^2*#S^3:=by
 rcases zo #S with h|h;simp[iQ λy O=>Zz<|(H _ O).t YE];let J:=#D/#S+1;let d(k m:Nat):mC k m=16*Cs.pr 0*(k+1)^2*(lg m)^3:=by unfold mC Cs.pr Cs.FO Cs.WG;ring
 refine(Fs rfl ((Qv h).1 (ju _)|>.le) H).t ?_;let K:=lg #S;rw[d,d,(JR:(16*Cs.pr 0*(J+1)^2*K^3)*#S^5=16*Cs.pr 0*((J+1)*#S)^2*K^3*#S^3)];exact(Zj<|NB (XZ<|Nw (by simp[J,add_mul,one_mul];have:=Nat.div_mul_le_self #D #S;omega:_<=(C+1+1)*n) 2)<|Nw (show K<=lg n from XN XG) 3).t<|le_of_eq JR
lemma nB(v:Dt P D n C)(o:S⊆P){t:Qd}(c:t∈qd S)(O:y∈Bk P t):t∈qd (nG S D y):=let a:=qS o c;aq (qn c) λ_ d=>ZD (Ps c d)<|(Qk<|Ps ((by let⟨g,R,O⟩:=Xj O;obtain⟨f,c,rfl⟩:=QJ R;let⟨c,w⟩:=(mf<|qn a).1 c;simp[qd,tI,fp,KD,sN,sn,sD]at w a⊢;grind[bc]):t∈qd (nG P D y)) d).2
lemma mK(H:Dt P D n C)(d:S⊆P):∑z∈qd S,#(Bk P z)<=mC (C+1) n*n^2*#S^3:=let Z:=qd S;let V:=b0 Z<|Bk P;let G(z)(c:z∈Z):Bk P z⊆V:=QG;let O(y)(o:y∈V):2<=dg S D y:=let⟨z,c,h⟩:=Xj o;ot (QV (QV<|nB H d c h).1).1;let w(y):WG Z (Bk P) y<=(dg S D y)^4:=by refine(fc ?_).t<|ql _;grind[nB]
 le_trans (let h:=ft (s:=V)<|λy _=>w y;by rw[oa]at h;exact le_trans (le_of_eq<|nN rfl λz c=>by rw[Uq.2<|G _ c]) h)<|g (fc d|>.trans H.iE.le) H.ma O
def OI z:={t|∃f,UN f/\sN f z=t}
abbrev nQ h:=show uj (λf=>sN f I)from λ_ _ c=>um h<|congrArg (λt:Qd=>t.1.1) c
def Wk P z:=#(Bk P z)*∑g∈fx P z,HT P g^2
def lS C n:=8*mC (C+1) n+4000000000*(C+1)*lg n
def lH P C n r:={z∈(qd P)|#(Bk P z)<=lS C n*n*r^2}
def cT P:=b0 (qd P)<|fx P
def fh P:=∑f∈cT P,HT P f^5
theorem ID(d:I∈qd P)(c:sN f I∈qd Q):I∈qd (Cr.Pn P Q f):=by simp[qd,tI,fp,KD,sN,sn,sD,Cr.Pn,FN]at*;tauto
lemma cm(c:f∈cT P):UN f/\2<=HT P f:=let⟨_z,o,c⟩:=Xj c;let G:=(mf<|qn o).1 c;⟨G.1,(ot<|ZE (QV<|ID o G.2).1).tq<|pc _ _ G.1⟩
def FB(Z:Finset Qd)η:={z∈Z|OI z=η}
def cS C n:=2*lS C n*mC (C+1) n
abbrev qr(H:Dt P D n C)d{G}o:=let J:=lH P C n r;show n*(∑η∈G,#(FB J η)^2)<=cS C n*r*fh P by let Z:=J;let h(η:Set Qd)(_:η∈G):=(let k:=FB Z η;let m:=H;let p:=d;let A:=YD;let B:∀t∈k,OI t=η:=λz O=>(Qk O).2;(by
 rcases k.eN with h|h;simp[h];let⟨z,R,d⟩:=k.exists_min_image (λz=>#(Bk P z)) h;let O:=ZA<|A R;let G:={f∈(fx P z)|sN f z∈k};let l:=nQ<|qn O;let U f:=ig (nv f) P;let q(f)(c:f∈G):U f⊆Bk P z:=λ_ Y=>Xk ⟨_,QF nv (Qk c).1,Y⟩;let X(f)(c:f∈G):=((mf<|qn O).1 (Qk c).1).1.nv;let N:Sy G U D n C:=⟨λf c=>(ic (X f c) P).t m.iE,λf c x E y Y=>by apply ZK E;intro a N;apply ZK Y;intro b H;rw[pR<|X f c];exact m.cQ _ N _ H,m.ma⟩;rw[<-(Subset.antisymm (λt o=>by obtain⟨f,c,rfl⟩:=QJ o;exact(Qk c).2) λt o=>by obtain⟨f,c,rfl⟩:=(show t∈OI z by rw[B z R,<-B _ o];exact⟨SF 0,uS _,by simp[sN,sn,sD]⟩);exact QK ⟨f,QH ⟨(mf<|qn O).2 ⟨c,(Qk<|A o).1⟩,o⟩,rfl⟩:i0 (λf=>sN f z) G=k),Dj _ l,Dg l.injOn];refine(let V:=Bk P z;show #G^2*n^4<=#(ed V D)*∑i∈G,∑j∈G,#(U i∩U j)^2 by
  let B:=ed V D;let A (i):=U i×ˢ U i;let m (z:PC):=#{i∈G|z∈A i};let O:∑z∈B,m z=#G*n^2:=by
   unfold m;rw[SW B G _];let c (i)(H:i∈G):#{z∈B|z∈A i}=n^2:=by rw[Oq,Wq.2 (λz l=>let⟨a,b⟩:=QV l;QH ⟨Xa ⟨q _ H a,q _ H b⟩,N.cQ i H _ a _ b⟩:A i⊆B),Fa,N.iE i H,sq]
   exact(nN rfl c).t ZS
  let c (z):(m z)^2=#{p∈(G×ˢ G)|z∈(U p.1∩U p.2)×ˢ (U p.1∩U p.2)}:=by unfold m;rw[sq,<-Fa];congr 1;ext p;simp[A,FN,fp,jF];tauto
  let d:(#G*n^2)^2<=#B*(∑z∈B,(m z)^2):=by grind[sq_sum_le_card_mul_sum_sq]
  simp_rw[c] at d;rw[mul_pow,<-pow_mul,SW B (G×ˢ G) _,Zc] at d;exact d.t<|XZ<|ft λi _=>ft λj _=>by rw[sq,<-Fa];exact w λ_ h=>ZB h).t<|(Zj<|show #(ed (Bk P z) D)<=2*(lS C n*n*r)*#(Bk P z) by
  let⟨c,d⟩:=Qk<|A R;exact EB m.ma p (by
   exact Ns.Uo (iS m<|λf o=>ZK o λg G=>((mf<|qn c).1 G).1.nv)<|Xd.trans<|YE.t<|YE.t<|(Cr.RW m _).t<|NS (XD:3≠0) n)<|(NB ((show sC C n=(4000000000*(C+1)*lg n)*n by unfold sC;ring).le.trans<|Zj<|qa ..:sC C n<=lS C n*n) d).tq JR).t ?_;rw[mul_assoc,VF];exact XZ<|ft λf c=>NB (d _ (Qk c).2)<|(let e:=c;let c (g)(G:g∈G):=(mf<|qn O).1<|YD G;let a (g):=comp g<|nv f;let o (g)(G:g∈G):#(ig (nv f) P∩ig (nv g) P)=HT P (a g):=by unfold HT a;rw[iC,<-iI (c g G).1,iR (c g G).1]
    let K:i0 a G⊆fx P (sN f z):=λg G=>ZK G λb H=>(mf<|qn (c f e).2).2 ⟨(c _ H).1.comp (c f e).1.nv,by rw[show a b=comp b (nv f) by rfl,SD,Ud (c f e).1];exact(c _ H).2⟩;le_trans (by rw[Dg (by intro i j h;let u (x):=congrArg (λg=>At g<|At f x) h;simp only[a,Ac,uN (c _ e).1] at u;exact eo zero_ne_one (u 0)<|u 1:uj a).injOn];exact le_of_eq<|nN rfl λg G=>by rw[o g G])<|Xf K):#k^2*n^4<=2*(lS C n*n*r)*(∑z∈k,Wk P z)));let c:=ft h;unfold FB at c;rw[<-Zl,<-VF,Vw (s:=Z) o] at c;apply YV<|pow_pos d 3;calc _=(∑η∈G,#(FB Z η)^2)*n^4:=by unfold Z;ring
 _<=_:=le_trans c<|XZ<|(Xf YD).t<|show ∑z∈qd P,Wk P z<=mC (C+1) n*n^2*fh P by
  let d (z)(c:z∈qd P):Wk P z=∑f∈cT P,if f∈fx P z then #(Bk P z)*HT P f^2 else 0:=by let o:fx P z⊆cT P:=λ_ h=>Xk ⟨z,c,h⟩;rw[<-kF,Oq,Wq.2 o,<-VF];rfl
  rw[nN rfl d,YF,fh,VF];exact ft λf G=>by rw[<-kF,<-Zl];let h:=mK H<|show Cr.Pn P P f⊆P from YD;rw[pc _ _ (cm G).1] at h;exact(Zj<|(Xf<|λz c=>let c:=Qk c;ID c.1 ((mf<|qn c.1).1 c.2).2).t h).tq<|by unfold Ht HT;ring
 _=_:=by unfold cS;ring
theorem sQ(u:UN f)(q:I∈qd (Cr.Pn P Q f)):sN f I∈qd (ig f P∩Q):=let O{t}(H:t∈Cr.Pn P Q f):At f t∈ig f P∩Q:=jF.2 ⟨QF _ (Qk H).1,(Qk H).2⟩;let G:=QV q;let⟨c,d,l⟩:=XJ<|ZE G.1;ZL (Xa ⟨XK ⟨O c,O d,(inj u).ne l⟩,O (QV G.1).2⟩)<|O G.2
abbrev mY(H:Dt P D n C)(R:Dt Q D n C)o G(W:n<=r^2*Ht P Q f)(w:8*mC (C+1) n*n*r^2<=M):=let S:=Cr.Pn P Q f;let B:={z∈(qd S)|#(Bk P z)<=M/\#(Bk Q<|sN f z)<=M};let a:=mC (C+1) n;let k:=Ht P Q f;let O:#S=k:=pc _ _ o;let J:0<n:=by have:=(fc<|show S⊆P from YD).t H.iE.le;change 2<=k at G;omega
 let T:=#(qd S\B);let q:T*M<=2*(a*n^2*k^3):=le_trans (lower _ (λz=>#(Bk P z)+#(Bk Q<|sN f z)) λz c=>let⟨c,l⟩:=Xr c;le_of_not_gt λh=>l<|QH ⟨c,XO⟩)<|(Xf Yd).t (by rw[sS,two_mul];exact NJ (O▸mK H YD) (by
  let hw:K (sN f) (qd S)⊆qd (ig f P∩Q):=by intro t Y;obtain⟨z,c,rfl⟩:=QJ Y;exact sQ o c
  let h:=(Xf hw).t<|mK R Zh;rw[Dg (Function.LeftInverse.injective<|Ud o).injOn]at h;exact h));let g:0<a:=mP _ _;by change k^4<=4*#B;linarith only[qb O G,(by apply YV (bP:0<2*a*n^2);exact ZZ<|ZY ((XZ<|XZ W:T*(8*a*n*n)<=_))<|(Zj<|(XZ w).t q:T*(8*a*n*r^2)*k<=_):4*T<=k^4),(Kq YD:T+#B=#(qd S))]
abbrev cx v(w:Dt Q D n C)q(u:∀f∈F,UN f)(X:∀f∈F,2<=Ht P Q f)(J:∀f∈F,n<=r^2*Ht P Q f):=show n*(∑f∈F,Ht P Q f^4)<=4*cS C n*r*(fh P+fh Q)by let L:=lH P C n r;let p:=lH Q C n r;let G:=K OI L∪K OI p;let W(f)(O:f∈F):Ht P Q f^4<=4*#{z∈L|sN f z∈p}:=(mY v w (u f O) (X f O) (J f O) (Zj<|Zj<|VN ..:8*mC (C+1) n*n*r^2<=lS C n*n*r^2)).t<|XZ<|fc λz c=>let⟨c,d,o⟩:=Qk c;QH ⟨QH ⟨qS YD c,d⟩,QH ⟨qS Zh<|sQ (u _ O) c,o⟩⟩;let l(z)(c:z∈L):OI z∈G:=Vf _<|QF _ c;let Y(z)(c:z∈p):OI z∈G:=FR _<|QF _ c;let h:=ft W;rw[<-VF]at h;let H:=NJ (qr v q l)<|qr w q Y;rw[<-mul_add]at H;exact ZW<|le_trans (ZU<|h.t<|ZU<|((by rw[SW F L _,<-Vw l];apply ft;intro η _;apply Ur;intro z d;apply Fo (λf=>sN f z) _ (nQ<|qn<|YD<|ZA d).injOn;exact λf c=>QH ⟨(Qk c).2,((let a:=u _ (Qk c).1;show OI (sN f z)=OI z by ext t;constructor;rintro⟨g,G,rfl⟩;exact⟨comp g f,G.comp a,SD ..⟩;rintro⟨g,G,rfl⟩;exact⟨comp g<|nv f,G.comp a.nv,by rw[SD,Ud a]⟩)).t (Qk d).2⟩:_<=∑η∈G,#(FB L η)*#(FB p η))).t<|by rw[<-sS];apply ft;intro η _;rcases le_total #(FB L η) #(FB p η) with e|e;exact(ZT e).t<|(sq _).ge.t<|qa ..;exact(ZU e).t<|(sq _).ge.t<|VN ..)<|(mul_left_comm ..).le.trans<|ZU H
theorem ki(q:Dt P D n C)(v:0<n)j(O:F⊆cT P)(R:0<r)(l:∀f∈F,r^2*HT P f<n)(H:∀f∈F,n<=(2^j*r)^2*HT P f):r*(∑f∈F,HT P f^5)<=32*cS C n*fh P:=by induction j generalizing F r with
 |zero=>simp[(iQ λf c=>(l f c).ng<|by simpa using H f c)]|succ j w=>
  let J:={f∈F|n<=(2*r)^2*HT P f};let o:J⊆F:=YD;let d:r^2*(∑f∈J,HT P f^5)<=n*(∑f∈J,HT P f^4):=by rw[VF,VF];exact ft λf c=>(le_of_eq JR).t<|Zj (l f<|o c).le
  rw[<-HZ o];linarith only[(NO ((le_of_eq JR).t<|(d.t<|cx q q v (λf c=>(cm<|O<|o c).1) (λf c=>(cm<|O<|o c).2)<|λ_ c=>(Qk c).2).tq JR) R:r*(∑f∈J,HT P f^5)<=16*cS C n*fh P),w (F:=F\J) (Yd.t O) XO (λf c=>lt_of_not_ge λh=>Zk c<|QH<|ZJ (ZV c) h)<|λf c=>by rw[<-mul_assoc,<-pow_succ];exact H f<|ZV c]
def k C n:=64*cS C n
lemma s C n:0<cS C n:=have:=mP (C+1) n;NX (NX (XD:0<2)<|(NX (XD:0<8) this).te<|VN ..) this
end Pt
end Cr
end Nr
end
