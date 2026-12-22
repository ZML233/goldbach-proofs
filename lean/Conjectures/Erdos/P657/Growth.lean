import Conjectures.Erdos.P657.Structure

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
namespace Cr
namespace Ns
open Sw.Circle
variable{P A:Finset Complex}{D:Finset Real}{n t C r s T h R:Nat}{u:Lb}{z:Complex}{f:MC}{W:Nat}{F:Finset MC}{v:Type*}{I:Finset v}{U:v->Finset Complex}
section
open Dv.Rn
variable{c:Complex}
def wt C n:=8*mC C n
structure AC(P:Finset Complex)(n s W:Nat):Prop where
 e:#(sH P n s)<=W
 j:∀c:Complex,#(Si.ba P c n s)<=W
def Al(F:Finset MC):=(∀f∈F,∀g∈F,f.1=g.1)\/∃c:Complex,∀f∈F,∀g∈F,At f c=At g c
abbrev RP p d(k:AC P n s W)(q:Al F)(O:∀f∈F,UN f)(o:f∈F):=show#{g∈F|n<=s*#(ig f P∩ig g P)}<=W by
 rw[<-Dj _<|oj (O _ o).nv];rcases q with h|⟨c,h⟩;let S:#(K SF _)<=W:=Xd.trans k.e;apply le_trans _ S;apply w;intro x j;obtain⟨g,G,rfl⟩:=QJ j;exact(let r:=comp (nv f) g;let e:SF r.2=r:=Ix (show r.1=1 by simp[r,comp,nv,<-(h _ o _<|ZA G),(O _ o).ne]).s rfl;QK ⟨_,(Mm p).2<|by rw[e,qh QG];exact QG,e⟩);let S:#(K (Si.sP c) _)<=W:=Xd.trans<|k.j c;refine(w ?_).t S;intro x j;apply ZK j;intro g G;let G:=Qk G;exact let a:=O _ o;let m:=comp (nv f) g;let o:At m c=c:=by rw[(rfl:m=comp (nv f) g),Ac,<-(h _ o _ G.1),uN a]
  let e:Si.sP c (db m.1)=m:=by rw[Si.sP,Si.t<|a.nv.comp<|O _ G.1];refine Ix rfl ?_;change c-m.1*c=m.2;rw[At]at o;linear_combination-o
  QK ⟨_,(Si.z p d).2<|by rw[e,qh a];exact G.2,e⟩
end
def y C n R:=64*Cs.pr C*R^4*(lg n)^2
abbrev Gy(d:Sy I U D n C){j}(Z:Sy I j D n C)(k:(n0 I))(L:#I<=n^3)(S:#(b0 I U)<=T*n)(Q:∀i∈I,n<=R*#(j i∩U i))c(q:R<n):=let Y:=b0 I j;(let V:=b0 I U;let J(i)(o:i∈I):U i⊆V:=QG;let l:=(n-1)/R+1;let o(i)(p:i∈I):l<=#(j i∩V):=le_trans ((Qv c).2<|by rw[mul_comm];have:=Q i p;omega)<|w<|inter_subset_inter (Subset.refl<|j i)<|J i p;let K:=d.ma.t<|XZ<|let⟨i,k⟩:=k;(d.iE i k).s.le.trans<|w<|J i k;NN (by calc _<=#Y*(R*l)^4:=XZ<|ZQ<|by rw[mul_comm];have:=(Qv c).1<|show(n-1)/R<l from ju _;omega
 _=R^4*(#Y*l^4):=JR
 _<=_:=XZ<|ur rfl K Z.cQ o<|XN<|jv XO c
 _<=_:=XZ<|NB (XZ<|ZQ S)<|ZQ<|le_trans (XN<|YN (XO:#V<=2*#V))<|LQ (Uo d L)<|c.t q
 _=_:=by rw[y];ring)<|pow_pos (c.t q) 4:#Y<=y C n R*T^5*n)
def Py C n T:=(Dx C+1)*(lg n)^3*T^2*wt C n
abbrev ag(Q:AC P n (wt C n) W)(J:Dt P D n C)Z(w:2*wt C n<=n)(j:Al F)(K:∀f∈F,UN f)V(S:#(b0 F<|λf=>ig f P)<=T*n):=show#F<=Py C n T*W by rcases F.eN with c|c;simp[c];let M:=iS J K;let⟨l,k,d,p,h⟩:=cn M Z c<|Uo M V;exact le_of_pow_le_pow_left₀ (XD:8≠0) (zl _)<|let a:=l;let e:=(by rcases j with j|⟨c,j⟩;exact Or.inl<|λ_ o _ O=>j _ (k o) _<|k O;exact Or.inr ⟨c,λ_ o _ O=>j _ (k o) _<|k O⟩:Al l);let i:∀f∈a,UN f:=λf q=>K f<|k q;let q:#a<=wt C n*W:=(by let k(f)(l:f∈a):ig f P⊆(b0 a<|λf=>ig f P):=λz K=>Xk ⟨f,l,K⟩;let o:=pC (X:=λf=>ig f P) (F:=a) (r:=1) XO p (λf l=>by rw[ic<|i f l,J.iE]) (λf l=>by rw[one_mul,Uq.2<|k f l,ic<|i f l,J.iE]);rw[(JR:2*(1^2*(4*mC C n))=8*mC C n)]at o;let⟨f,d,M⟩:=Sw.RW d o;exact M.t<|XZ<|RP XO w Q e i d);let⟨g,d⟩:=c;NN (le_trans (le_trans (le_trans h<|NB (NB (NB ((Nc _).t<|YW XD:Dx C<=(Dx C+1)^8)<|NW (lP n) (XD:17<=24))<|ZQ S)<|ZQ q)<|by rw[mul_pow T n];exact Zj<|XZ<|Zj<|NW (by let L:=(fc<|λz Y=>Xk ⟨g,d,Y⟩).t S;rw[ic<|K _ d,J.iE] at L;exact Nat.pos_of_mul_pos_right<|(XO:0<n).te L) (XD:15<=16))<|le_of_eq<|(by unfold Py;ring:(Dx C+1)^8*(lg n)^24*(T^16*n^15)*(wt C n*W)^8=_))<|pow_pos (XO:0<n) 15
section
open Dv.Rn
variable{c w:Complex}
abbrev vN(p:Dt P D n C){u:v->MC}(o:∀i∈I,UN<|u i):=(by refine⟨λi d=>(ic (o i d) P).t p.iE,?_,p.ma⟩;intro i d x O y S;apply ZK O;intro a G;apply ZK S;intro b j;rw[pR QG];exact p.cQ _ G _ j:Sy I _ D n C)
abbrev rE(p:Dt P D n C)S(o:∀f∈F,n<=R*HT P f)O G:=show _<=y C n R*n from le_trans (Fp p p S o O G)<|by rw[y];exact(NI _ (XD:0<64)).t<|le_of_eq JR
abbrev tf(p:Dt P D n C)d(O:∀f∈F,n<=R*HT P f)(S:R<n):=fw p p.iE d<|λf G=>Ez<|by rw[mul_one];exact S.te<|O f G
lemma Cu(p:Dt P D n C)(O:∀f∈F,UN f)(J:∀f∈F,n<=R*HT P f)(K:0<R)(k:R<n)(j:(n0 F))(q:Mt.rH P n R<|Mt.tn w c):#(b0 (i0 (CJ w c) F)<|λf=>ig f P)<=(y C n R)^31*n:=let Y:=λf=>ig f<|ig (Mt.tn w c) P;let M:Sy F Y D n C:=by simp_rw[Y,<-iC];exact vN p<|λf o=>(O f o).comp q.1
 let Z:=tf p O J k;(fc λx L=>by grind[Xj L]).t<|(Gy M (vN p<|λ_ _=>q.1:Sy F (λf=>ig (CJ w c f) P) D n C) j Z (Gy (iS p O) M j Z (rE p O J K k) (λf o=>by rw[iI QG];exact q.2) K k) (λf o=>(nj P w c q.1 f).s▸J f o) K k).tq JR
abbrev al(j:AC P n (wt C n) W)(p:Dt P D n C)k q(d:Al F)O S G(o:R<n):=ag j p k q d O (tf p O S o)<|rE p O S G o
def pM C n W:=let Z:=y C n<|wt C n;(Py C n (Z^31)*W+1)*(Py C n Z*W)
lemma wP C n:0<wt C n:=NX (XD:0<8)<|mP C n
theorem ru(q:AC P n (wt C n) W)(p:Dt P D n C)(L:2*wt C n<=n):DD P n C<|pM C n W:=by
 intro F j S;let G:=wP C n;let k:wt C n<n:=XO;by_cases d:∀f∈F,f.1=1;exact(al q p XO L (Or.inl QG) j S G k).t<|NI _ XO;push Not at d;let⟨g,J,M⟩:=d;let V:=g.2/(1-g.1);let⟨c,Y⟩:∃c,g=tn g.1 c:=(by refine⟨V,Ix rfl ?_⟩;change g.2=V-g.1*V;rw[<-one_sub_mul,mul_div_cancel₀ _ QG]);let B:=K (CJ g.1 c) F;let o(x)(Z:x∈B):x.1=g.1:=by apply ZK Z;intro f O;rfl
 let d:=ag q p XO L (Or.inl QG:Al B) (by grind[UN]) (Xd.trans<|tf p j S k)<|Cu p j S G k QG (by grind[Mt.rH,wt]);exact le_trans (cB (CJ g.1 c) (λf O=>QF _ O)<|λx _=>al q p XO L (let w:=g.1;Or.inr ⟨c,λf O g S=>let o:=congrArg UP<|(Qk O).2.t (Qk S).2.s;by change At f c-w*At f c=At g c-w*At g c at o;grind[one_sub_mul,mul_left_cancel₀]⟩) (λf O=>j _<|ZA O) (λf O=>S _<|ZA O) G k)<|Zj<|d.t<|Nc _
variable{G:Type*}[AddCommGroup G][DecidableEq G]
theorem Ke(p:Pp P)(h:∀t∈A,z+t∈P):Wf A:=⟨λa o b d c O e=>add_left_cancel<|p _ (h _ d) _ QG _ (h _ O)<|by rw[add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,norm_sub_rev c,(QG:a-b=b-c)],λy=>(vi.2 λx j a o=>by grind[Qk j,Qk o]).t ZS⟩
end
def bs C:=ch C*(16*Cs.pr C)^15+1
def Tj C n W r:=bs C*(lg n)^11*W*r^2
open Dv.Rn
variable{G:Type*}[AddCommGroup G][DecidableEq G]
theorem tV(p:#P=n)C:n<=wt C n*HT P (SF 0):=by rw[Hq ZS];simpa[p]using(NI _<|wP C n)
end Ns
open Sw.Circle
variable{n i m C r a h:Nat}{f g:MC}{W:Nat}
namespace Hr
variable{a:Real}
theorem pB C n(hw:0<W):Ns.pM C n W<=Ns.pM C n 1*W^2:=by unfold Ns.pM;exact le_trans (Zj<|Nj hw _)<|le_of_eq JR
def Ml(f:Nat->Nat):=∃d:Nat,∀ᶠ n in QT,f n<=(lg n)^d
namespace Ml
variable{f g:Nat->Nat}
lemma ct a:Ml<|λ_=>a:=ZG 1<|by simpa[pow_one]using lT.e<|Fy a
lemma e:Ml lg:=ZG 1 ZS
lemma mul(c:Ml f)(G:Ml g):Ml<|λn=>f n*g n:=let⟨i,H⟩:=c;let⟨j,o⟩:=G;⟨i+j,by filter_upwards[H,o]with n a b;rw[pow_add];exact NB a b⟩
lemma pow(c:Ml f)r:Ml<|λn=>(f n)^r:=let⟨i,H⟩:=c;⟨i*r,by filter_upwards[H]with n a;rw[pow_mul];exact Nw a r⟩
lemma add(o:Ml f)(G:Ml g):Ml<|λn=>f n+g n:=let⟨i,H⟩:=o;let⟨j,M⟩:=G;⟨max i j+1,by filter_upwards[H,M,lT.e<|Fy 2]with n a b h;exact(NJ (a.t<|NW (lP n)<|le_max_left i j)<|b.t<|NW (lP n)<|le_max_right i j).t<|(Nat.mul_two _).ge.t<|XZ h⟩
lemma ma(c:Ml f)r:∀ᶠ n in QT,(f n)^r<=n:=by let⟨i,H⟩:=c.pow r;filter_upwards[H,oY 1 i]with n h l;exact QG
abbrev p(c:Ml f):=by simpa only[pow_one]using c.ma 1
lemma wt C:Ml<|Ns.wt C:=(ct 8).mul<|(ct _).mul<|e.pow 3
theorem y(C:Nat)(h:Ml f):Ml<|λn=>Ns.y C n<|f n:=((ct _).mul<|h.pow 4).mul<|e.pow 2
theorem Py(C:Nat)(h:Ml f):Ml<|λn=>Ns.Py C n<|f n:=(((ct _).mul<|e.pow 3).mul<|h.pow 2).mul<|wt C
theorem s C:Ml<|λn=>pM C n 1:=let Z:=ct 1;let h:=y C<|wt C;(((Py C<|h.pow 31).mul Z).add Z).mul<|(Py C h).mul Z
end Ml
def Gw G[AddCommGroup G][DecidableEq G]:=∀d:Nat,∃N:Nat,∀A:Finset G,ThreeAPFree (A:Set G)->N<=#A->(lg #A)^d*#A<#(A-A)
theorem LP m i:lg (m^(i+1))<=(i+1)*lg m:=by induction i with
 |zero=>simp|succ i ih=>rw[pow_succ,aU];exact(mL ..).t XO
end Hr
end Cr
namespace Cr
namespace HK
variable{G:Type*}[AddCommGroup G][DecidableEq G]{A:Finset G}{S:Finset ℤ}{R:Finset Real}{a b m p:Nat}
def x(p m:Nat):=let Z:=2*(p:ℤ)/m;K (λj:ℤ=>(j:ZMod p)*(m:ZMod p))<|Icc (-Z) Z
lemma ve(M:0< m)(c:a<=2*p)(e:b<=2*p)(h:a≡b[MOD m]):((b:ZMod p)-a)∈x p m:=let⟨j,J⟩:=h.dvd;QK<|⟨j,QI.2 ⟨by rw[neg_le,Int.le_ediv_iff_mul_le XO,neg_mul,mul_comm j,<-J];omega,by rw[Int.le_ediv_iff_mul_le XO,mul_comm,<-J];omega⟩,let w:=congrArg (Int.cast:ℤ->ZMod p) J;by push_cast at w;exact QG⟩
theorem sR(h:5*#S< m):∃f:ℤ->Nat,(∀a,f a< m)/\∀a b c d:ℤ,a+b-(c+d)∈S->f a+f b=f c+f d->a+b=c+d:=by
 let⟨u,j⟩:=exists_nat_subset_range<|K Int.natAbs S;let⟨p,P,H⟩:=Nat.exists_infinite_primes<|max m u;let:Fact p.Prime:=⟨H⟩;let M:0< m:=XO;let T:#S*#(x p m)<p:=by apply lt_of_mul_lt_mul_right _ bP;calc
  _<=#S*(5*p):=by rw[mul_assoc];let V:=2*(p:ℤ);exact XZ<|(by let k:m<=p:=XO;let h:0<=V/m:=bP;let e:=Int.ediv_mul_le V (XO:(m:ℤ)≠0);apply(nA m Xd).t;rw[IQ];zify;exact((XO:((V/m+1- -(V/m)).toNat:ℤ)=2*(V/m)+1))▸XL)
  _=p*(5*#S):=JR
  _<p*m:=KJ h H.pos
 let n:=x p m;let⟨r,i⟩:∃r:ZMod p,∀s∈S,r*(s:ZMod p)∈n->s=0:=(let F(s:ℤ):=K (λt=>t/(s:ZMod p)) n;let g:¬(JZ:Finset<|ZMod p)⊆b0 S F:=λh=>(by simpa using(w h).tl<|(card_biUnion_le_card_mul S F #n QG).tl T:p<p).false;let⟨r,_,j⟩:=not_subset.1 g;⟨r,λs h e=>by by_contra i;exact j<|Xk ⟨s,h,QK ⟨_,e,mul_div_cancel_right₀ _<|λH=>i<|Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 H)<|by simpa using(λs e=>(XM QG).te<|(le_max_right ..).t P) s h⟩⟩⟩);let t(a:ℤ):=(r*a).val;let l(a:ℤ):t a<p:=ZMod.val_lt _;refine⟨λa=>t a % m,λa=>Nat.mod_lt _ M,λa b c d e g=>sub_eq_zero.1<|i _ e ?_⟩;let L:=ve (a:=t c+t d) (b:=t a+t b) (p:=p) M (Yz (l c)<|l d) (Yz (l a)<|l b) (by rw[Nat.ModEq,Nat.add_mod,Nat.add_mod<|t a,g]);simp[t,Dz] at L;push_cast;rwa[mul_sub,mul_add,mul_add]
omit [DecidableEq G] in
lemma pR{H}[AddMonoid H][DecidableEq H](e:ThreeAPFree (A:Set G)){f:G->H}(g:∀a∈A,∀b∈A,∀c∈A,f a+f c=f b+f b->a+c=b+b):ThreeAPFree (K f A:Set H)/\#(K f A)=#A:=⟨λx X y Y z Z h=>by obtain⟨a,s,rfl⟩:=QJ X;obtain⟨b,t,rfl⟩:=QJ Y;obtain⟨c,u,rfl⟩:=QJ Z;exact congrArg f<|e s t u<|g a s b t c u h,Vr.2 λx X y Y h=>e X Y Y<|g x X y Y y Y<|h▸rfl⟩
theorem U(c:ThreeAPFree (R:Set Real)):∃B:Finset ℤ,ThreeAPFree (B:Set ℤ)/\#B=#R/\#(B-B)<=2*#(R-R):=by
 let⟨t,T⟩:∃t:Real,∀a∈R,∀b∈R,∀c∈R,⌊t*a⌋+⌊t*c⌋=⌊t*b⌋+⌊t*b⌋->a+c=b+b:=(by let⟨t,T⟩:=(K (λx=>2/|x|)<|R+R-(R+R)).finite_toSet.bddAbove;refine⟨t,?_⟩;intro a H b j c f e;by_contra i;let l:=(div_le_iff₀<|abs_pos.2<|XW i).1<|T<|QF _<|Ib.2 ⟨_,CF.2 ⟨_,H,_,f,rfl⟩,_,CF.2 ⟨_,j,_,j,rfl⟩,rfl⟩;let u:(⌊t*a⌋:Real)+⌊t*c⌋=⌊t*b⌋+⌊t*b⌋:=Qh e;rcases le_total (a+c-(b+b)) 0 with h|h;rw[abs_of_nonpos h]at l;linarith[l,u,IH<|t*b,IJ<|t*a,IJ<|t*c];rw[abs_of_nonneg h]at l;linarith[l,u,IJ<|t*b,IH<|t*a,IH<|t*c]);let f(x:Real):=⌊t*x⌋;let v:=pR c (f:=f) T;let V:Finset ℤ:={0,1};let J:K f R-K f R⊆V+K f (R-R):=by
  intro x X;obtain⟨_,u,_,v,rfl⟩:=Ib.1 X;obtain⟨a,e,rfl⟩:=QJ u;obtain⟨b,j,rfl⟩:=QJ v;let d:=t*a;let g:=t*b;let W:=⌊d⌋-⌊g⌋;let H:W=⌊d-g⌋\/W=⌊d-g⌋+1:=(let e:⌊d-g⌋<=W:=by rw[Int.floor_le_iff,IU];linarith only[IH d,IJ g]
   let l:W-1<=⌊d-g⌋:=by rw[Int.le_floor,IU,IU,Int.cast_one];linarith only[IJ d,IH g]
   XO);rw[<-mul_sub]at H;let M:=QF f<|Ib.2 ⟨a,e,b,j,rfl⟩;rcases H with h|h;exact CF.2 ⟨0,by simp[V],_,M,by rw[zero_add];exact h.s⟩;exact CF.2 ⟨1,by simp[V],_,M,by rw[add_comm,h.s]⟩
 exact⟨_,v.1,v.2,(w J).t<|card_add_le.trans<|NB (by simp[V]) Xd⟩
def z G[AddCommGroup G][DecidableEq G]:=∀A:Finset G,ThreeAPFree (A:Set G)->∃R:Finset Real,ThreeAPFree (R:Set Real)/\#R=#A/\#(R-R)<=2*#(A-A)
open Sw.Circle
def Z:=∀d:Nat,∀ᶠ m:Nat in QT,∀A⊆fC m,ThreeAPFree (A:Set Nat)->(lg m)^d*#A< m
lemma gr(h:Z)(L:z G):Hr.Gw G:=λd=>let⟨J,q⟩:=VT.1<|h<|4*d+1;let⟨M,o⟩:=VT.1<|lT.e<|Fy<|5*4^4+1;⟨J+M+1,λA l u=>by by_contra! D;let V:=lg #A;let⟨T,t,i,j⟩:=(let K:=V^d;(by let⟨R,j,e,r⟩:=L A l;let⟨B,k,H,c⟩:=U j;rw[e]at H;rw[<-H];let⟨f,M,e⟩:=sR (S:=B+B-(B+B)) (m:=5*(4*K)^4*#B+1) (by rw[mul_assoc];exact ZN<|XZ<|(let n:=(XE<|by rw[H];exact XO);by let T:=pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub n B 2 2;rw[two_nsmul]at T;exact_mod_cast T.t<|mul_le_mul_left (pow_le_pow_left₀ bP ((div_le_iff₀<|by exact_mod_cast XH n).2<|by exact_mod_cast(c.t<|(XZ<|r.t<|XZ D).tq<|by rw[H];ring):(#(B-B):ℚ≥0)/#B<=(4*K)) 4) (#B:ℚ≥0)));let t:=pR k λa L b k c H=>e _ _ _ _<|Ib.2 ⟨_,CF.2 QG,_,CF.2 QG,rfl⟩;exact QG:∃T:Finset Nat,ThreeAPFree (T:Set Nat)/\#T=#A/\T⊆fC (5*(4*K)^4*#A+1)));let m:=5*(4*V^d)^4*#A+1;let c:=i.s.le.trans<|(w j).tq<|Yc _;let H:5*4^4+1<=V:=o _ XO;let g:=q m XO T j t;rw[i]at g;let f:V<=lg m:=XN<|YN c;apply g.ng;refine le_trans ?_<|Zj<|ZQ f;let r:1<=V^d:=Nat.one_le_pow _ _ XO;unfold m;rw[mul_pow,mul_comm 4 d,pow_succ _<|d*4,pow_mul];nlinarith only[(NX (QE XO) XO:1<=(V^d)^4*#A),nA ((V^d)^4*#A) H]⟩
theorem M(h:Z):Hr.Gw Complex/\Hr.Gw Rn.U:=⟨gr h<|λA H=>let⟨t,T⟩:=Infinite.exists_notMem_finset<|K (λz:Complex=>-z.re/z.im)<|A+A-(A+A);let f(z:Complex):=z.re+t*z.im;let v:=pR H (by
  intro a u b v c W h;let x:=a+c-(b+b);let X:=Ib.2 ⟨_,CF.2 ⟨_,u,_,W,rfl⟩,_,CF.2 ⟨_,v,_,v,rfl⟩,rfl⟩;let l:x.re+t*x.im=0:=by simp[x,Nx,QL,Kx,zx];linarith
  by_cases n:x.im=0;exact sub_eq_zero.1 (kC (by simpa[n]using l) n:x=0);grind[div_eq_iff]:∀a∈A,∀b∈A,∀c∈A,f a+f c=f b+f b->a+c=b+b);⟨_,v.1,v.2,(w (by intro x h;obtain⟨_,g,_,i,rfl⟩:=Ib.1 h;apply ZK g;intro a s;apply ZK i;intro b k;exact QK ⟨a-b,Ib.2 ⟨a,s,b,k,rfl⟩,by simp[f];ring⟩:_⊆K f (A-A))).t<|Xd.trans XO⟩,gr h<|by
 intro A o;let f(x:Rn.U):=Complex.arg (x.toMul:Complex);let v:=pR o (λa _ b _ c _ h=>have u:=congrArg Circle.exp h;by simp[Circle.exp_add,f]at u;exact Additive.toMul.j u:∀a∈A,∀b∈A,∀c∈A,f a+f c=f b+f b->a+c=b+b);let T:=K f A-K f A;let g(t:Real):Rn.U×Bool:=(Additive.ofMul<|Circle.exp t,decide<|t<=0);let L (x:Real)(X:x∈T):(g x).1∈A-A/\-(2*Real.pi)<x/\x<=2*Real.pi:=by obtain⟨_,u,_,v,rfl⟩:=Ib.1 X;apply ZK u;intro a s;apply ZK v;exact λb k=>let S:=(b.toMul:Complex);⟨by simp[g,f,Circle.exp_arg];exact Ib.2 ⟨a,s,b,k,rfl⟩,by linarith[Complex.neg_pi_lt_arg (a.toMul:Complex),Complex.arg_le_pi S],by linarith[Complex.neg_pi_lt_arg S,Complex.arg_le_pi (a.toMul:Complex)]⟩
 let s:#T<=#((A-A)×ˢ (JZ:Finset Bool)):=by
  refine Fo g (λx X=>ZL ((L x X).1)<|UE _) λx X y Y J=>?_;let⟨_,i,l⟩:=L y Y;let r:=congrArg QP J;let u:x<=0↔y<=0:=by simpa[g] using congrArg UP J
  by_cases n:x<=0;exact Circle.exp_injOn_Ioc (b:=0) XL
    (ZJ (L x X).2.1 n) ⟨i,u.1 n⟩ r;exact Circle.exp_injOn_Ioc (a:=0) ZS
   ⟨lt_of_not_ge n,(L x X).2.2⟩ ⟨lt_of_not_ge<|mt u.2 n,l⟩ r
 refine⟨_,v.1,v.2,s.tq ?_⟩;simp[mul_comm]⟩
end HK
namespace Vn
variable{N:Nat}[NeZero N]
open BL Gg Hy AO MH Oc uI
theorem x:HK.Z:=λd=>let⟨M,i⟩:=VT.1<|oY 1<|100*d+1;by filter_upwards[Fy _]with n o;intro A c f;let⟨r,z,h,H⟩:∃r≥(M+500),2^(r^100)<=n/\n<2^((r+1)^100):=(let P(r:Nat):=2^(r^100)<=n;let r:=Nat.findGreatest P n;let H(m:Nat)(M:P m):m<=n:=(NS (XD:100≠0) m).t<|Yw.le.trans M;let e:P<|M+500:=o;⟨r,Nat.le_findGreatest (H _ e) e,Nat.findGreatest_spec (H _ e) e,lt_of_not_ge λhw=>Nat.findGreatest_is_greatest (P:=P) (ju r) (H _ hw) hw⟩);let w:=(ZS:0<2^(r^100)).te h;let e:=i (2^r)<|(XO:M<=r).t Yw.le;rw[lg]at e;rw[VK (XD:1<2),one_mul,pow_succ]at e;let V:=(ZT (by apply le_trans _ e;rw[mul_comm _<|r+1,pow_mul (r+1) 100];exact NB XO<|Nw (IX w.ne' H) d:3*(lg n)^d<=_)).tl<|iU XO h c f;rw[mul_assoc]at V;omega
abbrev gr:=HK.M x
end Vn
end Cr
open Cr.PR Cr.Hr
namespace Cr
namespace cq
open Sw.Circle
variable{P:Finset Complex}{D:Finset Real}{n C:Nat}{u:Lb}{W:Nat}
open Dv.Rn
variable{G:Type*}[AddCommGroup G][DecidableEq G]{J:Finset G}
def lS C n:=Py C n<|y C n (wt C n)^6
def PK G[AddCommGroup G][DecidableEq G]W C n:=∃A:Finset G,ThreeAPFree (A:Set G)/\W<=4*wt C n*#A/\#(A-A)<=lS C n*W
lemma RW(hp:Dt P D n C)(p:AC P n (wt C n) W)(U:2*wt C n<=n)(u:G->MC)(hi:uj u)(j:∀x,UN<|u x)(Z:∀S:Finset G,Al<|K u S)(q:∀x y,#(ig (u x) P∩ig (u y) P)=HT P (u<|x-y))(hw:W=#J)(e:∀x∈J,n<=wt C n*HT P (u x))(c:Complex)(ha':∀x:Complex,x≠c->uj (λy=>At (u y) x))(g:∀x:Complex,x≠c->∀T:Finset G,(∀a∈T,At (u a) x∈P)->Wf T):PK G W C n:=by
 let V:=e0 P c;let hw':=wP C n;let H:0<n:=XO;let r(x:Complex)a:=At (u a) x∈P;let he':#V*#J<=2*wt C n*∑x∈V,#(l (r x) J):=by rw[SW V J r,VF,mul_comm #V];refine(XZ<|(w<|zb _ _).t hp.iE.le).t<|lower _ _ ?_;intro t Y;let h:=e t Y;rw[Hq<|j _] at h;have o:l (λx=>r x t) P⊆nI c {x∈V|r x t}:=QG;exact YA U<|h.t<|XZ<|(w o).t<|je _ _
 let⟨x,Q,h⟩:=Pe (XE<|by by_cases h:c∈P;rw[(rfl:V=e0 P c),zF h,hp.iE];omega;simpa[V,Bq h,hp.iE] using H) _ he';have ex:=(Ys.1 Q).1;let⟨A,L,M,free⟩:=(g x ex (l (r x) J) QG).ee;have i (a)(Z:a∈A):=Qk<|L Z;refine⟨A,free,jN,?_⟩;exact let k:=(Fo _ (λ_ d=>(i _ d).2) (ha' x ex).injOn).t hp.iE.le;let b:∀x∈A,n<=wt C n*HT P (u x):=λ_ d=>e _ (i _ d).1;by
  rcases A.eN with h|h;simp[h];let I:=A×ˢ A;let v (z:G×G):=u<|z.1-z.2;have d:#I<=n^3:=by rw[(rfl:I=A×ˢ A),Fa];exact(NB k k).t<|(sq n).ge.t<|NW XO XD
  have Y:=rE hp (F:=K u A)
   (by simp[j]) (YM b) (wP C n) XO;have g:=Gy (vN hp (I:=I) (u:=λz=>u z.1) λ_ _=>j _)
   (vN hp (u:=v) λ_ _=>j _) (h.product h) d (by apply le_trans _ Y;apply w;intro x c;let⟨z,Q,c⟩:=Xj c;exact Xk ⟨_,QF u (QV Q).1,c⟩) (λz Q=>by rw[OY,q,sub_sub_cancel];exact b _ (QV Q).2) (wP C n) XO;have eq:K u (A-A)=K v I:=by ext x;simp[Finset.mem_sub,I,v];grind
  exact(Dj _ hi)▸ag p hp XO U (Z _) (by simp[j]) (eq.s▸Xd.trans d)<|by rw[eq];exact(w<|λx c=>let⟨f,b,c⟩:=Xj c;by obtain⟨z,Q,rfl⟩:=QJ b;exact Xk ⟨_,Q,c⟩).t<|g.tq JR
theorem k(hp:Dt P D n C)(o:2*wt C n<=n):∃W,0<W/\DD P n C (pM C n W)/\(PK Complex W C n\/PK Rn.U W C n):=by let s:=wt C n;let⟨W,d,h⟩:_:=(let o:∃w,AC P n s w:=⟨#(P×ˢ P),YE.t Xd,λ_=>YE.t Xd⟩;let W:=DZ o;let hw:=yi o;⟨W,hw,by by_contra! h;let:W<=W-1:=IZ o<|⟨let G:=hw.e;have:=h.1;XO,λc=>have:=hw.j c;have:=h.2 c;XO⟩;let S:=hw.e;have:=h.1;omega⟩:∃W,AC P n s W/\(W=#(sH P n s)\/∃c:Complex,W=#(Si.ba P c n s)));have:=wP C n;refine⟨W,lt_of_lt_of_le (XH ⟨0,(Mm XO).2<|tV hp.iE C⟩) d.e,ru d hp o,?_⟩;rcases h with h|⟨c,h⟩;left;exact RW hp d o SF (λ_ _ h=>congrArg UP h) uS (λS=>by left;simp[SF]) (Os P) h (λ_ Z=>(Qk Z).2) 0 (λx _ a b e=>YM e)<|λx _ T h=>Ke (z:=x) hp.d<|YM h;right;exact RW hp d o (Si.sP c) (λ_ _ h=>Rn.inj<|congrArg QP h) (Si.lG c) (by intro S;right;exact⟨c,by simp[Si.sP,Mt.tn,At]⟩) (Si.Tt P c) h (λ_ Z=>(Qk Z).2) c (λx g a b e=>Rn.inj<|mul_right_cancel₀ (XW g)<|by rw[<-Si.change,<-Si.change];exact QG)<|λ_ g _=>Si.Y hp.d g
end cq
namespace Aq
section
open cq Sw.Circle
variable{n i C h:Nat}{W:Nat}{M:Nat}
open Dv.Rn
variable{G:Type*}[AddCommGroup G][DecidableEq G]
def EX C n:=pM C n 1*(4*wt C n)^2
lemma Bd{G:Type*}[AddCommGroup G][DecidableEq G](h:Gw G)(C i:Nat):∀ᶠ n in QT,∀W,0<W->PK G W C n->(pM C n W)^i<=n:=by filter_upwards[(let a:=4*i;(let Z:=Ml.wt C;let⟨d,z⟩:=(Ml.Py C<|(Ml.y C Z).pow 6).mul<|(Ml.ct 4).mul Z;let⟨l,J⟩:=h<|2*d;let⟨M,j⟩:=VT.1<|lT.e<|Fy<|a+1;by filter_upwards[z,Fy<|(max l M)^(a+1)]with n g f;intro A w V;by_contra! o;let c:=(NK ZS).1<|f.t o.le;let O:=Nw (le_trans ((XN<|YN o.le).t<|LP #A a)<|(ZT<|j _<|(le_max_right _ _).t c).tq (pow_two _).s) d;rw[<-pow_mul]at O;exact(J A w XO).ng<|V.t<|Zj<|g.t O:∀ᶠ n in QT,∀A:Finset G,ThreeAPFree (A:Set G)->#(A-A)<=lS C n*(4*wt C n)*#A->#A^(a+1)<=n)),((Ml.s C).mul<|((Ml.ct 4).mul<|Ml.wt C).pow 2).ma<|2*i,Fy 1]with n Y o J;rintro W hw⟨A,O,f,j⟩;apply(NK (XD:2≠0)).1;calc _<=_:=Nw (Nw ((pB C n hw).t<|(XZ<|Nw f 2).tq<|by rw[EX];ring:pM C n W<=EX C n*#A^2) i) 2
 _=(EX C n)^(2*i)*#A^(4*i):=by rw[<-pow_mul,mul_pow,<-pow_mul,(XO:2*(i*2)=4*i),xu i 2]
 _<=_:=(NB o<|by rcases zo #A with c|c;rw[c] at f;omega;exact(NW c<|Nc _).t<|Y A O<|j.t<|(XZ f).tq (mul_assoc ..).s).tq (sq _).s
lemma Um C i:∀ᶠ n in QT,∀P D,Dt P D n C->∃W,0<W/\DD P n C W/\W^i<=n:=by filter_upwards[(((Ml.ct 2).mul<|Ml.wt C).p),Bd Vn.gr.1 C i,Bd Vn.gr.2 C i]with n h c d;intro P D hp;let⟨W,hw,o,S⟩:=k hp h;exact⟨_,(by let o:=o {SF 0} ZS (by simpa[wt]using tV hp.iE C);rwa[FJ]at o),o,QG⟩
end
open Sw.Circle
variable{k i C h:Nat}{v:Complex}{Q:Finset Complex}{f:MC}{W:Nat}{F:Finset MC}
lemma oV{v}(h:Ml v)C i k:∀ᶠ n in QT,∀P D,Dt P D n C->∃W,0<W/\DD P n C W/\(v n*W^k)^i<=n:=by filter_upwards[Um C<|k*(i*2),h.ma<|i*2]with n o c;exact λP D p=>let⟨W,w,d,b⟩:=o P D p;⟨W,w,d,(NK (XD:2≠0)).1<|by rw[<-pow_mul,mul_pow,<-pow_mul,sq n];exact NB c b⟩
lemma rH C i:∀ᶠ n in QT,∀P D,Dt P D n C->∃W,W^i<=n/\∀Q,Dt Q D n C->∀R,0<R->R<n->∀F:Finset MC,(∀f∈F,UN f)->(∀f∈F,n<=R*Ht P Q f)->#F^8<=W*R^60:=by filter_upwards[oV ((Ml.ct<|Ns.ch C*Cs.pr C^15).mul<|Ml.e.pow 71) C i 8]with n c;intro P D p;let⟨W,_,d,w⟩:=c P D p;exact⟨_,w,λQ O R S z F u o=>(let a:=d;let b:=o;let e:=z;(by
 rcases F.eN with c|c;simp[c];let⟨z,Y,o,d,k⟩:∃z⊆F,(n0 z)/\#(b0 z<|λf=>ig f P)<=4*mC C n*n/\#F^8<=fe C*(lg n)^47*R^60*#z^8:=(by
  let Z(f)(d:f∈F):2<=Ht P Q f:=by nlinarith[b f d]
  let v:=iS p u;let⟨z,d,o,c,k⟩:=cn v XO c<|Uo v<|fw O p.iE u Z;refine⟨z,d,o,c,NN ?_<|pow_pos (S.t e) 15⟩;exact le_trans (le_trans k<|ZT<|ZU<|ZQ<|Fp O p u b S e)<|le_of_eq<|by rw[fe];ring);exact le_trans (le_trans k<|ZU<|ZQ<|Ak a XO p.iE (λf U=>u f<|Y U) o d)<|le_of_eq<|by rw[fe,ch,mC];ring:_<=ch C*Cs.pr C^15*(lg n)^71*R^60*W^8)).tq JR⟩
end Aq
namespace Pt
open Sw.Circle
variable{i C:Nat}{Q:Finset Complex}{f:MC}{W:Nat}{V:Finset Complex}{F:Finset MC}
theorem CM C:Ml<|cS C:=let h:=(Ml.ct _).mul<|Ml.e.pow 3;((Ml.ct 2).mul<|((Ml.ct 8).mul h).add<|(Ml.ct _).mul Ml.e).mul h
lemma Fb C i:∀ᶠ n in QT,∀P D,Dt P D n C->∃U,U^i<=n/\fh P<=U*n^5:=by let h:=(Ml.ct 64).mul<|CM C;let Z:=h.pow 2;filter_upwards[Aq.rH C<|2*i,(((Ml.ct 2).mul<|Z.pow 60).ma<|2*i),(Z.add<|Ml.ct 1).p,Fy (1:Nat)]with n d o j H;intro P D p;let⟨W,J,O⟩:=d P D p;let z:=l (λf=>n<=k C n^2*HT P f)<|cT P;let c:=(NS ZS #z).t<|O P p _ (pow_pos (NX (XD:0<64)<|s C n) _) j z (λ_ c=>(cm<|ZA c).1)<|λ_ c=>(Qk c).2;refine⟨2*#z,?_,(by let r:=k C n;let z:={f∈(cT P)|n<=r^2*HT P f};let O:0<r:=NX XD<|s C n;let d:=ki p H n Yd O (F:=cT P\z) (λf c=>lt_of_not_ge λh=>Zk c<|ZD (ZV c) h)<|λf c=>let o:=(cm<|ZV c).2;Yw.le.trans<|(NQ _ O).t<|(YW (XD:2≠0)).t<|NQ _ XO;let Y:=∑f∈z,HT P f^5;let g:Y<=#z*n^5:=Ur _ _ λf _=>ZQ<|(w Zh).t p.iE.le;let A:=∑f∈cT P\z,HT P f^5;let x:A+Y=fh P:=HZ YD;exact YY ((NO (by unfold r k at d;exact le_trans (le_of_eq JR) d)<|show 0<32*cS C n from NX XD<|s C n:2*A<=fh P)) g x)⟩;apply(NK (XD:2≠0)).1;rw[<-pow_mul,xu i 2];refine(ZQ<|NU 2 c).t ?_;rw[mul_left_comm,mul_pow,sq n];exact NB J o
lemma nH C i:∀ᶠ n in QT,∀P Q D,Dt P D n C->Dt Q D n C->∃U,U^i<=n/\∀r:Nat,∀F:Finset MC,(∀f∈F,UN f)->(∀f∈F,2<=Ht P Q f)->(∀f∈F,n<=r^2*Ht P Q f)->#F<=U*r^9:=by let h:=((Ml.ct 8).mul<|CM C).ma<|2*i;filter_upwards[Fb C<|2*i,h,Fy (1:Nat)]with n o j O;intro P Q D p G;let⟨U,u,c⟩:=o P D p;let⟨V,v,d⟩:=o Q D G;let K:=Ht P Q;refine⟨8*cS C n*max U V,?_,λr F=>let a:=O;λ(u:∀f∈F,UN f)(k:∀f∈F,2<=K f)(O:∀f∈F,n<=r^2*K f)=>by let o:=lower _ _<|λf H=>Nw (O f H) 4;simp_rw[mul_pow,<-pow_mul]at o;rw[<-T]at o;apply YV<|pow_pos a 5;exact ZX<|le_trans ((XZ o:n*(#F*n^4)<=_))<|ZZ<|(ZU<|(cx p G a u k O).t<|ZU<|NJ (c.t<|ZT<|le_max_left ..)<|d.t<|ZT<|le_max_right ..:r^8*(n*∑f∈F,K f^4)<=_)⟩;apply(NK (XD:2≠0)).1;rw[<-pow_mul,xu i 2,mul_pow,sq n];refine NB j ?_;rcases max_choice U V with h|h;rwa[h];rwa[h]
end Pt
namespace Sg
open Tr (Tp)
variable{P:Finset Complex}{L S:Finset PC}{k n C r:Nat}{i:PC}{τ:Complex->Complex}{f:MC}{D:Finset Real}{d B W:Nat}{σ:Complex->Complex}{H E s t:Nat}
structure Ev(L:Finset PC)(H B W:Nat):Prop where
 pos:0<H
 iE:#L<=H^2
 e:∀k≥H,∀S⊆L,Bn S k->#(br S)<=B*#S*k
 Pe:∀τ,BH τ->∀k≥H,#(a τ L k)*k^2<=W
abbrev Ev.b(h:Ev L H B W)(l:BH τ)w(u:Tw σ)y(K:H<=k)d:=let V:=aH τ L k;(by
 let p:=h.Pe _ l k K;let q:V⊆L:=c.t X;exact(mX w u y q (λf o=>mU w (Qk o).1) (λi g=>(Qk g).2) (λf o=>(Qk o).2.2) d).t<|NZ ((NJ (XZ ((XZ<|NZ (h.iE.t<|Nw K 2) _).t<|(le_of_eq JR).t<|XZ p:#(a τ L k)*(#L+(2*k)^2)<=5*W))<|XZ<|show#(br V)<=4*B*W by exact(h.e _ XO V q<|Z c).t<|(Zj<|XZ<|(fc<|λ_ g=>Xk (Qk g).2).t<|UL.trans<|Ur _ _<|λ_ h=>(ZB h).2).t<|(le_of_eq JR).t<|XZ p).tq JR) _:_<=(5*d+8*d^2*B)*W+2*#(br L))
theorem u(K:0<k):#(RW L<|Y L (2*k)\Y L H)<=#(RW L<|Y L k\Y L H)+#(RW L<|aH id L k)+#(RW L<|aH conj L k):=by refine le_trans (w ?_)<|YG.t<|NZ YG _;intro z Z;let Z:=Qk Z;rcases ZF.1<|lY K<|ZV Z.2with h|h;rcases ZF.1 h with h|h;exact Vf _<|Vf _<|QH QG;exact Vf _<|FR _<|QH QG;exact FR _<|QH QG
theorem Ev.V(h:Ev L H B W)s d:d*#(RW L<|Y L (2^s*H)\Y L H)<=2*s*((5*d+8*d^2*B)*W+2*#(br L)):=by induction s with
 |zero=>simp[RW]|succ s e=>let K:H<=2^s*H:=NI _ ZS;rw[pow_succ',mul_assoc 2];refine(NU d<|u<|h.pos.te K).t ?_;rw[mul_add,mul_add];exact(NJ (NJ e<|h.b (Or.inl rfl) ti tw ZS K d)<|h.b (Or.inr rfl) tw ti ZS K d).tq JR
lemma split L S:#(br L)<=#(br S)+2*#(RW L<|L\S):=let R:=RW L<|L\S;(w (by intro z Z;let⟨e,p,_,h⟩:=Mb Z;let o:=(XJ (Qk Z).1).2.2;by_cases g:z.1∈S;by_cases l:z.2∈S;exact Vf _<|QH QA;let j:z.swap∈br L:=QH ⟨QG,(norm_sub_rev ..).t<|h.t<|norm_sub_rev ..⟩;exact FR _<|FR _<|QK ⟨_,QH QA,rfl⟩;exact FR _<|Vf _<|QH QG:br L⊆br S∪(R∪K XP R))).t<|QG
lemma Ev.oa(h:Ev L H B W)(q:0<s)(p:#L<=2^s*H):#(br L)<=2*B*#L*H+(40*s+1024*s^2*B)*W:=by let e:=h.V s<|16*s;rw[(Subset.antisymm X<|λ_ g=>ZD g<|λ_ _ _ _ _=>YE.t p)]at e;apply YU XO;linarith[e,NU (16*s)<|(split L _).t<|NZ ((h.e H le_rfl _ X<|Z Subset.rfl).t<|Zj<|XZ<|w X) _]
section
open Pt
abbrev m(y:L⊆P×ˢ P)(K:Tw τ)V:=show#(Sl.Ht τ L f)<=Cr.Ht P (i0 τ P) f from Fo _ (λi g=>let⟨x,q⟩:=Qk g;jF.2 ⟨QF _ (QV<|y x).1,QG⟩) λi g j w e=>Ix (inj V e)<|K.inj<|(Qk g).2.s.t<|e.t (Qk w).2
theorem BB(g:Dt P D n C)(q:Tw τ)(w:0<n)(e:fh P<=W*n^5)(o:fh (i0 τ P)<=W*n^5)(l:L⊆P×ˢ P)(V:2<=H)(K:H<=k)(Z:n<=r^2*H):#(a τ L k)*k^2<=(8*cS C n*W*r*n^4)/H^2:=by let G:=a τ L k;let x(f)(h:f∈G):=mU q<|ZA h;let p(f)(h:f∈G):k<=Cr.Ht P (i0 τ P) f:=(ZB h).1.le.trans<|m l q QG;rw[JN bP];apply YU w;exact ZW<|le_trans (le_trans (ZY (ZU<|ZU<|ZQ K)<|ZU<|lower _ _ λf h=>Nw (p f h) 4)<|(Pt.cx g (g.wS q) w x QG<|λf h=>Z.t<|ZU<|K.t<|p f h))<|ZU<|NJ e o
end
def U n:=2*8134944*lg n
open Pt
def dC n:=2*lg n
def lR C n:=(40*dC n+1024*dC n^2*U n)*(8*cS C n)
theorem Wi(l:Dt P D n C)(p:RB P H)(o:Th P H)(V:L⊆P×ˢ P)(hm:3<=H)(N:#L<=H^2)(R:0<n)(K:n<=r^2*H)(ht:2304*r^8<=n)(O:fh P<=W*n^5)(w:fh (i0 conj P)<=W*n^5):#(br L)<=2*U n*#L*H+(lR C n*W+48)*r^5*n^2:=by
 let S:=L\MP P H;let X:S⊆L:=Yd;let a:=S;let b:=p;let c:a⊆Tr.br P H:=λ_ h=>XA QG;let d:=(fc X).t N;let f:=K;have T:#(br a)<=2*U n*#a*H+lR C n*W*r^5*n^2:=(by
  let q:=Tr.bb c;let Z:Ev a H (U n)<|8*cS C n*W*r^5*n^2:=⟨XO,d,λk K S p=>let B:=S;let E:=l;let F:=o;let G:=p.t c;let I:=(fc p).t d;λl=>by let y:=Tr.bb G;let Q:=λS v q=>F S v<|K.tl q;let Z:=Tr.Lo (λw d=>(b w d).t K) (λi g=>let⟨g,e⟩:=Xr<|G g;XA ⟨g,λq=>e<|let⟨w,f,b,F,h,l⟩:=Qk q;QH QG⟩) (let a:=l;λF b=>by rcases b with⟨l,e⟩|⟨e,l⟩;exact(fc λi g=>let⟨g,E⟩:=Qk g;QH ⟨g,by rw[<-E];simp[At,l]⟩).t<|a id (Or.inl rfl) (F.a,F.c) e;exact(fc λi g=>let⟨g,E⟩:=Qk g;QH ⟨g,by rw[<-E];simp[At,e]⟩).t<|a conj (Or.inr rfl) (conj F.b,conj F.c)<|by simp[UN,l]);let u:br B⊆mc id B n:=λz M=>hR ti M<|(Fo QP (λ_ h=>(QV<|y (Qk h).1).1) λi g j J e=>Ix e<|let q:=(Qk g).2;by rw[e] at q;exact q.s.t (Qk J).2).t E.iE.le;exact(fc u).t<|(Tr.LA.lH ti (λ_ c _=>(E.d.pI c _).t XD) Q y Z XO le_rfl<|I.t<|ZQ XO).tq<|by unfold U lg;ring,λτ V k K=>(BB l (by rcases V with rfl|rfl;exact ti;exact tw) R O (by rcases V with rfl|rfl;simpa[UB] using O;exact w) q XO K f).t<|Nat.div_le_of_le_mul<|ZZ<|(ZU<|Nw f 2:8*cS C n*W*r*n^2*n^2<=_)⟩;let J:#a<=2^(dC n)*H:=by let m:=fc q;rw[Fa,l.iE,<-sq] at m;rw[dC,mul_comm 2<|lg n,pow_mul];exact m.t<|(Nw (NV (XD:1<2) n).le 2).t<|NQ _ XO
  exact(Z.oa (by unfold dC;have:=lP n;omega) J).tq<|by unfold lR;ring);let q:RW L (L \ S)⊆({t∈((MP P H)×ˢ (P×ˢ P))|eL t.1 t.2}):=λz Z=>let q:=Qk Z;let⟨m,hj,_,J⟩:=Mb q.1;QH ⟨QG,J⟩;have x:=(fc q).t<|((Fo (λt:Tp=>(t.1,t.2.1)) (λt w=>let⟨A,V⟩:=QV (Qk w).1;QG) λ⟨i,x,y⟩ H ⟨j,u,v⟩ c h=>let⟨rfl,rfl⟩:i=j/\x=u:=Prod.mk.inj h;let⟨M,(e:‖i.1-x‖=‖i.2-y‖)⟩:=Qk H;let⟨o,(d:‖i.1-x‖=‖i.2-v‖)⟩:=Qk c;by rw[(l.d i.2 (QV<|YD (QV M).1).2 y QG v QG<|by rw[norm_sub_rev,norm_sub_rev v,<-e,d])]).t (Fa (s:=(MP P H)) (t:=P)).le);let a:=o;let b:0<#P:=(by rwa[l.iE]);let c:2304*(r^2)^4<=#P:=(by rw[l.iE,<-pow_mul];exact ht);let d:#P<=(r^2)*H:=(by rwa[l.iE]);have y:#(MP P H)<=24*(r^2)^2*#P:=(by
  let S:=MP P H;have w:∀x∈S,∃f:Mp,∃o:PC,f.mX/\H<#(f.g P o)/\f x.1=x.2:=λx h=>(Qk h).2;choose! f o p using w;have q:=MX a b c d λg q=>by obtain⟨x,h,rfl⟩:=QJ q;exact⟨o x,(p x h).1,(p x h).2.1⟩
  let Q:=λy:Mp×Complex=>(y.2,y.1 y.2);have sub:S⊆i0 Q (i0 f S×ˢ P):=λx h=>QK ⟨(f x,x.1),Xa ⟨QF f h,(QV (Qk h).1).1⟩,Ix rfl (p x h).2.2⟩;refine(fc sub).t<|Xd.trans ?_;rw[Fa];exact Zj q);rw[l.iE] at x y;let hl':0<r:=Nf λe=>by simp[e] at K;omega
 let Y:#(RW L<|L \ S)<=24*r^5*n^2:=x.t<|(Zj y).t<|(le_of_eq (JR:24*(r^2)^2*n*n=24*r^4*n^2)).t (by gcongr;decide);linarith only[split L S,T,nA H<|NU (2*U n)<|fc X,Y]
def p P n E:=∀H r,RB P H->Th P H->3<=H->n<=r^2*H->2304*r^8<=n->∀L⊆P×ˢ P,#L<=H^2->#(br L)<=2*U n*#L*H+E*r^5*n^2
lemma z C i:∀ᶠ n in QT,∀P D,Dt P D n C->∃E,E^i<=n/\p P n E:=let h:=((let h:=(Ml.ct 2).mul Ml.e;(((Ml.ct 40).mul h).add<|((Ml.ct 1024).mul<|h.pow 2).mul<|(Ml.ct<|2*8134944).mul Ml.e).mul<|(Ml.ct 8).mul<|CM C).add<|Ml.ct 48).ma<|2*i;by filter_upwards[Fb C<|2*i,h,Fy (1:Nat)]with n q j w;exact λP D g=>let⟨U,x,e⟩:=q P D g;let⟨V,J,o⟩:=q _ D<|g.wS tw;let W:=max (max U V) 1;⟨lR C n*W+48,(NK (XD:2≠0)).1<|by rw[<-pow_mul,xu i 2];exact(ZQ<|by rw[add_mul];exact Nj (NQ _ (le_max_right ..:1<=W)) _).t<|(mul_pow ..).le.trans<|(NB j<|by rcases max_choice (max U V) 1 with h|h;unfold W;rw[h];rcases max_choice U V with h|h;rwa[h];rwa[h];simpa[W,h]using w).tq (sq n).s,λH r Q y m l K L Z u=>Wi g Q y Z m u w l K (e.t<|Zj<|(le_max_left U V).t<|le_max_left ..)<|o.t<|Zj<|(le_max_right U V).t<|le_max_left ..⟩
end Sg
end Cr
namespace Ru
end Ru
namespace Lb
variable{X Y:Finset Complex}{E:Finset PC}{i:PC}
abbrev Tp:=PC×PC
def M(t:Tp):Tp:=((t.1.1,t.2.1),(t.1.2,t.2.2))
lemma s:Function.Involutive M:=λ_=>rfl
def m(X:Finset Complex)(t:Tp):=t.1∈X×ˢ X/\t.2∈X×ˢ X/\t.1.1≠t.2.1/\eL t.1 t.2
section
variable{α J:Type*}
def sM[DecidableEq J](S:Finset α)(F:α->J):={z∈(S×ˢ S)|F z.1=F z.2}
lemma cL[DecidableEq J]S(F:α->J):#S^2<=#(K F S)*#(sM S F):=by
 let L:=K F S;let G:=λi=>l (λx=>F x=i) S;let z:=L.sigma<|λi=>G i×ˢ G i;let c:#z<=#(sM S F):=by refine Fo (λt:(_:J)×α×α=>t.2) (λ⟨i,x,y⟩T=>let Z:=QV (Zt.1 T).2;let⟨a,h⟩:=Qk Z.1;let⟨b,H⟩:=Qk Z.2;QH QG) ?_;rintro⟨i,t⟩T⟨j,u⟩g(e:t=u);aesop
 exact(Vq F S)▸(by grind[sq_sum_le_card_mul_sum_sq]:_<=#L*∑i∈L,#(G i)^2).t (XZ<|le_trans (by simp only[z,xi,Fa,sq,le_refl]) c)
def rp[DecidableEq α]E(φ:PC->α):=K M<|sM E φ
theorem Ho[DecidableEq α]E(φ:PC->α):#E^2<=#(K φ E)*#(rp E φ):=by rw[rp,Dj _ s.injective];exact cL E φ
end
variable{α J:Type*}[DecidableEq α][DecidableEq J]{a:Complex->α}{b:Complex->J}{P:Finset Complex}
def rF(a:Complex->α)(b:Complex->J)i:=((a i.1,b i.2),Sq i)
lemma n(e:E⊆(d0 P))(s:E⊆X×ˢ Y){t}(g:t∈rp E (rF a b)):m P t/\t.1∈sM X a/\t.2∈sM Y b:=by obtain⟨⟨i,j⟩,p,rfl⟩:=QJ g;let⟨h,(q:rF a b i=rF a b j)⟩:=Qk p;let⟨l,f⟩:=QV h;let⟨x,y⟩:=QV<|s l;let⟨H,c⟩:=QV<|s f;simp[rF,Prod.mk.injEq]at q;exact⟨(let d:=e l;let k:=e f;let⟨d,x,b⟩:=XJ d;⟨Xa<|ZJ d (XJ k).1,Xa<|ZJ x (XJ k).2.1,b,q.2⟩),QH QA,QH QA⟩
end Lb
namespace gn
variable{X:Finset Complex}{n M:Nat}
def Cp{α a:Type*}[DecidableEq a]X(v:α->a)M h:=∀z,M*#(l (λx=>v x=z) X)<=h
variable{α j:Type*}[DecidableEq j]{A:Finset α}{v:α->j}
abbrev Cp.iE(h:Cp A v M n):=by simpa only[Yi<|λ_ x=>QF v x]using(let Y:=K v A;(let H:=ft (s:=Y) λz _=>h z;by rwa[<-T,fF _ _ v,Fq,smul_eq_mul]at H:M*#(l (λx=>v x∈Y) A)<=#Y*n))
end gn
namespace Sm
open WithZero
variable{E F:Type}[Field E][Field F]{X V:Finset Complex}{n:Nat}{α:Type*}[DecidableEq α]{a:Complex->α}{x:Complex}{w:α}{j:Nat}
def WG V(a:Complex->α)w:=#(l (λx=>a x=w) V)
def ix n V(a:Complex->α)x:=lg<|n/WG V a (a x)
def bZ n V(a:Complex->α)j:=l (λx=>ix n V a x=j) V
theorem Y(h:x∈V):0<WG V a (a x):=XH ⟨x,QG⟩
theorem c n V(a:Complex->α)x:ix n V a x<=lg n:=XN<|YN<|Jk ..
abbrev f(v:#V<=n)(h:x∈bZ n V a j):=(by let e:=Qk h;rw[<-e.2,ix,lg,pow_succ',mul_assoc];exact XZ<|(JN<|Y e.1).1<|Zp _ (jv (YE.t v)<|Y e.1).ne':2^j*_<=2*n)
theorem i(v:#V<=n)(b:X⊆bZ n V a j):gn.Cp X a (2^j)<|2*n:=by intro w;rcases(l (λx=>a x=w) X).eN with h|⟨x,h⟩;simp[h];let⟨c,rfl⟩:=Qk h;exact(XZ<|fc<|UF _<|b.t YD).t<|f v<|b c
abbrev M(h:0<n)(v:#V<=n)b:=show#(K a X)<=2^j by apply YV h;exact(((let e(v)(c:v∈(image a X)):n<=2^j*WG V a v:=by obtain⟨x,f,rfl⟩:=QJ<|(ja a b) c;exact let h:x∈bZ n V a j:=f;by exact(ZB h)▸((Qv<|Y<|ZA h).1<|NV (XD:1<2) _).le
 let h:=ft e;by unfold WG at h;rwa[Fq,smul_eq_mul,<-T,fF]at h:#(image a X)*n<=2^j*#(l _ V)))).t<|XZ QG
end Sm
namespace Cr.Wr
open Wt hiding PC
variable{I l:Type*}{P X Y:Finset Complex}{D:Finset Real}{F L:Finset PC}{n C T q p d H M E j m t:Nat}{u v:Complex}{i:PC}
def fq(d:Nat)D s:=#{y∈D|⌊(d:Real)*y⌋₊=s}
def HI X d T n:=#(ld (X×ˢ X)<|lE d)*d<=T^12*n^4
def tz d T n D(i:PC):=d*fq d D (lE d i)<=T^50*n
abbrev wD(g:#D<=T*n)(A:0<n)(y:HI X d T n)S(f:∀i∈F,¬tz d T n D i):=let Q:=ld (X×ˢ X)<|lE d;show T^37*#F^2<=n^4 by
 by_cases G:T=0;simp[G];let B:=by
  let x(s)(z:s∈K (lE d) F):T^50*n<=d*fq d D s:=by apply ZK z;intro i r;exact le_of_not_ge<|f _ r
  let h:=lower _ _ x;unfold fq at h;rw[<-VF,fF]at h;exact h.t<|XZ YE
 apply YU (bP:0<T^12);calc _=T^49*#F^2:=JR
  _<=d*#Q:=le_trans (XZ<|(Lb.cL F<|lE d).t<|XZ<|w<|UF _<|fb S S)<|by rw[<-mul_assoc];exact Zj<|by apply YV (bP:0<T*n);exact jN
  _<=_:=by rwa[mul_comm]
abbrev HV o B(J:2<=T)S(s:Y⊆X)(W:n<=T^5*#Y)(y:2<=#Y):=by
 let Z:=tz d T n D;let w:=f0 Z Y.offDiag;let A:={i∈Y.offDiag|¬Z i};let x:T^12*#A<=n^2:=(NK (XD:2≠0)).1<|by rw[mul_pow,<-pow_mul,<-pow_mul];exact(Zj<|NW bP XO).t<|wD o B S (λz f=>let O:=XJ<|ZA f;ZL (s O.1)<|s O.2.1)<|λ_ f=>(Qk f).2
 let g:=(Nw W 2).t<|(mul_pow ..).le.trans<|XZ (by rw[sq,QD];have:=nA #Y y;omega:_<=2*#(d0 Y));rw[<-(cA _:#w+#A=#(d0 Y)),<-pow_mul,show 5*2=10 from rfl]at g;change n^2<=T^12*#w;exact YY x g<|nA (#w+#A) ((Zj<|Nw J 2).tq JR:4*T^10<=T^12)
theorem sR{V}(h:∀i∈V,∀j∈V,i<=j+M):#V<=M+1:=by rcases V.eN with f|f;simp[f];let a:=V.min' f;exact(w (λi k=>QI.2 ⟨ks _ _ k,h i k a<|gF ..⟩:V⊆Icc a (a+M))).t<|by rw[YI];omega
abbrev Ff{x y:Real}(g:0<=x)(h:x-y<=M):=let o:=Nz y;let k:=QN g;GV<|by exact_mod_cast(XL:(⌊x⌋₊:Real)<⌊y⌋₊+M+1)
abbrev span o g(V:v∈X)(k:square d u=square d v):=(by let a:=Prod.mk.inj k;let h:=fo (eO o d _ g).1 (eO o d _ V).1 a.1;let f:=fo (nO o d _ g).1 (nO o d _ V).1 a.2;simp[eS,nr,<-mul_sub,add_sub_add_left_eq_sub,abs_mul,abs_of_nonneg _]at h f;exact QG:(d:Real)*|u.re-v.re|<=1/\(d:Real)*|u.im-v.im|<=1)
abbrev cQ k g(V:v∈X)(f:square d u=square d v):=show(d:Real)*‖u-v‖<=2 from let h:=span k g V f;(mul_le_mul_of_nonneg_left (Jx _) bP).t<|by rw[Nx,Kx,mul_add];exact YA h.1 h.2
def TK d(i:PC):=(square d i.1,square d i.2)
lemma ch[DecidableEq l]{A}{B}(f:I->l)(s:∀i∈A,f i∈B)(h:∀j∈B,d*#{i∈A|f i=j}<=M):d*#A<=#B*M:=let g:=Ur _ _ h;by rwa[<-VF,fF,Yi s]at g
def lL Y d:=Lb.sM Y<|square d
def Fw d q T n s:=d^2*s<=2*T^300*n\/d*q*s<=2*n
def bA(X:Finset Complex)d q T n:={x∈X|¬Fw d q T n (Sm.WG X (square d)<|square d x)}
lemma lr(s:5<=T)(o:lg n<=T)(f:n<=T^3*#(bA X d q T n)):∃j,∃Y⊆bA X d q T n,Y⊆Sm.bZ n X (square d) j/\n<=T^5*#Y:=by let U:=bA X d q T n;let a:=Sm.ix n X<|square d;let Y(j):={x∈U|a x=j};let⟨j,J,h⟩:=Qx _ (λj=>#(Y j)) (ZS:(n0<|fC<|lg n+1));exact⟨j,Y j,YD,λx k=>ZD (ZA (Qk k).1)<|(Qk k).2,f.t<|(XZ (le_trans (cB a (λx _=>XQ<|ZN<|Sm.c ..) h)<|by rw[Yc];exact Zj jN:#U<=T^2*#(Y j))).tq JR⟩
theorem lJ(x:#X<=n)(y:Y⊆Sm.bZ n X (square d) j)(S:Y⊆bA X d q T n)(s:(n0 Y)):(2^j)*T^300<=d^2/\2^j<=d*q:=by let⟨z,k⟩:=s;have g:=Sm.f x<|y k;have f:=ZB<|S k;generalize Sm.WG X (square d) _=m at g f;rw[Fw]at f;push Not at f;constructor;by_contra! h;linarith[(NU (T^300) g),nA m h.le,f.1];by_contra! h;exact f.2.ng<|(nA m h.le).t g
theorem hR(h:#X<=n)(f:Y⊆Sm.bZ n X (square d) j):2^j*#(lL Y d)<=2*n^2:=le_trans (ch QP (λz g=>(QV (Qk g).1).1) λu _=>(XZ<|Fo UP (by intro z g;let⟨k,rfl⟩:=Qk g;grind[Qk k]) λx h y f e=>by grind[Ix]).t<|(Sm.i h f) (square d u))<|(nA (2*n)<|(w<|f.t YD).t h).tq JR
lemma eG(A:Dt P D n C)(x:X⊆P)(O:dk X)(J:5<=T)(o:C<=T)(g:HI X d T n)(K:T^5<n)(y:Y⊆X)(B:#(i0 (square d) Y)<=M)(z:n<=T^5*#Y):d*n^3<=T^75*M^2*#(br<|lL Y d):=by let k:0<n:=XO;let Z:=f0 (tz d T n D) Y.offDiag;let N:∀i∈Z,Sq i∈D:=λi r=>let a:=XJ<|ZA r;A.cQ _ (x<|y a.1) _<|x<|y a.2.1;apply YU k;calc _<=_:=ZX<|NU d<|Nw (HV (A.ma.t<|ZT o) k XO g y z jN) 2
 _=T^24*(d*#Z^2):=JR
 _<=_:=XZ<|(show d*#Z^2<=M^2*(5*(T^50*n))*#(br<|lL Y d)by let h:Z⊆Y×ˢ Y:=QG;refine(XZ<|Lb.Ho Z<|Lb.rF (square d)<|square d).t ?_;rw[<-mul_assoc];refine NB ((let F:=Z;let c:=h;let m:∀i∈F,tz d T n D i:=λi r=>(Qk r).2;let p:=B;by
  refine le_trans (ch QP ?_ ?_)<|Zj (by rw[Fa,<-sq];exact ZQ p);intro z h;apply ZK h;intro i o;let⟨a,b⟩:=QV<|c o;exact Xa ⟨QF _ a,QF _ b⟩;intro t _;let Z:={i∈F|TK d i=t};let f:Z⊆F:=YD;let k (i)(o:i∈Z):TK d i=t:=(Qk o).2;refine le_trans (XZ<|Fo UP ?_ ?_)<|(by
   refine le_trans (ch (B:=i0 (lE d) Z) (λy:Real=>⌊(d:Real)*y⌋₊) ?_ ?_)<|Zj<|(let q:=f.t<|h.t<|fb y y;let R:∀i∈Z,∀N∈Z,TK d i=TK d N:=λ_ a _ b=>(k _ a).t (k _ b).s;by refine sR ?_;intro x g y k;apply ZK g;intro i o;apply ZK k;intro j h;exact(by let⟨a,b⟩:=Prod.mk.inj<|R _ o _ h;let m:=QV<|q o;let q:=QV<|q h;apply Ff<|mul_nonneg (NH _)<|norm_nonneg _;rw[LK];push_cast;linarith only[mul_le_mul_of_nonneg_left (show ‖i.1-i.2‖-‖j.1-j.2‖<=‖i.1-j.1‖+‖i.2-j.2‖ by refine((le_abs_self _).t<|abs_norm_sub_norm_le ..).t ?_;exact(show i.1-i.2-(j.1-j.2)=(i.1-j.1)-(i.2-j.2) by abel)▸norm_sub_le ..)<|NH d,cQ O m.1 q.1 a,cQ O m.2 q.2 b]));intro y k;apply ZK k;intro i o;exact QF (lE d) o;intro j p;apply ZK p;intro i o;exact(XZ<|w QG).t<|(λ_ o=>m _<|f o) i o:d*#(i0 Sq Z)<=_);intro z h;obtain⟨i,o,rfl⟩:=QJ<|ZA h;exact QF Sq<|ZD o<|(Qk h).2;exact λx N y c e=>QG))<|w ?_;exact λz g=>let⟨⟨_,_,f,o⟩,Z,J⟩:=Lb.n YD h g;QH QA)
 _=5*(n*T^74*M^2*#(br<|lL Y d)):=JR
 _<=_:=(Zj J).tq JR
def Rd(p T:Nat):=p*T^51
theorem GH(Z:5<=T)(y:M*T^300<=d^2)(o:M<=d*q)(J:0<M)(s:0<d)(r:q<=p^2)(z:q*T^100<=n)(x:M*m<=2*n^2):∃H,n<=(Rd p T)^2*H/\m<=H^2/\H*M*T^100<=n*d:=by
 let u:=M*T^100;let H:=n*d/u;let f:0<u:=by positivity
 let k:1<=H:=jv ((Zj o).t<|(le_of_eq JR).t<|nA d z) f;let h:n*d<=2*H*M*T^100:=calc _<=u*(H+1):=(qv _ f).le
  _<=u*(2*H):=XZ XO
  _=_:=by ring
 refine⟨H,?_,?_,by rw[mul_assoc];exact Nat.div_mul_le_self ..⟩;apply YV s;refine h.t ?_;let A:2<=T^2:=jN;calc _<=T^2*H*(d*p^2)*T^100:=by gcongr;exact o.t<|XZ r
   _=_:=by rw[Rd];ring
 apply YU (bP:0<M^2*T^300);let g:8*T^200<=T^300:=(Zj<|(jN:8<=T^2).t<|NW XO (XD:2<=100)).tq JR;calc _<=2*(n*d)^2:=ZZ<|NB y x
  _<=_:=XZ<|Nw h 2
  _=M^2*(8*T^200)*H^2:=JR
  _<=_:=XG
lemma cS(x:5<=T)(o:M<=d*q)(s:d<=q^2)(f:q<=p^2)(V:T^331*E*p^13<=n)(k:M*m<=2*n^2)(g:H*M*T^100<=n*d)(S:Sg.U n<=T^4):T*(T^75*M^2*(2*Sg.U n*m*H+E*(Rd p T)^5*n^2))<=d*n^3+d*n^3:=by rw[mul_add,mul_add];apply NJ;apply YU (XD:0<2);exact le_trans XG<|(ZZ<|(NB k<|(ZU<|by let h:=NW (XO:0<T) (XD:1<=20);rw[pow_one]at h;exact(ZT (XO:4<=T^20)).tq JR).t g:(M*m)*(H*M*(4*T^80))<=_):2*(T*(T^75*M^2*(2*T^4*m*H)))<=_);let y:M^2<=d*p^8:=ZW<|le_trans (ZY (ZQ o)<|(XG:d*(d*q^2)<=d*(q^2*q^2)))<|(XG:_<=d*((p^2)^2*(p^2)^2));calc _<=T*(T^75*(d*p^8)*(E*(Rd p T)^5*n^2)):=XG
 _=d*n^2*(T^331*E*p^13):=by rw[Rd];ring
 _<=_:=(XZ V).tq JR
structure SU(P:Finset Complex)(D:Finset Real)(n C p q T E:Nat):Prop where
 b:Dt P D n C
 bg:1024<=T
 e:lg n<=T
 dist:C<=T
 base:T^5<n
 square:q<=p^2
 Sq:q*T^100<=n
 eJ:T^331*E*p^13<=n
 pr:Sg.U n<=T^4
 z:∀H,n<=(Rd p T)^2*H->∀L⊆P×ˢ P,#L<=H^2->#(br L)<=2*Sg.U n*#L*H+E*(Rd p T)^5*n^2
theorem SU.fw(h:SU P D n C p q T E)(A:0<d)(U:d<=q^2)(S:X⊆P)(Q:dk X)(z:HI X d T n):T^3*#(bA X d q T n)<n:=by by_contra! V;let Z:=h.bg;let W:=h.base;let⟨j,Y,J,r,G⟩:=lr XO h.e V;let f:=(w S).tq h.b.iE;let B:=lJ f r J<|XE<|QG;let O:=hR f r;let⟨H,g,k,o⟩:=GH XO B.1 B.2 bP A h.square h.Sq O;let y:=J.t YD;let R:=(NU T<|(eG h.b S Q XO h.dist z XO y (Sm.M XO f r) G).t<|XZ<|h.z _ g _ (YD.t<|fb (y.t S)<|y.t S) k).t<|cS XO B.2 U h.square h.eJ O o h.pr;exact(qf (XO:2<T) (NX A<|pow_pos XO _:0<d*n^3)).ng<|by rwa[two_mul]
def Bn X d q T n:=∀c,Fw d q T n<|Sm.WG X (square d) c
abbrev Km X d q T n:=(by intro c;let Y:=X\bA X d q T n;rcases{x∈Y|square d x=c}.eN with h|⟨x,g⟩;change Fw d q T n<|Sm.WG Y ..;simp[Sm.WG,h,Fw];let⟨m,rfl⟩:=Qk g;exact let f:=w<|UF _ Yd;(Uy λe=>Zk m<|ZD (ZV m) e).imp (λg=>(XZ f).t g)<|λg=>(XZ f).t g:Bn _ d q T n)
variable{k:Nat}{z:Nat×Nat}
open Sm (WG)
lemma Pn A(h:∀i∈A,∀j∈A,k*i<=k*j+d+k):k*#A<=d+2*k:=by rcases A.eN with f|g;simp[f];let a:=A.min' g;let b:=A.max' g;let f:A⊆Icc a b:=λi o=>QI.2 ⟨ks _ _ o,le_max' _ _ o⟩;let B:a<=b:=QG;let G:=h b (max'_mem ..) a<|gF ..;let y:=NU k (by let x:=w f;rw[YI]at x;omega:#A+a<=b+1);rw[mul_add,mul_add,mul_one]at y;omega
theorem sX(r:∀i∈Y,i∈X/\square k i=z)(u:Complex->Real)(B:∀i∈X,0<=1+u i)(g:∀i∈Y,∀j∈Y,(k:Real)*|u i-u j|<=1):k*#(K (λi=>⌊(d:Real)*(1+u i)⌋₊) Y)<=d+2*k:=by refine Pn _ λa h b o=>?_;apply ZK h;intro i f;apply ZK o;intro j J;let Z:=(d:Real)*(1+u j);exact Qh (by linarith[mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self<|u i-u j) bP).t<|g i f j J)<|NH d,mul_le_mul_of_nonneg_left (QN<|mul_nonneg (NH d)<|B _ (r _ f).1)<|NH k,mul_le_mul_of_nonneg_left (Nz Z).le<|NH k]:(k:Real)*⌊(d:Real)*(1+u i)⌋₊<=(k:Real)*⌊Z⌋₊+d+k)
abbrev Tf x(g:Wt.Cp X (square d) M)z:=let Z:=square k;show k^2*WG X Z z<=(d+2*k)^2*M by let Y:={i∈X|Z i=z};let h(i)(r:i∈Y):i∈X/\Z i=z:=Qk r;exact(XZ<|cB (square d) (λ_ r=>QF _ r)<|λ_ _=>(w<|UF _<|YD).t<|g _).t<|by rw[<-mul_assoc];exact Zj<|let a:=h;let h(i)(o:i∈Y)(j)(J:j∈Y):=span x (a _ o).1 (a _ J).1<|(a _ o).2.t (a _ J).2.s;(XZ<|w<|λG c=>ZK c λi o=>Xa ⟨QF (λj=>⌊eS d j⌋₊) o,QF (λj=>⌊nr d j⌋₊) o⟩).t<|by rw[Fa,sq,sq,mul_mul_mul_comm];exact NB (sX a Complex.re (λi m=>Yk<|(Xm<|(Hx i).t<|x _ m).1) QA)<|sX a Complex.im (λi m=>Yk<|(Xm<|(Ox i).t<|x _ m).1) QA
abbrev Mx X d:=let Z:=square d;(by let⟨z,_,f⟩:=Qx (nI (0,0)<|K Z X) (WG X Z) ZS;refine⟨z,λc=>?_⟩;rcases{i∈X|Z i=c}.eN with h|⟨i,hi⟩;simp[h];let⟨m,rfl⟩:=Qk hi;exact f _ QG:∃z,Wt.Cp X Z _)
end Cr.Wr
namespace Cr.Fl
open scoped Real
open Wt
variable{ι κ:Type*}{S:Finset ι}{f:κ->Complex}{x y:Real}{L M q d i j:Nat}{P:Finset Complex}{u:κ->Real}{s:Real}{I N:Complex}
def hH(s:Real)(p:Complex):=1+p.im+s*(1+p.re)
def Lv s d p:=nr d p+s*eS d p
lemma lh s d p:Lv s d p=d*hH s p:=by rw[Lv,hH,nr,eS];ring
abbrev lV p(o:0<=s)(h:s<=1):=(by intro i H;let c:=eO p d _ H;let⟨e,T⟩:=nO p d _ H;rw[Lv];push_cast;exact⟨XB,Yk<|mul_le_of_le_one_left c.1 h⟩:IB P (2*d)<|Lv s d)
lemma sF(Y:0<=y)(h:⌊x⌋₊=⌊y⌋₊):x<=y+1:=by grind[Nz x,QN Y]
abbrev BR(H:dk P)h D(c:I∈P)Y(p:⌊Lv s d I⌋₊=⌊Lv s d N⌋₊)(e:⌊eS d I⌋₊=⌊eS d N⌋₊):=let l:=sF (lV H h D _ Y).1 p;let T:=QN (nO H d _ c).1;let Z:=nr d N;let J:=Nz Z;by unfold Lv at l;exact Qh (by linarith[mul_le_mul_of_nonneg_left (sF ((eO H d _ c).1) e.s) h]:(⌊nr d I⌋₊:Real)<=⌊Z⌋₊+3)
abbrev cJ H J(O:s<=1)(C:0<d)(Z:Cp P (square d) M):=(by
  intro j;let L:={z∈P|⌊Lv s d z⌋₊=j};let f(z):=(⌊eS d z⌋₊,⌊nr d z⌋₊% 4);let o:#L<=#((fC<|2*d+1)×ˢ fC 4)*M:=by
    apply cB f
    · intro z A;let G:=(eO H d|>.d z (ZA A)).2;let B:=by dsimp at G;exact Qh G
      grind[Nat.mod_lt]
    intro a _;rcases{z∈L|f z=a}.eN with h|⟨x,g⟩;simp[h];exact le_trans (w λy r=>let⟨m,e⟩:=Qk g;let⟨Y,l⟩:=Qk (Qk r).1;let c:=e.t (Qk r).2.s;by simp[f,Prod.mk.injEq]at c;let T:=BR H J O (Qk m).1 Y QG c.1;let V:=BR H J O Y (Qk m).1 QG c.1.s;exact ZD Y<|Ix c.1.s (XO:⌊nr d y⌋₊=⌊nr d x⌋₊))<|Z<|square d x
  rw[Fa,Yc,Yc]at o;exact o.t<|Zj XO:Cp P (λz=>⌊Lv s d z⌋₊)<|12*d*M)
variable{c:Nat×Nat}
def rt(c:Nat×Nat):=1+c.1+c.2
def sv(q i:Nat):=(i:Real)/q
def al q(u:Nat×Nat×Nat):=sv q u.1*rt u.2
lemma lK(H:i∈fC q):0<=sv q i/\sv q i<=1:=by let h:=XM H;rw[sv];exact⟨XB,(div_le_one<|by exact_mod_cast XO).2<|Qh h.le⟩
theorem RL(h:c∈FM d):rt c<2*d:=by grind[rt,FM]
abbrev kS(W:0<q)(Z:d<=q):=show Cp _ (Lc d (al q)<|λu=>rt u.2) (5*q)by
 rintro⟨j,t⟩;let R:={u∈(fC q×ˢ FM d)|Lc d (al q) (λv=>rt v.2) u=(j,t)};let p(u)(J:u∈R):rt u.2=t:=by simpa[Lc]using congrArg UP (Qk J).2
 rcases R.eN with h|⟨u,J⟩;change#R<=_;simp[h];let Y:=RL<|ZH (Qk J).1;rw[p u J]at Y;let o:#R<=#(fC t×ˢ{i∈(fC q)|⌊sv q i*t⌋₊=j}):=Fo (λu=>(u.2.1,u.1)) (λv V=>let O:=p v V;let D:=congrArg QP (Qk V).2;by grind[rt,Lc,al]) λ⟨i,x,y⟩H⟨l,a,b⟩D e=>let T:=(p _ H).t (p _ D).s;by simp[rt]at T;simp at e⊢;omega
 rw[Fa,Yc]at o;exact o.t<|(by apply Wr.Pn;intro x p y Y;let e:=Nz<|sv q x*t;rw[((ZB p).t (ZB Y).s)]at e;let l:(sv q x*t)<=sv q y*t+1:=YA e<|(QN<|mul_nonneg (lK (Qk Y).1).1<|NH t);unfold sv at l;field_simp at l;exact_mod_cast(show(t:Real)*x<=t*y+q+t by linarith[NH (α:=Real) t]):_<=_).t XO
def gL q i p:=π/32*hH (sv q i) p
def m(q j:Nat):=π/32*((j:Real)/q)
def De q(c:Nat×Nat)p:=m q c.2-gL q c.1 p
def MJ P q i c:=∑p∈P,U (rt c*gL q i p)
def rY d x:=∑k∈fC d,U (k*x)
def oK d x:=U x*(rY d x)^2
def RO q d P c:=∑p∈P,oK d (De q c p)
def mS q:=fC q×ˢ fC (64*q)
lemma BK d x:oK d x=∑z∈FM d,U (rt z*x):=by rw[FM,Zc,oK,sq,rY,Zl,T];refine nN rfl λj _=>?_;rw[T,T];refine nN rfl λk _=>?_;rw[<-ta,<-ta];congr 1;rw[rt];push_cast;ring
lemma Rq(H:dk P)(D:0<d)(l:d<=q)(h:Cp P (square d) M):(∑c∈mS q,‖RO q d P c‖^2)<=335544320*(q:Real)^2*#P*M*d^3:=by
 rw[mS,Zc];let e(i:Nat):(∑j∈fC<|64*q,‖RO q d P (i,j)‖^2)<=((64*q:Nat):Real)*d*∑z∈FM d,‖MJ P q i z‖^2:=by simp_rw[(λq d i j P=>(by simp_rw[RO,BK];rw[YF];exact nN rfl λz _=>by rw[MJ,map_sum,Zl,<-wI];refine nN rfl λp _=>?_;rw[tE,wv,<-ta];congr 1;rw[De,m];ring:RO q d P (i,j)=∑z∈FM d,conj (MJ P q i z)*(root (64*q)^rt z)^j))];simpa[Gj]using(kn (K:=64*q) (λz=>conj<|MJ P q i z) (λz Z=>(RL Z).te XO)<|λt=>(Fo QP (by exact λj J=>(QV (Qk J).1).1) λ⟨u,v⟩e⟨x,y⟩l h=>by grind[rt]).t (Yc _).le)
 refine(ft<|λi _=>e i).t ?_;rw[<-T];exact(mul_le_mul_of_nonneg_left (by
  let o:IB (fC q×ˢ FM d) d<|λu=>rt u.2:=λu l=>⟨NH _,by dsimp;exact_mod_cast(RL QG).le⟩;let V(u:Nat×Nat×Nat):MJ P q u.1 u.2=∑p∈P,wv d (al q u) (eS d p)*wv d (rt u.2) (nr d p):=by refine nN rfl λp _=>?_;rw[wv,wv,<-ta];congr 1;rw[gL,hH,al,eS,nr];field_simp;ring
  rw[<-Jo];simp_rw[V];exact(sy D H h (λu l=>let⟨h,e⟩:=lK<|ZE l;⟨bP,(mul_le_of_le_one_left bP e).t (o u l).2⟩) o<|kS XO l).tq<|by push_cast;ring:_<=5242880*(#P:Real)*q*M*d^2) bP).tq<|by push_cast;ring
def bL P d:=∑p∈P,(#{y∈P|square d y=square d p})^3
theorem rU(H:dk P)(D:0<d)(p:d<=q)(e:Cp P (square d) M):(∑c∈mS q,‖RO q d P c‖^4)<=(6144:Real)^2*335544320*q^2*d^9*(#P:Real)*M^3:=by
 let W:=6144*(d:Real)^3*M;let Y:=RO q d P;let l(c)(h:c∈mS q):‖Y c‖^4<=W^2*‖Y c‖^2:=let o:‖Y c‖<=W:=(norm_sum_le ..).t<|by simp[oK,To,one_mul,norm_pow];exact(by
   let⟨l,o⟩:=lK<|(QV h).1;let g(j:Nat):=U<|-(j*m q c.2);let V(p):‖rY d<|De q c p‖=‖∑j∈fC d,g j*wv (2*d) (Lv (sv q c.1) d p) (↑(2*j:Nat))‖:=by rw[<-Gj<|rY ..,rY,map_sum];congr 1;refine nN rfl λj _=>?_;rw[tE,wv,lh,(rfl:g j=_),<-ta];congr 1;rw[De,gL];push_cast;field_simp;ring
   simp_rw[V];exact(Dn bP (lV H l o) (cJ H l o D e) (λj=>2*j) QG ZS<|by intro i _;simp[g]).tq<|by rw[Yc];push_cast;ring)
  by rw[(XD:(4:Nat)=2+2),pow_add];exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) o _)<|sq_nonneg _
 refine(ft l).t ?_;rw[<-T];exact(mul_le_mul_of_nonneg_left (Rq H D p e) bP).tq JR
def n P q d c:=‖RO q d P c‖/(d:Real)
def Be P q d c:=∑p∈P,‖rY d<|De q c p‖^2
theorem Tz P(q j)c:Be P q (2^j) c<=(2:Real)^j*(#P+∑k∈fC j,n P q (2^k) c):=by induction j with
 |zero=>simp[Be,rY,U]|succ j h=>rw[Rr,pow_succ',pow_succ'];refine(let d:=2^j;(by simp_rw[Be,n,(λd x=>(by rw[(λd x=>(by rw[two_mul,rY,sum_range_add,add_comm];congr 1;rw[rY,T];exact nN rfl λj _=>by rw[Dz,add_mul,ta]:rY (2*d) x=U (d*x)*rY d x+rY d x)),<-ox,Complex.normSq_add];simp[show U (d*x)*rY d x*conj (rY d x)=oK d x by rw[mul_right_comm,(λ(d:Nat)(x:Real)=>(by rw[rY,map_sum,T,<-sum_range_reflect _ d,T];exact nN rfl λj J=>by rw[tE,<-ta,<-ta];grind[OV,qe]:U (d*x)*conj (rY d x)=U x*rY d x)),oK,sq,mul_assoc],ox,To,one_mul];ring:‖rY (2*d) x‖^2=2*‖rY d x‖^2+2*(oK d x).re))];rw[sS,<-T,<-T,<-Complex.re_sum,mul_assoc,mul_div_cancel₀ _ bP];exact add_le_add le_rfl<|mul_le_mul_of_nonneg_left (Complex.re_le_norm _) ZS:_<=2*Be P q d c+(2:Real)*d*n P q d c)).t ?_;push_cast;exact Yk h
def tB(q:Nat)(c:Nat×Nat)p:=|(q:Real)*hH (sv q c.1) p-c.2|<=1
lemma Fs S(f:ι->Real)(l:∀i∈S,0<=f i):(∑i∈S,f i)^4<=(#S:Real)^4*∑i∈S,(f i)^4:=by rcases S.eN with h|h;simp[h];let⟨i,hi,o⟩:=Qx S f h;let e:=pow_le_pow_left₀ (sum_nonneg l) (ft o) 4;rw[Fq,nsmul_eq_mul,mul_pow]at e;exact e.t<|mul_le_mul_of_nonneg_left (single_le_sum (f:=λi=>(f i)^4) (λ_ _=>XB) hi) ZS
def yp P d p:=#{y∈P|square d y=square d p}
def GR P d p:=xo 2<|yp P d p
def pr P(q d:Nat):=(6144:Real)^2*335544320*q^2*d^5*(8*bL P d)
theorem Aw(o:dk P)(h:0<d)(e:d<=q)(l:xo 2 #P<L):(∑c∈mS q,(n P q d c)^4)<=(L:Real)^5*pr P q d:=by let X:=(λa=>{p∈P|GR P d p=a});refine le_trans (ft<|λc _=>(pow_le_pow_left₀ (by rw[n];positivity) ((by let H(p)(h:p∈P):GR P d p∈fC L:=XQ<|lt_of_le_of_lt (YN<|YE.t le_rfl) l;unfold n RO;rw[<-xv];refine div_le_div_of_nonneg_right ?_ bP;rw[<-Vw H _];exact norm_sum_le ..:_<=∑j∈fC L,n (X j) q d c)) 4).t<|Fs _ _<|λi _=>by unfold n;positivity) ?_;rw[Yc,<-T,YF];refine le_trans (mul_le_mul_of_nonneg_left (ft λj _=>(show(∑c∈mS q,(n (X j) q d c)^4)<=pr P q d by
 simp[n,div_pow,<-xv];apply(div_le_iff₀ (bP:0<(d:Real)^4)).2;let o:dk<|X j:=λz Z=>o z<|ZA Z;refine(rU o h e (by intro t;rcases{i∈(X j)|square d i=t}.eN with h|⟨p,o⟩;simp[h];let⟨m,rfl⟩:=Qk o;rw[<-ZB m];exact(w<|UF _ YD).t (NV (XD:1<2)<|yp P d p).le:Cp (X j) (square d)<|2^(j+1))).t ?_;let e:(#(X j):Real)*((2^(j+1):Nat):Real)^3<=8*bL P d:=Qh (let e (p)(o:p∈X j):2^(j+1)<=2*yp P d p:=by let⟨m,h⟩:=Qk o;rw[<-h,pow_succ'];exact XZ<|Zp _ (XH ⟨p,QG⟩).ne'
  let e:#(X j)*(2^(j+1))^3<=∑p∈X j,8*(yp P d p)^3:=by rw[<-smul_eq_mul,<-Fq];exact ft<|λp o=>(Nw (e p o) 3).tq<|JR
  by rw[<-T] at e;exact e.t<|XZ<|Xf YD);unfold pr;refine le_trans (le_of_eq ?_)<|mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e<|by positivity) (by positivity);ring))<|by positivity) ?_;rw[Fq,Yc,nsmul_eq_mul];exact QG
def SB P j:=∑k∈fC j,(2^k)^5*bL P (2^k)
def field P q j c:=∑k∈fC j,n P q (2^k) c
lemma ak(e:dk P)(p:q=2^j)(h:j<=L)(o:xo 2 #P<L):(∑c∈mS q,(field P q j c)^4)<=(L:Real)^9*(6144^2*335544320*q^2*(8*SB P j)):=le_trans (ft λc _=>Fs (fC j) (λk=>n P q (2^k) c)<|λi _=>by rw[n];positivity)<|by rw[Yc,<-T,YF];let H(k:Nat)(l:k∈fC j):=Aw e bP ((NW bP (XM l).le).tq p.s) o;refine le_trans (mul_le_mul (by exact_mod_cast Nw h 4:_<=(L:Real)^4) (ft H) bP bP) ?_;simp[SB,pr,Nat.cast_sum,aC,Ny,KN,T];exact QG
lemma qA(e:0<=x)(Y:0<=y):(x+y)^4<=16*(x^4+y^4):=by rcases le_total x y with h|h;exact(pow_le_pow_left₀ XB (XL:x+y<=2*y) 4).t<|YQ (XB:0<=x^4);exact(pow_le_pow_left₀ XB (XL:x+y<=2*x) 4).t<|YQ (XB:0<=y^4)
def Z P q c:=#(l (tB q c) P)
theorem OB P(e:q=2^j)c:(q:Real)^4*Z P q c^4<=4096*((#P:Real)^4+field P q j c^4):=let h:0<q:=e.s▸bP;let o:(q:Real)^2*Z P q c<=4*Be P q q c:=by unfold Z Be;rw[mul_comm,<-nsmul_eq_mul,<-Fq];refine le_trans (ft λp H=>by simpa only[rY,MZ,(by simp[U]:U 0=1),map_one,mul_one]using nR (by rw[sub_zero,<-abs_of_pos (bP:(0:Real)<q),<-abs_mul,show(q:Real)*De q c p=-(π/32)*(q*hH _ p-c.2)by unfold De gL m;field_simp;ring,abs_mul,abs_neg,abs_of_pos bP];exact (mul_le_of_le_one_left bP (Yk WR)).trans (Qk H).2:q*|De q c p-0|<=_)) ?_;rw[<-T];exact mul_le_mul_of_nonneg_left (Zg YD<|by intros;positivity) hN
 let l:Be P q q c<=(q:Real)*(#P+field P q j c):=by rw[e,Ny,KN];exact Tz ..
 let z:0<=field P q j c:=by unfold field n;positivity
 by rw[<-mul_pow];refine(pow_le_pow_left₀ bP (jN:(q:Real)*Z P q c<=4*(#P+field P q j c)) 4).t ?_;rw[mul_pow];exact(mul_le_mul_of_nonneg_left (qA bP z) bP).tq JR
abbrev finish p(h:q=2^j)(J:j<=L)l:=by let e:=ft (s:=mS q)<|λc _=>OB P h c;rw[<-T,<-T,sS,Fq,nsmul_eq_mul]at e;rw[(by simp[mS]:#(mS q)=q*(64*q))]at e;exact_mod_cast e.t<|mul_le_mul_of_nonneg_left (add_le_add le_rfl<|ak p h J l) ZS
theorem Va(p:dk P)(h:q=2^j)(J:j<=L)(o:xo 2 #P<L):q^2*(∑c∈mS q,(Z P q c)^4)<=2^70*L^9*(#P^4+SB P j):=by apply YU<|pow_pos (by exact h▸bP:0<q) 2;rw[<-mul_assoc,<-pow_add];refine(finish p h J o).t ?_;rw[mul_add,mul_add _,mul_add];exact NJ ((le_of_eq (JR:4096*(q*(64*q)*#P^4)=(4096*64)*(q^2*#P^4))).t<|(Zj<|le_trans (XD:4096*64<=2^70)<|NQ _ (Nat.one_le_pow _ _ XO:1<=L^9)).tq JR) QG
end Cr.Fl
end Nr
end
