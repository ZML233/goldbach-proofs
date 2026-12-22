import Conjectures.Erdos.P657.Configurations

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
namespace Cr
namespace BL
variable{G:Type}[AddCommGroup G][Fintype G][DecidableEq G]{A B D S T:Finset G}{x y t:G}{p:Nat}{a d u U:Real}{Y J:Type}{I:Finset Y}
section
variable[Fintype J]
def RW(x:J->Real)(t:Fin p->J):Real:=∏i,x (t i)
def gM(I:Finset Y)(x y:Y->J->Real)(p:Nat):Real:=𝔼 i∈I,𝔼 j∈I,(∑z,x i z*y j z)^p
lemma gE x y:gM I x y p=∑t:Fin p->J,(𝔼 i∈I,RW (x i) t)*(𝔼 j∈I,RW (y j) t):=by simp_rw[gM,(λx y p=>(by simpa[UO,Yv,yf,Fintype.piFinset_univ,KU,RW]using prod_univ_sum (λ_:Fin p=>(JZ:Finset J))<|λ_ j=>x j*y j:(∑j,x j*y j)^p=∑t:Fin p->J,RW x t*RW y t)),Ax,<-jx,<-UK]
end
section
variable[DecidableEq Y]
def ik(I:Finset Y)(i:Y):Real:=if i∈I then 1 else 0
lemma IN I(i:Y):0<=ik I i:=by rw[ik];split<;>simp
lemma Il I(i:Y):ik I i<=1:=by rw[ik];split<;>simp
lemma uk[Fintype Y](I:Finset Y):∑i,ik I i=#I:=by simp_all[ik]
lemma Oi[Fintype Y]I(f:Y->Real):∑i,ik I i*f i=∑i∈I,f i:=by simp_all[ik]
def dO(f g:G->Real)(x:G):Real:=∑z,f z*g (z+x)
def HT(A B:Finset G):=dO (ik A)<|ik B
def rK(A:Finset G):=HT A A
omit [DecidableEq G] in
lemma dW f g(x:G):dO f g x=dO g f (-x):=by apply yq<|Equiv.addRight x;intro z;simp[mul_comm]
lemma i A B(x:G):HT A B x=∑z∈A,ik B (z+x):=Oi A _
abbrev k A B(x:G):=(by rw[i];exact KV ..:HT A B x=(#_:Real))
lemma Hn A B(x:G):0<=HT A B x:=by rw[k];simp
lemma Hh A B(x:G):HT A B x<=#A:=by rw[k];exact_mod_cast YE
lemma Kn A(x:G):rK A (-x)=rK A x:=(dW ..).s
end
def EG B U(x:G):=(#B:Real)<=rK B x+U
lemma EG.neg(h:EG B U x):EG B U<|-x:=by rwa[EG,Kn]
lemma EG.mono(h:EG B U x)(H:U<=d):EG B d x:=h.t<|add_le_add_right H _
lemma EG.HT(h:EG B U x)(f:A⊆B):(#A:Real)<=HT A B x+U:=by
 rw[EG,rK]at h;rw[k]at h⊢;let c(S:Finset G):(#{z∈S|z+x∈B}:Real)+#{z∈S|z+x∉B}=#S:=by exact_mod_cast cA _
 linarith[h,(by exact_mod_cast XG:(#{z∈A|z+x∉B}:Real)<=#{z∈B|z+x∉B}),c A,c B]
theorem eY(c:B⊆D)(g:∀z∈B,z+x∈D)(e:(#D:Real)<=#B+U):EG B U x:=by let f:#{z∈B|z+x∉B}<=#(D\B):=Fo _ (λz Z=>XA ⟨g z (Qk Z).1,(Qk Z).2⟩)<|λ_ _ _ _ h=>add_right_cancel h;let i:=cA (s:=B)<|λz=>z+x∈B;rw[Iz c]at f;rw[EG,rK,k];linarith[(by exact_mod_cast(Zz<|w c):(#B:Real)+#B<=#{z∈B|z+x∈B}+#D),e]
lemma Ea(h:EG B U x)(H:A⊆B):(#A:Real)<=HT B A x+U:=by rw[HT,dW];exact h.neg.HT H
structure Wn(A B:Finset G)(a:Real):Prop where
 sub:A⊆B
 f:∀x∈B,-x∈B
 pos:0<a
 iE:a*#B=(#A:Real)
 lr:100<=a*#A
def MI(A B:Finset G)(a:Real)(x:G):Real:=(7/4*a)*ik B x-ik A x
def mj(A B:Finset G)(a:Real)(x:G):Real:=∑z,ik A z*MI A B a (x-z)
def SG(A:Finset G)x:=#{z∈A|x-z∈A}<=1
theorem Wn.mX(h:Wn A B a)(e:EG B (#A/100) x)(c:SG A x):17/10*(a*#A)<=mj A B a x:=by
 let Z:=#{z∈A|x-z∈A};rw[(let H:=h.f;(by rw[mj,Oi,i,<-KV,VF,<-ji];apply nN rfl;intro z _;simp[MI,ik,(by
  grind[neg_sub,sub_eq_add_neg]:x-z∈B↔z+-x∈B)]:mj A B a x=(7/4*a)*HT A B (-x)-Z))];linarith[(Qh c:(Z:Real)<=1),mul_le_mul_of_nonneg_left (e.neg.HT h.sub) h.pos.le,h.lr]
omit [DecidableEq G] in
lemma Pq f(x y:G):(∑z,f (x+z)*f (y+z))=dO f f (x-y):=by apply yq<|Equiv.addLeft y;intro z;change _=f (y+z)*f (y+z+(x-y));rw[(by abel:y+z+(x-y)=x+z),mul_comm]
def MN(I:Finset Y)(u:Y->G)(f:G->Real)(p:Nat):Real:=𝔼 i∈I,𝔼 j∈I,f (u i-u j)^p
abbrev lf(h:Wn A B a)b(u:Y->G)(f:∀i∈I,∀j∈I,EG B (#A/100)<|u i-u j)(P:Even p)(c:∀z∈S,SG A z/\EG B (#A/100) z)(M:∀i∈I,∀j∈I,∀z∈S,z-(u i-u j)∈T)(L:(n0 T))(e:(#T:Real)*(2*(3/2)^p+1)<=2*#S*(17/10)^p):=show(3/2*(a*#A))^p<=MN I u (rK A) p by
 let F:=a*#A;let W:0<=F:=le_trans hN h.lr;let l:#S*(17/10*F)^p<=∑t∈T,MN I u (λx=>mj A B a<|t+x) p:=by unfold MN;simp_rw[<-Ax];refine Rx b λi g=>Rx b λj o=>?_;let V:=K (λz=>z-(u i-u j)) S;let e:V⊆T:=Yg.2<|M i g j o;apply le_trans _<|Zg e (f:=λt=>(λx=>(mj A B a x)^p)<|t+(u i-u j)) λ_ _ _=>(λ_=>P.pow_nonneg _) _;unfold V;rw[Dg ZS];simpa using ft (f:=λ_=>((17/10*F)^p)) (g:=λz=>(λx=>(mj A B a x)^p)<|z-(u i-u j)+(u i-u j))<|λz Z=>by rw[sub_add_cancel];exact(λz Z=>pow_le_pow_left₀ bP (h.mX (c z Z).2 (c z Z).1) p) z Z
 let H:=ft (s:=T) λt _=>(by let H:=(let m:=λi z=>ik A<|u i+z;let y:=λj z=>MI A B a<|t-u j-z;show 2*gM I m y p<=gM I m m p+gM I y y p by rw[gE,gE,gE,VF,<-sS];exact ft λt _=>by grind[sq_nonneg<|(𝔼 i∈I,RW (m i) t)-(𝔼 i∈I,RW (y i) t)]);simp[gM,(λn q r(v:G)(C:G)(D:G)=>(by apply yq<|Equiv.addLeft C;intro z;change _=ik n (C+z)*MI _ _ _ (v+(C-D)-(C+z));rw[show v+(C-D)-(C+z)=v-D-z by abel]:_=mj n q r (v+(C-D)))),Pq,(λn(q:G)(r:G)(v:G)=>show _=dO n n (r-v) by apply yq<|Equiv.subLeft<|q-r;intro z;change _=n (q-r-z)*n (q-r-z+(r-v));rw[show q-r-z+(r-v)=q-v-z by abel])] at H;refine H.t<|add_le_add (le_refl _) ?_;unfold MN;rw[<-Wx b<|(a*#A)^p,<-Yx];apply Vx;intro i c;rw[<-Wx b<|(a*#A)^p,<-Yx];exact Vx λj V=>(let d:=u i-u j;let k:=f i c j V;by
  rw[<-P.pow_abs];apply(pow_le_pow_left₀ (abs_nonneg _) (show|dO (MI A B a) (MI A B a) d|<=max (rK A d) (a*#A) by
   rw[(λn q r(v:G)=>(by simp[rK,HT,dO,MI,VF,<-ji,<-sS];exact QG:dO (MI n q r) (MI n q r) v=rK n v+(7/4*r)*((7/4*r)*rK q v-HT n q v-HT q n v))),abs_le];have H:=h.pos;have j:(#A:Real)<=#B:=by exact_mod_cast w h.sub
   have M:=k.HT h.sub;have f:=Ea k h.sub;have l:99/100*(#A:Real)<=a*rK B d:=YA ((mul_le_mul_of_nonneg_left (by unfold EG at k;linarith:99/100*(#B:Real)<=rK B d) H.le)) h.iE;have L:a*rK B d<=(#A:Real):=(mul_le_mul_of_nonneg_left (Hh B B d) H.le).tq h.iE;exact⟨have g:0<=rK A d:=Hn _ _ _;have i:=mul_le_mul_of_nonneg_left (by have V:HT B A d<=(#A:Real):=(dW _ _ _).trans_le<|Hh A B _;linarith[Hh A B d]:-(#A:Real)/2<=7/4*a*rK B d-HT A B d-HT B A d) H.le;(neg_le_neg<|le_max_right _ _).t<|YY i g h.lr,(add_le_of_nonpos_right<|mul_nonpos_of_nonneg_of_nonpos bP XL).t<|le_max_left _ _⟩) p).t;rcases le_total (rK A d)<|a*#A with H|H;rw[max_eq_right H];exact le_add_of_nonneg_left<|P.pow_nonneg _;rw[max_eq_left H];exact le_add_of_nonneg_right<|P.pow_nonneg _):2*MN I u (λx=>mj A B a<|t+x) p<=MN I u (rK A) p+(MN I u (rK A) p+(a*#A)^p));rw[<-VF,Fq,nsmul_eq_mul] at H;rw[mul_pow] at l⊢;apply le_of_mul_le_mul_left _ (show(0:Real)<#T by exact Qh L.card_pos);change 2*_<=#T*(_+(_+F^p)) at H;unfold F at*;exact YY ((mul_le_mul_of_nonneg_right e<|P.pow_nonneg F)) H l
end BL
namespace Gg
variable{G:Type}[AddCommGroup G][Fintype G][DecidableEq G]{A B C D S X Y T:Finset G}{x t:G}{p q r k:Nat}{a u:Real}{J Z:Type}{I:Finset J}{K:Finset Z}
open BL
def aE(I:Finset J)p:Finset<|Fin p->J:=Fintype.piFinset<|λ_=>I
theorem mE{t}:t∈aE I p↔∀i,t i∈I:=Fintype.mem_piFinset
lemma ss(I:Finset J) p:#(aE I p)=(#I)^p:=by simp[aE,Fintype.card_piFinset]
lemma sm(h:(n0 I))p:(n0<|aE I p):=XE<|by rw[ss];exact bP
lemma sJ I p{R:Type}[CommSemiring R](f:J->R):(∑x∈I,f x)^p=∑t∈aE I p,∏i,f (t i):=by simpa[aE,UO,Yv,yf]using prod_univ_sum (λ_:Fin p=>I)<|λ_=>f
omit [Fintype G] in
def M(A X:Finset G) t(q:Fin p->G):={x∈X|∀i,q i+(x+t)∈A}
omit [Fintype G] in
lemma FO A X t(q:Fin p->G)(h:x∈X):ik (M A X t q) x=∏i,ik A (q i+(x+t)):=by simp[ik,M,h,prod_ite_zero]
def vA(S:Finset G)(x:G):Real:=100*ik S x-99
def oE(S X Y:Finset G):Real:=𝔼 x∈X,𝔼 y∈Y,vA S (x-y)
theorem cy(H:B-D⊆T)(h:A⊆B)S t p:let X:=M A C t;let Y:=M A D 0
 (∑q∈aE T p,#(X q)*(#(Y q):Real)*oE S (X q) (Y q))=∑x∈C,∑y∈D,rK A (x-y+t)^p*vA S (x-y):=by intro X Y;let e(q:Fin p->G):=(let d:=X q;let g:d⊆C:=YD;let j:(Y q)⊆D:=YD;(let a{I X}(h:X⊆I)(f:G->Real):∑i∈I,ik X i*f i=#X*𝔼 i∈X,f i:=(by simp[Kv,ik,ite_mul,one_mul,Mz,Om,Wq.2 h];by_cases H:(n0 X);exact(mul_div_cancel₀ _ bP).s;simp[fy.1 H]);by simp_rw[mul_assoc,<-VF,a j];rw[a g,oE,<-jx]:(∑x∈C,∑y∈D,ik d x*ik (Y q) y*vA S (x-y))=#d*(#(Y q):Real)*oE S d (Y q)));simp_rw[<-e];rw[YF];apply nN rfl;intro x c;rw[YF];exact nN rfl λy f=>by rw[<-Zl,(let a:=h;λt p=>show(∑q∈aE T p,ik (M A C t q) x*ik (M A D 0 q) y)=rK A (x-y+t)^p by
  rw[(by
   let w:=Pq (ik A) (x+t)<|y+0;rw[show x+t-(y+0)=x-y+t by abel]at w;rw[rK,BL.HT,<-w];simp_rw[add_comm<|x+t,add_comm<|y+0]
   symm;apply sum_subset<|Gv _;intro z _ h;rw[show ik A (z+(y+0))=0 from ite_eq_right<|λc=>h<|H<|Ib.2 ⟨_,a c,y,f,ZS⟩,MZ]:rK A (x-y+t)=∑z∈T,ik A (z+(x+t))*ik A (z+(y+0))),sJ];exact nN rfl λq _=>by rw[FO _ _ _ _ c,FO _ _ _ _ f,KU])]
structure Rc(X C:Finset J)(k:Nat):Prop where
 sub:X⊆C
 lv:(n0 X)
 lr:(#C:Real)<=2^k*#X
abbrev vg h(f:J->Real):=(by rw[Kv,le_div_iff₀ bP,mul_comm]:a<=𝔼 i∈I,f i↔(#I:Real)*a<=∑i∈I,f i)
abbrev wV h H(f:J->Z->Real):=(by rw[vg h];simp_rw[Kv];rw[<-xv,le_div_iff₀ bP,mul_right_comm]:a<=𝔼 i∈I,𝔼 j∈K,f i j↔(#I:Real)*#K*a<=∑i∈I,∑j∈K,f i j)
def pP(A C D:Finset G)t u:={z∈(C-D)|13/10*u<=rK A (z+t)}
theorem ki(c:(n0 C))(H:(n0 D))(f:0<=u)(P:100<=p)(e:(3/2*u)^p<=𝔼 x∈C,𝔼 y∈D,rK A (x-y+t)^p):u^p<=𝔼 x∈C,𝔼 y∈D,rK A (x-y+t)^p*vA (pP A C D t u) (x-y):=by
 let T:=(13/10*u)^p;let l:(𝔼 x∈C,𝔼 y∈D,(rK A (x-y+t)^p-100*T))<=𝔼 x∈C,𝔼 y∈D,rK A (x-y+t)^p*vA _ (x-y):=by refine Vx λx g=>Vx λy i=>?_;by_cases m:13/10*u<=rK A (x-y+t);rw[vA,ik,ite_eq_left<|show x-y∈pP A C D t u from ZD (Ib.2 QG) m];norm_num;positivity;rw[vA,ik,ite_eq_right (λh=>m (Qk h).2:x-y∉pP A C D t u)];grind[pow_le_pow_left₀ (show 0<=rK A (x-y+t)from Hn _ _ _) (le_of_not_ge m) p]
 simp only[Xx,Wx H,Wx c]at l;exact(le_sub_iff_add_le.2<|(by let h:=mul_le_mul_of_nonneg_right (le_trans hN<|pow_le_pow_right₀ (hN:(1:Real)<=15/13) P:(101:Real)<=(15/13)^p) (bP:0<=T);rw[<-mul_pow,(JR:(15/13:Real)*(13/10*u)=3/2*u)]at h;exact YA (pow_le_pow_left₀ f (XL:u<=13/10*u) p) h:_<=_).t e).t l
abbrev cw c(h:(n0 D))(f:A⊆B)(l:B-D⊆T)(e:(n0 T))(V:(#T:Real)^p<=2^k*u^p)(j:u^p<=𝔼 x∈C,𝔼 y∈D,rK A (x-y+t)^p*vA S (x-y)):=let n{X Y}(i:X⊆C)(j:Y⊆D)(g:#C*(#D:Real)<=2^k*(#X*(#Y:Real)*oE S X Y)):=(let W:=lt_of_lt_of_le bP g;let e:=g.t (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right bP (by
  by_cases b:(n0 X)
  · by_cases d:(n0 Y);exact vx b λx _=>vx d λy _=>by grind[vA,Il]
    simp[oE,fy.1 d]
  simp[oE,fy.1 b])) bP);let l:=le_of_mul_le_mul_right (show#C*(#D:Real)<=2^k*#X*#D by rw[mul_assoc];exact e.t<|XG) bP;let m:=le_of_mul_le_mul_left (by rw[mul_left_comm];exact e.t<|XG:#C*(#D:Real)<=#C*(2^k*#Y)) bP;let f:=XE<|Qh<|pos_of_mul_pos_right (lt_of_lt_of_le bP l) bP;let H:=XE<|Qh<|pos_of_mul_pos_right (lt_of_lt_of_le bP m) bP;⟨⟨i,f,l⟩,⟨j,H,m⟩,(let a:=(pos_of_mul_pos_right (pos_of_mul_pos_right W bP) bP).le;by simp[oE,vA,Xx,<-jx,Wx H,Wx f]at a;exact Yk a)⟩:Rc X C k/\Rc Y D k/\99/100<=𝔼 x∈X,𝔼 y∈Y,ik S (x-y));(let X:=M (p:=p) A C t;let Y:=M (p:=p) A D 0;let⟨q,_,i⟩:=nx (sm e _) (show #C*(#D:Real)<=𝔼 q∈aE T p,2^k*(#(X q)*(#(Y q):Real)*oE S (X q) (Y q)) by rw[vg<|sm e _,ss,Ny,<-VF];let H:=cy (C:=C) l f S t p;change(∑q∈aE T p,#(X q)*(#(Y q):Real)*oE S (X q) (Y q))=_ at H;rw[H];apply le_trans _<|mul_le_mul_of_nonneg_left ((wV c h _).1 j) bP;exact(mul_le_mul_of_nonneg_right V bP).tq JR);⟨_,_,n YD YD i⟩:∃X Y,Rc X C k/\Rc Y D k/\99/100<=𝔼 x∈X,𝔼 y∈Y,ik S (x-y))
theorem Qf(h:Wn A B a)(c:(n0 C))(H:(n0 D))(i:∀x∈C,∀y∈D,∀b∈C,∀d∈D,EG B (#A/100)<|x+y-(b+d))(L:∀z∈S,SG A z/\EG B (#A/100) z)(e:∀x∈C,∀y∈D,∀b∈C,∀d∈D,∀z∈S,z-(x+y-(b+d))∈T)(o:(n0 T))(w:500<=r)(j:(#T:Real)<=8*2^r*#S)(g:1<=2*2^r*a)(M:(#(B-D):Real)<=2*#B):∃t X Y,Rc X C (r^3)/\Rc Y D (r^3)/\99/100<=𝔼 x∈X,𝔼 y∈Y,ik (pP A C D t<|a*#A) (x-y):=by let k:=c;let q:1<=r:=XO;let⟨t,_,V⟩:∃t∈D-C,(3/2*(a*#A))^(100*r)<=𝔼 x∈C,𝔼 y∈D,rK A (x-y+t)^(100*r):=(by let e:=lf h (k.product H) (λu=>u.1+u.2) (λ_ H _ c=>QG) (Even.mul_right (XD:Even 100) _) L (λ_ H _ c=>e _ (ZE H) _ (ZH H) _ (ZE c) _<|ZH c) o (by apply(mul_le_mul_of_nonneg_right j bP).t;linarith only[mul_le_mul_of_nonneg_left (by rw[pow_mul,pow_mul];apply(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ (hN:(1:Real)<=12) q) bP) bP).t;rw[<-mul_pow,<-mul_pow];exact pow_le_pow_left₀ bP hN _:(12:Real)*2^r*(3/2)^(100*r)<=(17/10)^(100*r)) (bP:(0:Real)<=#S),mul_le_mul_of_nonneg_left (one_le_pow₀ hN:(1:Real)<=(3/2)^(100*r)) (bP:(0:Real)<=2^r*#S)]);simp[MN,expect_product] at e;rw[ux] at e;let⟨y,c,W⟩:=nx H e;rw[ux] at W;let⟨x,H,V⟩:=nx k W;exact⟨_,Ib.2 ⟨_,c,_,H,rfl⟩,V.tq<|Zx rfl λu _=>Zx rfl λv _=>by rw[(by abel:u+y-(x+v)=u-v+(y-x))]⟩);exact⟨t,cw c H h.sub (Subset.refl _) ((by by_contra e;let f:=h.iE;rw[fy.1 e,Vy,Qz,MZ] at f;let l:=h.lr;rw[<-f,MZ] at l;norm_num at l:(n0 B)).sub H) (by let c:=h.pos;apply(pow_le_pow_left₀ bP (by rw[<-h.iE,pow_add,mul_comm 2 r,pow_mul];linarith only[(mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hN g 2) (bP:(0:Real)<=#B)),M]:(#(B-D):Real)<=2^(2*r+3)*(a*#A))<|100*r).t;rw[mul_pow,<-pow_mul];exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN<|by nlinarith only[nA (r*r) w,nA r w]) bP)<|ki c H (Yk h.lr) XO V⟩
end Gg
namespace Hy
variable{G:Type}[AddCommGroup G][Fintype G][DecidableEq G]{C D S X Y T:Finset G}{x y t:G}{p q r s k m n:Nat}{a b u K:Real}{ι:Type}{I:Finset ι}
open BL Gg
lemma Lw(h:|u|<=1/2):u-2*u^2<=VR (1+u):=by
 let⟨l,c⟩:=Xm h;let P:0<1+u:=XL;let e:=rS<|inv_pos.2 P;rw[Real.log_inv]at e;suffices H:(1+u)⁻¹<=1-u+2*u^2 by linarith
 rw[inv_le_iff_one_le_mul₀ P];grind[mul_nonneg (sq_nonneg u) (XL:0<=1+2*u)]
def j(K:Real)(f:ι->Real)(q:Fin p->ι):Real:=∏i,(1+K/4*f (q i))
lemma kv(H:(n0 I))K{f}(h:𝔼 i∈I,f i=0)p:𝔼 q∈aE I p,j K f q=1:=by unfold j;rw[<-(by rw[Kv,div_pow,sJ,Kv,ss,Ny]:(𝔼 x∈I,(λi=>1+K/4*f i) x)^p=𝔼 t∈aE I p,∏i,(λi=>1+K/4*f i) (t i)),Yx,Wx H,<-jx,h,MZ,add_zero,one_pow]
lemma Ub(e:|K|<=1)(H:|u|<=1):0<1+K/4*u/\K/4*u-K^2/8<=VR (1+K/4*u):=let h:|K/4*u|<=|K|/4:=by rw[abs_mul,abs_div,abs_of_pos (hN:(0:Real)<4)];exact mul_le_of_le_one_right XB H
 let P:=sq_le_sq.2 (by simpa[abs_div]using h:|K/4*u|<=|K/4|);by grind[le_trans,Lw]
theorem sK{q:Fin p->ι}(e:|K|<=1){f}(h:∀i,|f i|<=1):0<j K f q:=prod_pos λ_ _=>(Ub e<|h _).1
theorem kh{q:Fin p->ι}(e:|K|<=1){f}(H:∀i,|f i|<=1)(c:(k:Real)<=p*K^2/8)(g:p*K^2<=K*∑i,f (q i)):(2:Real)^k<=j K f q:=(Real.log_le_log_iff ZS<|sK e H).1<|by rw[j,YR,Real.log_prod<|λ_ _=>(Ub e<|H _).1.ne'];let l:=ft (s:=JZ)<|λi _=>(Ub e<|H<|q i).2;rw[ji,<-VF,Fq,Yv,yf,nsmul_eq_mul]at l;let h:(k:Real)*VR 2<=k:=mul_le_of_le_one_right ZS<|Yk Real.log_two_lt_d9;grind[le_trans]
def ny K f(q:Fin p->ι):=j K f q+j (-K) f q
abbrev PP{q:Fin p->ι}e{f}h:=show 0<ny K f q from add_pos (sK e h)<|sK (by rwa[abs_neg]) h
abbrev Aa I(f:ι->Real):=show|𝔼 i∈I,f i|<=_ from Xo ⟨by rw[<-expect_neg_distrib];exact Vx QG,Vx λi _=>le_abs_self _⟩
def fq(S Y:Finset G)(x:G):Real:=𝔼 y∈Y,ik S (x-y)
def dF(S Y:Finset G)(x y:G):Real:=ik S (x-y)-fq S Y x
def TL(S:Finset G)(q:Fin p->G)(x:G):Real:=𝔼 i,ik S (x-q i)
omit [Fintype G] in
abbrev dA h S x y:=(by let H:0<=fq S Y x:=expect_nonneg λ_ _=>IN ..;let e:fq S Y x<=1:=vx h λ_ _=>Il ..;grind[dF,IN,Il]:|dF S Y x y|<=1)
omit [Fintype G] in
abbrev Ir h S x:=(by unfold dF fq;rw[Xx,Wx h,sub_self]:𝔼 y∈Y,dF S Y x y=0)
abbrev kV(H:0<a){f:ι->Real}g(c:∀i,0<=f i)(h:𝔼 i∈I,f i<=a):=let V:=#{i∈I|f i<=2*a};show#I<=2*V by
 let e:∑d∈I,2*a<=∑i∈I,(f i+(2*a)*(if f i<=2*a then(1:Real)else 0)):=ft λi _=>by split<;>linarith[c i]
 rw[Fq,nsmul_eq_mul,sS,<-VF,KV]at e;rw[Kv,div_le_iff₀ bP]at h;exact Qh (by apply le_of_mul_le_mul_left _ H;linarith[e,h]:(#I:Real)<=2*V)
def cS(S D Y:Finset G)(K:Real)(q:Fin p->G):Real:=∑x∈S+D,ny K (dF S Y x) q
def Go(S D Y C:Finset G)K p:={q∈(aE Y p)|cS S D Y K q<=8*#C}
def oh X(f:G->Real)t:=𝔼 x∈X,f (x+t)
omit [Fintype G] in
abbrev oa c(w:Y⊆D)(e:0<=K) H(j:(k:Real)<=p*K^2/8)(P:0<p){q}(o:q∈aE Y p) S X(t:G):=let F:=cS S D Y K q;let Z:=∑x∈X,|TL S q (x+t)-fq S Y (x+t)|;(let V:={x∈X|x+t∈S+D};let L (x:G):=ny K (dF S Y x) q;let i:∑x∈V,L (x+t)<=F:=by rw[<-Dg<|λ_ _ _ _ h=>add_right_cancel h];exact Zg QG<|λz _ _=>(λz=>(PP (by rwa[abs_of_nonneg e])<|dA c S z).le) z
 let l:Z<=∑x∈X,(K+(if x+t∈S+D then L<|x+t else 0)/2^k):=by
  refine ft λx _=>?_;split;let s:=univ_nonempty_iff.2<|Fin.pos_iff_nonempty.1 P;let b:=dF S Y<|x+t;let m:=dA c S<|x+t;let H:|𝔼 i,b (q i)|<=K+ny K b q/2^k:=(by
   let c:|K|<=1:=by rwa[abs_of_nonneg e]
   let g:|(-K)|<=1:=by rwa[abs_neg]
   let z:0<(p:Real):=bP;by_cases h:|𝔼 i,b (q i)|<=K;exact h.t<|le_add_of_nonneg_right<|div_nonneg (PP c m).le bP;apply ((Aa ..).t<|vx s λi _=>m _).t;apply le_add_of_nonneg_of_le e;rw[one_le_div bP];rw[Kv,Yv,yf] at h;rcases lt_abs.1<|lt_of_not_ge h with h|h;exact(kh c m j<|Yk<|(mul_le_mul_of_nonneg_left ((lt_div_iff₀ z).1 h).le e)).t<|le_add_of_nonneg_right (sK g m).le;rw[<-neg_div] at h;exact(kh g m (by rwa[neg_sq])<|Yk<|(mul_le_mul_of_nonneg_left ((lt_div_iff₀ z).1 h).le e)).t<|le_add_of_nonneg_left (sK c m).le);unfold TL;change|𝔼 i,(ik S ((x+t)-q i)-fq S Y (x+t))|<=_ at H;rwa[Xx,Wx s] at H
  next A=>simpa[(let a:=x+t;show TL S q a-fq S Y a=0 by let V (y:G)(H:y∈Y):ik S (a-y)=0:=ite_eq_right λh=>A<|CF.2 ⟨_,h,_,w H,sub_add_cancel ..⟩;let h:TL S q a=𝔼 d:Fin p,(0:Real):=Zx rfl λ_ _=>V _<|mE.1 o _;let f:fq S Y a=𝔼 d∈Y,(0:Real):=Zx rfl QG;simp[h,f])] using e
 by rw[sS,Fq,nsmul_eq_mul,<-xv,<-kF] at l;exact l.t XG:Z<=#X*K+F/2^k)
omit [Fintype G] in
abbrev Qn j(i:(n0 Y))(f:Y⊆D)(e:0<=K)(h:K<=1)(H:(k:Real)<=p*K^2/8)(P:0<p){q}(c:q∈Go S D Y C K p)(B:8*(#C:Real)<=#X*K*2^k)(t:G):=(by unfold oh;rw[<-Xx];apply(Aa ..).t;rw[Kv,div_le_iff₀ bP];exact(oa i f e h H P (ZA c) S X t).t<|YQ<|((div_le_iff₀ bP).2<|(ZB c).t B):|oh X (TL S q) t-oh X (fq S Y) t|<=2*K)
def sI(q:Fin p->G)x:=λi=>q i-x
omit [Fintype G] in
lemma Gi(e:Y⊆D){U}(f:U⊆aE Y p)(c:x∈T):#U<=#{q∈(aE (D+T) p)|sI q x∈U}:=Fo _ (λq H=>ZD (mE.2 λi=>CF.2 ⟨_,e<|mE.1 (f H) i,_,c,rfl⟩)<|by rwa[(by ext;simp[sI]:sI _ x=q)])<|by solve_by_elim[add_right_cancel,congrFun]
omit [AddCommGroup G][Fintype G][DecidableEq G] in
lemma ld(h:Rc Y D k)(H:#Y^p<=2*m)(c:#T*m<=(#D*2)^p*#X):#T<=2^(1+(k+1)*p)*#X:=by apply le_of_mul_le_mul_right _<|QE (n:=p) h.lv.card_pos;calc _<=2*((#D*2)^p*#X):=le_trans (XZ H)<|by rw[mul_left_comm];exact XO
  _<=2*((2^(k+1)*#Y)^p*#X):=NU 2<|Zj<|ZQ<|(Zj<|Qh h.lr).tq<|JR
  _=_:=JR
def TF(r:Nat):Real:=((r:Real)^6)⁻¹
lemma TY(h:1<=r):0<TF r:=by rw[TF];bound
theorem Jl(h:1<=r):TF r<=1:=inv_le_one_of_one_le₀<|one_le_pow₀<|Qh h
def Na(T:Finset G)(f:G->Real)K:=∀t,∀x∈T,∀y∈T,|f (t+(x-y))-f t|<=K
omit [Fintype G] in
abbrev cQ(g:500<=r)(j:Rc X C<|r^3)(l:Rc Y D<|r^3){q}(o:sI q x∈Go S D Y C (TF r) (r^16))(V:sI q y∈Go S D Y C (TF r) (r^16))(t:G):=let J:=oh X<|fq S Y;show |J (t+(x-y))-J t|<=4*TF r by
 let e (z:G)(Z:sI q z∈Go S D Y C (TF r) (r^16)):=Qn j.lv l.lv l.sub (TY XO).le (Jl XO) (by let H:(500:Real)<=r:=Qh g;rw[TF];push_cast;field_simp;linarith) bP Z (by
  rw[TF,mul_right_comm _ _<|2^_,<-div_eq_mul_inv,le_div_iff₀ bP];linarith only[mul_le_mul_of_nonneg_left (le_trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bP (show (r:Real)<=2^r by exact_mod_cast(Yw).le) _) bP:_<=8*2^(r^3)*((2:Real)^r)^6))<|le_trans (le_of_eq<|by rw[pow_add,pow_add,pow_mul 2 r];norm_num)<|pow_le_pow_right₀ hN (by nlinarith only[g,(nA r g),nA r<|nA r g]:3+r^3+r*6<=4*r^3)) (bP:(0:Real)<=#X),mul_le_mul_of_nonneg_right j.lr (bP:(0:Real)<=(r:Real)^6)]:_<=#X*TF r*2^(4*r^3));let f:oh X (TL S<|sI q y) (t+(x-y))=oh X (TL S<|sI q x) t:=Zx rfl λz _=>Zx rfl λi _=>by unfold sI;rw[(by abel:z+(t+(x-y))-(q i-y)=z+t-(q i-x))]
 let⟨L,h⟩:=Xm<|e y V<|t+(x-y);let⟨H,c⟩:=Xm<|e x o t;exact QG
omit [Fintype G] in
lemma Qi(e:500<=r)(H:Rc X C<|r^3)(h:Rc Y D<|r^3)(f:(n0 T))(w:#(S+D)<=2*#C)(g:#(D+T)<=2*#D):∃U:Finset G,Rc U T (r^20)/\Na U (oh X<|fq S Y) (4*TF r):=let V:=Go S D Y C (TF r)<|r^16;let i:|TF r|<=1:=by rw[abs_of_pos<|TY XO];exact Jl XO
 let M:=(let n:=TF r;let u:=H.lv.mono H.sub;let y:=h.lv;let A:=r^16;let a(H){f}(h p):=(show 𝔼 q∈aE Y p,ny n f q=2 by unfold ny;rw[Yx,kv H _ h,kv H _ h];norm_num);let c:=kV bP (sm y A) (λq=>sum_nonneg λx _=>(PP i<|dA y S x).le) (show 𝔼 q∈aE Y A,cS S D Y n q<=4*#C by unfold cS;rw[Ax];simp_rw[a y<|Ir y _ _];rw[Fq,nsmul_eq_mul];grind[show(#(S+D):Real)<=2*#C by exact_mod_cast w]);by rwa[ss,(JR:(2:Real)*(4*#C)=8*#C)] at c);let p:=r^16;let a:=h.lv.mono h.sub;let b:=f;let k:=V;let m:=h.sub;let j:=show V⊆_ from KF _ _;let⟨q,o⟩:_:=(show ∃q:Fin p->G,#T*#k<=#(D+T)^p*#{x∈T|sI q x∈k} by
  let V:=aE (D+T) p;let f (q:Fin p->G):=#{x∈T|sI q x∈k};let⟨q,_,c⟩:=Qx V f<|sm (a.add b) p;refine⟨q,(show #T*#k<=∑q∈V,f q by let h:∑ d∈T,#k<=∑x∈T,(#{q∈V|sI q x∈k}):=ft λ_ l=>Gi m j l;rw[Fq,smul_eq_mul] at h;apply h.tq;simp only[f,FW];rw[YF]).t ?_⟩;let h:=ft (s:=V) c;rwa[Fq,smul_eq_mul,show #V=_ from ss ..] at h);let U:={z∈T|sI q z∈V};let c:=ld h M<|o.t<|Zj<|ZQ<|g.tq<|mul_comm _ _;let l:=c.t<|nA #U (NW bP (by let c:1<=r^16:=Nat.one_le_pow _ _ XO;nlinarith[nA (r^16) (Nat.one_le_pow _ _ XO:1<=r^3)]:_<=r^20));⟨U,⟨KF _ _,(XE QG),Qh l⟩,λt _ L _ O=>cQ e H h QG (Qk O).2 t⟩
end Hy
namespace AO
variable{N:Nat}[NeZero N]{A B C D S X Y T U W:Finset<|ZMod N}{x y t j:ZMod N}{r k:Nat}{a b u:Real}{ι:Type}{I:Finset ι}
open BL Gg Hy
def Ph(j x:ZMod N):=ZMod.stdAddChar<|-(x*j)
def c S(j:ZMod N):=∑x∈S,Ph j x
def p S(j:ZMod N):=𝔼 x∈S,Ph j x
@[simp] lemma pN(j x:ZMod N):‖Ph j x‖=1:=AddChar.norm_apply ..
@[simp] lemma pz(j:ZMod N):Ph j 0=1:=by simp[Ph]
lemma pA(j x y:ZMod N):Ph j (x+y)=Ph j x*Ph j y:=by simp only[Ph,add_mul,neg_add,AddChar.map_add_eq_mul]
lemma m(j x:ZMod N):Ph j (-x)=Ph (-j) x:=by simp[Ph]
lemma h(j x:ZMod N):Ph j (-x)=conj (Ph j x):=by apply mul_left_cancel₀ (norm_ne_zero_iff.1<|ZS:Ph j x≠0);rw[<-pA,add_neg_cancel,pz,Complex.mul_conj',pN];simp
lemma Pg(j x:ZMod N):‖Ph j (-x)-1‖=‖Ph j x-1‖:=by rw[h,<-Gj<|Ph j x-1,map_sub,map_one]
lemma aJ S(j:ZMod N):c S (-j)=conj (c S j):=by simp[c,map_sum,<-m,h]
lemma fQ S(j:ZMod N):p S j=c S j/#S:=Kv ..
theorem CL S(j:ZMod N):‖p S j‖<=1:=by rw[fQ,norm_div,oe];by_cases h:(n0 S);rw[div_le_one bP];exact(norm_sum_le ..).t ZS;simp[fy.1 h]
lemma iO S(x:ZMod N):(N:Complex)*ik S x=∑j,c S j*Ph j (-x):=by let e:=congrFun (ZMod.dft_dft<|λx=>(ik S x:Complex))<|-x;rw[(λS=>(by ext1 j;simp[ZMod.dft_apply,smul_eq_mul,ik,apply_ite Complex.ofReal,CW,Complex.ofReal_zero,mul_ite,mul_one,MZ,Om];rfl:ZMod.dft (λx=>(ik S x:Complex))=c S)),ZMod.dft_apply,neg_neg,smul_eq_mul]at e;refine e.s.t<|nN rfl λj _=>?_;rw[smul_eq_mul,mul_comm,(λj x=>(by rw[Ph,mul_comm,Ph]:Ph j x=Ph x j))];rfl
lemma eG(S:Finset<|ZMod N):∑j,‖c S j‖^2=(N:Real)*#S:=Jj<|by push_cast;rw[(by rw[<-VF,<-Complex.ofReal_sum];simp[ik]:(N:Complex)*#S=∑x∈S,(N:Complex)*ik S x)];simp_rw[iO];rw[YF];apply nN rfl;intro j _;simp_rw[<-VF,m];change _=c S j*c S (-j);rw[aJ,Complex.mul_conj']
def Z(f:ZMod N->Real)(g:ZMod N->Complex):=∀t,(N:Complex)*f t=∑j,g j*Ph j (-t)
theorem Z.d{f}{g}(h:Z f g)I(u:ι->ZMod N):Z (λt=>𝔼 i∈I,f (t+u i))<|λj=>g j*𝔼 i∈I,Ph j (-u i):=λt=>by rw[Complex.ofReal_expect,jx];simp_rw[h _,neg_add,pA,Ax];apply nN rfl;intro j _;rw[jx,UK];exact JR
def wK(U:Finset<|ZMod N):Nat->(ZMod N->Real)->ZMod N->Real
 | 0,f=>f
 |k+1,f=>λt=>𝔼 x∈U,𝔼 y∈U,wK U k f (t+(x-y))
def z U(j:ZMod N):=p U j*p U (-j)
theorem Z.e{f}{g:ZMod N->Complex}(h:Z f g)U k:Z (wK U k f)<|λj=>g j*(z U j)^k:=by induction k with
 |zero=>simpa[wK]using h
 |succ k i=>let V:=(i.d U<|λy=>-y).d U id;simp[id_eq,neg_neg,m,add_assoc]at V;simpa[z,p,wK,pow_succ,mul_assoc,sub_eq_add_neg]using V
def FX U k(x:ZMod N):=∀j,1/2<=‖p U j‖->(2:Real)^k*‖Ph j x-1‖<=1
lemma SF(h:FX U k x)X Y S:let f:=wK U k<|oh X<|fq S Y;#X*(2:Real)^k*|f x-f 0|<=2*((#S:Real)+#X):=by intro f;let g(j:ZMod N):=c S j*p Y j*p X (-j)*z U j^k;let e:Z f g:=((by let H:Z (ik S)<|c S:=iO S;let h:=(H.d Y<|λy=>-y).d X id;simp[id_eq,neg_neg,m,<-sub_eq_add_neg]at h;unfold oh fq p;grind[add_comm,Zx]:Z _ _)).e U k;let V:=norm_sum_le JZ<|λj=>g j*(Ph j (-x)-1);rw[<-(by rw[VC,mul_sub,e x,e 0,<-ji];simp[pz,mul_sub]:(N:Complex)*((f x-f 0:Real):Complex)=∑j,g j*(Ph j (-x)-1)),norm_mul,oe,cr,Jq]at V;let H:=ft (s:=JZ) λj _=>(by
 let H:(#X:Real)*‖p X<|-j‖=‖c X<|-j‖:=by rw[fQ,norm_div,oe];by_cases n:(n0 X);exact mul_div_cancel₀ _ bP;simp[fy.1 n,c]
 simp only[norm_mul,norm_pow,Pg];calc _=‖p Y j‖*(((2:Real)^k*(‖z U j‖^k*‖Ph j x-1‖))*(‖c S j‖*(#X*‖p X<|-j‖))):=JR
  _<=_:=by rw[H];exact(mul_le_of_le_one_left bP<|CL ..).t<|mul_le_mul_of_nonneg_right (by
   let e:‖z U j‖<=‖p U j‖:=by rw[z,norm_mul];exact mul_le_of_le_one_right bP<|CL ..
   rcases le_total (1/2:Real) _ with H|H;rw[mul_left_comm];exact((mul_le_of_le_one_left bP (pow_le_one₀ bP<|e.t<|CL ..)).trans (h j H)).t hN;rw[<-mul_assoc,<-mul_pow];exact(mul_le_of_le_one_left bP<|pow_le_one₀ bP XL).t<|(norm_sub_le ..).t<|by simp;norm_num) bP:#X*(2:Real)^k*‖c S j*p Y j*p X (-j)*z U j^k*(Ph j (-x)-1)‖<=2*(‖c S j‖*‖c X<|-j‖));rw[<-VF,<-VF] at H;apply le_of_mul_le_mul_left _ (by exact_mod_cast Nf<|NeZero.ne N:(0:Real)<N);linarith only[((mul_le_mul_of_nonneg_left V bP).t H).t<|mul_le_mul_of_nonneg_left (by rw[mul_add,<-eG,<-eG,<-sS];exact ft λj _=>by rw[aJ,Gj];let l:=‖c X j‖;linarith[sq_nonneg<|‖c S j‖-l,sq_nonneg ‖c S j‖,sq_nonneg l]:_<=(N:Real)*(#S+(#X:Real))) hN]
omit [NeZero N] in
abbrev ma(f:500<=r)(c:Rc X C<|r^3) g:=(by let h:(#S:Real)<=2*#C:=Qh g;let V:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hN:(1:Real)<=2) (by have:=nA (r^3) f;grind[Nat.one_le_pow]:10+r^3<=r^4)) (bP:(0:Real)<=#X);rw[pow_add] at V;linarith[h,(by exact_mod_cast w c.sub:(#X:Real)<=#C),V,c.lr,(bP:0<=(#C:Real))]:200*((#S:Real)+#X)<=#X*(2:Real)^(r^4))
abbrev IE{z}H(h:b*#A<=𝔼 w∈W,rK A (w+z)):=show∃t,#W*b<=HT W A t by simp[rK,i,Ax]at h;let⟨x,_,c⟩:=nx H (by rwa[vg H,mul_comm]:b<=𝔼 x∈A,𝔼 w∈W,ik A (x+(w+z)));refine⟨x+z,?_⟩;by_cases d:(n0 W);rw[i];rw[vg d]at c;grind[add_left_comm,nN];simp[i,fy.1 d]
abbrev gG(h:Wn A B a)o G d(i:∀w∈W,96/100<=𝔼 x∈X,𝔼 y∈Y,ik (pP A C D t<|a*#A) (x+w-y)):=let V:=a*#A;(by
 let c(z:ZMod N):13/10*V*ik (pP A C D t V) z<=rK A (z+t):=by
  rw[ik];split;next f=>rw[mul_one];exact(Qk f).2
  rw[MZ];exact Hn ..
 let e:6/5*a*#A<=𝔼 w∈W,𝔼 x∈X,𝔼 y∈Y,rK A (w+(x-y+t)):=Rx d λw H=>le_trans (b:=13/10*V*(96/100)) (Yk h.lr)<|(mul_le_mul_of_nonneg_left (i w H)<|Yk h.lr).t<|by rw[jx];refine Vx λx _=>?_;rw[jx];exact Vx λy _=>(show w+(x-y+t)=x+w-y+t by abel)▸c _
 rw[ux]at e;let⟨x,_,e⟩:=nx o e;rw[ux]at e;let⟨y,_,e⟩:=nx G e;apply IE _ e;by_contra g;let l:=h.lr;rw[fy.1 g]at l;norm_num at l:∃z,#W*(6/5*a)<=HT W A z)
variable{V:Finset<|ZMod N}
abbrev bm h L M(O:∀x∈C,∀y∈D,∀d∈C,∀m∈D,EG B (#A/100)<|x+y-(d+m))v(F:∀x∈C,∀y∈D,∀d∈C,∀m∈D,∀z∈S,z-(x+y-(d+m))∈T)q f K(G:1<=2*2^r*a)(p:(#(B-D):Real)<=2*#B)Q(Z:#(D+V)<=2*#D)(J:#(C-D)<=2*#C)(n:#(C-D+D)<=2*#C):=(let⟨t,X,Y,i,o,P⟩:=Qf h L M O v F q f K G p;let l:(pP A C D t<|a*#A)⊆C-D:=YD;let⟨U,H,R⟩:=Qi f i o Q ((fc<|uu l<|Subset.refl D).t n) Z;⟨U,H,λW c g=>gG (t:=t) (C:=C) (D:=D) h i.lv o.lv c λw e=>(let j:=pP A C D t<|a*↑(#A);let s:=f;let u:=(fc l).t J;let E:=H.lv;let I:=g w e;by
 let f:=oh X<|fq j Y;let g:=wK U (r^4) f;let o:99/100<=f 0:=by simpa[f,oh,fq]using P
 let l(t):|g t-f t|<=1/100:=((let k:=r^4;show|wK U k f t-f t|<=k*(4*TF r)by induction k generalizing t with
  |zero=>simp[wK]|succ k n=>rw[show wK U (k+1) f t-f t=𝔼 y∈U,𝔼 i∈U,(wK U k f (t+(y-i))-f t)by simp[wK,Xx,Wx E],KY,add_mul,one_mul];exact(Aa ..).t<|vx E λy c=>(Aa ..).t<|vx E λi Z=>(abs_sub_le _ (f<|t+(y-i)) _).t<|add_le_add (n _)<|R t y c i Z)).t (by let P:(500:Real)<=r:=Qh s;rw[TF];push_cast;field_simp;nlinarith);change 96/100<=f w;linarith only[o,(Xm<|l w).2,(Xm<|l 0).1,(Xm<|show let f:=wK U (r^4)<|oh X<|fq j Y
  |f w-f 0|<=1/100 by intro f;let g:=i.lv;apply le_of_mul_le_mul_left _ (bP:(0:Real)<#X*(2:Real)^(r^4));exact(SF I X Y j).t<|Yk<|ma s i u).1])⟩:∃U,Rc U V (r^20)/\∀W:Finset<|ZMod N,(n0 W)->(∀w∈W,FX U (r^4) w)->∃z,#W*(6/5*a)<=HT W A z)
end AO
namespace MH
variable{N:Nat}[NeZero N]{B S U:Finset<|ZMod N}{x y t j:ZMod N}{r k m n:Nat}{a b J:Real}{Y:Type}{I:Finset Y}
open BL Gg Hy AO
lemma Rm B(f:ZMod N->Complex):∑z,(ik B z:Complex)*f z=∑z∈B,f z:=by simp[ik,apply_ite _,CW,Complex.ofReal_zero,ite_mul,one_mul,Mz,Om]
def coeff B(f:ZMod N->Real)j:=∑z∈B,(f z:Complex)*Ph j z
theorem Xl(o:EG B J y)f(h:0<=a)(H:∀z,|f z|<=a)(i:∀z,|f (z+y)-f z|<=b)j:‖Ph j y-1‖*‖coeff B f j‖<=#B*b+2*J*a:=let g(z:ZMod N):=(f z:Complex)*Ph j z;let d:∀z,‖g z‖<=a:=QA;let X:=Equiv.addRight y;let e:‖(∑z∈B,g (z+y))-∑z∈B,g z‖<=2*J*a:=(by
 rw[(by rw[<-Rm];exact(qU X<|λz=>(ik B z:Complex)*g z).s:(∑z∈B,g z)=∑z,(ik B<|z+y:Complex)*g (z+y)),<-Rm,<-ji];apply(norm_sum_le ..).t;apply le_trans _<|mul_le_mul_of_nonneg_right (by
  let H(z:ZMod N):|ik B z-ik B (z+y)|=ik B z+ik B (z+y)-2*(ik B z*ik B (z+y)):=by unfold ik;split<;>split<;>norm_num
  let e:∑z,ik B (z+y)=#B:=(qU X<|ik B).t<|uk B;simp_rw[H];rw[ji,sS,e,uk,<-T];rw[EG,rK,BL.HT,dO]at o;exact Yk o:(∑z,|ik B z-ik B (z+y)|)<=_) h;rw[Zl];refine ft λz _=>?_;rw[<-sub_mul,norm_mul,<-VC,cr,Jq];exact mul_le_mul_of_nonneg_left (d _) bP);by rw[<-norm_mul,sub_mul,one_mul];exact(norm_sub_le_norm_sub_add_norm_sub _ (∑z∈B,g (z+y)) _).t (add_le_add (by
 rw[coeff,T,<-ji];apply(norm_sum_le ..).t;let l(z:ZMod N):‖Ph j y*((f z:Complex)*Ph j z)-g (z+y)‖<=b:=by rw[(by rw[pA];ring:Ph j y*((f z:Complex)*Ph j z)=(f z:Complex)*Ph j (z+y)),<-sub_mul,norm_mul,pN,mul_one,<-VC,cr,Jq,abs_sub_comm];exact i _
 simpa using ft<|λz _=>l z) e)
def u U(j x:ZMod N):=(conj (p U j)*Ph j x).re
def FO U(j x:ZMod N):=1+u U j x/16
lemma oB U(j x:ZMod N):|u U j x|<=1:=(Hx _).t<|by rw[norm_mul,Gj,pN,mul_one];exact CL ..
lemma fN U(j x:ZMod N):0<FO U j x/\FO U j x<=2:=by grind[FO,oB]
def Im(S:Finset<|ZMod N)J x:=∀j∈S,‖Ph j x-1‖<=J
structure SX(U B S:Finset<|ZMod N)(J:Real)(m:Nat)(f:ZMod N->Real):Prop where
 iE:#S<=m
 pos:∀x,0<f x
 kt:∀x,|f x|<=(2:Real)^m
 X:∀y,Im S J y->∀z,|f (z+y)-f z|<=(4:Real)^m*J
 e:∑x∈B,f x<=(m+1:Real)*#B hH:(m:Real)/128<=𝔼 x∈U,VR (f x)
theorem ET{f:ZMod N->Real}(h:SX U B S J m f)(o:(n0 U))(e:0<=J)(l:(2:Real)^k*(4*4^m*J)<=1)(d:EG B (#B*J) y)(w:Im S J y)(i:1/2<=‖p U j‖)(H:1<(2:Real)^k*‖Ph j y-1‖):SX U B (nI j S) J (m+1)<|λx=>f x*FO U j x:=by
 refine⟨(je ..).t<|XN h.iE,λx=>mul_pos (h.pos x) (fN U j x).1,λx=>by rw[abs_mul,abs_of_pos (fN U j x).1,pow_succ];exact mul_le_mul (h.kt x) (fN U j x).2 (fN U j x).1.le bP,?_,?_,?_⟩;intro z Z x;let a:=e;let b:=h.kt;let e:=fN U j<|x+z;have h:=mul_le_mul ((h.X z<|λ_ M=>Z _<|Yt M) x) ((abs_of_pos e.1).trans_le e.2) (abs_nonneg _) bP;let X:=FO U j<|x+z;let H:=mul_le_mul (b x) ((show|X-FO U j x|<=J by
  let e:|u U j (x+z)-u U j x|<=J:=by unfold u;rw[<-Nx,<-mul_sub];apply(Hx _).t;rw[norm_mul,Gj,pA,<-mul_sub_one,norm_mul,pN,one_mul];exact(mul_le_of_le_one_left (norm_nonneg _)<|CL ..).t<|Z j<|Yr _ _
  grind[FO,Ph])) (abs_nonneg _) bP;rw[<-abs_mul] at h H;let g:=(abs_add_le ..).t<|add_le_add h H;rw[(JR:(f (x+z)-f x)*X+f x*(X-FO U j x)=f (x+z)*X-f x*FO U j x)] at g;apply g.t;rw[pow_succ];exact YA (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hN hN _:(2:Real)^m<=4^m) a)<|(bP:(0:Real)<=4^m*J);push_cast;linarith only[h.e,(show ∑x∈B,f x*FO U j x<=(∑x∈B,f x)+#B by
   let Z:=∑x∈B,f x*u U j x;let h:Z<=#B:=by rw[(show Z=(conj _*coeff B f j).re by rw[coeff,T,Complex.re_sum];refine nN rfl λx _=>?_;unfold u;rw[<-Complex.re_ofReal_mul,mul_left_comm])];apply(le_abs_self _).t<|(Hx _).t ?_;rw[norm_mul,Gj];exact(mul_le_of_le_one_left bP<|CL ..).t<|let V:(2:Real)^m<=4^m:=pow_le_pow_left₀ hN hN _;le_trans (le_trans (le_mul_of_one_le_left (norm_nonneg _) H.le)<|(by rw[mul_assoc];exact mul_le_mul_of_nonneg_left (by apply(Xl d f bP h.kt (h.X y w) j).t;linarith only[(mul_le_mul_of_nonneg_left V (bP:0<=#B*J)),(bP:(0:Real)<=#B*J*4^m)]) bP:_<=2^k*(#B*(4*4^m*J))))<|by rw[mul_left_comm];exact mul_le_of_le_one_right bP l
   simp[FO,mul_add,mul_one,<-mul_div_assoc,sS,<-xv];linarith[(ZS:(0:Real)<=#B)])];let g (x:ZMod N):=ZR (h.pos x).ne' (fN U j x).1.ne';simp_rw[g,Yx,KY];linarith only[h.hH,(by apply le_trans _<|Vx λx _=>(show u U j x/16-1/128<=VR (FO U j x) by let e:=oB U j x;apply le_trans _<|Lw (by rw[abs_div,abs_of_pos (hN:(0:Real)<16)];linarith);exact Yk<|(sq_le_sq.2<|e.t<|le_abs_self _));simp_rw[div_eq_mul_inv,Xx,<-UK,Wx o];linarith only[(show 1/4<=𝔼 x∈U,u U j x by unfold u;rw[<-Complex.re_expect,<-jx,show(𝔼 x∈U,Ph j x)=p U j from rfl,Complex.conj_mul',<-kR,YC];nlinarith)]:1/128<=𝔼 x∈U,VR (FO U j x))]
abbrev vo{f:Y->Real}d(H:∀i,0<f i)(h:0<a)(g:∑i∈I,f i<=#I*a):=(let e(i:Y):VR (f i)<=f i/a-1+VR a:=by let c:=rS<|div_pos (H i) h;grind[gV]
 by rw[Kv,div_le_iff₀ bP];apply(ft λi _=>e i).t;rw[sS,ji,<-xv,Fq,Fq,nsmul_eq_mul,nsmul_eq_mul];linarith[(div_le_iff₀ h).2 g]:𝔼 i∈I,VR (f i)<=VR a)
def wt(m:Nat):Real:=((2:Real)^m)⁻¹
lemma wP m:0<wt m:=by rw[wt];simp
lemma WL m:wt m<=1:=inv_le_one_of_one_le₀<|one_le_pow₀ ZS
theorem wa{m n}(h:m<=n):wt n<=wt m:=by unfold wt;exact XB
lemma logTwoBound : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at h
  exact h
lemma logShiftBound (b : ℕ) : Real.log (b+1) ≤ b/512 + 9 := by
  have h := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < (b+1)/2^9)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at h
  norm_num at h
  linarith only [h,logTwoBound]
lemma et(g:500<=r)(i:Rc U B<|r^20):∃S:Finset<|ZMod N,#S<=r^21/\∀y,EG B (#B*wt (r^24)) y->Im S (wt<|r^24) y->FX U (r^4) y:=by
 by_contra z;let o:∀m≤r^21,∃S f,SX U B S _ m f:=λm M=>by induction m with
  |zero=>exact⟨_,_,(show SX U B ∅ (wt<|r^24) 0<|λ_=>1by constructor<;>simp[(wP _).le])⟩
  |succ m p=>let⟨S,f,h⟩:=p XO;let e:¬∀y,EG B _ y->Im S _ y->FX U (r^4) y:=λl=>z ⟨S,h.iE.t XO,l⟩;unfold FX at e;push Not at e;let⟨y,d,v,j,w,H⟩:=e;exact⟨_,_,ET h i.lv (wP _).le (by let W:=pow_le_pow_right₀ (hN:(1:Real)<=2) (let e:r^4<=r^21:=NW XO XD;let c:r^22<=r^24:=NW XO XD;jN:r^4+(2+2*m)<=r^24);rw[pow_add,pow_add,pow_mul 2 2 m]at W;rw[wt,<-mul_assoc,<-div_eq_mul_inv,div_le_one bP];norm_num at W⊢;exact W) d v w H⟩
 let⟨S,f,h⟩:=o _ le_rfl;let V:=(let a:=r^20;let b:=r^21;show(b:Real)/128<=b/512+9+a by apply(h.hH.t<|vo i.lv h.pos bP (by exact((Zg (f:=f) i.sub<|λz _ _=>(h.pos z).le).t h.e).t<|(mul_le_mul_of_nonneg_left i.lr bP).tq JR:_<=#U*((b+1:Real)*2^a))).t;rw[ZR bP bP,YR];exact add_le_add (logShiftBound b)<|mul_le_of_le_one_right bP<|logTwoBound);push_cast at V;let c:(500:Real)<=r:=Qh g;exact YY V ((c.t<|XB:(500:Real)<=(r:Real)^20))<|mul_le_mul_of_nonneg_right c (bP:(0:Real)<=r^20)
end MH
namespace Oc
variable{N:Nat}[NeZero N]{B C S T:Finset<|ZMod N}{x y t j:ZMod N}{r k m n:Nat}{a b u v:Real}
open BL Gg Hy AO MH
def U(S:Finset<|ZMod N)a:=l (Im S a) JZ
lemma mb:x∈U S a↔Im S a x:=by simp[U]
theorem zero(S:Finset<|ZMod N)(h:0<=a):0∈U S a:=mb.2 λ_ _=>YM h
theorem lv(S:Finset<|ZMod N)(h:0<=a):(n0<|U S a):=ZG _<|zero S h
abbrev neg H:=(mb.2 λj h=>by rw[Pg];exact mb.1 H j h:-x∈U S a)
abbrev add H c:=(mb.2 λj h=>let Z:=Ph j x;by rw[pA,(JR:Z*Ph j y-1=Z*(Ph j y-1)+(Z-1))];apply(norm_add_le ..).t;rw[norm_mul,pN,one_mul,add_comm];exact add_le_add (mb.1 H _ h)<|mb.1 c _ h:x+y∈U S (a+b))
abbrev sub h H:=(by rw[sub_eq_add_neg];exact add h<|neg H:x-y∈U S (a+b))
lemma mono(h:a<=b):U S a⊆U S b:=λ_ c=>mb.2 λj H=>(mb.1 c j H).t h
theorem Hw(h:S⊆T):U T a⊆U S a:=λ_ c=>mb.2 λj H=>mb.1 c j<|h H
def cV m(u:Real):Fin<|2^(m+4):=⟨⌊(u+1)*2^(m+2)⌋₊% 2^(m+4),XO⟩
theorem ID(h:|u|<=1)m:((cV m u).1:Real)<=(u+1)*2^(m+2)/\(u+1)*2^(m+2)<((cV m u).1:Real)+1:=by let⟨e,H⟩:=Xm h;let g:0<=u+1:=XL;simp[cV,Nat.mod_eq_of_lt (by rw[Nat.floor_lt XB,pow_add,pow_add];grind[mul_le_mul_of_nonneg_right H (ZS:(0:Real)<=2^m),(ZS:(0:Real)<2^m)]:⌊(u+1)*2^(m+2)⌋₊<2^(m+4))];exact⟨QN XB,Nz _⟩
lemma mS(H:|u|<=1)(V:|v|<=1)(h:cV m u=cV m v):|u-v|<=wt m/2:=by let⟨a,b⟩:=ID H m;let⟨c,d⟩:=ID V m;rw[h,pow_add (2:Real)]at a b;rw[pow_add (2:Real)]at c d;rw[wt,<-one_div,div_div,le_div_iff₀ ZS,<-abs_of_pos (ZS:0<(2:Real)^m*2),<-abs_mul,abs_le];constructor<;>linarith
def gd(S:Finset<|ZMod N)m(x:ZMod N):S->Fin (2^(m+4))×Fin (2^(m+4)):=λj=>(cV m (Ph j x).re,cV m (Ph j x).im)
theorem vm(S:Finset<|ZMod N)m:N<=#(U S<|wt m)*2^((m+4)*2*#S):=by let e:=fB (f:=gd S m) JZ #(U S<|wt m) (λb g=>by obtain⟨y,_,rfl⟩:=QJ g;exact Fo (λz=>z-y) (λz Z=>mb.2 λj c=>let e:=Prod.mk.inj<|congrFun ((Qk Z).2) ⟨j,c⟩;let H(z:ZMod N):|(Ph j z).re|<=1:=(Hx _).tq ZS;let i(z:ZMod N):|(Ph j z).im|<=1:=(Ox _).tq ZS;by rw[(λj x y=>(by rw[<-one_mul ‖Ph j (x-y)-1‖,<-pN j y,<-norm_mul,mul_sub,mul_one,<-pA,add_sub_cancel]:‖Ph j (x-y)-1‖=_))];apply(Jx _).t;exact(add_le_add (mS (H _) (H _) e.1)<|mS (i _) (i _) e.2).tq JR) ZS);rw[Yv,ZMod.card]at e;apply e.t;apply NU;apply(QU _).t;rw[yF,Zy,yf,Xy,pow_mul 2<|(m+4)*2,pow_mul 2<|m+4,pow_two]
lemma bg(h:wt m<=a)(H:#S<=n)(M:m<=k):N<=#(U S a)*2^((k+4)*2*n):=(vm S m).t<|NB (w<|mono h) XB
structure rg(S B:Finset<|ZMod N)(r m:Nat):Prop where
 lower:U S (wt m)⊆B
 Ur:B⊆U S (2*wt m)
 f:∀x∈B,-x∈B
 X:(#(B+U S (wt<|m+r^28)):Real)<=#B*(1+wt (r^24))
theorem ee(w:500<=r)(M:m<=r^40)(G:#S<=r^30):∃B,rg S B r m:=by
 let d:=wt<|m+r^28;let t(i:Nat):=wt m+i*d;let f(i:Nat):=(#(U S<|t i):Real);let n:=2^(r^28);have g:t 0=wt m:=by simp[t]
 have o:(n:Real)*d=wt m:=by unfold n d wt;push_cast;rw[pow_add];field_simp
 have l:f n<f 0*(1+wt (r^24))^n:=by rw[(by unfold f;rw[g]:f 0=(#(U S<|wt m):Real))];apply((by unfold f;exact_mod_cast(QU _).tq hN:f n<=(N:Real)).t<|show(N:Real)<=#(U S<|wt m)*(2:Real)^((m+4)*2*#S)by exact_mod_cast vm S m).tl;exact mul_lt_mul_of_pos_left (by
   let h:(2:Real)<=(1+wt (r^24))^(2^(r^24)):=by let e:=one_add_mul_le_pow (show-2<=wt (r^24)by linarith[wP<|r^24])<|2^(r^24);unfold wt at e⊢;push_cast at e;rw[mul_inv_cancel₀ bP]at e;linarith
   calc _<(2:Real)^((m+4)*2*(#S)+1):=pow_lt_pow_right₀ hN XO
    _<=_:=by apply le_trans _<|pow_le_pow_right₀ (le_add_of_nonneg_right (wP _).le) (show 2^(r^24)*((m+4)*2*(#S)+1)<=2^(r^28)by
     let h:r^24+(3+r*70)<=r^28:=by nlinarith only[w,(le_self_pow₀ XO XD:r<=r^24),(NW XO XD:r^25<=r^28),nA (r^24) w]
     apply le_trans _<|NW (XD:0<2) h;rw[pow_add,pow_add,pow_mul 2 r];exact XZ<|(by let g:4<=r^40:=(XO:4<=r).t<|le_self_pow₀ XO XD;nlinarith only[(Nat.one_le_pow _ _ XO:1<=r^70),(NB (XO:m+4<=2*r^40) G)]:(m+4)*2*(#S)+1<=8*r^70).t<|NU 8<|ZQ Yw.le);rw[pow_mul];exact pow_le_pow_left₀ hN h _)<|by exact_mod_cast(lv S (wP m).le).card_pos
 let⟨i,p,h⟩:∃i<n,f (i+1)<=f i*(1+wt (r^24)):=(by
  by_contra! h;let e:∀i≤n,f 0*(1+wt (r^24))^i<=f i:=λi p=>by induction i with
   |zero=>simp|succ i A=>rw[pow_succ,<-mul_assoc];exact(mul_le_mul_of_nonneg_right (A XO)<|Yk<|wP<|r^24).t (h i p).le
  exact QG);have e:0<d:=wP _;refine⟨U S<|t i,mono<|le_add_of_nonneg_right bP,mono<|by unfold t;exact YA o<|(mul_le_mul_of_nonneg_right (show(i:Real)<=n by exact Qh p.le) e.le),λ_ c=>neg c,?_⟩;apply le_trans _ h;exact IW.2<|fc λz q=>by obtain⟨x,c,y,Z,rfl⟩:=CF.1 q;rw[(by unfold t;push_cast;ring:t (i+1)=t i+d)];exact add c Z
def rV r m:=wt<|m+r^28
def o(S:Finset<|ZMod N)r m:=U S<|rV r m/16
def Oe(S B:Finset<|ZMod N)r m:=B+U S (rV r m)
namespace rg
theorem Nd(f:rg S B r n)(H:500<=r)(h:m+r^30<=n)(c:T⊆S):B⊆o T r m:=λ_ e=>Hw c<|mono (let w:r^28+5<=r^30:=by let e:1<=r^28:=Nat.one_le_pow _ _ XO;nlinarith[nA (r^28) H]
 (mul_le_mul_of_nonneg_left (wa (XO:m+r^28+5<=n)) bP).t<|by unfold rV wt;exact le_of_eq JR)<|f.Ur e
lemma nonempty(h:rg S B r m):(n0 B):=ZG _<|h.lower<|zero _ (wP _).le
theorem EL(_c:rg S B r m):B⊆Oe S B r m:=λ_ h=>CF.2 ⟨_,h,_,zero S (wP _).le,add_zero _⟩
lemma g(h:rg S B r m):#(Oe S B r m)<=2*#B:=by let e:=h.X.t<|mul_le_mul_of_nonneg_left (by linarith[WL<|r^24]:(1:Real)+wt (r^24)<=2) ZS;rw[mul_comm _ 2]at e;exact Qh e
abbrev e(H:rg S B r m)h:=(eY H.EL (λz Z=>CF.2 ⟨_,Z,_,h,rfl⟩)<|H.X.tq JR:EG B (#B*wt (r^24)) y)
end rg
lemma rP r m:0<rV r m:=wP _
abbrev tY(h:x∈o S r m):=mono (Yk<|rP r m:rV r m/16<=rV r m) h
abbrev Ty(h:x∈o S r m):=let Z:=rV r m;mono (Yk<|rP r m:Z/16+Z/16<=Z)<|add h h
theorem tF(c:x∈o S r m)(e:y∈o S r m)(h:j∈o S r m)(H:t∈o S r m):x+y-(j+t)∈U S (rV r m/2):=mono (Yk<|rP r m)<|sub (add c e)<|add h H
lemma uM(g:rg S B r m)(H:C⊆o S r m):#(B+C)<=2*#B/\#(B-C)<=2*#B/\#(B-C+C)<=2*#B:=let Z:=rV r m;⟨le_trans (w<|uu (Subset.refl _)<|λ_ h=>tY<|H h) g.g,le_trans (w<|by intro x h;obtain⟨a,e,b,g,rfl⟩:=Ib.1 h;exact CF.2 ⟨_,e,_,neg<|tY<|H g,QG⟩) g.g,le_trans (w<|by intro x h;obtain⟨_,V,c,f,rfl⟩:=CF.1 h;obtain⟨a,e,b,g,rfl⟩:=Ib.1 V;exact CF.2 ⟨_,e,_,(mono (by linarith[rP r m]:Z/16+Z/16<=Z)<|sub (H f)<|H g),by abel⟩) g.g⟩
end Oc
namespace uI
variable{N:Nat}[NeZero N]{A B C D S T U:Finset<|ZMod N}{x y t:ZMod N}{r m n:Nat}{a b I:Real}
open BL Gg Hy AO MH Oc
def uT(B A:Finset<|ZMod N)t:={x∈B|x+t∈A}
lemma cz A B(x:ZMod N):(#(uT B A x):Real)=HT B A x:=(k ..).s
omit [NeZero N] in
lemma ue(H:ThreeAPFree (A:Set<|ZMod N)) B t:ThreeAPFree (uT B A t:Set<|ZMod N):=λx c y f z Z h=>add_right_cancel<|H (Qk c).2 (Qk f).2 (Qk Z).2<|by grind[add_add_add_comm]
def X(A:Finset<|ZMod N):=l (λx:ZMod N=>x+x∈A) JZ
lemma Mh:x∈X A↔x+x∈A:=by simp[X]
theorem dQ(H:Odd N):Function.Bijective<|λx:ZMod N=>x+x:=by
 let c:=by simpa using(ZMod.isUnit_iff_coprime 2 N).2<|Nat.coprime_two_left.2 H
 exact Function.Injective.bijective_of_finite<|λ_ _ h=>c.mul_right_inj.1<|by simpa[two_mul]using h
lemma Y(H:Odd N)(A:Finset<|ZMod N):#(X A)=#A:=card_bij _ (λ_ c=>Mh.1 c) (λ_ _ _ _ h=>(dQ H).1 h) λy e=>let⟨x,h⟩:=(dQ H).2 y;by change x+x=y at h;exact⟨x,Mh.2 QG,h⟩
theorem He(h:Odd N)(e:EG B I<|x+x):EG (X B) I x:=by rwa[EG,rK,<-cz,(by ext z;simp[uT,FN,Mh,show z+x+(z+x)=z+z+(x+x)by abel]:uT (X B) (X B) x=X (uT B B<|x+x)),Y h,Y h,cz]
def de A B(t:ZMod N):=𝔼 x∈B,ik A (x+t)
lemma dM A B(t:ZMod N):de A B t*#B=HT B A t:=by by_cases h:(n0 B);rw[i,de,Kv,div_mul_cancel₀ _ bP];simp[fy.1 h,de,i]
abbrev MK(e:rg S B r m)(h:A⊆B)(H:a*#B<=(#A:Real))c(f:C⊆o S r m):=(by unfold de;rw[ux];apply Rx c;intro x g;rw[vg e.nonempty];simp_rw[add_comm x];rw[<-i];linarith[(Ea (e.e<|tY<|f g) h),H]:a-wt (r^24)<=𝔼 z∈B,de A C z)
lemma pos(h:1<=(2:Real)^r*a):0<a:=pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one h) ZS
lemma EP(c:500<=r)(h:1<=(2:Real)^r*a):wt (r^24)<=a/1000:=by apply(wa (let H:r^2<=r^24:=NW XO ZS;jN:r+10<=r^24)).t;rw[wt,pow_add];field_simp;linarith[h,pos h]
theorem exponent(h:500<=r):4*r+(r^40+4)*2*r^30<=r^100:=by nlinarith[(le_self_pow₀ XO ZS:r<=r^70),(NW XO ZS:r^71<=r^100),nA (r^30)<|(XO:4<=r).t XB,nA (r^70) h]
lemma Df(h:1<=(2:Real)^r*a)(H:98/100*a<=b):1<=2*2^r*b:=YA h<|mul_le_mul_of_nonneg_left H (ZS:(0:Real)<=2^r)
theorem oM(H:1<=(2:Real)^r*a)(h:98/100*a<=de A B t)(c:rg S B r m):(#(Oe S B r m):Real)<=8*2^r*#(uT B A t):=by rw[cz,<-dM];linarith only[(Qh c.g:(#(Oe S B r m):Real)<=2*#B),mul_le_mul_of_nonneg_right (Df H h) (bP:(0:Real)<=#B),(ZS:(0:Real)<=#B)]
section
variable{E V:Finset<|ZMod N}
abbrev rZ(H:500<=r)(o:Odd N)(g:1<=(2:Real)^r*a)(K:ThreeAPFree (A:Set<|ZMod N))(h:98/100*a<=de A B t)(J:98/100*a<=de A E t)(P:(2:Real)^(4*r)<=#B)(k:rg S B r<|m+r^30)(l:rg S E r<|m+2*r^30)(i:rg S C r<|m+3*r^30)(f:rg S D r<|m+4*r^30)(v:rg S V r<|m+5*r^30):=by let R:=Subset.refl S;let p:=f.Nd H (m:=m+r^30) XO R;let u:=i.Nd H (m:=m+2*r^30) XO R;let F:=f.Nd H (m:=m+2*r^30) XO R;let c:(#B:Real)*wt (r^24)<=#(X<|uT B A t)/100:=(by rw[Y o,cz,<-dM];grind[mul_le_mul_of_nonneg_right (by linarith[pos g,EP H g,h]:wt (r^24)<=de A B t/100) (ZS:0<=(#B:Real))]);let e:=uM i<|f.Nd H (m:=m+3*r^30) XO R;exact bm (by let f:de A B t*#B=(#(uT B A t):Real):=(dM ..).t (cz ..).s;constructor;exact λ_ H=>Mh.2 (Qk<|Mh.1 H).1;intro x H;apply Mh.2;rw[<-neg_add];exact k.f _<|Mh.1 H;exact YA (pos g) h;rwa[Y o,Y o];rw[Y o,<-f];let i:=P;let P:(400:Real)<=(2:Real)^(r*2):=le_trans hN<|pow_le_pow_right₀ (hN:(1:Real)<=2) (XO:10<=r*2);rw[(XO:4*r=r*2+r*2),pow_add,pow_mul] at i;rw[pow_mul] at P;apply le_trans _<|mul_le_mul_of_nonneg_left i (sq_nonneg<|de A B t)|>.trans_eq JR;nlinarith only[mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hN (Df g h) 2) (bP:0<=((2:Real)^r)^2),P]) i.nonempty f.nonempty (λ_ M _ O _ G _ L=>let d:=i.Nd H (m:=m+r^30) XO R;let Z:=rV r<|m+r^30;let V:=tF (d M) (p O) (d G)<|p L;He o<|(k.e<|mono (XL:Z/2+Z/2<=Z)<|Oc.add V V).mono c) (by exact λz Z=>⟨(let b:=Z;vi.2<|let e (y:ZMod N)(c:y∈X (uT B A t))(Z:z-y∈X (uT B A t)):y+y=z:=add_right_cancel<|K (Qk<|Mh.1 c).2 (Qk b).2 (Qk<|Mh.1 Z).2 (by abel);λy c z Z=>(dQ o).1<|(e y (Qk c).1 (Qk c).2).t (e z (Qk Z).1 (Qk Z).2).s),He o<|(k.e<|Ty<|(l.Nd H (m:=m+r^30) XO R) QG).mono c⟩) (λ_ M _ O _ G _ L _ Z=>let d:=m+2*r^30;CF.2 ⟨_,((Qk Z).1),_,Oc.neg<|mono (Yk<|rP r d)<|tF (u M) (F O) (u G)<|F L,(sub_eq_add_neg ..).s⟩) (l.nonempty.mono l.EL) H (oM g J l) (Df g h) (let h:=w (by intro x f;obtain⟨z,Z,y,g,rfl⟩:=Ib.1 f;exact Mh.2<|CF.2 ⟨_,Mh.1 Z,_,Oc.neg<|Ty<|p g,by abel⟩:X B-D⊆_);by rw[Y o] at h⊢;exact_mod_cast h.t k.g) v.nonempty (uM f<|v.Nd H (m:=m+4*r^30) XO R).1 e.2.1 e.2.2
end
def GI(S:Finset<|ZMod N)r m a:=∃(T B A:Finset<|ZMod N)(n:Nat),#T<=#S+r^21/\n<=m+6*r^30/\rg T B r n/\A⊆B/\ThreeAPFree (A:Set<|ZMod N)/\101/100*a*#B<=(#A:Real)
abbrev gO e(c:#T<=#S+r^21)(H:n<=m+6*r^30)f(h:101/100*a*#B<=HT B A t):=show GI S r m a from⟨_,_,uT B A t,_,c,H,e,YD,ue f ..,h.tq (cz A B t).s⟩
theorem iK(h:500<=r)(Z:Odd N)(X:2^(r^100)<=N)(u:#S+r^21<=r^30)(Q:m+6*r^30<=r^40)(o:rg S U r m)(g:ThreeAPFree (A:Set<|ZMod N))(e:A⊆U)(l:1<=(2:Real)^r*a)(O:a*#U<=(#A:Real)):GI S r m a:=by let c(i:Nat)(P:i<=5):∃B,rg S B r<|m+i*r^30:=ee h ((Nj (Zj<|P.t (XD:5<=6)) _).t Q) XO;let⟨B,p⟩:=c 1 XD;rw[one_mul]at p;let⟨E,f⟩:=c 2 XD;rcases(let d:=de A B;let j:=de A E;let n:=EP h l;show(∃z,101/100*a<=d z)\/(∃z,101/100*a<=j z)\/∃z,98/100*a<=d z/\98/100*a<=j z by let⟨z,_,Z⟩:=nx o.nonempty (show 2*(a-(wt<|r^24))<=𝔼 z∈U,(d z+j z)by rw[Yx,two_mul];exact add_le_add (MK o e O p.nonempty<|p.Nd h le_rfl<|Subset.refl _)<|MK o e O f.nonempty<|f.Nd h XO<|Subset.refl _);grind)with⟨x,H⟩|⟨x,H⟩|⟨x,H,G⟩;exact gO p XO XO g<|(mul_le_mul_of_nonneg_right H bP).tq<|dM ..;exact gO f XO XO g<|(mul_le_mul_of_nonneg_right H bP).tq<|dM ..;let⟨C,F⟩:=c 3 XD;let⟨D,J⟩:=c 4 XD;let⟨V,L⟩:=c 5 XD;let⟨Y,v,q⟩:=rZ h Z l g H G ((by let h:=(NW (XD:0<2)<|exponent h).t<|X.t<|(bg ZS (XO:#S<=r^30) (XO:(m+r^30)<=r^40)).t<|Zj<|fc p.lower;rw[pow_add] at h;exact_mod_cast le_of_mul_le_mul_right h bP)) p f F J L;let b:=m+5*r^30;let d:b+r^30<=r^40:=XO;let⟨T,W,k,M,w⟩:∃T W,#T<=#S+r^21/\rg T W r (b+r^30)/\∀x∈W,FX Y (r^4) x:=(let⟨R,f,i⟩:=et h v;have H:=(cu S R).t<|Nj f _;let⟨W,q⟩:=ee h d<|H.t u;⟨_,_,H,q,λx e=>i x (L.e<|tY<|q.Nd h le_rfl (iB (s₁:=S) (s₂:=R)) e)<|mb.1<|mono (wa<|by let v:r^24<=r^28:=NW XO XD;omega)<|tY<|q.Nd h le_rfl (jh (s₁:=S) (s₂:=R)) e⟩);let⟨z,K⟩:=q W M.nonempty w;refine gO M k XO (let d:=Z;let j:=ue g B x;λx e y f z Z h=>(dQ d).1<|j (Mh.1 e) (Mh.1 f) (Mh.1 Z)<|by rw[add_add_add_comm,h]) (t:=z) ?_;exact(mul_comm _ (#W:Real))▸(mul_le_mul_of_nonneg_left (YA H<|pos l) bP).t K
end uI
namespace Vn
variable{N:Nat}[NeZero N]{A:Finset<|ZMod N}{r n:Nat}
open BL Gg Hy AO MH Oc uI
def St(N r i:Nat)[NeZero N]:=∃(S B A:Finset<|ZMod N)(m:Nat),#S<=i*r^21/\m<=i*(6*r^30)/\rg S B r m/\A⊆B/\ThreeAPFree (A:Set<|ZMod N)/\(101/100:Real)^i*wt r*#B<=#A
abbrev zu(H:500<=r)(O:Odd N)(a:2^(r^100)<=N)h:=(λi j=>by induction i with
 |zero=>exact h
 |succ i s=>let⟨S,J,A,m,c,M,p,e,o,g⟩:=s XO;let⟨V,Z⟩:i*r^21+r^21<=r^30/\i*(6*r^30)+6*r^30<=r^40:=(let e:r^33<=r^40:=NW XO XD;⟨YY (NW XO XD:r^23<=r^30) (nA (r^21) j)<|nA (r^22) (XO:100<=r),YY e (nA (r^30) j)<|nA (r^31) (jN:600<=r^2)⟩);let⟨T,W,Y,n,L,d,w,f,q,l⟩:=iK H O a XO XO p o e (by rw[mul_left_comm,wt,mul_inv_cancel₀ bP,mul_one];exact one_le_pow₀ hN) g;exact⟨T,W,Y,n,L.t<|by rw[aU i];exact NZ c _,d.t<|by rw[aU i];exact NZ M _,w,f,q,le_trans (le_of_eq<|JR) l⟩:∀i≤100*r,St N r i)
set_option maxRecDepth 2048 in
abbrev yc g o c f:=show 2^r*#A<N by
 by_contra! h;let⟨S,B,Y,m,_,_,d,i,_,H⟩:=zu g o c (let e(a:Real):U (∅:Finset<|ZMod N) a=JZ:=by ext x;simp[Oc.mb,MH.Im]
  ⟨∅,JZ,A,0,ZS,ZS,⟨Gv _,by rw[e],ZS,le_trans (IW.2<|w<|Gv _)<|le_mul_of_one_le_right bP<|le_add_of_nonneg_right (wP _).le⟩,Gv _,f,by rw[Yv,ZMod.card,pow_zero,one_mul,wt,inv_mul_le_iff₀ bP];exact Qh h⟩) (100*r) le_rfl;let e:(101/100:Real)^(100*r)*wt r<=1:=by let l:=d.nonempty;apply le_of_mul_le_mul_right _ (bP:(0:Real)<#B);rw[one_mul];exact H.t<|by exact_mod_cast w i
 rw[wt,<-div_eq_mul_inv,div_le_one bP,pow_mul]at e;exact e.not_gt<|XB
abbrev iU G(M:2^(r^100)<=n){R}(L:R⊆fC n)(w:ThreeAPFree (R:Set Nat)):=(by
 let f(x:Nat):=(x:ZMod<|2*n+1);let l(x:Nat)(H:x∈R):=XM<|L H;let o(x:Nat)(H:x∈R):(f x).val=x:=ZMod.val_natCast_of_lt<|Zz<|l x H;let e:#(K f R)=#R:=Vr.2 λx H y g h=>by rw[<-o x H,<-o y g,h]
 rw[<-e];apply yc G ZS XO;intro x H y g z Z h;obtain⟨a,i,rfl⟩:=QJ H;obtain⟨b,d,rfl⟩:=QJ g;obtain⟨c,e,rfl⟩:=QJ Z;let V:=congrArg ZMod.val (show f (a+c)=f (b+b)by simpa[f]using h);have:=l a i;have:=l b d;have:=l c e;rw[ZMod.val_natCast_of_lt XO,ZMod.val_natCast_of_lt XO]at V;exact congrArg f<|w i d e V:2^r*#R<_)
end Vn
end Cr
namespace Dv
variable{G:Type*}[AddCommGroup G][DecidableEq G]{P:Finset Complex}{c x:Complex}{n:Nat}
namespace Si
open Rn
variable{B:Finset U}{p:Complex}{s:Nat}{u v:U}
def sP(c:Complex)(u:U):MC:=Mt.tn (χ u) c
def h P c u:=ig (sP c u) P
def ba P c n s:={u∈(K (λz=>db<|(z.2-c)/(z.1-c))<|P×ˢ P)|n<=s*HT P (sP c u)}
lemma lG c u:UN<|sP c u:=Rn.norm u
lemma change c p u:At (sP c u) p-c=χ u*(p-c):=by rw[sP,Mt.tn,At];ring
theorem Tt P c u v:#(h P c u∩h P c v)=HT P (sP c<|u-v):=by
 let e(z:U):comp (sP c<|-v) (sP c z)=sP c (z-v):=Ix (by simp[comp,sP,Mt.tn,mul_comm])<|by simp[comp,sP,Mt.tn];ring
 rw[h,h,<-iI<|lG c<|-v,<-iC,<-iC,e,e,sub_self,(by rw[ig,show At (sP c 0)=id by funext z;simp[At,sP,Mt.tn],UB]:ig (sP c 0) P=_)];rfl
abbrev t{x:Complex}(h:‖x‖=1):=by simpa[h,CW,one_mul]using(by
 by_cases h:x=0;simp[h];rw[db,dite_eq_right h];change(‖x‖:Complex)*(x/(‖x‖:Complex))=x;let e:(‖x‖:Complex)≠0:=by simp[h]
 field_simp:(‖x‖:Complex)*χ (db x)=x)
abbrev z(f:0<n)g:=(⟨λh=>(Qk h).2,λh=>QH<|ZJ (let⟨x,X⟩:=XE<|NY<|f.te (let a:2*s<=n:=g;show n<=2*s*#{x∈(e0 P c)|At (sP c u) x∈P}by rw[Hq<|lG ..]at h;linarith[NU s<|(w (QG:l (λx=>At (sP c u) x∈P) P⊆nI c {x∈(e0 P c)|At (sP c u) x∈P})).t<|je ..]);let⟨X,M⟩:=Qk X;let⟨d,X⟩:=Ys.1 X;QK ⟨(x,At (sP c u) x),QG,Rn.inj<|by rw[change,mul_div_cancel_right₀ _ QG,t ZS]⟩) h⟩:u∈ba P c n s↔n<=s*HT P (sP c u))
theorem Y(H:Pp P)(h:x≠c)(i:∀u∈B,At (sP c u) x∈P):Wf B:=by
  constructor
  · intro u j v V w W e;let M(r s:U):At (sP c r) x-At (sP c s) x=(χ r-χ s)*(x-c):=by grind[change c x r,change c x s]
    let K:=χ w-χ v;let f:=H _ (i _ V) _ (i _ j) _ (i _ W) (by rw[M,M,norm_mul,norm_mul,(by exact YM<|congrArg (λz:Complex=>‖z‖)<|show χ w*(χ u-χ v)=-χ v*K by linear_combination(by rw[<-Rn.add,<-Rn.add,e]:χ u*χ w=χ v*χ v):‖χ u-χ v‖=_)]);grind[sub_eq_zero,Rn.inj]
  intro y;apply Ew _;intro u j v V;let f:=congrArg χ<|(ZB j).t (ZB V).s;rw[Rn.add,Rn.add,<-sq,<-sq]at f;rcases sq_eq_sq_iff_eq_or_eq_neg.1 f with e|e;exact Or.inl<|Rn.inj e;exact Or.inr<|Rn.inj<|e.t (Circle.coe_neg v.toMul).s
end Si
end Dv
end Nr
end
