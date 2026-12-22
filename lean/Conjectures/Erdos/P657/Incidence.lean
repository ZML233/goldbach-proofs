import Conjectures.Erdos.P657.Basics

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
namespace Dv
variable{G:Type*}[AddCommGroup G][DecidableEq G]{A:Finset G}{α J:Type*}[DecidableEq α][DecidableEq J]
structure Wf(X:Finset G):Prop where
 Ed:∀a∈X,∀b∈X,∀c∈X,a+c=b+b->a=c
 d:∀y,#{x∈X|x+x=y}<=2
theorem Wf.ee(h:Wf A):∃B⊆A,#A<=2*#B/\ThreeAPFree (B:Set G):=let⟨B,w,s,hi⟩:=(let f:=λx=>x+x;show∃B⊆A,#B=#(K f A)/\Ij f B by rcases A.eN with h|⟨a,j⟩;simp_all;let:Nonempty G:=⟨a⟩;let h:∀b∈K f A,∃x∈A,f x=b:=λ_ h=>QJ h;choose! g i H using h;exact⟨_,Yg.2 i,Fj<|λx X y Y e=>QG,λx X y Y e=>QG⟩);⟨B,w,s.s▸Eg QG 2 (λy _=>h.d y),λx X y Y z Z e=>have:=h.Ed _ QG _ QG _ QG e;by subst z;exact hi X Y e⟩
end Dv
namespace Sw
section
variable{I:Type*}
structure En(I:Type*)where
 a:I->Nat
 b:I->Nat
namespace En
variable(d:En I)
def An i e:=d.a e<=i/\i<=d.b e
def U i e:=d.a e=i\/d.b e=i
def h i e:=d.a e<=i/\i<d.b e
def j(E:Finset I)n:=∀e∈E,d.a e<d.b e/\d.b e<n
def V(E:Finset I):=∀e∈E,∀f∈E,d.a e=d.a f->d.b e=d.b f->e=f
def t(E:Finset I)(F:Nat->I->Real):=∀i,∀e∈E,∀f∈E,d.An i e->d.An i f->e≠f->(F i e=F i f↔d.U i e/\d.U i f)
def lY E i:=l (d.h i) E
@[simp] lemma M{E}{i}{e}:e∈d.lY E i↔e∈E/\d.a e<=i/\i<d.b e:=FN
def Fi(F:Nat->I->Real)i e f:=F i e<F i f/\F (i+1) f<F (i+1) e
def n E F i:=let Z:=d.lY E i;{p∈(Z×ˢ Z)|Fi F i p.1 p.2}
def cS E F n:=∑i∈fC n,#(d.n E F i)
@[simp] lemma Mc{E}{F}{i}{e f}:(e,f)∈d.n E F i↔e∈d.lY E i/\f∈d.lY E i/\Fi F i e f:=by simp[n,FN,fp,and_assoc]
def p E F:=∀i,∀e∈d.lY E i,∀f∈d.lY E i,¬Fi F i e f
def hE(F:Nat->I->Real)i e:=F i e+F (i+1) e
variable{d}{E:Finset I}{F:Nat->I->Real}{i n:Nat}{e f:I}
lemma j.sub{T}(h:d.j E n)(s:T⊆E):d.j T n:=λe H=>h e<|s H
lemma t.sub{T}(h:d.t E F)(s:T⊆E):d.t T F:=λj e H f a=>h j e (s H) f<|s a
abbrev p.order(h:d.p E F)H a(l:hE F i e<=hE F i f):=(by unfold hE at l;exact⟨by by_contra! t;exact(h i f a e H) (ZJ t XL),by by_contra! t;exact(h i e H f a) (ZJ XL t)⟩:F i e<=F i f/\F (i+1) e<=F (i+1) f)
abbrev Hi(S:d.V E)(D:d.t E F)(h:d.p E F):=(by intro e H f a q;by_contra b;let⟨c,g⟩:=h.order H a q.le;let⟨j,k⟩:=h.order a H q.ge;let⟨H,A,B⟩:=d.M.1 H;let⟨a,p,o⟩:=d.M.1 a;let l:=(D i e H f a (ZJ A B.le) (ZJ p o.le) b).1 QG;let m:=(D (i+1) e H f a (ZJ XO B) (ZJ XO o) b).1 QG;unfold U at l m;exact b<|S e H f a XO XO:Ij (hE F i) _)
end En
def nP(S:Finset I)(f:I->Real):={z∈(S×ˢ S)|f z.1<f z.2/\∀t∈S,f z.1<f t->f z.2<=f t}
def bD(a:I->Nat)S f:={z∈(nP S f)|a z.1=a z.2}
variable{S T:Finset I}{a:I->Nat}{f g h:I->Real}{w:Real}{x y:I}
@[simp] lemma mn:(x,y)∈nP S f↔x∈S/\y∈S/\f x<f y/\∀t∈S,f x<f t->f y<=f t:=by simp[nP,FN,fp,and_assoc]
@[simp] lemma MB:(x,y)∈bD a S f↔(x,y)∈nP S f/\a x=a y:=FN
theorem mN(j:Ij f (↑S:Set I)):#S<=#(nP S f)+1:=by rcases S.eN with h|h;simp[h];let⟨m,M,X⟩:=S.mi f h;exact(fc (by intro x c;by_cases d:x=m;exact QG;let⟨y,Y,n⟩:=Ux _ f (⟨m,QH ⟨M,lt_of_le_of_ne XB λe=>d<|j c M e⟩⟩:(n0 {t∈S|f x<f t}));let⟨Y,H⟩:=Qk Y;exact Vf _<|QK ⟨(x,y),mn.2 QG,rfl⟩:S⊆K QP (nP S f)∪{m})).t (QG)
theorem uo(j:Ij f (↑S:Set I))p[DecidablePred p](P:∀x∈S,∀y∈S,p x->¬p y->f x<f y):#{z∈(nP S f)|p z.1/\¬p z.2}<=1:=by rw[vi];rintro⟨x,y⟩X⟨u,v⟩c;let⟨o,Y,q,d⟩:=mn.1 (Qk X).1;let⟨U,s,n,V⟩:=mn.1<|ZA c;have:=j o U QG;subst u;exact Ix rfl<|j Y s (QG)
theorem PJ(b:∀x∈S,∀y∈S,g x<g y->f x<f y)(t:∀x∈S,∀y∈S,x≠y->g x=g y->g x=w)(c:∀x∈T,∀y∈T,h x<=h y->g x<=g y)(H:∀x,g x≠w->(x∈S↔x∈T))(p:(x,y)∈bD a S f)(W:g y<w\/w<g x):(x,y)∈bD a T h/\g x≠w:=let⟨q,A⟩:=MB.1 p;let⟨k,s,u,m⟩:=mn.1 q;let G:g x<g y:=QG;let Y:=(H _<|by rcases W with r|r<;>linarith).1 s;⟨MB.2 ⟨mn.2 QG,A⟩,(by rcases W with r|r<;>linarith)⟩
abbrev sf(i:Ij f (↑S:Set I))(c:Ij h (↑T:Set I))(e:∀x∈S,∀y∈S,f x<=f y->g x<=g y)j t(s:∀x∈S,∀y∈S,x≠y->a x=a y->g x=w->g y≠w)(A:∀x∈T,∀y∈T,g x=w->g y=w->a x=a y)o:=let F:=bD a T h;let J:=bD a S f;show#J+#{z∈T|g z=w}<=#F+3 by
 let U:={z∈J|g z.2<w\/w<g z.1};let V:=nP {z∈T|g z=w} h;let H:∀z∈U,z∈F/\g z.1≠w:=by rintro⟨x,y⟩Z;exact PJ QG t j o (Qk Z).1 (Qk Z).2
 let b:∀z∈V,z∈F/\g z.1=w:=by exact λ⟨x,y⟩Z=>let l:=j;let⟨X,c,j,s⟩:=mn.1 Z;let⟨t,d⟩:=Qk X;let⟨Y,e⟩:=Qk c;⟨MB.2 ⟨mn.2 ⟨t,Y,j,λz Z i=>by by_contra! b;have:=l _ t _ Z i.le;have:=l _ Z _ Y b.le;exact b.ng<|s z (ZD Z XL) i⟩,A _ t _ Y d e⟩,d⟩
 let k:#U+#V<=#F:=by rw[<-Hj<|XU QG];exact fc (QG)
 let m:#J<=#U+2:=(let q:=i;let R:={z∈(nP S f)|g z.1<=w/\¬g z.2<=w};let i:=uo q (λx=>g x<w) QG;let k:=uo q (λx=>g x<=w) QG;(fc (by
  rintro⟨x,y⟩h;let⟨H,A⟩:=MB.1 h;grind[mn.1 H]:J⊆{z∈J|g z.2<w\/w<g z.1}∪(({z∈(nP S f)|g z.1<w/\¬g z.2<w})∪R))).t (QG));let n:_<=#V+1:=mN<|c.mono (QG);omega
end
namespace En
variable{j:Type*}(d:En j)
def g(E:Finset j)i:={e∈E|d.a e< i/\i<=d.b e}
def pl(F:Nat->j->Real)i:=hE F<|i-1
def pT E F i:=#(bD d.a (d.g E i)<|pl F i)
variable{d}{E:Finset j}{F:Nat->j->Real}{i:Nat}{e:j}
@[simp] lemma Ms:e∈d.g E i↔e∈E/\d.a e< i/\i<=d.b e:=FN
lemma lu:d.g E (i+1)=d.lY E i:=by ext e;simp
abbrev pV S D h:=show Ij (pl F i) (↑(d.g E i))/\∀x∈d.g E i,∀y∈d.g E i,pl F i x<=pl F i y->F i x<=F i y by cases i with
 |zero=>
  let:d.g E 0=∅:=by ext;simp
  simp[this]|succ i=>rw[lu];exact⟨Hi S D h,λ_ X _ Y l=>(h.order X Y l).2⟩
end En
section
variable{J:Type*}
def jm(u v:J->Real)(x y:J):Nat:=if u x<u y/\v y<v x then 1 else 0
def r(S:Finset J)u v:=∑e∈S,∑f∈S,jm u v e f
variable{S:Finset J}{x y:J}{u v:J->Real}
theorem DM S(x y:J)(X:x∈S)(Y:y∈S)(h:x≠y)u v:let T:=e0 (e0 S x) y
 r S u v=r T u v+(∑e∈T,(jm u v x e+jm u v y e))+(∑e∈T,(jm u v e x+jm u v e y))+jm u v x y+jm u v y x:=let T:=e0 (e0 S x) y;by change r S u v=r T u v+(∑e∈T,_)+(∑e∈T,_)+_+_;rw[(by grind[xF]:S=nI x (nI y T))];simp[r,UV (by simp[h,show x∉T by simp[T]]:x∉nI y T),UV (by simp[T]:y∉T),sS,(by simp[jm]:jm u v x x=0),(by simp[jm]:jm u v y y=0)];omega
abbrev wc X Y(l:u x<u y)(V:v y<v x):=(by
 let Q:=DM S x y X Y<|λe=>l.ne<|congrArg u e;rw[Q,Q u v];let T:=e0 (e0 S x) y;let g:=v∘EV x y;let c:r T u g=r T u v:=nN rfl<|by grind[jm,nN]
 let d:∑z∈T,(jm u g x z+jm u g y z)<=∑z∈T,(jm u v x z+jm u v y z):=ft<|by grind[jm]
 let f:∑z∈T,(jm u g z x+jm u g z y)<=∑z∈T,(jm u v z x+jm u v z y):=ft<|by grind[jm]
 let:jm u g x y+jm u g y x<jm u v x y+jm u v y x:=by simp[jm,(by simp[g]:g x=v y),(by simp[g]:g y=v x),l,V,l.not_gt,V.not_gt]
 exact XB:r S u (v∘EV x y)< r S u v)
lemma nV(S:Finset J)u v:r S v u=r S u v:=by rw[r,YF];exact nN rfl λi _=>nN rfl λj _=>by simp[jm,and_comm]
theorem IS(H:x∈S↔y∈S)u v:r S (u∘EV x y) (v∘EV x y)=r S u v:=by
 let Z:=EV x y;let p(e):Z e∈S↔e∈S:=by grind[EW]
 exact sum_equiv Z QG<|λe _=>sum_equiv Z QG<|λf _=>rfl
lemma En.k(d:En J)E F i:#(d.n E F i)=r (d.lY E i) (F i) (F<|i+1):=by rw[En.n,FW,Zc];unfold r jm Fi;nlinarith
end
namespace En
variable{I:Type*}{d:En I}{E:Finset I}{F:Nat->I->Real}{i n:Nat}{x y:I}
def tn(F:Nat->I->Real)x y(p:Nat->Prop)j:=if p j then F j∘EV x y else F j
lemma t.tn{p}(h:d.t E F)(X:x∈E)(Y:y∈E)(P:∀j,p j->(d.An j x↔d.An j y)/\(d.U j x↔d.U j y)):d.t E<|En.tn F x y p:=by intro j u H v V s S ne;by_cases J:p j;let Q:=EV x y;let A(e)(f:e∈E)(k:d.An j e):Q e∈E/\d.An j (Q e)/\(d.U j (Q e)↔d.U j e):=QG;let⟨a,b,c⟩:=A u H s;let⟨l,B,C⟩:=A v V S;simp[En.tn,ite_eq_left J,Function.comp_apply];rw[h j _ a _ l b B QG,c,C];simpa[En.tn,ite_eq_right J]using h j u H v V s S ne
theorem Td(v:d.j E n)(X:x∈d.lY E i)(Y:y∈d.lY E i)(S:Fi F i x y)(p:Nat->Prop)(a:¬(p i↔p (i+1)))(P:∀j,j≠i->(p j↔p (j+1)))(m:∀j,j≠i->p j->(x∈d.lY E j↔y∈d.lY E j)):d.cS E (tn F x y p) n<d.cS E F n:=by
 have main:#(d.n E (tn F x y p) i)<#(d.n E F i):=by rw[k,k];by_cases h:p i;let Z:=F<|i+1;simp only[tn,ite_eq_left h,ite_eq_right<|λc=>a<|iff_of_true h c];rw[nV _ Z,nV _ Z,Equiv.swap_comm x y];exact wc Y X S.2 S.1;simp only[tn,ite_eq_right h,ite_eq_left<|by_contra λb=>a<|iff_of_false h b];exact wc X Y S.1 S.2
 apply sum_lt_sum _ ⟨i,by rw[M]at X;exact XQ<|X.2.2.t (v x X.1).2,main⟩;intro j _;by_cases q:j=i;exact q.s▸main.le;rw[k,k];by_cases h:p j;simp only[tn,ite_eq_left h,ite_eq_left<|(P j q).1 h];exact(IS (m j q h) _ _).le;simp only[tn,ite_eq_right h,ite_eq_right<|mt (P j q).2 h,le_refl]
def z(d:En I)(E:Finset I)(F:Nat->I->Real):=∀i,∀x∈d.lY E i,∀y∈d.lY E i,Fi F i x y->d.a x≠d.a y/\d.b x≠d.b y
def X(d:En I)(E:Finset I)(V:Finset Nat):=∀x∈E,d.a x∈V/\d.b x∈V
variable{V:Finset Nat}
theorem Pa(v:d.j E n)(S:d.V E)(D:d.t E F)(h:d.p E F)(m:d.X E V):#E<=3*#V:=by
 have H(k:Nat):∑i∈fC k,#{x∈E|d.a x=i}<=d.pT E F k+3*#(f0 (·∈V)<|fC k):=by induction k with
  |zero=>simp|succ k j=>
   rw[Rr,range_add_one,filter_insert];by_cases K:k∈V;·rw[ite_eq_left K,IM ZS];have:=(let t:=k;show d.pT E F t+#{x∈E|d.a x=t}<=d.pT E F (t+1)+3 by let⟨N,o⟩:∃N,∀e∈E,d.An t e->(F t e=N↔d.U t e):=(by by_cases P:∃x∈E,d.An t x/\d.U t x;let⟨x,X,S,p⟩:=P;refine⟨F t x,λe H s=>?_⟩;by_cases h:e=x;subst e;exact iff_of_true rfl p;rw[D t e H x X s S h,and_iff_left p];let⟨N,o⟩:=(i0 (F t) E).exists_notMem;exact QA);let B(x)(X:x∈d.g E t):x∈E/\d.An t x/\(F t x=N↔d.b x=t):=let⟨X,l,u⟩:=Ms.1 X;⟨X,⟨l.le,u⟩,by rw[o x X ⟨l.le,u⟩];unfold U;omega⟩;let r(x)(X:x∈d.lY E t):x∈E/\(F t x=N↔d.a x=t):=let⟨X,l,u⟩:=M _|>.mp X;⟨X,by rw[o x X ⟨l,u.le⟩];unfold U;omega⟩;let J:=pV (i:=t) S D h;unfold pT;rw[lu,(by ext x;rw[FN,FN];exact⟨λ⟨c,A⟩=>let C:=(v x c).1;let X:=(d.M).2 QA;QG,λ⟨X,G⟩=>QG⟩:{x∈E|d.a x=t}={z∈(d.lY E t)|F t z=N}),show pl F (t+1)=hE F t by simp[pl]];exact sf J.1 (Hi S D h) J.2 (λ_ X _ Y l=>(h.order X Y l).1) (λx X y Y H c=>let⟨g,q,_⟩:=B x X;(o x g q).2 ((D t x g y (B y Y).1 q (B y Y).2.1 H).1 c).1) (λx X y Y H A Q f=>H<|S x (B x X).1 y (B y Y).1 A QG) (λx X y Y Q f=>QG) λx H=>⟨λX=>have:=mt (B x X).2.2.2 H;by simp[Ms] at X;rw[M];exact QG,λX=>have:=mt (r x X).2.2 H;by rw[M] at X;rw[Ms];exact QG⟩);omega
   rw[ite_eq_right K];have f:∀x∈E,¬d.U k x:=λx X l=>K<|l.elim (λh=>h ▸ (m x X).1)<|λh=>h ▸ (m x X).2;rw[(iQ λx X=>f x (ZA X)<|.inl (Qk X).2),Vy];have:=(by
    let⟨_,o⟩:=pV (i:=k) S D h;let⟨N,Q⟩:∃N,∀x∈E,F k x<N:=by rcases E.eN with e|e;exact⟨0,by simp[e]⟩;let⟨z,_,Z⟩:=E.mi (F k) e;exact⟨F k z+1,QG⟩
    let e (z):z∈d.g E k↔z∈d.lY E k:=by rw[Ms,M];by_cases Z:z∈E;let a:=f z Z;unfold U at a;simp[Z,true_and];constructor<;>intro l<;>constructor<;>omega;simp[Z]
    unfold pT;rw[lu,show pl F (k+1)=hE F k by simp[pl]];exact w λ⟨x,y⟩ p=>(PJ QG (λu H v V g q=>let⟨H,l,r⟩:=Ms.1 H;let⟨V,T,O⟩:=Ms.1 V;False.elim<|f u H ((D k u H v V ⟨l.le,r⟩ ⟨T.le,O⟩ g).1 q).1) (λ_ X _ Y l=>(h.order X Y l).1) (λz _=>e z) p<|.inl<|Q y<|(Ms.1<|(mn.1 (MB.1 p).1).2.1).1).1:d.pT E F k<=d.pT E F (k+1));omega
 have f:=iQ λx X=>(v x (Ms.1 X).1).2.ng (Ms.1 X).2.2;have z:=H n;rw[fF,Yi<|λx X=>XQ<|(v x X).1.t (v x X).2,(by simp[pT,f,bD,nP]:d.pT E F n=0),zero_add] at z;exact z.t<|XZ<|w λ_ h=>ZB h
theorem o(b:d.j E n)(S:d.V E)(D:d.t E F)(m:d.X E V):#E<=3*#V+d.cS E F n:=let B:=b0 (fC n)<|λi=>K QP<|d.n E F i;let g:#B<=d.cS E F n:=UL.trans<|ft QG;let sub:E\B⊆E:=Yd;(w<|by
 grind[FR,Vf]).t<|YG.t<|NJ (Pa (b.sub sub) (λe H f a=>QA) (D.sub sub) (λi e H f a h=>let⟨H,l,r⟩:=(d.M).1 H;let⟨a,u,v⟩:=(d.M).1 a;Zk H<|Xk ⟨i,XQ<|r.t (b _<|ZV H).2,QK ⟨(e,f),by simp_all,rfl⟩⟩)<|λe H=>m e QG) g
end En
section
variable{Z J:Type*}[Fintype J][DecidableEq J]{k r:Nat}
lemma mK U(S:Z->Finset J)(g:Z->J->Fin k)(p:(J->Fin k)->Z->Prop)[∀c,DecidablePred<|p c](P:∀c,∀e∈U,p c e↔∀j∈S e,c j=g e j)(H:∀e∈U,#(S e)=r):(∑c,#(f0 (p c) U))*k^r=#U*k^yD J:=let h(c):#(f0 (p c) U)=∑e∈U,if∀j∈S e,c j=g e j then 1 else 0:=by simp_all
 by simp_rw[h];rw[YF,Zl,<-smul_eq_mul,<-Fq];apply nN rfl;intro e h;exact(H e h)▸(let a:=S e;let b:=g e;show(∑c:J->Fin k,if∀j∈a,c j=b j then 1 else 0)*k^#a=k^yD J by
  let f(i:J)(u:Fin k):=if i∈a->u=b i then(1:Nat)else 0;let h(c:J->Fin k):(if∀j∈a,c j=b j then 1 else 0)=∏j,f j (c j):=by rw[prod_boole];simp
  simp_rw[h];rw[<-Fintype.prod_sum f,(ZS:k^#a=∏i:J,if i∈a then k else 1),<-KU];calc
   _=∏l:J,k:=prod_congr rfl λi _=>by unfold f;by_cases d:i∈a<;>simp[d]
   _=_:=ZS)
abbrev OT U(u:Z->J)(g:Z->Fin k):=by simpa using mK (r:=1) U (λe=>{u e}) (λe _=>g e) (λc e=>c (u e)=g e) ZS ZS
lemma TW U(u v:Z->J)(g f:Z->Fin k)(h:∀e∈U,u e≠v e):(∑c:J->Fin k,#{e∈U|c (u e)=g e/\c (v e)=f e})*k^2=#U*k^yD J:=by apply mK U (λe=>{u e,v e})<|λe j=>if j=u e then g e else f e;intro c e H;simp[(h e H).s];intro e H;simp[h e H]
lemma FU U(u v w z:Z->J)a(h:∀e∈U,u e≠v e/\u e≠w e/\u e≠z e/\v e≠w e/\v e≠z e/\w e≠z e):(∑c:J->Fin k,#{e∈U|c (u e)=a/\c (v e)=a/\c (w e)=a/\c (z e)=a})*k^4=#U*k^yD J:=by apply mK U (λe=>{u e,v e,w e,z e})<|λ_ _=>a;simp;simp_all
end
namespace En
variable{ι:Type*}{d:En ι}{E:Finset ι}{F:Nat->ι->Real}
section
variable{i n t:Nat}{V:Finset Nat}
def y(d:En ι)E t:=∀i j,#{x∈E|d.a x=i/\d.b x=j}<=t
lemma y.sub{T}(h:d.y E t)(s:T⊆E):d.y T t:=λi j=>(w XG).t<|h i j
def lE(n i:Nat):Fin<|n+1:=⟨min i n,XO⟩
lemma ln{i j}(H:i<n)(J:j<n)(e:i≠j):lE n i≠lE n j:=λh=>by grind[lE]
lemma cF p[DecidablePred p]:d.n (l p E) F i={z∈(d.n E F i)|p z.1/\p z.2}:=by ext⟨x,y⟩;simp;tauto
theorem Wc(T:0<t)(w:d.y E t)(v:d.j E n)(D:d.t E F)(S:d.z E F)(M:d.X E V):t*#E<=3*t^2*#V+d.cS E F n:=by
 let⟨g,G⟩:∃c:ι->Fin t,∀e∈E,∀f∈E,d.a e=d.a f->d.b e=d.b f->c e=c f->e=f:=(by let B(i j):={x∈E|d.a x=i/\d.b x=j};let H(i j):∃c:ι->Fin t,Ij c (↑(B i j):Set ι):=let h:=(Fintype.equivFin<|B i j).toEmbedding.trans<|Fin.castLEEmb (by simpa[B]using w i j);⟨λx=>if X:x∈B i j then h ⟨x,X⟩else⟨0,T⟩,λx X y Y q=>by dsimp only at q;rw[dite_eq_left (show x∈B i j from X),dite_eq_left (show y∈B i j from Y)]at q;exact congrArg Subtype.val (h.injective q)⟩;choose c l using H;exact⟨λx=>c (d.a x) (d.b x) x,QA⟩);let u:=λe=>lE n<|d.a e;let J:=n+1;let W:=λc:Fin J->Fin t=>{e∈E|c (u e)=g e};let H(c):#(W c)<=_:=by apply o (v.sub YD) _ (D.sub YD)<|λe j=>M e QG;intro e j f k l r;grind
 let L:=nA (t^2)<|ft (s:=JZ)<|λc _=>H c;rw[sS,add_mul,(by unfold cS W;rw[YF,Zl,Zl];apply nN rfl;intro i _;simp_rw[cF];rw[TW (d.n E F i) (λz=>u z.1) (λz=>u z.2) (λz=>g z.1) (λz=>g z.2) ?_,yf];exact λ⟨x,y⟩Z=>let⟨X,m,Y⟩:=(d.Mc).1 Z;let h:=v x ((d.M).1 X).1;let b:=v y ((d.M).1 m).1;ln (h.1.t h.2) (b.1.t b.2) (S i x X y m Y).1:(∑c,d.cS (W c) F n)*t^2=d.cS E F n*t^J),Fq,Yv,yF,yf,yf,smul_eq_mul]at L;apply le_of_mul_le_mul_right _<|pow_pos T J;exact le_trans (le_of_eq<|by rw[pow_two t,<-mul_assoc,(by simpa[W] using OT E u g:(∑c,#(W c))*t=_)];ring)<|ZW L
end
variable{n t k:Nat}
abbrev CN W K(hw:d.y E t)g(J:d.t E F):=let R:=n+1;show t*#E*k^2<=3*t^2*n*k^3+d.cS E F n by
 let C:=g;let⟨N,M,S,O⟩:∃N,d.t E N/\d.z E N/\d.cS E N n<=d.cS E F n:=(by let h:∃k,∃N,d.t E N/\d.cS E N n=k:=QG;let⟨N,g,c⟩:=yi h;let H(J)(a:d.t E J):d.cS E N n<=d.cS E J n:=c.s▸IZ h QG;refine⟨N,g,?_,H F J⟩;intro i x X y b s;let e:=(d.M).1 X;let A:=(d.M).1 b;constructor;intro f;apply(Td C X b s (λj=>j<=i) ZS (by intros;omega) ?_).ng;apply H;apply g.tn e.1 A.1;grind[An,U];intro j q le;simp[e.1,A.1,true_and];omega;intro B;apply(Td C X b s (λj=>i<j) ZS (by intros;omega) ?_).ng;apply H;apply g.tn e.1 A.1;grind[An,U];intro j q le;simp[e.1,A.1,true_and];omega);let z:Fin k:=⟨0,K⟩;let u:=λe=>lE n<|d.a e;let v:=λe=>lE n<|d.b e;let A:=λc:Fin R->Fin k=>{e∈E|c (u e)=z/\c (v e)=z};let V:=λc:Fin R->Fin k=>{j∈(fC n)|c (lE n j)=z};let H (c):t*#(A c)<=3*t^2*#(V c)+d.cS (A c) N n:=by apply Wc W (hw.sub YD) (g.sub YD) (M.sub YD)<|let I:=filter_subset (λe=>c (u e)=z/\c (v e)=z) E;λi x X y Y=>S i x (UF _ I X) y<|UF _ I Y;intro e m;grind[g _<|ZA m]
 let h:(∑c,d.cS (A c) N n)*k^4=d.cS E N n*k^R:=by
  unfold cS A;rw[YF,Zl,Zl];apply nN rfl;intro i _;let Z (c:Fin R->Fin k):d.n {e∈E|c (u e)=z/\c (v e)=z} N i={p∈(d.n E N i)|c (u p.1)=z/\c (v p.1)=z/\c (u p.2)=z/\c (v p.2)=z}:=by simp[cF,and_assoc]
  simp_rw[Z];rw[FU (d.n E N i) (λp=>u p.1) (λp=>v p.1)
   (λp=>u p.2) (λp=>v p.2) z ?_,yf];rintro⟨x,y⟩ Y;let⟨X,w,Y⟩:=(d.Mc).1 Y;let⟨B,D⟩:=S i x X y w Y;let X:=(d.M).1 X;let w:=(d.M).1 w;let⟨p,q⟩:=g x X.1;let⟨r,s⟩:=g y w.1;exact by grind[ln]
 let f:=let T (e)(m:e∈E):=let⟨l,r⟩:=g e m;ln (l.t r) r l.ne;by simpa[A] using TW E u v (λ_=>z) (λ_=>z) T
 let o:=by simpa[V] using OT (fC n) (lE n)<|λ_=>z
 let Q:=nA (k^4)<|ft (s:=JZ)<|λc _=>H c;rw[<-VF,sS,<-VF,add_mul,h] at Q;apply le_of_mul_le_mul_right _<|pow_pos K R;calc
  _=t*((∑c,#(A c))*k^2)*k^2:=f.s▸JR
  _<=3*t^2*((∑c,#(V c))*k)*k^3+d.cS E N n*k^R:=ZZ Q
  _=_:=o.s▸JR
  _<=_:=Zj<|Nj O _
end En
namespace AA
variable{J:Type*}
abbrev EG(J:Type*):=Σ _:J,Nat×Nat
def d:En<|EG J:=⟨λe=>e.2.1,λe=>e.2.2⟩
def ed(U:Finset J)(H:J->Finset Nat):=U.sigma λu=>nP (H u)<|λi:Nat=>(i:Real)
def M(H:J->Finset Nat)i u:=(∃x∈H u,x<=i)/\∃y∈H u,i<=y
def IG(H:J->Finset Nat)i u:=(∃x∈H u,x<=i)/\∃y∈H u,i<y
def nL H F i(u v:J):=IG H i u/\IG H i v/\En.Fi F i u v
def lf(F:Nat->J->Real)i(e:EG J):=F i e.1
variable{U:Finset J}{H:J->Finset Nat}{F:Nat->J->Real}{e f:EG J}{n i t k:Nat}
lemma md:e∈ed U H↔e.1∈U/\d.a e∈H e.1/\d.b e∈H e.1/\d.a e<d.b e/\∀z∈H e.1,d.a e<z->d.b e<=z:=by rcases e with⟨u,x,y⟩;simp[ed,d]
theorem vD(s:∀u∈U,∀i∈H u,i<n):d.j (ed U H) n:=λe h=>YQ<|md.1 h
lemma Ee(c:e.1=f.1)(h:d.a e=d.a f)(B:d.b e=d.b f):e=f:=QA
lemma sY(c:e∈ed U H)(g:f∈ed U H)(u:e.1=f.1)(hp:d.a e<d.b f)(q:d.a f<d.b e):e=f:=let⟨_,xa,B,_,x⟩:=md.1 c;let⟨_,A,Y,_,y⟩:=md.1 g;by grind[Ee,le_antisymm]
lemma kc(a:e∈ed U H)(s:d.An i e):M H i e.1/\(i∈H e.1↔d.U i e):=by let⟨_,A,b,_,x⟩:=md.1 a;refine⟨(ZJ ⟨_,A,s.1⟩ ⟨_,b,s.2⟩),?_,?_⟩;intro c;rcases s.1.eq_or_lt with h|h;exact .inl h;exact .inr<|le_antisymm XB s.2;rintro(rfl|rfl);exact A;exact b
theorem dG(h:∀i,∀u∈U,∀v∈U,M H i u->M H i v->u≠v->(F i u=F i v↔i∈H u/\i∈H v)):d.t (ed U H)<|lf F:=by
  intro i e c f g s S j;let X:=kc c s;let Y:=kc g S;by_cases q:e.1=f.1
  · let z:i∈H e.1:=by by_contra l;grind[En.U,En.An,sY]
    exact iff_of_true (congrArg (F i) q) QG
  exact(h i _ (md.1 c).1 _ (md.1 g).1 X.1 Y.1 q).trans QG
abbrev gp h:=(let h:=d.M.1 h;let⟨u,a,b,_⟩:=md.1 h.1;⟨u,QG,⟨_,b,h.2.2⟩⟩:e.1∈U/\IG H i e.1)
abbrev j h(a:f∈d.lY (ed U H) i)(u:e.1=f.1):=let h:=d.M.1 h;let L:=d.M.1 a;sY h.1 L.1 u XO<|L.2.1.tl h.2.2
theorem TT{s}(c:∀u∈U,∀v∈U,u≠v->#{i∈(fC n)|nL H F i u v}<=s):d.cS (ed U H) (lf F) n<=s*#U^2:=le_trans (ft<|λi _=>(by
 exact Fo (λz=>(z.1.1,z.2.1)) (λ⟨e,f⟩h=>let⟨a,b,h⟩:=d.Mc.1 h;QH ⟨Xa ⟨(gp a).1,(gp b).1⟩,(gp a).2,(gp b).2,h⟩) λ⟨e,f⟩h⟨x,y⟩c q=>let a:=d.Mc.1 h;let⟨X,Y,_⟩:=d.Mc.1 c;Ix (j a.1 X QG)<|j a.2.1 Y QG:_<=#{z∈(U×ˢ U)|nL H F i z.1 z.2}))<|by simp_rw[FW];rw[YF];calc
 _<=∑Z∈U×ˢ U,s:=by apply ft;rintro⟨u,v⟩V;by_cases h:u=v;subst v;simp[nL,En.Fi];simpa only[FW]using c u (ZE V) v (ZH V) h
 _=_:=by simp[sq,mul_comm]
theorem x{s}(T:0<t)(K:0<k)(S:∀u∈U,∀i∈H u,i<n)(w:∀i j,i<j->#{u∈U|i∈H u/\j∈H u}<=t)(h:∀i,∀u∈U,∀v∈U,M H i u->M H i v->u≠v->(F i u=F i v↔i∈H u/\i∈H v))(c:∀u∈U,∀v∈U,u≠v->#{i∈(fC n)|nL H F i u v}<=s):t*k^2*(∑u∈U,#(H u))<=t*k^2*#U+3*t^2*n*k^3+s*#U^2:=let p:=(by intro i j;by_cases h:i<j;exact le_trans (Fo Sigma.fst (λe c=>let⟨g,rfl,rfl⟩:=Qk c;YQ<|md.1 g)<|λe c f l q=>by grind[Ee])<|w i j h;let m(e)(c:e∈ed U H):¬(d.a e=i/\d.b e=j):=λ⟨rfl,rfl⟩=>h (md.1 c).2.2.2.1;rw[EZ m,Vy];exact zl _);let a:=En.CN T K p (vD S)<|dG h;ZY ((XZ<|by rw[ed,xi,(ZS:#U=∑b∈U,(1:Nat)),<-sS];exact ft λu _=>mN ZS:_<=t*k^2*(#(ed U H)+#U)))<|(Zz<|TT c:t*k^2*#U+t*#(ed U H)*k^2<=_)
end AA
end Sw
namespace Sw
namespace Circle
abbrev Lb:=Complex×Real
def ps(u:Lb)z:=‖z-u.1‖=u.2
section
variable{u v:Lb}{x y z w:Complex}{B:Finset Complex}{U:Finset Lb}
lemma oD(h:ps u x):(x-u.1)*conj (x-u.1)=((u.2:Complex))^2:=by rw[Ej,ox,h];push_cast;rfl
theorem Jn(X:ps u x)(Y:ps u y)(k:ps v x)(K:ps v y)(h:x≠y):(u.1-v.1)*conj (x-u.1)=(conj u.1-conj v.1)*(y-u.1):=by grind[oD X,oD Y,oD k,oD K,XW h]
theorem tP{S}(n:u≠v)(b:∀x∈S,ps u x/\ps v x):#S<=2:=by by_contra! h;let⟨x,X,y,Y,z,Z,p,q,r⟩:=UH.1 h;let⟨X,k⟩:=b _ X;exact r<|sub_left_inj.1<|mul_left_cancel₀ (XW<|λh=>(by grind[ps]:u.1≠v.1)<|by simpa using congrArg (conj) h)<|(Jn X (b _ Y).1 k (b _ Y).2 p).s.t<|Jn X (b _ Z).1 k (b _ Z).2 q
def MW u v:={z:Complex|u≠v/\ps u z/\ps v z}
def X(w z:Complex):=(w*z).re
def Y(w z:Complex):=(w*z).im
def GD w(U:Finset Lb)(B:Finset Complex):=∀u∈U,∀v∈U,u≠v->∀x∈B,∀z,ps u z->ps v z->X w z=X w x->z=x
lemma CT U(B:Finset Complex):∃w,w≠(0:Complex)/\Ij (X w) (↑B:Set Complex)/\GD w U B:=let s:=U.finite_toSet.biUnion λu _=>U.finite_toSet.biUnion λv _=>(by by_contra i;let⟨s,H,h⟩:=Set.Infinite.exists_subset_card_eq i 3;let⟨x,X⟩:=XE (XO:0<#s);have:=tP (H X).1<|λz Z=>(H Z).2;omega:(MW u v).Finite);let Q:=B∪s.toFinset;let⟨w,W,h⟩:∃w,w≠(0:Complex)/\Ij (X w) (↑Q):=(by let⟨t,T⟩:=(K (λp=>(p.1.re-p.2.re)/(p.1.im-p.2.im))<|Q×ˢ Q).exists_notMem;refine⟨⟨1,t⟩,λh=>by have:=congrArg Complex.re h;simp at this,?_⟩;intro x H y Y q;simp[X,qx,one_mul]at q;by_cases e:x.im=y.im;grind[kC];exact False.elim<|T<|QK ⟨(x,y),QG,(div_eq_iff<|XW e).2<|by dsimp;linarith⟩);let e(x)(H:x∈B):x∈Q:=QG;⟨w,W,λx H y Y=>QA,λu a v V n x H z Z k q=>h (FR _<|s.mem_toFinset.2<|UU a<|UU V<|show z∈MW u v from(ZI n Z k)) QG q⟩
lemma eU(h:Ij (X w) (↑B:Set Complex)):∃p:Nat->Complex,(∀i<#B,p i∈B)/\B=K p (fC #B)/\∀i j,i<j->j<#B->X w (p i)<X w (p j):=by
 let S:=K (X w) B;let f:=S.orderEmbOfFin<|Fj h;let c(i:Fin #B):=QJ<|S.orderEmbOfFin_mem (Fj h) i;choose g G a using c;let p(i:Nat):=if d:i<#B then g ⟨i,d⟩else 0;let P(i)(d:i<#B):p i∈B:=by simpa[p,d]using G _
 let H(i)(d:i<#B):X w (p i)=_:=by simpa[p,d]using a _
 exact⟨p,P,Subset.antisymm (by intro z Z;let⟨i,d⟩:=(QA:X w z∈VS f);exact QK QA) QG,λi j b J=>(H i XO)▸(H j J)▸f.strictMono b⟩
end
def ds w(u:Lb)t:=(‖w‖*u.2)^2-(t-X w u.1)^2
def gH w(b:Bool)u t:=let Z:=gq<|ds w u t;Y w u.1+(if b then Z else-Z)
def a w b u z:=ps u z/\gH w b u (X w z)=Y w z
def c(w:Complex)(b:Bool)(u:Lb)(t:Real):Complex:=(⟨t,gH w b u t⟩:Complex)/w
section
variable{u v:Lb}{w x y z:Complex}{s t:Real}{b:Bool}
lemma dE w(u:Lb)z:(‖w‖*‖z-u.1‖)^2=(X w z-X w u.1)^2+(Y w z-Y w u.1)^2:=by rw[<-norm_mul,mul_sub,Complex.sq_norm,Ky];simp[X,Y,Nx,Kx,sq]
lemma i(h:ps u z):ds w u (X w z)=(Y w z-Y w u.1)^2:=by rw[ds,<-h,dE w u z];ring
abbrev ME h w:=(by rcases le_total (Y w u.1) (Y w z)with l|l;left;refine ZJ h ?_;grind[gH,i,Yq,abs_of_nonneg];right;refine ZJ h ?_;simp[gH,i h,Yq,abs_of_nonpos<|sub_nonpos.2 l]:a w true u z\/a w false u z)
theorem o(H:ps u x)(Y:ps u y)(l:X w x<=t)(r:t<=X w y):0<=ds w u t:=by let h:=(sq_nonneg _).t<|le_of_eq (i (w:=w) H).s;let k:=(sq_nonneg _).t<|le_of_eq (i (w:=w) Y).s;unfold ds at h k⊢;rcases le_total t<|X w u.1with m|m;nlinarith[mul_nonneg (XY l)<|XY m];nlinarith[mul_nonneg (XY r)<|XY m]
theorem cG w b u:Continuous<|gH w b u:=by cases b<;>unfold gH ds<;>simp<;>fun_prop
lemma xy(h:w≠0):X w (c w b u t)=t/\Y w (c w b u t)=gH w b u t:=by grind[X,Y,c]
lemma On(h:w≠0)(r:0<=u.2)(d:0<=ds w u t):a w b u<|c w b u t:=let H:=xy (b:=b) (u:=u) (t:=t) h;⟨mul_left_cancel₀ (norm_ne_zero_iff.2 h)<|(sq_eq_sq₀ XB XB).1<|by grind[ds,gH,dE],by rw[H.1,H.2]⟩
abbrev oM W H V d D(h:gH w b u t=gH w b v t):=(⟨c w b u t,On W H d,(show c w b u t=c w b v t by rw[c,c,h])▸On W V D,(xy W).1⟩:∃z,a w b u z/\a w b v z/\X w z=t)
lemma root(h:s<=t)(p:gH w b u s<gH w b v s)(q:gH w b v t<gH w b u t):∃a,s<a/\a<t/\gH w b u a=gH w b v a:=let⟨a,⟨A,B⟩,Z⟩:=intermediate_value_Ioo h ((cG w b u).sub<|cG w b v).continuousOn<|show(0:Real)∈XS _ _ from⟨sub_neg.2 p,sub_pos.2 q⟩;⟨a,A,B,sub_eq_zero.1 Z⟩
end
open AA
structure Rw(B:Finset Complex)(U:Finset Lb)where
 w:Complex
 hw:w≠0
 Go:GD w U B
 p:Nat->Complex
 mb:∀i<#B,p i∈B
 ve:B=K p (fC #B)
 b:∀i j,i<j->j<#B->X w (p i)<X w (p j)
theorem HR B U:Nonempty<|Rw B U:=let⟨w,W,h,H⟩:=CT U B;let⟨p,P,c,o⟩:=eU h;⟨⟨w,W,H,p,P,c,o⟩⟩
namespace Rw
variable{B:Finset Complex}{U:Finset Lb}(r:Rw B U){b:Bool}{u v:Lb}{i j:Nat}
def Ht b u:={i∈(fC #B)|a r.w b u<|r.p i}
def Z i:=X r.w<|r.p i
def k b i u:=gH r.w b u<|r.Z i
lemma V:i∈r.Ht b u↔i<#B/\a r.w b u (r.p i):=by simp[Ht]
lemma mono(h:i<=j)(J:j<#B):r.Z i<=r.Z j:=by rcases h.eq_or_lt with rfl|e;exact le_rfl;exact(r.b i j e J).le
lemma bound(h:M (r.Ht b) i u):i<#B/\0<=ds r.w u (r.Z i):=let⟨⟨_,X,l⟩,⟨_,Y,R⟩⟩:=h;let H:=r.V.1 Y;let a:=R.tl H.1;⟨a,o (r.V.1 X).2.1 H.2.1 (r.mono l a)<|r.mono R H.1⟩
theorem n(h:IG (r.Ht b) i u):i+1<#B/\∀t,r.Z i<t->t<r.Z (i+1)->0<=ds r.w u t:=let⟨⟨x,X,l⟩,⟨y,Y,R⟩⟩:=h;let Y:=r.V.1 Y;⟨XO,λt T H=>o (r.V.1 X).2.1 Y.2.1 ((r.mono l XO).t T.le)<|H.le.trans<|r.mono R Y.1⟩
lemma lU(H:∀u∈U,0<=u.2)(a:u∈U)(V:v∈U)(S:M (r.Ht b) i u)(g:M (r.Ht b) i v)(n:u≠v):r.k b i u=r.k b i v↔i∈r.Ht b u/\i∈r.Ht b v:=⟨λh=>let d:=r.bound S;let⟨z,Z,c,e⟩:=oM r.hw XB XB d.2 (r.bound g).2 h;have:=r.Go _ a _ V n _ (r.mb i d.1) z Z.1 c.1 e;by subst z;exact⟨r.V.2 QG,r.V.2 QG⟩,λ⟨h,k⟩=>(r.V.1 h).2.2.t (r.V.1 k).2.2.s⟩
abbrev Cy(d:∀u∈U,0<=u.2)g V(ne:u≠v):=by let T:={i∈(fC #B)|nL (r.Ht b) (r.k b) i u v};let H(i)(x:i∈T):∃z,i+1<#B/\ps u z/\ps v z/\r.Z i<X r.w z/\X r.w z<r.Z (i+1):=let⟨_,S,k,p,q⟩:=Qk x;let D:=r.n S;let⟨t,l,j,e⟩:=root (r.mono XO D.1) p q;let⟨z,n,o,c⟩:=oM r.hw (d _ g) (d _ V) (D.2 t l j) ((r.n k).2 t l j) e;⟨z,D.1,n.1,o.1,c.s▸l,c.s▸j⟩;choose! f a using H;let L(i)(x:i∈T)(j)(J:j∈T)(h:i<j):_<X r.w (f j):=(a i x).2.2.2.2.te (r.mono h QG)|>.trans QG;change#T<=2;rw[<-Fj (by intro i x j J Q;rcases lt_trichotomy i j with l|m|l;exact QG;exact m;exact QG:Ij f _)];refine tP ne λz c=>?_;apply ZK c;exact λi x=>QG
abbrev y u:=(by
 let s:l (ps u) B⊆K r.p (r.Ht true u∪r.Ht false u):=by intro z Z;let⟨Z,e⟩:=Qk Z;rw[r.ve]at Z;obtain⟨i,H,rfl⟩:=QJ Z;refine QK ⟨i,?_,rfl⟩;rcases ME e r.w with h|h;exact Vf _<|QH QG;exact FR _<|QH QG
 exact(fc s).t<|Xd.trans YG:_<=_)
end Rw
end Circle
open Nr.Sw.Circle
def nG(A:Finset Complex)(D:Finset Real)x:={a∈A|‖x-a‖∈D}
def dg A D x:=#(nG A D x)
def Rd(D:Finset Real):=∀d∈D,0<=d
variable{A B:Finset Complex}{D:Finset Real}
lemma Ic A B D:(∑x∈B,dg A D x)=∑u∈A×ˢ D,#(l (ps u) B):=by simp only[dg,nG,FW,Zc,ps];rw[YF];apply nN rfl;intro a _;rw[YF];apply nN rfl;intro x _;simp[eq_comm]
end Sw
end Nr
end
