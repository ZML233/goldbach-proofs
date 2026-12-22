import Conjectures.Erdos.P657.Polynomial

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
section
open MvPolynomial
namespace GK
section
variable{D:Nat}
section
variable{F p:oy}{o v w u h:V}{T:Finset Real}{W:Real->V}
lemma ip{p}(P:Bn p D)(H:D<#T)(e:∀t∈T,MY (o+t•v) p=0):al o v p=0:=zO _ (f:=λt:T=>(t:Real)) ZS (λt=>by rw[eA];exact QG)<|by rw[Xy];exact(P.V o v).tl H
theorem MR(P:Bn p D)(b:al o v p≠0)(T:Finset Real):∃S⊆T,#T<=#S+D/\∀t∈S,MY (o+t•v) p≠0:=let d:#(T\(l (λt=>MY (o+t•v) p≠0) T))<=D:=by grind[ip]
 by grind[Iz,KF]
lemma Bs.se(b:Bs F D o v){a:Real}(A:a≠0):Bs F D o<|a•v:=⟨Ar b.1 a,λp P h=>Ar (b.2 p P λt z Z=>by rw[(by rw[smul_smul,div_mul_cancel₀ _ A]:o+t•v=o+(t/a)•a•v)]at Z⊢;exact h _ z ⟨Z.1,λc H=>Z.2 (c*a)<|by rwa[smul_smul]at H⟩) a⟩
structure Zn(F:oy)(D:Nat)(o v:V)(T:Finset Real)(W:Real->V):Prop where
 base:al o v F=0
 mY:14*D<#T By:∀t∈T,Bs F D (o+t•v)<|W t
 y:∀t∈T,∀a:Real,W t≠a•v
namespace Ch
variable(J:Ch)
abbrev j(s:Sn v u J.m)V(f:MY o J.H≠0)(d:Cs J.F o v w):=(by
 let⟨a,b,c,e⟩:=s w;let B:b≠0:=by intro rfl;let H:=es<|J.y d.1;rw[e,zero_smul,add_zero,J.f,J.X,J.X,J.Y,map_add,map_mul,map_mul,map_neg,vP,vP,es<|J.y V,MZ,zero_add]at H;exact d.2 a<|by rw[e,(mul_eq_zero.1 H).rr QG];simp
 let Z:=b⁻¹;refine⟨Z*a,Z*c,Z,inv_ne_zero B,?_⟩;rw[e,smul_add,smul_add,inv_smul_smul₀ B,smul_smul,smul_smul];abel:∃a b l:Real,l≠0/\l•w=u+a•v+b•J.m)
theorem fi{k:Nat}(d:Bn J.F D)(s:Sn v u J.m)(f:Zn J.F D o v T W)(g:al o v J.H≠0)(n:al o v (J.snd v u)≠0)(P:Bn p k)(K:k<=10*D)(i:∀(t a b:Real)(w:V),Bs J.F D (o+t•v) w->Sn v w J.m->w=u+a•v+b•J.m->MY (o+t•v) J.H≠0->MY (o+t•v) (J.snd v u)≠0->MY (o+t•v) p=0):al o v p=0:=by
 let G:=f.mY;let e:al o v _=0:=by refine ip (T:=T) (((J.b d).mul<|J.n d v u).mul P) XO λt c=>?_;rw[map_mul,map_mul];by_cases j:MY (o+t•v) J.H=0;simp[j];by_cases m:MY (o+t•v) (J.snd v u)=0;simp[m];let X:=f.By t c;let⟨a,b,l,L,e⟩:=J.j s (aS f.base t) j ⟨X.1,f.y t c⟩;rw[i _ _ _ _ (X.se L) (λx=>by obtain⟨r,s,t,rfl⟩:=s x;exact⟨r-s*a,s,t-s*b,e▸by module⟩) e j m,MZ]
 rw[map_mul,map_mul]at e;exact(mul_eq_zero.1 e).rl<|mul_ne_zero g n
abbrev s h k p:=show _=dd _ k (al o v p)from J.aN h k p
abbrev Fc d(s:_)(f:Zn J.F D o v T W)j n:=by let i:=J.fi d s f j n (Bn.sub (by simpa[KN]using(((J.i d v<|J.g d v v u).mul<|J.n d v u).Nl 2).mono XO)<|by simpa[KN]using(((J.g d v v u).mul<|J.g d v v u).Nl 3).mono XO) le_rfl<|λt _ _ _ b g a k l=>J.Sz d (aS f.base t) b g a k l;let Y:=J.s f.base;rw[snd,Y]at n;apply dh j n;simp[th,snd,map_sub,map_mul,map_ofNat,Y]at i;linear_combination i
abbrev fk f(s:_)(d:Zn J.F D o v T W)i n m:=by let g:=J.fi f s d i n (J.i f v<|J.i f v<|J.g f v u u) XO<|λt _ _ _ b e a j l=>J.BC f (aS d.base t) b e a j l<|aS m t;simp[th,J.s d.base]at g;exact dq i g
end Ch
end
variable{o v w u:V}{T:Finset Real}{W:Real->V}
def Pb v(S:Finset Real)(W:Real->V):=∃x:V,x 0=0/\∀t∈S,∃l a:Real,l≠0/\l•W t=x+a•v
def QB v(S:Finset Real)(W:Real->V):=∃x y:V,x 0=0/\y 0=0/\∃A B C:Real,∀t∈S,∃l:Real,l≠0/\l•W t=x+(-(A*t^2+B*t+C)/2)•v+t•y
namespace Ch
variable(J:Ch)
theorem CS(V:al o v J.F=0)(c:al o w J.F=0){a b:Real}(e:w=u+a•v+b•J.m):MY o (J.first u)=b*MY o J.H:=by let H:=es<|J.y c;simp[e,f,X,Y,map_add,map_mul,map_neg,vP,es<|J.y V]at H;linear_combination H
abbrev Cg(V:al o v J.F=0)(c:al o w J.F=0){a b:Real}e:=(by let H:=es<|J.e c;rw[show w=(1:Real)•u+a•v+b•J.m by simpa[one_smul]using e,J.dx,J.c u v]at H;simp[map_add,map_mul,map_pow,map_ofNat,vP,es<|J.e V]at H;linear_combination H:MY o (J.snd u u)+2*a*MY o (J.snd v u)=0)
abbrev Qb p q(f:Zn J.F D o v T W)j(K:u 0=0)(y:J.m 0=0)(C:al o v (J.first u)=Polynomial.X*al o v J.H):=let R:=al o v J.H;(by
 let⟨n,x⟩:al o v (J.snd v u)=R^3/\al o v (J.th v v u)=0:=(let s:=by rw[snd,J.s f.base,C,dd,yV,Polynomial.derivative_X,qe];ring
  ZJ s<|by rw[th,J.s f.base,s];simpa using Dp _ 3 1);let⟨a,b,c,z⟩:=J.fk p q f j (n.trans_ne<|pow_ne_zero 3 j) x;let⟨S,B,e,G⟩:=MR (J.b p) j T;refine⟨S,B,e,u,J.m,K,y,a,b,c,?_⟩;intro t g;let V:=aS f.base t;let P:=f.By t<|B g;let⟨r,s,l,L,i⟩:=J.j q V QG ⟨P.1,f.y t<|B g⟩;let M:=(P.se L).1;let h:=J.CS V M i;rw[<-eA,C,yL,yX,eA]at h;let d:=J.Cg V M i;simp[<-eA,z,n,yL,Polynomial.eval_add,Polynomial.eval_pow,yM,yX]at d;let A:r=-(a*t^2+b*t+c)/2:=by let H:=G t g;rw[<-eA]at H;apply mul_right_cancel₀<|pow_ne_zero 3 H;linear_combination d/2
 exact QG:∃S⊆T,#T<=#S+D/\QB v S W)
abbrev dH(f:Bn J.F D)(s:Sn v u J.m)(g:Zn J.F D o v T W)k(j:u 0=0)(V:J.m 0=0):=(by
 by_cases y:al o v (J.snd v u)=0;let x:=g;let⟨S,B,d,h⟩:∃S⊆T,#T<=#S+D/\Pb v S W:=(by rw[snd,J.s x.base]at y;let⟨c,i⟩:=Dc k y;rw[pow_one]at i;let⟨S,B,e,G⟩:=MR (J.b f) k T;exact⟨S,B,e,u+c•J.m,by simp[j,V],λt g=>let m:=B g;let V:=aS x.base t;let⟨a,b,l,L,j⟩:=J.j s V QG ⟨(x.By t m).1,x.y t m⟩;let h:=J.CS V ((x.By t m).se L).1 j;by rw[<-eA,i,yL,yM,eA]at h;exact QG⟩);exact QG;let⟨a,b,c,e,l,i,z⟩:∃a b c e:Real,a*e-b*c≠0/\let K:Ch:=⟨J.F,c•u+a•J.m⟩
  al o v K.H≠0/\al o v (K.first<|e•u+b•J.m)=Polynomial.X*al o v K.H:=(let⟨a,b,c,e,t,g,d⟩:=J.Fc f s g k y;⟨a,b,c,e,t,let K:Ch:=⟨J.F,c•u+a•J.m⟩;let k:al o v K.H=Polynomial.C a*al o v J.H-Polynomial.C c*al o v (J.first u):=by simp only[K,H,first,dv,DS,map_mul,map_add,map_neg,Ag];ring
  by change al o v K.H≠0/\_;refine⟨QG,?_⟩;change al o v (J.first<|e•u+b•J.m)=Polynomial.X*al o v K.H;rw[k,<-g,J.f,J.X,J.X,J.Y,map_add,map_mul,map_mul,Ag,Ag,map_neg];ring⟩);let K:Ch:=⟨J.F,c•u+a•J.m⟩;let⟨S,B,d,h⟩:=K.Qb f (let n:=l;λx=>by obtain⟨r,s,t,rfl⟩:=s x;let l:=(s*a-t*c)/(a*e-b*c);let m:=(t*e-s*b)/(a*e-b*c);refine⟨r,l,m,?_⟩;calc _=r•v+(l*e+m*c)•u+(l*b+m*a)•J.m:=by rw[show l*e+m*c=s by rw[div_mul_eq_mul_div,div_mul_eq_mul_div,<-add_div,div_eq_iff n];ring,(by rw[div_mul_eq_mul_div,div_mul_eq_mul_div,<-add_div,div_eq_iff n];ring:l*b+m*a=t)]
   _=_:=by module) g i (by simp[j,V]) (by simp[K,j,V]) z;exact QG:∃S⊆T,#T<=#S+D/\(Pb v S W\/QB v S W))
end Ch
end
variable{m:Nat}
abbrev BX m:=Fin 3->Fin (m+1)
def exponent(a:BX m):=KO.symm<|λi=>(a i).1
lemma eI:uj<|exponent (m:=m):=λ_a _b h=>funext λi=>VH<|congrFun (KO.symm.j h) i
theorem cP i(n:Nat):Bn (X i^n) n:=by induction n with
 |zero=>exact Bn.ct 1
 |succ n h=>exact h.mul<|.oO i
theorem bB(a:BX m)r:Bn (Mj (exponent a) r)<|3*m:=by rw[monomial_eq,Finsupp.prod_fintype _ _ ZS,Fin.prod_univ_three];exact((((cP 0<|a 0).mul<|cP 1<|a 1).mul<|cP 2<|a 2).se r).mono XO
theorem Bn.sum{a}(s:_)(f:a->oy)(h:∀i,Bn (f i) m):Bn (∑i∈s,f i) m:=by induction s using DW with
 |empty=>exact .zero _
 |@insert i s H b=>rw[UV H];exact(h i).add b
variable{J:Type*}{L:Finset J}
theorem gI(P z:J->V)(s:#L*(3*m+1)<(m+1)^3):∃F:oy,F≠0/\Bn F (3*m)/\∀i∈L,al (P i) (z i) F=0:=let R:=↥L×Fin (3*m+1);let x:R->V:=λt=>P t.1+((t.2.1:Real)•z t.1);let f:=λa t=>MY (x t)<|Mj (exponent a) 1;let⟨g,G,a,A⟩:=nY.1 (λd=>let c:=d.fintype_card_le_finrank;by rw[Module.finrank_pi]at c;simp[BX,yf,R,Zy,Xy]at c;exact QG:¬LinearIndependent Real f);let F:oy:=∑b:BX m,Mj (exponent b) (g b);have B:=Bn.sum _ _<|λb=>bB b<|g b;⟨F,by intro h;let e:=congrArg (fun p : oy => p.coeff (exponent a)) h;simp[F,eI.eq_iff]at e;exact A<|YM e,B,λi d=>zO _ (λj k e=>VH<|Qj e) (by intro t;rw[eA];simpa only[F,map_sum,eval_monomial,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,f,x,one_mul]using(congrFun G (⟨i,d⟩,t)))<|by rw[yf];exact ZN<|B.V _ _⟩
def eB:V:=![0,1,0]
def eD:V:=![0,0,1]
theorem sG{v}(h:v 0=1):Sn v eB eD:=by intro x;let Z:=x 1-x 0*v 1;let V:=x 2-x 0*v 2;refine⟨x 0,Z,V,?_⟩;ext i;simp;fin_cases i;change x 0=x 0*v 0+_*(0:Real)+_*(0:Real);rw[h];ring;change x 1=x 0*v 1+Z*1+V*0;ring;change x 2=x 0*v 2+Z*0+V*1;ring
theorem Bp{v}(h:v 0=1):Sn v eD eB:=λx=>let⟨a,b,c,e⟩:=sG h x;⟨a,c,b,e▸by abel⟩
theorem nd{o v}{F}(i:v 0=1)(h:al o v F=0)(H:d eB F=0)(e:d eD F=0):F=0:=vX λx=>let⟨a,b,c,X⟩:=sG i<|x-o;let y:=o+a•v;let w:=b•eB+c•eD;by rw[show MY x F=MY (o+a•v) F by let f:=eA y w F 0;rw[zero_smul,add_zero]at f;rw[(by unfold y w;rw[one_smul,<-sub_add_cancel x o,X];abel:x=y+(1:Real)•w),<-eA,<-f,(yN (by rw[<-AN,(show d w F=0 by grind[dv,DS]),map_zero]:yv (al y w F)=_)),yM,yM],aZ.1 h,map_zero]
end GK
namespace Sl
variable{A B T:Finset V}{W:Finset<|Finset V}{m:Nat}{p q:oy}
structure Cj(A:Finset V)(W:Finset<|Finset V)(p:oy)(N:Nat):Prop where
 fw:#W<=N
 ma:∀B∈W,#B*N<=#A sub:∀B∈W,B⊆A
 clear:∀x∈base W,MY x p≠0
 ve:∀x∈A,MY x p≠0->x∈base W
 Ep:∀B∈W,∀T∈W,B≠T->∀(o v:V)(a b:Real),a<=b->o+a•v∈B->o+b•v∈T->∃t∈XS a b,MY (o+t•v) p=0
section
variable{N:Nat}
def pj(q:oy)(B:Finset V):Finset<|Finset V:={l (λx=>0<MY x q) B,l (λx=>MY x q<0) B}
lemma PS(a:BS W<|λx=>MY x q)(b:B∈W)(h:T∈pj q B):2*#T<=#B/\T⊆B/\∀x∈T,MY x q≠0:=let H:=a B b;by rw[pj,Ym,jg]at h;grind
lemma Cj.sf(h:Cj A W p N)(g:BS W<|λx=>MY x q):Cj A (b0 W<|pj q) (p*q) (2*N)where
 fw:=le_trans (le_trans UL (ft λB _=>by grind[pj]:_<=∑C∈W,2))<|by simpa[mul_comm]using nA 2 h.fw
 ma:=λT c=>let⟨B,H,d⟩:=Xj c;YA (nA N (PS g H d).1)<|h.ma B H
 sub:=λT c=>let⟨B,H,d⟩:=Xj c;(PS g H d).2.1.t<|h.sub B H
 clear:=λx X=>let⟨T,c,X⟩:=mm.1 X;let⟨B,H,d⟩:=Xj c;let⟨_,w,n⟩:=PS g H d;by rw[map_mul];exact mul_ne_zero (h.clear _<|mm.2 QG) QG
 ve:=by intro x X n;rw[map_mul,mul_ne_zero_iff]at n;let⟨B,H,i⟩:=mm.1<|h.ve x X n.1;apply mm.2;rcases lt_or_gt_of_ne n.2 with e|e;exact⟨l (λy=>MY y q<0) B,Xk ⟨B,H,by simp[pj]⟩,QG⟩;exact⟨l (λy=>0<MY y q) B,Xk ⟨B,H,by simp[pj]⟩,QG⟩
 Ep:=by intro T c U z n o v a b f r j;let⟨B,H,d⟩:=Xj c;let⟨S,s,u⟩:=Xj z;by_cases k:B=S;subst S;let Z:=f;let⟨t,c,e⟩:∃t∈XS a b,MY (o+t•v) q=0:=(by
  let f:Continuous<|λt:Real=>MY (o+t•v) q:=by simp_rw[<-eA];exact(al o v q).continuous
  rw[pj,Ym,jg] at d u;rcases d with rfl|rfl<;>rcases u with rfl|rfl;exact QG;exact intermediate_value_Ioo' Z f.continuousOn QG;exact intermediate_value_Ioo Z f.continuousOn QG;exact QG);exact QG;let⟨t,c,e⟩:=h.Ep B H S s k o v a b f ((PS g H d).2.1 r)<|(PS g s u).2.1 j;exact QG
theorem Cj.double(h:Cj A W p N)(M:N<(m+1)^3):∃(q:oy)(U:Finset<|Finset V),q≠0/\Bn q (3*m)/\Cj A U (p*q) (2*N):=let⟨q,e,c,H⟩:∃p:oy,p≠0/\Bn p (3*m)/\BS W (λx=>MY x p):=(by
 let I:=Fin<|#W+1;let⟨j⟩:=Function.Embedding.nonempty_of_card_le (by simpa[I,BX,yF]using(h.fw.tl M):yD I<=yD (BX m));let g(i:I):=exponent<|j i;let G:uj g:=eI.comp j.injective;let a(x:V)(i:I):=MY x<|Mj (g i) 1;let F(x:V):Ro #W:=
   { toFun:=λv=>∑i:I,v i*a x i
     map_add':=by simp_all[Pi.add_apply,add_mul,sS]
     map_smul':=λc v=>by simp[VF,mul_assoc]};let⟨v,b,d⟩:=HM F rfl<|λB b T a n=>XU λx X y=>let⟨t,H,_⟩:=h.Ep _ b _ a n x 0 0 0 le_rfl (by simpa) (by simpa);QG;let f:=∑i:I,Mj (g i) (v i);exact⟨f,λh=>b<|by ext i;let H:=congrArg (fun p : oy => p.coeff (g i)) h;simp[f,G.eq_iff]at H;exact H,Bn.sum _ _<|λi=>bB (j i)<|v i,let Q:=by funext x;change MY x f=∑i:I,v i*a x i;simp[f,map_sum,eval_monomial,a]
 by rwa[Q]⟩);⟨q,_,e,c,h.sf H⟩
end
theorem Jr A r:∃(W:Finset<|Finset V)(p:oy),Cj A W p ((2^r)^3)/\p≠0/\Bn p (18*2^r):=by induction r with
 |zero=>exact⟨{A},1,by constructor<;>simp,one_ne_zero,by simpa using(Bn.ct 1).mono ZS⟩
 |succ r o=>
  let⟨W,p,h,n,P⟩:=o;let m:=2^r;let i:2*(2*m^3)<(2*m+1)^3:=by nlinarith[zl<|m^3,zl<|m^2]
  let⟨a,X,k,f,H⟩:=h.double (m:=2*m) QG;let⟨b,Y,l,g,d⟩:=H.double (m:=2*m) QG;let⟨c,Z,i,j,e⟩:=d.double i;rw[pow_succ 2 r,(JR:(2^r*2)^3=2*(2*(2*(2^r)^3)))];exact⟨Z,_,e,mul_ne_zero (mul_ne_zero (mul_ne_zero n k) l) i,(((P.mul f).mul g).mul j).mono<|XO⟩
def vt o v(B:Finset V):=∃t:Real,o+t•v∈B
section
variable{j:Type*}
def Tc(P Q:j->V)(L:Finset j)B:={i∈L|vt (P i) (Q i) B}
end
variable{U:Type*}{L J:Finset U}{P Q:U->V}{k:Nat}
def tH(P Q:U->V)x i:=∃t:Real,x=P i+t•Q i
def Gt P Q(L:Finset U)x:=l (tH P Q x) L
theorem OS(b:Bn p m)(a:∀x∈A,MY x p=0)(n:∀i∈L,al (P i) (Q i) p≠0):∑x∈A,#(Gt P Q L x)<=#L*m:=by
 simp only[Gt,FW];rw[YF];suffices∀i∈L,(∑x∈A,if tH P Q x i then 1 else 0)<=m by simpa using ft this
 intro i H;rw[<-FW];let g:=al (P i) (Q i) p;exact le_trans (w (t:=K (λt=>P i+t•Q i) g.roots.toFinset) λx X=>by obtain⟨h,t,rfl⟩:=Qk X;exact QK ⟨t,UM.2<|(yA QG).2 (by grind[eA]:_=_),rfl⟩)<|Xd.trans<|(QM _).t<|(yI _).t<|b.V ..
def UQ P Q(L:Finset U):=let Z:=tH P Q;∀i∈L,∀j∈L,i≠j->∀x y,Z x i->Z x j->Z y i->Z y j->x=y
theorem Sr(A:Finset V):∃X:Ro 2,Ij X (A:Set V):=let⟨X,H,_⟩:=vd (e0 (K (λt=>t.1-t.2)<|A×ˢ A) 0) QG 0 1 zero_lt_one;ZG X λx h y Y e=>by by_contra n;exact H _ (Ys.2 ⟨QG,QK ⟨(x,y),QG,rfl⟩⟩)<|by rw[map_sub,e,sub_self]
def lX(P Q:U->V)(X:Ro 2)t i:=P i+((t-X (P i))/X (Q i))•Q i
theorem Lx P Q X t(i:U):tH P Q (lX P Q X t i) i:=ZG _ rfl
lemma LX{x}{i}{X}(H:X (Q i)≠0)(h:tH P Q x i):lX P Q X (X x) i=x:=by obtain⟨t,rfl⟩:=h;simp[lX,map_add,map_smul,smul_eq_mul,add_sub_cancel_left,mul_div_cancel_right₀ _ H]
abbrev LR{a b c}(H:a<b)d{X Y:Ro 2}{i j}(h:Y (lX P Q X a i)<Y (lX P Q X a j))(n:Y (lX P Q X b j)<Y (lX P Q X b i)):=let g(t:Real):=Y (lX P Q X t i)-Y (lX P Q X t j);sub_pos.1<|(sub_pos.2 n).te<|XX<|nonneg_of_mul_nonneg_left ((by simp[g,lX,map_add,map_smul,smul_eq_mul,div_eq_mul_inv];ring:(g c-g b)*(b-a)=(g b-g a)*(c-b)).s▸mul_nonneg QG (XY d))<|sub_pos.2 H
theorem Li(h:UQ P Q L)(I:∀i∈L,Q i≠0)(A:Finset V)(Z:0<k):k^2*(∑x∈A,#(Gt P Q L x))<=k^2*#L+3*#A*k^3+#L^2:=by
 let W:=tH P Q;let⟨X,Y,y,G⟩:∃X Y:Ro 2,Ij X (A:Set V)/\∀x∈A,∀i∈L,∀j∈L,i≠j->(Y (lX P Q X (X x) i)=Y (lX P Q X (X x) j)↔W x i/\W x j):=(by
  let R(i j:U):∃z,∀x,i∈L->j∈L->i≠j->W x i->W x j->x=z:=by
   by_cases M:∃y,W y i/\W y j;·let⟨y,C,d⟩:=M;exact⟨y,λx a b c u v=>h i a j b c x y u v C d⟩
   exact QA
  choose z Z using R;let⟨X,l⟩:=Sr<|nI 0<|(A∪(i0 (λt=>z t.1 t.2)<|L×ˢ L))∪i0 Q L;let o:=l.mono<|λx H=>Yt<|Vf _ H;let n (i)(C:i∈L):X (Q i)≠0:=λf=>I i C<|l (Yt<|FR _<|QF Q C)
    (Yr ..)<|f.t (map_zero X).s;let T (t:V×U):=lX P Q X (X t.1) t.2;let⟨Y,w⟩:=Sr<|i0 T<|A×ˢ L;refine⟨X,Y,o.mono<|λx H=>Vf _ H,?_⟩;intro x H i C j d g
  constructor;intro f;let r:=Lx P Q X (X x) i;let e:=(w (QK ⟨(x,i),ZL H C,rfl⟩)
     (QK ⟨(x,j),ZL H d,rfl⟩) f:lX P Q X (X x) i=lX P Q X (X x) j).s ▸ Lx P Q X (X x) j;exact(o (FR _<|QK ⟨(i,j),ZL C d,(Z i j _ C d g r e).s⟩) (Vf _ H)<|by rw[lX,map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _<|n i C];ring) ▸ And.intro r e;rintro⟨a,b⟩;rw[LX (n _ C) a,LX (n _ d) b]);let⟨f,K,r,O⟩:∃p:Nat->V,(∀i<#A,p i∈A)/\A=i0 p (fC #A)/\∀i j,i<j->j<#A->X (p i)<X (p j):=(by
  let S:=i0 X A;let e:=Fj y;let f:=S.orderEmbOfFin e;let d (i:Fin #A):∃x∈A,X x=f i:=QJ<|S.orderEmbOfFin_mem e i;choose g G a using d;let p (i:Nat):=if C:i<#A then g ⟨i,C⟩ else 0;let R (i)(C:i<#A):p i∈A:=by simpa[p,C] using G ⟨i,C⟩
  let H (i)(C:i<#A):X (p i)=f ⟨i,C⟩:=by simpa[p,C] using a ⟨i,C⟩
  exact⟨p,R,Subset.antisymm (by intro z Z;let⟨i,C⟩:=(show X z∈VS f by rw[S.range_orderEmbOfFin e];exact QF _ Z);exact QK ⟨i.1,XQ i.2,y (R _ i.2) Z<|(H _ i.2).t C⟩) QG,λi j c b=>by rw[H i<|c.t b,H j b];exact f.strictMono c⟩);let H (u):={i∈(fC #A)|W (f i) u};let F (i)(u):=Y<|lX P Q X (X<|f i) u;let M {u i}:i∈H u↔i<#A/\W (f i) u:=by simp[H]
 let hw (i j:Nat)(ij:i<j):#{u∈L|i∈H u/\j∈H u}<=1:=vi.2 λu g v l=>let⟨g,C,a⟩:=Qk g;let⟨l,c,b⟩:=Qk l;by by_contra s;exact(O i j ij (M.1 a).1).ne<|congrArg X<|h u g v l s _ _ (M.1 C).2 (M.1 c).2 (M.1 a).2 (M.1 b).2
 let D (i)(u)(g:u∈L)(v)(l:v∈L)(su:AA.M H i u)(_sv:AA.M H i v)(s:u≠v):F i u=F i v↔i∈H u/\i∈H v:=by let⟨j,a,d⟩:=su.2;let C:=d.tl (M.1 a).1;exact QG
 let B:=AA.nL H F;let z (u)(_:u∈L)(v)(_:v∈L)(_:u≠v):#{i∈(fC #A)|B i u v}<=1:=by
  let bA (i j:Nat)(C:B i u v)(a:B j u v)(b:j<#A)(d:i<j):False:=lt_asymm (LR (O i (i+1) XO XO) (by rcases(show i+1<=j from d).eq_or_lt with rfl|e;exact le_rfl;exact(O _ _ e b).le) C.2.2.1 C.2.2.2) a.2.2.1;exact vi.2 λi C j a=>let C:=Qk C;let⟨b,a⟩:=Qk a;le_antisymm (not_lt.1<|bA j i a C.2<|XM C.1)
  <|not_lt.1<|bA i j C.2 a<|XM b
 let C:=AA.x (n:=#A) zero_lt_one Z (λu _ i h=>(M.1 h).1) hw D z;simp at C;refine(XZ ?_).t C;simp only[Gt,FW];rw[YF];apply ft;intro u _;rw[<-FW];exact le_trans (fc (t:=i0 f<|H u) λx w=>let⟨o,w⟩:=Qk w;by rw[r] at o;obtain⟨i,C,rfl⟩:=QJ o;exact QK ⟨i,ZD C w,rfl⟩) Xd
def Rc P Q(L:Finset U)(A:Finset V)k:=∀x∈A,k<=#(Gt P Q L x)
lemma UQ.sub(h:UQ P Q L)(s:J⊆L):UQ P Q J:=λi a j H=>h i (s a) j<|s H
lemma UQ.rH(h:UQ P Q L)(f:∀i∈L,Q i≠0)(d:Rc P Q L A k)(K:3<=k):#A*k^3<=343*(k^2*#L+#L^2):=by
 by_cases l:k=3;subst k;have:=(by let E(x)(X:x∈A):∃t:U×U,t∈L×ˢ L/\t.1≠t.2/\tH P Q x t.1/\tH P Q x t.2:=let⟨i,j,_,g,a,_,e,_⟩:=KZ.1 XB;⟨(i,j),ZL (ZA g)<|ZA a,e,ZB g,ZB a⟩;rcases A.eN with b|b;simp[b];let⟨x,X⟩:=b;let⟨t,_⟩:=E x X;let:Nonempty<|U×U:=⟨t⟩;choose! f c using E;rw[sq,<-Fa];exact Fo f (λy Y=>QG) λy Y z Z d=>let H:=c z Z;by rw[<-d]at H;let⟨M,n,g,a⟩:=c y Y;exact h _ QG _ QG n y z g a QG QG:#A<=#L^2);simp;omega;let r:=k/4;let e:k<=7*r:=by omega
 let c:=(XZ<|by simpa using ft λx X=>(by omega:4*r<=k).t XB).t<|Li h f A (by omega:0<r);calc _<=#A*(7*r)^3:=XG
  _=343*(#A*r^3):=JR
  _<=343*(r^2*#L+#L^2):=QG
  _<=_:=by gcongr;omega
theorem cW(h:UQ P Q L)(a:∀i∈L,Q i≠0)(r:Rc P Q L A k)(K:3<=k)(l:#(Tc P Q L A)<=38*k^2):#A*k<=13377*#(Tc P Q L A):=by let J:=Tc P Q L A;apply YV (XB:0<k^2);exact ZZ<|le_trans (((h.sub YD).rH QG (λx X=>le_trans XB<|w λi b=>let⟨l,H⟩:=Qk b;ZD (QH<|ZJ l<|by obtain⟨t,rfl⟩:=H;exact ZG t X) H) K))<|(by rw[sq #J];gcongr:343*(k^2*#J+#J^2)<=343*(k^2*#J+38*k^2*#J))
theorem BT{α}(C:Finset<|Finset α):#(base C)<=∑B∈C,#B:=UL
theorem AG{w:Finset V->Nat}{N}(M:0<N)(K:0<k)(e:∑B∈W,w B<=N*(19*k^2))(f:∀B∈W,#B*N<=#A)(G:∀B∈W,w B<=38*k^2->#B*k<=13377*w B):2*(∑B∈W,#B)*k<=#A*k+26754*(∑B∈W,w B):=by let g(B):=w B<=38*k^2;let z:=l (λB=>¬g B) W;let d:=le_trans (by simpa using ft (s:=z)<|λB c=>(not_le.1<|show¬w B<=38*k^2 from(Qk c).2).le)<|(Xf YD).t e;let i:2*#z<=N:=jN;let J:=∑B∈(l g W),#B;let b:J+(∑B∈z,#B)=_:=Zr _ _ _;rw[<-b];nlinarith only[(by rw[Zl];refine(ft (g:=λB=>13377*w B) QG).t ?_;rw[<-VF];exact XZ<|Xf YD:J*k<=13377*(∑B∈W,w B)),nA k (by
 apply YV M;rw[mul_assoc,Zl];exact(NU 2<|by simpa using ft<|λB c=>f B<|ZA c).t<|by rw[<-mul_assoc,mul_comm #A];gcongr:2*(∑B∈z,#B)<=#A)]
end Sl
end
namespace DG
abbrev PC:=Complex×Complex
def Gn P:=∀S⊆P,2<#S->∀a b c:Complex,(∀z∈S,a*z+b*conj z+c=0)->a=0/\b=0/\c=0
structure Mp where
 a:Complex
 b:Complex
 c:Complex deriving DecidableEq
instance:CoeFun Mp<|λ_=>Complex->Complex:=⟨λf z=>f.a*z+f.b*conj z+f.c⟩
namespace Mp
def gH(f:Mp)P:=l (λz=>f z∈P) P
def g(f:Mp)P(o:PC):=l (λz=>f z∈P/\‖f z-o.2‖=‖z-o.1‖) P
theorem y(f:Mp)P o:f.g P o⊆f.gH P:=λz Z=>by obtain⟨h,H,-⟩:=Qk Z;exact QH QG
end Mp
def eL(x y:PC):=‖x.1-y.1‖=‖x.2-y.2‖
end DG
namespace GK
open MvPolynomial
variable{Y:Type*}{L:Finset Y}{m:Nat}
def Me(P z:Y->V)i j(t:Real):=z i≠z j/\P i+t•z i=P j+t•z j
def My P Q(L:Finset Y)m:=∃i∈L,∃(S:Finset Real)(j:Real->Y),m<#S/\(∀t∈S,j t∈L/\Me P Q i (j t) t)/\(Pb (Q i) S (λt=>Q<|j t)\/QB (Q i) S (λt=>Q<|j t))
abbrev mO P Q(w:(n0 L))(v:∀i∈L,Q i 0=1)iE(T:Y->Finset Real)(f:∀i∈L,42*m<#(T i))(l:∀i∈L,∀t∈T i,∃j∈L,Me P Q i j t):=(let⟨J,D,u,i,hi,M,s,HQ,z,G,x,y⟩:∃(J:Ch)(D:Nat)(u:V)(i:Y),i∈L/\D<=3*m/\Bn J.F D/\(∀j∈L,al (P j) (Q j) J.F=0)/\Sn (Q i) u J.m/\u 0=0/\J.m 0=0/\al (P i) (Q i) J.H≠0:=(by
  have f:∃n,(λn=>∃F:oy,F≠0/\Bn F n/\∀j∈L,al (P j) (Q j) F=0) n:=⟨3*m,gI P Q iE⟩;let D:=DZ f;let k:=IZ f<|gI P Q iE;let⟨F,b,U,HQ⟩:=yi f;let⟨W,a⟩:=w;let hp:0<D:=by by_contra! h;obtain⟨c,rfl⟩:=(U.mono h).t;aesop
  let l:∀w,d w F≠0->∃j∈L,al (P j) (Q j) (d w F)≠0:=λw hw=>by by_contra! H;exact aF f XO ⟨_,hw,U.y w,H⟩
  by_cases h:d eD F=0;let⟨i,hi,e⟩:=l _<|λo=>b<|nd (v W a) (HQ W a) o h;exact⟨⟨F,eB⟩,D,eD,i,hi,k,U,HQ,Bp<|v i hi,rfl,rfl,e⟩;let⟨i,hi,e⟩:=l _ h;exact⟨⟨F,eD⟩,D,eB,i,hi,k,U,HQ,sG<|v i hi,rfl,rfl,e⟩);let U:∀j∈L,Bs J.F D (P j)<|Q j:=λj b=>⟨HQ _ b,λp hp h=>ip (T:=T j) hp (by let q:=f j b;omega) λt H=>let⟨k,K,e,o⟩:=l _ b t H;h t (Q k)<|⟨by rw[o];exact aS (HQ k K) _,λa A=>let d:=congrFun A 0;by rw[Pi.smul_apply,smul_eq_mul,v k K,v j b,mul_one] at d;exact e<|by rw[A,<-d,one_smul]⟩⟩;let j:=λt=>if h:t∈T i then(l i hi t h).choose else i;let b (t:Real)(H:t∈T i):j t∈L/\Me P Q i (j t) t:=by simp only[j,dite_eq_left H];exact QG
 let n:Zn J.F D (P i) (Q i) (T i) _:=⟨HQ _ hi,Zz<|f i hi,by intro t H;obtain⟨c,-,r⟩:=b _ H;rw[r];exact(let C:=P<|j t;let O:=Q<|j t;let I:=t;⟨aS (U _ c).1 I,λp hp h=>aS ((U _ c).2 p hp λt z Z=>by rw[(show C+t•O=C+I•O+(t-I)•O by rw[add_assoc,<-add_smul];ring_nf)] at Z⊢;exact h _ z Z) I⟩),by intro t H a A;obtain⟨c,e,-⟩:=b _ H;let d:=congrFun A 0;rw[Pi.smul_apply,smul_eq_mul,v _ c,v i hi,mul_one] at d;exact e<|by rw[A,<-d,one_smul]⟩;let⟨S,B,g,h⟩:=J.dH s z n y G x;⟨i,hi,S,j,Zz<|f i hi,λt H=>b t<|B H,h⟩:My P Q L m)
structure CR(L:Finset Y)(P Q:Y->V)(E:Y->Y->Prop)(a:Y->Y->Real):Prop where
 UN:∀i∈L,Q i 0=1
 symm:∀i∈L,∀j∈L,E i j->E j i
 t:∀i∈L,∀j∈L,E i j->Me P Q i j (a i j)
 inj:∀i∈L,∀j∈L,E i j->∀k∈L,E i k->a i j=a i k->j=k
def eC(L:Finset Y)(E:Y->Y->Prop):Nat:=∑i∈L,#(l (E i) L)
variable{P Q:Y->V}{E:Y->Y->Prop}{a:Y->Y->Real}
theorem CR.r(h:CR L P Q E a){i}(g:i∈L):eC L E<=eC (e0 L i) E+2*#(l (E i) L):=let S:=e0 L i;let c:=zb i L;let H:#(l (E i) S)<=#(l (E i) L):=XG;by unfold eC;rw[<-add_sum_erase L _ g,nN rfl (λj J=>let b:_↔_:=⟨h.symm j (c J) i g,h.symm i g j<|c J⟩;by grind[filter_insert,xF]:∀j∈S,#(l (E j) L)=#(l (E j) S)+if E i j then 1 else 0),sS];grind[FW]
theorem CI(h:CR L P Q E a)(p:4*#L<=m^2)(w:¬My P Q L m):eC L E<=84*m*#L:=by induction L using EO with
 |_ L r=>by_cases q:L.Nonempty;let⟨i,o,D⟩:∃i∈L,#(L.filter<|E i)<=42*m:=(by by_contra! g;exact w<|mO P Q q h.UN (by nlinarith[nA (3*m+1) p,zl<|m^3]) _ (by intro i o;exact(Fj<|λj b k d=>h.inj _ o _ (Qk b).1 (Qk b).2 _ (Qk d).1 (Qk d).2)▸g i o)<|λi o t T=>by obtain⟨j,b,rfl⟩:=QJ T;grind[h.t i o j (Qk b).1 (Qk b).2]);let b:=JV o;let s:=b.1;let l:=r _ b ⟨λi o=>h.UN i<|s o,λi o j J=>h.symm i (s o) j<|s J,λi o j J=>h.t i (s o) j<|s J,λi o j J H k b=>h.inj i (s o) j (s J) H k<|s b⟩ QG<|λ⟨j,J,S,g,d,G,B⟩=>w ⟨j,b.1 J,S,g,d,λt T=>QG,B⟩;let A:=h.r o;rw[(Bo o).s,mul_add,mul_one];omega;simp[fy.1 q,eC]
end GK
open Complex (I)
namespace DG
def MF(x:PC):Complex:=(x.1+x.2)/2
def tn(x:PC):Complex:=I*(x.2-x.1)/2
def pos(x:PC):GK.V:=![0,(MF x).re,(MF x).im]
def vl(x:PC):GK.V:=![1,(tn x).re,(tn x).im]
def FL(x:GK.V):Complex:=⟨x 1,x 2⟩
@[simp] theorem oz x:pos x 0=0:=rfl
@[simp] theorem vz x:vl x 0=1:=rfl
@[simp] theorem fP x:FL (pos x)=MF x:=rfl
@[simp] theorem fv x:FL (vl x)=tn x:=rfl
lemma fa x y:FL (x+y)=FL x+FL y:=rfl
lemma fl(a:Real)x:FL (a•x)=(a:Complex)*FL x:=by apply kC<;>simp[FL]
theorem fE{x y}(h:x 0=y 0)(e:FL x=FL y):x=y:=by ext i;fin_cases i;exact h;exact congrArg Complex.re e;exact congrArg Complex.im e
lemma lO x:x.1=MF x+I*tn x:=by grind[MF,tn,KI]
lemma ro x:x.2=MF x-I*tn x:=by grind[MF,tn,KI]
abbrev MT:=GK.Me pos vl
variable{x y:PC}{s t:Real}
abbrev me(h:MT x y t):=by simpa[fa,fl,fP,fv]using(congrArg FL h.2)
lemma Mr(h:MT x y t):tn y-tn x≠0:=λe=>h.1<|fE rfl (sub_eq_zero.1 e).s
lemma MM(h:MT x y t)(H:MT x y s):t=s:=by grind[Jj,Mr h,me h,me H]
lemma eE(h:MT x y t):y.1-x.1=(-(t:Complex)+I)*(tn y-tn x)/\y.2-x.2=(-(t:Complex)-I)*(tn y-tn x):=by grind[lO y,lO x,me h,ro y,ro x]
theorem Md(h:MT x y t):eL y x:=by rw[eL,(eE h).1,(eE h).2,norm_mul,norm_mul,<-(by simp[sub_eq_add_neg]:conj (-(t:Complex)+I)=-(t:Complex)-I),Gj]
abbrev om h(e:x≠y):=(by refine⟨?_,fE ZS<|by simpa[fa,fl,fP,fv]using h⟩;intro H;let v:tn x=tn y:=congrArg FL H;grind[lO,ro,Ix,add_right_cancel]:MT x y t)
lemma iM{S:Finset Real}{j}(h:∀t∈S,MT x (j t) t):Ij j (S:Set Real):=λt T u H e=>MM (h t T) QG
lemma SL{u}{l a:Real}(b:u 0=0)(h:l•vl y=u+a•vl x):(l:Complex)*(tn y-tn x)=FL u:=by let e:=congrFun h 0;simp[Pi.smul_apply,Pi.add_apply,smul_eq_mul,vz,mul_one,b,zero_add]at e;subst a;let H:=congrArg FL h;grind[fa,fl,fv]
theorem PF{S}(g:(n0 S)){j:Real->PC}(h:∀t∈S,MT x (j t) t)(B:GK.Pb (vl x) S<|λt=>vl<|j t):∃f:Mp,∀t∈S,f (j t).1=(j t).2:=by let⟨u,k,i⟩:=B;let b:=FL u/conj (FL u);let q:b*conj (FL u)=_:=div_mul_cancel₀ _<|YM<|let⟨t,T⟩:=g;let⟨l,a,L,e⟩:=i t T;(SL k e)▸mul_ne_zero (oZ.2 L) (Mr<|h t T);refine ZG ⟨0,b,x.2-b*conj x.1⟩ λt T=>?_;let⟨l,a,L,e⟩:=i t T;let n:=SL k e;let⟨c,d⟩:=eE<|h t T;let H:=congrArg (conj) (by rw[c,<-n];ring:(l:Complex)*((j t).1-x.1)=(-(t:Complex)+I)*FL u);simp at H;apply mul_left_cancel₀<|oZ.2 L;let Y:=-(t:Complex)-I;linear_combination b*H-(d▸n▸JR:(l:Complex)*((j t).2-x.2)=Y*FL u)+Y*q
end DG
namespace DG
def FT(S:Finset Real)(f:Real->Complex):=∃A B C:Complex,∀t∈S,f t=A*(t:Complex)^2+B*t+C
theorem Fd(p q r s:Fin 3->Complex):∃a b c e:Complex,(a≠0\/b≠0\/c≠0\/e≠0)/\∀i,a*p i+b*q i+c*r i+e*s i=0:=by
 let h:¬LinearIndependent Complex (![p,q,r,s]):=λo=>let n:=o.fintype_card_le_finrank;by simp at n
 let⟨g,G,i,o⟩:=nY.1 h;refine⟨g 0,g 1,g 2,g 3,?_,?_⟩;by_contra! h;apply o;let⟨d,k,l,m⟩:=h;fin_cases i;exact d;exact k;exact l;exact m;intro j;let H:=congrFun G j;rw[Fin.sum_univ_four]at H;exact H
theorem fD{S}{p q r s}(P:FT S p)(i:FT S q)(j:FT S r)(k:FT S s):∃a b c e:Complex,(a≠0\/b≠0\/c≠0\/e≠0)/\∀t∈S,a*p t+b*q t+c*r t+e*s t=0:=by let⟨A,B,C,P⟩:=P;let⟨D,E,F,i⟩:=i;let⟨G,H,K,j⟩:=j;let⟨L,M,N,k⟩:=k;let⟨a,b,c,e,n,g⟩:=Fd ![A,B,C] ![D,E,F] ![G,H,K] ![L,M,N];let h:a*A+b*D+c*G+e*L=0:=g 0;let d:a*B+b*E+c*H+e*M=0:=g 1;let f:a*C+b*F+c*K+e*N=0:=g 2;refine⟨a,b,c,e,n,λt T=>?_⟩;rw[P t T,i t T,j t T,k t T];linear_combination(t:Complex)^2*h+(t:Complex)*d+f
end DG
open DG
namespace Sl
variable{L:Finset PC}{N:Nat}{i j:PC}{x:V}
lemma lA(h:tH DG.pos vl x i):x=DG.pos i+x 0•vl i:=by obtain⟨t,rfl⟩:=h;simp
lemma mG(H:tH DG.pos vl x i)(h:tH DG.pos vl x j)(n:i≠j):MT i j<|x 0:=by apply om _ n;simpa[fa,fl,fP,fv]using congrArg FL<|(lA H).s.t<|lA h
theorem unique L:UQ DG.pos vl L:=λ_i _ _j _ n _x _y H h K J=>(lA H).t<|(MM (mG H h n)<|mG K J n)▸(lA K).s
lemma DB{A}(R:Rc DG.pos vl L A 2)(P:#L<=N^2)(Z:¬My DG.pos vl L (2*N)):#A<=168*N*#L:=by
 let O:=tH DG.pos vl;let H(x)(r:x∈A):∃i j:PC,i∈L/\j∈L/\O x i/\O x j/\i≠j:=let⟨i,m,j,J,w⟩:=qi.1<|R x r;by grind[Qk m,Qk J]
 choose! f g z using H;let E(i j:PC):=∃x∈A,(f x=i/\g x=j)\/(f x=j/\g x=i);choose! b C using(λi j u=>u:∀i j,E i j->∃x∈A,(f x=i/\g x=j)\/(f x=j/\g x=i));let u(i j:PC)(h:E i j):i∈L/\j∈L/\O (b i j) i/\O (b i j) j/\i≠j:=QG;let F:=CI (by constructor;exact λ_ _=>rfl;exact QG;intro i _ j _ e;grind[mG];intro i _ j _ e c _ d Q;let M:=(lA (u _ _ e).2.2.1).t<|Q.s▸(lA (u _ _ d).2.2.1).s;grind:CR L DG.pos vl E<|λi j=>b i j 0) jN Z;rw[(JR:84*(2*N)=168*N)]at F;let T:=L.sigma<|λi=>l (E i) L;let S:#T=eC L E:=by simp[T,xi,eC];exact nN rfl λa _=>congrArg _<|by ext;simp only[FN]
 exact(Fo (λx=>(⟨f x,g x⟩)) (by intro x r;grind) λx r y Y k=>let⟨m,J,o,K,w⟩:=z x r;have v:=z y Y;have B:f x=f y:=congrArg Sigma.fst k;by rw[<-B,<-(QG:g x=g y)]at v;exact unique L _ m _ J w _ _ o K v.2.2.1 v.2.2.2.1).t<|S.le.trans F
end Sl
open Sl
namespace Dv
open MvPolynomial
variable{L R:Finset PC}{i j:PC}{x u:V}{A:Finset V}{N D k:Nat}{p:oy}{J:Ch}
def iN x i:=tH DG.pos vl x i
def lI p i:=al (pos i) (vl i) p=0
def sL i u j:=∃t:Real,MT i j t/\∃c a:Real,c≠0/\c•vl j=u+a•vl i
def Lm L N:=∀i∈L,∀u:V,u 0=0->#(l (sL i u) L)<=N
lemma Lm.sub(h:Lm L N)(s:R⊆L):Lm R N:=λi a u H=>(w<|UF _ s).t XB
abbrev lI.r(P:lI p i)(h:iN x i):=(lA h).s▸aS P _
theorem cf(s:Sn (vl i) u J.m)(o:lI J.F i)(d:lI J.F j)(h:iN x i)(X:iN x j)(f:i≠j)(n:MY x J.H≠0):∃a b c:Real,c≠0/\c•vl j=u+a•vl i+b•J.m/\MY x (J.first u)=b*MY x J.H/\MY x (J.snd u u)+2*a*MY x (J.snd (vl i) u)=0:=let Z:=o.r h;let⟨a,b,c,g,e⟩:=J.j s Z n<|⟨d.r X,λa H=>let b:=congrFun H 0;by simp at b;exact(mG h X f).1<|by rw[H,<-b,one_smul]⟩;⟨a,b,c,g,e,J.CS Z (Ar (d.r X) c) e,J.Cg Z (Ar (d.r X) c) e⟩
abbrev sx L x:=Gt DG.pos vl L x
def bL k s:=min k<|s-2
abbrev Cv P(n:¬lI p i)(X:∀x∈A,iN x i/\MY x p=0):=(by by_contra! h;apply n;refine ip (T:=K (λx=>x 0) A) P (by rwa[Fj<|λx h y k e=>(lA (X _ h).1).t<|by rw[e];exact(lA (X _ k).1).s]) λt b=>?_;apply ZK b;intro x a;exact(lA (X x a).1)▸QG:#A<=D)
def oE k L x:=bL k #(sx L x)^2
lemma gu(h:Lm L N)(s:∀i∈L,Sn (vl i) u J.m)(d:u 0=0)(e:J.m 0=0)(P:Bn J.F D)(a:∀x∈A,MY x J.H≠0)(c:∀i∈L,lI J.F i)(b:∀i∈L,¬lI J.H i):∑x∈A,oE k L x<=#L*(3*D*k+N):=by let G(x:V)(i:PC):=i∈sx L x/\2<#(sx L x);let B(i:PC):={x∈A|G x i};calc
 _<=∑x∈A,∑i∈L,if G x i then bL k #(sx L x)else 0:=by apply ft;intro x _;rw[<-kF,Fq,nsmul_eq_mul];by_cases g:2<#(sx L x);rw[(by ext i;simp only[FN,G,g,and_true];exact and_iff_right_of_imp λf=>ZA f:f0 (G x) L=_),oE,sq];exact Zj<|(min_le_right ..).t<|EY ..;grind[oE,bL]
 _=∑i∈L,∑x∈B i,bL k #(sx L x):=by rw[YF];simp[B,kF]
 _<=∑n∈L,(3*D*k+N):=ft λi f=>let E:=B i;let F:=s i f;let R:=λx X=>a x (Qk X).1;let S:=f;let T:=c;let z:=b i f;let b':=λx X=>ZB X;by
  by_cases U:lI (J.snd (vl i) u) i;let⟨w,hw,g⟩:∃w:V,w 0=0/\∀x,iN x i->MY x J.H≠0->∀j,iN x j->lI J.F j->i≠j->sL i w j:=(by
   unfold lI at U z;rw[Ch.snd,J.s<|T i S]at U;let⟨c,f⟩:=Dc z U;rw[pow_one]at f;refine⟨u+c•J.m,by simp[d,e],?_⟩;intro x h q j X r g;obtain⟨a,b,l,y,Q,C,-⟩:=cf F (T i S) r h X g q;exact⟨_,mG h X g,l,a,y,by rw[Q,mul_right_cancel₀ q<|(by rw[lA h,<-eA,f,yL,yM,eA]:_=c*MY x J.H).s.t C];abel⟩);exact le_trans ((let m:∀x∈E,i∈sx L x:=λx R=>(b' x R).1;let I:∀x∈E,∀j∈sx L x,i≠j->sL i w j:=λx a j c r=>g x (Qk (b' x a).1).2 (R x a) j (Qk c).2 (T j (Qk c).1) r;by let B (x:V):=e0 (sx L x) i;calc
    _<=∑x∈E,#(B x):=ft λx a=>by unfold B bL;rw[zF<|m x a];omega
    _=#(b0 E B):=(BU<|λx a y b n=>XU λj H c=>let H:=Ys.1 H;n<|unique L i S j (Qk H.2).1 H.1.s x y (Qk<|m x a).2 (Qk H.2).2 (Qk<|m y b).2 (Qk (Ys.1 c).2).2).s
    _<=_:=(fc λj H=>let⟨x,m,H⟩:=Xj H;by grind[Qk (Ys.1 H).2,(Ys.1 H).1.s]).t<|h i S w hw))<|qa ..;let y:#E<=3*D:=by refine Cv (J.n P ..) U λx a=>?_;let⟨b,Q⟩:=b' x a;let⟨j,g,l,e,n,o,q⟩:∃j∈sx L x,∃l∈sx L x,i≠j/\i≠l/\j≠l:=(by obtain⟨j,h,l,H,e⟩:=qi.1 (by rw[zF b];omega);exact QG);exact⟨ZB b,(let p:=ZB b;let v:=(ZB g);let B:=(ZB e);let C:=R _ a;by
   let⟨a,b,c,M,g,Q,K⟩:=cf F (T i S) (T j (Qk g).1) p v n C;let⟨r,F,t,Z,O,w,Y⟩:=cf F (T i S) (T l (Qk e).1) p B o C;by_contra W;rw[(mul_right_cancel₀ C<|Q.s.t w),(mul_right_cancel₀ W<|by linear_combination (K-Y)/2:a=r),<-O] at g;have d:c=t:=by simpa using congrFun g 0
   subst t;exact(mG v B q).1<|smul_right_injective _ M g)⟩
  calc _<=∑ _x∈E,k:=ft λx _=>min_le_left ..
   _=#E*k:=ZS
   _<=_:=(Zj y).t<|VN ..
 _=_:=ZS
abbrev cU L P a:=show∑x∈A,oE k L x<=(∑x∈A,oE k (l (lI p) L) x)+#{i∈L|¬lI p i}*(2*D*k)by
 let R:=l (lI p) L;let S:={i∈L|¬lI p i};let e(x:V):#(sx R x)+#(sx S x)=#(sx L x):=by simp only[sx,Sl.Gt,R,S,FW];exact Zr ..
 let C:=∑x∈A,#(sx S x);let g:C<=#S*D:=OS P a<|λi n=>(Qk n).2;calc
  _<=∑x∈A,(oE k R x+#(sx S x)*(2*k)):=by apply ft;intro x _;let H:=e x;exact(let a:=bL k<|#(sx L x);let b:=bL k<|#(sx R x);let e:b<=a:=by unfold a b bL;omega
   (by generalize h:a-b=d;rw[(XO:a=b+d)];ring:a^2=b^2+(a-b)*(a+b)).le.trans<|Nj (NB (by unfold a b bL;omega)<|by unfold a b bL;omega) _)
  _=(∑x∈A,oE k R x)+C*(2*k):=by rw[sS,Zl]
  _<=_:=jN
lemma Gf(h:Lm L N)(P:Bn p D)(n:p≠0)(f:∀x∈A,MY x p=0):∑x∈A,oE k L x<=#L*(5*D*k+N):=by induction D generalizing A p L with
 |zero=>let⟨a,c⟩:=P.t;simp[(QA:A=∅)]|succ D z=>
  let R:=l (lI p) L;have r:R⊆L:=YD;have g:#R+#{i∈L|¬lI p i}=#L:=cA ..;have o:∑x∈A,oE k R x<=#R*(5*(D+1)*k+N):=by
   rcases R.eN with b|b;simp[b,oE,bL,sx,Sl.Gt];have X:∀i∈R,lI p i:=λ_ s=>ZB s;let⟨u,v,y,V,w,q⟩:∃u v:V,u 0=0/\v 0=0/\(∀i∈R,Sn (vl i) u v)/\d v p≠0:=(by let⟨i,s⟩:=b;by_cases h:d eD p=0;exact⟨eD,eB,rfl,rfl,λ_ _=>Bp<|vz _,λe=>n<|nd (vz _) (X i s) e h⟩;exact⟨eB,eD,rfl,rfl,λ_ _=>sG<|vz _,h⟩);let J:Ch:=⟨p,v⟩;let j:=h.sub r;have c:∑x∈A,oE k R x<=(∑x∈l _ A,oE k (l (lI J.H) R) x)+#{i∈R|¬lI J.H i}*(5*(D+1)*k+N):=(by
    let B:={x∈A|MY x J.H=0};let Z:={x∈A|¬MY x J.H=0};let S:={i∈R|¬lI J.H i};let T:=cU (k:=k) (A:=B) R (J.b P)<|λ_ X=>(Qk X).2;let e:∑x∈Z,oE k R x<=#S*(3*(D+1)*k+N):=by
     let b:∑x∈Z,oE k R x=∑x∈Z,oE k S x:=nN rfl λx e=>let Q:sx R x=sx S x:=by ext i;simp only[sx,Sl.Gt,S,FN];exact⟨λ⟨s,c⟩=>ZJ ⟨s,λb=>(Qk e).2<|es<|b.r c⟩ c,λj=>ZJ j.1.1 j.2⟩
      by rw[oE,oE,Q]
     rw[b];exact gu (j.sub YD) QA y V P (λ_ e=>(Qk e).2) QA<|λ_ s=>(Qk s).2
    rw[<-(Zr _ _ _:(∑x∈B,oE k R x)+∑x∈Z,oE k R x=∑x∈A,oE k R x)];exact(NJ T e).t<|le_of_eq<|by unfold S;ring);refine c.t ?_;have s:=z (A:={x∈A|MY x J.H=0}) ((h.sub r).sub
   <|KF (lI J.H) R) (P.y v) q<|λ_ X=>(Qk X).2;have T:#(l (lI J.H) R)+#{i∈R|¬lI J.H i}=#R:=cA ..;rw[<-T,add_mul];exact QG
  refine(cU L P f).t ?_;rw[<-g,add_mul];exact QG
theorem BR(h:Lm L N)(n:Rc DG.pos vl L A k)(K:3<=k)(r:Nat)(c:N<=2^r*k)(a:2^r*k<=2*N)(f:#L<=N^2):#A*k^2<=1016868*#L*N:=by
 have z:=unique L;have y:∀i∈L,vl i≠0:=λ_ _ e=>by have:=congrFun e 0;simp at this
 have f:=f.t<|Nw c 2;by_cases e:r=0;subst r;simp only[pow_zero,one_mul]at f a;apply NN _ (XO:0<k);grind[((z.rH y n K).t<|NU 343<|Nj
   (show#L^2<=k^2*#L by rw[sq #L];gcongr) _),NU (#L*k) a,zl<|#L*N*k];let⟨o,p,d,T,P⟩:=Jr A r;let m:=2^r;have g:2<=m:=Nat.one_lt_pow XO XD;let w(B:Finset V):=#(Tc DG.pos vl L B);have b:∑B∈o,#(Tc DG.pos vl L B)<=#L*((18*2^r)+1):=(by simp only[Tc,FW];rw[YF];simpa using ft (s:=L)<|λi _=>show(∑B∈o,if vt (DG.pos i) (vl i) B then 1 else 0)<=(18*2^r)+1 by rw[<-FW];exact(let D:=18*2^r;let O:=d;let I:=DG.pos i;let v:=vl i;by let R:=(al I v p).roots.toFinset;let r:=(QM _).t<|(yI _).t<|P.V I v;let H:=l (vt I v) o;choose! f g using show∀B∈H,∃t:Real,I+t•v∈B from λ_ u=>(Qk u).2;let j(B):=#(l (λt=>t<f B) R);let C (B)(u:B∈H)(T)(c:T∈H)(n:B≠T)(k:f B<=f T):j B<j T:=let b:=(Qk u).1;let⟨t,K,a⟩:=O.Ep _ b _ (Qk c).1 n I v _ _ k (g B u)<|g T c;card_lt_card<|(ssubset_iff_of_subset QG).2<|⟨t,QH ⟨(UM.2<|(yA<|λa=>O.clear _ (mm.2 ⟨B,b,g B u⟩)<|aZ.1 a _).2 (by rw[eA,a]:_=_)),K.2⟩,λe=>QG⟩;rw[<-Yc<|D+1];exact Fo j (λB _=>XQ<|ZN<|YE.t r) λB b T d a=>QG));have q:=le_trans b<|XZ (by change 18*m+1<=19*m;omega);have C:=AG bP (XO:0<k) (ZW<|q.t<|ZT f) d.ma
 <|λB G=>cW z y (λx X=>n x<|(d.sub B G) X) K;let U:={x∈A|MY x p=0};let Z:=U;have Y:#U*k^2<=9*(#L*(5*(18*2^r)*k+N)):=(by let Z:=U;let H:=Gf (k:=k) (A:=Z) h P T<|λ_ X=>(Qk X).2;calc _=_:=by simp[Z]
   _<=∑x∈Z,9*oE k L x:=ft λx X=>let H:k<=#(sx L x):=n x (Qk X).1;(Nw (show k<=3*bL k #(sx L x) by unfold bL;omega) 2).t<|by rw[mul_pow];exact le_rfl
   _<=_:=by rw[<-VF];exact XZ H);have M:=(fc<|by intro x X;by_cases e:MY x p=0;exact Vf _<|QH<|ZJ X e;exact FR _<|d.ve x X e).t<|YG.t<|Nj
   (BT o) _;nlinarith only[nA (k^2) M,Y,nA k C,nA k<|(XZ b).t<|by change 2*(#L*(18*m+1))<=#L*(37*m);rw[mul_left_comm];exact XZ XO,(by
  rw[mul_assoc,mul_assoc];exact XZ<|XZ a:#L*(37*m)*k<=#L*(37*(2*N))),NU #L a,zl<|#L*N]
abbrev ir(h:Lm L N)(d:Rc DG.pos vl L A k)(K:2<=k)(e:k<=N)(c:#L<=N^2)f:=(by
 rcases K.eq_or_lt with b|b;subst k;have:=DB d c f;linarith[this,zl #A];let⟨r,H,a⟩:∃r:Nat,N<=2^r*k/\2^r*k<=2*N:=(by let H:∃r:Nat,N<=2^r*k:=⟨N,(Yw).le.trans<|NQ _ XO⟩;refine⟨DZ H,yi H,?_⟩;rcases(Nat.eq_zero_or_eq_succ_pred _|>.imp_right λh=>ZG _ h:DZ H=0\/∃r,DZ H=r+1)with a|⟨r,a⟩;rw[a,pow_zero,one_mul];omega;rw[a,pow_succ];grind[DZ]);exact BR h d b r H a c:#A*k^2<=1016868*#L*N)
end Dv
namespace Sl
variable{X:Finset Complex}{L:Finset PC}{i:PC}
structure Tw(J:Complex->Complex):Prop where
 j:∀z w,‖J z-J w‖=‖z-w‖
 k:∀f:Mp,∃g:Mp,∀z:Complex,f z=J (g z)
variable{J:Complex->Complex}
lemma Tw.inj(h:Tw J):uj J:=λz w e=>sub_eq_zero.1<|norm_eq_zero.1<|by rw[<-h.j,e,sub_self,norm_zero]
lemma ti:Tw id:=⟨ZS,QA⟩
theorem tw:Tw (conj:Complex->Complex):=⟨λz w=>by rw[<-map_sub,Gj],λf=>⟨⟨conj f.b,conj f.a,conj f.c⟩,λz=>by simp;ring⟩⟩
lemma Tw.neg(h:Tw J):Tw<|λz=>-J z:=⟨λz w=>by rw[(JR:-J z- -J w=J w-J z),h.j,norm_sub_rev],λf=>let⟨g,Z⟩:=h.k ⟨-f.a,-f.b,-f.c⟩;⟨g,λz=>(Z z)▸JR⟩⟩
def wS(J:Complex->Complex)(i:PC):PC:=(i.1,J i.2)
lemma Tw.b(h:Tw J):uj<|wS J:=λ_ _ e=>Ix (Prod.mk.inj e).1<|h.inj (Prod.mk.inj e).2
theorem Tw.d(_c:Tw J)(H:i∈K (wS J) L)(s:L⊆X×ˢ X):i.1∈X/\∃z∈X,J z=i.2:=by apply ZK H;exact λt h=>let a:=QV<|s h;⟨a.1,t.2,a.2,rfl⟩
end Sl
namespace Dv
variable{x u:V}
lemma TH{x}(o:u 0=0):∃f:Mp,∀j,sL x u j->f j.1=j.2:=by by_cases U:FL u=0;exact⟨⟨0,0,0⟩,λj⟨t,h,l,a,g,e⟩=>(mul_ne_zero (oZ.2 g) (Mr h)<|(SL o e).t U).elim⟩;let b:=FL u/conj (FL u);refine ZG ⟨0,b,x.2-b*conj x.1⟩ λj w=>?_;let⟨t,h,l,a,g,e⟩:=w;let n:=SL o e;let⟨c,d⟩:=eE h;let H:=congrArg (conj) (by rw[c,<-n];ring:(l:Complex)*(j.1-x.1)=(-(t:Complex)+I)*FL u);simp at H;apply mul_left_cancel₀<|oZ.2 g;linear_combination b*H-(d▸n▸JR:(l:Complex)*(j.2-x.2)=(-(t:Complex)-I)*FL u)+(-(t:Complex)-I)*(div_mul_cancel₀ _<|YM U:b*conj (FL u)=_)
end Dv
end Nr
end
