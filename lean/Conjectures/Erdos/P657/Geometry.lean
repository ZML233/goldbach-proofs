import Conjectures.Erdos.P657.Algebra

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
namespace DG.Ci
open Matrix
abbrev V:=Fin 3->Complex
abbrev M:=Matrix (Fin 3) (Fin 3) Complex
def PO(z:Complex):V:=![z,conj z,1]
def t(Q:M)z:=PO z⬝ᵥ Q*ᵥ PO z=0
def k (F Q : M) : M := Fᵀ * Q * F
lemma g{Q} (h : Q.IsSymm) F :
    (k F Q).IsSymm := by
  show (k F Q)ᵀ = k F Q
  rw [k, xT, xT, transpose_transpose, h.eq, VM]
lemma U F Q(v w:V):v⬝ᵥ(k F Q)*ᵥ w=F*ᵥ v⬝ᵥ Q*ᵥ F*ᵥ w:=by rw[k,<-VV,<-VV,rx,vecMul_transpose]
lemma Pu F Q:(k F Q).det=F.det^2*Q.det:=by rw[k,det_mul,det_mul,det_transpose];ring
variable{P S:Finset Complex}
theorem o(h:Gn P)(s:S⊆P)(c:2<#S)(u:V)(d:∀z∈S,u⬝ᵥ PO z=0):u=0:=by let⟨H,a,b⟩:=h S s c (u 0) (u 1) (u 2) (λz Z=>by simp_all[dotProduct,PO,Ov,add_assoc]);funext i;fin_cases i;exact H;exact a;exact b
lemma FM(h:Gn P)(s:S⊆P)(e:2<#S):∃(F:M)(x:Fin 3->Complex),IsUnit F.det/\(∀i,x i∈S)/\∀i j,F j i=PO (x i) j:=by let⟨x,y,z,X,c,d,Y,Z,H⟩:=KZ.1 e;let u:=![x,y,z];let F:=Matrix.of λj i=>PO (u i) j;refine⟨F,u,?_,?_,λi j=>rfl⟩;rw[<-UD,<-vecMul_injective_iff_isUnit];intro a b B;change a ᵥ*F=b ᵥ*F at B;let A(i:Fin 3):=congrFun (by rw[sub_vecMul,B,sub_self]:(a-b) ᵥ*F=0) i;apply sub_eq_zero.1;apply o h (S:={x,y,z});grind;simp[Y,Z,H];intro p f;simp at f;rcases f with rfl|rfl|rfl;exact A 0;exact A 1;exact A 2;intro i;fin_cases i;exact X;exact c;exact d
abbrev PG{Q F:M}{x:Fin 3->Complex}(v:∀z∈S,t Q z)(h:∀i,x i∈S)(p:∀i j,F j i=PO (x i) j)(i:Fin 3):=let H:=U F Q (Pi.single i 1)<|Pi.single i 1;by rw[(by funext j;simp[xV,p]:F*ᵥ Pi.single i 1=PO (x i)),v _<|h i]at H;exact YM H
lemma Dd{A:M}(s:A.IsSymm)(z:∀i,A i i=0):A.det=2*A 0 1*A 0 2*A 1 2:=by rw[det_fin_three,z,z,z,s.apply 0 1,s.apply 0 2,s.apply 1 2];ring
abbrev FO{A:M}s z(d:A.det=0):=(by rw[Dd s z]at d;rcases mul_eq_zero.1 d with h|h;rcases mul_eq_zero.1 h with h|h;exact⟨![0,0,2],![A 0 2,A 1 2,0],λw=>by simp[xV,dotProduct,Ov,z,s.apply 0 1,s.apply 0 2,s.apply 1 2,(mul_eq_zero.1 h).rl ZS];ring⟩;exact⟨![0,2,0],![A 0 1,0,A 1 2],λw=>by simp[xV,dotProduct,Ov,z,s.apply 0 1,s.apply 0 2,s.apply 1 2,h];ring⟩;exact⟨![2,0,0],![0,A 0 1,A 0 2],λw=>by simp[xV,dotProduct,Ov,z,s.apply 0 1,s.apply 0 2,s.apply 1 2,h];ring⟩:∃(u v:V),∀w:V,w⬝ᵥ A*ᵥ w=(u⬝ᵥ w)*(v⬝ᵥ w))
theorem NL(h:Gn P)(H:S⊆P)(e:4<#S)(u v:V)(c:∀z∈S,(u⬝ᵥ PO z)*(v⬝ᵥ PO z)=0):u=0\/v=0:=by let g:=λz=>u⬝ᵥ PO z=0;let d:=cA (s:=S) g;by_cases a:2<#(l g S);exact Or.inl<|o h QG a u QG;right;apply o h (YD.t H) XB;intro z Z;grind[Qk Z]
theorem Nn(h:Gn P)(s:S⊆P)(c:4<#S){Q}(q:Q.IsSymm)(b:∀z∈S,t Q z)(n:Q≠0):Q.det≠0:=let⟨J,x,f,X,p⟩:=FM h s XO;λd=>let⟨u,v,H⟩:=FO (g q J) (PG b X p) (by rw[Pu,d,MZ]);let K:=J⁻¹;let e(w:V):=by let a:=H<|K*ᵥ w;rwa[U,VV,mul_nonsing_inv J f,one_mulVec,rx u,rx v]at a
 n<|(λ(z:∀v:V,v⬝ᵥ Q*ᵥ v=0)=>(by ext i j;let p:=z<|Pi.single i 1+Pi.single j 1;rw[mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,z _,z _]at p;simp[q.apply i j]at p;exact p:Q=0)) λw=>by rw[e];rcases(NL h s c _ _<|λz Z=>by rw[<-e];exact b z Z)with h|h<;>simp[h]
abbrev Of h(s:S⊆P)c{F:M}{x:Fin 3->Complex}(f:IsUnit F.det)(X:∀i,x i∈S)p{Q:M}q v n:=show k F Q 0 1≠0 from λe=>(by rw[Pu];exact mul_ne_zero (pow_ne_zero _ f.ne_zero)<|Nn h s c q v n:(k F Q).det≠_)<|by rw[Dd (g q F)<|PG v X p,e];ring
theorem pO(h:Gn P)(s:S⊆P)(d:4<#S){Q R:M}(q:Q.IsSymm)(r:R.IsSymm)(v:∀z∈S,t Q z)(w:∀z∈S,t R z)(n:Q≠0):∃c:Complex,R=c•Q:=by
 let⟨J,x,f,X,p⟩:=FM h s XO;let c:=k J R 0 1/k J Q 0 1;refine⟨c,sub_eq_zero.1 ?_⟩;let V:=R-c•Q;let Z(z)(A:z∈S):t V z:=by grind[t,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_zero,sub_zero]
 by_contra H;let K:=Of h s d f X;apply K p (r.sub<|q.smul c) Z H;rw[(by grind[k,mul_sub,xL,sub_mul,KM]:k J V=k J R-c•k J Q),Matrix.sub_apply,xm,smul_eq_mul,(rfl:c=_),div_mul_cancel₀ _<|K p q v n,sub_self]
end DG.Ci
namespace DG
namespace Mp
def t(f:Mp):=(f.b=0/\‖f.a‖=1)\/(f.a=0/\‖f.b‖=1)
def mX(f:Mp):=f.a≠0/\f.b≠0
def j(f:Mp)P o:=K f<|f.g P o
end Mp
end DG
namespace DG.Ci
open Matrix
def h(f:Mp):M:=!![f.a,f.b,f.c;conj f.b,conj f.a,conj f.c;0,0,1]
def m(z:Complex):M:=let Z:=conj z;!![0,1,-Z;1,0,-z;-Z,-z,2*z*Z]
def X(f:Mp):=f.a*conj f.a-f.b*conj f.b
def se(f:Mp):=f.a*conj f.a+f.b*conj f.b
def y(f:Mp)(o:PC):M:=k (h f) (m o.2)-m o.1
def Y(f:Mp)(o:PC):M:=k (h f).adjugate (m o.1)-(X f^2)•m o.2
lemma u f z:h f*ᵥ PO z=PO (f z):=by funext i;fin_cases i<;>simp[xV,dotProduct,PO,h,Ov]<;>ring
lemma Ld f:(h f).det=X f:=by simp[det_fin_three,h,X]
theorem jr f:conj (X f)=X f:=by simp[X,map_sub,map_mul];ring
lemma j z w:PO w⬝ᵥ m z*ᵥ PO w=2*(‖w-z‖:Complex)^2:=by
 let h:(w-z)*conj (w-z)=_:=by rw[Ej,ox,kR]
 simp[PO,m,xV,dotProduct,Ov];rw[map_sub]at h;linear_combination 2*h
theorem p z : (m z).IsSymm := by
  show (m z)ᵀ = m z
  ext i j
  fin_cases i <;> fin_cases j <;> rfl
theorem SS f o:(y f o).IsSymm:=(g (p _) _).sub<|p _
theorem tM f o:(Y f o).IsSymm:=(g (p _) _).sub<|(p _).smul _
lemma n f o:k (h f) (Y f o)=-(X f^2)•y f o:=by
 let x(F Q:M):k F _=F.det^2•Q:=by rw[(by simp[k,xT,VM]:k F (k F.adjugate Q)=k (F.adjugate*F) Q),adjugate_mul,k,transpose_smul,transpose_one,KM,xL,Matrix.one_mul,Matrix.mul_one,smul_smul,sq]
 let sub(F Q R:M)(c:Complex):k F (Q-c•R)=k F Q-c•k F R:=by grind[k,mul_sub,xL,sub_mul,KM]
 rw[Y,sub,x,Ld,y,neg_smul,smul_sub,neg_sub]
lemma Se{f}{P}{o}{z}(h:z∈f.g P o):t (y f o) z:=by rw[t,y,sub_mulVec,dotProduct_sub,U,u,j,j,(ZB h).2,sub_self]
theorem Te{f}{P}{o}{z}(Z:z∈f.j P o):t (Y f o) z:=by apply ZK Z;intro x X;unfold t at*;rw[<-u,<-U,n,smul_mulVec,dotProduct_smul,(Se X),smul_zero]
lemma z f o:y f o 0 0=2*f.a*conj f.b:=by simp[y,k,h,m,xM,Ov];ring
lemma c f o:y f o 1 1=2*f.b*conj f.a:=by simp[y,k,h,m,xM,Ov];ring
lemma x f o:y f o 0 1=se f-1:=by simp[y,k,h,m,se,xM,Ov];ring
lemma e f o:Y f o 1 1=-2*f.a*f.b:=by simp[Y,k,h,m,Mf,xM,Ov];ring
lemma TA f o:Y f o 0 1=se f-X f^2:=by simp[Y,k,h,m,Mf,se,xM,Ov];ring
lemma Z f o:y f o 0 0*y f o 1 1=se f^2-X f^2:=by rw[z,c,se,X];ring
lemma TP f o:Y f o 0 0*Y f o 1 1=se f^2-X f^2:=by rw[(λf o=>(by simp[Y,k,h,m,Mf,xM,Ov];ring:Y f o 0 0=-2*conj f.a*conj f.b)),e,se,X];ring
lemma PN{f}(h:f.mX):se f^2-X f^2≠0:=by rw[<-Z f (0,0),z,c];exact mul_ne_zero (mul_ne_zero (mul_ne_zero ZS h.1)<|(map_ne_zero _).2 h.2)<|mul_ne_zero (mul_ne_zero ZS h.2)<|(map_ne_zero _).2 h.1
theorem SO{f}(H:f.mX)o:y f o≠0:=λh=>PN H<|(Z f o)▸h▸ZS
lemma dt{f}(d:X f≠0)o:(Y f o).det=-(X f^4)*(y f o).det:=let e:=congrArg Matrix.det<|n f o;by rw[Pu,Ld,Mq,yf]at e;grind[mul_left_cancel₀,pow_ne_zero]
private theorem Ju{a b d e:Complex}(A:a≠0)(D:d≠0)(r:conj d=d)(S:conj e=e)(hp:b^2=a^2)(q:b^3*d^4=a^3*e^4):b=a/\e^2=d^2:=by
  obtain⟨x,X⟩:=Oj.1 r;obtain⟨y,Y⟩:=Oj.1 S;rw[X,Y]at q⊢;rw[X]at D;have n:x≠0:=by exact_mod_cast D
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hp with h|h
  · rw[h]at q;have u:=mul_left_cancel₀ (pow_ne_zero _ A) q;have t:x^4=y^4:=by exact_mod_cast u
    refine⟨h,?_⟩;have r:(x^2)^2=(y^2)^2:=by simpa[<-pow_mul]using t
    have S:=(sq_eq_sq₀ (sq_nonneg x)<|sq_nonneg y).1 r;exact_mod_cast S.s
  · rw[h]at q;have u:(x:Complex)^4=-(y:Complex)^4:=by
      apply mul_left_cancel₀<|pow_ne_zero 3 A
      linear_combination-q
    have t:x^4=-y^4:=by exact_mod_cast u
    have H:0<x^4:=by positivity
    linarith[show 0<=y^4 by positivity]
private theorem rz{a x y D:Complex}(A:a≠0)(n:x^2-D≠0)(hp:y^2-D=a^2*(x^2-D))(u:y-1=a*(x-1))(v:y-D=a*(x-D)):a=1:=by
  have h:(a-1)*(D-1)=0:=by linear_combination v-u
  rcases mul_eq_zero.1 h with h|h;·exact sub_eq_zero.1 h
  · have e:=sub_eq_zero.1 h
    subst D;have X:x-1≠0:=by
      intro X;apply n;rw[sub_eq_zero.1 X]
      norm_num
    apply sub_eq_zero.1;apply mul_left_cancel₀<|mul_ne_zero A X
    linear_combination((y+1+a*(x-1))*u-hp)/2
variable{P:Finset Complex}
theorem No(h:Gn P){S}(s:S⊆P)(k:2<#S)(Q:M)(q:Q.IsSymm)(n:Q.det≠0)(v:V)(m:v 2=0)(l:∀z∈S,(PO z+v)⬝ᵥ Q*ᵥ (PO z+v)=PO z⬝ᵥ Q*ᵥ PO z):v=0:=by
 let K:=Q*ᵥ v;let w:=K;let W(z)(Z:z∈S):2*(w⬝ᵥ PO z)+(w⬝ᵥ v)=0:=let H:=l z Z;by rw[mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,rx v,<-mulVec_transpose,q.eq,dotProduct_comm (PO z) K,dotProduct_comm v K]at H;linear_combination H
 let⟨a,b,c⟩:=(h _ s k (2*w 0) (2*w 1) (2*w 2+w⬝ᵥ v)<|by intro z Z;let H:=W z Z;simp[dotProduct,PO,Ov]at H⊢;linear_combination H);let d:=(mul_eq_zero.1 a).rl ZS;let e:=(mul_eq_zero.1 b).rl ZS;apply(mulVec_injective_iff_isUnit.2<|(UD Q).2<|isUnit_iff_ne_zero.2 n);rw[mulVec_zero];show w=0;funext i;fin_cases i;exact d;exact e;exact(by simpa[dotProduct,Ov,d,e,m]using c)
end DG.Ci
namespace DG
def QO(S:Finset Complex)a:=∃r c d e:Complex,∀z∈S,a*z^2+conj a*conj z^2+c*z+d*conj z+e+r*z*conj z=0
section
variable{S P:Finset Complex}
theorem qN{A B C D E}(h:∀z∈S,‖A*z+B*conj z+C‖=‖D*z+E‖):QO S<|A*conj B:=by
 let V:=conj C;refine⟨A*conj A+B*conj B-D*conj D,A*V+C*conj B-D*conj E,B*V+C*conj A-E*conj D,C*V-E*conj E,λz Z=>?_⟩;let e:(A*z+B*conj z+C)*conj _=(D*z+E)*conj (D*z+E):=by rw[Ej,Ej,ox,ox,h z Z]
 simp at e⊢;linear_combination e
abbrev Mp.e(f:Mp)P o:=let V:=conj f.a;(let d:=V*f.a-f.b*conj f.b;qN λz Z=>by obtain⟨x,h,rfl⟩:=QJ Z;rw[(show V*f x+-f.b*conj (f x)+(-(V*f.c)+f.b*conj f.c-d*o.1)=d*(x-o.1)by simp;ring),(JR:d*f x+-d*o.2=d*(f x-o.2)),norm_mul,norm_mul,(ZB h).2]:QO (f.j P o) _)
end
instance:Inhabited Mp:=⟨⟨0,0,0⟩⟩
def MP P m:=l (λx=>∃f:Mp,∃o:PC,f.mX/\m<#(f.g P o)/\f x.1=x.2)<|P×ˢ P
end DG
namespace DG.Ci
open Matrix
theorem tQ{α}{S}(z:α->Complex)(h:∀i∈S,∀j∈S,(z i)^2=(z j)^2):#(K z S)<=2:=by rcases S.eN with H|⟨i,hi⟩;simp[H];exact(w (λJ W=>QG:K z S⊆{z i,-z i})).t<|by simpa using(je (z i) {-z i})
end DG.Ci
namespace Dv
section
variable{P S T:Finset Complex}{a b c:Complex}{m:Nat}
def Th P m:=∀S⊆P,m<6*#S->∀a b c:Complex,(∀z∈S,a*z+b*conj z+c=0)->a=0/\b=0/\c=0
theorem tZ(t:2<#T)(p:∀z∈T,a*z^2+b*z+c=0):a=0/\b=0/\c=0:=YQ<|KZ.1 t
theorem Th.p(h:Th P m)(n:S⊆P)(o:m<3*#S)(J:a≠0)(q:QO S a):Gn S:=by
 intro T M K u v w j;by_cases V:v=0;let⟨x,B,y,Y,L⟩:=qi.1 (XO:1<#T);grind;let s:=-u/v;let t:=-w/v;let l(z)(Z:z∈T):conj z=s*z+t:=YQ<|j z Z;let⟨r,c,d,e,q⟩:=q;let b:=(starRingEnd ℂ) a;let g:∀z∈S,(-s*z+1*conj z+-t)*((b*s+r)*z+b*conj z+(b*t+d))=0:=(let⟨H,i,j⟩:=tZ (a:=a+b*s^2+r*s) (b:=2*b*s*t+c+d*s+r*t) (c:=b*t^2+d*t+e) K (by
  intro z Z;grind[M Z,q z<|M Z,l z Z]);λz Z=>by linear_combination q z Z-z^2*H-z*i-j);let A(z:Complex):=-s*z+1*conj z+-t=0;let D:6*#(f0 A S)<=m:=by by_contra! H;exact one_ne_zero (h _ QG H (-s) 1 (-t) QG).2.1
 let R:=#{z∈S|¬A z};let G:6*R<=m:=by by_contra! H;exact J<|YM (h _ QG H _ (conj a) _<|λz Z=>(mul_eq_zero.1<|g z<|ZA Z).rl (Qk Z).2).2.1
 let:#(f0 A S)+R=#S:=cA A;omega
end
variable{P:Finset Complex}{m:Nat}{j:Real->PC}{x:PC}{U:Finset Real}
lemma fY(s:Th P m)(B:∀t∈U,(j t).1∈P)(y:m<#(K (λt=>(j t).1) U))(l:Real->Real)(L:∀t∈U,l t≠0)(q:FT U<|λt=>l t)(n:FT U<|λt=>(l t:Complex)*(j t).1)(r:FT U<|λt=>(l t:Complex)*(j t).2):∃f:Mp,∀t∈U,f (j t).1=(j t).2:=by
 let⟨a,b,c,e,w,u⟩:=fD n (let⟨A,B,C,e⟩:=n;⟨conj A,conj B,conj C,QA⟩:FT U<|λt=>conj<|(λt=>↑(l t)*(j t).1) t) q r;let p:∀t∈U,a*(j t).1+b*conj (j t).1+c+e*(j t).2=0:=λt i=>let h:=u _ i;by simp at h;grind[L t i,oZ.2<|L t i]
 let v:e≠0:=by intro rfl;obtain⟨rfl,rfl,rfl⟩:=s _ (Yg.2 B) XO a b c QG;simp at w
 refine⟨⟨-a/e,-b/e,-c/e⟩,λt i=>?_⟩;change-a/e*(j t).1+-b/e*conj (j t).1+-c/e=(j t).2;field_simp;linear_combination-(p t i)
abbrev qT(s:Th P m)n w(h:∀t∈U,MT x (j t) t)(d:GK.QB (vl x) U<|λt=>vl<|j t):=(by
 let⟨u,v,y,V,A,B,C,G⟩:=d;let l:=λt:Real=>-(A*t^2+B*t+C)/2;let J:∀t∈U,l t≠0/\(l t:Complex)*(tn (j t)-tn x)=FL u+(t:Complex)*FL v:=by intro t H;let⟨z,Z,i⟩:=G t H;let q:=congrFun i 0;simp only[Pi.smul_apply,Pi.add_apply,smul_eq_mul,vz,y,V,zero_add,add_zero,mul_one,MZ]at q;subst z;refine ZJ Z ?_;let p:=congrArg FL i;simp only[fa,fl,fv]at p;change(l t:Complex)*tn (j t)=FL u+(l t:Complex)*tn x+(t:Complex)*FL v at p;linear_combination p
 let r:FT U<|λt=>l t:=by refine⟨-(A:Complex)/2,-(B:Complex)/2,-(C:Complex)/2,λt _=>?_⟩;unfold l;push_cast;ring
 let⟨a,b,c,i⟩:=r;exact fY s n w l QG QG ⟨a*x.1-FL v,b*x.1-FL u+I*FL v,c*x.1+I*FL u,λt H=>by linear_combination(l t:Complex)*(eE<|h t H).1+(-(t:Complex)+I)*(J t H).2+x.1*(i t H)⟩<|⟨a*x.2-FL v,b*x.2-FL u-I*FL v,c*x.2-I*FL u,λt H=>by linear_combination(l t:Complex)*(eE<|h t H).2+(-(t:Complex)-I)*(J t H).2+x.2*(i t H)⟩:∃f:Mp,∀t∈U,f (j t).1=(j t).2)
end Dv
namespace DG
def cY z:=I*(z+1)/(z-1)
variable{z:Complex}
lemma ca(Z:‖z‖=1)(e:z≠1):((cY z).re:Complex)=cY z:=Complex.conj_eq_iff_re.1<|by rw[cY,map_div₀,map_mul,map_add,map_sub,map_one,JI];grind[div_eq_div_iff,(λ(h:‖z‖=1)=>(by rw[Ej,ox,h,one_pow,CW]:z*conj z=1))]
theorem cj{w}(Z:z≠1)(W:w≠1)(h:cY z=cY w):z=w:=by grind[cY,div_eq_div_iff,mul_left_cancel₀,UI]
end DG
open Sw.Mt hiding PC
section
namespace Sl
variable{L:Finset PC}{i:PC}{j:Complex->Complex}{f g:MC}
def TM(g:MC):=(cY g.1).re
def Gs g:=DG.pos (0,g.2)+TM g•vl (0,g.2)
lemma ie g:Gs g 0=TM g:=by simp[Gs]
abbrev tj(c:UN f)(G:UN g)H a(h:Gs f=Gs g):=show f=g by let t:=congrArg (λx:V=>x 0) h;simp[ie]at t;let b:=congrArg FL h;simp[Gs,fa,fl,fP,fv,MF,DG.tn,t]at b;refine Ix (cj H a<|(ca c H)▸(ca G a)▸congrArg _ t)<|mul_left_cancel₀ (λe=>have:=congrArg Complex.re e;by simp at this:1+(TM g:Complex)*I≠0) ?_;linear_combination 2*b
abbrev tU(u:UN g)n(h:At g i.1=i.2):=show tH DG.pos vl (Gs g) i from⟨TM g,fE (by simp[ie])<|by simp[Gs,fa,fl,fP,fv,TM,MF,DG.tn];rw[ca u n,cY];grind[At,KI]⟩
def Ht(j:Complex->Complex)(L:Finset PC)g:={i∈L|At g i.1=j i.2}
abbrev MA(h:Tw j)u n L:=(Fo _ (λi a=>let H:=Qk a;QH ⟨QG,tU u n H.2⟩) h.b.injOn:#(Ht j L g)<=#(Gt DG.pos vl (K (wS j) L)<|Gs g))
def mc j(L:Finset PC)J:={z∈L.offDiag|∃g:MC,UN g/\z∈(d0<|Ht j L g)/\#(Ht j L g)<=J}
end Sl
namespace Dv
variable{X:Finset Complex}{L:Finset PC}{i:PC}{x:V}{j:Complex->Complex}{g:MC}
def Iw(P:Finset Complex):=∀c∈P,∀d:Real,#{x∈P|‖x-c‖=d}<=3
end Dv
end
namespace Dv
variable{P:Finset Complex}{J:Complex->Complex}{D:Finset Real}{C n:Nat}
theorem Dt.wS(h:Dt P D n C)(H:Tw J):Dt (K J P) D n C:=⟨(Dj _ H.inj).t h.iE,by intro x a y d;apply ZK a;intro x M;apply ZK d;intro y e;rw[H.j];exact h.cQ x M y e,h.pos,h.ma,λc l x a y d f=>by obtain⟨c,o,rfl⟩:=QJ l;obtain⟨x,M,rfl⟩:=QJ a;obtain⟨y,e,rfl⟩:=QJ d;rw[H.j,H.j]at f;grind[h.d c o x M y e f]⟩
end Dv
namespace Dv.Ey
variable{α J:Type*}
def sM[DecidableEq J](S:Finset α)(F:α->J):={z∈(S×ˢ S)|F z.1=F z.2}
lemma cL[DecidableEq J]S(F:α->J):#S^2<=#(K F S)*#(sM S F):=by
 let L:=K F S;let G:=λi=>l (λx=>F x=i) S;let z:=L.sigma<|λi=>G i×ˢ G i;let c:#z<=#(sM S F):=by refine Fo (λt:(_:J)×α×α=>t.2) (λ⟨i,x,y⟩T=>let X:=QV (Zt.1 T).2;let⟨a,h⟩:=Qk X.1;let⟨b,H⟩:=Qk X.2;QH QG) ?_;rintro⟨i,t⟩T⟨j,u⟩d(e:t=u);aesop
 exact(Vq F S)▸(by grind[sq_sum_le_card_mul_sum_sq]:_<=#L*∑i∈L,#(G i)^2).t (XZ<|le_trans (by simp only[z,xi,Fa,sq,le_refl]) c)
end Dv.Ey
namespace Dv
variable{G:Type*}[AddCommGroup G][DecidableEq G]{x:Complex}
theorem Ew{α}{V}(a:α->α)(h:∀x∈V,∀y∈V,x=y\/x=a y):#V<=2:=by by_contra! v;grind[UH.1 v]
namespace Rn
abbrev U:=Additive Circle
def χ(x:U):Complex:=x.toMul
lemma inj:uj χ:=Circle.coe_injective.comp Additive.toMul.j
@[simp] lemma zero:χ 0=1:=rfl
@[simp] lemma add u v:χ (u+v)=χ u*χ v:=Circle.coe_mul ..
@[simp] lemma neg u:χ (-u)=conj (χ u):=Circle.coe_inv_eq_conj _
@[simp] lemma sub u v:χ (u-v)=χ u*conj (χ v):=by rw[sub_eq_add_neg,add,neg]
@[simp] lemma norm x:‖χ x‖=1:=Circle.norm_coe _
def db(p:Complex):U:=if h:p=0 then 0 else Additive.ofMul (⟨p/(‖p‖:Complex),mem_sphere_zero_iff_norm.2<|by simp[h]⟩:Circle)
end Rn
end Dv
namespace Dv
variable{P:Finset Complex}{j:Complex->Complex}{n r m b:Nat}
lemma lT:WT lg QT QT:=tendsto_atTop.2 λm=>by filter_upwards[Fy<|2^m]with n h;solve_by_elim[Nat.le_succ_of_le,Nat.le_log_of_pow_le]
lemma oY a d:∀ᶠ n:Nat in QT,(a*lg n)^d<=n:=by filter_upwards[lT.e<|Fy<|2*a^d,lT.e<|by filter_upwards[(tendsto_pow_const_div_const_pow_of_one_lt (d+1) (hN:(1:Real)<2)).e<|gt_mem_nhds (hN:(0:Real)<1)]with s h;exact Qh<|(div_lt_one ZS).1 h|>.le,KT 0]with n hi hp H;apply YU (ZS:0<2);rw[mul_pow,<-mul_assoc];exact(Zj hi).t<|(pow_succ' ..).ge.t<|hp.t<|by rw[lg,pow_succ'];exact XZ<|Zp _ H.ne'
def RB P m:=∀c:Complex,∀t:Real,#{x∈P|‖x-c‖=t}<=m
section
variable{S:Finset Complex}
theorem RQ{m}(p:RB P m)(v:S⊆P)(o:m<#S)r c e(q:conj r=r)(f:∀z∈S,r*z*conj z+c*z+conj c*conj z+e=0):r=0:=by
 by_contra h;let u:=-conj c/r;let a:=by simpa[map_mul,map_neg,starRingEnd_self_apply,q]using congrArg (conj:Complex->Complex) (QG:r*u=-conj c)
 let T:∀z∈S,r*((z-u)*conj (z-u))=r*u*conj u-e:=λz Z=>YQ<|f z Z;let⟨x,J⟩:=XE (XO:0<#S);exact o.ng<|(w<|λz Z=>ZD (v Z)<|have Q:=mul_left_cancel₀ h<|(T z Z).t (T x J).s;by rw[Ej,Ej,Kj,ox,ox]at Q;exact(sq_eq_sq₀ bP bP).1 Q).t<|p ..
end
def BH(j:Complex->Complex):=j=id\/j=conj
theorem lP n:0<lg n:=EU _
theorem mL a b:lg (a*b)<=lg a+lg b:=by apply QY;by_cases h:a*b=0;rw[h,gZ];exact XB;apply IX h;rw[pow_add];exact Nat.mul_lt_mul_of_lt_of_lt (NV XO a)<|NV XO b
end Dv
namespace Dv
variable{P:Finset Complex}{f g:Mp}{o:PC}
section
open Matrix DG.Ci
abbrev jl(h:Gn<|f.j P o)(j:f.mX)H:=show X f≠0 from λD=>j.2<|neg_eq_zero.1 (h _ (Subset.refl _) H (conj f.a) (-f.b) (f.b*conj f.c-conj f.a*f.c)<|λz Z=>by apply ZK Z;intro x _;simp;grind[X]).2.1
structure Cm(P:Finset Complex)(f g:Mp)(o p:PC):Prop where
 s:Gn<|f.g P o
 i:Gn<|f.j P o
 KR:Gn<|g.j P p
 left:f.mX
 right:g.mX
 a:4<#(f.g P o∩g.g P p)ran:4<#(f.j P o∩g.j P p)
variable{p:PC}
abbrev Cm.V(r:Cm P f g o p):=jl r.i r.left<|lt_of_lt_of_le (lt_trans XO r.ran)<|w jb
abbrev Cm.nJ(r:Cm P f g o p):=let Q:=Y f o;let V:=y f o;let c(H G d)(e:X g≠0)(s:V.det≠0){a:Complex}{b:Complex}(q:y g p=a•V)(r:Y g p=b•Q):=(show y g p=V/\Y g p=Q/\X g^2=X f^2 by
 have P:se g^2-X g^2=a^2*(se f^2-X f^2):=by rw[<-Z g p,<-Z f o,q,xm,xm,smul_eq_mul,smul_eq_mul];ring
 let t:=dt e p;rw[r,q,Mq,Mq,yf,dt d]at t;let h:b^3*X f^4=a^3*X g^4:=by grind[mul_right_cancel₀]
 let⟨rfl,j⟩:=Ju (λn=>by rw[n,zero_smul]at q;exact SO G p q) d (jr f) (jr g) (mul_right_cancel₀ (PN H)<|by rw[<-P,<-TP g p,<-TP f o,r,xm,xm,smul_eq_mul,smul_eq_mul];ring) h;let u:se g-1=b*(se f-1):=by rw[<-x g p,<-x f o,q,xm,smul_eq_mul]
 let v:se g-X g^2=b*(se f-X f^2):=by rw[<-TA g p,<-TA f o,r,xm,smul_eq_mul]
 grind[rz,one_smul,PN]);show _/\_ by
 let i:=jl r.KR r.right (o:=p)<|lt_of_lt_of_le (lt_trans (XD:2<4) r.ran)<|w Zh;let v:=λz(h:z∈f.g P o∩g.g P p)=>Se (jF.1 h).1;let J:=SO r.left o;let n:=Nn r.s jb r.a (SS f o) v J;let u:Q≠0:=by
  let u:Q.det≠0:=by rw[dt<|r.V];grind[r.V]
  grind[det_zero]
 let⟨a,A⟩:=pO r.s jb r.a (SS f o) (SS g p) v (λz h=>Se (jF.1 h).2) J;let⟨b,W⟩:=pO r.i jb r.ran (tM f o) (tM g p) (λz h=>Te (jF.1 h).1) (λz h=>Te (jF.1 h).2) u;exact c r.left r.right r.V i n A W
lemma Cm.eq(r:Cm P f g o p)(A:g.a=f.a):g=f:=by
 let⟨s,H,J⟩:=r.nJ;have B:=let j:-2*g.a*g.b=-2*f.a*f.b:=by rw[<-e f o,<-e g p,H]
  by rw[A]at j;exact mul_left_cancel₀ (mul_ne_zero ZS r.left.1) j
 let v:=![g.c-f.c,conj g.c-conj f.c,0];have h:=by apply No r.i XB (lt_of_lt_of_le (lt_trans XO r.ran)<|w jb) (Y f o) (tM f o) (by rw[dt<|r.V];exact mul_ne_zero (neg_ne_zero.2<|pow_ne_zero _<|r.V)<|Nn r.s XB (lt_of_lt_of_le r.a<|w jb) (SS f o) (λ_ h=>Se h)<|SO r.left o) v rfl;intro z h;apply ZK h;intro x _;rw[(by funext i;fin_cases i<;>simp[PO,v,A,B]:PO (f x)+v=PO (g x)),<-u g,<-u f,<-U,<-U,<-H,n,H,n,s,J]
 have:=sub_eq_zero.1<|congrFun h 0;cases f;cases g;simp_all only
theorem Fu{F}(o:Mp->PC)(i:∀f∈F,∀g∈F,Cm P f g (o f)<|o g):#F<=4:=by
 let D:=tQ X λf h g J=>(i g J f h).nJ.2.2;suffices l:#F<=2*#(K X F)by omega
 apply fB;intro d _;let H(f)(h:f∈({f∈F|X f=d})):=Qk h;rw[<-Fj<|λf h g J j=>(i g QG f QG).eq j];apply tQ;intro f h g J;let Z:=conj f.b;exact(let a:=o g;let p:=o f;let r:=i g (H g J).1 f (H f h).1;let b:=(H f h).2.t (H g J).2.s;by
  let⟨s,t,_⟩:=r.nJ;let h:se f-1=se g-1:=by rw[<-x g a,<-x f p,s]
  apply mul_right_cancel₀<|mul_ne_zero r.left.2<|(map_ne_zero (conj:Complex→+*Complex)).2 r.left.2;calc _=-(2*f.a*Z)*(-2*f.a*f.b)/4:=(by
   grind[se,X]:f.b*Z=g.b*conj g.b)▸JR
   _=_:=(by rw[<-z g a,<-z f p,s]:2*f.a*Z=2*g.a*conj g.b)▸(by rw[<-e g a,<-e f p,t]:-2*f.a*f.b=-2*g.a*g.b)▸JR)
end
open DG.Ci
end Dv
open Dv
namespace Cr.Tr
variable{X P:Finset Complex}{L:Finset PC}{k m N J r:Nat}{i:PC}{U:Complex->Complex}{F:Finset MC}
def cV(L:Finset PC)(a:Mp)o:={i∈L|a i.1=i.2/\eL i o}
def LA L m:=∀a o,#(cV L a o)<=m
theorem uL{a:Mp}(h:Tw U)(d:i∈K (wS U) L):∃(g:Mp)(o:PC),∀j∈K (wS U) L,a j.1=j.2->eL j i->j∈K (wS U) (cV L g o):=by let⟨g,G⟩:=h.k a;apply ZK d;exact λo _=>⟨g,o,λj b e H=>by obtain⟨l,c,rfl⟩:=QJ b;refine QF _<|QH ⟨c,h.inj<|(G _).s.t e,?_⟩;change‖l.1-o.1‖=‖U l.2-U o.2‖at H;rwa[h.j]at H⟩
theorem LA.V(h:Tw U)(c:LA L m)(M:m<=N):Lm (K (wS U) L) N:=λi n u q=>let⟨f,d⟩:=TH (x:=i) q;let⟨a,o,e⟩:=uL (a:=f) h n;le_trans (w (t:=K (wS U) _) λj H=>let⟨t,p,_⟩:=ZB H;e j (ZA H) QG<|Md p)<|Xd.trans<|(c a o).t M
abbrev LA.Gc(h:Tw U)(Q:Iw X)(G:Th X m)(s:L⊆X×ˢ X)(v:LA L m)(W:3<=m)(V:2*m<=N):=(by
 rintro⟨i,C,S,a,y,c,e⟩;let⟨_,o,b,O⟩:=h.d C s;let k:=c;let B:#S<=3*#(K (λt=>(a t).1) S):=(by
  choose! g G using λt T=>(h.d (k t T).1 s).2;apply fB;exact λz _=>(Fo g (λt T=>let⟨H,b⟩:=Qk T;ZD ((G t H).1)<|by rw[<-b,<-h.j,O,(G t H).2];exact(Md (k t H).2).s)<|λt T s u n=>(iM<|λt T=>(k t T).2) (Qk T).1 (Qk u).1 QG).t<|Q o b ‖z-i.1‖);let d(t)(H:t∈S):=(c t H).2;let⟨f,Y⟩:=(by rcases e with q|u;exact PF (XE XO) d q;exact qT G (λt H=>(h.d (c t H).1 s).1) XO d u:∃f:Mp,∀t∈S,f (a t).1=(a t).2);let⟨g,p,Z⟩:=uL (a:=f) h C;let H:K a S⊆K _ _:=λx M=>ZK M λt H=>Z _ (c t H).1 (Y t H)<|Md<|d t H;let z:=(w H).t<|Xd.trans<|v g p;rw[Fj<|iM d]at z;omega:¬My DG.pos vl _ (2*N))
abbrev LA.si(h:Tw U)(o:Iw X)G s c(M:3<=m)d(p:#L<=N^2)K(e:k<=N)(u:∀g∈F,UN g)(a:∀g∈F,g.1≠1)(q:∀g∈F,k<=#(Sl.Ht U L g)):=by
 let H:#(i0 (wS U) L)=#L:=Dj _ h.b;let n:Rc DG.pos vl _ (i0 Gs F) k:=λz Z=>by obtain⟨g,G,rfl⟩:=QJ Z;exact(q _ G).t<|MA h QG QG L
 simpa[H,Fj<|λf b g G=>tj QG QG QG<|a _ G]using ir (LA.V h c XO) n K e XO<|LA.Gc h o G s c M d
lemma LA.Y{r:Nat}(h:Tw U)(C:Iw X)(G:Th X m)(s:L⊆X×ˢ X)(o:LA L m)(M:3<=m)(c:2*m<=N)(p:#L<=N^2)(u:∀g∈F,UN g)(b:∀g∈F,#(Sl.Ht U L g)<=2^r):∑g∈F,#(d0<|Sl.Ht U L g)<=8134944*#L*N*r:=by induction r generalizing F with
 |zero=>rw[MZ];apply le_of_eq;grind[Sl.Ht,pow_zero,QD,Jz,Nat.sub_eq_zero_of_le,nA]
 |succ r D=>let x(g):=2^r<#(Sl.Ht U L g);let A:=l x F;let H:=D (F:=(l (λg=>¬x g) F)) QG QG;let k:=2^r+1;let j:=A;let Z:=o;let q:=c;let Q:=(have:0<2^r:=bP;XO:2<=2^r+1);let v:∀g∈j,UN g:=λg e=>u g<|ZA e;let n:∀g∈j,k<=#(Sl.Ht U L g):=λg e=>(Qk e).2;let a:#j*k^2<=2033736*#L*N:=(by
  rcases j.eN with y|⟨g,d⟩;simp[y];have e:k<=N:=(n g d).t<|(let t:=v g d;(by
   let⟨a,_,A⟩:∃f:Mp,#(Ht U L g)<=#(f.g X (0,f 0))/\∀i∈Ht U L g,f i.1=i.2:=(let⟨f,b⟩:=h.k ⟨g.1,0,g.2⟩;let e(z):At g z=U (f z):=by simpa[At]using b z
    let H(i)(d:i∈Ht U L g):f i.1=i.2:=h.inj<|(e i.1).s.t (Qk d).2;⟨f,Fo QP (λi d=>let A:=QV<|s (Qk d).1;QH ⟨A.1,(H _ d).s▸A.2,by rw[<-h.j,<-e,<-e,pR t]⟩)<|λi d j J a=>QG,H⟩);rcases(Sl.Ht U L g).eN with x|⟨o,O⟩;simp[x];exact(w λj b=>QH ⟨(Qk b).1,A _ b,by unfold eL;rw[<-h.j j.2 o.2,<-(Qk b).2,<-(Qk O).2,pR t]⟩).t<|Z a o:_<=_)).t XO;let B:={f∈j|¬f.1≠1};have o:=LA.si h C G s Z M q p Q e QG (λf H=>(Qk H).2)<|λf H=>n f<|ZA H;have b:#(K (-·) B)*k^2<=1016868*#L*N:=by
    refine LA.si h.neg C G s Z M q p Q e (λa c=>ZK c λf H=>by simpa[UN] using v f (Qk H).1) ?_ ?_;intro a c;apply ZK c;exact λf H=>by norm_num[(not_not.1 (Qk H).2)]
    intro a c;apply ZK c;exact λf H=>(n _ (Qk H).1).t<|w λi z=>QH ⟨(Qk z).1,by change At (-f) i.1=-U i.2;rw[<-(Qk z).2];simp[At];ring⟩
  rw[Dj _ neg_injective] at b;rw[<-(cA _:#({f∈j|f.1≠1})+#B=#j),add_mul];exact QG);let d:∑g∈A,#(d0<|Sl.Ht U L g)<=8134944*#L*N:=ZW<|le_trans (le_trans (le_trans (ft λg e=>by rw[QD,<-sq];exact(EY ..).t<|ZQ<|b _<|ZA e)<|le_of_eq<|(by simp;ring:∑O∈A,(2^(r+1))^2=_))<|(by gcongr;omega:4*(#A*(2^r)^2)<=_))<|(XZ a:4*(#A*(2^r+1)^2)<=_);rw[<-Zr F x];exact QG
lemma LA.lH{J:Nat}(h:Tw U)(p:Iw X)(G:Th X m)(s:L⊆X×ˢ X)(c:LA L m)(M:3<=m)(b:2*m<=N)(d:#L<=N^2):#(mc U L J)<=8134944*#L*N*(xo 2 J+1):=by let H(z)(Z:z∈mc U L J):∃g:MC,UN g/\z∈(d0<|Sl.Ht U L g)/\#(Sl.Ht U L g)<=J:=(Qk Z).2;choose! f a using H;refine(w<|λz Z=>Xk ⟨f z,QF _ Z,(a z Z).2.1⟩).t<|UL.trans<|LA.Y h p G s c M b d (λg G=>YQ<|QJ G) ?_;grind[NV]
def br P m:=P×ˢ P\MP P m
theorem bb(s:L⊆br P m):L⊆P×ˢ P:=λ_ h=>ZV<|s h
abbrev Lo d(a:L⊆br P m)(p:∀f:Mp,f.t->#{i∈L|f i.1=i.2}<=m):=(by
 intro f o;by_contra! h;let A:m<#(f.g P o):=h.te (Fo QP (by intro i n;let⟨H,e,q⟩:=Qk n;let x:=QV<|bb a H;exact QH ⟨x.1,QG,e▸q.s⟩) λi n j c e=>by grind[Qk n,congrArg f e,Qk c]);rcases(let t:=A;show f.t\/f.mX by
  by_cases v:f.mX;exact Or.inr v
  left;let A:=f.a;let B:=f.b;let C:=f.c-o.2;let l:A*conj B=0:=by by_cases h:f.a=0;simp[A,h];simp[B,(by_contra<|λd=>v<|ZJ h d)]
  let q:A*conj A+B*conj B-1=0:=by
   apply RQ d YD t _ (A*conj C+C*conj B+conj o.1)<|C*conj C-o.1*conj o.1;simp[mul_comm];intro z Z;let p:(A*z+B*conj z+C)*conj (A*z+B*conj z+C)=(z-o.1)*conj (z-o.1):=by rw[Ej,Ej,ox,ox,show‖A*z+B*conj z+C‖=‖z-o.1‖by rw[<-add_sub_assoc];exact(ZB Z).2]
   simp at p⊢;linear_combination p-z^2*l-(conj z)^2*(by simpa[mul_comm]using congrArg (conj:Complex->Complex) l:B*conj A=0)
  let u(z:Complex)(h:z*conj z=1):‖z‖=1:=by rw[Ej,<-CW,Kj,ox]at h;nlinarith[norm_nonneg z]
  by_cases h:A=0;exact Or.inr QG;let e:B=0:=by simpa using(mul_eq_zero.1 l).rl h
  exact Or.inl QG)with b|M;exact h.ng<|(w<|λi n=>ZD (ZA n)<|(ZB n).1).t<|p f b;let⟨i,n⟩:=XE<|zL h;obtain⟨H,e,-⟩:=Qk n;exact(Zk<|a H) (QH ⟨bb a H,f,o,M,A,e⟩):LA L m)
variable{G:Type*}[AddCommGroup G]
abbrev Tp:=PC×PC
end Cr.Tr
namespace Cr
namespace PR
open Tr (Tp)
variable{L:Finset PC}{J:Nat}{g:Complex->Complex}{f:MC}{G:Type*}{I:Finset G}{z:Tp}
def br(L:Finset PC):={z∈L.offDiag|eL z.1 z.2}
def aX(g:Complex->Complex)(z:Tp):=pX (z.1.1,z.2.1) (g z.1.2,g z.2.2)
def mJ g L:=K (aX g)<|br L
theorem Mb(Z:z∈br L):z.1∈L/\z.2∈L/\z.1.1≠z.2.1/\‖z.1.1-z.2.1‖=‖z.1.2-z.2.2‖:=let e:=Qk Z;let⟨a,o,q⟩:=XJ e.1;⟨a,o,λh=>q<|Ix h<|let H:‖z.1.1-z.2.1‖=‖z.1.2-z.2.2‖:=e.2;by rwa[h,sub_self,norm_zero,eq_comm,norm_eq_zero,sub_eq_zero]at H,e.2⟩
lemma fI(v:Tw g)(Z:z∈br L):UN (aX g z)/\z∈(d0<|Sl.Ht g L<|aX g z):=let⟨a,u,e,o⟩:=Mb Z;let p:=(z.1.1,z.2.1);let H:=pD e (g z.1.2,g z.2.2);⟨pU e<|o.t (v.j ..).s,XK ⟨ZD a<|congrArg QP H,ZD u<|congrArg UP H,QG⟩⟩
lemma mU(t:Tw g)(h:f∈mJ g L):UN f:=ZK h λ_z Z=>(fI t Z).1
lemma FB(p:Tw g)(v:UN f):l (λz=>aX g z=f) (br L)=(d0<|Sl.Ht g L f):=by ext z;exact⟨by grind[fI],λq=>let⟨a,o,u⟩:=XJ q;let H:=Qk a;let⟨o,e⟩:=Qk o;let Z:z∈br L:=QH ⟨QG,(by rw[<-pR v,H.2,e,p.j]:_=_)⟩;let⟨x,y,_⟩:=XJ (fI p Z).2;QH ⟨Z,eo (Mb Z).2.2.1 ((Qk x).2.t H.2.s)<|(Qk y).2.t e.s⟩⟩
def fj(p:Prop):Nat:=if p then 1 else 0
@[simp] lemma gy{p}(h:p):fj p=1:=ite_eq_left h
@[simp] lemma Jf{p}(h:¬p):fj p=0:=ite_eq_right h
lemma Fg(I:Finset G)p:(∑i∈I,fj (p i))=#(l p I):=by simp[fj]
theorem hR(t:Tw g)(h:z∈br L)(H:#(Sl.Ht g L<|aX g z)<=J):z∈mc g L J:=QH ⟨ZA h,aX g z,(fI t h).1,(fI t h).2,H⟩
lemma Oa(t:Tw g)(u:UN f)(h:z∈(d0<|Sl.Ht g L f)):z∈br L/\aX g z=f:=by grind[FB]
end PR
namespace Sg
open Tr (Tp)
variable{P:Finset Complex}{L S:Finset PC}{k m C:Nat}{i j:PC}{τ:Complex->Complex}{f:MC}{F:Finset MC}{D:Finset Real}{α ι κ:Type*}{I:Finset ι}{A:Finset α}{G:Finset κ}{z:Tp}{d B:Nat}
open PR
variable{σ:Complex->Complex}{H:Nat}
abbrev Hu(r:Tw τ)(Z:Tw σ)(q:∀x,σ x=conj (τ x))u(n:i∈Ht τ L f)(o:(i,j)∈br L):=let K:=At f j.1-τ j.2;show(aX σ (i,j)).1*K=-f.1*conj K by
 let V:=XJ (fI Z o).2;let p:=(ZB V.1).t<|q _;let c:=(ZB V.2.1).t<|q _;let w(x:Complex):x*conj x=(‖x‖:Complex)^2:=by rw[Ej,ox];push_cast;rfl
 let h:=(w _).t<|(congrArg (λx:Real=>(x:Complex)^2) (by rw[r.j,pR u];exact(Mb o).2.2.2.s:‖τ i.2-τ j.2‖=‖At f i.1-At f j.1‖)).t (w _).s;rw[<-ZB n]at h p;apply mul_left_cancel₀<|XW (Mb o).2.2.1;grind[At]
def shared σ S z:=z.1∈S/\2<=#(Ht σ S<|aX σ z)
theorem Hm(h:S⊆L)σ f:Ht σ S f⊆Ht σ L f:=UF _ h
theorem x(h:2<=#S):#S^2<=2*#(d0 S):=by rw[sq,QD];have:=nA #S h;omega
abbrev SI e w:=(let o(z)(Z:z∈br S):aX τ z∈mJ τ L:=QF _<|ZD (offDiag_mono w (Qk Z).1)<|(Qk Z).2;let h:=Vw o<|λ_=>(1:Nat);by simp at h;exact(nN rfl λf p=>(PR.FB e<|mU e p)▸rfl).t h:∑f∈mJ τ L,#(d0<|Ht τ S f)=#(br S))
def RW(L S:Finset PC):={z∈(br L)|z.1∈S}
abbrev mX Z q w K(v:∀f∈F,UN f)(n:∀i∈S,∃f∈F,i∈Ht τ L f)(V:∀f∈F,#(Ht τ L f)<=H)d:=let J:=shared σ S;(by
 let T (f):=({z∈(br L)|z.1∈S/\z.1∈Ht τ L f/\z.2∉Ht τ L f/\¬J z})∪(Ht τ L f).offDiag;let y:RW L S⊆F.biUnion T∪(br L).filter J:=by intro z h;let c:=Qk h;by_cases r:J z;exact QG;let⟨f,e,p⟩:=n _ c.2;refine Vf _<|Xk ⟨f,e,?_⟩;by_cases u:z.2∈Ht τ L f;exact FR _<|XK ⟨p,u,(XJ<|ZA c.1).2.2⟩;exact Vf _<|QH QG
 let o(f)(e:f∈F):#(T f)<=#L+H^2:=by refine YG.t<|NJ (let k:=Z;let m:=q;let s:=w;let M:=v f e;by apply Fo UP;exact λ_ h=>(Mb<|ZA h).2.1;rintro⟨i,j⟩h⟨l,w⟩o(q:j=w);subst w;let⟨h,n,K,Z,u⟩:=Qk h;let⟨o,r,V,_⟩:=Qk o;by_contra e;exact u<|⟨n,qi.2 ⟨i,ZD n<|(Qk (XJ (fI m h).2).1).2,l,by exact((let a:=k;let d:=h;let g:=o;(by have e:=mul_right_cancel₀ (XW<|λh=>Z<|ZD ((Mb d).2.1) h)<|(Hu a m s M K d).t (Hu a m s M V g).s;let o:=(ZB (XJ (fI m d).2).2.1).t (ZB (XJ (fI m g).2).2.1).s;rw[At,At,e] at o;exact Ix e<|add_left_cancel o:aX σ (((i,j).1),((i,j).2))=aX σ (((l,j).1),((i,j).2)))))▸ZD r ((Qk (XJ (fI m o).2).1).2),QG⟩⟩) ?_;rw[QD,<-sq];exact(EY ..).t<|ZQ<|V _ e
 rw[add_assoc];exact(NU d<|(fc y).t<|YG.t<|NZ (UL.trans<|Ur _ _ o) _).t<|(mul_add ..).le.trans<|Nj (by
  let n (g)(y:g∈mJ σ L):d*(∑z∈(Ht σ L g).offDiag,fj (J z))<=2*d^2*#(Ht σ S g).offDiag+2*#(Ht σ L g).offDiag:=by
   rw[Fg];let B:=(Ht σ L g).offDiag.filter J;rcases B.eN with h|⟨z,Z⟩;change d*#B<=_;simp[h];let⟨Z,_,e⟩:=Qk Z;rw[(Oa q (mU q y) Z).2] at e;let p:∀a b:Nat,d*(a*b)<=d^2*a^2+b^2:=by intro a b;rw[<-mul_assoc,<-mul_pow];rcases le_total (d*a) b with h|h;exact jN;exact jN
   exact(XZ<|by rw[<-Fa];exact fc λz Z=>let⟨c,K,_⟩:=XJ (Qk Z).1;Xa ⟨QH ⟨(Qk Z).2.1,(Qk c).2⟩,K⟩).t<|(p ..).t<|NJ ((XZ<|x e).tq JR)<|x<|e.t<|fc<|Hm K σ g
  rw[<-Fg,(λ(L:Finset PC)(w:Tp->Nat)=>((Vw (s:=br L) (g:=aX σ) (λz Z=>QF _ Z) w)▸nN rfl λf H=>by rw[FB q<|mU q H]:(∑z∈br L,w z)=∑f∈mJ σ L,∑z∈(Sl.Ht σ L f).offDiag,w z))];let e:=ft n;rw[<-VF,sS,<-VF,<-VF,SI q K,SI q XB] at e;exact e) _:d*#(RW L S)<=d*(#F*(#L+H^2))+2*d^2*#(br S)+2*#(br L))
def Bn L k:=∀τ,BH τ->∀f,UN f->#(Ht τ L f)<=k
def Y(L:Finset PC)k:={i∈L|∀τ,BH τ->∀f,UN f->i∈Ht τ L f->#(Ht τ L f)<=k}
lemma X:Y L k⊆L:=YD
lemma Z(o:S⊆Y L k):Bn S k:=by intro τ p f q;rcases(Ht τ S f).eN with h|⟨i,hi⟩;simp[h];let e:=Hm (o.t X) τ f;exact(w e).t<|ZB (o (Qk hi).1) τ p f q QG
def a τ L k:={f∈(mJ τ L)|k<#(Ht τ L f)/\#(Ht τ L f)<=2*k}
def aH τ L k:={i∈(Y L<|2*k)|∃f∈a τ L k,i∈Ht τ L f}
theorem c:aH τ L k⊆Y L (2*k):=YD
theorem lY(K:0<k):Y L (2*k)⊆Y L k∪aH id L k∪aH conj L k:=by
 intro i c;by_cases n:i∈Y L k;exact QG;let q:¬∀τ,BH τ->∀f,UN f->i∈Ht τ L f->#(Ht τ L f)<=k:=λh=>n<|ZD (X c) h;push Not at q;let⟨τ,e,f,w,x,y⟩:=q;let o:Tw τ:=by rcases e with rfl|rfl;exact ti;exact tw
 let p:i∈aH τ L k:=QH ⟨c,f,QH ⟨(let a:=w;let⟨x,w,y,K,e⟩:=qi.1 XO;let Z:=Oa o a (z:=(x,y))<|XK<|ZI w K e;QK ⟨_,Z.1,Z.2⟩),y,ZB c τ e f w x⟩,x⟩;rcases e with rfl|rfl;exact QG;exact QG
lemma rQ[DecidableEq α](K:ι->Finset α)(y:∀i∈I,K i⊆A)(Z:∀J⊆I,(∀i∈J,∀j∈J,B<#(K i∩K j))->#J<=m):(∑i∈I,#(K i))<=#A*m+(#I)^2*B:=by
 let R (p:ι×ι):=if #(K p.1∩K p.2)<=B then K p.1∩K p.2 else ∅;let U (a:α):={i∈I|a∈K i};let V (a:α):={p∈(I×ˢ I)|a∈R p};let e (a)(_:a∈A):#(U a)<=m+#(V a):=by
  let J:=U a \ i0 QP (V a);let g:J⊆I:=QG;let o:#J<=m:=by refine Z J g ?_;intro i c j x;let⟨q,e⟩:=Xr c;apply lt_of_not_ge;intro h;apply e;refine QK ⟨(i,j),QH ⟨QG,?_⟩,rfl⟩;change a∈if #(K i∩K j)<=B then K i∩K j else ∅;rw[ite_eq_left h];exact jF.2 QG
  exact by grind
 let o (i)(c:i∈I):#(K i)=#{a∈A|a∈K i}:=by rw[Oq,Wq.2 XB]
 rw[nN rfl o,SW I A _];refine(ft e).t ?_;unfold V;rw[sS,Fq,smul_eq_mul,SW A (I×ˢ I) _,sq,<-Fa];refine Nj (Ur _ _ ?_) _;intro p n;refine le_trans (w (show{a∈A|a∈R p}⊆R p from λ_ h=>(Qk h).2)) ?_;unfold R
 split
 ·assumption
 simp
theorem eP{A B C D}(o:A⊆P)(c:B⊆P)(e:4*#P<#((A×ˢ B)∩(C×ˢ D))):4<#(A∩C)/\4<#(B∩D):=by rw[(by ext z;simp;tauto:((A×ˢ B)∩(C×ˢ D))=(A∩C)×ˢ(B∩D)),Fa]at e;exact⟨lt_of_not_ge λh=>e.ng<|NB h<|w<|jb.t c,by rw[mul_comm]at e;exact lt_of_not_ge λh=>e.ng<|NB (w<|jb.t o) h⟩
lemma MX(q:Th P m)(l:0<#P)(W:2304*k^4<=#P)(Q:#P<=k*m){G:Finset Mp}(y:∀f∈G,∃o,f.mX/\m<#(f.g P o)):#G<=24*k^2:=by
 by_contra! e;let⟨F,R,u⟩:=exists_subset_card_eq e.le;choose! o w using(λf p=>y f<|R p);let A(f:Mp):=f.g P<|o f;let B(f:Mp):=f.j P<|o f;let K(f):A f⊆P:=(f.y P<|o f).t YD;let V(f):B f⊆P:=(λy Y=>ZK Y λx h=>(Qk h).2.1);let X(f)(p:f∈F):m<#(A f):=(w f p).2;let n(f)(p:f∈F):Gn<|A f:=q.p (K f) (Zz<|X f p) (by simp[(w f p).1.1,(w f p).1.2])<|let a:=o f;(qN (C:=f.c-a.2) (D:=1) (E:=-a.1) λz Z=>let h:=(ZB Z).2;by grind[one_mul,sub_eq_add_neg,add_assoc]:QO (f.g P a)<|f.a*conj f.b);let O(f)(p:f∈F):m<3*#(B f):=(X f p).te<|(by apply fB;intro y _;let B:={z∈(f.g P<|o f)|f z=y};change#B<=3;by_contra! h;exact((w f p).1).1<|((n f p) B YD XO f.a f.b (f.c-y) QA).1);let r(f)(p:f∈F):Gn<|B f:=q.p (V f) (O f p) (by simp[(w f p).1.1,(w f p).1.2])<|f.e P<|o f;let T (f:Mp):=A f×ˢ B f;let U:=∑f∈F,#(T f);let v:U<=#(P×ˢ P)*4+#F^2*(4*#P):=rQ T QG λJ x h=>Fu o λf p g Z=>let y:=eP (K f) (V f)<|h _ p _ Z;⟨n _<|x p,r _<|x p,r _<|x Z,QG,QG,y.1,y.2⟩;let M:#F*m^2<=3*U:=by rw[VF];exact lower _ _ λf p=>by rw[Fa ..,sq];linarith[NB (X f p).le (O f p).le]
 rw[u,Fa] at v;rw[u] at M;linarith only[Nw Q 2,nA #P W,v,M,pow_pos l 2]
end Sg
end Cr
end Nr
end
