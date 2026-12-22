import Conjectures.Erdos.P657.Incidence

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
section
namespace Sw
section
variable{Z J:Type*}
lemma SW S(T:_)(p:Z->J->Prop)[∀i j,Decidable<|p i j]:(∑i∈S,#(l (p i) T))=∑j∈T,#{i∈S|p i j}:=by simp only[FW];exact YF
lemma Ur S(f:Z->Nat){b}(h:∀i∈S,f i<=b):(∑i∈S,f i)<=#S*b:=by simpa using ft h
lemma lower S(f:Z->Nat){b}(h:∀i∈S,b<=f i):#S*b<=∑i∈S,f i:=by simpa using ft h
def WG F(X:Z->Finset Complex)z:=#{i∈F|z∈X i}
variable{F:Finset Z}{X:Z->Finset Complex}
lemma oa(F:Finset Z)X V:(∑z∈V,WG F X z)=∑i∈F,#(X i∩V):=by unfold WG;rw[SW V F _];exact nN rfl λi _=>by congr 1;ext z;simp[and_comm]
variable{U:Finset Complex}{n h r:Nat}
abbrev Pe H(f:Z->Nat){b}(h:#F*b<=r*(∑i∈F,f i)):=(let⟨i,a,e⟩:=F.mi f H;⟨i,a,le_of_mul_le_mul_left (h.t<|(NU r<|Ur _ _ e).t<|le_of_eq JR) bP⟩:∃i∈F,b<=r*f i)
abbrev pP(c:0<n)(f:Z->Nat)(B:∀i∈F,f i<=n)(h:#F*n<=r*(∑i∈F,f i)):=let G:={i∈F|n<=2*r*f i};let H:G⊆F:=YD;by rw[<-HZ H]at h;change#F<=2*r*#G;exact le_of_mul_le_mul_right (by linarith[h,(by rw[T];exact(Ur _ _ λi a=>let⟨a,e⟩:=Xr a;QG).t<|Zj<|w Yd:2*r*(∑i∈F\G,f i)<=#F*n),(by rw[mul_assoc _ #G];exact XZ<|Ur _ _ QG:2*r*(∑i∈G,f i)<=2*r*#G*n)]) c
def ov(X:Z->Finset Complex)(z:Z×Z):=#(X z.1∩X z.2)
def pn(F:Finset Z)X n r:={z∈(F×ˢ F)|n<=r*ov X z}
abbrev pC H u(c:∀i∈F,#(X i)<=n)(S:∀i∈F,n<=r*#(X i∩U)):=let V:=2*(r^2*h);show#F^2<=V*#(pn F X n V)by rw[sq,<-Fa];apply pP H<|ov X;exact λp P=>(w jb).t QG;apply le_of_mul_le_mul_right _ H;calc _=(#F*n)^2:=by rw[Fa];ring
 _<=_:=Nw (by rw[oa,T];exact lower _ _ S:_<=r*(∑z∈U,WG F X z)) 2
 _<=r^2*(h*n*(∑p∈F×ˢ F,ov X p)):=by rw[mul_pow];exact XZ<|(by grind[sq_sum_le_card_mul_sum_sq]:_<=#U*(∑z∈U,(WG F X z)^2)).t<|NB u (by
  let e(z):(WG F X z)^2=#{p∈(F×ˢ F)|z∈X p.1∩X p.2}:=by rw[sq,WG,<-Fa];congr 1;ext p;simp;tauto
  simp_rw[e];rw[SW U (F×ˢ F) _];exact ft λp _=>w QG)
 _=_:=JR
abbrev RW f(p:#F^2<=r*#(pn F X n r)):=(by rw[pn,FW,Zc,sq]at p;simp only[FW];exact Pe f _ p:∃i∈F,#F<=r*#{j∈F|n<=r*#(X i∩X j)})
end
namespace Mt
abbrev MC:=Complex×Complex
def UN(g:MC):=‖g.1‖=1
def At(g:MC)x:=g.1*x+g.2
def ig g P:=K (At g) P
def SF(t:Complex):MC:=(1,t)
def tn(a c:Complex):MC:=(a,c-a*c)
def nv(g:MC):MC:=(g.1⁻¹,-g.1⁻¹*g.2)
def comp(g f:MC):MC:=(g.1*f.1,g.1*f.2+g.2)
def HT P g:=#(ig g P∩P)
section
variable{P A B:Finset Complex}{a b t x y:Complex}{f g:MC}
lemma UN.ne(h:UN g):g.1≠0:=norm_ne_zero_iff.1<|(h)▸one_ne_zero
lemma UN.nv(h:UN g):UN<|Mt.nv g:=by simp_all[UN,Mt.nv]
lemma UN.comp(h:UN g)(k:UN f):UN<|Mt.comp g f:=by simp_all[UN,Mt.comp]
@[simp] lemma uS t:UN<|SF t:=by simp[UN,SF]
@[simp] lemma ah t x:At (SF t) x=x+t:=by simp[At,SF]
@[simp] lemma Ac g f x:At (comp g f) x=At g (At f x):=by unfold At comp;dsimp;ring
lemma uN(h:UN g)x:At (nv g) (At g x)=x:=by unfold At nv;dsimp;field_simp[h.ne];ring
lemma rO(h:UN g)x:At g (At (nv g) x)=x:=by unfold At nv;dsimp;field_simp[h.ne];ring
abbrev inj(h:UN g):=Function.LeftInverse.injective<|uN h
lemma pR(h:UN g)x y:‖At g x-At g y‖=‖x-y‖:=by simp[At,<-mul_sub,show‖g.1‖=1 from h]
theorem eo(e:x≠y)(p:At f x=At g x)(q:At f y=At g y):f=g:=by grind[At]
@[simp] lemma iC g f P:ig (comp g f) P=ig g (ig f P):=by unfold ig;rw[JG,(funext ZS:At _=At g∘At f)]
abbrev iR h P:=show ig g (ig (nv g) P)=P by unfold ig;rw[JG,(funext<|rO h:At g∘At (nv g)=id),UB]
lemma ic(h:UN g)P:#(ig g P)=#P:=Dj _<|inj h
abbrev iI h A B:=(by rw[<-ic h<|A∩B];unfold ig;rw[image_inter _ _<|inj h]:#(ig g A∩ig g B)=#(A∩B))
lemma Hq(h:UN g)P:HT P g=#{x∈P|At g x∈P}:=by rw[HT,<-ic h<|l _ P];congr 1;unfold ig;aesop
variable{n r:Nat}
def sH P n r:={t∈(K (λp=>p.1-p.2)<|P×ˢ P)|n<=r*HT P (SF t)}
theorem Mm(d:0<n):t∈sH P n r↔n<=r*HT P (SF t):=⟨λh=>(Qk h).2,λh=>QH<|ZJ (let H:=NY<|d.te h;by rw[Hq ZS]at H;let⟨z,Z⟩:=XE H;let⟨Z,p⟩:=Qk Z;exact QK ⟨(At (SF t) z,z),QG,ZS⟩) h⟩
def sh P t:=ig (SF t) P
lemma Os P a b:#(sh P a∩sh P b)=HT P (SF<|a-b):=by rw[sh,sh,<-iI<|uS<|-b,<-iC,<-iC,(by simp[comp,SF,sub_eq_add_neg]:comp _ (SF a)=SF (a-b)),(by simp[comp,SF]:comp _ (SF b)=SF 0),(by grind[ig,At,SF]:ig (SF 0) P=P)];rfl
end
section
variable{j J:Type*}
abbrev cB{S}{T:Finset J}[DecidableEq J]{k}(f:j->J)t(h:∀x∈T,#{i∈S|f i=x}<=k):=let e:=Ur _ _ h;by rwa[fF,Yi t]at e
variable{P:Finset Complex}{a c:Complex}{g:MC}{n r:Nat}
def rH P n r g:=UN g/\n<=r*HT P g
def CJ a c g:=tn a<|At g c
end
section
variable{P:Finset Complex}{a c:Complex}{f g:MC}
lemma nj P a c(h:‖a‖=1)g:#(ig (CJ a c g) P∩ig g (ig (tn a c) P))=HT P g:=by rw[<-iC,<-(λa c g=>(by simp[CJ,tn,comp,At,mul_comm];ring:comp (CJ a c g) g=comp g (tn a c))),iC,iI<|by solve_by_elim,OY];rfl
abbrev qh h g P:=(by rw[HT,iC,<-iI h,iR h,OY]:HT P (comp (nv f) g)=_)
lemma oj(h:UN g):uj<|comp g:=λa b e=>let q(x:Complex):=inj h<|(Ac ..).s.t<|(congrArg (λf=>At f x) e).t ZS;eo zero_ne_one (q 0)<|q 1
end
section
open Nr.Sw.Circle
variable{n:Nat}
def lg n:=xo 2 n+1
end
abbrev PC:=Complex×Complex
abbrev TR:=PC×Complex
abbrev Qd:=TR×Complex
def tI(P:Finset Complex):=(d0 P)×ˢ P
def qd P:=tI P×ˢ P
def sD(g:MC)(s:PC):PC:=(At g s.1,At g s.2)
def sn(g:MC)(s:TR):TR:=(sD g s.1,At g s.2)
def sN(g:MC)(s:Qd):Qd:=(sn g s.1,At g s.2)
def Sq(s:PC):=‖s.1-s.2‖
def pX(s t:PC):MC:=let a:=(t.1-t.2)/(s.1-s.2)
 (a,t.1-a*s.1)
def MV(Q:Finset Complex)s:=K (pX s) {t∈Q.offDiag|Sq s=Sq t}
def fT Q(s:TR):={f∈(MV Q s.1)|At f s.2∈Q}
def fx Q(s:Qd):={f∈(fT Q s.1)|At f s.2∈Q}
section
variable{P Q:Finset Complex}{f g:MC}
section
variable{p q:PC}{s:TR}{z:Qd}
lemma SN f g s:sn (comp f g) s=sn f (sn g s):=by simp[sn,(λf g p=>show sD (comp f g) p=sD f (sD g p)by simp[sD])]
lemma SD f g s:sN (comp f g) s=sN f (sN g s):=by simp[sN,SN]
lemma uD(h:UN g)s:sn (nv g) (sn g s)=s:=by simp[sn,(λp=>(by simp[sD,uN h]:sD (nv g) (sD g p)=p)),uN h]
lemma Ud(h:UN g)s:sN (nv g) (sN g s)=s:=by simp[sN,uD h,uN h]
lemma pD(h:p.1≠p.2)q:sD (pX p q) p=q:=by unfold sD pX At;dsimp;ext1;ring;field_simp[XW h];ring
abbrev um h(e:sD f p=sD g p):=eo h (congrArg QP e)<|congrArg UP e
lemma pU(h:p.1≠p.2)(e:Sq p=Sq q):UN<|pX p q:=by unfold Sq at e;simp[UN,pX,<-e,norm_ne_zero_iff.2<|XW h]
lemma Mv(h:p.1≠p.2):g∈MV Q p↔UN g/\sD g p∈(d0 Q):=by constructor;intro G;apply ZK G;intro q H;grind[pD,pU];exact λ⟨G,H⟩=>QK ⟨sD g p,ZD H<|(pR G ..).s,um h<|pD h _⟩
lemma mF(h:s.1.1≠s.1.2):g∈fT Q s↔UN g/\sn g s∈tI Q:=by rw[fT,FN,Mv h,tI,fp];exact and_assoc
abbrev mf h:=(by rw[fx,FN,mF h,qd,fp];exact and_assoc:g∈fx Q z↔UN g/\sN g z∈qd Q)
lemma TN(h:s∈tI P):s.1.1≠s.1.2:=(XJ<|ZE h).2.2
abbrev qn(h:z∈qd P):=TN<|ZE h
end
variable{k:Nat}{p:PC}{z:Qd}
theorem OL(P:Finset Complex):#(d0 P)<=#P^2:=by rw[sq,<-Fa];exact ZS
theorem ot(h:p∈(d0 P)):2<=#P:=let⟨x,y,z⟩:=XJ h;qi.2 QG
theorem TI P:#(tI P)<=#P^3:=by rw[tI,Fa,pow_succ];exact Zj<|OL _
theorem ql P:#(qd P)<=#P^4:=by rw[qd,Fa,pow_succ];exact Zj<|TI _
def Bk P z:=b0 (K nv<|fx P z)<|λg=>ig g P
lemma Ii(h:UN f)(k:UN g)(e:nv f=nv g):f=g:=let a{f}(h:UN f):nv (nv f)=f:=(by ext1;simp[nv];simp[nv];field_simp[h.ne]);by rw[<-a h,<-a k,e]
end
section
variable{j:Type*}
def rp[DecidableEq j](S:Finset j)(G:j->Finset MC)(d:MC->j->j):=K (λt=>d t.2 t.1)<|S.sigma G
end
open Nr.Sw.Circle
variable{s:TR}
def Ei(s:TR):=(Sq s.1,‖s.2-s.1.1‖,‖s.2-s.1.2‖)
end Mt
namespace PI
open EuclideanGeometry AffineSubspace Mt
abbrev Ch:=(EuclideanSpace ℝ (Fin 2))≃ᵢ ℂ
variable{P:Finset (EuclideanSpace ℝ (Fin 2))}{x y:(EuclideanSpace ℝ (Fin 2))}
lemma V(e:Ch)x y:‖e x-e y‖=dist x y:=(dist_eq_norm (e x)<|e y).s.t<|e.dist_eq x y
def et(P:Finset (EuclideanSpace ℝ (Fin 2))):=nI 0<|distanceSet P
end PI
end Sw
namespace Dv
open Sw.PI
variable{G:Type*}[AddCommGroup G][DecidableEq G]{P:Finset Complex}{D:Finset Real}{c x y:Complex}{n C:Nat}
def Pp(P:Finset Complex):=∀c∈P,∀x∈P,∀y∈P,‖x-c‖=‖y-c‖->x=y
theorem Pp.pI(h:Pp P)(d:c∈P)t:#{y∈P|‖y-c‖=t}<=1:=vi.2 QA
structure Dt(P:Finset Complex)(D:Finset Real)(n C:Nat):Prop where
 iE:#P=n
 cQ:∀x∈P,∀y∈P,‖x-y‖∈D
 pos:Rd D
 ma:#D<=C*n
 d:Pp P
theorem b{X}(e:Ch)(u:0<n)(o:#X=n)(H:(X:Set (EuclideanSpace ℝ (Fin 2))).IsIsoscelesFree)(j:distinctDistances X<=C*n):Dt (K e X) (PI.et X) n<|C+1:=by refine⟨(Dj _ e.injective).t o,?_,?_,?_,?_⟩;intro x l y Y;apply ZK l;intro x f;apply ZK Y;intro y g;rw[V];by_cases h:x=y;simp[PI.et,h];exact Ym.2<|.inr<|QK QA;intro d j;rcases Ym.1 j with rfl|h;exact le_rfl;exact ZK h λ_ _=>dist_nonneg;rw[add_mul,one_mul];exact(je _ _).t XB;intro c p x l y Y h;obtain⟨x,f,rfl⟩:=QJ l;obtain⟨y,g,rfl⟩:=QJ Y;obtain⟨c,i,rfl⟩:=QJ p;rw[V,V,dist_comm y]at h;apply congrArg e;by_cases k:x=c;subst x;exact dist_eq_zero.1 ((dist_self c).s.t h).s;by_cases m:c=y;simp_all[dist_self];by_contra q;exact H i f g (Ne.symm k) m q<|(dist_comm c x).t h
end Dv
open scoped Real
namespace Cr
namespace Wt
variable{X κ:Type*}{S:Finset X}{A:Finset κ}{F:X->X->Complex}{f g:X->Complex}{B:Real}{b x y:Real}{z:Complex}{k n m L K M r q:Nat}{P:Finset Complex}
def ma(S:Finset X)(f:X->Complex):=∀i∈S,‖f i‖<=1
def Ts S(F:X->X->Complex)B:=∀u v:X->Complex,ma S u->ma S v->‖∑i∈S,∑j∈S,u i*v j*F i j‖<=B
theorem Ve(h:ma S f)(c:ma S g)k:ma S<|λi=>f i*g i^k:=λi H=>by rw[norm_mul,norm_pow];exact XB
theorem Ts.swap(h:Ts S F B):Ts S (λi j=>F j i) B:=λu v c V=>by rw[YF];grind[h v u V c]
variable{c:X->κ}{ψ:κ->κ->Complex}
lemma eX(f:κ->X->Complex)A S:((∑t∈A,‖∑j∈S,f t j‖^2:Real):Complex)=∑i∈S,∑j∈S,∑t∈A,f t i*conj (f t j):=by rw[Complex.ofReal_sum];simp_rw[<-ox,<-Ej,map_sum,Zl,T];rw[YF];exact nN rfl λ_ _=>YF
def Cp[DecidableEq κ]S(c:X->κ)M:=∀t,#{i∈S|c i=t}<=M
theorem mY[DecidableEq κ](d:Cp S c M)(H:∀i∈S,c i∈A)(u:κ->Real)(e:∀t,0<=u t):(∑i∈S,u (c i))<=M*∑t∈A,u t:=by rw[<-Vw H,T];exact ft λt _=>by rw[(nN rfl QG:(∑i∈l _ S,u (c i))=(∑_i∈l _ S,u t)),Fq,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right (by exact_mod_cast d t)<|e t
def OR A(ψ:κ->κ->Complex)(K:Nat):=∀x∈A,∀y∈A,(∑t∈A,ψ t x*conj (ψ t y))=if x=y then(K:Complex)^2 else 0
theorem Pv[DecidableEq κ](e:Cp S c M)(H:∀i∈S,c i∈A)(o:OR A ψ K)(d:ma S g):(∑t∈A,‖∑j∈S,g j*ψ t (c j)‖^2)<=(#S:Real)*(M*K^2):=by
 let l(i)(p:i∈S)(j)(J:j∈S):‖∑t∈A,g i*ψ t (c i)*conj _‖<=if c j=c i then(K:Real)^2 else 0:=by rw[(by rw[T];exact nN rfl λt _=>by rw[map_mul];ring:(∑t∈A,g i*ψ t (c i)*conj (g j*ψ t (c j)))=(g i*conj (g j))*(∑t∈A,ψ t (c i)*conj (ψ t<|c j))),o _ QG _ QG];by_cases h:c j=c i;simp[h,norm_pow];exact mul_le_of_le_one_left ZS XB;simp[h,Ne.symm h]
 rw[<-XR (bP:0<=∑t∈A,‖∑j∈S,g j*ψ t (c j)‖^2),<-cr,eX _];refine(norm_sum_le ..).t ?_;rw[<-nsmul_eq_mul,<-Fq];refine ft λi p=>(norm_sum_le ..).t<|(ft<|l i p).t ?_;rw[<-kF,Fq,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right (by exact_mod_cast XB) ZS
abbrev Tq[DecidableEq κ](e:Cp S c M)(h:∀i∈S,c i∈A)(o:OR A ψ K):=show Ts S _ ((#S:Real)*M*K)by intro u v p V;let w(t:κ):=∑j∈S,v j*ψ t (c j);apply((norm_sum_le ..).t<|ft λi d=>by simp only[mul_assoc,<-T,norm_mul];exact XB:‖∑i∈S,∑j∈S,u i*v j*ψ (c i) (c j)‖<=∑i∈S,1*‖w<|c i‖).t;apply le_of_sq_le_sq _ bP;refine(Xq S ..).t ?_;simp;exact(mul_le_mul_of_nonneg_left ((mY e h _ ZS).t<|mul_le_mul_of_nonneg_left (Pv e h o V) bP) bP).tq JR
def root(K:Nat):=CB<|2*(π:Complex)*Complex.I/K
def tx K(u v:Nat×Nat):=(root K^v.1)^u.1*(root K^v.2)^u.2
def FM K:=fC K×ˢ fC K
lemma oO(l:m<K)(H:n<K):(∑i∈fC K,((root K^m)^i)*conj ((root K^n)^i))=if m=n then(K:Complex)else 0:=by
 let p:=Complex.isPrimitiveRoot_exp K XO;let j(x:Nat):root K^x*conj _=1:=by rw[Ej,ox,norm_pow,(λK=>(by rw[root,(by push_cast;ring:2*(π:Complex)*Complex.I/K=(((2*π/K:Real):Complex))*Complex.I)];exact Complex.norm_exp_ofReal_mul_I _:‖root K‖=1))];simp
 simp_rw[map_pow _ (_^_) _,<-mul_pow];by_cases e:m=n;subst n;rw[j];simp;rw[ite_eq_right e];apply mul_right_cancel₀<|XW (λh=>e<|p.pow_inj l H<|mul_right_cancel₀ QG<|h.t (j n).s:root K^m*conj _≠1);rw[geom_sum_mul,Mz,mul_pow,<-map_pow,<-pow_mul,<-pow_mul,xu m K,xu n K,pow_mul,pow_mul];let d:root K^K=1:=p.pow_eq_one;simp[d]
theorem Oh K:OR (FM K) (tx K) K:=by
 rintro⟨a,b⟩u⟨c,d⟩v;simp[FM,fp,FV]at u v;let Z:=root K;let e(i j:Nat):tx K (i,j) (a,b)*conj (tx K (i,j) (c,d))=(Z^a)^i*conj ((Z^c)^i)*((Z^b)^j*conj ((Z^d)^j)):=by simp[tx,map_mul];ring
 rw[FM,Zc];simp_rw[e,<-T,<-Zl];rw[oO u.1 v.1,oO u.2 v.2];split_ifs<;>simp_all[sq]
variable{u v:X->Real}
def U(x:Real):=CB<|(x:Complex)*Complex.I
@[simp] lemma ta x y:U (x+y)=U x*U y:=by rw[U,Complex.ofReal_add,add_mul,jC];rfl
@[simp] lemma To x:‖U x‖=1:=Complex.norm_exp_ofReal_mul_I _
lemma tE x:conj (U x)=U (-x):=by simp[U,<-Complex.exp_conj]
def wv(k:Nat)x y:=U<|π/(32*k)*x*y
lemma wI(k x y:Nat):wv k (x:Real) (y:Real)=(root (64*k)^y)^x:=by rw[wv,U,root,<-yx,<-yx];congr 1;push_cast;ring
def IB(S:Finset X)(k:Nat)(u:X->Real):=∀i∈S,0<=u i/\u i<=2*k
theorem IB.d(h:IB S k u):IB S k<|λi=>(⌊u i⌋₊:Real):=λ_ H=>⟨NH _,(QN (h _ H).1).t (h _ H).2⟩
theorem Ts.LF(p:0<k)(o:IB S k u)(V:IB S k v)(t:Ts S (λi j=>F i j*wv k ⌊u i⌋₊ (v j)) B):Ts S (λi j=>F i j*wv k (u i) (v j))<|2*B:=by
 let z:=((π/16:Real):Complex)*Complex.I;let f(i):=((u i-⌊u i⌋₊:Real):Complex);let g(j):=((v j/(2*k):Real):Complex);let h:ma S f:=λi hi=>by simp only[f,cr,Jq,abs_of_nonneg<|XY<|QN (o i hi).1];linarith[Nz<|u i]
 let d:ma S g:=λi hi=>let⟨s,l⟩:=V i hi;by simp only[g,cr,Jq,abs_of_nonneg (bP:0<=v i/(2*k))];exact XB
 let e(i j):F i j*wv k (u i) (v j)=F i j*wv k ⌊u i⌋₊ (v j)*CB (z*f i*g j):=by rw[wv,wv,U,U,mul_assoc<|F i j,<-jC];congr 2;unfold f g z;push_cast;field_simp;ring
 simp_rw[e];exact(let a:=λi j=>F i j*wv k (↑⌊u i⌋₊) (v j);let b:=t;by
  intro u v w V;let t(i j:X)(k:Nat):=(u i*v j*a i j)*((z*f i*g j)^k/(k.factorial:Complex));apply(hasSum_sum λi _=>hasSum_sum λj _=>by simpa only[t,mul_assoc,Complex.exp_eq_exp_ℂ]using(NormedSpace.expSeries_div_hasSum_exp<|z*f i*g j).mul_left<|u i*v j*a i j:HasSum (λk=>∑i∈S,∑j∈S,t i j k)<|∑i∈S,∑j∈S,u i*v j*(a i j*CB (z*f i*g j))).norm_le_of_bounded (have e:=(hasSum_geometric_of_lt_one (r:=1/2) hN hN).mul_right B;by norm_num at e;exact e);intro k;rw[show(∑i∈S,∑j∈S,t i j k)=(z^k/(k.factorial:Complex))*(∑i∈S,∑j∈S,(u i*f i^k)*(v j*g j^k)*a i j) by simp[T];exact nN rfl λi _=>nN rfl λj _=>JR,norm_mul,norm_div,norm_pow,oe];exact mul_le_mul ((div_le_self bP<|by exact_mod_cast(Nat.factorial_pos k)).t<|pow_le_pow_left₀ bP (by simp only[z,norm_mul,Complex.norm_I,mul_one,cr,Jq,abs_of_pos (bP:0<π/16)];exact Yk WR) k) (b _ _ (Ve w h k)<|Ve V d k) bP bP)
theorem Ts.lf(e:0<k)(d:IB S k u)(t:Ts S (λi j=>F i j*wv k ⌊u i⌋₊ ⌊u j⌋₊) B):Ts S (λi j=>F i j*wv k (u i) (u j))<|2*(2*B):=λa b o H=>by rw[YF];refine le_trans (le_of_eq ?_)<|(LF e d d<|by simp[wv,mul_right_comm _ _<|u _];exact(LF e d d.d t).swap) b a H o;grind[wv]
def Lc(_d:Nat)(u v:X->Real)i:=(⌊u i⌋₊,⌊v i⌋₊)
abbrev Ql(o:0<k)p V(s:Cp S (Lc k u v) M):=let Z:=1024*(#S:Real)*M*k;(let l(w:X->Real)(h:IB S k w)(i)(H:i∈S):⌊w i⌋₊<64*k:=let J:=by let e:(⌊w i⌋₊:Real)<=_:=(h.d i H).2;exact_mod_cast e
 XO;let D:=Tq s (λi H=>ZL (XQ<|l u p _ H)<|XQ<|l v V _ H)<|Oh<|64*k;let h:=Ts.lf o V (F:=λi j=>wv k (u i)<|u j) (by simp_rw[mul_comm<|wv k (u _) _];exact(Ts.lf o p<|by simp_rw[mul_comm _,wI];exact D));by rwa[show Z=2*(2*(2*(2*((#S:Real)*M*((64*k:Nat):Real)))))by push_cast;ring]:Ts S _ Z)
def eS(k:Nat)(p:Complex):=(k:Real)*(1+p.re)
def nr(k:Nat)(p:Complex):=(k:Real)*(1+p.im)
def square k:=Lc k (eS k)<|nr k
def dk(P:Finset Complex):=∀p∈P,‖p‖<=1
lemma eO(p:dk P)k:IB P k<|eS k:=by intro z h;let⟨l,d⟩:=Xm<|(Hx z).t<|p z h;rw[eS];constructor<;>nlinarith[NH (α:=Real) k]
theorem nO(p:dk P)k:IB P k<|nr k:=by intro z h;let⟨l,d⟩:=Xm<|(Ox z).t<|p z h;rw[nr];constructor<;>nlinarith[NH (α:=Real) k]
def Ph(p q:Complex):=-(π/64)*‖p-q‖^2
def CY k p:=U<|-(π/(64*k))*(eS k p^2+nr k p^2)
def gM S A(f:X->κ->Complex):=∑p∈S×ˢ S,‖∑j∈A,f p.1 j*conj (f p.2 j)‖^2
def oE S(u:X->Real)(k:Nat):=‖∑i∈S,U (k*u i)‖^2
theorem BO S(u:X->Real)(k l:Nat):‖∑i∈S,U (k*u i)*conj (U<|l*u i)‖^2=‖∑i∈S,U (l*u i)*conj (U<|k*u i)‖^2:=by rw[<-Gj _,map_sum];simp[map_mul,mul_comm<|conj _]
lemma nR(h:r*|x-y|<=1):(r:Real)^2<=4*‖∑j∈fC r,U (j*x)*conj (U<|j*y)‖^2:=by
 let f(j:Nat):=U (j*x)*conj (U<|j*y);let l(j)(J:j∈fC r):1/2<=(f j).re:=by rw[(by rw[sub_eq_add_neg,ta,<-tE]:f j=U ((j:Real)*x-j*y)),U,Complex.exp_ofReal_mul_I_re];exact le_trans (by grind[sq_le_sq.2<|(by rw[<-mul_sub,abs_mul,abs_of_nonneg<|NH _];exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast(XM J).le)<|abs_nonneg _) h:|(j:Real)*x-j*y|<=1).t<|le_abs_self _]) Real.one_sub_sq_div_two_le_cos
 let e:=(ft l).t<|(Complex.re_sum ..).ge.t<|Complex.re_le_norm _;rw[Fq,Yc,nsmul_eq_mul]at e;nlinarith
def ld(S:Finset X)(b:X->Nat):={z∈(S×ˢ S)|b z.1=b z.2}
theorem cy b(u:X->Real)(l:0<r)(h:∀i∈S,∀j∈S,b i=b j->r*|u i-u j|<=1):(#(ld S b):Real)*r<=8*(∑k∈fC r,oE S u k):=by
 let o(i:X)(j:Nat):=U<|j*u i;let t(p:X×X):=‖∑j∈fC r,o p.1 j*conj (o p.2 j)‖^2;let e:(#(ld S b):Real)*r^2<=4*gM S (fC r) o:=by rw[<-nsmul_eq_mul,<-Fq];exact le_trans (le_trans (ft λz Z=>let⟨Z,e⟩:=Qk Z;by grind[nR])<|Zg YD<|QA)<|le_of_eq<|(T ..).s
 let d:gM S (fC r) (λi j=>U<|j*u i)<=2*r*(∑k∈fC r,oE S u k):=(by
  let f(z:Nat×Nat):=‖∑i∈S,U (z.1*u i)*conj (U<|z.2*u i)‖^2;let A:=fC r×ˢ fC r;let L:={z∈A|z.2<=z.1};let s:(∑z∈L,f z)<=r*(∑k∈fC r,oE S u k):=let p(z)(Z:z∈L):((z.1-z.2,z.2):Nat×Nat)∈A:=let⟨o,H⟩:=QV<|ZA Z;QG;le_trans (le_of_eq<|by rw[Dg<|by rintro⟨i,j⟩C⟨k,l⟩t e;let h:=ZB C;let d:=ZB t;simp at e⊢;omega];exact nN rfl λz Z=>(by simp[OV<|(Qk Z).2,sub_eq_add_neg,add_mul,neg_mul,tE,<-ta]:‖∑i∈S,U (z.1*u i)*conj (U<|z.2*u i)‖^2=_))<|le_trans (Zg
   (Yg.2 p)<|λ_ _ _=>sq_nonneg _)<|le_of_eq<|(by simp[A,Zc,Fq,<-T]:∑z∈A,oE S u z.1=_);rw[(λS A f=>(Jj<|by rw[gM,gM,eX _,eX _,<-Jo A A,<-Jo S S,YF];exact nN rfl λp _=>nN rfl λs _=>by simp;ring:gM S A f=gM A S (λj i=>f i j)))];change(∑z∈A,f z)<=_;rw[<-Zr A<|λz=>z.2<=z.1];linarith only[s,(by exact(show(∑z∈f0 (λz=>¬z.2<=z.1) A,f z)=∑z∈i0 XP _,f z by rw[Dg ZS];exact nN rfl λz _=>BO S u ..)▸Zg (Yg.2 λz Z=>QG) (λ_ _ _=>sq_nonneg _):(∑z∈f0 (λz=>¬z.2<=z.1) A,f z)<=∑z∈L,f z)]);apply le_of_mul_le_mul_right _ (bP:0<(r:Real));exact YA e d
abbrev PC:=Complex×Complex
def LK(z:PC):=‖z.1-z.2‖
def lE(r:Nat)z:=⌊r*LK z⌋₊
def et P:=oE (P×ˢ P)<|λz=>Ph z.1 z.2
theorem fo(i:0<=x)(Y:0<=y)(h:⌊x⌋₊=⌊y⌋₊):|x-y|<=1:=by let e:=Nz x;let d:=QN i;rw[h]at e d;exact Xo ⟨Yk<|Nz y,Yk<|QN Y⟩
lemma bound(p:dk P){z:PC}(h:z∈P×ˢ P):LK z<=2:=(norm_sub_le ..).t<|(add_le_add (p _<|ZE h)<|p _<|ZH h).tq hN
lemma Bi(H:dk P)(p:0<r):(#(ld (P×ˢ P)<|lE r):Real)*r<=8*(∑k∈fC r,et P k):=Wt.cy (lE r) _ p λi t j J h=>let d(z:PC):0<=LK z:=norm_nonneg _;let o:=fo XB XB h;by rw[<-mul_sub,abs_mul,abs_of_nonneg bP]at o;change(r:Real)*|-(π/64)*LK i^2- -(π/64)*LK j^2|<=_;rw[<-mul_sub,sq_sub_sq,abs_mul,abs_neg,abs_of_pos XB,abs_mul,abs_of_nonneg XB];calc _=r*|LK i-LK j| *(π/64*(LK i+LK j)):=JR
 _<=1*(4/64*(2+2)):=let s:=bound H t;let C:=bound H J;let e:=d i;let l:=d j;by gcongr;exact WR.le
 _<=1:=hN
variable{w:Nat->Real}{t:Nat}
theorem uy(j:∀i,0<=w i)(e:w 0<=B)(h:∀i<r,0< i->i*w i<=B)(l:r<=2^L):∑i∈fC r,w i<=(L+1:Real)*B:=by induction L generalizing r with
 |zero=>rw[pow_zero]at l;refine(Zg (range_mono l)<|λi _ _=>j i).t ?_;exact YM e
 |succ L G=>
  let d:=2^L;let a:=r-d;let Z:=min r d;let s:=G (r:=Z) QG<|min_le_right ..;let J:(∑i∈fC a,w (Z+i))<=B:=by let C:=(j _).t e;apply le_of_mul_le_mul_left _ (show(0:Real)<d by positivity);rw[T];exact le_trans (ft (g:=λ_=>B) λi H=>let p:=XM H;by exact(mul_le_mul_of_nonneg_right (by exact_mod_cast XO)<|j _).t<|h (Z+i) XO XO)<|by rw[Fq,Yc,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right (by exact_mod_cast(by rw[pow_succ]at l;omega)) C
  rw[<-show Z+a=r from(by omega),sum_range_add];push_cast;exact YA s J
lemma dc P:et P 0=(#P:Real)^4:=by simp[et,oE,U,sq,Fa];ring
abbrev bO(p:dk P)(d:0<k)(h:Cp P (square k) M)e(s:#P<=n):=(by
 let j:(k:Real)^3*M^2<=(t:Real)^2*n^2:=Qh e;rw[et,oE,Zc];calc _<=_:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bP (by simp_rw[(λp q=>(by unfold CY wv;rw[<-ta,<-ta,<-ta];congr 1;unfold Ph eS nr;rw[<-ox,Ky,Nx,Kx];field_simp;ring:U (k*Ph p q)=CY k p*CY k q*(wv k (eS k p) (eS k q)*wv k (nr k p) (nr k q))))];exact Ql d (eO p k) (nO p k) h _ _ (λ_ _=>(To _).le)<|λ_ _=>(To _).le) _) ZS
  _=1024^2*(#P:Real)^2*((k:Real)^3*M^2):=JR
  _<=1024^2*(n:Real)^2*((t:Real)^2*n^2):=XG
  _=_:=JR:k*et P k<=(1024:Real)^2*t^2*n^4)
def Pc P r t n:=∀k<r,0<k->∃M,Cp P (square k) M/\k^3*M^2<=t^2*n^2
abbrev Hg H(s:_)(J:0<t)(D:Pc P r t n)p(o:r<=2^L):=let j:_<=8388608*(L+1:Real)*t^2*n^4:=((Bi H p).t<|mul_le_mul_of_nonneg_left (uy (λk=>sq_nonneg _) (by
 rw[dc];exact(pow_le_pow_left₀ bP (Qh s) 4).t<|le_mul_of_one_le_left bP<|by exact_mod_cast(NX XD<|pow_pos J 2)) (λk l h=>let⟨M,e,O⟩:=D k l h;bO H h e O s) o) hN).tq JR;Qh j
end Wt
namespace Fl
open Wt
variable{Y n:Type*}{S:Finset Y}{A:Finset n}{F:n->Y->Complex}{f:n->Complex}{g:Y->Complex}{B:Real}{z:Complex}{k H K M i:Nat}{P:Finset Complex}{u v:n->Real}{w t:Y->Real}
def x A S(F:n->Y->Complex)B:=∀(u:n->Complex)(v:Y->Complex),ma S v->‖∑i∈A,∑j∈S,u i*v j*F i j‖^2<=B*(∑i∈A,‖u i‖^2)
abbrev x.y(b:0<=B)(h:x A S F B)(o:ma A f)p(Z:‖z‖<=1/2):=show x A S (λi j=>F i j*CB (z*f i*g j)) (4*B)by
 intro u v V;let t(i:n)(j:Y)(k:Nat):=(u i*v j*F i j)*((z*f i*g j)^k/(k.factorial:Complex));let c:=gq<|B*(∑i∈A,‖u i‖^2);let U:=∑i∈A,∑j∈S,u i*v j*(F i j*CB (z*f i*g j));let J:‖U‖<=2*c:=by
  apply(hasSum_sum λi _=>hasSum_sum (f:=t i) λj _=>by simpa[t,mul_assoc,Complex.exp_eq_exp_ℂ]using(NormedSpace.expSeries_div_hasSum_exp<|z*f i*g j).mul_left<|u i*v j*F i j).norm_le_of_bounded (let e:=(hasSum_geometric_of_lt_one (r:=1/2) hN hN).mul_right c;by norm_num at e;exact e);intro k;rw[(by simp[T];exact nN rfl λi _=>nN rfl λj _=>JR:(∑i∈A,∑j∈S,t i j k)=(z^k/(k.factorial:Complex))*(∑i∈A,∑j∈S,(u i*f i^k)*(v j*g j^k)*F i j)),norm_mul,norm_div,norm_pow,oe];exact mul_le_mul ((div_le_self (pow_nonneg (norm_nonneg z) k)<|by exact_mod_cast(Nat.factorial_pos k)).t XB)
   (Real.le_sqrt_of_sq_le<|(h (λi=>u i*f i^k) _<|Ve V p k).t<|mul_le_mul_of_nonneg_left (ft λi d=>by rw[norm_mul];exact pow_le_pow_left₀ bP (mul_le_of_le_one_right bP<|by rw[norm_pow];exact XB) _) b) bP bP
 refine(pow_le_pow_left₀ bP J 2).tq ?_;rw[mul_pow,wq bP];ring
abbrev x.square(b:0<=B)(h:x A S F B)o:=(let w(i):=∑j∈S,g j*F i j;let e:=h (λi=>conj<|w i) g o;let l(i):∑j∈S,conj (w i)*g j*F i j=((‖w i‖^2:Real):Complex):=by simp[mul_assoc,<-T,<-ox,<-Ej];exact mul_comm ..
 by simp_rw[l,Gj]at e;rw[<-Complex.ofReal_sum,cr,Jq,sq_abs]at e;nlinarith:(∑i∈A,‖∑j∈S,g j*F i j‖^2)<=B)
theorem kn(g:Y->Complex){c}(b:∀i∈S,c i<K)(p:Cp S c M):(∑t∈fC K,‖∑j∈S,g j*(root K^c j)^t‖^2)<=(K:Real)*M*∑j∈S,‖g j‖^2:=by
 let L(m:Nat):={j∈S|c j=m};let D(m):‖∑j∈L m,g j‖^2<=M*∑j∈L m,‖g j‖^2:=(pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).t<|let h:=Xq (L m) (λ_=>(1:Real))<|λj=>‖g j‖;by simp at h;exact h.t<|mul_le_mul_of_nonneg_right (by exact_mod_cast p m) bP
 let v(k):=∑j∈L k,g j;let X:=fC K;let B:=∀j∈S,c j∈X;let Z(t):∑j∈S,g j*(root K^c j)^t=∑m∈X,v m*(root K^m)^t:=by rw[<-Vw<|λ_ h=>XQ<|b _ h];grind[Zl,nN]
 simp_rw[Z];let W:_=(K:Real)*∑m∈X,‖v m‖^2:=by
  apply Jj;rw[eX _,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_natCast,VF];refine nN rfl λm o=>?_;let T (j)(J:j∈X):(∑t∈X,v m*(root K^m)^t*conj _)=if m=j then K*((‖v m‖^2:Real):Complex)else 0:=by
   let e(t:Nat):v m*(root K^m)^t*conj (v j*(root K^j)^t)=v m*conj (v j)*((root K^m)^t*conj ((root K^j)^t)):=by rw[map_mul];ring
   rw[nN rfl<|λt(_:t∈X)=>e t,<-VF,(oO (XM o)<|XM J)];split_ifs with h;subst j;rw[Ej,ox,mul_comm];rw[MZ]
  rw[nN rfl T];simp[o]
 rw[W,mul_assoc];refine mul_le_mul_of_nonneg_left ?_<|NH _;let l:=ft (s:=X) λm _=>D m;rw[<-VF]at l;rwa[<-Vw (λ_ h=>XQ<|b _ h) _]
theorem Es(h:∀g,ma S g->(∑i∈A,‖∑j∈S,g j*F i j‖^2)<=B):x A S F B:=λu v V=>by simp[mul_assoc,<-T];refine(pow_le_pow_left₀ bP (norm_sum_le ..) 2).t ?_;simp_rw[norm_mul];rw[mul_comm B];exact(Xq ..).t<|mul_le_mul_of_nonneg_left XB bP
theorem x.LF(d:0<=B)(p:0<k)(o:IB A k u)(V:IB S k w)(T:x A S (λi j=>F i j*wv k ⌊u i⌋₊ (w j)) B):x A S (λi j=>F i j*wv k (u i) (w j))<|4*B:=by
 let z:=((π/16:Real):Complex)*Complex.I;let f(i):=((u i-⌊u i⌋₊:Real):Complex);let g(j):=((w j/(2*k):Real):Complex);let e(i j):F i j*wv k (u i) (w j)=F i j*wv k ⌊u i⌋₊ (w j)*CB (z*f i*g j):=by rw[wv,wv,U,U,mul_assoc<|F i j,<-jC];congr 2;unfold f g z;push_cast;field_simp;ring
 simp_rw[e];exact T.y d (λi b=>by simp only[f,cr,Jq,abs_of_nonneg<|XY<|QN (o i b).1];linarith[Nz<|u i]) (λi b=>let⟨s,l⟩:=V i b;by simp only[g,cr,Jq,abs_of_nonneg (bP:0<=w i/(2*k))];exact XB)<|by simp only[z,norm_mul,Complex.norm_I,mul_one,cr,Jq,abs_of_pos (bP:0<π/16)];exact Yk WR
theorem x.Lr(d:0<=B)(p:0<k)(o:IB A k u)(V:IB S k w)(T:x A S (λi j=>F i j*wv k (u i) ⌊w j⌋₊) B):x A S (λi j=>F i j*wv k (u i) (w j))<|4*B:=by
 let z:=((π/16:Real):Complex)*Complex.I;let f(i):=((u i/(2*k):Real):Complex);let g(j):=((w j-⌊w j⌋₊:Real):Complex);let e(i j):F i j*wv k (u i) (w j)=F i j*wv k (u i) ⌊w j⌋₊*CB (z*f i*g j):=by rw[wv,wv,U,U,mul_assoc<|F i j,<-jC];congr 2;unfold f g z;push_cast;field_simp;ring
 simp_rw[e];exact T.y d (λi b=>let⟨s,l⟩:=o i b;by simp only[f,cr,Jq,abs_of_nonneg (bP:0<=u i/(2*k))];exact(div_le_one bP).2 l) (λi b=>by simp only[g,cr,Jq,abs_of_nonneg<|XY<|QN (V i b).1];linarith[Nz<|w i])<|by simp only[z,norm_mul,Complex.norm_I,mul_one,cr,Jq,abs_of_pos (bP:0<π/16)];exact Yk WR
abbrev x.lf b h c V(T:x A S (λi j=>F i j*wv k ⌊u i⌋₊ ⌊w j⌋₊) B):=Lr XB h c V<|LF b h c V.d T
theorem Ef(l:0<k)(h:IB S k w)(i)(b:i∈S):⌊w i⌋₊<64*k:=let e:(⌊w i⌋₊:Real)<=_:=(h.d i b).2;let c:=Qh e;XO
abbrev pX h(c:IB S k w)V(i)b:=show Lc k w t i∈FM (64*k)from ZL (XQ<|Ef h c _ b)<|XQ<|Ef h V _ b
theorem sy(s:0<k)(b:dk P)(O:Cp P (square k) M)(D:IB A k u)(V:IB A k v)(J:Cp A (Lc k u v) H):(∑i∈A,‖∑j∈P,wv k (u i) (eS k j)*wv k (v i) (nr k j)‖^2)<=1048576*(#P:Real)*H*M*k^2:=let B:=(H:Real)*(#P*(M*((64*k:Nat):Real)^2));let h:=(x.lf bP s V (nO b k) (F:=λi j=>wv k (u i)<|eS k j) (by simp_rw[mul_comm<|wv k (u _) _];exact x.lf (bP) s D (eO b k)<|by simp_rw[mul_comm _,wI];exact Es λg T=>let l(r:Nat×Nat):=‖∑j∈P,g j*tx (64*k) r (square k j)‖^2;(mY J (pX s D V) l<|λ_=>sq_nonneg _).t<|mul_le_mul_of_nonneg_left (Pv O (pX s (eO b k)<|nO b k) (Oh<|64*k) T) bP:x A P _<|4*(4*B))).square bP (g:=λ_=>1)<|λi _=>ZS;QG
theorem Dn(T:0<k)(V:IB A k u)(Z:Cp A (λi=>⌊u i⌋₊) H)(c:Y->Nat)(O:∀i∈S,c i<=2*k)(b:Ij c S)(G:ma S g):(∑i∈A,‖∑j∈S,g j*wv k (u i) (c j)‖^2)<=256*(H:Real)*k*#S:=by
 let o:x A S (λi j=>1*wv k ⌊u i⌋₊ (c j))<|(H:Real)*((64*k:Nat):Real)*#S:=by simp_rw[one_mul,wI];exact Es λl C=>let w(a:Nat):=‖∑j∈S,l j*(root (64*k)^c j)^a‖^2;((mY Z (λ_ h=>XQ<|Ef T V _ h) w<|λ_=>sq_nonneg _).t<|mul_le_mul_of_nonneg_left (kn l QG<|λj=>vi.2 QA) bP).t<|by rw[qe,mul_one,<-mul_assoc];exact mul_le_mul_of_nonneg_left (by simpa using ft λi J=>pow_le_one₀ (norm_nonneg _)<|C i J) bP
 let D:IB S k<|λj=>(c j:Real):=λj q=>⟨NH _,by dsimp;exact_mod_cast XB⟩;let e:=(x.LF (bP) T V D o).square bP G;exact QG
end Fl
end Cr
end
end Nr
end
