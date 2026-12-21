import Mathlib

/-!
A crossing-sign formalization for the list edge colouring problem.
Reference: A. Jafari, The List Edge-Coloring Conjecture for New Infinite
Families, arXiv:2608.22895, section 2.  We compare signs by products over
unordered pairs, so no enumeration of the perfect matchings is required.
-/

noncomputable section
open Classical Finset
namespace LecCross

variable {E V : Type} {n k : ℕ}

def Loop (g : E → Sym2 V) := ∀ e, ¬ (g e).IsDiag
abbrev Adj (g : E → Sym2 V) (e f : E) := e ≠ f ∧ ∃ v, v ∈ g e ∧ v ∈ g f
def Star (g : E → Sym2 V) (S : Finset E) (v : V) := S.filter fun e => v ∈ g e
def Par (g : E → Sym2 V) (S : Finset E) (e : E) := S.filter fun f => g f = g e
def Act (g : E → Sym2 V) (S : Finset E) := S.biUnion fun e => (g e).toFinset
def Reg (g : E → Sym2 V) (S : Finset E) (k : ℕ) :=
  ∀ e ∈ S, (Par g S e).card = 1 ∧ ∀ v ∈ g e, (Star g S v).card = k
abbrev PM (g : E → Sym2 V) (S M : Finset E) :=
  M ⊆ S ∧ (∀ e ∈ M, ∀ f ∈ M, ¬ Adj g e f) ∧ ∀ v ∈ Act g S, ∃ e ∈ M, v ∈ g e
def Facts [Fintype E] (g : E → Sym2 V) (S : Finset E) (k : ℕ) :=
  univ.filter fun F : Finset (Finset E) =>
    F.card = k ∧ F.biUnion id = S ∧ (∀ M ∈ F, PM g S M) ∧
      ∀ M ∈ F, ∀ N ∈ F, M ≠ N → Disjoint M N
abbrev Cross (g : E → Sym2 V) (o : Fin n ↪ V) (P : Finset E) :=
  ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧
    ∃ e ∈ P, ∃ f ∈ P, g e = s(o a, o c) ∧ g f = s(o b, o d)
def MS (g : E → Sym2 V) (o : Fin n ↪ V) (M : Finset E) : ℤ :=
  (-1:ℤ)^((M.powersetCard 2).filter (Cross g o)).card
def factorizationSign (g : E → Sym2 V) (o : Fin n ↪ V) (U : Finset (Finset E)) : ℤ :=
  ∏ M ∈ U, MS g o M
def PF [Fintype E] (g : E → Sym2 V) (o : Fin n ↪ V) (S : Finset E) (k : ℕ) : ℤ :=
  ∑ U ∈ Facts g S k, factorizationSign g o U
def bnd (g : E → Sym2 V) (o : Fin n ↪ V) (e : E) := univ.filter fun i => o i ∈ g e
abbrev Inv (g : E → Sym2 V) (o : Fin n ↪ V) (π : Equiv.Perm (Fin n)) (e : E) :=
  ∃ i j, i < j ∧ π j < π i ∧ g e = s(o i, o j)
def σ (g : E → Sym2 V) (o : Fin n ↪ V) (π : Equiv.Perm (Fin n)) (S : Finset E) : ℤ :=
  (-1 : ℤ) ^ (S.filter (Inv g o π)).card

variable {g : E → Sym2 V} {S M : Finset E} {o : Fin n ↪ V}
  {U : Finset (Finset E)} {e f : E} {v : V}

lemma pm_one (hm : PM g S M) (he : e ∈ M) (hf : f ∈ M) (ha : v ∈ g e)
    (hb : v ∈ g f) : e = f :=
  by_contra fun h => hm.2.1 e he f hf ⟨h,v,ha,hb⟩

lemma vertex : v ∈ Act g S ↔ ∃ e ∈ S, v ∈ g e := by simp [Act]

lemma sympair {z : Sym2 V} (h : ¬ z.IsDiag) : ∃ a b, a ≠ b ∧ z = s(a,b) := by
  refine Sym2.inductionOn z ?_ h
  exact fun a b hn => ⟨a,b,hn,rfl⟩

lemma active (ho : univ.map o = Act g S) (i : Fin n) : o i ∈ Act g S := by
  rw [← ho]
  exact mem_map.mpr ⟨i,mem_univ _,rfl⟩

lemma valid (ho : univ.map o = Act g S) (hv : v ∈ Act g S) : ∃ i, o i = v := by
  rw [← ho] at hv
  obtain ⟨i,_,hi⟩ := mem_map.mp hv
  exact ⟨i,hi⟩

lemma degree (hr : Reg g S k) (h : v ∈ Act g S) : (Star g S v).card = k := by
  obtain ⟨e,he,hv⟩ := vertex.mp h
  exact (hr e he).2 v hv

lemma simple (hr : Reg g S k) : Set.InjOn g S := by
  intro e he f hf h
  have a : e ∈ Par g S e := mem_filter.mpr ⟨he,rfl⟩
  have b : f ∈ Par g S e := mem_filter.mpr ⟨hf,h.symm⟩
  obtain ⟨w,hw⟩ := card_eq_one.mp (hr e he).1
  rw [hw,mem_singleton] at a b
  exact a.trans b.symm

lemma bd (hg : Loop g) (ho : univ.map o = Act g S) (he : e ∈ S) :
    ∃ i j : Fin n, i < j ∧ g e = s(o i, o j) := by
  obtain ⟨a,b,h,hab⟩ := sympair (hg e)
  obtain ⟨i,rfl⟩ := valid ho (vertex.mpr ⟨e,he,by rw [hab]; exact Sym2.mem_mk_left a b⟩)
  obtain ⟨j,rfl⟩ := valid ho (vertex.mpr ⟨e,he,by rw [hab]; exact Sym2.mem_mk_right _ b⟩)
  rcases lt_or_gt_of_ne (show i ≠ j from fun hh => h (congrArg o hh)) with h'|h'
  · exact ⟨i,j,h',hab⟩
  · exact ⟨j,i,h',hab.trans Sym2.eq_swap⟩

lemma bd_pair {i j : Fin n} (he : g e = s(o i,o j)) : bnd g o e = {i,j} := by
  ext a
  simp [bnd,he,Sym2.mem_iff]

lemma pm_bd (hm : PM g S M) (ho : univ.map o = Act g S) :
    M.biUnion (bnd g o) = univ ∧ Set.PairwiseDisjoint (M : Set E) (bnd g o) := by
  constructor
  · ext i
    obtain ⟨e,he,hv⟩ := hm.2.2 _ (active ho i)
    exact iff_of_true (mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨mem_univ _,hv⟩⟩) (mem_univ _)
  · intro e he f hf h
    exact disjoint_left.mpr fun i hi hj =>
      h (pm_one hm he hf (mem_filter.mp hi).2 (mem_filter.mp hj).2)

lemma facts_iff [Fintype E] : U ∈ Facts g S k ↔
    U.card = k ∧ U.biUnion id = S ∧ (∀ M ∈ U, PM g S M) ∧
    ∀ M ∈ U, ∀ N ∈ U, M ≠ N → Disjoint M N := by simp only [Facts,mem_filter,mem_univ,true_and]

lemma facts_dis [Fintype E] (hu : U ∈ Facts g S k) :
    Set.PairwiseDisjoint (U : Set (Finset E)) id :=
  fun _ ha _ hb hab => (facts_iff.mp hu).2.2.2 _ ha _ hb hab

lemma sq_sign {a : ℤ} (m : ℕ) (ha : a*a=1) : a^m * a^m = 1 := by rw [← mul_pow,ha,one_pow]

lemma square_ms (g : E → Sym2 V) (o : Fin n ↪ V) (M : Finset E) :
    MS g o M * MS g o M = 1 := sq_sign _ (by decide)

lemma square_fs (g : E → Sym2 V) (o : Fin n ↪ V) (U : Finset (Finset E)) :
    factorizationSign g o U * factorizationSign g o U = 1 := by simp [factorizationSign,← prod_mul_distrib,square_ms]

lemma square_σ (g : E → Sym2 V) (o : Fin n ↪ V) (π : Equiv.Perm (Fin n)) (S : Finset E) :
    σ g o π S * σ g o π S = 1 := sq_sign _ (by decide)

lemma sq_ne {x : ℤ} (h : x*x=1) : x ≠ 0 := by intro he; simp [he] at h

lemma σ_prod (g : E → Sym2 V) (o : Fin n ↪ V) (π : Equiv.Perm (Fin n)) (S : Finset E) :
    σ g o π S = ∏ e ∈ S, if Inv g o π e then (-1:ℤ) else 1 := by
  rw [← prod_filter,prod_const]
  rfl

section Pairs
variable {A R : Type} [CommMonoid R]

lemma pair_step (s : Finset A) {a : A} (ha : a ∉ s) (w : A → A → R) :
    (∏ i ∈ insert a s, ∏ j ∈ insert a s, w i j) =
      w a a * (∏ i ∈ s, (w a i * w i a)) * (∏ i ∈ s, ∏ j ∈ s, w i j) := by
  rw [prod_insert ha,prod_insert ha]
  simp_rw [prod_insert ha]
  simp only [prod_mul_distrib]
  ac_rfl

lemma pair_congr (s : Finset A) (u w : A → A → R)
    (h0 : ∀ a ∈ s, u a a = w a a)
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → u a b * u b a = w a b * w b a) :
    (∏ i ∈ s, ∏ j ∈ s, u i j) = ∏ i ∈ s, ∏ j ∈ s, w i j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [pair_step s ha u, pair_step s ha w, h0 _ (mem_insert_self _ _),
      ih (fun i hi => h0 i (mem_insert_of_mem hi))
        (fun i hi j hj => h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))]
    congr 1
    congr 1
    exact prod_congr rfl fun i hi =>
      h a (mem_insert_self _ _) i (mem_insert_of_mem hi) (ne_of_mem_of_not_mem hi ha).symm

lemma pair_powers (s : Finset A) (u : A → A → R) (f : Finset A → R)
    (h0 : ∀ a ∈ s, u a a = 1)
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → u a b * u b a = f {a,b}) :
    (∏ i ∈ s, ∏ j ∈ s, u i j) = ∏ P ∈ s.powersetCard 2, f P := by
  let b : A → ℕ := fun a => if he : a ∈ s then
    (Fintype.equivFin (↥s) (⟨a,he⟩)).val else 0
  have hb : Set.InjOn b s := by
    intro i hi j hj he
    simp only [b,dite_eq_left (show i ∈ s from hi), dite_eq_left (show j ∈ s from hj)] at he
    exact congrArg Subtype.val ((Fintype.equivFin _).injective (Fin.ext he))
  let w : A → A → R := fun i j => if b i < b j then f {i,j} else 1
  rw [pair_congr s u w (by intro i hi; simp [h0 i hi,w]) (by
    intro i hi j hj hij
    rw [h i hi j hj hij]
    rcases lt_or_gt_of_ne (hb.ne hi hj hij) with hi'|hi'
    · simp [w,hi',hi'.not_gt]
    · simp [w,hi',hi'.not_gt,pair_comm i j])]
  rw [← prod_product s s (fun t => w t.1 t.2)]
  let p := fun t : A × A => b t.1 < b t.2
  have hprod : (∏ t ∈ s ×ˢ s, w t.1 t.2) =
      ∏ t ∈ (s ×ˢ s).filter p, f {t.1,t.2} := by rw [prod_filter]
  rw [hprod]
  apply prod_bij (fun t _ => {t.1,t.2})
  · rintro ⟨i,j⟩ h
    obtain ⟨hij,hlt⟩ := mem_filter.mp h
    have ne : i ≠ j := fun h => (ne_of_lt (show b i < b j from hlt)) (congrArg b h)
    exact mem_powersetCard.mpr ⟨by
      simpa [insert_subset_iff] using mem_product.mp hij, by simp [ne]⟩
  · rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl he
    have h1 : b i < b j := (mem_filter.mp hij).2
    have h2 : b k < b l := (mem_filter.mp hkl).2
    have hm : i = k ∨ i = l := by
      have t : i ∈ ({k,l} : Finset A) := by
        change ({i,j} : Finset A) = {k,l} at he
        rw [← he]; simp
      simpa using t
    have hn : j = k ∨ j = l := by
      have t : j ∈ ({k,l} : Finset A) := by
        change ({i,j} : Finset A) = {k,l} at he
        rw [← he]; simp
      simpa using t
    rcases hm with rfl|rfl <;> rcases hn with rfl|rfl <;> first | rfl | omega
  · intro P hP
    obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hP
    obtain ⟨i,j,hn,rfl⟩ := card_eq_two.mp hc
    have hi := hsub (show i ∈ ({i,j} : Finset A) by simp)
    have hj := hsub (show j ∈ ({i,j} : Finset A) by simp)
    rcases lt_or_gt_of_ne (hb.ne hi hj hn) with h'|h'
    · exact ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,h'⟩,rfl⟩
    · exact ⟨(j,i),mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,h'⟩,pair_comm _ _⟩
  · intros; rfl

end Pairs
end LecCross
end


noncomputable section
open Classical Finset
namespace LecCross
variable {E V : Type} {n k : ℕ} {g : E → Sym2 V} {S M : Finset E} {o : Fin n ↪ V}
  {U : Finset (Finset E)} {e f : E} {v : V}


def cmp {m : ℕ} (i j : Fin m) : ℤ := if i < j then 1 else -1
def factor (g : E → Sym2 V) (o : Fin n ↪ V) (e f : E) : ℤ :=
  ∏ i ∈ bnd g o e, ∏ j ∈ bnd g o f, cmp i j
def cs (g : E → Sym2 V) (o : Fin n ↪ V) (T : Finset E) : ℤ :=
  if Cross g o T then -1 else 1

lemma msprod (g : E → Sym2 V) (o : Fin n ↪ V) (M : Finset E) :
    (∏ P ∈ M.powersetCard 2, cs g o P) = MS g o M := by
  unfold cs MS
  rw [← prod_filter,prod_const]

lemma ord_inj {a b c d : Fin n} (ha : a < b) (hc : c < d)
    (h : s(o a, o b) = s(o c,o d)) : a = c ∧ b = d := by
  simp at h
  omega

lemma cross_iff {a b c d : Fin n} (ha : a < b) (hc : c < d) (he : g e = s(o a, o b))
    (hf : g f = s(o c, o d)) :
    Cross g o {e,f} ↔ (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b) := by
  constructor
  · rintro ⟨i,j,l,m,hij,hjl,hlm,u,hu,w,hw,eu,ew⟩
    simp only [mem_insert,mem_singleton] at hu hw
    have hu' : (a = i ∧ b = l) ∨ (c = i ∧ d = l) := by
      rcases hu with rfl|rfl
      · exact .inl (ord_inj ha (hij.trans hjl) (he.symm.trans eu))
      · exact .inr (ord_inj hc (hij.trans hjl) (hf.symm.trans eu))
    have hw' : (a = j ∧ b = m) ∨ (c = j ∧ d = m) := by
      rcases hw with rfl|rfl
      · exact .inl (ord_inj ha (hjl.trans hlm) (he.symm.trans ew))
      · exact .inr (ord_inj hc (hjl.trans hlm) (hf.symm.trans ew))
    omega
  · rintro (⟨h1,h2,h3⟩|⟨h1,h2,h3⟩)
    · exact ⟨a,c,b,d,h1,h2,h3,e,by simp,f,by simp,he,hf⟩
    · exact ⟨c,a,d,b,h1,h2,h3,f,by simp,e,by simp,hf,he⟩

lemma fcross (hg : Loop g) (ho : univ.map o = Act g S)
    (he : e ∈ S) (hf : f ∈ S) (hd : Disjoint (bnd g o e) (bnd g o f)) :
    factor g o e f = cs g o {e,f} := by
  obtain ⟨a,b,hab,ea⟩ := bd hg ho he
  obtain ⟨c,d,hcd,ec⟩ := bd hg ho hf
  unfold cs factor
  rw [bd_pair ea,bd_pair ec] at hd
  rw [bd_pair ea,bd_pair ec,if_congr (cross_iff hab hcd ea ec) rfl rfl]
  simp only [prod_pair hab.ne,prod_pair hcd.ne,cmp]
  simp at hd
  split_ifs <;> first | norm_num; done | omega

lemma cmp_sq {m : ℕ} (i j : Fin m) : cmp i j * cmp i j = 1 := by
  unfold cmp
  split <;> decide

lemma factor_sq (g : E → Sym2 V) (o : Fin n ↪ V) (e f : E) :
    factor g o e f * factor g o e f = 1 := by
  simp [factor,← prod_mul_distrib,cmp_sq]

def iv (π : Equiv.Perm (Fin n)) (i j : Fin n) : ℤ :=
  if i < j ∧ π j < π i then -1 else 1

lemma sgn_prod (π : Equiv.Perm (Fin n)) :
    (Equiv.Perm.sign π : ℤ) = ∏ i, ∏ j, iv π i j := by
  change Units.coeHom ℤ (Equiv.Perm.sign π) = _
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi,map_prod]
  apply prod_congr rfl
  intro i _
  rw [map_prod, show Finset.Ioi i = univ.filter (fun j => i < j) by ext; simp, prod_filter]
  apply prod_congr rfl
  intro j _
  by_cases h : i < j
  · have he : π i ≠ π j := π.injective.ne h.ne
    rcases lt_or_gt_of_ne he with h'|h' <;> simp [iv,h,h',h'.not_gt]
  · simp [h,iv]

lemma iv_cmp (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    iv π i j * iv π j i = cmp i j * cmp (π i) (π j) := by
  by_cases h : i = j
  · subst j; simp [iv,cmp]
  have he : π i ≠ π j := π.injective.ne h
  unfold iv cmp
  split_ifs <;> first | norm_num; done | omega

def ivBlock (g : E → Sym2 V) (o : Fin n ↪ V) (π : Equiv.Perm (Fin n)) (e f : E) : ℤ :=
  ∏ i ∈ bnd g o e, ∏ j ∈ bnd g o f, iv π i j

lemma iv_diag (hg : Loop g) (ho : univ.map o = Act g S)
    (π : Equiv.Perm (Fin n)) (he : e ∈ S) :
    ivBlock g o π e e = if Inv g o π e then -1 else 1 := by
  obtain ⟨a,b,h,ha⟩ := bd hg ho he
  have hiff : Inv g o π e ↔ π b < π a := by
    constructor
    · rintro ⟨i,j,hij,hh,hg'⟩
      obtain ⟨rfl,rfl⟩ := ord_inj h hij (ha.symm.trans hg')
      exact hh
    · exact fun hx => ⟨a,b,h,hx,ha⟩
  simp [ivBlock,bd_pair ha,iv,h,h.ne,h.not_gt,hiff]

lemma bd_map (g : E → Sym2 V) (o : Fin n ↪ V) (π : Equiv.Perm (Fin n)) (e : E) :
    bnd g (π⁻¹.toEmbedding.trans o) e = (bnd g o e).map π.toEmbedding := by
  ext i
  simp only [bnd,mem_filter,mem_univ,true_and,mem_map,Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding]
  constructor
  · intro hi
    exact ⟨π⁻¹ i,hi,π.apply_symm_apply _⟩
  · rintro ⟨j,hj,rfl⟩
    simpa using hj

lemma iv_pair (g : E → Sym2 V) (o : Fin n ↪ V) (π : Equiv.Perm (Fin n)) (e f : E) :
    ivBlock g o π e f * ivBlock g o π f e =
      factor g o e f * factor g (π⁻¹.toEmbedding.trans o) e f := by
  unfold ivBlock factor
  rw [bd_map,bd_map,prod_map,prod_comm (s := bnd g o f) (t := bnd g o e)]
  simp_rw [prod_map]
  simp only [Equiv.coe_toEmbedding,← prod_mul_distrib,iv_cmp]

lemma ms_move (hg : Loop g) (ho : univ.map o = Act g S) (π : Equiv.Perm (Fin n))
    (hm : PM g S M) :
    MS g (π⁻¹.toEmbedding.trans o) M = (Equiv.Perm.sign π : ℤ) * σ g o π M * MS g o M := by
  let p := π⁻¹.toEmbedding.trans o
  have hp : univ.map p = Act g S := by
    rw [← ho]
    ext v
    simp only [p,mem_map,mem_univ,true_and,Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding]
    exact ⟨fun ⟨i,hi⟩ => ⟨π⁻¹ i,hi⟩,fun ⟨i,hi⟩ => ⟨π i,by simpa using hi⟩⟩
  have hsig : (Equiv.Perm.sign π : ℤ) = ∏ e ∈ M, ∏ f ∈ M, ivBlock g o π e f := by
    rw [sgn_prod]
    obtain ⟨hu,hd⟩ := pm_bd hm ho
    rw [← hu, prod_biUnion hd]
    apply prod_congr rfl
    intro a _
    unfold ivBlock
    rw [prod_comm (s := M) (t := bnd g o a)]
    exact prod_congr rfl fun i _ => prod_biUnion hd
  let u := fun e f => if e = f then 1 else ivBlock g o π e f
  have hx : (∏ e ∈ M, ∏ f ∈ M, u e f) =
      ∏ P ∈ M.powersetCard 2, cs g o P * cs g p P := by
    apply pair_powers
    · intro a _; simp [u]
    · intro e he f hf hne
      have d1 := (pm_bd hm ho).2 (show e ∈ (M : Set E) from he) hf hne
      have d2 := (pm_bd hm hp).2 (show e ∈ (M : Set E) from he) hf hne
      simp only [u, ite_eq_right hne, ite_eq_right hne.symm]
      rw [iv_pair,fcross hg ho (hm.1 he) (hm.1 hf) d1,fcross hg hp (hm.1 he) (hm.1 hf) d2]
  rw [prod_mul_distrib,msprod,msprod] at hx
  have hfac : (Equiv.Perm.sign π : ℤ) = σ g o π M * (MS g o M * MS g p M) := by
    rw [hsig,← hx,σ_prod,← prod_mul_distrib]
    apply prod_congr rfl
    intro e he
    rw [← iv_diag hg ho π (hm.1 he)]
    have hh : (∏ f ∈ M, ivBlock g o π e f) =
        ∏ f ∈ M, (if e = f then ivBlock g o π e f else 1) * u e f := by
      apply prod_congr rfl
      intro f _
      by_cases h : e = f <;> simp [u,h]
    rw [hh,prod_mul_distrib,prod_ite_eq,ite_eq_left he]
  rw [hfac]
  change MS g p M = _
  calc
    _ = (σ g o π M * σ g o π M) * (MS g o M * MS g o M) * MS g p M := by
      rw [square_ms,square_σ,one_mul,one_mul]
    _ = _ := by ac_rfl

lemma fs_move [Fintype E] (hg : Loop g) (ho : univ.map o = Act g S)
    (π : Equiv.Perm (Fin n)) (hf : U ∈ Facts g S k) :
    factorizationSign g (π⁻¹.toEmbedding.trans o) U =
      (Equiv.Perm.sign π : ℤ)^k * σ g o π S * factorizationSign g o U := by
  obtain ⟨hc,hu,hm,_⟩ := facts_iff.mp hf
  have he : (∏ M ∈ U, σ g o π M) = σ g o π S := by
    simp_rw [σ_prod]
    rw [← hu,prod_biUnion (facts_dis hf)]
    rfl
  unfold factorizationSign
  rw [prod_congr rfl (fun M h => ms_move hg ho π (hm M h))]
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,hc,he]

lemma pf_move [Fintype E] (hg : Loop g) (ho : univ.map o = Act g S)
    (π : Equiv.Perm (Fin n)) (k : ℕ) :
    PF g (π⁻¹.toEmbedding.trans o) S k =
      (Equiv.Perm.sign π : ℤ)^k * σ g o π S * PF g o S k := by
  unfold PF
  rw [mul_sum]
  exact sum_congr rfl fun _ h => fs_move hg ho π h

lemma order_perm {o' : Fin n ↪ V} (ho : univ.map o = Act g S)
    (ho' : univ.map o' = Act g S) :
    ∃ π : Equiv.Perm (Fin n), o' = π⁻¹.toEmbedding.trans o := by
  choose p hp using fun i => valid ho (active ho' i)
  have hi : Function.Injective p := by
    intro i j hij
    apply o'.injective
    rw [← hp i,← hp j,hij]
  let a := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi)
  refine ⟨a⁻¹, ?_⟩
  rw [inv_inv]
  exact Function.Embedding.ext fun i => (hp i).symm

lemma pf_ne [Fintype E] (hg : Loop g) {o' : Fin n ↪ V} (ho : univ.map o = Act g S)
    (ho' : univ.map o' = Act g S) (k : ℕ) :
    PF g o' S k ≠ 0 ↔ PF g o S k ≠ 0 := by
  obtain ⟨π,rfl⟩ := order_perm ho ho'
  rw [pf_move hg ho]
  exact mul_ne_zero_iff.trans (and_iff_right
    (mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (sq_ne (square_σ _ _ _ _))))

end LecCross
end

/-! ### Complete graphs and removing one perfect matching -/

noncomputable section
open Classical Finset
namespace LecCross
variable {E V : Type} {n k : ℕ} {g : E → Sym2 V} {S M : Finset E} {o : Fin n ↪ V}
  {U : Finset (Finset E)} {e f : E} {v : V}


def Complete (g : E → Sym2 V) (S : Finset E) :=
  ∀ u ∈ Act g S, ∀ v ∈ Act g S, u ≠ v → ∃ e ∈ S, g e = s(u,v)

lemma acard (ho : univ.map o = Act g S) : (Act g S).card = n := by
  rw [← ho,card_map,card_univ,Fintype.card_fin]

lemma complete (hg : Loop g) (ho : univ.map o = Act g S)
    (hr : Reg g S (n-1)) : Complete g S := by
  intro u hu v hv huv
  have h (e : E) (he : e ∈ Star g S u) : ∃ w, g e = s(u,w) :=
    Sym2.mem_iff_exists.mp (mem_filter.mp he).2
  let : Nonempty V := ⟨u⟩
  choose! w hw using h
  have hinj : Set.InjOn w (Star g S u) := by
    intro e he f hf hh
    apply simple hr (mem_filter.mp he).1 (mem_filter.mp hf).1
    rw [hw _ he,hw _ hf,hh]
  have eq : (Star g S u).image w = (Act g S).erase u := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨e,he,rfl⟩ := mem_image.mp ha
      have hn : u ≠ w e := by
        have hl := hg e
        rw [hw _ he] at hl
        exact hl
      exact mem_erase.mpr ⟨hn.symm,vertex.mpr ⟨e,(mem_filter.mp he).1,
        by rw [hw e he]; exact Sym2.mem_mk_right _ _⟩⟩
    · rw [card_image_of_injOn hinj,degree hr hu,card_erase_of_mem hu,acard ho]
  have hm : v ∈ (Star g S u).image w := eq.symm ▸ mem_erase.mpr ⟨huv.symm,hv⟩
  obtain ⟨e,he,rfl⟩ := mem_image.mp hm
  exact ⟨e,(mem_filter.mp he).1,hw e he⟩

lemma inv_eq (g : E → Sym2 V) (o : Fin n ↪ V) (π : Equiv.Perm (Fin n))
    {a b : Fin n} (h : a < b) (he : g e = s(o a,o b)) :
    Inv g o π e ↔ π b < π a := by
  constructor
  · rintro ⟨i,j,hij,hh,he'⟩
    obtain ⟨rfl,rfl⟩ := ord_inj h hij (he.symm.trans he')
    exact hh
  · exact fun h' => ⟨a,b,h,h',he⟩

lemma complete_inv (hg : Loop g) (ho : univ.map o = Act g S)
    (hr : Reg g S (n-1)) (π : Equiv.Perm (Fin n)) :
    σ g o π S = (Equiv.Perm.sign π : ℤ) := by
  rw [σ_prod,sgn_prod,← prod_product univ univ (fun z => iv π z.1 z.2)]
  let t : Finset (Fin n × Fin n) := (univ ×ˢ univ).filter (fun p => p.1 < p.2)
  have hj : (∏ z ∈ univ ×ˢ univ, iv π z.1 z.2) =
      ∏ z ∈ t, iv π z.1 z.2 := by
    symm
    apply prod_subset (filter_subset _ _)
    intro z hz hn
    have hh : ¬ z.1 < z.2 := fun h => hn (mem_filter.mpr ⟨hz,h⟩)
    simp [iv,hh]
  rw [hj]
  choose a b hab hea using fun e (he : e ∈ S) => bd hg ho he
  apply prod_bij (fun e he => (a e he,b e he))
  · exact fun e he => mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,hab e he⟩
  · intro e he f hf hh
    obtain ⟨h1,h2⟩ := Prod.mk.inj hh
    exact simple hr he hf (by rw [hea e he,hea f hf,h1,h2])
  · rintro ⟨i,j⟩ hz
    have h : i < j := (mem_filter.mp hz).2
    obtain ⟨e,he,he'⟩ := complete hg ho hr _ (active ho i) _ (active ho j) (o.injective.ne h.ne)
    exact ⟨e,he,Prod.ext_iff.mpr (ord_inj (hab e he) h ((hea e he).symm.trans he'))⟩
  · intro e he
    simp [iv,hab e he,inv_eq g o π (hab e he) (hea e he)]

lemma odd_trunc (h : Even n) (hn : 0 < n) : Odd (n-1) := by
  rw [Nat.odd_iff]
  rw [Nat.even_iff] at h
  omega

lemma complete_factor (hg : Loop g) (ho : univ.map o = Act g S)
    (hr : Reg g S (n-1)) (hn : Even n) (π : Equiv.Perm (Fin n)) :
    (Equiv.Perm.sign π : ℤ)^(n-1) * σ g o π S = 1 := by
  rw [complete_inv hg ho hr]
  by_cases hz : 0 < n
  · rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h|h
    · simp [h]
    · rw [h]
      simp [Odd.neg_one_pow (odd_trunc hn hz)]
  · have hn0 : n = 0 := by omega
    subst n
    rw [sgn_prod]
    simp

lemma complete_ord [Fintype E] (hg : Loop g) {p : Fin n ↪ V} (ho : univ.map o = Act g S)
    (hp : univ.map p = Act g S) (hr : Reg g S (n-1)) (hn : Even n) :
    PF g p S (n-1) = PF g o S (n-1) := by
  obtain ⟨π,rfl⟩ := order_perm ho hp
  rw [pf_move hg ho,complete_factor hg ho hr hn,one_mul]

lemma star_single (hm : PM g S M) (hv : v ∈ Act g S) : (Star g M v).card = 1 := by
  obtain ⟨e,he,h⟩ := hm.2.2 v hv
  apply card_eq_one.mpr
  refine ⟨e,?_⟩
  ext f
  rw [mem_singleton]
  constructor
  · intro hf
    exact pm_one hm (mem_filter.mp hf).1 he (mem_filter.mp hf).2 h
  · rintro rfl
    exact mem_filter.mpr ⟨he,h⟩

lemma residual (hr : Reg g S k) (hm : PM g S M) (hk : 2 ≤ k) :
    Reg g (S \ M) (k-1) ∧ Act g (S \ M) = Act g S := by
  have st (v : V) (hv : v ∈ Act g S) : (Star g (S \ M) v).card = k-1 := by
    have eq : Star g (S \ M) v = Star g S v \ Star g M v := by
      ext e
      simp [Star]
      tauto
    have hh : Star g M v ⊆ Star g S v := filter_subset_filter _ hm.1
    rw [eq,card_sdiff_of_subset hh,star_single hm hv,degree hr hv]
  constructor
  · intro e he
    refine ⟨card_eq_one.mpr ⟨e,?_⟩,fun v hv =>
      st v (vertex.mpr ⟨e,(mem_sdiff.mp he).1,hv⟩)⟩
    ext f
    rw [mem_singleton]
    constructor
    · intro hf
      exact simple hr (mem_sdiff.mp (mem_filter.mp hf).1).1 (mem_sdiff.mp he).1 (mem_filter.mp hf).2
    · rintro rfl
      exact mem_filter.mpr ⟨he,rfl⟩
  · ext v
    constructor
    · intro hv
      obtain ⟨e,he,hv⟩ := vertex.mp hv
      exact vertex.mpr ⟨e,(mem_sdiff.mp he).1,hv⟩
    · intro hv
      have he : (Star g (S \ M) v).Nonempty := card_pos.mp (by rw [st v hv]; omega)
      obtain ⟨e,he⟩ := he
      exact vertex.mpr ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2⟩

end LecCross
end

/-! ### Transport of decompositions along edge embeddings -/

noncomputable section
open Classical Finset
namespace LecCross
variable {E V : Type} {n k : ℕ} {g : E → Sym2 V} {S M : Finset E} {o : Fin n ↪ V}
  {U : Finset (Finset E)} {e f : E} {v : V}


variable {p : Fin n ↪ V}

def Has (g : E → Sym2 V) (S : Finset E) (o : Fin n ↪ V) (i j : Fin n) :=
  ∃ e ∈ S, g e = s(o i,o j)

def Preserves (g : E → Sym2 V) (S : Finset E) (o p : Fin n ↪ V) :=
  ∀ i j, Has g S o i j → Has g S p i j

structure Move (g : E → Sym2 V) (S : Finset E) (o p : Fin n ↪ V) (b : E ↪ E) : Prop where
  onto : S.map b = S
  ends : ∀ e ∈ S, ∀ i j, g e = s(o i,o j) ↔ g (b e) = s(p i,p j)

lemma hasMove (hg : Loop g) (ho : univ.map o = Act g S) (hr : Reg g S k)
    (h : Preserves g S o p) : ∃ b : E ↪ E, Move g S o p b := by
  have ex (e : E) : ∃ f, (e ∉ S → f = e) ∧
      (e ∈ S → f ∈ S ∧ ∀ i j, g e = s(o i,o j) ↔ g f = s(p i,p j)) := by
    by_cases he : e ∈ S
    · obtain ⟨i,j,_,hi⟩ := bd hg ho he
      obtain ⟨f,hf,hf'⟩ := h i j ⟨e,he,hi⟩
      exact ⟨f, by simp [he], fun _ => ⟨hf,by intro a b; simp [hi,hf']⟩⟩
    · exact ⟨e,fun _ => rfl,by simp [he]⟩
  choose b hb hd using ex
  have hi : Function.Injective b := by
    intro i j he
    by_cases h1 : i ∈ S
    · have h2 : j ∈ S := by
        by_contra hn
        exact hn (hb j hn ▸ he ▸ (hd i h1).1)
      obtain ⟨u,v,_,hu⟩ := bd hg ho h1
      have hj := ((hd i h1).2 u v).mp hu
      rw [he] at hj
      exact simple hr h1 h2 (hu.trans (((hd j h2).2 u v).mpr hj).symm)
    · by_cases h2 : j ∈ S
      · have hh := (hd j h2).1
        rw [← he,hb i h1] at hh
        exact (h1 hh).elim
      · exact (hb i h1).symm.trans (he.trans (hb j h2))
  let a : E ↪ E := ⟨b,hi⟩
  refine ⟨a,?_,fun i h => (hd i h).2⟩
  apply eq_of_subset_of_card_le _ (by rw [card_map])
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
  exact (hd i hi).1

variable {b : E ↪ E}
lemma Move.mem (h : Move g S o p b) (he : e ∈ S) : b e ∈ S := by
  exact h.onto ▸ mem_map.mpr ⟨e,he,rfl⟩

lemma Move.bnd (h : Move g S o p b) (hg : Loop g) (ho : univ.map o = Act g S)
    (he : e ∈ S) : LecCross.bnd g p (b e) = LecCross.bnd g o e := by
  obtain ⟨i,j,_,hx⟩ := bd hg ho he
  rw [bd_pair hx,bd_pair ((h.ends _ he _ _).mp hx)]

lemma Move.pm (h : Move g S o p b) (hg : Loop g) (ho : univ.map o = Act g S)
    (hp : univ.map p = Act g S) (hm : PM g S M) : PM g S (M.map b) := by
  have he (e : E) (he : e ∈ M) (i : Fin n) : p i ∈ g (b e) ↔ o i ∈ g e := by
    have hh := congrArg (fun t => i ∈ t) (h.bnd hg ho (hm.1 he))
    simpa [LecCross.bnd] using iff_of_eq hh
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨e,hei,rfl⟩ := mem_map.mp hx
    exact h.mem (hm.1 hei)
  · intro x hx y hy
    obtain ⟨e,he',rfl⟩ := mem_map.mp hx
    obtain ⟨f,hf',rfl⟩ := mem_map.mp hy
    rintro ⟨hne,v,hv,hv'⟩
    obtain ⟨i,rfl⟩ := valid hp (v := v) (vertex.mpr ⟨_,h.mem (hm.1 he'),hv⟩)
    exact hne (congrArg b (pm_one hm he' hf' ((he e he' i).mp hv) ((he f hf' i).mp hv')))
  · intro v hv
    obtain ⟨i,rfl⟩ := valid hp hv
    obtain ⟨e,hh,hi⟩ := hm.2.2 _ (active ho i)
    exact ⟨_,mem_map.mpr ⟨e,hh,rfl⟩,(he e hh i).mpr hi⟩

lemma Move.cross (h : Move g S o p b) (he : M ⊆ S) :
    Cross g p (M.map b) ↔ Cross g o M := by
  constructor
  · rintro ⟨i,j,l,r,h1,h2,h3,e,he',f,hf,h4,h5⟩
    obtain ⟨x,hx,rfl⟩ := mem_map.mp he'
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hf
    exact ⟨i,j,l,r,h1,h2,h3,x,hx,y,hy,(h.ends _ (he hx) _ _).mpr h4,(h.ends _ (he hy) _ _).mpr h5⟩
  · rintro ⟨i,j,l,r,h1,h2,h3,e,he',f,hf,h4,h5⟩
    exact ⟨i,j,l,r,h1,h2,h3,_,mem_map.mpr ⟨e,he',rfl⟩,_,mem_map.mpr ⟨f,hf,rfl⟩,
      (h.ends _ (he he') _ _).mp h4,(h.ends _ (he hf) _ _).mp h5⟩

lemma Move.ms (h : Move g S o p b) (he : M ⊆ S) : MS g p (M.map b) = MS g o M := by
  rw [← msprod,← msprod,powersetCard_map, prod_map]
  apply prod_congr rfl
  intro P hP
  have hs := (mem_powersetCard.mp hP).1.trans he
  change cs g p (P.map b) = cs g o P
  simp [cs,h.cross hs]

def mEmb (b : E ↪ E) : Finset E ↪ Finset E := (mapEmbedding b).toEmbedding

lemma Move.fs (h : Move g S o p b) [Fintype E] (hu : U ∈ Facts g S k) :
    factorizationSign g p (U.map (mEmb b)) = factorizationSign g o U := by
  unfold factorizationSign
  rw [prod_map]
  exact prod_congr rfl fun M hm => h.ms ((facts_iff.mp hu).2.2.1 M hm).1

lemma Move.facts (h : Move g S o p b) (hg : Loop g) (ho : univ.map o = Act g S)
    (hp : univ.map p = Act g S) [Fintype E] (k : ℕ) :
    (Facts g S k).map (mEmb (mEmb b)) = Facts g S k := by
  apply eq_of_subset_of_card_le _ (by rw [card_map])
  intro U hh
  obtain ⟨T,ht,rfl⟩ := mem_map.mp hh
  obtain ⟨hc,he,hm,hd⟩ := facts_iff.mp ht
  change T.map (mEmb b) ∈ Facts g S k
  rw [facts_iff,card_map]
  refine ⟨hc,?_,?_,?_⟩
  · ext e
    rw [mem_biUnion]
    constructor
    · rintro ⟨N,hn,hne⟩
      obtain ⟨M,hM,rfl⟩ := mem_map.mp hn
      obtain ⟨x,hx,rfl⟩ := mem_map.mp (show e ∈ M.map b from hne)
      exact h.mem ((hm M hM).1 hx)
    · intro hE
      rw [← h.onto] at hE
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hE
      rw [← he] at hx
      obtain ⟨M,hM,hx⟩ := mem_biUnion.mp hx
      exact ⟨M.map b,mem_map.mpr ⟨M,hM,rfl⟩,mem_map.mpr ⟨x,hx,rfl⟩⟩
  · intro N hN
    obtain ⟨M,hM,rfl⟩ := mem_map.mp hN
    exact h.pm hg ho hp (hm M hM)
  · intro M hM N hN hne
    obtain ⟨A,ha,rfl⟩ := mem_map.mp hM
    obtain ⟨B,hb,rfl⟩ := mem_map.mp hN
    exact (disjoint_map b).mpr (hd A ha B hb fun h' => hne (congrArg (mEmb b) h'))

lemma Move.pf (h : Move g S o p b) (hg : Loop g) (ho : univ.map o = Act g S)
    (hp : univ.map p = Act g S) [Fintype E] (k : ℕ) :
    PF g p S k = PF g o S k := by
  unfold PF
  conv_lhs => rw [← h.facts hg ho hp k,sum_map]
  exact sum_congr rfl fun _ ht => h.fs ht

def weight [Fintype E] (g : E → Sym2 V) (o : Fin n ↪ V) (S : Finset E) (k : ℕ)
    (I : Finset E) : ℤ := ∑ U ∈ Facts g S k, if I ∈ U then factorizationSign g o U else 0

lemma Move.weight (h : Move g S o p b) (hg : Loop g) (ho : univ.map o = Act g S)
    (hp : univ.map p = Act g S) [Fintype E] (k : ℕ) (I : Finset E) :
    LecCross.weight g p S k (I.map b) = LecCross.weight g o S k I := by
  unfold LecCross.weight
  conv_lhs => rw [← h.facts hg ho hp k,sum_map]
  apply sum_congr rfl
  intro T ht
  change (if mEmb b I ∈ T.map (mEmb b) then factorizationSign g p (T.map (mEmb b)) else 0) = _
  simp only [mem_map',h.fs ht]

end LecCross
end

/-! ### Swapping two non-adjacent twins -/

noncomputable section
open Classical Finset
namespace LecCross
variable {E V : Type} {n k : ℕ} {g : E → Sym2 V} {S M : Finset E} {o : Fin n ↪ V}
  {U : Finset (Finset E)} {e f : E} {v : V}


lemma prem_map (ho : univ.map o = Act g S) (π : Equiv.Perm (Fin n)) :
    univ.map (π⁻¹.toEmbedding.trans o) = Act g S := by
  rw [← ho]
  ext x
  simp only [mem_map,mem_univ,true_and,Function.Embedding.trans_apply,Equiv.coe_toEmbedding]
  exact ⟨fun ⟨i,hi⟩ => ⟨π⁻¹ i,hi⟩,fun ⟨i,hi⟩ => ⟨π i,by simpa using hi⟩⟩

lemma has_comm {i j : Fin n} (h : Has g S o i j) : Has g S o j i := by
  obtain ⟨e,he,he'⟩ := h
  exact ⟨e,he,he'.trans Sym2.eq_swap⟩

lemma twin_pres {i j : Fin n} (hh : ∀ l, Has g S o i l ↔ Has g S o j l) :
    Preserves g S o ((Equiv.swap i j)⁻¹.toEmbedding.trans o) := by
  have hs (a c : Fin n) (h : Has g S o a c) : Has g S o (Equiv.swap i j a) c := by
    by_cases ha : a = i
    · subst a; rw [Equiv.swap_apply_left]; exact (hh c).mp h
    by_cases hb : a = j
    · subst a; rw [Equiv.swap_apply_right]; exact (hh c).mpr h
    rw [Equiv.swap_apply_of_ne_of_ne ha hb]
    exact h
  intro a c h
  have h' := has_comm (hs c _ (has_comm (hs a c h)))
  simpa [Has] using h'

lemma twin_inv (hg : Loop g) (ho : univ.map o = Act g S) (hr : Reg g S k)
    {i j : Fin n} (hn : ¬ Has g S o i j) {b : E ↪ E}
    (hb : Move g S o ((Equiv.swap i j)⁻¹.toEmbedding.trans o) b) :
    σ g o (Equiv.swap i j) S = 1 := by
  let π := Equiv.swap i j
  have ends (e : E) (he : e ∈ S) (a c : Fin n) (h : g e = s(o a,o c)) :
      g (b e) = s(o (π a),o (π c)) := by
    simpa [π] using (hb.ends e he a c).mp h
  have inv (a : Fin n) : π (π a) = a := by simp [π]
  have hbb (e : E) (he : e ∈ S) : b (b e) = e := by
    obtain ⟨a,c,_,he'⟩ := bd hg ho he
    apply simple hr (hb.mem (hb.mem he)) he
    rw [ends _ (hb.mem he) _ _ (ends _ he a c he'),inv,inv,he']
  have step (e : E) (he : e ∈ S) (hi : Inv g o π e) : Inv g o π (b e) := by
    obtain ⟨a,c,hac,hπ,h⟩ := hi
    refine ⟨π c,π a,hπ,by rw [inv,inv]; exact hac,?_⟩
    exact (ends _ he a c h).trans Sym2.eq_swap
  rw [σ_prod]
  apply prod_involution (fun e _ => b e)
  · intro e he
    have hiff : Inv g o π e ↔ Inv g o π (b e) :=
      ⟨step e he,fun h => by simpa only [hbb _ he] using step _ (hb.mem he) h⟩
    change (if Inv g o π e then (-1:ℤ) else 1) * (if Inv g o π (b e) then -1 else 1) = 1
    by_cases h : Inv g o π e
    · simp [h,hiff.mp h]
    · simp [h,mt hiff.mpr h]
  · intro e he hu hfix
    have hx : Inv g o π e := by
      by_contra hh
      exact hu (ite_eq_right hh)
    obtain ⟨a,c,hac,hπ,h⟩ := hx
    have h' := ends _ he a c h
    change b e = e at hfix
    rw [hfix,h] at h'
    obtain ⟨ha,hc⟩ := ord_inj hac hπ (h'.trans Sym2.eq_swap)
    have hv : a ≠ c := hac.ne
    have hca : π a = c := hc.symm
    unfold π at hca
    rw [Equiv.swap_apply_def] at hca
    split at hca
    · rename_i hh
      exact hn ⟨e,he,by rw [h,hh,← hca]⟩
    · split at hca
      · rename_i hh
        exact hn ⟨e,he,by rw [h,hh,← hca]; exact Sym2.eq_swap⟩
      · exact hv hca
  · exact fun e he => hb.mem he
  · exact hbb

lemma twins [Fintype E] (hg : Loop g) (ho : univ.map o = Act g S) (hr : Reg g S k)
    (hk : Odd k)
    (ht : ∃ u v : V, u ∈ Act g S ∧ v ∈ Act g S ∧ u ≠ v ∧
          (∀ e ∈ S, g e ≠ s(u,v)) ∧
          ∀ w ∈ Act g S, ((∃ e ∈ S, g e = s(u,w)) ↔ (∃ e ∈ S, g e = s(v,w)))) :
    PF g o S k = 0 := by
  obtain ⟨u,v,hu,hv,hn,he,ht⟩ := ht
  obtain ⟨i,rfl⟩ := valid ho hu
  obtain ⟨j,rfl⟩ := valid ho hv
  have hne : i ≠ j := fun h => hn (congrArg o h)
  have hna : ¬ Has g S o i j := fun ⟨e,he',hf⟩ => he e he' hf
  obtain ⟨b,hb⟩ := hasMove hg ho hr (twin_pres (i:=i) (j:=j) fun l => ht _ (active ho l))
  have h := hb.pf hg ho (prem_map ho _) k
  rw [pf_move hg ho, twin_inv hg ho hr hna hb, Equiv.Perm.sign_swap hne] at h
  simp [Odd.neg_one_pow hk] at h
  omega

end LecCross
end

/-! ### Transitivity on perfect matchings of the complete graph -/

noncomputable section
open Classical Finset
namespace LecCross
variable {E V : Type} {n k : ℕ} {g : E → Sym2 V} {S M : Finset E} {o : Fin n ↪ V}
  {U : Finset (Finset E)} {e f : E} {v : V}


lemma pm_index (hg : Loop g) (ho : univ.map o = Act g S) (hm : PM g S M) :
    ∃ t : (↥M × Fin 2) ≃ Fin n, ∀ e : ↥M, g e = s(o (t (e,0)),o (t (e,1))) := by
  choose a c h hh using fun e : ↥M => bd hg ho (hm.1 e.property)
  let f := fun z : ↥M × Fin 2 => if z.2 = 0 then a z.1 else c z.1
  have hf (e : ↥M) (i : Fin 2) : o (f (e,i)) ∈ g e := by
    rw [hh e,Sym2.mem_iff]
    simp only [f]
    split <;> simp
  have hi : Function.Injective f := by
    rintro ⟨e,i⟩ ⟨w,j⟩ he
    have hew : e = w := Subtype.ext (pm_one hm e.property w.property (hf e i) (he.symm ▸ hf w j))
    subst w
    have hl := h e
    simp only [f] at he
    have : i = j := by split_ifs at he <;> omega
    rw [this]
  have hs : Function.Surjective f := by
    intro i
    obtain ⟨e,he,hi⟩ := hm.2.2 _ (active ho i)
    let w : ↥M := ⟨e,he⟩
    change o i ∈ g w at hi
    rw [hh w, Sym2.mem_iff] at hi
    rcases hi with h1|h2
    · exact ⟨(w,0),by simp [f,o.injective h1]⟩
    · exact ⟨(w,1),by simp [f,o.injective h2]⟩
  refine ⟨Equiv.ofBijective f ⟨hi,hs⟩, fun e => ?_⟩
  change g e = s(o (f (e,0)),o (f (e,1)))
  simpa [f] using hh e

lemma pm_card (hg : Loop g) (ho : univ.map o = Act g S) (hm : PM g S M) :
    M.card * 2 = n := by
  obtain ⟨a,_⟩ := pm_index hg ho hm
  simpa using Fintype.card_congr a

lemma perm_cover (ho : univ.map o = Act g S) (π : Equiv.Perm (Fin n)) :
    univ.map (π.toEmbedding.trans o) = Act g S := by
  rw [← ho]
  ext x
  simp only [mem_map,mem_univ,true_and,Function.Embedding.trans_apply,Equiv.coe_toEmbedding]
  exact ⟨fun ⟨i,hi⟩ => ⟨π i,hi⟩,fun ⟨i,hi⟩ => ⟨π.symm i,by simpa using hi⟩⟩

lemma weight_eq [Fintype E] (hg : Loop g) (ho : univ.map o = Act g S)
    (hr : Reg g S (n-1)) (hn : Even n) {I : Finset E} (hm : PM g S M) (hi : PM g S I) :
    weight g o S (n-1) M = weight g o S (n-1) I := by
  obtain ⟨a,ha⟩ := pm_index hg ho hm
  obtain ⟨c,hc⟩ := pm_index hg ho hi
  have hc1 := pm_card hg ho hm
  have hc2 := pm_card hg ho hi
  have heq : M.card = I.card := by omega
  let d := equivOfCardEq heq
  let π : Equiv.Perm (Fin n) := a.symm.trans ((Equiv.prodCongr d (Equiv.refl (Fin 2))).trans c)
  let p := π.toEmbedding.trans o
  have hp : univ.map p = Act g S := perm_cover ho π
  have pres : Preserves g S o p := by
    intro i j hij
    obtain ⟨e,_,he⟩ := hij
    have hne : p i ≠ p j := by
      apply p.injective.ne
      intro hij
      subst j
      have hl := hg e
      rw [he] at hl
      exact hl rfl
    exact complete hg ho hr _ (active hp i) _ (active hp j) hne
  obtain ⟨b,hb⟩ := hasMove hg ho hr pres
  have he : M.map b = I := by
    apply eq_of_subset_of_card_le _ (by rw [card_map,heq])
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_map.mp he
    let u : ↥M := ⟨x,hx⟩
    have he1 := (hb.ends x (hm.1 hx) _ _).mp (ha u)
    have he2 : g (b x) = g (d u) := by
      rw [he1,hc (d u)]
      simp [p,π]
    exact (simple hr (hb.mem (hm.1 hx)) (hi.1 (d u).property) he2).symm ▸ (d u).property
  rw [← hb.weight hg ho hp,he]
  unfold weight
  apply sum_congr rfl
  intro T ht
  have hsign := fs_move hg ho π⁻¹ ht
  rw [complete_factor hg ho hr hn,one_mul,inv_inv] at hsign
  change factorizationSign g p T = factorizationSign g o T at hsign
  rw [hsign]

end LecCross
end

/-! ### Splitting a decomposition at a fixed edge -/

noncomputable section
open Classical Finset
namespace LecCross
variable {E V : Type} {n k : ℕ} {g : E → Sym2 V} {S M : Finset E} {o : Fin n ↪ V}
  {U : Finset (Finset E)} {e f : E} {v : V}


variable [Fintype E] {I : Finset E}

lemma erase_fact (hr : Reg g S k) (hi : PM g S I) (hk : 2 ≤ k)
    (hu : U ∈ Facts g S k) (hui : I ∈ U) : U.erase I ∈ Facts g (S \ I) (k-1) := by
  have ha := (residual hr hi hk).2
  obtain ⟨hc,he,hm,hd⟩ := facts_iff.mp hu
  have ht (M : Finset E) (h : M ∈ U.erase I) : M ⊆ S \ I := by
    obtain ⟨hne,hM⟩ := mem_erase.mp h
    exact fun e em => mem_sdiff.mpr ⟨(hm M hM).1 em,disjoint_left.mp (hd M hM I hui hne) em⟩
  refine facts_iff.mpr ⟨by rw [card_erase_of_mem hui,hc],?_,?_,?_⟩
  · ext e
    constructor
    · intro h
      obtain ⟨M,hM,hem⟩ := mem_biUnion.mp h
      exact ht M hM hem
    · intro h
      obtain ⟨hs,hn⟩ := mem_sdiff.mp h
      rw [← he] at hs
      obtain ⟨M,hM,hem⟩ := mem_biUnion.mp hs
      have hne : M ≠ I := by rintro rfl; exact hn hem
      exact mem_biUnion.mpr ⟨M,mem_erase.mpr ⟨hne,hM⟩,hem⟩
  · intro M hM
    have h := hm M (mem_erase.mp hM).2
    exact ⟨ht M hM,h.2.1,by rw [ha]; exact h.2.2⟩
  · exact fun x hx y hy => hd _ (mem_erase.mp hx).2 _ (mem_erase.mp hy).2

lemma new_fact (hi : I.Nonempty) (hu : U ∈ Facts g (S \ I) (k-1)) : I ∉ U := by
  intro h
  obtain ⟨x,hx⟩ := hi
  exact (mem_sdiff.mp (((facts_iff.mp hu).2.2.1 I h).1 hx)).2 hx

lemma insert_fact (hr : Reg g S k) (hi : PM g S I) (hk : 2 ≤ k)
    (hne : I.Nonempty) (hu : U ∈ Facts g (S \ I) (k-1)) :
    insert I U ∈ Facts g S k := by
  have hnew := new_fact hne hu
  have ha := (residual hr hi hk).2
  obtain ⟨hc,he,hm,hd⟩ := facts_iff.mp hu
  have dis (M : Finset E) (hM : M ∈ U) : Disjoint M I :=
    disjoint_left.mpr fun _ hx => (mem_sdiff.mp ((hm M hM).1 hx)).2
  refine facts_iff.mpr ⟨by rw [card_insert_of_notMem hnew,hc]; omega,?_,?_,?_⟩
  · rw [biUnion_insert,he,id_eq,union_sdiff_of_subset hi.1]
  · intro M hM
    rcases mem_insert.mp hM with rfl|hM
    · exact hi
    have h := hm M hM
    exact ⟨h.1.trans sdiff_subset,h.2.1,by rw [← ha]; exact h.2.2⟩
  · intro M hM N hN hmn
    rcases mem_insert.mp hM with hh|hh <;> rcases mem_insert.mp hN with ht|ht
    · exact (hmn (hh.trans ht.symm)).elim
    · rw [hh]; exact (dis _ ht).symm
    · rw [ht]; exact dis _ hh
    · exact hd M hh N ht hmn

lemma del_weight (hr : Reg g S k) (hi : PM g S I) (hk : 2 ≤ k) (hne : I.Nonempty)
    (o : Fin n ↪ V) :
    weight g o S k I = MS g o I * PF g o (S \ I) (k-1) := by
  unfold weight PF
  rw [← sum_filter,mul_sum]
  refine sum_bij' (fun U _ => U.erase I) (fun U _ => insert I U) ?_ ?_ ?_ ?_ ?_
  · intro U h
    exact erase_fact hr hi hk (mem_filter.mp h).1 (mem_filter.mp h).2
  · intro U h
    exact mem_filter.mpr ⟨insert_fact hr hi hk hne h,mem_insert_self _ _⟩
  · intro U h
    exact insert_erase (mem_filter.mp h).2
  · intro U h
    exact erase_insert (new_fact hne h)
  · intro U h
    exact (mul_prod_erase U (fun M => MS g o M) (mem_filter.mp h).2).symm

def onSet (g : E → Sym2 V) (S : Finset E) (W : Finset V) : Finset (Finset E) :=
  univ.filter fun M => M ⊆ S ∧ (∀ e ∈ M, ∀ f ∈ M, ¬ Adj g e f) ∧ Act g M = W

lemma onSet_iff {W : Finset V} : M ∈ onSet g S W ↔
    M ⊆ S ∧ (∀ e ∈ M, ∀ f ∈ M, ¬ Adj g e f) ∧ Act g M = W := by
  simp only [onSet,mem_filter,mem_univ,true_and]

lemma matchAct : M ∈ onSet g S (Act g S) ↔ PM g S M := by
  rw [onSet_iff]
  constructor
  · rintro ⟨h1,h2,h3⟩
    exact ⟨h1,h2,fun _ hv => vertex.mp (h3.symm ▸ hv)⟩
  · rintro ⟨h1,h2,h3⟩
    refine ⟨h1,h2,?_⟩
    ext v
    constructor
    · intro hv
      obtain ⟨e,he,hv⟩ := vertex.mp hv
      exact vertex.mpr ⟨e,h1 he,hv⟩
    · exact fun hv => vertex.mpr (h3 v hv)

lemma count_by_edge (he : e ∈ S) (o : Fin n ↪ V) (k : ℕ) :
    PF g o S k =
      ∑ M ∈ (onSet g S (Act g S)).filter (e ∈ ·), weight g o S k M := by
  unfold PF weight
  rw [sum_comm (s := (onSet g S (Act g S)).filter (e ∈ ·))]
  apply sum_congr rfl
  intro U hU
  obtain ⟨_,hu,hm,hd⟩ := facts_iff.mp hU
  have hes := he
  rw [← hu] at hes
  obtain ⟨M,hM,hem⟩ := mem_biUnion.mp hes
  have hme : M ∈ (onSet g S (Act g S)).filter (e ∈ ·) :=
    mem_filter.mpr ⟨matchAct.mpr (hm M hM),hem⟩
  rw [sum_eq_single_of_mem M hme]
  · simp [hM]
  · intro N hN hn
    have : N ∉ U := fun hh =>
      disjoint_left.mp (hd N hh M hM hn) (mem_filter.mp hN).2 hem
    simp [this]

end LecCross
end

/-! ### Counting matchings on a subset of the vertices -/

noncomputable section
open Classical Finset
namespace LecCross
variable {E V : Type} {n k : ℕ} {g : E → Sym2 V} {S M : Finset E} {o : Fin n ↪ V}
  {U : Finset (Finset E)} {e f : E} {v : V}


variable [Fintype E] {W : Finset V} {x y : V}

omit [Fintype E] in
lemma trim_mem (h : g e = s(x,y)) (z : V) :
    z ∈ (W.erase x).erase y ↔ z ∈ W ∧ z ∉ g e := by
  simp only [h,mem_erase,Sym2.mem_iff]
  tauto

lemma trim (h : g e = s(x,y)) (hm : M ∈ onSet g S W) (he : e ∈ M) :
    M.erase e ∈ onSet g S ((W.erase x).erase y) := by
  obtain ⟨hs,hd,ha⟩ := onSet_iff.mp hm
  refine onSet_iff.mpr ⟨(erase_subset _ _).trans hs,
    fun _ hf _ ht => hd _ (mem_erase.mp hf).2 _ (mem_erase.mp ht).2,?_⟩
  ext z
  rw [trim_mem h,← ha,vertex,vertex]
  constructor
  · rintro ⟨f,hf,hz⟩
    obtain ⟨hn,hm⟩ := mem_erase.mp hf
    exact ⟨⟨f,hm,hz⟩,fun hz' => hd _ hm _ he ⟨hn,z,hz,hz'⟩⟩
  · rintro ⟨⟨f,hf,hz⟩,hn⟩
    have : f ≠ e := by rintro rfl; exact hn hz
    exact ⟨f,mem_erase.mpr ⟨this,hf⟩,hz⟩

lemma trimmed (h : g e = s(x,y))
    (hm : M ∈ onSet g S ((W.erase x).erase y)) (hf : f ∈ M) :
    ∀ z ∈ g f, z ∉ g e := by
  intro z hz
  have ha := (onSet_iff.mp hm).2.2
  exact ((trim_mem (W:=W) h z).mp (ha ▸ vertex.mpr ⟨f,hf,hz⟩)).2

lemma extend (h : g e = s(x,y)) (he : e ∈ S) (hx : x ∈ W) (hy : y ∈ W)
    (hm : M ∈ onSet g S ((W.erase x).erase y)) :
    insert e M ∈ onSet g S W := by
  obtain ⟨hs,hd,ha⟩ := onSet_iff.mp hm
  refine onSet_iff.mpr ⟨insert_subset he hs,?_,?_⟩
  · intro f hf a ha' hn
    obtain ⟨hne,z,hf',ha''⟩ := hn
    rcases mem_insert.mp hf with h1|h1 <;> rcases mem_insert.mp ha' with h2|h2
    · exact hne (h1.trans h2.symm)
    · exact trimmed h hm h2 z ha'' (h1 ▸ hf')
    · exact trimmed h hm h1 z hf' (h2 ▸ ha'')
    · exact hd f h1 a h2 ⟨hne,z,hf',ha''⟩
  · ext z
    rw [vertex]
    constructor
    · rintro ⟨a,ha',hz⟩
      rcases mem_insert.mp ha' with rfl|hm'
      · rw [h,Sym2.mem_iff] at hz
        rcases hz with rfl|rfl <;> assumption
      · exact ((trim_mem (W:=W) h z).mp (ha ▸ vertex.mpr ⟨a,hm',hz⟩)).1
    · intro hz
      by_cases hb : z ∈ g e
      · exact ⟨e,mem_insert_self _ _,hb⟩
      have : z ∈ Act g M := by rw [ha,trim_mem h]; exact ⟨hz,hb⟩
      obtain ⟨a,ha',hz'⟩ := vertex.mp this
      exact ⟨a,mem_insert_of_mem ha',hz'⟩

lemma trim_count (h : g e = s(x,y)) (he : e ∈ S) (hx : x ∈ W) (hy : y ∈ W) :
    ((onSet g S W).filter (e ∈ ·)).card = (onSet g S ((W.erase x).erase y)).card := by
  refine card_bij' (fun M _ => M.erase e) (fun M _ => insert e M) ?_ ?_ ?_ ?_
  · exact fun _ hm => trim h (mem_filter.mp hm).1 (mem_filter.mp hm).2
  · exact fun _ hm => mem_filter.mpr ⟨extend h he hx hy hm,mem_insert_self _ _⟩
  · exact fun _ hm => insert_erase (mem_filter.mp hm).2
  · intro M hm
    apply erase_insert
    intro he'
    have hx' : x ∈ g e := by rw [h]; exact Sym2.mem_mk_left _ _
    exact trimmed h hm he' _ hx' hx'

lemma onSet_count (hg : Loop g) (hr : Reg g S k) (hc : Complete g S)
    (hw : W ⊆ Act g S) (r : ℕ) (hcw : W.card = 2*r) :
    (onSet g S W).card = ∏ j ∈ range r, (2*j+1) := by
  induction r generalizing W with
  | zero =>
    have hn : W = ∅ := card_eq_zero.mp (by omega)
    subst W
    have hh : onSet g S ∅ = {∅} := by
      ext M
      rw [mem_singleton,onSet_iff]
      constructor
      · rintro ⟨_,_,h⟩
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨x,y,_,heq⟩ := sympair (hg e)
        have : x ∈ Act g M := vertex.mpr ⟨e,he,by rw [heq]; exact Sym2.mem_mk_left _ _⟩
        simp [h] at this
      · rintro rfl
        simp [Act]
    simp [hh]
  | succ r ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < W.card by omega)
    obtain ⟨e,_,_⟩ := vertex.mp (hw hx)
    let : Nonempty E := ⟨e⟩
    have hall (y : V) (hy : y ∈ W.erase x) : ∃ a ∈ S, g a = s(x,y) :=
      hc _ (hw hx) _ (hw (mem_erase.mp hy).2) (mem_erase.mp hy).1.symm
    choose! d hd hxy using hall
    have hsum (M : Finset E) (hm : M ∈ onSet g S W) :
        (∑ y ∈ W.erase x, if d y ∈ M then (1:ℕ) else 0) = 1 := by
      obtain ⟨hs,hdis,ha⟩ := onSet_iff.mp hm
      obtain ⟨a,ham,hax⟩ := vertex.mp (show x ∈ Act g M by rw [ha]; exact hx)
      obtain ⟨y,hey⟩ := Sym2.mem_iff_exists.mp hax
      have hn : x ≠ y := by have hl := hg a; rw [hey] at hl; exact hl
      have hy : y ∈ W.erase x := mem_erase.mpr ⟨hn.symm,by
        rw [← ha]; exact vertex.mpr ⟨a,ham,by rw [hey]; exact Sym2.mem_mk_right _ _⟩⟩
      have hde : d y = a := simple hr (hd y hy) (hs ham) ((hxy y hy).trans hey.symm)
      rw [sum_eq_single_of_mem y hy,ite_eq_left (show d y ∈ M by rw [hde]; exact ham)]
      intro z hz hzy
      apply ite_eq_right
      intro hzm
      have heq : d z = a := by
        by_contra h
        exact hdis _ hzm _ ham ⟨h,x,by rw [hxy z hz]; exact Sym2.mem_mk_left _ _,hax⟩
      have hz' : z ∈ g a := by rw [← heq,hxy z hz]; exact Sym2.mem_mk_right _ _
      rw [hey,Sym2.mem_iff] at hz'
      exact hz'.elim (mem_erase.mp hz).1 hzy
    calc
      _ = ∑ M ∈ onSet g S W, ∑ y ∈ W.erase x, if d y ∈ M then (1:ℕ) else 0 := by
        rw [sum_congr rfl hsum]; simp
      _ = ∑ _y ∈ W.erase x, ∏ j ∈ range r, (2*j+1) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro y hy
        rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
        rw [trim_count (hxy y hy) (hd y hy) hx (mem_erase.mp hy).2]
        exact ih ((erase_subset _ _).trans ((erase_subset _ _).trans hw)) (by
          rw [card_erase_of_mem hy,card_erase_of_mem hx]; omega)
      _ = _ := by
        rw [sum_const,smul_eq_mul,card_erase_of_mem hx,prod_range_succ]
        have ht : W.card - 1 = 2*r+1 := by omega
        rw [ht,mul_comm]

lemma complete_rec {I : Finset E} (hg : Loop g) (ho : univ.map o = Act g S)
    (h4 : 4 ≤ n) (hn : Even n) (hr : Reg g S (n-1)) (hi : PM g S I) :
    PF g o S (n-1) = MS g o I * ((∏ j ∈ range (n/2-1), (2*j+1) : ℕ) : ℤ) *
      PF g o (S \ I) (n-2) := by
  have hc := pm_card hg ho hi
  have hne : I.Nonempty := card_pos.mp (by omega)
  obtain ⟨e,he⟩ := hne
  obtain ⟨x,y,hxy,heq⟩ := sympair (hg e)
  have hx : x ∈ Act g S := vertex.mpr ⟨e,hi.1 he,by rw [heq]; exact Sym2.mem_mk_left _ _⟩
  have hy : y ∈ Act g S := vertex.mpr ⟨e,hi.1 he,by rw [heq]; exact Sym2.mem_mk_right _ _⟩
  rw [count_by_edge (hi.1 he)]
  have hw (M : Finset E) (hm : M ∈ (onSet g S (Act g S)).filter (e ∈ ·)) :
      weight g o S (n-1) M = weight g o S (n-1) I :=
    weight_eq hg ho hr hn (matchAct.mp (mem_filter.mp hm).1) hi
  rw [sum_congr rfl hw,sum_const,nsmul_eq_mul,trim_count heq (hi.1 he) hx hy]
  have hcc : (((Act g S).erase x).erase y).card = 2*(n/2-1) := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm,hy⟩),card_erase_of_mem hx,acard ho]
    omega
  rw [onSet_count hg hr (complete hg ho hr) ((erase_subset _ _).trans (erase_subset _ _))
    _ hcc,del_weight hr hi (by omega) ⟨e,he⟩,show n-1-1=n-2 by omega]
  ring

end LecCross
end

/-! ### From proper colourings to unordered decompositions -/

noncomputable section
open Classical Finset
namespace LecCross
variable {E V : Type} {n k : ℕ} {g : E → Sym2 V} {S M : Finset E} {o : Fin n ↪ V}
  {U : Finset (Finset E)} {e f : E} {v : V}


def fan (g : E → Sym2 V) (S : Finset E) (v : V) : Finset ↥S :=
  univ.filter fun e => v ∈ g e.val

def Good (g : E → Sym2 V) {S : Finset E} (c : ↥S → Fin k) :=
  ∀ v, Set.InjOn c (fan g S v)

def cls {S : Finset E} (c : ↥S → Fin k) (a : Fin k) : Finset E :=
  (univ.filter (fun e => c e = a)).map (Function.Embedding.subtype (· ∈ S))

def grouping {S : Finset E} (c : ↥S → Fin k) := univ.image (cls c)

def goodSet (g : E → Sym2 V) (S : Finset E) (k : ℕ) :=
  univ.filter fun c : ↥S → Fin k => Good g c

variable {c : ↥S → Fin k} {a b : Fin k}

lemma mem_fan {i : ↥S} : i ∈ fan g S v ↔ v ∈ g i := by simp [fan]

lemma mem_good : c ∈ goodSet g S k ↔ Good g c := by simp [goodSet]

lemma fan_card (hr : Reg g S k) (hv : v ∈ Act g S) : (fan g S v).card = k := by
  rw [← degree hr hv]
  refine card_bij (fun e _ => e.val) ?_ ?_ ?_
  · exact fun e he => mem_filter.mpr ⟨e.property,mem_fan.mp he⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro e he
    obtain ⟨hs,hv⟩ := mem_filter.mp he
    exact ⟨⟨e,hs⟩,mem_fan.mpr hv,rfl⟩

lemma fan_surj (hr : Reg g S k) (hc : Good g c) (hv : v ∈ Act g S) (a : Fin k) :
    ∃ e ∈ fan g S v, c e = a :=
  surjOn_of_injOn_of_card_le (t:=univ) c (fun _ _ => mem_univ _) (hc v)
    (by rw [card_univ,Fintype.card_fin,fan_card hr hv]) (mem_univ a)

lemma cls_sub : cls c a ⊆ S := by
  intro e he
  obtain ⟨f,_,rfl⟩ := mem_map.mp he
  exact f.property

lemma mem_cls (i : ↥S) : i.val ∈ cls c a ↔ c i = a := by
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := mem_map.mp h
    have : j = i := Subtype.ext he
    exact this ▸ (mem_filter.mp hj).2
  · intro h
    exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

lemma cls_pm (hr : Reg g S k) (hc : Good g c) (a : Fin k) : PM g S (cls c a) := by
  refine ⟨cls_sub,?_,?_⟩
  · rintro e he f hf ⟨hne,v,hve,hvf⟩
    let i : ↥S := ⟨e,cls_sub he⟩
    let j : ↥S := ⟨f,cls_sub hf⟩
    have hi := (mem_cls (c:=c) (a:=a) i).mp he
    have hj := (mem_cls (c:=c) (a:=a) j).mp hf
    exact hne (congrArg Subtype.val (hc v (mem_fan.mpr hve) (mem_fan.mpr hvf)
      (hi.trans hj.symm)))
  · intro v hv
    obtain ⟨i,hi,h⟩ := fan_surj hr hc hv a
    exact ⟨i.val,(mem_cls i).mpr h,mem_fan.mp hi⟩

lemma cls_inj (hr : Reg g S k) (hc : Good g c) (hn : (Act g S).Nonempty) :
    Function.Injective (cls c) := by
  intro a b hab
  obtain ⟨v,hv⟩ := hn
  obtain ⟨i,_,hi⟩ := fan_surj hr hc hv a
  have h := (mem_cls i).mpr hi
  rw [hab,mem_cls] at h
  exact hi.symm.trans h

lemma groups [Fintype E] (hr : Reg g S k) (hc : Good g c) (hn : (Act g S).Nonempty) :
    grouping c ∈ Facts g S k := by
  refine facts_iff.mpr ⟨?_,?_,?_,?_⟩
  · rw [grouping,card_image_of_injective _ (cls_inj hr hc hn),card_univ,Fintype.card_fin]
  · ext e
    constructor
    · intro h
      obtain ⟨M,hm,he⟩ := mem_biUnion.mp h
      obtain ⟨a,_,rfl⟩ := mem_image.mp hm
      exact cls_sub he
    · intro he
      let i : ↥S := ⟨e,he⟩
      exact mem_biUnion.mpr ⟨cls c (c i),mem_image_of_mem _ (mem_univ _),(mem_cls i).mpr rfl⟩
  · intro M hm
    obtain ⟨a,_,rfl⟩ := mem_image.mp hm
    exact cls_pm hr hc a
  · intro M hm N hn hne
    obtain ⟨a,_,rfl⟩ := mem_image.mp hm
    obtain ⟨b,_,rfl⟩ := mem_image.mp hn
    apply disjoint_left.mpr
    intro e he hf
    let i : ↥S := ⟨e,cls_sub he⟩
    exact hne (congrArg (cls c) (((mem_cls i).mp he).symm.trans ((mem_cls i).mp hf)))

lemma fiber_size [Fintype E] (hr : Reg g S k) (hn : (Act g S).Nonempty)
    (hu : U ∈ Facts g S k) :
    ((goodSet g S k).filter (fun c => grouping c = U)).card = k.factorial := by
  obtain ⟨hcard,hunion,hpm,hdis⟩ := facts_iff.mp hu
  have hcover (i : ↥S) : ∃ M : ↥U, i.val ∈ M.val := by
    have h : i.val ∈ U.biUnion id := by rw [hunion]; exact i.property
    obtain ⟨M,hM,he⟩ := mem_biUnion.mp h
    exact ⟨⟨M,hM⟩,he⟩
  choose u hu' using hcover
  have uniq (i : ↥S) (M : ↥U) (h : i.val ∈ M.val) : u i = M := by
    apply Subtype.ext
    by_contra hne
    exact disjoint_left.mp (hdis _ (u i).property _ M.property hne) (hu' i) h
  let paint := fun (p : Fin k ≃ ↥U) (i : ↥S) => p.symm (u i)
  have hcls (p : Fin k ≃ ↥U) (a : Fin k) : cls (paint p) a = (p a).val := by
    ext e
    constructor
    · intro he
      let i : ↥S := ⟨e,cls_sub he⟩
      have hh : p.symm (u i) = a := (mem_cls i).mp he
      rw [← hh,p.apply_symm_apply]; exact hu' i
    · intro he
      let i : ↥S := ⟨e,(hpm _ (p a).property).1 he⟩
      apply (mem_cls i).mpr
      change p.symm (u i) = a
      rw [uniq i (p a) he,p.symm_apply_apply]
  let q : Fin k ≃ ↥U := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hcard])).symm
  have hsize : (univ : Finset (Fin k ≃ ↥U)).card = k.factorial := by
    rw [card_univ,Fintype.card_equiv q,Fintype.card_fin]
  rw [← hsize]
  symm
  refine card_bij (fun p _ => paint p) ?_ ?_ ?_
  · intro p _
    refine mem_filter.mpr ⟨mem_good.mpr ?_,?_⟩
    · intro v i hi j hj h
      have hh := p.symm.injective h
      have hj' := hu' j
      rw [← hh] at hj'
      exact Subtype.ext (pm_one (hpm _ (u i).property) (hu' i) hj' (mem_fan.mp hi) (mem_fan.mp hj))
    · ext M
      constructor
      · intro hm
        obtain ⟨a,_,rfl⟩ := mem_image.mp hm
        rw [hcls]; exact (p a).property
      · intro hm
        exact mem_image.mpr ⟨p.symm ⟨M,hm⟩,mem_univ _,by rw [hcls,p.apply_symm_apply]⟩
  · intro p _ t _ h
    apply Equiv.ext
    intro a
    apply Subtype.ext
    rw [← hcls,← hcls,h]
  · intro c hc
    obtain ⟨hg,hf⟩ := mem_filter.mp hc
    let f : Fin k → ↥U := fun a => ⟨cls c a,by rw [← hf]; exact mem_image_of_mem _ (mem_univ _)⟩
    have hb : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨fun _ _ h => cls_inj hr (mem_good.mp hg) hn (congrArg Subtype.val h),
        Fintype.card_congr q⟩
    let p := Equiv.ofBijective f hb
    refine ⟨p,mem_univ _,?_⟩
    funext i
    change p.symm (u i) = c i
    rw [uniq i (p (c i)) ((mem_cls (c:=c) i).mpr rfl),p.symm_apply_apply]

lemma grouped_sum [Fintype E] (hr : Reg g S k) (hn : (Act g S).Nonempty) (o : Fin n ↪ V) :
    (∑ c ∈ goodSet g S k, factorizationSign g o (grouping c)) = (k.factorial:ℤ) * PF g o S k := by
  have hm (c : ↥S → Fin k) (h : c ∈ goodSet g S k) : grouping c ∈ Facts g S k :=
    groups hr (mem_good.mp h) hn
  rw [← sum_fiberwise_of_maps_to hm,PF,mul_sum]
  apply sum_congr rfl
  intro U hu
  have hh (c : ↥S → Fin k) (hc : c ∈ (goodSet g S k).filter (fun c => grouping c = U)) :
      factorizationSign g o (grouping c) = factorizationSign g o U := by rw [(mem_filter.mp hc).2]
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,fiber_size hr hn hu]

end LecCross
end

/-! ### Comparison of the two signs by grouping endpoint pairs -/

noncomputable section
open Classical Finset
namespace LecCross
variable {E V : Type} {n k : ℕ} {g : E → Sym2 V} {S M : Finset E} {o : Fin n ↪ V}
  {U : Finset (Finset E)} {e f : E} {v : V}


variable {c : ↥S → Fin k} {r : E → ℕ}

-- A fixed edge order lets us take a single factor for each unordered pair.
def front (r : E → ℕ) (g : E → Sym2 V) (o : Fin n ↪ V) (e f : E) : ℤ :=
  if r e < r f then factor g o e f else 1

lemma front_ms (hg : Loop g) (ho : univ.map o = Act g S) (hm : PM g S M)
    (hr : Function.Injective r) :
    (∏ e ∈ M, ∏ f ∈ M, front r g o e f) = MS g o M := by
  rw [← msprod]
  apply pair_powers
  · intro e _; simp [front]
  · intro e he f hf hne
    have hd := (pm_bd hm ho).2 (show e ∈ (M : Set E) from he) hf hne
    rcases lt_or_gt_of_ne (hr.ne hne) with h|h
    · simp only [front,h,ite_true,not_lt.mpr h.le,ite_false,mul_one]
      exact fcross hg ho (hm.1 he) (hm.1 hf) hd
    · simp only [front,h,ite_true,not_lt.mpr h.le,ite_false,one_mul]
      rw [fcross hg ho (hm.1 hf) (hm.1 he) hd.symm,pair_comm]

lemma front_fs (hg : Loop g) (ho : univ.map o = Act g S) (hr : Reg g S k)
    (hn : (Act g S).Nonempty) (hc : Good g c) (hi : Function.Injective r) :
    (∏ e : ↥S, ∏ f : ↥S, if c f = c e then front r g o e f else 1) =
      factorizationSign g o (grouping c) := by
  rw [factorizationSign,grouping,prod_image (cls_inj hr hc hn).injOn,← prod_fiberwise univ c]
  apply prod_congr rfl
  intro a _
  rw [← front_ms hg ho (cls_pm hr hc a) hi,cls,prod_map]
  apply prod_congr rfl
  intro e he
  rw [(mem_filter.mp he).2,prod_map,← prod_filter]
  rfl

lemma slot_prod {R : Type} [CommMonoid R] (ho : univ.map o = Act g S) (hr : Reg g S k)
    (hc : Good g c) (w : Fin k → Fin n → R) :
    (∏ e : ↥S, ∏ i ∈ bnd g o e, w (c e) i) = ∏ a, ∏ i, w a i := by
  rw [← prod_fiberwise univ c]
  apply prod_congr rfl
  intro a _
  obtain ⟨hu,hd⟩ := pm_bd (cls_pm hr hc a) ho
  rw [← hu,prod_biUnion hd,cls,prod_map]
  exact prod_congr rfl fun e he => by rw [(mem_filter.mp he).2]; rfl

def shuffle (i j : Fin n) (a b : Fin k) : ℤ :=
  if i < j ∧ b < a then -1 else 1

def block (g : E → Sym2 V) (o : Fin n ↪ V) {S : Finset E}
    (c : ↥S → Fin k) (e f : ↥S) : ℤ :=
  ∏ i ∈ bnd g o e, ∏ j ∈ bnd g o f, shuffle i j (c e) (c f)

def fixed (k n : ℕ) : ℤ :=
  ∏ a : Fin k, ∏ i : Fin n, ∏ b : Fin k, ∏ j : Fin n, shuffle i j a b

lemma block_prod (ho : univ.map o = Act g S) (hr : Reg g S k) (hc : Good g c) :
    (∏ e, ∏ f, block g o c e f) = fixed k n := by
  unfold fixed
  rw [← slot_prod ho hr hc (fun a i => ∏ b, ∏ j, shuffle i j a b)]
  apply prod_congr rfl
  intro e _
  unfold block
  rw [prod_comm (s:=univ) (t:=bnd g o e)]
  exact prod_congr rfl fun i _ => slot_prod ho hr hc (fun b j => shuffle i j (c e) b)

lemma shuffle_pair (i j : Fin n) {a b : Fin k} (hab : a ≠ b) :
    shuffle i j a b * shuffle j i b a =
      cmp i j * cmp a b * (if i = j then -cmp a b else 1) := by
  rcases lt_or_gt_of_ne hab with h|h <;> rcases lt_trichotomy i j with ht|ht|ht
  all_goals
    simp only [shuffle,cmp]
    split_ifs <;> omega

def agree (g : E → Sym2 V) (o : Fin n ↪ V) {S : Finset E} (c : ↥S → Fin k)
    (e f : ↥S) : ℤ :=
  ∏ i ∈ bnd g o e, if i ∈ bnd g o f then -cmp (c e) (c f) else 1

lemma block_pair (hg : Loop g) (ho : univ.map o = Act g S)
    (hr : Reg g S k) (hc : Good g c) (e f : ↥S) (hne : e ≠ f) :
    block g o c e f * block g o c f e =
      factor g o e f * (if c f = c e then factor g o e f else 1) * agree g o c e f := by
  by_cases hh : c f = c e
  · have he := (mem_cls (c:=c) e).mpr rfl
    have hf := (mem_cls (c:=c) f).mpr hh
    have hd := (pm_bd (cls_pm hr hc (c e)) ho).2
      (show e.val ∈ (cls c (c e) : Set E) from he) hf (fun h => hne (Subtype.ext h))
    have ha : agree g o c e f = 1 := by
      apply prod_eq_one
      intro i hi
      exact ite_eq_right (disjoint_left.mp hd hi)
    simp [hh,ha,block,shuffle,factor_sq]
  have hb : (bnd g o e).card = 2 := by
    obtain ⟨a,b,h,he⟩ := bd hg ho e.property
    rw [bd_pair he]; simp [h.ne]
  unfold block agree factor
  rw [prod_comm (s:=bnd g o f) (t:=bnd g o e)]
  simp only [← prod_mul_distrib, shuffle_pair _ _ (Ne.symm hh)]
  simp only [prod_mul_distrib,prod_const,prod_ite_eq,hb,ite_eq_right hh,mul_one]
  rw [pow_two,← mul_pow,cmp_sq,one_pow,mul_one]

variable {c : ↥S → Fin k} {r : E → ℕ}

def across {R : Type} [CommMonoid R] (r : E → ℕ) (g : E → Sym2 V) (o : Fin n ↪ V)
    (S : Finset E) (w : ↥S → ↥S → R) :=
  ∏ i : Fin n, ∏ e ∈ fan g S (o i), ∏ f ∈ fan g S (o i),
    if r e < r f then w e f else 1

def localSign (r : E → ℕ) (g : E → Sym2 V) (o : Fin n ↪ V) {S : Finset E}
    (c : ↥S → Fin k) := across r g o S (fun e f => -cmp (c e) (c f))

lemma fan_prod {R : Type} [CommMonoid R] (g : E → Sym2 V) (o : Fin n ↪ V)
    (w : ↥S → Fin n → R) :
    (∏ e : ↥S, ∏ i ∈ bnd g o e, w e i) = ∏ i, ∏ e ∈ fan g S (o i), w e i := by
  simp only [fan,bnd,prod_filter]
  exact prod_comm

lemma agree_prod (r : E → ℕ) (g : E → Sym2 V) (o : Fin n ↪ V) (c : ↥S → Fin k) :
    (∏ e : ↥S, ∏ f : ↥S, if r e < r f then agree g o c e f else 1) =
      localSign r g o c := by
  unfold localSign across
  rw [← fan_prod g o (fun e i =>
    ∏ f ∈ fan g S (o i), if r e < r f then -cmp (c e) (c f) else 1)]
  apply prod_congr rfl
  intro e _
  simp only [fan,prod_filter]
  rw [prod_comm (s:=bnd g o e)]
  apply prod_congr rfl
  intro f _
  by_cases h : r e < r f
  · simp [h,agree,bnd]
  · simp [h]

def constEdge (g : E → Sym2 V) (o : Fin n ↪ V) (S : Finset E) (r : E → ℕ) :=
  ∏ e : ↥S, ∏ f : ↥S, front r g o e f

lemma sign_formula (hg : Loop g) (ho : univ.map o = Act g S)
    (hr : Reg g S k) (hn : (Act g S).Nonempty) (hc : Good g c) (hi : Function.Injective r) :
    constEdge g o S r * localSign r g o c = fixed k n * factorizationSign g o (grouping c) := by
  have h : fixed k n = constEdge g o S r * factorizationSign g o (grouping c) * localSign r g o c := by
    rw [← block_prod ho hr hc,← front_fs hg ho hr hn hc hi,← agree_prod,constEdge]
    simp only [← prod_mul_distrib]
    apply pair_congr
    · intro e _; simp [front,block,shuffle]
    · intro e _ f _ hne
      have hej : r e ≠ r f := fun h => hne (Subtype.ext (hi h))
      rcases lt_or_gt_of_ne hej with h|h
      · simp only [front,ite_eq_left h,ite_eq_right (not_lt.mpr h.le),ite_self,mul_one]
        exact block_pair hg ho hr hc e f hne
      · rw [mul_comm (block g o c e f)]
        simp only [front,ite_eq_left h,ite_eq_right (not_lt.mpr h.le),ite_self,one_mul]
        exact block_pair hg ho hr hc f e hne.symm
  rw [h]
  calc
    _ = (constEdge g o S r * localSign r g o c) *
        (factorizationSign g o (grouping c) * factorizationSign g o (grouping c)) := by rw [square_fs,mul_one]
    _ = _ := by ac_rfl

lemma localSum_ne [Fintype E] (hg : Loop g) (ho : univ.map o = Act g S)
    (hr : Reg g S k) (hn : (Act g S).Nonempty) (hi : Function.Injective r)
    (hp : PF g o S k ≠ 0) :
    (∑ c ∈ goodSet g S k, localSign r g o c) ≠ 0 := by
  have h : constEdge g o S r * (∑ c ∈ goodSet g S k, localSign r g o c) =
      fixed k n * ((k.factorial:ℤ) * PF g o S k) := by
    rw [← grouped_sum hr hn o,mul_sum,mul_sum]
    exact sum_congr rfl fun c hc => sign_formula hg ho hr hn (mem_good.mp hc) hi
  have hx : fixed k n ≠ 0 := by
    unfold fixed
    refine prod_ne_zero_iff.mpr fun a _ => prod_ne_zero_iff.mpr fun i _ =>
      prod_ne_zero_iff.mpr fun b _ => prod_ne_zero_iff.mpr fun j _ => ?_
    unfold shuffle
    split <;> decide
  have hf : (k.factorial:ℤ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  intro hz
  rw [hz,mul_zero] at h
  exact mul_ne_zero hx (mul_ne_zero hf hp) h.symm

end LecCross
end

/-! ### Interpolation for a product of differences -/

noncomputable section
open Classical Finset
namespace LecCross
variable {E V : Type} {n k : ℕ} {g : E → Sym2 V} {S M : Finset E} {o : Fin n ↪ V}
  {U : Finset (Finset E)} {e f : E} {v : V}


open Polynomial
variable {A D : Type} [Fintype A] [Fintype D] [DecidableEq A]

-- The univariate leading-coefficient functional on a palette.
def bary (x : Fin k → ℚ) (i : Fin k) : ℚ :=
  (∏ j ∈ univ.erase i, (x i - x j))⁻¹

lemma bary_ne {x : Fin k → ℚ} (hx : Function.Injective x) (i : Fin k) : bary x i ≠ 0 :=
  inv_ne_zero (prod_ne_zero_iff.mpr fun _j hj =>
    sub_ne_zero.mpr (hx.ne (mem_erase.mp hj).1.symm))

lemma moment {x : Fin k → ℚ} (hx : Function.Injective x) (m : ℕ) (hm : m < k) :
    (∑ a, bary x a * x a ^ m) = if k-1 = m then 1 else 0 := by
  have hp : (X^m : ℚ[X]).degree < ((univ : Finset (Fin k)).card : WithBot ℕ) := by
    rw [degree_X_pow,card_univ,Fintype.card_fin]
    exact_mod_cast hm
  have h := Lagrange.coeff_eq_sum (hx.injOn (s:=↑(univ : Finset (Fin k)))) hp
  simp only [card_univ,Fintype.card_fin,coeff_X_pow,eval_X_pow,div_eq_mul_inv] at h
  rw [h]
  exact sum_congr rfl fun i _ => mul_comm _ _

def gridW (x : A → Fin k → ℚ) (c : A → Fin k) : ℚ := ∏ e, bary (x e) (c e)

lemma grid_mono (x : A → Fin k → ℚ) (m : A → ℕ) :
    (∑ c : A → Fin k, gridW x c * ∏ e, (x e (c e)) ^ m e) =
      ∏ e, ∑ a, bary (x e) a * x e a ^ m e := by
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun c _ => (prod_mul_distrib).symm

lemma grid_eq {x y : A → Fin k → ℚ} (hx : ∀ e, Function.Injective (x e))
    (hy : ∀ e, Function.Injective (y e)) (hk : 0 < k)
    (m : A → ℕ) (hm : (∑ e, m e) ≤ Fintype.card A * (k-1)) :
    (∑ c : A → Fin k, gridW x c * ∏ e, (x e (c e)) ^ m e) =
      ∑ c : A → Fin k, gridW y c * ∏ e, (y e (c e)) ^ m e := by
  rw [grid_mono,grid_mono]
  by_cases h : ∃ e, m e < k-1
  · obtain ⟨e,he⟩ := h
    have hzero (z : A → Fin k → ℚ) (hz : ∀ f, Function.Injective (z f)) :
        (∏ f, ∑ a, bary (z f) a * z f a ^ m f) = 0 := by
      apply prod_eq_zero (mem_univ e)
      rw [moment (hz e) _ (by omega),ite_eq_right he.ne']
    rw [hzero x hx,hzero y hy]
  push Not at h
  apply prod_congr rfl
  intro e _
  have he : m e < k := by
    by_contra! hh
    have hlt : (∑ _f : A, (k-1)) < ∑ f, m f :=
      sum_lt_sum (fun f _ => h f) ⟨e,mem_univ _,by omega⟩
    rw [sum_const,card_univ,smul_eq_mul] at hlt
    omega
  rw [moment (hx e) _ he,moment (hy e) _ he]

lemma grid_select {x y : A → Fin k → ℚ} (hx : ∀ e, Function.Injective (x e))
    (hy : ∀ e, Function.Injective (y e)) (hk : 0 < k)
    (hd : Fintype.card D ≤ Fintype.card A * (k-1)) (u : D → A) :
    (∑ c : A → Fin k, gridW x c * ∏ d, (x (u d) (c (u d)))) =
      ∑ c : A → Fin k, gridW y c * ∏ d, (y (u d) (c (u d))) := by
  let m := fun e => (univ.filter (fun d => u d = e)).card
  have hm : (∑ e, m e) ≤ Fintype.card A * (k-1) := by
    have hh := sum_fiberwise univ u (fun _ => (1:ℕ))
    simp only [sum_const,smul_eq_mul,mul_one,card_univ] at hh
    exact hh.le.trans hd
  have hp (z : A → ℚ) : (∏ d, z (u d)) = ∏ e, z e ^ m e := by
    rw [← prod_fiberwise univ u]
    apply prod_congr rfl
    intro e _
    unfold m
    rw [← prod_const]
    exact prod_congr rfl fun d hd => congrArg z (mem_filter.mp hd).2
  have hp' (z : A → Fin k → ℚ) (c : A → Fin k) :
      (∏ d, z (u d) (c (u d))) = ∏ e, (z e (c e)) ^ m e := hp (fun e => z e (c e))
  simp_rw [hp']
  exact grid_eq hx hy hk m hm

def gridTotal (x : A → Fin k → ℚ) (p : (A → ℚ) → ℚ) : ℚ :=
  ∑ c : A → Fin k, gridW x c * p (fun e => x e (c e))

lemma grid_diff {x y : A → Fin k → ℚ} (hx : ∀ e, Function.Injective (x e))
    (hy : ∀ e, Function.Injective (y e)) (hk : 0 < k)
    (hd : Fintype.card D ≤ Fintype.card A * (k-1)) (u v : D → A) :
    gridTotal x (fun z => ∏ d, (z (u d) - z (v d))) =
    gridTotal y (fun z => ∏ d, (z (u d) - z (v d))) := by
  let s : Bool → ℚ := fun b => if b then 1 else -1
  let atEnd (d : D) (b : Bool) := if b then u d else v d
  have expand (z : A → ℚ) :
      (∏ d, (z (u d) - z (v d))) =
      ∑ q : D → Bool, (∏ d, s (q d)) * ∏ d, z (atEnd d (q d)) := by
    have h (d : D) : z (u d) - z (v d) = ∑ b, s b * z (atEnd d b) := by
      simp [s,atEnd,sub_eq_add_neg]
    rw [prod_congr rfl (fun d _ => h d),Fintype.prod_sum]
    exact sum_congr rfl fun q _ => prod_mul_distrib
  unfold gridTotal
  have expand' (z : A → Fin k → ℚ) (c : A → Fin k) :
      (∏ d, (z (u d) (c (u d)) - z (v d) (c (v d)))) =
      ∑ q : D → Bool, (∏ d, s (q d)) * ∏ d, z (atEnd d (q d)) (c (atEnd d (q d))) :=
    expand (fun e => z e (c e))
  simp only [expand',mul_sum]
  rw [sum_comm (s:= (univ : Finset (A → Fin k))) (t:= (univ : Finset (D → Bool)))]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro q _
  have h (z : A → Fin k → ℚ) :
      (∑ c, gridW z c * ((∏ d, s (q d)) * ∏ d, z (atEnd d (q d)) (c (atEnd d (q d))))) =
      (∏ d, s (q d)) * ∑ c, gridW z c * ∏ d, z (atEnd d (q d)) (c (atEnd d (q d))) := by
    rw [mul_sum]
    exact sum_congr rfl fun c _ => mul_left_comm _ _ _
  rw [h,h,grid_select hx hy hk hd (fun d => atEnd d (q d))]

end LecCross
end

/-! ### Degree and non-vanishing of the graph polynomial -/

noncomputable section
open Classical Finset
namespace LecCross
variable {E V : Type} {n k : ℕ} {g : E → Sym2 V} {S M : Finset E} {o : Fin n ↪ V}
  {U : Finset (Finset E)} {e f : E} {v : V}


variable {r : E → ℕ}

def pairsOf {A : Type} (f : A → ℕ) (t : Finset A) :
    Finset (Σ _a : A, A) := t.sigma fun a => t.filter fun b => f a < f b

lemma pairs_count {A : Type} {f : A → ℕ} (hf : Function.Injective f) (t : Finset A) :
    (pairsOf f t).card * 2 = ∑ _a ∈ t, (t.card - 1) := by
  let w (a b : A) : ℕ := if f a < f b then 1 else 0
  have hh : (pairsOf f t).card = ∑ a ∈ t, ∑ b ∈ t, w a b := by
    simp [pairsOf,card_sigma,w,sum_boole]
  rw [hh,mul_two]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  rw [← sum_add_distrib,← card_erase_of_mem ha]
  have h (b : A) (_ : b ∈ t) : w a b + w b a = if b ≠ a then 1 else 0 := by
    by_cases h : b = a
    · simp [h,w]
    rcases lt_or_gt_of_ne (hf.ne h) with hl|hl <;> simp [h,w,hl,not_lt.mpr hl.le]
  rw [sum_congr rfl h]
  rw [sum_boole]
  have ht : t.filter (fun b => b ≠ a) = t.erase a := by
    ext b; simp [and_comm]
  rw [ht,Nat.cast_id]

def allPairs (r : E → ℕ) (g : E → Sym2 V) (o : Fin n ↪ V) (S : Finset E) :
    Finset (Σ _i : Fin n, Σ _e : ↥S, ↥S) :=
  univ.sigma fun i => pairsOf (fun e : ↥S => r e.val) (fan g S (o i))

lemma allPairs_card (hg : Loop g) (ho : univ.map o = Act g S)
    (hr : Reg g S k) (hi : Function.Injective r) :
    Fintype.card ↥(allPairs r g o S) = Fintype.card ↥S * (k-1) := by
  have hit : Function.Injective (fun e : ↥S => r e.val) := fun _ _ h => Subtype.ext (hi h)
  have h1 : Fintype.card ↥(allPairs r g o S) * 2 =
      ∑ i : Fin n, ∑ _e ∈ fan g S (o i), (k-1) := by
    rw [Fintype.card_coe,allPairs,card_sigma,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [pairs_count hit,fan_card hr (active ho i)]
  have h2 : (∑ i : Fin n, ∑ _e ∈ fan g S (o i), (k-1)) =
      ∑ e : ↥S, ∑ _i ∈ bnd g o e, (k-1) := by
    simp only [fan,bnd,sum_filter]
    exact sum_comm
  have h3 (e : ↥S) : (bnd g o e).card = 2 := by
    obtain ⟨i,j,hij,he⟩ := bd hg ho e.property
    rw [bd_pair he]; simp [hij.ne]
  rw [h2] at h1
  simp only [sum_const,h3,smul_eq_mul,card_univ] at h1
  rw [mul_left_comm,mul_comm 2] at h1
  omega

def van (r : E → ℕ) (g : E → Sym2 V) (o : Fin n ↪ V) (S : Finset E) (z : ↥S → ℚ) :=
  across r g o S (fun e f => z e - z f)

lemma van_prod (r : E → ℕ) (g : E → Sym2 V) (o : Fin n ↪ V) (S : Finset E)
    (z : ↥S → ℚ) :
    van r g o S z =
      ∏ d : ↥(allPairs r g o S), (z d.val.2.1 - z d.val.2.2) := by
  have h := prod_attach (allPairs r g o S) (fun d => z d.2.1 - z d.2.2)
  change van r g o S z = ∏ d ∈ (allPairs r g o S).attach, (z d.val.2.1 - z d.val.2.2)
  rw [h]
  simp only [van,across,allPairs,pairsOf,prod_sigma,prod_filter]

lemma van_inj (ho : univ.map o = Act g S) (hi : Function.Injective r)
    {z : ↥S → ℚ} (hv : van r g o S z ≠ 0) (v : V) : Set.InjOn z (fan g S v) := by
  intro e he f hf heq
  obtain ⟨i,rfl⟩ := valid ho (vertex.mpr ⟨e.val,e.property,mem_fan.mp he⟩)
  have h (a : ↥S) (ha : a ∈ fan g S (o i)) (b : ↥S) (hb : b ∈ fan g S (o i))
      (hlt : r a < r b) : z a ≠ z b := by
    unfold van across at hv
    have hn := prod_ne_zero_iff.mp (prod_ne_zero_iff.mp
      (prod_ne_zero_iff.mp hv i (mem_univ _)) a ha) b hb
    rw [ite_eq_left hlt] at hn
    exact sub_ne_zero.mp hn
  by_contra hn
  rcases lt_or_gt_of_ne (hi.ne (show e.val ≠ f.val from fun h => hn (Subtype.ext h))) with hl|hl
  · exact h e he f hf hl heq
  · exact h f hf e he hl heq.symm

end LecCross
end

/-! ### Evaluation on a common palette -/

noncomputable section
open Classical Finset
namespace LecCross
variable {E V : Type} {n k : ℕ} {g : E → Sym2 V} {S M : Finset E} {o : Fin n ↪ V}
  {U : Finset (Finset E)} {e f : E} {v : V}


variable {r : E → ℕ} {c : ↥S → Fin k}

def palette (a : Fin k) : ℚ := a.val

lemma pal_inj : Function.Injective (palette (k:=k)) := by
  intro a b h
  unfold palette at h
  exact Fin.ext (by exact_mod_cast h)

def distC (a b : Fin k) : ℚ :=
  if a < b then palette b - palette a else palette a - palette b

lemma dist_symm (a b : Fin k) : distC a b = distC b a := by
  rcases lt_trichotomy a b with h|rfl|h
  · simp [distC,h,not_lt.mpr h.le]
  · rfl
  · simp [distC,h,not_lt.mpr h.le]

lemma dist_sign (a b : Fin k) :
    palette a - palette b = ((-cmp a b : ℤ) : ℚ) * distC a b := by
  unfold cmp distC
  split <;> simp

def absVan (k : ℕ) : ℚ :=
  ∏ a : Fin k, ∏ b : Fin k, if a < b then distC a b else 1

lemma absVan_ne (k : ℕ) : absVan k ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun a _ => prod_ne_zero_iff.mpr fun b _ => ?_
  by_cases h : a < b
  · rw [ite_eq_left h,distC,ite_eq_left h]
    exact sub_ne_zero.mpr (pal_inj.ne h.ne')
  · rw [ite_eq_right h]; exact one_ne_zero

lemma fan_equiv_prod (hr : Reg g S k) (hc : Good g c) (hv : v ∈ Act g S)
    (t : Fin k → ℚ) : (∏ e ∈ fan g S v, t (c e)) = ∏ a, t a := by
  refine prod_bij (fun e _ => c e) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · exact fun _ he _ hf => hc v he hf
  · intro a _
    obtain ⟨e,he,hh⟩ := fan_surj hr hc hv a
    exact ⟨e,he,hh⟩

lemma abs_fan (hr : Reg g S k) (hc : Good g c) (hv : v ∈ Act g S)
    (hi : Function.Injective r) :
    (∏ e ∈ fan g S v, ∏ f ∈ fan g S v,
      if r e < r f then distC (c e) (c f) else 1) = absVan k := by
  have heq :
      (∏ e ∈ fan g S v, ∏ f ∈ fan g S v,
       if c e < c f then distC (c e) (c f) else 1) = absVan k := by
    unfold absVan
    rw [← fan_equiv_prod hr hc hv (fun a => ∏ b, if a < b then distC a b else 1)]
    apply prod_congr rfl
    intro e _
    exact fan_equiv_prod hr hc hv (fun b => if c e < b then distC (c e) b else 1)
  rw [← heq]
  apply pair_congr
  · intro e _; simp
  · intro e he f hf hne
    have hr' : r e ≠ r f := fun h => hne (Subtype.ext (hi h))
    have hc' : c e ≠ c f := fun h => hne (hc v he hf h)
    rw [dist_symm (c f) (c e)]
    rcases lt_or_gt_of_ne hr' with h|h <;> rcases lt_or_gt_of_ne hc' with t|t <;>
      simp [h,t,not_lt.mpr h.le,not_lt.mpr t.le]

lemma eval_van (ho : univ.map o = Act g S) (hr : Reg g S k) (hc : Good g c)
    (hi : Function.Injective r) :
    van r g o S (fun e => palette (c e)) = (localSign r g o c : ℚ) * absVan k ^ n := by
  have heq : absVan k ^ n = ∏ _i : Fin n, absVan k := by simp
  rw [heq]
  unfold van localSign across
  simp only [Int.cast_prod,apply_ite Int.cast,Int.cast_one]
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← abs_fan hr hc (active ho i) hi]
  simp only [← prod_mul_distrib]
  refine prod_congr rfl fun e _ => prod_congr rfl fun f _ => ?_
  by_cases h : r e < r f
  · simpa only [ite_eq_left h] using dist_sign (c e) (c f)
  · simp [h]

def canonW (k n : ℕ) : ℚ := ∏ a : Fin k, bary palette a ^ (n/2)

lemma canonW_ne (k n : ℕ) : canonW k n ≠ 0 :=
  prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (bary_ne pal_inj a)

lemma eval_gridW (hg : Loop g) (ho : univ.map o = Act g S) (hr : Reg g S k) (hc : Good g c) :
    gridW (fun _ => palette) c = canonW k n := by
  unfold gridW canonW
  rw [← prod_fiberwise univ c]
  apply prod_congr rfl
  intro a _
  have hm := pm_card hg ho (cls_pm hr hc a)
  rw [cls,card_map] at hm
  have hh : (univ.filter (fun i => c i = a)).card = n/2 := by omega
  rw [← hh,← prod_const]
  exact prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

end LecCross
end

/-! ### Changing palettes independently on all edges -/

noncomputable section
open Classical Finset
namespace LecCross
variable {E V : Type} {n k : ℕ} {g : E → Sym2 V} {S M : Finset E} {o : Fin n ↪ V}
  {U : Finset (Finset E)} {e f : E} {v : V}


variable {r : E → ℕ}

lemma van_change (hg : Loop g) (ho : univ.map o = Act g S) (hr : Reg g S k)
    (hi : Function.Injective r) (hk : 0 < k) {x y : ↥S → Fin k → ℚ}
    (hx : ∀ e, Function.Injective (x e)) (hy : ∀ e, Function.Injective (y e)) :
    gridTotal x (van r g o S) = gridTotal y (van r g o S) := by
  rw [funext (van_prod r g o S)]
  exact grid_diff hx hy hk (allPairs_card hg ho hr hi).le
    (fun d => d.val.2.1) (fun d => d.val.2.2)

lemma grid_ne [Fintype E] (hg : Loop g) (ho : univ.map o = Act g S)
    (hr : Reg g S k) (hn : (Act g S).Nonempty)
    (hi : Function.Injective r) (hp : PF g o S k ≠ 0) :
    gridTotal (fun _ => palette (k:=k)) (van r g o S) ≠ 0 := by
  let t := fun c : ↥S → Fin k =>
    gridW (fun _ => palette) c * van r g o S (fun e => palette (c e))
  have hz (c : ↥S → Fin k) (_ : c ∈ univ) (hc : c ∉ goodSet g S k) : t c = 0 := by
    have h : van r g o S (fun e => palette (c e)) = 0 := by
      by_contra h
      apply hc
      apply mem_good.mpr
      intro v i hi' j hj he
      exact van_inj ho hi h v hi' hj (congrArg palette he)
    simp [t,h]
  change (∑ c, t c) ≠ 0
  rw [← sum_subset (subset_univ (goodSet g S k)) hz]
  have h : (∑ c ∈ goodSet g S k, t c) =
      canonW k n * (((∑ c ∈ goodSet g S k, localSign r g o c : ℤ) : ℚ) * absVan k ^ n) := by
    rw [Int.cast_sum,sum_mul,mul_sum]
    apply sum_congr rfl
    intro c hc
    unfold t
    rw [eval_gridW hg ho hr (mem_good.mp hc),eval_van ho hr (mem_good.mp hc) hi]
  rw [h]
  apply mul_ne_zero (canonW_ne _ _)
  apply mul_ne_zero _ (pow_ne_zero _ (absVan_ne _))
  exact_mod_cast localSum_ne hg ho hr hn hi hp

lemma paint_lists [Fintype E] (hg : Loop g) (ho : univ.map o = Act g S)
    (hr : Reg g S k) (hp : PF g o S k ≠ 0)
    (L : E → Finset ℕ) (hl : ∀ e ∈ S, (L e).card = k) :
    ∃ c : E → ℕ, (∀ e ∈ S, ∀ f ∈ S, Adj g e f → c e ≠ c f) ∧ ∀ e ∈ S, c e ∈ L e := by
  by_cases hs : S.Nonempty
  case neg =>
    exact ⟨fun _ => 0,fun e he => (hs ⟨e,he⟩).elim,fun e he => (hs ⟨e,he⟩).elim⟩
  obtain ⟨e,he⟩ := hs
  obtain ⟨v,w,_,heq⟩ := sympair (hg e)
  have hv : v ∈ g e := by rw [heq]; exact Sym2.mem_mk_left _ _
  have hn : (Act g S).Nonempty := ⟨v,vertex.mpr ⟨e,he,hv⟩⟩
  have hk : 0 < k := by
    rw [← (hr e he).2 v hv]
    exact card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hv⟩⟩
  let r (e : E) := (Fintype.equivFin E e).val
  have hi : Function.Injective r := fun _ _ h => (Fintype.equivFin _).injective (Fin.ext h)
  let sel (i : ↥S) : Fin k ≃ ↥(L i.val) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hl _ i.property])).symm
  let x (i : ↥S) (a : Fin k) : ℚ := (sel i a).val
  have hx (i : ↥S) : Function.Injective (x i) := by
    intro a b h
    apply (sel i).injective
    apply Subtype.ext
    unfold x at h
    exact_mod_cast h
  have hsum := grid_ne hg ho hr hn hi hp
  rw [van_change hg ho hr hi hk (fun _ => pal_inj) hx] at hsum
  obtain ⟨d,_,hd⟩ := exists_ne_zero_of_sum_ne_zero hsum
  have hd' : van r g o S (fun i => x i (d i)) ≠ 0 := right_ne_zero_of_mul hd
  let c : E → ℕ := fun f => if hf : f ∈ S then (sel ⟨f,hf⟩ (d ⟨f,hf⟩)).val else 0
  have hc (i : ↥S) : c i.val = (sel i (d i)).val := by simp [c,i.property]
  refine ⟨c,?_,?_⟩
  · rintro a ha b hb ⟨hne,u,hu,ht⟩ h
    let i : ↥S := ⟨a,ha⟩
    let j : ↥S := ⟨b,hb⟩
    have hz : x i (d i) = x j (d j) := by
      unfold x
      rw [← hc,← hc]; exact congrArg Nat.cast h
    exact hne (congrArg Subtype.val (van_inj ho hi hd' u
      (mem_fan.mpr hu) (mem_fan.mpr ht) hz))
  · intro a ha
    let i : ↥S := ⟨a,ha⟩
    change c i.val ∈ L i.val
    rw [hc]; exact (sel i (d i)).property

end LecCross
end

theorem Conjectures.ListEdgeColouring.PfaffianCrossingBridgeAndTwinObstruction : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let Par : SetE → E → SetE := fun S e => S.filter (fun f => ends f = ends e)
    let Full : SetE → ℕ → E → Prop := fun S k e => (Par S e).card = 1 ∧ ∀ v ∈ ends e, (Star S v).card = k
    let Reg : SetE → ℕ → Prop := fun S k => ∀ e ∈ S, Full S k e
    let ActV : SetE → Finset V := fun S => S.biUnion (fun e => (ends e).toFinset)
    let IsPM : SetE → SetE → Prop := fun S M =>
      M ⊆ S ∧ (∀ e ∈ M, ∀ f ∈ M, ¬ Adj e f) ∧ ∀ v ∈ ActV S, ∃ e ∈ M, v ∈ ends e
    let OneFacts : SetE → ℕ → Finset (Finset SetE) := fun S k =>
      Finset.univ.filter (fun F : Finset SetE =>
        F.card = k ∧ F.biUnion id = S ∧ (∀ M ∈ F, IsPM S M) ∧
        ∀ M ∈ F, ∀ N ∈ F, M ≠ N → Disjoint M N)
    let CrossPair {n : ℕ} (ord : Fin n ↪ V) (P : Finset E) : Prop :=
      ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧
        ∃ e ∈ P, ∃ f ∈ P, ends e = s(ord a, ord c) ∧ ends f = s(ord b, ord d)
    let MatchSgn {n : ℕ} (ord : Fin n ↪ V) (M : SetE) : ℤ :=
      (-1 : ℤ) ^ ((M.powersetCard 2).filter (CrossPair ord)).card
    let PfaffSum {n : ℕ} (ord : Fin n ↪ V) (S : SetE) (k : ℕ) : ℤ :=
      ∑ F ∈ OneFacts S k, ∏ M ∈ F, MatchSgn ord M
    (Loop →
      ((∀ (S : SetE) (k n : ℕ) (ord : Fin n ↪ V) (π : Equiv.Perm (Fin n)),
        Reg S k → Even n → Finset.univ.map ord = ActV S →
        let invG : ℕ :=
          (S.filter (fun e => ∃ i j : Fin n, i < j ∧ π j < π i ∧ ends e = s(ord i, ord j))).card
        (∀ F ∈ OneFacts S k,
          ∏ M ∈ F, MatchSgn (π⁻¹.toEmbedding.trans ord) M =
            (Equiv.Perm.sign π : ℤ) ^ k * (-1 : ℤ) ^ invG * ∏ M ∈ F, MatchSgn ord M) ∧
        PfaffSum (π⁻¹.toEmbedding.trans ord) S k =
          (Equiv.Perm.sign π : ℤ) ^ k * (-1 : ℤ) ^ invG * PfaffSum ord S k) ∧
       (∀ (S : SetE) (k n : ℕ) (ord₁ ord₂ : Fin n ↪ V),
        Reg S k → Even n →
        Finset.univ.map ord₁ = ActV S → Finset.univ.map ord₂ = ActV S →
        (PfaffSum ord₂ S k ≠ 0 ↔ PfaffSum ord₁ S k ≠ 0) ∧
        (k = n - 1 → PfaffSum ord₂ S k = PfaffSum ord₁ S k)) ∧
       (∀ (S : SetE) (k n : ℕ) (ord : Fin n ↪ V),
        Reg S k → Odd k → Even n → Finset.univ.map ord = ActV S →
        (∃ u v : V, u ∈ ActV S ∧ v ∈ ActV S ∧ u ≠ v ∧
          (∀ e ∈ S, ends e ≠ s(u, v)) ∧
          ∀ w ∈ ActV S, ((∃ e ∈ S, ends e = s(u, w)) ↔ (∃ e ∈ S, ends e = s(v, w)))) →
        PfaffSum ord S k = 0) ∧
       (∀ (S : SetE) (k n : ℕ) (ord : Fin n ↪ V) (L : Lists),
        Reg S k → Even n → Finset.univ.map ord = ActV S →
        PfaffSum ord S k ≠ 0 → Exact S k L → Sol S L) ∧
       (∀ (S I : SetE) (n : ℕ) (ord : Fin n ↪ V),
        4 ≤ n → Even n → Reg S (n - 1) → Finset.univ.map ord = ActV S → IsPM S I →
        PfaffSum ord S (n - 1) =
          MatchSgn ord I *
          ((∏ j ∈ Finset.range (n / 2 - 1), (2 * j + 1) : ℕ) : ℤ) *
          PfaffSum ord (S \ I) (n - 2) ∧
        (PfaffSum ord S (n - 1) ≠ 0 → ∀ L : Lists, Exact (S \ I) (n - 2) L → Sol (S \ I) L))))) := by
  classical
  dsimp only
  intro V E inst g hg
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro S k n o π _ _ ho
    refine ⟨?_,?_⟩
    · intro U hu
      exact LecCross.fs_move (k:=k) (U:=U) hg ho π hu
    · exact LecCross.pf_move hg ho π k
  · intro S k n o p hr hn ho hp
    refine ⟨LecCross.pf_ne hg ho hp k,?_⟩
    intro heq
    subst k
    exact LecCross.complete_ord hg ho hp hr hn
  · intro S k n o hr hk _ ho ht
    exact LecCross.twins hg ho hr hk ht
  · intro S k n o L hr _ ho hp hl
    exact LecCross.paint_lists hg ho hr hp L hl
  · intro S I n o h4 hn hr ho hi
    have he := LecCross.complete_rec hg ho h4 hn hr hi
    refine ⟨he,?_⟩
    intro hne L hl
    obtain ⟨hreg,hact⟩ := LecCross.residual hr hi (by omega)
    have hp : LecCross.PF g o (S \ I) (n-2) ≠ 0 := by
      intro hz
      rw [hz,mul_zero] at he
      exact hne he
    exact LecCross.paint_lists hg (Eq.trans ho hact.symm) hreg hp L hl
