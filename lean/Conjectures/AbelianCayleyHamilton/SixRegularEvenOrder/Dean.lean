import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.Deck

/- The single spanning direction case. On the subgroup of the other two
directions we take any Hamilton decomposition. The carry at the top of a
stack of copies is a generator of that subgroup. -/
namespace SixBridge
open Equiv AddSubgroup HamTorus Layers CaySq
variable {V : Type} [AddCommGroup V] [Fintype V] {S : Finset V} {a b c : V}

lemma sub_dirs {K : AddSubgroup V} {b c : K} (h : Directions b.val c.val) :
    Directions b c :=
  ⟨fun e => h.a0 (congrArg Subtype.val e),fun e => h.b0 (congrArg Subtype.val e),
    fun e => h.a2 (congrArg Subtype.val e),fun e => h.b2 (congrArg Subtype.val e),
    fun e => h.ab (congrArg Subtype.val e),fun e => h.anb (congrArg Subtype.val e)⟩

lemma sub_spans {K : AddSubgroup V} {b c : K} (h : span2 b.val c.val = K) : Spans b c := by
  intro x
  have g : x.val ∈ span2 b.val c.val := h.symm ▸ x.property
  obtain ⟨u,hu,v,hv,e⟩ := AddSubgroup.mem_sup.mp g
  obtain ⟨i,rfl⟩ := mem_zmultiples_iff.mp hu
  obtain ⟨j,rfl⟩ := mem_zmultiples_iff.mp hv
  exact ⟨i,j,Subtype.ext (by rw [coe_add,coe_zsmul,coe_zsmul];exact e.symm)⟩

lemma dean_many (D : Triple S a b c) (h : zmultiples a = ⊤)
    {K : AddSubgroup V} (eq : span2 b c = K) (big : 10 ≤ Nat.card K)
    {m : ℕ} (num : K.index = m+1) (hm : 0 < m) : Goal S := by
  classical
  let _ := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at big
  let u : K := ⟨b,(show zmultiples b ≤ K by rw [← eq];exact le_sup_left) (mem_zmultiples b)⟩
  let v : K := ⟨c,(show zmultiples c ≤ K by rw [← eq];exact le_sup_right) (mem_zmultiples c)⟩
  have d : Directions u v := sub_dirs D.bc
  have s : Spans u v := sub_spans eq
  obtain ⟨p,q,hp,hq,sep,cov⟩ := double d s
  obtain ⟨B⟩ := deck h num
  have ht := step_cycle (twist_all h K)
  obtain ⟨L⟩ := layout hp hq ht sep big hm
  obtain ⟨r,l,t,hr,hl,ht',partition⟩ := L.solve hp hq (by omega) ht B.climb hm
  apply pull_complete B.e hr hl ht'
  rw [D.rotate.sum,pull_add,pull_add,← partition]
  have left : pull B.e (strand b) = circle (lay m (Equiv.addRight u)) := B.horiz u
  have right : pull B.e (strand c) = circle (lay m (Equiv.addRight v)) := B.horiz v
  rw [strand_circle u,strand_circle v] at cov
  rw [left,right,strand_circle a,pull_circle,lay_sum cov]

theorem dean (F : Free S) (ha : a ∈ S) (h : zmultiples a = ⊤) : Goal S := by
  classical
  obtain ⟨b,c,D⟩ := F.triple ha
  let K := span2 b c
  by_cases small : Nat.card K ≤ 16
  · exact F.small a ha K D.rest small
  by_cases top : K = ⊤
  · obtain ⟨p,q,hp,hq,_,cover⟩ := double D.bc (span2_iff.mp top)
    exact complete (round_of_cycle hp) (round_of_cycle hq) (full_strand h)
      (by rw [D.rotate.sum,cover])
  have h1 : K.index ≠ 1 := mt index_eq_one.mp top
  have h0 : 0 < K.index := index_pos
  exact dean_many D h (K:=K) rfl (by omega) (m:=K.index-1) (by omega) (by omega)

open AlspachSixReg SectionFour

theorem dean_base (A : FinAbelianGroup) (W : SixRegCayley A) (s : Point A)
    (hf : InvFree W) (hs : Generator W s) (gen : ∀ x, InDirection A s x) :
    HasThreeHamiltonDecomp A W := by
  apply toOriginal
  apply dean (freeData hf) ((mem_steps W s).mpr hs)
  exact top_unique (fun x _ => (dir s x).mp (gen x))

end SixBridge
