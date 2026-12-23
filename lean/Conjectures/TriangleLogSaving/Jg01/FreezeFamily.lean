import Conjectures.TriangleLogSaving.Jg01.Freeze
namespace Conjectures.TriangleLogSaving.Jg01Data
open Finset
def cnt (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => cnt m n + (allowed n && m.testBit n).toNat
theorem cnt_card (m n : ℕ) :
    ((range n).filter fun x => (allowed x && m.testBit x)=true).card=cnt m n := by
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    rw [range_add_one,filter_insert,cnt]
    have hn : n∉(range n).filter fun x=>(allowed x && m.testBit x)=true := by simp
    cases h : allowed n && m.testBit n <;> simp [h,ih,hn,-Bool.and_eq_true]
theorem intersect_card (m s : ℕ) : ((decode m) ∩ (decode s)).card=cnt (m &&& s) 175 := by
  rw [← cnt_card]; congr 1
  ext x
  simp only [decode,D,mem_inter,mem_sdiff,mem_filter,mem_range,mem_insert,mem_singleton,
    Nat.testBit_and,Bool.and_eq_true,allowed,bne_iff_ne]
  tauto
def keep (r : ℕ) := cnt (rawMask r &&& sMask) 175 % 2 == 0
theorem keep_iff (r : ℕ) : keep r=true ↔ ¬Odd ((decode (rawMask r))∩(decode sMask)).card := by
  rw [Nat.odd_iff,intersect_card]
  simp only [keep,beq_iff_eq]; omega
def ordKeep (r : ℕ) := ((47890485652059026491388810039114838949248573389144063 : ℕ).testBit r)
private def keepChunk (b : ℕ) := (List.range 25).all fun k => keep (25*b+k)==ordKeep (25*b+k)
private theorem kc0 : keepChunk 0=true := by decide +kernel
private theorem kc1 : keepChunk 1=true := by decide +kernel
private theorem kc2 : keepChunk 2=true := by decide +kernel
private theorem kc3 : keepChunk 3=true := by decide +kernel
private theorem kc4 : keepChunk 4=true := by decide +kernel
private theorem kc5 : keepChunk 5=true := by decide +kernel
private theorem kc6 : keepChunk 6=true := by decide +kernel
private theorem kchecked : ∀ b : Fin 7, keepChunk b.val = true := by
  intro b; fin_cases b
  · exact kc0
  · exact kc1
  · exact kc2
  · exact kc3
  · exact kc4
  · exact kc5
  · exact kc6
theorem ordKeep_eq {r : ℕ} (hr : r<175) : keep r=ordKeep r := by
  let b : Fin 7 := ⟨r/25,by omega⟩
  have hr' : 25*b.val+r % 25=r := by dsimp [b]; omega
  simpa only [hr',beq_iff_eq] using List.all_eq_true.mp (kchecked b) (r % 25) (List.mem_range.mpr (by omega))
def familyMasks := (((range 175).filter fun r=>ordKeep r=true).image rawMask) ∪ extMasks
private def destTable : Array Nat := #[133,139,146,152,158,164,170,176,101,105,109,113,118,123,128,134,140,147,153,159,165,171,177,114,119,124,129,135,141,148,154,160,166,172,178,9,10,11,12,13,14,0,16,17,0,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,3,0,5,6,7,8,39,40,41,42,43,44,45,46,47,48,49,0,51,52,53,54,55,56,0,58,59,60,61,62,63,64,65,66,67,68,69,0,71,72,38,132,138,145,151,157,163,169,175,99,103,107,111,116,0,126,131,137,144,150,156,162,168,174,89,91,93,95,97,100,104,108,112,117,122,127,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,90,92,94,96,98,102,106,110,115,120,125,130,136,143,149,155,161,167,173]
private def srcTable : Array Nat := #[0,0,0,64,0,66,67,68,69,35,36,37,38,39,40,0,42,43,0,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,104,70,71,72,73,74,75,76,77,78,79,80,0,82,83,84,85,86,87,0,89,90,91,92,93,94,95,96,97,98,99,100,0,102,103,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,128,156,129,157,130,158,131,159,132,160,113,133,8,161,114,134,9,162,115,135,10,163,116,136,11,23,164,117,137,12,24,165,0,138,13,25,166,119,139,14,26,167,120,105,0,15,27,168,121,106,1,16,28,0,169,122,107,2,17,29,170,123,108,3,18,30,171,124,109,4,19,31,172,125,110,5,20,32,173,126,111,6,21,33,174,127,112,7,22,34]
private def dest (r : ℕ) := Fin.ofNat 179 destTable[r]!
private def src (i : Fin 179) := srcTable[i.val]!
private theorem destOK : ∀ r : Fin 175, ordKeep r.val=true → mask (dest r.val)=rawMask r.val := by decide +kernel
private theorem srcOK : ∀ i : Fin 179, mask i∈extMasks ∨
    (src i<175 ∧ ordKeep (src i)=true ∧ rawMask (src i)=mask i) := by decide +kernel
private theorem extOK {m : ℕ} (hm : m∈extMasks) : ∃i, mask i=m := by
  simp only [extMasks,Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,by decide +kernel⟩
  · exact ⟨1,by decide +kernel⟩
  · exact ⟨2,by decide +kernel⟩
  · exact ⟨4,by decide +kernel⟩
  · exact ⟨15,by decide +kernel⟩
  · exact ⟨18,by decide +kernel⟩
  · exact ⟨50,by decide +kernel⟩
  · exact ⟨57,by decide +kernel⟩
  · exact ⟨70,by decide +kernel⟩
  · exact ⟨121,by decide +kernel⟩
  · exact ⟨142,by decide +kernel⟩
private theorem maskCatalogue : familyMasks = univ.image mask := by
  ext m
  simp only [familyMasks,mem_union,mem_image,mem_filter,mem_range,mem_univ,true_and]
  constructor
  · rintro (⟨r,⟨hr,hk⟩,rfl⟩|he)
    · exact ⟨dest r,destOK ⟨r,hr⟩ hk⟩
    · exact extOK he
  · rintro ⟨i,rfl⟩
    rcases srcOK i with he|⟨hr,hk,eq⟩
    · exact Or.inr he
    · exact Or.inl ⟨src i,⟨hr,hk⟩,eq⟩
noncomputable def frozenFamily : Finset (Finset ℕ) := open scoped Classical in
  let H := (range 175).image freezeRow
  (H \ H.filter (fun U => Odd (U∩decode sMask).card)) ∪ extMasks.image decode
theorem frozenFamily_eq : frozenFamily=G := by
  classical
  have h : frozenFamily = familyMasks.image decode := by
    ext U
    simp only [frozenFamily,familyMasks,mem_union,mem_sdiff,mem_image,mem_filter,mem_range]
    constructor
    · rintro (⟨⟨r,hr,hrU⟩,neg⟩|⟨m,hm,eq⟩)
      · have good : ¬ Odd (U∩decode sMask).card := fun ho => neg ⟨⟨r,hr,hrU⟩,ho⟩
        rw [freezeRow_eq hr] at hrU
        exact ⟨rawMask r,Or.inl ⟨r,⟨hr,by rw [← ordKeep_eq hr,keep_iff,hrU]; exact good⟩,rfl⟩,hrU⟩
      · exact ⟨m,Or.inr hm,eq⟩
    · rintro ⟨m,(⟨r,⟨hr,keepR⟩,rfl⟩|he),rfl⟩
      · have good := (keep_iff r).mp ((ordKeep_eq hr).trans keepR)
        exact Or.inl ⟨⟨r,hr,freezeRow_eq hr⟩,fun ho => good ho.2⟩
      · exact Or.inr ⟨m,he,rfl⟩
  rw [h,maskCatalogue,Finset.image_image]
  rfl
end Conjectures.TriangleLogSaving.Jg01Data
