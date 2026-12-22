import Conjectures.TriangleLogSaving.Jz11.Frame

/- SPDX-License-Identifier: Apache-2.0
The bit tests are adapted from the goldbach-proofs community JE02.Screen
and JE02.Pairs modules (Conjectures.TriangleLogSaving.Je02, see Frame).
Modified for JZ11, 2026-12-22: we restrict the check to incident pairs,
replace all hints and transfer the remaining conclusions from JE02. -/

namespace Switch29
open Finset
open Puncture (I mask mark world world_ok cut fits meet meet_ok)
open TLS02 (D)

lemma bit {i : ℕ} (_hi : i ∈ I) (x : ℕ) : (rb i).testBit x = true ↔ x ∈ R i := mem.symm

def iso (a x i : ℕ) : Bool := decide (i < 175) && ((rb i &&& a) == 2^x)

lemma iso_ok {A : List ℕ} {x i : ℕ} (h : iso (mask A) x i = true) :
    i ∈ I ∧ R i ∩ A.toFinset = {x} := by
  simp only [iso,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have hi : i ∈ I := mem_range.mpr h.1
  refine ⟨hi,?_⟩
  ext y
  have hz := congrArg (fun n : ℕ => n.testBit y = true) h.2
  simp only [Nat.testBit_and,Bool.and_eq_true,bit hi,mark,Nat.testBit_two_pow,
    decide_eq_true_eq] at hz
  rw [mem_inter,List.mem_toFinset,mem_singleton,eq_comm (a:=y)]
  exact Iff.of_eq hz

def opts (a : ℕ) (xs : List ℕ) :=
  xs.flatMap fun x => (cols x).filter (iso a x)


lemma cut_ok {z i j : ℕ} (hz : z ∈ I) (hi : i ∈ I) (hj : j ∈ I)
    (h : fits z (R i) (R j)) :
    (cut (rb i) (rb j)).testBit z = true := by
  unfold cut
  have hw := world_ok hz
  split
  · next he =>
    have hd : Disjoint (R i) (R j) := by
      refine disjoint_left.mpr fun x hx hy => ?_
      have e : (rb i &&& rb j).testBit x = true := by
        rw [Nat.testBit_and,Bool.and_eq_true,bit hi,bit hj]; exact ⟨hx,hy⟩
      simp [he] at e
    rw [Nat.testBit_or,Bool.or_eq_true,bit hi,bit hj]
    exact mem_union.mp (h.1 hd)
  split
  · next he =>
    have hs : R i ⊆ R j := by
      intro x hx
      have hx' : (rb i &&& rb j).testBit x = true := by rw [he,bit hi]; exact hx
      rw [Nat.testBit_and,Bool.and_eq_true,bit hi,bit hj] at hx'
      exact hx'.2
    rcases h.2 hs with h'|h'
    · have hf := Bool.eq_false_iff.mpr (mt (bit hj z).mp h')
      simp [Nat.testBit_or,Nat.testBit_xor,hw,hf]
    · simp [Nat.testBit_or,(bit hi z).mpr h']
  exact hw

def box (V : List ℕ) :=
  meet V fun i => meet V fun j => cut (rb i) (rb j)
def pairTest (x y : ℕ) : Bool :=
  let A := [x,y]
  let V := opts (mask A) A
  (175 :: V).all fun e => box (V.filter (· != e)) == mask A


def Single (x y e i : ℕ) := i ∈ I ∧ i ≠ e ∧ (R i ∩ {x,y}).card = 1

lemma pair_ok {x y z e : ℕ} (hz : z ∈ I) (h : pairTest x y = true)
    (hf : ∀ i, Single x y e i → ∀ j, Single x y e j → fits z (R i) (R j)) :
    z ∈ ({x,y} : Finset ℕ) := by
  let A := [x,y]
  let V := opts (mask A) A
  let e' := if e ∈ V then e else 175
  have he' : e' ∈ 175 :: V := by unfold e'; split <;> simp_all
  let U := V.filter (· != e')
  have eq : box U = mask A := beq_iff_eq.mp (List.all_eq_true.mp h e' he')
  have act (i : ℕ) (hi : i ∈ U) : Single x y e i := by
    obtain ⟨hv,hn⟩ := List.mem_filter.mp hi
    have hne : i ≠ e := by
      intro hi
      subst i
      simp [e',hv] at hn
    obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp hv
    obtain ⟨hh,he⟩ := iso_ok (List.mem_filter.mp hu).2
    exact ⟨hh,hne,by simpa [A] using congrArg Finset.card he⟩
  have ht : (box U).testBit z = true :=
    meet_ok hz fun i hi => meet_ok hz fun j hj =>
      cut_ok hz (act i hi).1 (act j hj).1 (hf i (act i hi) j (act j hj))
  rw [eq,mark] at ht
  simpa [A] using ht

def incident : List ℕ := [20,54,66,72,86,106,118,121,125,133,134,136,139,149]
def table (x : ℕ) : ℕ :=
  if x = 20 then 0x2104130f0414141a0f0404131e1305050f0f0f1405280f0f0f21041513140f2d1b041456042c56151505040413210f0405000f1a0f1e1a050404130f14151e1404050f040f280f0f0f051e0f050f130f140f040f210f0f0f13051414140f1a0421131414560513043d140f0f1b04040404110f050f140f040f041e0f0f052b051504b704050f140414052100241325170f275e0f130f0024242b0f0f0f2405131a1a1a1a0f041a1a1a0f0f else
  if x = 54 then 0xf08100f082b080f10070f0708080b08081407070f080b0f0821072021080b0f0f1f07080a121020080b100e070b07070f260808442e070f0820080814120e080808070e1008070b090f0a0821210f0b0a0f080a4f090b0e0807070807070b08140714070b070e0b0e0f080e100a0f0f0f200b0f0008101f070707070b0f0714070f1f0b080b120808081f20090b0a08100e080e200e0f3d0b95070e100e0a0b1f0a310b07140b07072407 else
  if x = 66 then 0x19141a190e0e0e220e1c14142020140e1f0e0e141493140e14210e212133141c1b1c144f22141b200e0e140e1421140e15200e1424201a140e0e1914145539141414140e14450e141419190e190e0b141c14550e2114140e0e19141414141a141b141414200e191400140e0e21200e101c1c14220e14193a190e0e19191a191c1f141f0e14190e14141a1f200e1b0e1a1a0e330e14563d0e1b2c4f0e0e2414141919190e14190e0e0e0e0e else
  if x = 72 then 0x13141318143d141a131a1414101010101819130a131013101a131a131313101e1b1819131313102b19191010131310131a261b0a44101a1314551314782721101014201313142013141819102c131010141314101a101010101e101410141a14141000101310132614241a1a10131010102013101410103010262613131a2b1418041e1b13180a1a141a1818241b2f141a261318372914721010141010101013181a1818141319190e191a else
  if x = 86 then 0xc161b0c1b361a050c1b0303051a05050303031903031a031a1b16212605030c0505032121051b4c030503031a00030305000316521e0c030c1a030305056c0c0c0503030c0c030c03050303051a1603251a031a000c0c1616051a2140030c161b031a03214b050c2105161a1b1b050516051e034f0c0c050c40160c16050005160c161b050c1e1a510521160c1b0c3a0c27211e053a213603001e0c21410503050c0c0c0c160c1a1a1a0a else
  if x = 106 then 0xc0f100f0414080f0f3004a108251008080c0f140c1014041414042426080c040c047708280c101508190404080f104d0f3214080f0f080c040f080f1004040800140c630c08610b0c0f081008040f0c080f04100c0c140f14081004100f0b14140c100c140c040f14080c0f0c040d1028040f0c08100f040c24150c0f08150c2704080b1494100f040f08080c040c04080c040c080c04080f0c080f080008000c6026080c28080c191915 else
  if x = 118 then 0xc0d10022c02150202060c061010020c0b0b022a02060b0c0b130b131313060b0f060d100d0d10150b0d0c100b020f0b02a60f0600100b0c0b0602021006060d0f06020c020b0b020b1a0b0f020f0f0b250f0c0252023002020c250f020d0210210244020b0c0d21240c0d060b0b060c0606440244022c150b0606025a0b060c150c2809025a020d210d2e2e0c0b0e13020d0f00210b0f0f10b60b0d0b0d0f020b251a06020d0b0c06240f else
  if x = 121 then 0xc081b0c0820080f0c070c070f1b2508080c071b1b080f07081b072026080f1f200f0020211f1b2608080c07082107070f000826a6221b0c080c0808201f2a083208070c0c1f070c0f0c370808074a0c1b0f080f000c0f0f080707721b070c081b072607200c0f0c2008080f600c0c0c0c200f0c26080c1f071f1f070f082b0c070c1f08080c200845081f000c1bd51a08260838223b00080f2a070f0f4808210c07070707210707070707 else
  if x = 125 then 0xf0f13020b0217020f0648062013020f0b0b020602060b0f0f130b13481706441e0f0b21064913130b0b13200200020b25210f2802200b1e0b060202170606020f06020f02200b0b0b020b0f020f0f0b022c1c0200020202020b170f02020b21170213021309100b21020f17212106060f060b020b0202060b1717250b1700171e13510b0202020f090f20200b0b0b090226210f130f210f020b0b0f0b0f670206170606020b061c060f09 else
  if x = 133 then 0x130d10020d021402020d12130c1302050b0c021a020b0b0c0b130b1313020b5e05050a100d0010130b0d0c1a0249100b021f14120d330b050b0b020205050c0c0c05020c020b0c020c280b1002130d0b0d130c0205020a0202050d100202020d140213021305050b14020d0d1d0b050c05050b02120205050b050502140505051a0c0d100214020d10050d1a0b0b0b0d020d1300050d2c1f5d000b0c0b240c020b0c0a0b020d1a1a0d1a1a else
  if x = 134 then 0xa04130614061406790404130d13060d17140a0621060a040a130d13130606040d065513000d13130a0d04040a060a14062114060d220a1314040d140d04040a2806130406140a0d0a0d151314040d0343132606210a1406170a0a04060a33041403131413130404220d0d0d150a04040d0413000a0a170417060606131406141504170406150604040a0d170a210d040a0d040d0a00040a150d0b0d0a240a0d0a17261a0604060d0d0d15 else
  if x = 136 then 0x7081a0d080a080d1507030337080d080303030303030a032a2107151d08140b0d0d0008550a1415030b1407080b0303160003080d2b0703081403030d12120d770303030b08330b03158703080703031d14030a030a000d08070d08070303081403190d0b070d0b1408080d1f0a0d0d0d0d210307080b0d07070707190807140714070808260a08080807070a072708080d0800080b1408030d07420b2416030b1f0a07070d0719070715 else
  if x = 139 then 0xc041c0d040a091f0c1e0c0a0c1e0b0d0b0b0f2009090b040d2104203a090b000c0d0b20045e1e20090b041e0b440b040d1f091c0b1e090c040409090d04040c04090b0413090b0b0c0c0b200d09090b090f040f0c0b0b0d240409040b1e0b04200b1e0b1e0904041c000d0d0c0b040404040b0c0f0c0b040b040d0b0b0b0d091c041e04090b1c04040d202000a00b04250d040d200c2d2c093a0b0c130f0c0b0b0b09090b0b0b09090f0f else
  if x = 149 then 0x16081006080608060606030308180608030b030303000b0308ad0828180803090d060308060b1028030803030806100e06080306061e0803080603030d060e081003030e060803b3030d030306080303081b0306030b100606080908060380091b0310030b090d0b9308080e0b0b060610060b03081006060b0d06060b080609161b000806060608080808080b080b08080b080b080d2808030b0e0d0800080806061806060b060e2a080e else 0

def hint (x y : ℕ) := (table x >>> (8*y)) % 256
def priority (x : ℕ) := if x = 20 ∨ x = 121 ∨ x = 136 then (cols x).reverse else cols x
def color (t i : ℕ) := decide ((i * t) % 509 < 255)
def someRows (a x t : ℕ) (b : Bool) :=
  ((priority x).filter (fun i => iso a x i && (color t i == b))).take 2
def selected (x y t : ℕ) (b : Bool) :=
  someRows (mask [x,y]) x t b ++ someRows (mask [x,y]) y t b

def quick (x y : ℕ) : Bool :=
  let t := hint x y
  if t = 0 then pairTest x y else
    (box (selected x y t true) == mask [x,y]) &&
    (box (selected x y t false) == mask [x,y])

lemma some_ok {x i t : ℕ} {A : List ℕ} {b : Bool}
    (h : i ∈ someRows (mask A) x t b) :
    i ∈ I ∧ color t i = b ∧ (R i ∩ A.toFinset).card = 1 := by
  have hx : i ∈ (priority x).filter (fun i => iso (mask A) x i && (color t i == b)) :=
    List.mem_of_mem_take h
  obtain ⟨hu,hb⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hx).2
  obtain ⟨hi,he⟩ := iso_ok hu
  exact ⟨hi,beq_iff_eq.mp hb,by rw [he,card_singleton]⟩

lemma quick_ok {x y z e : ℕ} (hz : z ∈ I) (h : quick x y = true)
    (hf : ∀ i, Single x y e i → ∀ j, Single x y e j → fits z (R i) (R j)) :
    z ∈ ({x,y} : Finset ℕ) := by
  dsimp only [quick] at h
  split at h
  · exact pair_ok hz h hf
  let t := hint x y
  let b := !(color t e)
  let V := selected x y t b
  have ok : box V = mask [x,y] := by
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    unfold V
    cases b
    · exact beq_iff_eq.mp h2
    · exact beq_iff_eq.mp h1
  have act (i) (hi : i ∈ V) : Single x y e i := by
    have ha : i ∈ I ∧ color t i = b ∧ (R i ∩ [x,y].toFinset).card = 1 := by
      rcases List.mem_append.mp hi with h'|h' <;> exact some_ok h'
    refine ⟨ha.1,?_,by simpa using ha.2.2⟩
    intro eq
    have hn := ha.2.1
    subst i
    simp [b] at hn
  have ht : (box V).testBit z = true :=
    meet_ok hz fun i hi => meet_ok hz fun j hj =>
      cut_ok hz (act i hi).1 (act j hj).1 (hf i (act i hi) j (act j hj))
  rw [ok,mark] at ht
  simpa using ht


def scan (x : ℕ) :=
  (List.range 171).all fun y => decide (x = y) || quick x y

set_option maxHeartbeats 160000000 in
set_option maxRecDepth 16384 in
lemma scans : incident.all scan = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
lemma localized : ∀ i ∈ edits, (TLS02.rows i).toFinset ⊆ incident.toFinset := by decide +kernel

lemma pair_transfer {x y z e : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (hxy : x ≠ y)
    (hf : ∀ i, Single x y e i → ∀ j, Single x y e j → fits z (R i) (R j)) :
    z ∈ ({x,y} : Finset ℕ) := by
  have hi : z ∈ I := mem_range.mpr (by have : z < 171 := mem_range.mp hz; omega)
  have run {u v} (a : u ∈ incident) (b : v ∈ D) (c : u ≠ v) : quick u v = true := by
    have t := List.all_eq_true.mp (List.all_eq_true.mp scans u a) v
      (List.mem_range.mpr (mem_range.mp b))
    simpa [c] using t
  by_cases ax : x ∈ incident
  · exact quick_ok hi (run ax hy hxy) hf
  have flip (i) : Single x y e i ↔ Single y x e i := by
    simp only [Single,pair_comm x y]
  by_cases ay : y ∈ incident
  · rw [pair_comm x y]
    exact quick_ok hi (run ay hx hxy.symm) (fun i a j b => hf i ((flip i).mpr a) j ((flip j).mpr b))
  have eq (i) (h : TLS02.Single x y e i) : R i = TLS02.R i := by
    apply old h.1
    intro memi
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (TLS02.R i ∩ {x,y}).card by rw [h.2.2]; decide)
    have a : w ∈ incident := List.mem_toFinset.mp
      (localized i memi (by rw [TLS02.tab h.1]; exact (mem_inter.mp hw).1))
    rcases mem_insert.mp (mem_inter.mp hw).2 with rfl|b
    · exact ax a
    · rw [mem_singleton] at b
      exact ay (b ▸ a)
  have pass (i) (h : TLS02.Single x y e i) : Single x y e i :=
    ⟨h.1,h.2.1,by rw [eq i h]; exact h.2.2⟩
  have prior (i) (h : TLS02.Single x y e i) (j) (k : TLS02.Single x y e j) :
      fits z (TLS02.R i) (TLS02.R j) := by
    rw [← eq i h, ← eq j k]
    exact hf _ (pass i h) _ (pass j k)
  rcases le_total x y with a|a
  · exact TLS02.pair_core hx hy hz hxy a prior
  rw [pair_comm x y]
  apply TLS02.pair_core hy hx hz hxy.symm a (e:=e)
  simpa only [TLS02.Single,pair_comm x y] using prior

end Switch29
