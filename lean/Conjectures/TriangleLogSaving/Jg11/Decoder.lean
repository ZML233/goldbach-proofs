import Conjectures.TriangleLogSaving.Jr11.Transport

/- SPDX-License-Identifier: Apache-2.0
Adapted from the prime enumeration and dual parity calculation of
carl-joseph-lee in Jx09, commit 203ac3cfe. Here the endpoint order is
fixed and all 169 coordinates are tested. The dual table is new.
The even slices make the calculation invariant under taking complements. -/

noncomputable section
namespace JG11
open Finset PhaseRows JR11Code

abbrev K := ZMod 2
def dig (n i : ℕ) : K := if n.testBit i then 1 else 0
def decode (n : ℕ) := (range 169).filter fun i => n.testBit i

lemma odd_count_cast (n : ℕ) : (n : K) = if Odd n then 1 else 0 := by
  apply ZMod.val_injective 2
  simp only [ZMod.val_natCast,Nat.odd_iff]
  split
  · rwa [ZMod.val_one]
  · rw [ZMod.val_zero]
    omega

lemma projected_slice (ker : ℕ) (slice : ℕ → Finset ℕ)
    (sub : ∀ i, slice i ⊆ rowset) (ev : ∀ i, Even (slice i).card)
    (dual : ∀ j ∈ range 169, ∀ i : ℕ, (∑ x ∈ slice i, (bit x j : K)) =
      (if j = i then 1 else 0) + (if j = 167 then dig ker i else 0))
    {s u : Finset ℕ} (hs : s ⊆ range 169) (h : cut s = u ∨ cut s = rowset \ u)
    (i : ℕ) :
    ((slice i ∩ u).card : K) =
      (if i ∈ s then 1 else 0) + (if 167 ∈ s then dig ker i else 0) := by
  have hsum : (∑ x ∈ slice i, ((∑ j ∈ s, bit x j : ℕ) : K)) =
      (if i ∈ s then 1 else 0) + (if 167 ∈ s then dig ker i else 0) := by
    simp only [Nat.cast_sum]
    rw [sum_comm, sum_congr (s₁ := s) rfl (fun j hj => dual j (hs hj) i),
      sum_add_distrib, sum_ite_eq', sum_ite_eq']
  simp only [odd_count_cast] at hsum
  rw [sum_boole] at hsum
  have hcut : slice i ∩ cut s = (slice i).filter fun x => Odd (∑ j ∈ s, bit x j) := by
    ext x
    simp only [cut, mem_inter, mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,sub i h.1,h.2⟩⟩
  rw [← hcut] at hsum
  rcases h with he | he
  · rwa [he] at hsum
  rw [he, ← inter_sdiff_assoc, inter_eq_left.mpr (sub i)] at hsum
  refine Eq.trans ?_ hsum
  apply CharTwo.add_eq_zero.mp
  rw [← Nat.cast_add, card_inter_add_card_sdiff, ZMod.natCast_eq_zero_iff]
  exact even_iff_two_dvd.mp (ev i)

lemma alternatives (ker : ℕ) (slice : ℕ → Finset ℕ)
    (sub : ∀ i, slice i ⊆ rowset) (ev : ∀ i, Even (slice i).card)
    (dual : ∀ j ∈ range 169, ∀ i : ℕ, (∑ x ∈ slice i, (bit x j : K)) =
      (if j = i then 1 else 0) + (if j = 167 then dig ker i else 0))
    {s u : Finset ℕ} {a : ℕ} (hs : s ⊆ range 169)
    (h : cut s = u ∨ cut s = rowset \ u)
    (ha : cut (decode a) = u ∨ cut (decode a) = rowset \ u) :
    s = decode a ∨ s = decode (a ^^^ ker) := by
  have hd : decode a ⊆ range 169 := filter_subset _ _
  have eqn (i : ℕ) := (projected_slice ker slice sub ev dual hs h i).symm.trans
    (projected_slice ker slice sub ev dual hd ha i)
  by_cases same : 167 ∈ s ↔ 167 ∈ decode a
  · left
    ext i
    have e := eqn i
    simp only [same] at e
    have t := add_right_cancel e
    by_cases hi : i ∈ s <;> by_cases hk : i ∈ decode a <;> simp [hi,hk] at t ⊢
  right
  ext i
  by_cases hri : i ∈ range 169
  · have e := eqn i
    have bitEq : (if i ∈ s then (1 : K) else 0) =
        (if i ∈ decode a then 1 else 0) + dig ker i := by
      by_cases h1 : 167 ∈ s
      · have h2 : 167 ∉ decode a := fun h2 => same (iff_of_true h1 h2)
        rw [ite_eq_left h1, ite_eq_right h2, add_zero] at e
        rw [← e, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · have h2 : 167 ∈ decode a := by
          by_contra he
          exact same (iff_of_false h1 he)
        rwa [ite_eq_right h1, ite_eq_left h2, add_zero] at e
    simp only [decode,mem_filter,hri,true_and,dig,Nat.testBit_xor] at bitEq ⊢
    by_cases hsi : i ∈ s <;> cases ha' : a.testBit i <;> cases hk : ker.testBit i <;>
      simp [hsi,ha',hk,CharTwo.add_self_eq_zero] at bitEq ⊢
  · exact iff_of_false (fun h => hri (hs h)) (fun h => hri (mem_filter.mp h).1)

def Inc (f : ℕ → ℕ) := ∀ i ∈ D, ∀ j ∈ D, i < j → f i < f j

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
lemma incQ : Inc q := by
  unfold Inc
  decide +kernel

lemma identify {f : ℕ → ℕ} (hf : D.image f = rowset) (hin : Inc f)
    {x : ℕ} (hx : x ∈ D) : f x = q x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    have hq : q x ∈ D.image f := by
      rw [hf, ← imageQ]
      exact mem_image_of_mem q hx
    have hfx : f x ∈ D.image q := by
      rw [imageQ, ← hf]
      exact mem_image_of_mem f hx
    obtain ⟨y, hy, ey⟩ := mem_image.mp hq
    obtain ⟨z, hz, ez⟩ := mem_image.mp hfx
    apply le_antisymm
    · rw [← ey]
      rcases lt_trichotomy x y with hxy | hxy | hyx
      · exact (hin x hx y hy hxy).le
      · exact le_of_eq (congrArg f hxy)
      · exact False.elim ((incQ y hy x hx hyx).ne ((ih y hyx hy).symm.trans ey))
    · rw [← ez]
      rcases lt_trichotomy x z with hxz | hxz | hzx
      · exact (incQ x hx z hz hxz).le
      · exact le_of_eq (congrArg q hxz)
      · exact False.elim ((hin z hz x hx hzx).ne ((ih z hzx hz).trans ez))

def unit (x : ℕ) : ℕ := 1 <<< x

lemma digit_xor (a b i : ℕ) : dig (a ^^^ b) i = dig a i + dig b i := by
  simp only [dig,Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

lemma digit_unit (x i : ℕ) : dig (unit x) i = if x = i then 1 else 0 := by
  simp only [unit,dig,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq]
lemma digit_zero (i : ℕ) : dig 0 i = 0 := by simp [dig]

def primes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009]
def p (j : ℕ) := primes.getD j 0

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
lemma ps : primes.Nodup ∧ primes.length = 169 ∧
    (∀ a ∈ primes, 2 ≤ a ∧ a < 1013 ∧ Nat.minFac a = a) ∧
    ((List.range 1013).filter (fun x => 2 ≤ x && sieve x)).length = 169 ∧
    (∀ j ∈ range 169, p j ∈ primes ∧ (primes.filter fun a => decide (a < p j)).length = j) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6500 in
lemma pData {j} (hj : j ∈ range 169) :
    (p j).Prime ∧ p j < 1013 ∧ Nat.nth Nat.Prime j = p j := by
  obtain ⟨hn,hl,hp,hb,hj'⟩ := ps
  have ah {x} (hx : x ∈ primes) : x.Prime ∧ x < 1013 := by
    obtain ⟨h₁,h₂,h₃⟩ := hp _ hx
    exact ⟨Nat.prime_def_minFac.mpr ⟨h₁,h₃⟩,h₂⟩
  obtain ⟨hm,he⟩ := hj' j hj
  obtain ⟨h₁,h₂⟩ := ah hm
  have hall : primes.toFinset = (range 1013).filter Nat.Prime := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨h,h'⟩ := ah (List.mem_toFinset.mp hx)
      exact mem_filter.mpr ⟨mem_range.mpr h',h⟩
    · rw [List.toFinset_card_of_nodup hn,hl,← hb]
      apply le_trans _ (List.toFinset_card_le _)
      apply card_le_card
      intro x hx
      obtain ⟨ha,h⟩ := mem_filter.mp hx
      exact List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_range.mpr (mem_range.mp ha),by simp [sift h,h.two_le]⟩)
  have hc : Nat.count Nat.Prime (p j) = j := by
    rw [Nat.count_eq_card_filter_range]
    refine Eq.trans ?_ he
    rw [← List.toFinset_card_of_nodup (hn.filter _),
      ←List.filter_toFinset,hall]
    apply congrArg Finset.card
    ext i
    simp only [mem_filter,mem_range]
    exact ⟨fun h => ⟨⟨h.1.trans h₂,h.2⟩,h.1⟩, fun h => ⟨h.2,h.1.2⟩⟩
  exact ⟨h₁,h₂, by simpa only [hc] using Nat.nth_count h₁⟩

/-- For each endpoint the set of dual coordinates containing it.
Column 167 is left free. The other 168 columns map to unit vectors. -/
def tags : List ℕ := [ 0x7f0d2725ecb1e2b4626a0a3b2d73683b992b1fdb65,
    0x158574baf1e1cb888915ae42e313b2d8b89752a8667,
    0x6893176704c5cbda9bcf508f0914ec519723f4f01c,
    0x109961f53da87b841c08c9d94977b352f13a48e3f0f,
    0x0,
    0x0,
    0x5d2ec18ebd17d1ec08ac7d375afbfa77211f6b92e7,
    0xcab16a377a26f3b1c9396d8ec9d4823dc7d19617e,
    0x1e3115e3178bb8fb3c422a06c910a25e7342a602b1,
    0x15624a48ef39f13b75faef26869b5ea4aab9193352e,
    0x1793b5773f6ad607a70fb49272cfc514dfec30be98e,
    0x76184cfd905d1ed53fbe3a1b2f176f4582f052454a,
    0x15d0078a491767687f3b1087871ee0b1c61c047e3a9,
    0x177ec53fa16e9617c9841f6ce8c2ac7df11df144e22,
    0x70ed3363aacbc6f180bdf000fa2d06c86d5c07a45b,
    0xe608bb55fc2d4f221b52eb71c55c67eff73a035eb,
    0x17b89d562b3e50cd3e244dcdec0956c71981fe4cc66,
    0x284d4e299582700fcd43745a17625b3f2f9a0499f8,
    0x10035f5cf3f08cb504d01abca12e293e210459014a,
    0x374a63497da25e94b21848e508d4c1f37ab540281c,
    0x6a3fb92e3421de0181e2b1a15ed51bc456347739db,
    0x1156282a864594bdb190bbaeaebd3a7a024ed6eeffa,
    0x158b83d213ee05839a9cf6dc47b3ddda8d2d879d5a7,
    0x14ea0003c74498ab49921735dc5bfa1e3be6a433d43,
    0x4fdd283355f9d0aeb17ac0699b46ec9152ec161da2,
    0x10faac0a6d80f27baaa0c798910af548a231cd6c9ff,
    0x6dd9608dddf4546a284b09e6e542e2e671def6732f,
    0x104d0004bdd1f4816f147e28606d06daef950a4e9e6,
    0x2eeab9b41caccfb9281e6e9dbda517d260127fc050,
    0x15dfd12e7a671da9ed797b8b5bff9599e2f34e7c88f,
    0x3f91f7d5f15247bf4cbabbb9b77634a68bab91153a,
    0x1532e5bb152e08f445cb3ebe91c12565538ddf6e7f7,
    0x496304f9a8d8c926d2d6e290ec6aa6727b6c3456b1,
    0x16ef94ddc11888b50e25e68b4941aeb29731bcb05f9,
    0x1274ff069132e02399b2f89300e337bd3dd5cbcf8c,
    0x22d539ce56b972250014a1ccab53ae94abe0fdd9b7,
    0x1380b3048df8436e3d99e4f5c3fa8a6567f614120e,
    0x16fbeb07f36332c6569a2442db9c7dbfd8ea2d3f306,
    0x2fd3fd37e9c35a7d5cb1dc4d7b4459ea206b34f3af,
    0x65afd3dd1283feb6b27e11628a0a42ceb68f03c50f,
    0x164a86a952acfa5cf742f918fbd85a01f01e75c8119,
    0x103ed36bdb5e58a0b683232187e589f5e5dd68a3c0f,
    0x27e9b03e736b9bb760af40abfaa0d0bc89744f554b,
    0x111f29e5e3b03f25fd92d1c77019abd4dc6c3717241,
    0x14ec1c6b3389bffb31071f0ea9c3e1559225cf90bc2,
    0x1252414917773c410aa822ac931a145b953af3499b0,
    0x4e7dfb23b937225d3764101e41590d611270644212,
    0x3a4ea1c36d11b3124a896fde583750b0eaf01f779c,
    0x380bf21b3b55c5d5049650bd441701ec2387bc28e3,
    0x46555ebc0132916bd6771b5bb1e6c1b5e6db944d02,
    0x14bdd0c8de85f76491cad3d5901fc4e4ea0aa083362,
    0x15e9deb3f6c14b6afb18999e2bd62c68b19b3727f07,
    0x16ea7d818061ccf1d7984523be75d6ae802cdfa752a,
    0x173237a6e2a4ff1620d7cf505f1b1cb4c87b974ea69,
    0x13bc545a7832743c3ef2bcc1cf795795e3feda6daf3,
    0x1271e1390693bdc03a48fc9626495597054c450ced1,
    0x116bbd1f130e98f08ce3538e88e4e0918a7cf7ffc76,
    0x109ad20616b2dd6c39cdefdc9ece39a9fd796f3b1b4,
    0x6420a7ce42dba3eac669b168b25db6f60d34d2419f,
    0x11e59782aff8bff0af82158cdacdbc7b419a6d7ef8f,
    0x142e6ecd5d85e139ce1620dc86f5791224c8297733f,
    0x1399128748a86d0984fb9327431cd15e8d2a051292f,
    0x2352b96d885671f26842347fc818ee8f6f8e6bf594,
    0x6367a1d27a957a0c26c16f4eaddc274756ad0611bb,
    0x3245b960f6a942590b0eebae06974da14745f184ec,
    0x8b7b00570fac13ec618cf873319c0c70b8e476ef,
    0x7dc924f8c7b2c5357a8e6278c44f4633fbaf11a042,
    0x171aa12e0d8e39d881e2b0e811ceb340b35f730c3b8,
    0x10db022a54bd23a83c0227566efa227d7127ec03f70,
    0x11514bba978f86c69078164ef451548a39a5d0eadbb,
    0x55ad835707d673e13a6ae3f913943cbda39a86c77c,
    0x1307c635c838a62ed8fe428b9f8d5fc5f2eee9d105c,
    0x3b7f731b86bc9720c2ffc9eef768f1824572cdfabb,
    0x1639b826add8c2dbe0d9512a31e6415fbafa15dd513,
    0x17001dc499e3f06a3174330deffa0018559bb2d7e2b,
    0x1135e5de1bc0d0740ff72a387be20e0fcc4dbc7ce90,
    0x6e9104af98f072fa50c3e79d959c5184d2e5022c56,
    0x13cfcf4a2671d62a371a0aaa2942c81d0d410b5a43a,
    0x153de5850c8c95a5877020c3a2efbe6551eb4c7c036,
    0x144931f9d97bef69a561199d817ff3dc4111e434d3e,
    0x5dc2be9afe323aba2c47dc2a0b7774144c3c95a15e,
    0x1251cd0475398ce677afd62a92599ad8156cb33ad7b,
    0x324e56c8247aa34c8d73e85f917159bcfb30f41d24,
    0x138e56fa515f23a9a97f5ba67df7ab59eac76fad8b9,
    0x165c2ea57eb0f6d73d1ae57ec25fc1d20a3e33b3236,
    0x17c8e8fd52cb4c5fa10614ce6f77f7c24b789e7bf25,
    0x133eff85114df5cd12cdbeef3e82c915f749464fc5a,
    0x3b2b218319c40a97695e390089121dcefc1025703e,
    0x1003d5425f963a17efb8a0c705184b39d0500a23489,
    0x315be577693fceacc4acb6b5f7e02a1b933c442184,
    0x16a3a77fdbd7f3780bd79c655d46858f4e9edb1b5a1,
    0x5c612bef6eec03938cff62ff3ee0228b6397d23c83,
    0x42d76707bf0c7c18375731cf6efd1ea7f08625f6b6,
    0x11108afe0875e9112f0dcb6ef700584fd4b7f5fcf3c,
    0x3be585267d4e75603d802c7256e4894417aa888d56,
    0x2513f9c25dd6e1f86cd742a663ba5b3f19e0d8144a,
    0x10b0653abcdbe8a157cf119abe6e5e7326fa140f47,
    0x55f0ae3b8e42151f7b3ebaeff6b6d647299ed2d48f,
    0x117e0ca708643b246663cd3b7c4c5af736101bf9847,
    0x65e4c04080cd998d01a8cdfd7aa540ba7b1b4f6eb8,
    0x15cd5c23b5bc79874e692a6fa9bc474f44affefc8c0,
    0x147d7c240954de6131b06d8ca2e207b59c789219052,
    0x154b2dda713824b9083466bcde07f381c19970ce1da,
    0x4c184abb5c83564e2bcc34e8871e91e0b0f43dca52,
    0x14beabdae08ea862cf5d9df036ffad91a5743d462f4,
    0x76720743a7fdf88c639704bbabc3d7745512d5b279,
    0x12aca6ac19bbfb31998ef7feeaedbdcf8c42841dd45,
    0x2bca2014fe9f76416e897c817e1fb9ce410d94fc37,
    0x110146e91553e2b267048f85cd38fe6ecdf627dceee,
    0x413facf70252de70cf1891a80e5c7a0fba60f1cfe9,
    0x1338bf5f0da821db3f1c37759ff9786018f91650b05,
    0x2265f7f5773f1494a82ac4f73219373b48c9498ea1,
    0x6ad41a3c7fbb94f77c22518d47d1d77db2a05aea53,
    0x394661931a6cc73efc4a15374a789a2e0684cb9af0,
    0x264705f06efa9a0a6014e08a3bf13ca54246179649,
    0x13585bcf525f592bb3cb42b4804b605b37d43838cf6,
    0x42609cbd16a000c972bd7681546fca1a7ce4f051a4,
    0x51e63614e8b6832d88121f9f7ccc18fbdc13d2a15c,
    0x1de87551d5975b93320025bfb6ccd9bdd6b85e9d28,
    0x36299525cfb00804b51e66c6baaeffc9350492695f,
    0x6536e22c0765c4e098166ca57ff86bfc80ebdb46bc,
    0x5fb43db9140b98150217cf6543a1f902b2e2d74a44,
    0x2329c912b54d30b732364e5ee72cbcc0b3a7f79cbe,
    0x4a5ecfaf9772f58c7d866c0c8768905ba57c9f0281,
    0x191567989d34533f08234c847c0222958851252fc8,
    0x178063690662a5628703568be12652f3ed2d7e359c1,
    0x14b93da58cf601dbaa6782fe83903cf3e187495d5ca,
    0x11e9f0aa13f145814d692e599a5f29dfbfb5ae81661,
    0x118ec52c0c873908c5a1a3d53d3cbf3ae480805867a,
    0x7a7737cbb3481e73c3d28be0650bc39a49d3ed4493,
    0x1078d0cf155095345643fdc93b59afa71382d0c5f9,
    0x7a03d9806ebe9e78fede36ce78fbf3ad6117eff5fc,
    0x13b1f22d6a4f154013f121f5bc0353384114f81d9a6,
    0x70fa213b3aa838513cfb715ae1396e9d1a307df99c,
    0x5c240e782de480d96e1984e854410a3830bda5639b,
    0x162d09ddaf374a7888f020056974899b01309779845,
    0x145ae8a34f02bd200c529acc8e30a0ea2169bf500e2,
    0x142e9706723526e31e0a69ae078c9761d4076a60ed1,
    0x15194390b4a23fc5ec84c705fc6b7e76585313bf66b,
    0x28217f3c6415b574bc94be1d4c2fd54d85f633bf2e,
    0x158f822224bdeffebcd1993245a45f6453857cdf186,
    0x151e7775a667ab65e345f4fa67e61f105287e49d379,
    0x130134744984e005a3ccbc7ac1e2676fc908f50a75e,
    0x417110f79fcf1190b307ec5c0fcea4e8a8e5e36adc,
    0x165ea102cd3f3a1bdd30e816a5d26f91b542123e6be,
    0x1232691ea5ac1cbc39885fc337c1e3e09094775dcea,
    0x10c59a8b86f58c7dea33db0590a4b0e2acde839c797,
    0x1038020f28a505ecec1a4c168f432c57813fa4d47a2,
    0x161a1880edc170aa589f688186889c6b09bf0acf939,
    0x30d969974354885db5fd45afe87011f6763077585f,
    0x2c17d6face538e0a034197c4fb2d34ed31e667632f,
    0x2b0cb4f9d0546e8cbb88c67e336123757d1bc908ee,
    0x7d0062bcbb04b54d6f07dc74e530ed5d0598d26a96,
    0x14d97e6421d480b61e5766f168f45462c0753975d41,
    0x10cd4977d382d7f74c55fd4c1687d468e50ade062b1,
    0x1229f212cd051714297b7973819b3fa304ac9fc6061,
    0x6f9cdbfaf56bf225eb7b8768a7176bd82a0f53be6f,
    0x149ce16c25fa361114e8710a8274d2614ecdaaf6e9b,
    0x1270682f3bac26adf1af926caf490a3ebe4e4ff612,
    0x12866ef6238cb2a3019abb6bf8e1b5f25bfb0b6881f,
    0x7ba1b3123461cbd00e98a1df716a0263aaa0df21fe,
    0x6fd2f925f637c25661982f32724f702a0ecd4ea3a0,
    0x2f950835b93b39741d491dec51f1641cb9071ceecd,
    0x12a08195251f9c30b85a2134dd5337617b531e32e24,
    0x66f5f79adcc9b2318a9029e36c685c22b17c906f3f,
    0x6e4e8036bab2ccdeec07e060d769873561c35e8cf7,
    0x11bdbaa32cc88e1fcc06f0703fe8312472d46368db3,
    0x62e13f6193c4b644ea7e7c8506f511a601435ba279,
    0x41b2d24a1f8cd9b27cbb3fc23c208b08b4ad576540,
    0x1265234d499b59ace760d59635f4b72ab521fc8b55b,
    0x56f710aedcb534cde41e4c748e81df1a235c0a8c51 ]
def tag (x : ℕ) := tags.getD x 0
def ker : ℕ := 0xf85d4fc37b20c01d2c4cb405e2fd471bf4c8f4f6f2
def slice (i : ℕ) := (D.filter fun x => (tag x).testBit i).image q

lemma slsub (i : ℕ) : slice i ⊆ rowset := by
  rw [← imageQ]
  exact image_mono _ (filter_subset _ _)

def accum (l : List ℕ) := l.foldr (fun x r => tag x ^^^ r) 0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma allCancel : accum (List.range 171) = 0 := by decide +kernel

lemma accum_eq (i : ℕ) (l : List ℕ) (h : l.Nodup) :
    dig (accum l) i = ∑ x ∈ l.toFinset, dig (tag x) i := by
  induction l with
  | nil => simp [accum, digit_zero]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons, sum_insert (by simpa using ha)]
    change dig (tag a ^^^ accum l) i = _
    rw [digit_xor, ih hl]

lemma sleven (i : ℕ) : Even (slice i).card := by
  rw [slice,card_image_of_injOn (distinct.mono (filter_subset _ _)),even_iff_two_dvd]
  have h := accum_eq i (List.range 171) List.nodup_range
  rw [allCancel, digit_zero, List.toFinset_range] at h
  simp only [dig] at h
  rw [sum_boole] at h
  exact (ZMod.natCast_eq_zero_iff _ _).mp h.symm

def read (p : ℕ) (l : List ℕ) :=
  l.foldr (fun x r => (if p^(q x/2) % q x = 1 then 0 else tag x) ^^^ r) 0

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16384 in
lemma dualTable : ∀ j ∈ range 169, read (p j) (List.range 171) =
    unit j ^^^ (if j = 167 then ker else 0) := by decide +kernel

lemma dig_read {j} (hj : j ∈ range 169) (i : ℕ) (l : List ℕ)
    (hl : ∀ x ∈ l, x ∈ D) (hn : l.Nodup) :
    dig (read (p j) l) i =
    ∑ x ∈ l.toFinset, if (tag x).testBit i then (bit (q x) j : K) else 0 := by
  obtain ⟨hp,hb,he⟩ := pData hj
  induction l with
  | nil => simp [read, digit_zero]
  | cons x l ih =>
    have hx := hl _ (List.mem_cons_self ..)
    have hq := (mem_filter.mp (points x hx).2).2.2.1
    have ht := power_criterion hp (hb.trans (points x hx).1) hq
    obtain ⟨hnx,hnl⟩ := List.nodup_cons.mp hn
    rw [List.toFinset_cons,sum_insert (by simpa using hnx)]
    change dig ((if p j ^ (q x / 2) % q x = 1 then 0 else tag x) ^^^
      read (p j) l) i = _
    rw [digit_xor,ih (fun _ h => hl _ (List.mem_cons_of_mem x h)) hnl]
    congr 1
    unfold bit
    simp only [he,ht]
    split <;> simp [dig]

lemma dual : ∀ j ∈ range 169, ∀ i : ℕ, (∑ x ∈ slice i, (bit x j : K)) =
    (if j = i then 1 else 0) + (if j = 167 then dig ker i else 0) := by
  intro j hj i
  rw [slice, sum_image (distinct.mono (filter_subset _ _)), sum_filter]
  have h := dig_read hj i (List.range 171)
    (by intro x hx; simpa [D] using hx) List.nodup_range
  rw [List.toFinset_range, dualTable j hj, digit_xor, digit_unit] at h
  refine h.symm.trans ?_
  by_cases e : j = 167 <;> simp [e, digit_zero]

end JG11
end
