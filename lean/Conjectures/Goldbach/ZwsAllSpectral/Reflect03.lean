import Conjectures.Goldbach.ZwsAllSpectral.Reflect00
import Conjectures.Goldbach.ZwsAllSpectral.Reflect01
import Conjectures.Goldbach.ZwsAllSpectral.Reflect02

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

section
namespace SignedReflection.Reciprocal.Micro.Joint.Fold
def loBits : ℕ → ℕ
  | 1 => lo1
  | 2 => lo2
  | 4 => lo4
  | 8 => lo8
  | 11 => lo11
  | 13 => lo13
  | 16 => lo16
  | 17 => lo17
  | 19 => lo19
  | 22 => lo22
  | 23 => lo23
  | 26 => lo26
  | 29 => lo29
  | 31 => lo31
  | 32 => lo32
  | 34 => lo34
  | 37 => lo37
  | 38 => lo38
  | 41 => lo41
  | 43 => lo43
  | 44 => lo44
  | 46 => lo46
  | 47 => lo47
  | 52 => lo52
  | 53 => lo53
  | 58 => lo58
  | 59 => lo59
  | 61 => lo61
  | 62 => lo62
  | 64 => lo64
  | 67 => lo67
  | 68 => lo68
  | 71 => lo71
  | 73 => lo73
  | 74 => lo74
  | 76 => lo76
  | 79 => lo79
  | 82 => lo82
  | 83 => lo83
  | 86 => lo86
  | 88 => lo88
  | 89 => lo89
  | 92 => lo92
  | 94 => lo94
  | 97 => lo97
  | 101 => lo101
  | 103 => lo103
  | 104 => lo104
  | _ => 0
def hiBits : ℕ → ℕ
  | 1 => hi1
  | 2 => hi2
  | 4 => hi4
  | 8 => hi8
  | 11 => hi11
  | 13 => hi13
  | 16 => hi16
  | 17 => hi17
  | 19 => hi19
  | 22 => hi22
  | 23 => hi23
  | 26 => hi26
  | 29 => hi29
  | 31 => hi31
  | 32 => hi32
  | 34 => hi34
  | 37 => hi37
  | 38 => hi38
  | 41 => hi41
  | 43 => hi43
  | 44 => hi44
  | 46 => hi46
  | 47 => hi47
  | 52 => hi52
  | 53 => hi53
  | 58 => hi58
  | 59 => hi59
  | 61 => hi61
  | 62 => hi62
  | 64 => hi64
  | 67 => hi67
  | 68 => hi68
  | 71 => hi71
  | 73 => hi73
  | 74 => hi74
  | 76 => hi76
  | 79 => hi79
  | 82 => hi82
  | 83 => hi83
  | 86 => hi86
  | 88 => hi88
  | 89 => hi89
  | 92 => hi92
  | 94 => hi94
  | 97 => hi97
  | 101 => hi101
  | 103 => hi103
  | 104 => hi104
  | _ => 0
def edges : ℕ := 0xfc392be1406f47693c2b14ecf11fa512de5a6e3885dade96176c8aad7bcef5192bd119b7376f4caaac71e19ac46e83058b9be635eedbeeb887ced6adbb2da66c0522ad59b2aaa6ba8045695a5fa2d8fe814aa9dd65a6d8fa98fb2e5a70094464247e718fb66635f018b4a7a2486987016213a6482da0a034ad7ed369f37037aec81e4128772451d52dd7379edc6be66fec65b8c0b6c7ad9ab3136924719e0c865e84d914f662c5a584f685fbbb178fef5cc9ad6d65a59eed96227a572a8157423547bf94cb2a51e28d427634f5d99388a64cec7d2eecc4a8e9d259ad4843611c925460a3913d0f43e2910b54841cbe1031af3fc5a4fb2223dcf5cf36823be888ebeb03a10ace4a8e384754dd9fe368c10d6ce534de70d0327333e08c9caa31aa6cc3954302340bd90c2ea818b7bbb2d38a0b21492bd470ac99f2a7b38a74a8292ca0a224e27e8549d27c26ae009851f257d5c93a242456148f1772337e08ab0722227c866c12115a48249520110c7e4721f147c7a6491e1fb076a091d326c72fa31c4c786f70a1b6d946c02e1a958c68b0219c4286577918f938625861834845f51d1775e05c63116bd18598b6160a0056ca2155c68541e814b42c518801411184f05d13730c4c97712d9dc4a3c212456047f3711b57845bcc112a004397810a2cc41832101fc83f7f20fa0c83d8b00f25b03ba640eae6039d070e3ac0380920dcaac364fc0d5e0c34a400cf4c4330560c8eb8317380c2bd02fee00bcbf42e7480b6f082d06a0b14fc2ba400abdb02a4c40a691828ff20a171827bc309c7a026834097a982553e092ff0242de08e7942310f08a17021fcc085d7820f11081b941feda07dbb81ef22079dd41dfe60761d81d1220727b01c2d306ef581b4f406b8b81a7830683c819a7b06507818dda061ebc1819c05ee88175bf05bfd016a3f05928815f1a0566a41544d053c18149d50512e013faf04eae8135d904c42c12c50049ea412313047a4011a1f0456fc111700434cc109070413ac100df03f3900f8f803d4700f14f03b6480e9e30399080e2b1037cb40dbb703613c0d4f503469c0ce67032cd00c80e0313d00c1e602fb900bbef02e4140b62702cd500b08c02b73c0ab1d02a1d80a5da028d1c0a0bf02790409bcd02658c097020252ac0925d02406008ddc022ea40897f021d7408544020ccc0812a01fca807d3101ed000795701ddd40759b01cf20071fd01c0e006e7b01b31406b1501a5b0067c90198b806498018c2406180017ff405e8001742405b980168b0058c6015d980560b0152d405365014868050d4013e5004e5801348404bef012b04049990121d4047550118e804523011044043030107e4040f300ffc403ef300f7e803d0400f04403b2300e8e00395100e1b80378e00dac4035d800d40c0343000cd840329500c7300310700c11002f8500bb2002e0e00b56002ca400afcc02b4400aa60029ef00a524028a500a01002765009b240262f00965c025020091bc023de008d40022c40088e8021b20084b0020a900809c01fa8007ca801eae0078d401dbd00751c01cd200718001bef006e0401b13006aa001a3e0067580197000642c018a7006114017e5005e1801729005b3401672005864015c20055ac0151600530c0147000507c013cf004e0401333004b9c0129c004948012090047080117b0044d8010f20042bc0106c0040ac00feb003eb000f6e003cc000ef4003ae400e7e00391400e0c00375000d9e0035a000d320033f800cca00326000c660030d400c04002f5000ba5002ddc00b4a002c7400af1002b1400a9b0029c400a47002878009f600273c009a80026040095c0024dc009120023b8008cb0022a0008850021900084200208800801001f88007c2001e8c00785001d9c0074a001cb400711001bd4006d9001af8006a3001a240066f0019540063c00188c0060b0017cc005db001710005ad00165c005810015ac005550015000052b00145c005030013bc004db001320004b5001288004900011f80046c001168004490010e00042700105c00407000fdc003e7000f60003c8000ee4003ab000e700038e000e0000372000d9000357000d240033c000cbc00323000c580030a000bf8002f2000b9c002db000b40002c5000ae8002af000a900029a000a3c002850009ec002710009a00025e0009540024b000908002390008c40022800087c0021700083c002070007f8001f70007bc001e7000780001d8000744001ca00070c001bc0006d4001ae00069c001a100066800194000638001880006040017b0005d8001700005a80016500057c0015a0005500014f000528001450005000013b0004d8001310004b00012800048c0011f000468001160004440010d00042400105000404000fd0003e4000f50003c4000ee0003a8000e600038c000df000370000d8000354000d200033c000cb000320000c5000308000bf0002f0000b90002d8000b40002c4000ae0002ac000a9000298000a30002840009e0002700009a00025c0009500024c000900002380008c00022800088000218000830002040007f0001f40007c0001e8000780001d8000740001c8000710001bc0006d0001ac0006a0001a000067000194000630001880006000017c0005d0001700005b0001640005800015800055000150000520001440005000013c0004d0001300004b00012800049000120000470001180004400010c00042000104000400000fc0003e0000f40003c0000f00003b0000e8000390000e0000370000d8000350000d4000340000cc000320000c4000310000c00002f0000b80002e0000b40002c0000b00002b0000a80002a0000a4000280000a00002700009c00026000094000250000900002400008c0002300008800022000084000210000800002000007c0001f0000780001e0000740001d0000700001c0000700001b00006c0001a0000680001900006400019000060000180000600001700005c00017000058000160000580001500005400015000050000140000500001300004c0001300004c00012000048000120000440001100004400011000040000100000400001000003c0000f00003c0000f00003c0000e0000380000e0000380000d0000340000d0000340000d0000300000c0000300000c0000300000c00002c0000b00002c0000b00002c0000b0000280000a0000280000a0000280000a00002800009000024000090000240000900002400009000020000080000200000800002000008000020000080000200000700001c0000700001c0000700001c0000700001c0000700001c000060000180000600001800006000018000060000180000600001800006000014000050000140000500001400005000014000050000140000500001400005000014000050000140000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000300000c0000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800001
def firstBins : ℕ := 0xf3fcff3fcef3bcef3bcdf37cdf37ccf33ccf33cbf2fcbf2fcaf2bcaf27c9f27c9f23c8f23c7f1fc7f1fc6f1bc6f17c5f17c5f13c4f13c3f0fc3f0bc2f0bc2f07c1f07c0f03c0effbfeffbeefbbeef7bdef7bcef3bceefbbeefbaeebbaee7b9ee7b8ee3b7edfb7edbb6edbb5ed7b4ed3b4ecfb3ecfb2ecbb1ec7b1ec3b0ebfafebfaeebbadeb7aceb3aceafabeabaaea7a9ea3a8e9fa7e9ba6e9ba5e97a4e93a3e8fa3e8ba2e8ba2e87a1e87a1e83a0e839fe7f9fe7f9ee7b9ee7b9de779de779ce739ce6f9be6f9be6b9ae6b99e6799e6798e6398e5f97e5f96e5b96e5795e5795e5394e5393e4f93e4b92e4b91e4791e4390e438fe3f8fe3b8ee3b8de378de338ce2f8be2f8ae2b8ae2789e2788e2387e1f87e1b86e1785e1784e1383e0f83e0b82e0781e0380e037fdff7edfb7ddf77cdf37cdef7bdeb7ade779de378ddf77ddb76ddb76dd775dd775dd374dd374dcf73dcf73dcb72dcb72dc771dc770dc370dc36fdbf6fdbb6edbb6edb76ddb76cdb36cdb36bdaf6bdab6adab69da769da768da368d9f67d9f66d9b66d9765d9764d9364d8f63d8f62d8b62d8761d8760d835fd7f5fd7b5ed7b5dd775dd735cd6f5bd6f5ad6b59d6759d6358d5f57d5f56d5b55d5755d5354d4f53d4b52d4751d4750d434fd3f4ed3b4dd374cd334bd2f4ad2b4ad2b49d2749d2748d2348d2347d1f47d1f46d1b46d1745d1745d1344d1344d0f43d0f42d0b42d0b41d0741d0340d033fcff3fcff3ecfb3ecf73dcf73ccf33ccf33bcef3bceb3aceb39ce739ce338ce337cdf37cdb36cdb35cd735cd334ccf33ccf32ccb32cc731cc730cc32fcbf2fcbb2ecb72dcb72ccb32bcaf2bcab2aca729ca728ca327c9f26c9b26c9725c9324c8f23c8b22c8721c8320c7f1fc7f1ec7b1ec771dc771cc731cc731bc6f1bc6f1ac6b1ac6b19c6719c6718c6318c5f17c5f17c5b16c5b15c5715c5714c5314c4f13c4f13c4b12c4b11c4711c4310c430fc3f0fc3f0ec3b0ec370dc370cc330cc2f0bc2f0ac2b0ac2709c2708c2307c1f07c1b06c1b05c1705c1304c0f03c0f02c0b02c0701c0300c02ffbfefebfafdbf6fdbf2fcbeefbbeefabeaf9be6f8be2f7bdef6bdaf6bd6f5bd2f4bcef3bcaf2bc6f1bc6f1bc2f0bc2f0bbeefbbeefbbaeebbaeebb6edbb6ecbb2ecbb2ebbaeebbaeeabaaeaba6e9ba6e9ba2e8ba2e7b9ee7b9ae6b9ae6b96e5b96e4b92e4b8ee3b8ee2b8ae2b8ae1b86e1b82e0b82dfb7edfb7adeb7addb76ddb72dcb6edbb6edab6adab66d9b66d8b62d7b5ed7b5ad6b5ad5b56d4b52d4b4ed3b4ad2b4ad1b46d0b42cfb3ecfb3aceb36cdb32ccb2ecbb2ecab2ac9b26c8b22c7b1ec6b1ac5b16c5b16c4b12c4b12c3b0ec3b0ac2b0ac2b06c1b06c1b02c0b02c0afebfafebeafabeafabdaf6bdaf2bcaf2bcaeebbaeebaaeabaaeab9ae6b9ae2b8ae2b7adeb7adab6adab5ad6b5ad6b4ad2b4aceb3aceb2acab2ac6b1ac2b0ac2afabeafabaaeabaadab6adab2acaaeabaaeaaaaaaaaa6a9aa2a8aa2a7a9ea6a9aa6a96a5a92a4a8ea3a8ea2a8aa1a86a0a82a0a7e9fa7a9ea769da729ca6e9ba6a9aa6699a6698a6298a6297a5e97a5e96a5a96a5a95a5695a5694a5294a4e93a4e93a4a92a4a92a4691a4690a4290a428fa3e8fa3a8ea3a8da368da368ca328ca2e8ba2e8aa2a8aa2689a2688a2288a2287a1e87a1a86a1a85a1684a1284a0e83a0e82a0a82a0681a0680a027f9fe7f9fa7e9fa7d9f67c9f27c9ee7b9ea7a9ea799e6789e2789de779da769d6759d6749d2739ce729ca719c6709c26f9be6f9ba6e9b66d9b26c9b26c9ae6b9ae6b9aa6a9aa699a6699a6689a2689a26799e6799e6699a669966599665992649926398e6398e6298a629866198660982609825f97e5f97a5e97a5d9765d9725c9725b96e5b96a5a96a5996659962589625795e5795a5695a55956559525494e5394e5294a5294651942509424f93e4e93a4e9364d9324c9324b92e4a92a49926499224891e4791a4691645916449124390e4290a4190640902408fe3f8fe3f8fa3e8fa3e8f63d8f63d8f23c8f23c8ee3b8ee3a8ea3a8ea398e6398e6388e2388de378de368da368da358d6358d2348d2348ce338ce328ca328c6318c6308c2308be2f8be2e8ba2e8b62d8b62c8b22c8ae2b8ae2a8aa2a8a6298a6288a22789e2789a2689a25896248922488e2388e2288a21886208822087e1f87a1e87a1d8761c8721b86e1a86a1a866198621885e1785a1685615852148521384e1384e1284a1284a1184611846108421083e0f83e0f83a0e83a0e8360d8360c8320c8320b82e0b82a0a82a0a82609826088220881e0781e0781a0681a0581605812048120380e0380a0280a018060180200801ff7fdff7f9fe7f9fd7f5fd7f1fc7edfb7edfa7e9fa7e5f97e1f87e1f77ddf77d9f67d5f57d5f47d1f37cdf27c9f27c5f17c1f07bdef7bdee7b9ed7b5ec7b1eb7adea7a9e97a5e87a1e779de779de6799e6799e5795e5795e4791e4791e378de378de2789e2785e1785e1781e0781df77ddf77dde779de775dd775dd771dc771db76ddb769da769da765d9765d8761d875dd775dd6759d6755d5755d4751d474dd374dd2749d2745d1745d0741cf73dcf739ce739cd735cd731cc72dcb72dca729c9725c9721c871dc771dc6719c5715c4711c470dc3709c2705c1701c06fdbf6fdbe6f9bd6f5bc6f1bb
def invWheel : ℕ → ℕ
  | 11 => 1
  | 13 => 7
  | 17 => 3
  | 19 => 1
  | 23 => 8
  | 29 => 25
  | 31 => 22
  | 37 => 3
  | 41 => 33
  | 143 => 111
  | _ => 0
def edge (k : ℕ) := (edges >>> (22*k))  %  4194304
def estimate (p : ℕ) :=
  let b := p.log2
  let j := 128*(b-10)+(p >>> (b-7))-128
  let k := (firstBins >>> (10*j))  %  1024
  if edge (k+1) ≤ p then k+1 else k
def collect (base step field : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | _, _, 0 => []
  | bits, p, n+1 =>
    if bits  %  2 = 0 then collect base step field (bits >>> step) (p+base) n
    else (p+field*estimate p) :: collect base step field (bits >>> step) (p+base) n
def traceRow (bits q u j field l h : ℕ) :=
  if bits = 0 then [] else
  let b := if j % 2 = 0 then j+105 else j
  let r := if q = 143 then u % 10+1+11*((u/10+26-u % 10)*6 % 13) else u+1
  let i := (edge l + 209 - b)/210
  let a := i+((r+q-(b+210*i) % q)*invWheel q) % q
  let z := (edge h + 209 - b)/210
  collect (210*q) q field (bits >>> a) (b+210*a) ((z-a+q-1)/q)
def old (l h q u j : ℕ) := traceRow (loBits j) q u j 1048576 l h
def stage (l h q u j : ℕ) := traceRow (hiBits j) q u j 4194304 l h
theorem nil (l h q u : ℕ) : stage l h q u 0 = [] := by rfl
end SignedReflection.Reciprocal.Micro.Joint.Fold
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
open Finset
structure Data where
  y : ℕ
  top : ℕ
  width : ℕ
  boxes : ℕ → ℕ
  tickets : ℕ → ℕ → List ℕ
def Data.len (a : Data) := a.top-a.y
def prices (a : Data) (j i : ℕ) := lane (a.boxes (a.y+i)) j
def bank (a : Data) := vec 1 (fun j => vec 1 (prices a j) a.len) 105
def masked (a : Data) (t i : ℕ) := ∑ j ∈ range 105, if pass t j then prices a j i else 0
def stripAt (a : Data) (j : ℕ) := vec R (prices a j) a.len
def shifted (a : Data) (t : ℕ) :=
  vec 1 (fun j => if pass t j then stripAt a j else 0) 105
def primeOf (x : ℕ) := x  %  1048576
def binOf (x : ℕ) := x / 1048576
def read (x : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => if x=0 then [] else x % 2^30 :: read (x >>> 30) n
def tickets (cnt : ℕ) (row : ℕ → ℕ) (u j : ℕ) :=
  read ((row u >>> (30*cnt*j))  %  2^(30*cnt)) cnt
def valid (a : Data) (u j x : ℕ) : Bool :=
  let p := primeOf x
  let k := binOf x
  decide (1024 < p ∧ Nat.gcd p (Nat.factorial 1024) = 1 ∧ cls p = j ∧ p % 11 = u+1 ∧
    a.y ≤ k ∧ k < a.top ∧ k < 1023 ∧ S < p*flo k ∧ p*(flo (k+1)+1) ≤ S)
def check (a : Data) (u j lo : ℕ) : List ℕ → Bool
  | [] => true
  | x :: l => decide (lo < primeOf x) && valid a u j x && check a u j (primeOf x) l
def Checked (a : Data) : Prop :=
  ∀ u : Fin 10, ∀ j : Fin 105, check a u.val j.val 0 (a.tickets u.val j.val) = true
def charge (a : Data) : List ℕ → ℕ
  | [] => 0
  | x :: l => E / primeOf x * R ^ (binOf x - a.y) + charge a l
structure Sound (a : Data) : Prop where
  lo : 256 ≤ a.y
  hi : a.y ≤ a.top
  width : 0 < a.width ∧ a.width ≤ 1024
  band : ∀ i < a.len, Band (a.y+i) (a.boxes (a.y+i))
  funds : bank a ≤ 20000000000
  checked : Checked a
variable {a : Data} {j i t : ℕ}
theorem funds (h : Sound a) (hj : j < 105) : vec 1 (prices a j) a.len ≤ 20000000000 :=
  (sum_cap (fun j => vec 1 (prices a j) a.len) hj).trans h.funds
theorem shifted_spec (h : Sound a) (t : ℕ) :
    shifted a t = vec R (masked a t) a.len ∧
      vec 1 (masked a t) a.len ≤ 20000000000 := by
  constructor
  · rw [shifted,vec_one,vec_sum]
    simp only [masked,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases ht : pass t j
    · simp only [ht,ite_true,stripAt,vec_sum]
    · simp [ht]
  · refine le_trans ?_ h.funds
    rw [bank,vec_one,vec_one]
    simp only [masked,vec_one]
    rw [sum_comm]
    exact sum_le_sum fun j _ => sum_le_sum fun i _ => by split <;> simp
set_option maxHeartbeats 2200000 in
lemma masked_bound (h : Sound a) (hi : i < a.len) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ pass t (cls p) ∧ bin p = a.y+i) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ (masked a t i:ℝ)/10000000000 := by
  rw [masked,Nat.cast_sum,sum_div,←sum_fiberwise_of_maps_to (t:=range 105)
    (g:=cls) (fun p _ => mem_range.mpr (Nat.mod_lt p (by decide : 0 < 105)))]
  refine sum_le_sum fun j _ => ?_
  split
  · refine h.band i hi j _ ?_
    intro p hp
    obtain ⟨hp,hj⟩ := mem_filter.mp hp
    obtain ⟨hp',_,he⟩ := hs p hp
    rw [←he]
    exact ⟨hp',hj,bin_exp hp'⟩
  · rename_i hn
    have he : s.filter (fun p => cls p = j) = ∅ := by
      ext p
      simp only [mem_filter,notMem_empty,iff_false]
      rintro ⟨hp,rfl⟩
      exact hn (hs p hp).2.1
    simp [he]
end SignedReflection.Reciprocal.Micro.Joint.Ext
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
open Finset Real
variable {a : Data} {p x u j k t i : ℕ} {l : List ℕ}
set_option maxHeartbeats 1700000 in
lemma exact_bin (hp : p.Prime) (hk : k < 1023)
    (hl : S < p*flo k) (hu : p*(flo (k+1)+1) ≤ S) : bin p = k := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hl' : (S:ℝ) < p*flo k := by exact_mod_cast hl
  have hu' : (p:ℝ)*(↑(flo (k+1)+1:ℕ):ℝ) ≤ S := by exact_mod_cast hu
  have hl₁ : 1 < (p:ℝ)*exp (-((k:ℝ)/64)) :=
    lt_of_lt_of_le (by rw [←mul_div_assoc,lt_div_iff₀ S_pos];linarith only [hl'])
      (mul_le_mul_of_nonneg_left (flo_le (k:=k) (by omega)).1 hp'.le)
  have hu₁ : (p:ℝ)*exp (-((↑(k+1:ℕ):ℝ)/64)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (flo_le (k:=k+1) (by omega)).2 hp'.le).trans
      (by rw [←mul_div_assoc,div_le_iff₀ S_pos];linarith only [hu'])
  rw [exp_neg,←div_eq_mul_inv,one_lt_div (exp_pos _),←lt_log_iff_exp_lt hp'] at hl₁
  rw [exp_neg,←div_eq_mul_inv,div_le_one (exp_pos _),←log_le_iff_le_exp hp'] at hu₁
  push_cast at hu₁
  have ha : k < bin p+1 := by exact_mod_cast (show (k:ℝ) < bin p+1 by linarith [bin_log hp])
  have hb : bin p < k+1 := by exact_mod_cast (show (bin p:ℝ) < k+1 by linarith [bin_log hp])
  omega
lemma large_prime (hp : 1024 < p) (hp' : p < 1048576) (hg : Nat.gcd p (Nat.factorial 1024) = 1) :
    p.Prime := by
  by_contra hn
  have hf := Nat.minFac_prime (by omega : p ≠ 1)
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have hu : p.minFac ≤ 1024 := by
    by_contra! hh
    nlinarith
  have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial hf.pos hu)
  rw [hg,Nat.dvd_one] at hd
  exact hf.ne_one hd
def ValidAt (a : Data) (u j lo p : ℕ) :=
  lo < p ∧ p.Prime ∧ cls p = j ∧ p % 11 = u+1 ∧ a.y ≤ bin p ∧ bin p < a.top
def draws (l : List ℕ) := (l.map primeOf).toFinset
theorem check_spec {lo : ℕ} (hc : check a u j lo l = true) :
    (∀ p ∈ draws l, ValidAt a u j lo p) ∧
    charge a l = ∑ p ∈ draws l, E / p * R ^ (bin p-a.y) := by
  induction l generalizing lo with
  | nil => simp [draws,charge]
  | cons x l ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hl,hv⟩,hc⟩ := hc
    simp only [valid,decide_eq_true_eq] at hv
    obtain ⟨hp,hg,hj,hu,h₁,h₂,hm,ha,hb⟩ := hv
    have hp := large_prime hp (Nat.mod_lt x (by decide)) hg
    have hk := exact_bin hp hm ha hb
    obtain ⟨hi,he⟩ := ih hc
    have hnot : primeOf x ∉ draws l :=
      fun h => lt_irrefl _ (hi _ h).1
    rw [show draws (x::l) = insert (primeOf x) (draws l) by simp [draws]]
    refine ⟨?_,by rw [sum_insert hnot,hk,charge,he]⟩
    intro p h
    rcases mem_insert.mp h with rfl|h
    · exact ⟨hl,hp,hj,hu,hk.symm ▸ h₁,hk.symm ▸ h₂⟩
    exact ⟨hl.trans (hi p h).1,(hi p h).2⟩
def claims (a : Data) (u j : ℕ) := draws (a.tickets u j)
def refund (a : Data) (t u : ℕ) :=
  vec 1 (fun j => if pass t j then charge a (a.tickets u j) else 0) 105
def award (a : Data) (t u : ℕ) := ((range 105).filter (fun j => pass t j)).biUnion (claims a u)
variable (h : Sound a)
include h
lemma ticket_spec (hu : u < 10) (hj : j < 105) :
    (∀ p ∈ claims a u j, ValidAt a u j 0 p) ∧
    charge a (a.tickets u j) = ∑ p ∈ claims a u j, E / p * R ^ (bin p-a.y) :=
  check_spec (h.checked ⟨u,hu⟩ ⟨j,hj⟩)
lemma award_spec (hu : u < 10) (hp : p ∈ award a t u) :
    p.Prime ∧ pass t (cls p) ∧ p % 11 = u+1 ∧ a.y ≤ bin p ∧ bin p < a.top := by
  obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
  obtain ⟨hj,ht⟩ := mem_filter.mp hj
  obtain ⟨_,hp',he,h⟩ := (ticket_spec h hu (mem_range.mp hj)).1 p hp
  exact ⟨hp',he.symm ▸ ht,h⟩
def debit (a : Data) (t u i : ℕ) := ∑ p ∈ group (award a t u) a.y i, E / p
theorem refund_eq (t : ℕ) (hu : u < 10) :
    refund a t u = vec R (debit a t u) a.len := by
  have ha : ∀ p ∈ award a t u, bin p - a.y ∈ range a.len :=
    fun p hp => mem_range.mpr (by have := award_spec h hu hp; unfold Data.len; omega)
  have hb : refund a t u = ∑ p ∈ award a t u, E / p * R^(bin p-a.y) := by
    rw [refund,vec_one,←sum_filter,award,sum_biUnion]
    · refine sum_congr rfl (fun j hj => ?_)
      exact (ticket_spec h hu (mem_range.mp (mem_filter.mp hj).1)).2
    · intro a₁ ha b hb hn
      have hi := mem_range.mp (mem_filter.mp ha).1
      have hj := mem_range.mp (mem_filter.mp hb).1
      exact disjoint_left.mpr fun p hp hq => hn
        (((ticket_spec h hu hi).1 p hp).2.2.1.symm.trans ((ticket_spec h hu hj).1 p hq).2.2.1)
  rw [hb,←sum_fiberwise_of_maps_to ha,vec_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [debit,group,sum_mul]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
def net (a : Data) (t u i : ℕ) := masked a t i - debit a t u i
set_option maxHeartbeats 1800000 in
lemma paid_less (hu : u < 10) (hi : i < a.len)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ bin p = a.y+i ∧ pass t (cls p) ∧ p % 11 ≠ u+1) :
    (∑ p ∈ s, 1/(p:ℝ)) * (E:ℝ) + (debit a t u i:ℝ) ≤ (masked a t i:ℝ) := by
  let A := group (award a t u) a.y i
  have ha (p : ℕ) (hp : p ∈ A) :
      p.Prime ∧ bin p=a.y+i ∧ pass t (cls p) ∧ p % 11=u+1 := by
    obtain ⟨hp,hb⟩ := mem_filter.mp hp
    obtain ⟨hp,ht,hc,hb',_⟩ := award_spec h hu hp
    exact ⟨hp,by omega,ht,hc⟩
  have hd : Disjoint s A := disjoint_left.mpr fun p hp hq =>
    (hs p hp).2.2.2 (ha p hq).2.2.2
  have hb : ∑ p ∈ s ∪ A, 1/(p:ℝ) ≤ (masked a t i:ℝ)/E := by
    apply masked_bound h hi
    intro p hp
    rcases mem_union.mp hp with h | h
    · obtain ⟨hp,he,ht,_⟩ := hs p h
      exact ⟨hp,ht,he⟩
    · obtain ⟨hp,he,ht,_⟩ := ha p h
      exact ⟨hp,ht,he⟩
  rw [sum_union hd,le_div_iff₀ E_pos,add_mul] at hb
  refine le_trans (add_le_add le_rfl ?_) hb
  rw [debit,Nat.cast_sum,sum_mul]
  refine sum_le_sum fun p hp => ?_
  have hv := (ha p hp).1.pos
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self E p
lemma debit_le (hu : u < 10) (hi : i < a.len) : debit a t u i ≤ masked a t i := by
  have he := paid_less (t:=t) h hu hi ∅ (by simp)
  rw [sum_empty,zero_mul,zero_add] at he
  exact Nat.cast_le.mp he
theorem after_refund (t : ℕ) (hu : u < 10) :
    shifted a t - refund a t u = vec R (net a t u) a.len ∧
    vec 1 (net a t u) a.len ≤ 20000000000 := by
  have he := shifted_spec h t
  constructor
  · rw [he.1,refund_eq h t hu,vec_sum,vec_sum,vec_sum]
    refine Nat.sub_eq_of_eq_add ?_
    rw [←sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [net,←Nat.add_mul,Nat.sub_add_cancel (debit_le h hu (mem_range.mp hi))]
  · refine le_trans ?_ he.2
    rw [vec_one,vec_one]
    exact sum_le_sum fun _ _ => Nat.sub_le _ _
end SignedReflection.Reciprocal.Micro.Joint.Ext
end
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
open Finset
variable {a : Data} {t u w j k n : ℕ}
def packet (a : Data) (w t u : ℕ) := (shifted a t-refund a t u) * vec R (lane32 w) 128
def pool (a : Data) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Cmp.greatest a.width (f n) (pool a f n)
def curve (a : Data) (w t : ℕ) := Cmp.trim a.width (Cmp.peak a.width (pool a (packet a w t) 10) 5)
variable (ha : Sound a)
include ha
theorem packet_limit (hu : u < 10) (t : ℕ) (w : ℕ) :
    Cmp.Limited a.width limit (packet a w t u) := by
  have hs := after_refund ha t hu
  have hc := Nat.mul_le_mul hs.2 (win_cap w)
  intro i _
  unfold packet
  rw [hs.1]
  change atN R _ _ ≤ _
  rw [vec_prod (by decide : 0 < R) _ _ _ _ _ (hc.trans_lt (by decide : limit < R))]
  apply le_trans _ hc
  rw [vec_one,vec_one,sum_mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split <;> simp
theorem packet_eq (hu : u < 10) (t : ℕ)
    (hz : lane32 w 0 = 0) (k : ℕ) :
    Cmp.lane (packet a w t u) k =
      ∑ i ∈ range a.len, net a t u i * W w (k-i) := by
  have hs := after_refund ha t hu
  have hc := Nat.mul_le_mul hs.2 (win_cap w)
  rw [packet,hs.1,conv_lane _ _ _ _ _ hz (hc.trans_lt (by decide : limit < R))]
  rfl
theorem packet_zero (hu : u < 10) (t : ℕ)
    (hz : lane32 w 0 = 0) : Cmp.lane (packet a w t u) 0 = 0 := by
  rw [packet_eq ha hu t hz]
  simp [W,cutoff,hz]
theorem pool_bound (t : ℕ) (hn : n ≤ 10) (w : ℕ) :
    Cmp.Limited a.width limit (pool a (packet a w t) n) := by
  induction n with
  | zero => simp [pool,Cmp.Limited,Cmp.lane]
  | succ n ih =>
    have hp := packet_limit ha (by omega : n < 10) t w
    have hs := ih (by omega)
    intro i hi
    rw [pool,Cmp.greatest_eq (hp.small (by decide)) (hs.small (by decide)) hi]
    exact max_le (hp _ hi) (hs _ hi)
theorem pool_zero (t : ℕ) (hn : n ≤ 10) (hz : lane32 w 0 = 0) :
    Cmp.lane (pool a (packet a w t) n) 0 = 0 := by
  induction n with
  | zero => simp [pool,Cmp.lane]
  | succ n ih =>
    have hp := packet_limit ha (by omega : n < 10) t w
    have hs := pool_bound ha t (by omega : n ≤ 10) w
    rw [pool,Cmp.greatest_eq (hp.small (by decide)) (hs.small (by decide)) ha.width.1,
      packet_zero ha (by omega) t hz,ih (by omega),max_self]
theorem pool_le (t : ℕ) (hn : n ≤ 10) (hu : u < n) (hk : k < a.width) (w : ℕ) :
    Cmp.lane (packet a w t u) k ≤ Cmp.lane (pool a (packet a w t) n) k := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hp := packet_limit ha (by omega : n < 10) t w
    have hs := pool_bound ha t (by omega : n ≤ 10) w
    rw [pool,Cmp.greatest_eq (hp.small (by decide)) (hs.small (by decide)) hk]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hu) with h|h
    · rw [h]
      exact le_max_left _ _
    exact (ih (by omega) h).trans (le_max_right _ _)
theorem curve_limit (t : ℕ) (w : ℕ) :
    Cmp.Limited a.width small (curve a w t) :=
  Cmp.trim_le (Cmp.peak_bound (pool_bound ha t (le_refl 10) w) (by decide) 5) (by decide)
theorem curve_zero (t : ℕ) (hz : lane32 w 0 = 0) :
    Cmp.lane (curve a w t) 0 = 0 := by
  have h := pool_bound ha t (le_refl 10) w
  have hs := (Cmp.peak_bound h (by decide) 5).small (by decide)
  rw [curve,Cmp.trim_eq hs ha.width.1,
    Cmp.peak_zero h (by decide) ha.width.1 (pool_zero ha t (le_refl 10) hz)]
  decide
theorem curve_spec (hu : u < 10) (t : ℕ)
    (hz : lane32 w 0 = 0) (hk : k < a.width) (hj : j ≤ 5) :
    (∑ i ∈ range a.len, net a t u i * W w (k-j-i)) ≤
      Cmp.lane (curve a w t) k * Cmp.unit := by
  rw [← packet_eq ha hu t hz]
  by_cases hj' : j ≤ k
  · have h := pool_bound ha t (le_refl 10) w
    have hs := (Cmp.peak_bound h (by decide) 5).small (by decide)
    exact (pool_le ha t (le_refl 10) hu (by omega : k-j < a.width) w).trans
        ((Cmp.peak_lower h (by decide) hk hj hj').trans (Cmp.trim_lo hs hk))
  rw [Nat.sub_eq_zero_of_le (by omega : k ≤ j),packet_zero ha hu t hz]
  exact Nat.zero_le _
end SignedReflection.Reciprocal.Micro.Joint.Ext
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
open Finset
variable {a : Data} {w n H N q r i j k t u : ℕ}
theorem lane_sum {f : ℕ → ℕ} {D : ℕ}
    (hf : ∀ j < n, ∀ k < D, Cmp.lane (f j) k ≤ singleCap)
    (hn : n ≤ 105) (hk : k < D) :
    Cmp.lane (vec 1 f n) k = ∑ j ∈ range n, Cmp.lane (f j) k ∧
    Cmp.lane (vec 1 f n) k ≤ n*singleCap := by
  induction n generalizing k with
  | zero => simp [vec,Cmp.lane]
  | succ n ih =>
    have hh : ∀ {i : ℕ}, i < D → Cmp.lane (vec 1 f n) i =
        ∑ j ∈ range n, Cmp.lane (f j) i ∧ Cmp.lane (vec 1 f n) i ≤ n*singleCap :=
      fun {_} hi => ih (fun j hj => hf j (by omega)) (by omega) hi
    have hu : ∀ i < D, Cmp.lane (vec 1 f n) i + Cmp.lane (f n) i < Cmp.B := by
      intro i hi
      have h := Nat.add_le_add (hh hi).2 (hf n (by omega) i hi)
      rw [← Nat.succ_mul] at h
      exact (h.trans (Nat.mul_le_mul_right _ hn)).trans_lt (by decide)
    rw [vec,one_pow,mul_one,Cmp.lane_add hk hu,sum_range_succ,Nat.succ_mul]
    exact ⟨by rw [(hh hk).1],Nat.add_le_add (hh hk).2 (hf n (by omega) _ hk)⟩
theorem clipped (x w : ℕ) : Cmp.clip w x = vec R (Cmp.lane x) w := by
  change _ = vec R (atN R x) w
  rw [vec_read,Cmp.clip,Nat.shiftLeft_eq,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod,Nat.pow_mul]
  rfl
def jointAtom (a : Data) (w t j : ℕ) := stripAt a j * Cmp.clip a.width (curve a w (turn t j))
theorem term_eq (hv : Sound a)  (hj : j < 105)
    (hz : lane32 w 0 = 0) (hk : k < a.width) (t : ℕ) :
    Cmp.lane (jointAtom a w t j) k =
      ∑ i ∈ range a.len, prices a j i * Cmp.lane (curve a w (turn t j)) (k-i) := by
  let x := curve a w (turn t j)
  have hx : Cmp.Limited a.width small x := curve_limit hv (turn t j) w
  have ha : vec 1 (Cmp.lane x) a.width ≤ a.width * small := by
    rw [vec_one]
    exact (sum_le_sum (s:=range a.width) (fun i hi => hx i (mem_range.mp hi))).trans
      (by simp)
  have hb := Nat.mul_le_mul (funds hv hj) ha
  rw [jointAtom,stripAt,clipped,conv_lane _ _ _ _ _ (curve_zero hv (turn t j) hz)
    (hb.trans_lt ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right small hv.width.2)).trans_lt
      (by decide : 20000000000 * (1024 * small) < R)))]
  exact sum_congr rfl fun i _ => by rw [cutoff,ite_eq_left (by omega)]
theorem atom_bound (hv : Sound a)  (hj : j < 105)
    (hz : lane32 w 0 = 0) (hk : k < a.width) (t : ℕ) :
    Cmp.lane (jointAtom a w t j) k ≤ singleCap := by
  rw [term_eq hv hj hz hk]
  refine le_trans ?_ (Nat.mul_le_mul_right small (funds hv hj))
  rw [vec_one,sum_mul]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _
    (curve_limit hv (turn t j) w _ (by omega))
def joint (a : Data) (w t : ℕ) := vec 1 (jointAtom a w t) 105
theorem joint_eq (hv : Sound a)
    (hz : lane32 w 0 = 0) (hk : k < a.width) (t : ℕ) :
    Cmp.lane (joint a w t) k =
      ∑ j ∈ range 105, ∑ i ∈ range a.len,
        prices a j i * Cmp.lane (curve a w (turn t j)) (k-i) := by
  rw [joint,(lane_sum (fun _ hj _ hi => atom_bound hv hj hz hi t) le_rfl hk).1]
  exact sum_congr rfl fun _ hj => term_eq hv (mem_range.mp hj) hz hk t
theorem joint_cap (hv : Sound a)
    (hz : lane32 w 0 = 0) (hk : k < a.width) (t : ℕ) :
    Cmp.lane (joint a w t) k * 15 < Cmp.guard :=
  (Nat.mul_le_mul_right 15 (lane_sum
    (f:=jointAtom a w t) (fun _ hj _ hi => atom_bound hv hj hz hi t) le_rfl hk).2).trans_lt
    (by decide)
structure Sieve (a : Data) (w n H : ℕ) : Prop where
  sound : Sound a
  len : n ≤ a.width
  zero : lane32 w 0 = 0
  cap : vec 1 (atN R H) n * 48 < Cmp.guard
  bound : ∀ t : Fin 105, Cmp.below n (joint a w t.val * 15) (H * score t.val) = true
theorem Sieve.spec (h : Sieve a w n H) (ht : t < 105) (hk : k < n) :
    Cmp.lane (joint a w t) k * 15 ≤ atN R H k * score t := by
  have hp : ∀ i < n, Cmp.lane (joint a w t) i * 15 < Cmp.guard :=
    fun _ hi => joint_cap h.sound h.zero (hi.trans_le h.len) t
  have hs : ∀ i < n, Cmp.lane H i * score t < Cmp.guard := fun _ hi =>
    (Nat.mul_le_mul (sum_cap (atN R H) hi) (score_range t).2).trans_lt h.cap
  have hx : Cmp.Small n (joint a w t * 15) := by
    intro u hu
    rw [Cmp.lane_mul hu (fun i hi => (hp i hi).trans Cmp.guard_lt)]
    exact hp _ hu
  have hy : Cmp.Small n (H * score t) := by
    intro u hu
    rw [Cmp.lane_mul hu (fun i hi => (hs i hi).trans Cmp.guard_lt)]
    exact hs _ hu
  have he := Cmp.below_spec hx hy (h.bound ⟨t,ht⟩) hk
  rw [Cmp.lane_mul hk (fun i hi => (hp i hi).trans Cmp.guard_lt),
    Cmp.lane_mul hk (fun i hi => (hs i hi).trans Cmp.guard_lt)] at he
  exact he
theorem Sieve.outer (h : Sieve a w n H) (ht : t < 105) (hk : k < n) (s : Finset ℕ)
    (hs : ∀ r ∈ s, r.Prime ∧ a.y ≤ bin r ∧ bin r < a.top) :
    (∑ r ∈ s, 1/(r:ℝ) * (Cmp.lane (curve a w (turn t (cls r))) (k-(bin r-a.y)):ℝ)) ≤
      1/(E:ℝ) * ((score t:ℝ)/15 * atN R H k) := by
  have he := h.spec ht hk
  have hc : (Cmp.lane (joint a w t) k:ℝ) * 15 ≤ (atN R H k:ℝ) * score t := by
    exact_mod_cast he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show (Cmp.lane (joint a w t) k:ℝ) ≤ (score t:ℝ)/15 * atN R H k by linarith only [hc])
    (by positivity : (0:ℝ) ≤ 1/(E:ℝ)))
  rw [joint_eq h.sound h.zero (hk.trans_le h.len),Nat.cast_sum,mul_sum,
    ←sum_fiberwise_of_maps_to (t:=range 105) (g:=cls)
      (fun r _ => mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 105)))]
  refine sum_le_sum fun j hj => ?_
  let A := s.filter fun r => cls r = j
  have hA (r : ℕ) (hr : r ∈ A) := hs r (mem_filter.mp hr).1
  have hm : ∀ r ∈ A, bin r-a.y ∈ range a.len :=
    fun r hr => mem_range.mpr (by have := hA r hr; unfold Data.len; omega)
  rw [Nat.cast_sum,mul_sum,
    ←sum_fiberwise_of_maps_to (t:=range a.len) (g:=fun r => bin r-a.y) hm]
  refine sum_le_sum fun i hi => ?_
  let U := A.filter fun r => bin r-a.y=i
  have hu (r : ℕ) (hr : r ∈ U) : r.Prime ∧ cls r = j ∧ bin r=a.y+i := by
    obtain ⟨hr,he⟩ := mem_filter.mp hr
    exact ⟨(hA r hr).1,(mem_filter.mp hr).2,by have := hA r hr; omega⟩
  have hb : ∑ r ∈ U, 1/(r:ℝ) ≤ (prices a j i:ℝ)/E := by
    apply h.sound.band i (mem_range.mp hi) j
    intro r hr
    obtain ⟨hp,he,hb⟩ := hu r hr
    rw [←hb]
    exact ⟨hp,he,bin_exp hp⟩
  rw [Nat.cast_mul,←mul_assoc,one_div,inv_mul_eq_div]
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun r hr => ?_
  rw [(hu r hr).2.1,(mem_filter.mp hr).2]
theorem Sieve.inner (hu' : u < 10) (h : Sieve a w n H) (hk : k < a.width) (hj : j ≤ 5)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ a.y ≤ bin p ∧ bin p < a.top ∧ pass t (cls p) ∧ p % 11 ≠ u+1) :
    (∑ p ∈ s, 1/(p:ℝ) * (W w (k-j-(bin p-a.y)):ℝ)) ≤
      (Cmp.unit:ℝ) / E * Cmp.lane (curve a w t) k := by
  have he := curve_spec h.sound hu' t h.zero hk hj
  have hg : (∑ i ∈ range a.len, (net a t u i:ℝ) * W w (k-j-i)) ≤
      (Cmp.lane (curve a w t) k:ℝ) * Cmp.unit := by exact_mod_cast he
  have hp := E_pos
  rw [div_mul_eq_mul_div,mul_comm (Cmp.unit:ℝ)]
  refine le_trans ?_ (div_le_div_of_nonneg_right hg hp.le)
  rw [sum_div,←sum_fiberwise_of_maps_to (t:=range a.len) (g:=fun p => bin p-a.y)
    (fun p h => mem_range.mpr (by have := hs p h; unfold Data.len; omega))]
  refine sum_le_sum fun i hi => ?_
  let U := group s a.y i
  have hu (p : ℕ) (hp : p ∈ U) : p.Prime ∧ bin p = a.y+i ∧ pass t (cls p) ∧ p % 11 ≠ u+1 := by
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hp,hy,-,hp'⟩ := hs p hp
    exact ⟨hp,by omega,hp'⟩
  have hb : ∑ p ∈ U, 1/(p:ℝ) ≤ (net a t u i:ℝ)/E := by
    have he := paid_less h.sound hu' (mem_range.mp hi) U hu
    rw [le_div_iff₀ E_pos,net,Nat.cast_sub (debit_le h.sound hu' (mem_range.mp hi))]
    linarith only [he]
  rw [←div_mul_eq_mul_div]
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
  rw [sum_mul]
  exact sum_le_sum fun p hp => by rw [(mem_filter.mp hp).2]
end SignedReflection.Reciprocal.Micro.Joint.Ext
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Multi
open Finset Ext
structure Grid extends Data where
  cards : ℕ → ℕ → List ℕ
instance : Coe Grid Data := ⟨Grid.toData⟩
def Checked (a : Grid) := ∀ c : Fin 120, ∀ j : Fin 105,
  (check a (c.val % 10) j.val 0 (a.cards c.val j.val) &&
    (a.cards c.val j.val).all (fun x => decide (primeOf x  %  13 = c.val/10+1))) = true
structure Sound (a : Grid) : Prop where
  base : Ext.Sound a.toData
  checked : Checked a
abbrev banned (u p : ℕ) := p % 11 = u % 10+1 ∨ p % 13 = u/10+1
abbrev share (u c : ℕ) := u % 10 = c % 10 ∨ u/10 = c/10
def remember (n : ℕ) (f : ℕ → ℕ) (c : ℕ) := ((List.range n).map f)[c]?.getD 0
lemma remember_eq (n : ℕ) (f : ℕ → ℕ) (c : ℕ) (hc : c < n) : remember n f c = f c := by
  rw [remember,List.getElem?_map,List.getElem?_eq_getElem (by simpa)]
  simp
def claims (a : Grid) (c j : ℕ) := draws (a.cards c j)
def bundle (a : Grid) (t c : ℕ) :=
  vec 1 (fun j => if pass t j then charge a (a.cards c j) else 0) 105
def atom (a : Grid) (t c : ℕ) := ((range 105).filter (fun j => pass t j)).biUnion (claims a c)
variable {a : Grid} {c p j t : ℕ} (h : Sound a)
include h
lemma ticket_spec (hc : c < 120) (hj : j < 105) :
    (∀ p ∈ claims a c j, ValidAt a (c % 10) j 0 p ∧ p % 13 = c/10+1) ∧
    charge a (a.cards c j) = ∑ p ∈ claims a c j, E / p * R ^ (bin p-a.y) := by
  have H := h.checked ⟨c,hc⟩ ⟨j,hj⟩
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at H
  obtain ⟨hv,he⟩ := check_spec H.1
  refine ⟨fun p hp => ⟨hv p hp,?_⟩,he⟩
  simp only [claims,draws,List.mem_toFinset,List.mem_map] at hp
  obtain ⟨x,hx,rfl⟩ := hp
  exact H.2 x hx
lemma atom_spec (hc : c < 120) (hp : p ∈ atom a t c) :
    p.Prime ∧ pass t (cls p) ∧ p % 11 = c % 10+1 ∧ p % 13 = c/10+1 ∧ a.y ≤ bin p ∧ bin p < a.top := by
  obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
  obtain ⟨hj,ht⟩ := mem_filter.mp hj
  obtain ⟨⟨_,hp',he,h₁,hb⟩,h₂⟩ := (ticket_spec h hc (mem_range.mp hj)).1 p hp
  exact ⟨hp',he.symm ▸ ht,h₁,h₂,hb⟩
theorem bundle_eq (t : ℕ) (hc : c < 120) :
    bundle a t c = ∑ p ∈ atom a t c, E / p * R^(bin p-a.y) := by
  rw [bundle,vec_one,←sum_filter,atom,sum_biUnion]
  · refine sum_congr rfl (fun j hj => ?_)
    exact (ticket_spec h hc (mem_range.mp (mem_filter.mp hj).1)).2
  · intro a₁ ha b hb hn
    have hi := mem_range.mp (mem_filter.mp ha).1
    have hj := mem_range.mp (mem_filter.mp hb).1
    exact disjoint_left.mpr fun p hp hq => hn
      (((ticket_spec h hc hi).1 p hp).1.2.2.1.symm.trans ((ticket_spec h hc hj).1 p hq).1.2.2.1)
end SignedReflection.Reciprocal.Micro.Joint.Multi
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Multi
open Finset Ext
variable {a : Grid} {p u t i : ℕ}
def refund (a : Grid) (t u : ℕ) :=
  vec 1 (fun c => if share u c then remember 120 (bundle a t) c else 0) 120
def award (a : Grid) (t u : ℕ) := ((range 120).filter (share u)).biUnion (atom a t)
def debit (a : Grid) (t u i : ℕ) := ∑ p ∈ group (award a t u) a.y i, E / p
variable (h : Sound a)
include h
lemma award_spec (hp : p ∈ award a t u) :
    p.Prime ∧ pass t (cls p) ∧ banned u p ∧ a.y ≤ bin p ∧ bin p < a.top := by
  obtain ⟨c,hc,hp⟩ := mem_biUnion.mp hp
  obtain ⟨hc,hs⟩ := mem_filter.mp hc
  obtain ⟨hp',ht,h₁,h₂,hb⟩ := atom_spec h (mem_range.mp hc) hp
  exact ⟨hp',ht,by unfold banned; unfold share at hs; omega,hb⟩
theorem refund_eq (t u : ℕ) :
    refund a t u = vec R (debit a t u) a.len := by
  have ha : ∀ p ∈ award a t u, bin p - a.y ∈ range a.len :=
    fun p hp => mem_range.mpr (by have := award_spec h hp; unfold Data.len; omega)
  have hb : refund a t u = ∑ p ∈ award a t u, E / p * R^(bin p-a.y) := by
    rw [refund,vec_one,←sum_filter,award,sum_biUnion]
    · refine sum_congr rfl (fun c hc => ?_)
      have hn := mem_range.mp (mem_filter.mp hc).1
      rw [remember_eq _ _ _ hn]
      exact bundle_eq h t hn
    · intro c hc d hd hn
      refine disjoint_left.mpr (fun p hp hq => hn ?_)
      have he := atom_spec h (mem_range.mp (mem_filter.mp hc).1) hp
      have hf := atom_spec h (mem_range.mp (mem_filter.mp hd).1) hq
      omega
  rw [hb,←sum_fiberwise_of_maps_to ha,vec_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [debit,group,sum_mul]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
def net (a : Grid) (t u i : ℕ) := Ext.masked a t i - debit a t u i
set_option maxHeartbeats 1800000 in
lemma paid_less (_hu : u < 120) (hi : i < a.len)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ bin p = a.y+i ∧ pass t (cls p) ∧ ¬banned u p) :
    (∑ p ∈ s, 1/(p:ℝ)) * (E:ℝ) + (debit a t u i:ℝ) ≤ (Ext.masked a t i:ℝ) := by
  let A := group (award a t u) a.y i
  have ha (p : ℕ) (hp : p ∈ A) :
      p.Prime ∧ bin p=a.y+i ∧ pass t (cls p) ∧ banned u p := by
    obtain ⟨hp,hb⟩ := mem_filter.mp hp
    obtain ⟨hp,ht,hc,hb',_⟩ := award_spec h hp
    exact ⟨hp,by omega,ht,hc⟩
  have hd : Disjoint s A := disjoint_left.mpr fun p hp hq =>
    (hs p hp).2.2.2 (ha p hq).2.2.2
  have hb : ∑ p ∈ s ∪ A, 1/(p:ℝ) ≤ (Ext.masked a t i:ℝ)/E := by
    apply Ext.masked_bound h.base hi
    intro p hp
    rcases mem_union.mp hp with h | h
    · obtain ⟨hp,he,ht,_⟩ := hs p h
      exact ⟨hp,ht,he⟩
    · obtain ⟨hp,he,ht,_⟩ := ha p h
      exact ⟨hp,ht,he⟩
  rw [sum_union hd,le_div_iff₀ E_pos,add_mul] at hb
  refine le_trans (add_le_add le_rfl ?_) hb
  rw [debit,Nat.cast_sum,sum_mul]
  refine sum_le_sum fun p hp => ?_
  have hv := (ha p hp).1.pos
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self E p
lemma debit_le (hu : u < 120) (hi : i < a.len) : debit a t u i ≤ Ext.masked a t i := by
  have he := paid_less (t:=t) h hu hi ∅ (by simp)
  rw [sum_empty,zero_mul,zero_add] at he
  exact Nat.cast_le.mp he
theorem after_refund (t : ℕ) (hu : u < 120) :
    Ext.shifted a t - refund a t u = vec R (net a t u) a.len ∧
    vec 1 (net a t u) a.len ≤ 20000000000 := by
  have he := Ext.shifted_spec h.base t
  constructor
  · rw [he.1,refund_eq h t u,vec_sum,vec_sum,vec_sum]
    refine Nat.sub_eq_of_eq_add ?_
    rw [←sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [net,←Nat.add_mul,Nat.sub_add_cancel (debit_le h hu (mem_range.mp hi))]
  · refine le_trans ?_ he.2
    rw [vec_one,vec_one]
    exact sum_le_sum fun _ _ => Nat.sub_le _ _
end SignedReflection.Reciprocal.Micro.Joint.Multi
end
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Multi
open Finset Ext
variable {a : Grid} {t u w j k n : ℕ}
def packet (a : Grid) (w t u : ℕ) := (Ext.shifted a t-refund a t u) * vec R (lane32 w) 128
def pool (a : Grid) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Cmp.greatest a.width (f n) (pool a f n)
def curve (a : Grid) (w t : ℕ) := Cmp.trim a.width (Cmp.peak a.width (pool a (packet a w t) 120) 5)
variable (ha : Sound a)
include ha
theorem packet_limit (hu : u < 120) (t : ℕ) (w : ℕ) :
    Cmp.Limited a.width limit (packet a w t u) := by
  have hs := after_refund ha t hu
  have hc := Nat.mul_le_mul hs.2 (win_cap w)
  intro i _
  unfold packet
  rw [hs.1]
  change atN R _ _ ≤ _
  rw [vec_prod (by decide : 0 < R) _ _ _ _ _ (hc.trans_lt (by decide : limit < R))]
  apply le_trans _ hc
  rw [vec_one,vec_one,sum_mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split <;> simp
theorem packet_eq (hu : u < 120) (t : ℕ)
    (hz : lane32 w 0 = 0) (k : ℕ) :
    Cmp.lane (packet a w t u) k =
      ∑ i ∈ range a.len, net a t u i * W w (k-i) := by
  have hs := after_refund ha t hu
  have hc := Nat.mul_le_mul hs.2 (win_cap w)
  rw [packet,hs.1,conv_lane _ _ _ _ _ hz (hc.trans_lt (by decide : limit < R))]
  rfl
theorem packet_zero (hu : u < 120) (t : ℕ)
    (hz : lane32 w 0 = 0) : Cmp.lane (packet a w t u) 0 = 0 := by
  rw [packet_eq ha hu t hz]
  simp [W,cutoff,hz]
theorem pool_bound (t : ℕ) (hn : n ≤ 120) (w : ℕ) :
    Cmp.Limited a.width limit (pool a (packet a w t) n) := by
  induction n with
  | zero => simp [pool,Cmp.Limited,Cmp.lane]
  | succ n ih =>
    have hp := packet_limit ha (by omega : n < 120) t w
    have hs := ih (by omega)
    intro i hi
    rw [pool,Cmp.greatest_eq (hp.small (by decide)) (hs.small (by decide)) hi]
    exact max_le (hp _ hi) (hs _ hi)
theorem pool_zero (t : ℕ) (hn : n ≤ 120) (hz : lane32 w 0 = 0) :
    Cmp.lane (pool a (packet a w t) n) 0 = 0 := by
  induction n with
  | zero => simp [pool,Cmp.lane]
  | succ n ih =>
    have hp := packet_limit ha (by omega : n < 120) t w
    have hs := pool_bound ha t (by omega : n ≤ 120) w
    rw [pool,Cmp.greatest_eq (hp.small (by decide)) (hs.small (by decide)) ha.base.width.1,
      packet_zero ha (by omega) t hz,ih (by omega),max_self]
theorem pool_le (t : ℕ) (hn : n ≤ 120) (hu : u < n) (hk : k < a.width) (w : ℕ) :
    Cmp.lane (packet a w t u) k ≤ Cmp.lane (pool a (packet a w t) n) k := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hp := packet_limit ha (by omega : n < 120) t w
    have hs := pool_bound ha t (by omega : n ≤ 120) w
    rw [pool,Cmp.greatest_eq (hp.small (by decide)) (hs.small (by decide)) hk]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hu) with h|h
    · rw [h]
      exact le_max_left _ _
    exact (ih (by omega) h).trans (le_max_right _ _)
theorem curve_limit (t : ℕ) (w : ℕ) :
    Cmp.Limited a.width small (curve a w t) :=
  Cmp.trim_le (Cmp.peak_bound (pool_bound ha t (le_refl 120) w) (by decide) 5) (by decide)
theorem curve_zero (t : ℕ) (hz : lane32 w 0 = 0) :
    Cmp.lane (curve a w t) 0 = 0 := by
  have h := pool_bound ha t (le_refl 120) w
  have hs := (Cmp.peak_bound h (by decide) 5).small (by decide)
  rw [curve,Cmp.trim_eq hs ha.base.width.1,
    Cmp.peak_zero h (by decide) ha.base.width.1 (pool_zero ha t (le_refl 120) hz)]
  decide
theorem curve_spec (hu : u < 120) (t : ℕ)
    (hz : lane32 w 0 = 0) (hk : k < a.width) (hj : j ≤ 5) :
    (∑ i ∈ range a.len, net a t u i * W w (k-j-i)) ≤
      Cmp.lane (curve a w t) k * Cmp.unit := by
  rw [← packet_eq ha hu t hz]
  by_cases hj' : j ≤ k
  · have h := pool_bound ha t (le_refl 120) w
    have hs := (Cmp.peak_bound h (by decide) 5).small (by decide)
    exact (pool_le ha t (le_refl 120) hu (by omega : k-j < a.width) w).trans
        ((Cmp.peak_lower h (by decide) hk hj hj').trans (Cmp.trim_lo hs hk))
  rw [Nat.sub_eq_zero_of_le (by omega : k ≤ j),packet_zero ha hu t hz]
  exact Nat.zero_le _
end SignedReflection.Reciprocal.Micro.Joint.Multi
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Multi.Third
open Finset
open Ext (charge primeOf binOf exact_bin large_prime draws)
structure Book extends Grid where
  extra : ℕ → ℕ → List ℕ
instance : Coe Book Grid := ⟨Book.toGrid⟩
def valid (a : Book) (u j x : ℕ) : Bool :=
  let p := primeOf x
  let k := binOf x
  decide (1024 < p ∧ Nat.gcd p (Nat.factorial 1024) = 1 ∧ cls p = j ∧ p % 17 = u+1 ∧
    a.y ≤ k ∧ k < a.top ∧ k < 1023 ∧ S < p*flo k ∧ p*(flo (k+1)+1) ≤ S)
def check (a : Book) (u j lo : ℕ) : List ℕ → Bool
  | [] => true
  | x :: l => decide (lo < primeOf x) && valid a u j x && check a u j (primeOf x) l
def Checked (a : Book) : Prop :=
  ∀ u : Fin 16, ∀ j : Fin 105, check a u.val j.val 0 (a.extra u.val j.val) = true
structure Sound (a : Book) : Prop where
  base : Multi.Sound a.toGrid
  checked : Checked a
variable {a : Book} {u j c p t : ℕ} {l : List ℕ}
def ValidAt (a : Book) (u j lo p : ℕ) :=
  lo < p ∧ p.Prime ∧ cls p = j ∧ p % 17 = u+1 ∧ a.y ≤ bin p ∧ bin p < a.top
theorem check_spec {lo : ℕ} (hc : check a u j lo l = true) :
    (∀ p ∈ draws l, ValidAt a u j lo p) ∧
    charge a.toData l = ∑ p ∈ draws l, E / p * R ^ (bin p-a.y) := by
  induction l generalizing lo with
  | nil => simp [draws,charge]
  | cons x l ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hl,hv⟩,hc⟩ := hc
    simp only [valid,decide_eq_true_eq] at hv
    obtain ⟨hp,hg,hj,hu,h₁,h₂,hm,ha,hb⟩ := hv
    have hp := large_prime hp (Nat.mod_lt x (by decide)) hg
    have hk := exact_bin hp hm ha hb
    obtain ⟨hi,he⟩ := ih hc
    have hnot : primeOf x ∉ draws l :=
      fun h => lt_irrefl _ (hi _ h).1
    rw [show draws (x::l) = insert (primeOf x) (draws l) by simp [draws]]
    refine ⟨?_,by rw [sum_insert hnot,hk,charge,he]⟩
    intro p h
    rcases mem_insert.mp h with rfl|h
    · exact ⟨hl,hp,hj,hu,hk.symm ▸ h₁,hk.symm ▸ h₂⟩
    exact ⟨hl.trans (hi p h).1,(hi p h).2⟩
abbrev select (g p : ℕ) : Prop :=
  g=0 ∨ (g ≤ 10 ∧ p % 11=g) ∨ (10 < g ∧ p % 13=g-10)
def choices (a : Book) (u g j : ℕ) :=
  (a.extra u j).filter fun x => decide (select g (primeOf x))
def claims (a : Book) (u g j : ℕ) := draws (choices a u g j)
def atom (a : Book) (t u g : ℕ) :=
  ((range 105).filter (fun j => pass t j)).biUnion (claims a u g)
lemma refine_check {lo lo' g : ℕ} (hlo : lo' ≤ lo) (h : check a u j lo l = true) :
    check a u j lo' (l.filter fun x => decide (select g (primeOf x))) = true := by
  induction l generalizing lo lo' with
  | nil => rfl
  | cons z zs ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [List.filter_cons]
    split
    · simp only [check,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨hlo.trans_lt h.1.1,h.1.2⟩,ih le_rfl h.2⟩
    exact ih (hlo.trans h.1.1.le) h.2
lemma claim_iff {g : ℕ} :
    p ∈ claims a u g j ↔ p ∈ draws (a.extra u j) ∧ select g p := by
  simp only [claims,choices,draws,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨x,⟨hx,h⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,h⟩
  rintro ⟨⟨x,hx,rfl⟩,h⟩
  exact ⟨x,⟨hx,h⟩,rfl⟩
lemma atom_iff {g : ℕ} :
    p ∈ atom a t u g ↔ p ∈ atom a t u 0 ∧ select g p := by
  simp only [atom,mem_biUnion,claim_iff]
  constructor
  · rintro ⟨j,hj,hp,hs⟩
    exact ⟨⟨j,hj,hp,Or.inl rfl⟩,hs⟩
  rintro ⟨⟨j,hj,hp,_⟩,hs⟩
  exact ⟨j,hj,hp,hs⟩
variable (h : Sound a)
include h
lemma ticket_spec {g : ℕ} (hu : u < 16) (hj : j < 105) :
    (∀ p ∈ claims a u g j, ValidAt a u j 0 p) ∧
    charge a.toData (choices a u g j) = ∑ p ∈ claims a u g j, E / p * R ^ (bin p-a.y) :=
  check_spec (refine_check (g:=g) le_rfl (h.checked ⟨u,hu⟩ ⟨j,hj⟩))
lemma atom_spec {g : ℕ} (hu : u < 16) (hp : p ∈ atom a t u g) :
    p.Prime ∧ pass t (cls p) ∧ p % 17=u+1 ∧ a.y ≤ bin p ∧ bin p < a.top := by
  obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
  obtain ⟨hj,ht⟩ := mem_filter.mp hj
  obtain ⟨_,hp',he,h⟩ := (ticket_spec h hu (mem_range.mp hj)).1 p hp
  exact ⟨hp',he.symm ▸ ht,h⟩
end SignedReflection.Reciprocal.Micro.Joint.Multi.Third
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Multi.Third
open Finset
variable {a : Book} {t u g i k w : ℕ}
def tab (a : Book) (u g j : ℕ) := Ext.charge a.toData (choices a u g j)
def funds (a : Book) (t u g : ℕ) :=
  vec 1 (fun j => if pass t j then tab a u g j else 0) 105
def debit (a : Book) (t u g i : ℕ) := ∑ p ∈ group (atom a t u g) a.y i, E/p
def amount (a : Book) (w t u g : ℕ) := funds a t u g * vec R (lane32 w) 128
variable (h : Sound a)
include h
theorem funds_eq (t g : ℕ) (hu : u < 16) :
    funds a t u g = vec R (debit a t u g) a.len := by
  have ha : ∀ p ∈ atom a t u g, bin p - a.y ∈ range a.len :=
    fun p hp => mem_range.mpr (by have := atom_spec h hu hp; unfold Ext.Data.len; omega)
  have hb : funds a t u g = ∑ p ∈ atom a t u g, E / p * R^(bin p-a.y) := by
    rw [funds,vec_one,←sum_filter,atom,sum_biUnion]
    · refine sum_congr rfl (fun j hj => ?_)
      exact (ticket_spec (g:=g) h hu (mem_range.mp (mem_filter.mp hj).1)).2
    · intro a₁ ha b hb hn
      have hi := mem_range.mp (mem_filter.mp ha).1
      have hj := mem_range.mp (mem_filter.mp hb).1
      exact disjoint_left.mpr fun p hp hq => hn
        (((ticket_spec (g:=g) h hu hi).1 p hp).2.2.1.symm.trans
          ((ticket_spec (g:=g) h hu hj).1 p hq).2.2.1)
  rw [hb,←sum_fiberwise_of_maps_to ha,vec_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [debit,group,sum_mul]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
lemma debit_le (t g : ℕ) (hu : u < 16) (hi : i < a.len) :
    debit a t u g i ≤ Ext.masked a.toData t i := by
  let A := group (atom a t u g) a.y i
  have ha (p : ℕ) (hp : p ∈ A) : p.Prime ∧ pass t (cls p) ∧ bin p=a.y+i := by
    obtain ⟨hp,hb⟩ := mem_filter.mp hp
    obtain ⟨hp,ht,_,hb',_⟩ := atom_spec h hu hp
    exact ⟨hp,ht,by omega⟩
  have hb : (∑ p ∈ A, 1/(p:ℝ)) ≤ (Ext.masked a.toData t i:ℝ)/E :=
    Ext.masked_bound h.base.base hi A ha
  rw [le_div_iff₀ E_pos] at hb
  refine (Nat.cast_le (α:=ℝ)).mp (le_trans ?_ hb)
  rw [debit,Nat.cast_sum,sum_mul]
  refine sum_le_sum fun p hp => ?_
  have hv := (ha p hp).1.pos
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self E p
lemma debit_cap (t g : ℕ) (hu : u < 16) :
    vec 1 (debit a t u g) a.len ≤ 20000000000 := by
  refine le_trans ?_ (Ext.shifted_spec h.base.base t).2
  rw [vec_one,vec_one]
  exact sum_le_sum fun _ hi => debit_le h t g hu (mem_range.mp hi)
theorem amount_limit (hu : u < 16) (t g w : ℕ) :
    Cmp.Limited a.width limit (amount a w t u g) := by
  have hc := Nat.mul_le_mul (debit_cap h t g hu) (win_cap w)
  intro i _
  rw [amount,funds_eq h t g hu]
  change atN R _ _ ≤ _
  rw [vec_prod (by decide : 0 < R) _ _ _ _ _ (hc.trans_lt (by decide : limit < R))]
  apply le_trans _ hc
  rw [vec_one,vec_one,sum_mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split <;> simp
theorem amount_eq (hu : u < 16) (t g : ℕ)
    (hz : lane32 w 0 = 0) (k : ℕ) :
    Cmp.lane (amount a w t u g) k =
      ∑ p ∈ atom a t u g, E / p * W w (k-(bin p-a.y)) := by
  have hc := Nat.mul_le_mul (debit_cap h t g hu) (win_cap w)
  have ha : ∀ p ∈ atom a t u g, bin p - a.y ∈ range a.len :=
    fun p hp => mem_range.mpr (by have := atom_spec h hu hp; unfold Ext.Data.len; omega)
  rw [amount,funds_eq h t g hu,conv_lane _ _ _ _ _ hz
    (hc.trans_lt (by decide : limit < R)),←sum_fiberwise_of_maps_to ha]
  refine sum_congr rfl fun i _ => ?_
  change debit a t u g i * W w (k-i) = _
  rw [debit,group,sum_mul]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
theorem amount_zero (hu : u < 16) (t g : ℕ) (hz : lane32 w 0 = 0) :
    Cmp.lane (amount a w t u g) 0 = 0 := by
  rw [amount_eq h hu t g hz]
  simp [W,cutoff,hz]
end SignedReflection.Reciprocal.Micro.Joint.Multi.Third
end
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Multi.Third
open Finset
def diff (n x y : ℕ) := Cmp.clip n (Cmp.greatest n x y) - Cmp.clip n y
theorem diff_eq {n x y i : ℕ} (hx : Cmp.Small n x) (hy : Cmp.Small n y) (hi : i < n) :
    Cmp.lane (diff n x y) i = Cmp.lane x i - Cmp.lane y i := by
  have hxy : Cmp.clip n y ≤ Cmp.clip n (Cmp.greatest n x y) := by
    rw [Ext.clipped,Ext.clipped,vec_sum,vec_sum]
    refine sum_le_sum fun i hi => Nat.mul_le_mul_right _ ?_
    rw [Cmp.greatest_eq hx hy (mem_range.mp hi)]
    exact le_max_right _ _
  have hle (j : ℕ) (hj : j < n) :
      Cmp.lane (Cmp.clip n y) j ≤ Cmp.lane (Cmp.clip n (Cmp.greatest n x y)) j := by
    rw [Cmp.lane_clip hj,Cmp.lane_clip hj,Cmp.greatest_eq hx hy hj]
    exact le_max_right _ _
  rw [diff,Cmp.lane_sub hi hxy hle,Cmp.lane_clip hi,Cmp.lane_clip hi,Cmp.greatest_eq hx hy hi]
  omega
structure Raw (a : Book) (x : ℕ) : Prop where
  lim : Cmp.Limited a.width limit x
  zero : Cmp.lane x 0 = 0
variable {a : Book} {t u g i k w n : ℕ} {f : ℕ → ℕ}
lemma pool_spec (hw : 0 < a.width) (h : ∀ i < n, Raw a (f i)) :
    Raw a (Multi.pool a.toGrid f n) ∧
      ∀ j < n, ∀ i < a.width,
        Cmp.lane (f j) i ≤ Cmp.lane (Multi.pool a.toGrid f n) i := by
  induction n with
  | zero =>
    refine ⟨⟨?_,?_⟩,fun j hj => by omega⟩ <;> simp [Multi.pool,Cmp.Limited,Cmp.lane]
  | succ n ih =>
    obtain ⟨h₀,h₁⟩ := ih (fun i hi => h i (by omega))
    have hh := h n (by omega)
    have he (i : ℕ) (hi : i < a.width) :
        Cmp.lane (Multi.pool a.toGrid f (n+1)) i =
          max (Cmp.lane (f n) i) (Cmp.lane (Multi.pool a.toGrid f n) i) := by
      rw [Multi.pool,Cmp.greatest_eq (hh.lim.small (by decide)) (h₀.lim.small (by decide)) hi]
    refine ⟨⟨fun i hi => (he i hi).trans_le (max_le (hh.lim i hi) (h₀.lim i hi)),?_⟩,?_⟩
    · rw [he 0 hw,hh.zero,h₀.zero,max_self]
    intro j hj i hi
    rw [he i hi]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with he'|hl
    · rw [he']
      exact le_max_left _ _
    exact (h₁ j hl i hi).trans (le_max_right _ _)
def main (a : Book) (w t : ℕ) :=
  Multi.pool a.toGrid (Multi.packet a.toGrid w t) 120
def over11 (a : Book) (w t u : ℕ) :=
  Multi.pool a.toGrid (fun i => amount a w t u (i+1)) 10
def over13 (a : Book) (w t u : ℕ) :=
  Multi.pool a.toGrid (fun i => amount a w t u (i+11)) 12
def refund17 (a : Book) (w t u : ℕ) :=
  diff a.width (amount a w t u 0) (over11 a w t u + over13 a w t u)
def reduced (a : Book) (w t u : ℕ) :=
  diff a.width (main a w t) (refund17 a w t u)
def upper (a : Book) (w t : ℕ) := Multi.pool a.toGrid (reduced a w t) 16
def curve (a : Book) (w t : ℕ) := Cmp.trim a.width (Cmp.peak a.width (upper a w t) 6)
variable (h : Sound a) (hz : lane32 w 0 = 0)
include h hz
lemma raw_main (t : ℕ) : Raw a (main a w t) :=
  ⟨Multi.pool_bound h.base t (le_refl 120) w,Multi.pool_zero h.base t (le_refl 120) hz⟩
lemma raw_am (t g : ℕ) (hu : u < 16) : Raw a (amount a w t u g) :=
  ⟨amount_limit h hu t g w,amount_zero h hu t g hz⟩
lemma raw11 (t : ℕ) (hu : u < 16) :
    Raw a (over11 a w t u) ∧
      ∀ j < 10, ∀ i < a.width, Cmp.lane (amount a w t u (j+1)) i ≤ Cmp.lane (over11 a w t u) i :=
  pool_spec (f:=fun j => amount a w t u (j+1)) h.base.base.width.1
    (fun j _ => raw_am h hz t (j+1) hu)
lemma raw13 (t : ℕ) (hu : u < 16) :
    Raw a (over13 a w t u) ∧
      ∀ j < 12, ∀ i < a.width, Cmp.lane (amount a w t u (j+11)) i ≤ Cmp.lane (over13 a w t u) i :=
  pool_spec (f:=fun j => amount a w t u (j+11)) h.base.base.width.1
    (fun j _ => raw_am h hz t (j+11) hu)
lemma refund_eq (t : ℕ) (hu : u < 16) (hi : i < a.width) :
    Cmp.lane (refund17 a w t u) i =
      Cmp.lane (amount a w t u 0) i - (Cmp.lane (over11 a w t u) i + Cmp.lane (over13 a w t u) i) := by
  have he (j : ℕ) (hj : j < a.width) :
      Cmp.lane (over11 a w t u) j + Cmp.lane (over13 a w t u) j < Cmp.guard :=
    (Nat.add_le_add ((raw11 h hz t hu).1.lim j hj)
      ((raw13 h hz t hu).1.lim j hj)).trans_lt (by decide)
  have hc (j : ℕ) (hj : j < a.width) :
      Cmp.lane (over11 a w t u + over13 a w t u) j =
      Cmp.lane (over11 a w t u) j + Cmp.lane (over13 a w t u) j :=
    Cmp.lane_add hj (fun _ h => (he _ h).trans Cmp.guard_lt)
  have hy : Cmp.Small a.width (over11 a w t u + over13 a w t u) :=
    fun j hj => (hc j hj).trans_lt (he j hj)
  rw [refund17,diff_eq ((raw_am h hz t 0 hu).lim.small (by decide)) hy hi,hc i hi]
lemma reduced_eq (t : ℕ) (hu : u < 16) (hi : i < a.width) :
    Cmp.lane (reduced a w t u) i =
      Cmp.lane (main a w t) i - Cmp.lane (refund17 a w t u) i := by
  have hy : Cmp.Limited a.width limit (refund17 a w t u) := by
    intro j hj
    rw [refund_eq h hz t hu hj]
    exact (Nat.sub_le _ _).trans ((raw_am h hz t 0 hu).lim j hj)
  rw [reduced,diff_eq ((raw_main h hz t).lim.small (by decide)) (hy.small (by decide)) hi]
lemma raw_reduced (t : ℕ) (hu : u < 16) : Raw a (reduced a w t u) := by
  constructor
  · intro j hj
    rw [reduced_eq h hz t hu hj]
    exact (Nat.sub_le _ _).trans ((raw_main h hz t).lim j hj)
  rw [reduced_eq h hz t hu h.base.base.width.1,(raw_main h hz t).zero,Nat.zero_sub]
lemma raw_upper (t : ℕ) : Raw a (upper a w t) :=
  (pool_spec (f:=reduced a w t) h.base.base.width.1 (fun _ hu => raw_reduced h hz t hu)).1
lemma raw_upper_le (t : ℕ) (hu : u < 16) (hi : i < a.width) :
    Cmp.lane (reduced a w t u) i ≤ Cmp.lane (upper a w t) i :=
  (pool_spec (f:=reduced a w t) h.base.base.width.1 (fun _ hu => raw_reduced h hz t hu)).2 _ hu _ hi
theorem curve_limit (t : ℕ) :
    Cmp.Limited a.width small (curve a w t) :=
  Cmp.trim_le (Cmp.peak_bound (raw_upper h hz t).lim (by decide) 6) (by decide)
theorem curve_zero (t : ℕ) :
    Cmp.lane (curve a w t) 0 = 0 := by
  have hu := raw_upper h hz t
  have hs := (Cmp.peak_bound hu.lim (by decide) 6).small (by decide)
  rw [curve,Cmp.trim_eq hs h.base.base.width.1,
    Cmp.peak_zero hu.lim (by decide) h.base.base.width.1 hu.zero]
  decide
theorem curve_spec (t : ℕ) (hu : u < 16) (hk : k < a.width) (hj : i ≤ 6) :
    Cmp.lane (reduced a w t u) (k-i) ≤ Cmp.lane (curve a w t) k * Cmp.unit := by
  by_cases hj' : i ≤ k
  · have hw := raw_upper h hz t
    have hs := (Cmp.peak_bound hw.lim (by decide) 6).small (by decide)
    exact (raw_upper_le h hz t hu (by omega : k-i < a.width)).trans
      ((Cmp.peak_lower hw.lim (by decide) hk hj hj').trans (Cmp.trim_lo hs hk))
  rw [Nat.sub_eq_zero_of_le (by omega : k ≤ i),(raw_reduced h hz t hu).zero]
  exact Nat.zero_le _
end SignedReflection.Reciprocal.Micro.Joint.Multi.Third
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
open Finset Real
variable {p k : ℕ}
def low (k : ℕ) := flo (k/2) * flo (k-k/2)
def high (k : ℕ) := (flo (k/2)+1) * (flo (k-k/2)+1)
lemma split_approx (hk : k < 1024) :
    (low k:ℝ)/(S*S:ℝ) ≤ exp (-((k:ℝ)/64)) ∧
    exp (-((k:ℝ)/64)) ≤ (high k:ℝ)/(S*S:ℝ) := by
  obtain ⟨h₁,h₂⟩ := flo_le (k:=k/2) (by omega)
  obtain ⟨h₃,h₄⟩ := flo_le (k:=k-k/2) (by omega)
  have he : -((↑(k/2:ℕ):ℝ)/64)+ -((↑(k-k/2:ℕ):ℝ)/64) = -((k:ℝ)/64) := by
    rw [←neg_add,←add_div,←Nat.cast_add,show k/2+(k-k/2)=k by omega]
  have hp := mul_le_mul h₁ h₃ (by positivity) (exp_pos _).le
  have hq := mul_le_mul h₂ h₄ (exp_pos _).le (by positivity)
  rw [div_mul_div_comm,←exp_add,he] at hp
  rw [div_mul_div_comm,←exp_add,he] at hq
  rw [low,high,Nat.cast_mul,Nat.cast_mul]
  exact ⟨hp,hq⟩
set_option maxHeartbeats 1700000 in
lemma exact_bin (hp : p.Prime) (hk : k < 1023)
    (hl : S*S < p*low k) (hu : p*high (k+1) ≤ S*S) : bin p = k := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hl' : (S:ℝ)*S < p*low k := by exact_mod_cast hl
  have hu' : (p:ℝ)*(high (k+1):ℝ) ≤ S*S := by exact_mod_cast hu
  have hl₁ : 1 < (p:ℝ)*exp (-((k:ℝ)/64)) :=
    lt_of_lt_of_le (by rw [←mul_div_assoc,lt_div_iff₀ (mul_pos S_pos S_pos)];linarith only [hl'])
      (mul_le_mul_of_nonneg_left (split_approx (k:=k) (by omega)).1 hp'.le)
  have hu₁ : (p:ℝ)*exp (-((↑(k+1:ℕ):ℝ)/64)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (split_approx (k:=k+1) (by omega)).2 hp'.le).trans
      (by rw [←mul_div_assoc,div_le_iff₀ (mul_pos S_pos S_pos)];linarith only [hu'])
  rw [exp_neg,←div_eq_mul_inv,one_lt_div (exp_pos _),←lt_log_iff_exp_lt hp'] at hl₁
  rw [exp_neg,←div_eq_mul_inv,div_le_one (exp_pos _),←log_le_iff_le_exp hp'] at hu₁
  push_cast at hu₁
  have ha : k < bin p+1 := by exact_mod_cast (show (k:ℝ) < bin p+1 by linarith [bin_log hp])
  have hb : bin p < k+1 := by exact_mod_cast (show (bin p:ℝ) < k+1 by linarith [bin_log hp])
  omega
lemma large_prime (hp : 2048 < p) (hp' : p < 4194304) (hg : Nat.gcd p (Nat.factorial 2048) = 1) :
    p.Prime := by
  by_contra hn
  have hf := Nat.minFac_prime (by omega : p ≠ 1)
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have hu : p.minFac ≤ 2048 := by
    by_contra! hh
    nlinarith
  have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial hf.pos hu)
  rw [hg,Nat.dvd_one] at hd
  exact hf.ne_one hd
def primeOf (x : ℕ) := x  %  4194304
def binOf (x : ℕ) := x / 4194304
def draws (l : List ℕ) := (l.map primeOf).toFinset
def charge (a : Ext.Data) : List ℕ → ℕ
  | [] => 0
  | x :: l => E / primeOf x * R ^ (binOf x - a.y) + charge a l
def read (x : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => x % 2^32 :: read (x >>> 32) n
def shift (x j : ℕ) := (x >>> (15*j))  %  32768
def extract (x j : ℕ) :=
  read (x >>> (1590+32*shift x j)) (shift x (j+1)-shift x j)
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
open Finset
structure Book extends Multi.Grid where
  q : ℕ
  extra : ℕ → ℕ → List ℕ
instance : Coe Book Multi.Grid := ⟨Book.toGrid⟩
def valid (a : Book) (u j x : ℕ) : Bool :=
  let p := primeOf x
  let k := binOf x
  decide (2048 < p ∧ Nat.gcd p (Nat.factorial 2048) = 1 ∧ cls p = j ∧ p % a.q = u+1 ∧
    a.y ≤ k ∧ k < a.top ∧ k < 1023 ∧ S*S < p*low k ∧ p*high (k+1) ≤ S*S)
def check (a : Book) (u j lo : ℕ) : List ℕ → Bool
  | [] => true
  | x :: l => decide (lo < primeOf x) && valid a u j x && check a u j (primeOf x) l
def Checked (a : Book) : Prop :=
  ∀ u : Fin (a.q-1), ∀ j : Fin 105, check a u.val j.val 0 (a.extra u.val j.val) = true
structure Sound (a : Book) : Prop where
  base : Ext.Sound a.toData
  checked : Checked a
variable {a : Book} {u j c p t : ℕ} {l : List ℕ}
def ValidAt (a : Book) (u j lo p : ℕ) :=
  lo < p ∧ p.Prime ∧ cls p = j ∧ p % a.q = u+1 ∧ a.y ≤ bin p ∧ bin p < a.top
theorem check_spec {lo : ℕ} (hc : check a u j lo l = true) :
    (∀ p ∈ draws l, ValidAt a u j lo p) ∧
    charge a.toData l = ∑ p ∈ draws l, E / p * R ^ (bin p-a.y) := by
  induction l generalizing lo with
  | nil => simp [draws,charge]
  | cons x l ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hl,hv⟩,hc⟩ := hc
    simp only [valid,decide_eq_true_eq] at hv
    obtain ⟨hp,hg,hj,hu,h₁,h₂,hm,ha,hb⟩ := hv
    have hp := large_prime hp (Nat.mod_lt x (by decide)) hg
    have hk := exact_bin hp hm ha hb
    obtain ⟨hi,he⟩ := ih hc
    have hnot : primeOf x ∉ draws l :=
      fun h => lt_irrefl _ (hi _ h).1
    rw [show draws (x::l) = insert (primeOf x) (draws l) by simp [draws]]
    refine ⟨?_,by rw [sum_insert hnot,hk,charge,he]⟩
    intro p h
    rcases mem_insert.mp h with rfl|h
    · exact ⟨hl,hp,hj,hu,hk.symm ▸ h₁,hk.symm ▸ h₂⟩
    exact ⟨hl.trans (hi p h).1,(hi p h).2⟩
abbrev select (r g p : ℕ) : Prop :=
  r=0 ∨ p % r=g+1
def choices (a : Book) (u r g j : ℕ) :=
  (a.extra u j).filter fun x => decide (select r g (primeOf x))
def claims (a : Book) (u r g j : ℕ) := draws (choices a u r g j)
def atom (a : Book) (t u r g : ℕ) :=
  ((range 105).filter (fun j => pass t j)).biUnion (claims a u r g)
lemma refine_check {lo lo' r g : ℕ} (hlo : lo' ≤ lo) (h : check a u j lo l = true) :
    check a u j lo' (l.filter fun x => decide (select r g (primeOf x))) = true := by
  induction l generalizing lo lo' with
  | nil => rfl
  | cons z zs ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [List.filter_cons]
    split
    · simp only [check,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨hlo.trans_lt h.1.1,h.1.2⟩,ih le_rfl h.2⟩
    exact ih (hlo.trans h.1.1.le) h.2
lemma claim_iff {r g : ℕ} :
    p ∈ claims a u r g j ↔ p ∈ draws (a.extra u j) ∧ select r g p := by
  simp only [claims,choices,draws,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨x,⟨hx,h⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,h⟩
  rintro ⟨⟨x,hx,rfl⟩,h⟩
  exact ⟨x,⟨hx,h⟩,rfl⟩
lemma atom_iff {r g : ℕ} :
    p ∈ atom a t u r g ↔ p ∈ atom a t u 0 0 ∧ select r g p := by
  simp only [atom,mem_biUnion,claim_iff]
  constructor
  · rintro ⟨j,hj,hp,hs⟩
    exact ⟨⟨j,hj,hp,Or.inl rfl⟩,hs⟩
  rintro ⟨⟨j,hj,hp,_⟩,hs⟩
  exact ⟨j,hj,hp,hs⟩
variable (h : Sound a)
include h
lemma ticket_spec {r g : ℕ} (hu : u < a.q-1) (hj : j < 105) :
    (∀ p ∈ claims a u r g j, ValidAt a u j 0 p) ∧
    charge a.toData (choices a u r g j) = ∑ p ∈ claims a u r g j, E / p * R ^ (bin p-a.y) :=
  check_spec (refine_check (r:=r) (g:=g) le_rfl (h.checked ⟨u,hu⟩ ⟨j,hj⟩))
lemma atom_spec {r g : ℕ} (hu : u < a.q-1) (hp : p ∈ atom a t u r g) :
    p.Prime ∧ pass t (cls p) ∧ p % a.q=u+1 ∧ a.y ≤ bin p ∧ bin p < a.top := by
  obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
  obtain ⟨hj,ht⟩ := mem_filter.mp hj
  obtain ⟨_,hp',he,h⟩ := (ticket_spec h hu (mem_range.mp hj)).1 p hp
  exact ⟨hp',he.symm ▸ ht,h⟩
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
open Finset
variable {a : Book} {t u r g i k w : ℕ}
def tab (a : Book) (u r g j : ℕ) := charge a.toData (choices a u r g j)
def funds (a : Book) (t u r g : ℕ) :=
  vec 1 (fun j => if pass t j then tab a u r g j else 0) 105
def debit (a : Book) (t u r g i : ℕ) := ∑ p ∈ group (atom a t u r g) a.y i, E/p
def amount (a : Book) (w t u r g : ℕ) := funds a t u r g * vec R (lane32 w) 128
variable (h : Sound a)
include h
theorem funds_eq (t r g : ℕ) (hu : u < a.q-1) :
    funds a t u r g = vec R (debit a t u r g) a.len := by
  have ha : ∀ p ∈ atom a t u r g, bin p - a.y ∈ range a.len :=
    fun p hp => mem_range.mpr (by have := atom_spec h hu hp; unfold Ext.Data.len; omega)
  have hb : funds a t u r g = ∑ p ∈ atom a t u r g, E / p * R^(bin p-a.y) := by
    rw [funds,vec_one,←sum_filter,atom,sum_biUnion]
    · refine sum_congr rfl (fun j hj => ?_)
      exact (ticket_spec (r:=r) (g:=g) h hu (mem_range.mp (mem_filter.mp hj).1)).2
    · intro a₁ ha b hb hn
      have hi := mem_range.mp (mem_filter.mp ha).1
      have hj := mem_range.mp (mem_filter.mp hb).1
      exact disjoint_left.mpr fun p hp hq => hn
        (((ticket_spec (r:=r) (g:=g) h hu hi).1 p hp).2.2.1.symm.trans
          ((ticket_spec (r:=r) (g:=g) h hu hj).1 p hq).2.2.1)
  rw [hb,←sum_fiberwise_of_maps_to ha,vec_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [debit,group,sum_mul]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
lemma debit_le (t r g : ℕ) (hu : u < a.q-1) (hi : i < a.len) :
    debit a t u r g i ≤ Ext.masked a.toData t i := by
  let A := group (atom a t u r g) a.y i
  have ha (p : ℕ) (hp : p ∈ A) : p.Prime ∧ pass t (cls p) ∧ bin p=a.y+i := by
    obtain ⟨hp,hb⟩ := mem_filter.mp hp
    obtain ⟨hp,ht,_,hb',_⟩ := atom_spec h hu hp
    exact ⟨hp,ht,by omega⟩
  have hb : (∑ p ∈ A, 1/(p:ℝ)) ≤ (Ext.masked a.toData t i:ℝ)/E :=
    Ext.masked_bound h.base hi A ha
  rw [le_div_iff₀ E_pos] at hb
  refine (Nat.cast_le (α:=ℝ)).mp (le_trans ?_ hb)
  rw [debit,Nat.cast_sum,sum_mul]
  refine sum_le_sum fun p hp => ?_
  have hv := (ha p hp).1.pos
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self E p
lemma debit_cap (t r g : ℕ) (hu : u < a.q-1) :
    vec 1 (debit a t u r g) a.len ≤ 20000000000 := by
  refine le_trans ?_ (Ext.shifted_spec h.base t).2
  rw [vec_one,vec_one]
  exact sum_le_sum fun _ hi => debit_le h t r g hu (mem_range.mp hi)
theorem amount_limit (hu : u < a.q-1) (t r g w : ℕ) :
    Cmp.Limited a.width limit (amount a w t u r g) := by
  have hc := Nat.mul_le_mul (debit_cap h t r g hu) (win_cap w)
  intro i _
  rw [amount,funds_eq h t r g hu]
  change atN R _ _ ≤ _
  rw [vec_prod (by decide : 0 < R) _ _ _ _ _ (hc.trans_lt (by decide : limit < R))]
  apply le_trans _ hc
  rw [vec_one,vec_one,sum_mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split <;> simp
theorem amount_eq (hu : u < a.q-1) (t r g : ℕ)
    (hz : lane32 w 0 = 0) (k : ℕ) :
    Cmp.lane (amount a w t u r g) k =
      ∑ p ∈ atom a t u r g, E / p * W w (k-(bin p-a.y)) := by
  have hc := Nat.mul_le_mul (debit_cap h t r g hu) (win_cap w)
  have ha : ∀ p ∈ atom a t u r g, bin p - a.y ∈ range a.len :=
    fun p hp => mem_range.mpr (by have := atom_spec h hu hp; unfold Ext.Data.len; omega)
  rw [amount,funds_eq h t r g hu,conv_lane _ _ _ _ _ hz
    (hc.trans_lt (by decide : limit < R)),←sum_fiberwise_of_maps_to ha]
  refine sum_congr rfl fun i _ => ?_
  change debit a t u r g i * W w (k-i) = _
  rw [debit,group,sum_mul]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
theorem amount_zero (hu : u < a.q-1) (t r g : ℕ) (hz : lane32 w 0 = 0) :
    Cmp.lane (amount a w t u r g) 0 = 0 := by
  rw [amount_eq h hu t r g hz]
  simp [W,cutoff,hz]
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
open Finset
open Multi.Third (diff diff_eq)
structure Raw (a : Multi.Grid) (x : ℕ) : Prop where
  lim : Cmp.Limited a.width limit x
  zero : Cmp.lane x 0 = 0
variable {a : Multi.Grid} {t u g i k w n : ℕ} {f : ℕ → ℕ}
lemma pool_spec (hw : 0 < a.width) (h : ∀ i < n, Raw a (f i)) :
    Raw a (Multi.pool a f n) ∧
      ∀ j < n, ∀ i < a.width,
        Cmp.lane (f j) i ≤ Cmp.lane (Multi.pool a f n) i := by
  induction n with
  | zero =>
    refine ⟨⟨?_,?_⟩,fun j hj => by omega⟩ <;> simp [Multi.pool,Cmp.Limited,Cmp.lane]
  | succ n ih =>
    obtain ⟨h₀,h₁⟩ := ih (fun i hi => h i (by omega))
    have hh := h n (by omega)
    have he (i : ℕ) (hi : i < a.width) :
        Cmp.lane (Multi.pool a f (n+1)) i =
          max (Cmp.lane (f n) i) (Cmp.lane (Multi.pool a f n) i) := by
      rw [Multi.pool,Cmp.greatest_eq (hh.lim.small (by decide)) (h₀.lim.small (by decide)) hi]
    refine ⟨⟨fun i hi => (he i hi).trans_le (max_le (hh.lim i hi) (h₀.lim i hi)),?_⟩,?_⟩
    · rw [he 0 hw,hh.zero,h₀.zero,max_self]
    intro j hj i hi
    rw [he i hi]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with he'|hl
    · rw [he']
      exact le_max_left _ _
    exact (h₁ j hl i hi).trans (le_max_right _ _)
def excess (a : Book) (w t u r : ℕ) :=
  Multi.pool a.toGrid (fun g => amount a w t u r g) (r-1)
def cost (a : Book) (w t u : ℕ) : List ℕ → ℕ
  | [] => 0
  | r::l => excess a w t u r + cost a w t u l
def rebate (a : Book) (w t u : ℕ) (l : List ℕ) :=
  diff a.width (amount a w t u 0 0) (cost a w t u l)
section Discount
variable {b : Book} {P : List ℕ} (h : Sound b) (hz : lane32 w 0 = 0)
include h hz
lemma raw_am (t r g : ℕ) (hu : u < b.q-1) : Raw b.toGrid (amount b w t u r g) :=
  ⟨amount_limit h hu t r g w,amount_zero h hu t r g hz⟩
lemma raw_over (t r : ℕ) (hu : u < b.q-1) :
    Raw b.toGrid (excess b w t u r) ∧
      ∀ g < r-1, ∀ i < b.width, Cmp.lane (amount b w t u r g) i ≤ Cmp.lane (excess b w t u r) i :=
  pool_spec (f:=fun g => amount b w t u r g) h.base.width.1
    (fun g _ => raw_am h hz t r g hu)
lemma cost_eq (t : ℕ) (hu : u < b.q-1) (hp : P.length ≤ 100) :
    Cmp.Limited b.width (P.length*limit) (cost b w t u P) ∧
    ∀ i < b.width, Cmp.lane (cost b w t u P) i =
      (P.map (fun r => Cmp.lane (excess b w t u r) i)).sum := by
  induction P with
  | nil => simp [Cmp.Limited,Cmp.lane,cost]
  | cons r l ih =>
    rw [List.length_cons] at hp ⊢
    obtain ⟨h₀,h₁⟩ := ih (by omega)
    have hb (j : ℕ) (hj : j < b.width) :
        Cmp.lane (excess b w t u r) j + Cmp.lane (cost b w t u l) j ≤ (l.length+1)*limit := by
      rw [Nat.succ_mul,add_comm (l.length*limit)]
      exact Nat.add_le_add ((raw_over h hz t r hu).1.lim j hj) (h₀ j hj)
    have hs (j : ℕ) (hj : j < b.width) :
        Cmp.lane (cost b w t u (r::l)) j =
          Cmp.lane (excess b w t u r) j + Cmp.lane (cost b w t u l) j :=
      Cmp.lane_add hj (fun i hi =>
        (hb i hi).trans_lt ((Nat.mul_le_mul_right limit hp).trans_lt (by decide)))
    refine ⟨fun j hj => (hs j hj).trans_le (hb j hj),?_⟩
    intro j hj
    rw [hs j hj,h₁ j hj,List.map_cons,List.sum_cons]
lemma rebate_eq (t : ℕ) (hu : u < b.q-1) (hp : P.length ≤ 100) (hi : i < b.width) :
    Cmp.lane (rebate b w t u P) i =
      Cmp.lane (amount b w t u 0 0) i -
        (P.map (fun r => Cmp.lane (excess b w t u r) i)).sum := by
  obtain ⟨hb,hc⟩ := cost_eq h hz t hu hp
  have hm : P.length*limit < Cmp.guard :=
    (Nat.mul_le_mul_right limit hp).trans_lt (by decide)
  rw [rebate,diff_eq ((raw_am h hz t 0 0 hu).lim.small (by decide)) (hb.small hm) hi,hc i hi]
end Discount
structure Stage extends Book where
  earlier : List ℕ
  label : ℕ → ℕ
structure Receipt (a : Stage) (w : ℕ) : Prop extends Sound a.toBook where
  len : a.earlier.length ≤ 100
  cap : ∀ t : Fin 105, vec 1 (atN R (a.label t.val)) a.width < Cmp.guard
  paid : ∀ u : Fin (a.q-1), ∀ t : Fin 105,
    Cmp.below a.width (a.label t.val) (rebate a.toBook w t.val u.val a.earlier) = true
def take (a : Stage) (t : ℕ) := if t<105 then a.label t else 0
variable {a : Stage} {u i k t w : ℕ} (h : Receipt a w)
include h
lemma small_take (t : ℕ) : Cmp.Small a.width (take a t) := by
  by_cases ht : t < 105
  · rw [take,ite_eq_left ht]
    exact fun i hi => (sum_cap (atN R (a.label t)) hi).trans_lt (h.cap ⟨t,ht⟩)
  simp [take,ht,Cmp.Small,Cmp.lane,Cmp.guard]
variable (hz : lane32 w 0 = 0)
include hz
lemma paid_le (hu : u < a.q-1) (hi : i < a.width) (t : ℕ) :
    Cmp.lane (take a t) i ≤ Cmp.lane (rebate a.toBook w t u a.earlier) i := by
  by_cases ht : t < 105
  · have hs := small_take h t
    rw [take,ite_eq_left ht] at hs ⊢
    have hr : Cmp.Limited a.width limit (rebate a.toBook w t u a.earlier) := by
      intro j hj
      rw [rebate_eq h.toSound hz t hu h.len hj]
      exact (Nat.sub_le _ _).trans ((raw_am h.toSound hz t 0 0 hu).lim j hj)
    exact Cmp.below_spec hs (hr.small (by decide)) (h.paid ⟨u,hu⟩ ⟨t,ht⟩) hi
  simp [take,ht,Cmp.lane]
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
open Finset
variable {a : Multi.Grid} {t i k w : ℕ}
abbrev Allowed (l : List ℕ) (f : ℕ → ℕ) (p : ℕ) := ∀ r ∈ l, p % r ≠ f r + 1
abbrev Good (l : List ℕ) (f : ℕ → ℕ) := ∀ r ∈ l, f r < r - 1
def pay (a : Multi.Grid) (w k p : ℕ) : ℝ := 1/(p:ℝ) * W w (k-(bin p-a.y))
def claim (a : Multi.Grid) (w k p : ℕ) : ℕ := E / p * W w (k-(bin p-a.y))
def packet (a : Multi.Grid) (w t : ℕ) := Ext.shifted a.toData t * vec R (lane32 w) 128
structure Paid (a : Multi.Grid) (w : ℕ) (P : List ℕ) (value : ℕ → ℕ) : Prop where
  base : Ext.Sound a.toData
  zero : lane32 w 0 = 0
  raw : ∀ t, Raw a (value t)
  bound : ∀ {f : ℕ → ℕ} {t k : ℕ}, Good P f → k < a.width → ∀ s : Finset ℕ,
    (∀ p ∈ s, p.Prime ∧ a.y ≤ bin p ∧ bin p < a.top ∧ pass t (cls p) ∧ Allowed P f p) →
    (∑ p ∈ s, pay a w k p) * (E:ℝ) ≤ Cmp.lane (value t) k
variable (ha : Ext.Sound a.toData)
include ha
theorem packet_limit (t : ℕ) (w : ℕ) :
    Cmp.Limited a.width limit (packet a w t) := by
  have hs := Ext.shifted_spec ha t
  have hc := Nat.mul_le_mul hs.2 (win_cap w)
  intro i _
  unfold packet
  rw [hs.1]
  change atN R _ _ ≤ _
  rw [vec_prod (by decide : 0 < R) _ _ _ _ _ (hc.trans_lt (by decide : limit < R))]
  apply le_trans _ hc
  rw [vec_one,vec_one,sum_mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split <;> simp
theorem packet_eq (t : ℕ)
    (hz : lane32 w 0 = 0) (k : ℕ) :
    Cmp.lane (packet a w t) k =
      ∑ i ∈ range a.len, Ext.masked a.toData t i * W w (k-i) := by
  have hs := Ext.shifted_spec ha t
  have hc := Nat.mul_le_mul hs.2 (win_cap w)
  rw [packet,hs.1,conv_lane _ _ _ _ _ hz (hc.trans_lt (by decide : limit < R))]
  rfl
theorem packet_zero (t : ℕ)
    (hz : lane32 w 0 = 0) : Cmp.lane (packet a w t) 0 = 0 := by
  rw [packet_eq ha t hz]
  simp [W,cutoff,hz]
set_option maxHeartbeats 2100000 in
theorem initial (hz : lane32 w 0 = 0) : Paid a w [] (packet a w) := by
  refine ⟨ha,hz,fun t => ⟨packet_limit ha t w,packet_zero ha t hz⟩,?_⟩
  intro f t k _ _ s hs
  rw [packet_eq ha t hz,Nat.cast_sum,←sum_fiberwise_of_maps_to
    (t:=range a.len) (g:=fun p => bin p-a.y)
    (fun p h => mem_range.mpr (by have := hs p h; unfold Ext.Data.len; omega)),sum_mul]
  refine sum_le_sum fun i hi => ?_
  let U := group s a.y i
  have hu' (p : ℕ) (hp : p ∈ U) : p.Prime ∧ pass t (cls p) ∧ bin p = a.y+i := by
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hp,hy,_,hp',_⟩ := hs p hp
    exact ⟨hp,hp',by omega⟩
  have hb : (∑ p ∈ U, 1/(p:ℝ)) * E ≤ (Ext.masked a.toData t i:ℝ) :=
    (le_div_iff₀ E_pos).mp (Ext.masked_bound ha (mem_range.mp hi) U hu')
  rw [Nat.cast_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
  rw [mul_right_comm (∑ p ∈ U, 1/(p:ℝ))]
  simp only [sum_mul]
  exact sum_le_sum fun p hp => by rw [pay,(mem_filter.mp hp).2]
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
open Finset
open Multi.Third (diff diff_eq)
variable {a : Stage} {b : Book} {t k w u : ℕ} {P : List ℕ} {f value : ℕ → ℕ}
def fresh (a : Book) (t u : ℕ) (P : List ℕ) (f : ℕ → ℕ) :=
  (atom a t u 0 0).filter (Allowed P f)
set_option maxHeartbeats 2500000 in
theorem overlap (h : Sound b) (hz : lane32 w 0 = 0)
    (hu : u < b.q-1) (hf : Good P f) (t : ℕ) (hk : k < b.width) :
    Cmp.lane (amount b w t u 0 0) k ≤
      (∑ p ∈ fresh b t u P f, claim b.toGrid w k p) +
        (P.map (fun r => Cmp.lane (excess b w t u r) k)).sum := by
  induction P with
  | nil =>
    rw [amount_eq h hu t 0 0 hz]
    simp [fresh,Allowed,claim]
  | cons r l ih =>
    specialize ih (fun j hj => hf j (List.mem_cons_of_mem _ hj))
    have he := (raw_over h hz t r hu).2 (f r) (hf r (by simp)) k hk
    rw [List.map_cons,List.sum_cons,←add_assoc]
    refine ih.trans (Nat.add_le_add_right (le_trans ?_ (Nat.add_le_add_left he _)) _)
    rw [amount_eq h hu t r (f r) hz]
    have hsub : atom b t u r (f r) = (atom b t u 0 0).filter (select r (f r)) := by
      ext p
      rw [atom_iff,mem_filter]
    rw [hsub,fresh,fresh]
    simp only [sum_filter,←sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    by_cases hp : p % r = f r + 1
    · have hp' : select r (f r) p := Or.inr hp
      rw [ite_eq_left hp']
      unfold claim
      split_ifs <;> omega
    by_cases hl : Allowed l f p
    · have hm : Allowed (r::l) f p := by
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hp
        exact hl j hj
      rw [ite_eq_left hl,ite_eq_left hm]
      omega
    rw [ite_eq_right hl]
    exact Nat.zero_le _
def advance (a : Stage) (value : ℕ → ℕ) (t : ℕ) :=
  diff a.width (value t) (take a t)
set_option maxHeartbeats 3200000 in
theorem progress (h : Receipt a w) (prev : Paid a.toGrid w a.earlier value) :
    Paid a.toGrid w (a.q::a.earlier) (advance a value) := by
  have hz := prev.zero
  have he (t k : ℕ) (hk : k < a.width) :
      Cmp.lane (advance a value t) k = Cmp.lane (value t) k - Cmp.lane (take a t) k :=
    diff_eq ((prev.raw t).lim.small (by decide)) (small_take h t) hk
  refine ⟨prev.base,hz,?_,?_⟩
  · intro t
    refine ⟨fun k hk => (he t k hk).trans_le ((Nat.sub_le _ _).trans ((prev.raw t).lim k hk)),?_⟩
    rw [he t 0 prev.base.width.1,(prev.raw t).zero,Nat.zero_sub]
  intro f t k hf hk s hs
  have hg : Good a.earlier f := fun q hq => hf q (List.mem_cons_of_mem _ hq)
  have hu := hf a.q List.mem_cons_self
  let A := fresh a.toBook t (f a.q) a.earlier f
  have ha (p : ℕ) (hp : p ∈ A) := atom_spec h.toSound hu (mem_filter.mp hp).1
  have hd : Disjoint s A := disjoint_left.mpr (fun p hp hq =>
    (hs p hp).2.2.2.2 a.q List.mem_cons_self (ha p hq).2.2.1)
  have hm : (∑ p ∈ s ∪ A, pay a.toGrid w k p) * E ≤ (Cmp.lane (value t) k:ℝ) := by
    refine prev.bound hg hk _ ?_
    intro p hp
    rcases mem_union.mp hp with hp|hp
    · obtain ⟨hp,hl,hh,hy,hb⟩ := hs p hp
      exact ⟨hp,hl,hh,hy,fun q hq => hb q (List.mem_cons_of_mem _ hq)⟩
    obtain ⟨hp',ht,_,hl,hh⟩ := ha p hp
    exact ⟨hp',hl,hh,ht,(mem_filter.mp hp).2⟩
  rw [sum_union hd,add_mul] at hm
  have hi : Cmp.lane (take a t) k ≤ ∑ p ∈ A, claim a.toGrid w k p := by
    refine (paid_le h hz hu hk t).trans ?_
    rw [rebate_eq h.toSound hz t hu h.len hk,Nat.sub_le_iff_le_add]
    exact overlap h.toSound hz hu hg t hk
  have hc : (Cmp.lane (take a t) k:ℝ) ≤ (∑ p ∈ A, pay a.toGrid w k p) * E := by
    refine le_trans (Nat.cast_le.mpr hi) ?_
    rw [Nat.cast_sum,sum_mul]
    refine sum_le_sum fun p hp => ?_
    have hp' := (ha p hp).1.pos
    rw [claim,pay,Nat.cast_mul,mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self E p
  have hp : 0 ≤ (∑ p ∈ s, pay a.toGrid w k p) * (E:ℝ) :=
    mul_nonneg (sum_nonneg fun _ _ => by unfold pay; positivity) (Nat.cast_nonneg _)
  have h₀ : Cmp.lane (take a t) k ≤ Cmp.lane (value t) k :=
    (Nat.cast_le (α:=ℝ)).mp (by linarith only [hm,hc,hp])
  rw [he t k hk,Nat.cast_sub h₀]
  linarith only [hm,hc]
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
open Finset
variable {x y n k u t w v : ℕ} {a b : Stage} {f : ℕ → ℕ}
lemma truncate_read (x : ℕ) (h : k < n) :
    Cmp.lane (x  %  R^n) k = Cmp.lane x k := by
  have he : Cmp.clip n x = x  %  R^n := (Ext.clipped _ _).trans (vec_read _ _ _)
  rw [←he,Cmp.lane_clip h]
def splice (n δ x y : ℕ) : ℕ := x  %  R^128 + R^128 * (y  %  R^n / R^(128+δ))
theorem splice_low (n δ x y : ℕ) (hk : k < 128) :
    Cmp.lane (splice n δ x y) k = Cmp.lane x k := by
  rw [←truncate_read (splice n δ x y) hk,splice,Nat.add_mul_mod_self_left,Nat.mod_mod,
    truncate_read x hk]
theorem splice_high (n δ x y : ℕ) (hk : 128 ≤ k) :
    Cmp.lane (splice n δ x y) k = Cmp.lane (y  %  R^n) (k+δ) := by
  have hR : 0 < R^128 := pow_pos (by decide) 128
  change (x  %  R^128 + R^128 * (y  %  R^n / R^(128+δ))) / R^k  %  R =
    y  %  R^n / R^(k+δ)  %  R
  rw [show R^k = R^128 * R^(k-128) by rw [←pow_add,show 128+(k-128)=k by omega],
    ←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hR,Nat.div_eq_of_lt (Nat.mod_lt x hR),
    zero_add,Nat.div_div_eq_div_mul,←pow_add,show 128+δ+(k-128)=k+δ by omega]
lemma truncate_high (x : ℕ) (hk : n ≤ k) : Cmp.lane (x  %  R^n) k = 0 := by
  have hu : x  %  R^n < R^k := (Nat.mod_lt _ (pow_pos (by decide) _)).trans_le
    (Nat.pow_le_pow_right (by decide) hk)
  change x  %  R^n / R^k  %  R = 0
  rw [Nat.div_eq_of_lt hu,Nat.zero_mod]
structure Link (a b : Stage) (w v : ℕ) : Prop where
  current : Receipt a w
  former : Receipt b v
  zero : lane32 v 0 = 0
  q : a.q = b.q
  earlier : a.earlier = b.earlier
  low : b.y ≤ a.y
  high : 976 ≤ a.top
  monotone : ∀ i : Fin 128, lane32 v i.val ≤ lane32 w i.val
def due (a b : Stage) (t : ℕ) := splice b.width (a.y-b.y) (take a t) (take b t)
def renew (a b : Stage) (value : ℕ → ℕ) (t : ℕ) :=
  Multi.Third.diff a.width (value t) (due a b t)
lemma due_small (h : Link a b w v) (t : ℕ) : Cmp.Small a.width (due a b t) := by
  intro k hk
  unfold due
  by_cases hl : k < 128
  · rw [splice_low _ _ _ _ hl]
    exact small_take h.current t k hk
  rw [splice_high _ _ _ _ (le_of_not_gt hl)]
  by_cases hu : k+(a.y-b.y) < b.width
  · rw [truncate_read _ hu]
    exact small_take h.former t _ hu
  rw [truncate_high _ (le_of_not_gt hu)]
  decide
lemma monotone_weight (h : Link a b w v) (k : ℕ) : W v k ≤ W w k := by
  unfold W cutoff
  split
  · rename_i hk
    exact h.monotone ⟨k,hk⟩
  exact le_rfl
lemma eligible_cash (h : Receipt a w) (hz : lane32 w 0 = 0)
    (hu : u < a.q-1) (hf : Good a.earlier f) (t : ℕ) (hk : k < a.width) :
    Cmp.lane (take a t) k ≤
      ∑ p ∈ fresh a.toBook t u a.earlier f, claim a.toGrid w k p := by
  refine (paid_le h hz hu hk t).trans ?_
  rw [rebate_eq h.toSound hz t hu h.len hk,Nat.sub_le_iff_le_add]
  exact overlap h.toSound hz hu hf t hk
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
open Finset
open Multi.Third (diff diff_eq)
variable {x y n k u t w v : ℕ} {a b : Stage} {f value : ℕ → ℕ}
abbrev Witness (a : Stage) (t u : ℕ) (f : ℕ → ℕ) (p : ℕ) : Prop :=
  p.Prime ∧ pass t (cls p) ∧ p % a.q=u+1 ∧ a.y ≤ bin p ∧ bin p < a.top ∧
    Allowed a.earlier f p
lemma atom_height {c : Book} {p r g : ℕ} (h : Sound c) (hu : u < c.q-1)
    (hp : p ∈ atom c t u r g) : bin p < 976 := by
  have hp' := (atom_spec h hu hp).1
  have hb : p ≤ 2^22 := by
    obtain ⟨j,_,hp⟩ := mem_biUnion.mp hp
    unfold claims draws at hp
    obtain ⟨x,_,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    rw [←he]
    exact (Nat.mod_lt x (by decide : 0 < 4194304)).le
  have hu' := Real.log_le_log (by exact_mod_cast hp'.pos : 0 < (p:ℝ))
    (by exact_mod_cast hb : (p:ℝ) ≤ 2^22)
  rw [Real.log_pow] at hu'
  push_cast at hu'
  have hn : (bin p:ℝ) < 976 := by
    linarith only [hu',(bin_log hp').1,Real.log_two_lt_d9]
  exact_mod_cast hn
set_option maxHeartbeats 2800000 in
theorem covered (h : Link a b w v) (hz : lane32 w 0 = 0)
    (hu : u < a.q-1) (hf : Good a.earlier f) (t : ℕ) (hk : k < a.width) :
    ∃ A : Finset ℕ, (∀ p ∈ A, Witness a t u f p) ∧
      Cmp.lane (due a b t) k ≤ ∑ p ∈ A, claim a.toGrid w k p := by
  unfold due
  by_cases hl : k < 128
  · rw [splice_low _ _ _ _ hl]
    refine ⟨_,?_,eligible_cash h.current hz hu hf t hk⟩
    intro p hp
    obtain ⟨hp,hf⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := atom_spec h.current.toSound hu hp
    exact ⟨h₁,h₂,h₃,h₄,h₅,hf⟩
  rw [splice_high _ _ _ _ (le_of_not_gt hl)]
  by_cases hj : k+(a.y-b.y) < b.width
  · rw [truncate_read _ hj]
    have hu' : u < b.q-1 := by rw [←h.q]; exact hu
    have hf' : Good b.earlier f := by rw [←h.earlier]; exact hf
    let B := fresh b.toBook t u b.earlier f
    refine ⟨B.filter (fun p => a.y ≤ bin p),?_,?_⟩
    · intro p hp
      obtain ⟨hp,h₄⟩ := mem_filter.mp hp
      obtain ⟨hp,hf⟩ := mem_filter.mp hp
      have h₅ := atom_height h.former.toSound hu' hp
      obtain ⟨h₁,h₂,h₃,_,_⟩ := atom_spec h.former.toSound hu' hp
      unfold Witness
      rw [h.q,h.earlier]
      exact ⟨h₁,h₂,h₃,h₄,h₅.trans_le h.high,hf⟩
    refine (eligible_cash h.former h.zero hu' hf' t hj).trans ?_
    rw [sum_filter]
    refine sum_le_sum fun p _ => ?_
    by_cases hy : a.y ≤ bin p
    · rw [ite_eq_left hy,claim,claim]
      have hi : k+(a.y-b.y)-(bin p-b.y) = k-(bin p-a.y) := by have := h.low; omega
      rw [hi]
      exact Nat.mul_le_mul_left _ (monotone_weight h _)
    have hi : ¬ k+(a.y-b.y)-(bin p-b.y) < 128 := by have := h.low; omega
    rw [ite_eq_right hy,claim,W,cutoff,ite_eq_right hi,Nat.mul_zero]
  rw [truncate_high _ (le_of_not_gt hj)]
  exact ⟨∅,by simp,by simp⟩
set_option maxHeartbeats 3200000 in
theorem progress_reuse (h : Link a b w v) (prev : Paid a.toGrid w a.earlier value) :
    Paid a.toGrid w (a.q::a.earlier) (renew a b value) := by
  have hz := prev.zero
  have he (t k : ℕ) (hk : k < a.width) :
      Cmp.lane (renew a b value t) k = Cmp.lane (value t) k - Cmp.lane (due a b t) k :=
    diff_eq ((prev.raw t).lim.small (by decide)) (due_small h t) hk
  refine ⟨prev.base,hz,?_,?_⟩
  · intro t
    refine ⟨fun k hk => (he t k hk).trans_le ((Nat.sub_le _ _).trans ((prev.raw t).lim k hk)),?_⟩
    rw [he t 0 prev.base.width.1,(prev.raw t).zero,Nat.zero_sub]
  intro f t k hf hk s hs
  have hg : Good a.earlier f := fun q hq => hf q (List.mem_cons_of_mem _ hq)
  have hu := hf a.q List.mem_cons_self
  obtain ⟨A,ha,hi⟩ := covered h hz hu hg t hk
  have hd : Disjoint s A := disjoint_left.mpr (fun p hp hq =>
    (hs p hp).2.2.2.2 a.q List.mem_cons_self (ha p hq).2.2.1)
  have hm : (∑ p ∈ s ∪ A, pay a.toGrid w k p) * E ≤ (Cmp.lane (value t) k:ℝ) := by
    refine prev.bound hg hk _ ?_
    intro p hp
    rcases mem_union.mp hp with hp|hp
    · obtain ⟨hp,hl,hh,hy,hb⟩ := hs p hp
      exact ⟨hp,hl,hh,hy,fun q hq => hb q (List.mem_cons_of_mem _ hq)⟩
    obtain ⟨hp',ht,_,hl,hh,hf⟩ := ha p hp
    exact ⟨hp',hl,hh,ht,hf⟩
  rw [sum_union hd,add_mul] at hm
  have hc : (Cmp.lane (due a b t) k:ℝ) ≤ (∑ p ∈ A, pay a.toGrid w k p) * E := by
    refine le_trans (Nat.cast_le.mpr hi) ?_
    rw [Nat.cast_sum,sum_mul]
    refine sum_le_sum fun p hp => ?_
    have hp' := (ha p hp).1.pos
    rw [claim,pay,Nat.cast_mul,mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self E p
  have hp : 0 ≤ (∑ p ∈ s, pay a.toGrid w k p) * (E:ℝ) :=
    mul_nonneg (sum_nonneg fun _ _ => by unfold pay; positivity) (Nat.cast_nonneg _)
  have h₀ : Cmp.lane (due a b t) k ≤ Cmp.lane (value t) k :=
    (Nat.cast_le (α:=ℝ)).mp (by linarith only [hm,hc,hp])
  rw [he t k hk,Nat.cast_sub h₀]
  linarith only [hm,hc]
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Project
open Finset
def peer (t i : ℕ) : Bool :=
  pass i 0 && decide ((t % 3=0 ∨ i % 3=t % 3) ∧ (t % 5=0 ∨ i % 5=t % 5) ∧ (t % 7=0 ∨ i % 7=t % 7))
def mult (t : ℕ) : ℕ := (if t % 5=0 then 3 else 1) * (if t % 7=0 then 5 else 1)
lemma mult_bound (t : ℕ) : 0 < mult t ∧ mult t ≤ 15 := by
  unfold mult
  split_ifs <;> decide
lemma peer_active {t i : ℕ} (h : peer t i = true) : pass i 0 = true := by
  simp only [peer,Bool.and_eq_true] at h
  exact h.1
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 32768 in
theorem peer_table : ∀ t j : Fin 105, pass j.val 0 = true →
    vec 1 (fun i => if peer t.val i then (if pass i j.val then 1 else 0) else 0) 105 =
      if pass t.val j.val then mult t.val else 0 := by decide +kernel
variable {a : Book} {u p t : ℕ} {P : List ℕ} {f : ℕ → ℕ}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3800000 in
def allFresh (a : Book) (u : ℕ) (P : List ℕ) (f : ℕ → ℕ) :=
  ((range 105).biUnion (claims a u 0 0)).filter (Allowed P f)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3800000 in
lemma fresh_filter (h : Sound a) (hu : u < a.q-1) (P : List ℕ) (f : ℕ → ℕ) (t : ℕ) :
    fresh a t u P f = (allFresh a u P f).filter fun p => pass t (cls p) := by
  ext p
  simp only [fresh,allFresh,atom,mem_filter,mem_biUnion,mem_range]
  constructor
  · rintro ⟨⟨j,⟨hj,ht⟩,hp⟩,hf⟩
    have he := ((ticket_spec (r:=0) (g:=0) h hu hj).1 p hp).2.2.1
    exact ⟨⟨⟨j,hj,hp⟩,hf⟩,he.symm ▸ ht⟩
  rintro ⟨⟨⟨j,hj,hp⟩,hf⟩,ht⟩
  have he := ((ticket_spec (r:=0) (g:=0) h hu hj).1 p hp).2.2.1
  exact ⟨⟨j,⟨hj,he ▸ ht⟩,hp⟩,hf⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3800000 in
lemma all_active (h : Sound a) (hu : u < a.q-1) (hp : p ∈ allFresh a u P f) :
    pass (cls p) 0 = true := by
  simp only [allFresh,mem_filter,mem_biUnion,mem_range] at hp
  obtain ⟨⟨j,hj,hp⟩,_⟩ := hp
  obtain ⟨_,hp,_,_,hl,_⟩ := (ticket_spec (r:=0) (g:=0) h hu hj).1 p hp
  have hh := prime_seven hp ((show 152 ≤ a.y from le_trans (by decide) h.base.lo).trans hl)
  have hn (d : ℕ) (h₁ : 1 < d) (h₂ : d ≤ 7) : p  %  d ≠ 0 := by
    intro he
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he) with h|h <;> omega
  unfold pass cls
  apply decide_eq_true
  rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 105),Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 105),
    Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 105)]
  exact ⟨hn 3 (by decide) (by decide),hn 5 (by decide) (by decide),hn 7 (by decide) (by decide)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2100000 in
theorem sum_transfer (h : Sound a) (hu : u < a.q-1) (ht : t < 105)
    (P : List ℕ) (f : ℕ → ℕ) (g : ℕ → ℕ) :
    (∑ i ∈ range 105, if peer t i then ∑ p ∈ fresh a i u P f, g p else 0) =
      mult t * ∑ p ∈ fresh a t u P f, g p := by
  have he (i : ℕ) : (∑ p ∈ fresh a i u P f, g p) =
      ∑ p ∈ allFresh a u P f, if pass i (cls p) then g p else 0 := by
    rw [fresh_filter h hu,sum_filter]
  simp_rw [he]
  rw [←sum_filter,sum_comm,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have hc := peer_table ⟨t,ht⟩ ⟨cls p,Nat.mod_lt _ (by decide)⟩ (all_active (P:=P) (f:=f) (p:=p) h hu hp)
  dsimp only at hc
  rw [vec_one] at hc
  rw [sum_filter]
  calc
    _ = (∑ i ∈ range 105, if peer t i then (if pass i (cls p) then 1 else 0) else 0) *
        g p := by
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    _ = _ := by rw [hc]; split <;> simp
end SignedReflection.Reciprocal.Micro.Joint.Seq.Project
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Project
open Finset
variable {a : Stage} {w u k t : ℕ} {f : ℕ → ℕ}
def pick (a : Stage) (t i : ℕ) : ℕ := if peer t i then a.label i else 0
def checkCover (a : Stage) (t : ℕ) :=
  Cmp.below a.width (a.label t * mult t) (vec 1 (pick a t) 105)
structure Audit (a : Stage) (w : ℕ) : Prop extends Sound a.toBook where
  len : a.earlier.length ≤ 100
  cap : ∀ t : Fin 105, vec 1 (atN R (a.label t.val)) a.width ≤ singleCap
  cover : ∀ t : Fin 105, checkCover a t.val = true
  paid : ∀ u : Fin (a.q-1), ∀ t : Fin 105, pass t.val 0 = true →
    Cmp.below a.width (a.label t.val) (rebate a.toBook w t.val u.val a.earlier) = true
structure Cash (a : Stage) (w : ℕ) : Prop extends Sound a.toBook where
  small : ∀ t, Cmp.Small a.width (take a t)
  cash : lane32 w 0 = 0 → ∀ {u k : ℕ} {f : ℕ → ℕ}, u < a.q-1 → Good a.earlier f →
    ∀ t, k < a.width → Cmp.lane (take a t) k ≤
      ∑ p ∈ fresh a.toBook t u a.earlier f, claim a.toGrid w k p
theorem legacy (h : Receipt a w) : Cash a w :=
  ⟨h.toSound,small_take h,by intro hz u k f hu hf t hk; exact eligible_cash h hz hu hf t hk⟩
section
variable (h : Audit a w)
include h
lemma label_cap (ht : t < 105) (hk : k < a.width) :
    Cmp.lane (a.label t) k ≤ singleCap :=
  (sum_cap (atN R (a.label t)) hk).trans (h.cap ⟨t,ht⟩)
lemma take_small (t : ℕ) : Cmp.Small a.width (take a t) := by
  by_cases ht : t < 105
  · rw [take,ite_eq_left ht]
    exact fun _ hk => (label_cap h ht hk).trans_lt (by decide)
  simp [take,ht,Cmp.Small,Cmp.lane,Cmp.guard]
set_option maxHeartbeats 1800000 in
lemma cover_sum (ht : t < 105) (hk : k < a.width) :
    mult t * Cmp.lane (a.label t) k ≤
      ∑ i ∈ range 105, if peer t i then Cmp.lane (a.label i) k else 0 := by
  have hp (i : ℕ) (hi : i < 105) (j : ℕ) (hj : j < a.width) :
      Cmp.lane (pick a t i) j ≤ singleCap := by
    unfold pick
    split
    · exact label_cap h hi hj
    simp [Cmp.lane]
  have hm : ∀ i < a.width, Cmp.lane (a.label t) i * mult t < Cmp.guard := fun _ hi =>
    (Nat.mul_le_mul (label_cap h ht hi) (mult_bound t).2).trans_lt (by decide)
  have hx : Cmp.Small a.width (a.label t * mult t) := by
    intro i hi
    rw [Cmp.lane_mul hi (fun j hj => (hm j hj).trans Cmp.guard_lt)]
    exact hm i hi
  have hy : Cmp.Small a.width (vec 1 (pick a t) 105) := fun _ hi =>
    (Ext.lane_sum hp le_rfl hi).2.trans_lt (by decide)
  have he := Cmp.below_spec hx hy (h.cover ⟨t,ht⟩) hk
  rw [Cmp.lane_mul hk (fun j hj => (hm j hj).trans Cmp.guard_lt),(Ext.lane_sum hp le_rfl hk).1] at he
  rw [Nat.mul_comm]
  refine he.trans_eq (sum_congr rfl fun i _ => ?_)
  unfold pick
  split <;> simp [Cmp.lane]
lemma paid_unit (hz : lane32 w 0 = 0) (hu : u < a.q-1) (hf : Good a.earlier f)
    (ht : t < 105) (hu' : pass t 0 = true) (hk : k < a.width) :
    Cmp.lane (a.label t) k ≤ ∑ p ∈ fresh a.toBook t u a.earlier f, claim a.toGrid w k p := by
  have hs : Cmp.Small a.width (a.label t) := fun _ hi =>
    (label_cap h ht hi).trans_lt (by decide)
  have hr : Cmp.Limited a.width limit (rebate a.toBook w t u a.earlier) := by
    intro j hj
    rw [rebate_eq h.toSound hz t hu h.len hj]
    exact (Nat.sub_le _ _).trans ((raw_am h.toSound hz t 0 0 hu).lim j hj)
  refine (Cmp.below_spec hs (hr.small (by decide)) (h.paid ⟨u,hu⟩ ⟨t,ht⟩ hu') hk).trans ?_
  rw [rebate_eq h.toSound hz t hu h.len hk,Nat.sub_le_iff_le_add]
  exact overlap h.toSound hz hu hf t hk
theorem Audit.release : Cash a w := by
  refine ⟨h.toSound,take_small h,?_⟩
  intro hz u k f hu hf t hk
  by_cases ht : t < 105
  · rw [take,ite_eq_left ht]
    apply Nat.le_of_mul_le_mul_left _ (mult_bound t).1
    rw [←sum_transfer h.toSound hu ht]
    refine (cover_sum h ht hk).trans (sum_le_sum fun i hi => ?_)
    split
    · rename_i hpeer
      exact paid_unit h hz hu hf (mem_range.mp hi) (peer_active hpeer) hk
    exact le_rfl
  simp [take,ht,Cmp.lane]
end
end SignedReflection.Reciprocal.Micro.Joint.Seq.Project
end
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Project
def unitAt (i : ℕ) : ℕ := [1,16,31,46,61,76,22,37,52,67,82,97,43,58,73,88,103,13,64,79,94,4,19,34,71,86,101,11,26,41,92,2,17,32,47,62,8,23,38,53,68,83,29,44,59,74,89,104][i]?.getD 0
set_option maxHeartbeats 26000000 in
theorem unit_surj : ∀ t : Fin 105, pass t.val 0 = true → ∃ i : Fin 48, unitAt i.val = t.val :=
  by decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Seq.Project
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Project
open Finset
def table : ℕ := 0x19ec52930deba68b95a53e58801d196e56951df3b58a501d222c10000000000000000000000000033e1b14a7c380e95a5445898d0800000000000000000000000000000000000000000000000000000000000000000000000000000032d9ad2a3c476d56263a68b8b1000000000000000000000000000000000000000000000000000005cad4e3c47cd57a94068b8b1008000000000000000000000000019ef589f324bd74b911f2640684000000000000000000000000000000000000000000000000000030d899261ba68b95a53e5880d03a32dcb35a3be76bd6293a688820000000000000000000000000067c37ac52930e0345688b131a100000000000000000000000000000000000000000000000000000bd4a7c380f5a2e4a7cb1320100e8cb5a9ca8eedaac5298e9716200000000000000000000000000000000000000000000000000000cb729c788f9aaf529901a222c40000000000000000000000000000000000000000000000000000172cca88edaaf589901d2e444020000000000000000000000000067c34a6497ae9a2b4a7cb101a0745cb35a5477cbd6294074d0b0400000000000000000000000000cf86f58a53e4c374d12a2263420000000000000000000000000000000000000000000000000000186f4f990e0345c9511f2c40201d196cd6a71e23b58a531d345c40000000000000000000000000000000000000000000000000000196b5388f9aaf529901a2e445820000000000000000000000000067bd627c980f5d2e567c990080745ca729f3b6ab13203a5c8880400000000000000000000000000cf86c52990deba5cad29620340e8cb72cca8ef9daf5280e9a222c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030dea53e6407ad12a23e5899003a2cd6a72a3c46ab149d345c588000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bd627cc9301d2e5688f901a100e8b9669c47ced7ac4c74b911008000000000000000000000000019f0d8a5324c37ad172b3e58681d196cd694f9daf58a501a222c10000000000000000000000000033deb14a7c98701d345694b1308000000000000000000000000000000000000000000000000000061a53e64380f572544589900807465b34e54788edaa94c74d0b10000000000000000000000000000000000000000000000000000065b95a3c46abd320345c88b1008000000000000000000000000019ef4f992603d74ad11f2640681d172cd39511f355eb101d2e2010000000000000000000000000033e1b14a64986f5d345c94f901a000000000000000000000000000000000000000000000000000061bd627c98701d3456951161a100000000000000000000000000000000000000000000000000000c37a94c8701eb45c88f9626100e8cb66b539511db558a531a2e2c0000000000000000000000000000000000000000000000000000cb72b538ef9aa94c80b91162010000000000000000000000000033d89f3203d74b95a2264068403a2e59a72a23e76d57a64074888000000000000000000000000000000000000000000000000000032dcb35a54776bd6203a6888b0400000000000000000000000000cf86f529f2603a68ad2a22c4c68000000000000000000000000000000000000000000000000000186f529f321bd68b92a23e4c804000000000000000000000000000000000000000000000000000000000000000000000000000000196e56a71e23e5ea531a2e444020000000000000000000000000067bd6264980f572b447c98d0807459a72a23e76d57ac4c80b910400000000000000000000000000
set_option maxRecDepth 32768 in
def slot (t i : ℕ) := (table >>> (7*(15*t+i)))  %  128
set_option maxRecDepth 32768 in
set_option maxHeartbeats 240000000 in
theorem slot_count : ∀ t j : Fin 105, pass t.val 0 = true →
    vec 1 (fun i => if slot t.val i = j.val then 1 else 0) 15 =
      (if pass t.val j.val && pass j.val 0 then 1 else 0) := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem slot_small : ∀ t : Fin 105, ∀ i : Fin 15, slot t.val i.val < 105 := by decide +kernel
variable {a : Book} {t u j : ℕ} (h : Sound a) (hu : u < a.q - 1) (ht : t < 105)
    (ha : pass t 0 = true)
set_option maxRecDepth 32768 in
def lookup (f : ℕ → ℕ) (j : ℕ) : ℕ := Nat.casesOn (motive:=fun _ => ℕ) j (f 0) (fun k => f (k+1))
set_option maxRecDepth 32768 in
lemma lookup_eq (f : ℕ → ℕ) (j : ℕ) : lookup f j = f j := by cases j <;> rfl
set_option maxRecDepth 32768 in
def cash15 (a : Book) (t u r g : ℕ) :=
  vec 1 (fun i => lookup (tab a u r g) (slot t i)) 15
set_option maxRecDepth 32768 in
def excess15 (a : Book) (w t u r : ℕ) :=
  Multi.pool a.toGrid (fun g => cash15 a t u r g * vec R (lane32 w) 128) (r-1)
set_option maxRecDepth 32768 in
def cost15 (a : Book) (w t u : ℕ) : List ℕ → ℕ
  | [] => 0
  | r::l => excess15 a w t u r + cost15 a w t u l
set_option maxRecDepth 32768 in
def rebate15 (a : Book) (w t u : ℕ) (l : List ℕ) :=
  Multi.Third.diff a.width (cash15 a t u 0 0 * vec R (lane32 w) 128) (cost15 a w t u l)
include h hu
set_option maxRecDepth 32768 in
lemma tab_zero (hj : j < 105) (hn : pass j 0 ≠ true) (r g : ℕ) :
    tab a u r g j = 0 := by
  rw [tab,(ticket_spec (r:=r) (g:=g) h hu hj).2]
  apply sum_eq_zero
  intro p hp
  exfalso
  have hm : p ∈ allFresh a u [] (fun _ => 0) := by
    refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,mem_range.mpr hj,?_⟩,by simp [Allowed]⟩
    exact claim_iff.mpr ⟨(claim_iff.mp hp).1,Or.inl rfl⟩
  exact hn (((ticket_spec (r:=r) (g:=g) h hu hj).1 p hp).2.2.1 ▸ all_active h hu hm)
include ht ha
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2500000 in
lemma cash15_eq (r g : ℕ) : cash15 a t u r g = funds a t u r g := by
  simp only [cash15,vec_one,funds,lookup_eq]
  calc
    _ = ∑ i ∈ range 15, ∑ j ∈ range 105, if slot t i = j then tab a u r g j else 0 := by
      refine sum_congr rfl fun i hi => ?_
      have hi' := slot_small ⟨t,ht⟩ ⟨i,mem_range.mp hi⟩
      rw [sum_ite_eq (range 105) (slot t i),ite_eq_left (mem_range.mpr hi')]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j hj => ?_
      have hc := slot_count ⟨t,ht⟩ ⟨j,mem_range.mp hj⟩ ha
      dsimp only at hc
      rw [vec_one] at hc
      calc
        _ = (∑ i ∈ range 15, if slot t i = j then 1 else 0) * tab a u r g j := by
          rw [sum_mul]
          refine sum_congr rfl fun i _ => ?_
          split <;> simp
        _ = _ := by
          rw [hc]
          by_cases hq : pass j 0 = true
          · simp [hq]
          simp [tab_zero h hu (mem_range.mp hj) hq]
set_option maxRecDepth 32768 in
lemma cost15_eq (w : ℕ) (l : List ℕ) : cost15 a w t u l = cost a w t u l := by
  induction l with
  | nil => rfl
  | cons r l ih => simp only [cost15,cost,ih,excess15,excess,amount,cash15_eq h hu ht ha]
set_option maxRecDepth 32768 in
theorem rebate15_eq (w : ℕ) (l : List ℕ) : rebate15 a w t u l = rebate a w t u l := by
  rw [rebate15,rebate,amount,cash15_eq h hu ht ha,cost15_eq h hu ht ha]
end SignedReflection.Reciprocal.Micro.Joint.Seq.Project
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Project
set_option maxRecDepth 32768 in
def sub9 (l : List ℕ) (r g : ℕ) :=
  l.filter fun x => decide (primeOf x  %  r / 9 = g)
set_option maxRecDepth 32768 in
def look (f : ℕ → List ℕ) (j : ℕ) : List ℕ :=
  Nat.casesOn (motive:=fun _ => List ℕ) j (f 0) (fun k => f (k+1))
set_option maxRecDepth 32768 in
lemma look_eq (f : ℕ → List ℕ) (j : ℕ) : look f j = f j := by cases j <;> rfl
set_option maxRecDepth 32768 in
def sub3 (l : List ℕ) (r g : ℕ) :=
  (look (sub9 l r) (g/3)).filter fun x => decide (primeOf x  %  r / 3 = g)
set_option maxRecDepth 32768 in
def sub1 (l : List ℕ) (r g : ℕ) :=
  (look (sub3 l r) (g/3)).filter fun x => decide (primeOf x  %  r = g)
set_option maxRecDepth 32768 in
lemma sub3_eq (l : List ℕ) (r g : ℕ) :
    sub3 l r g = l.filter fun x => decide (primeOf x  %  r / 3 = g) := by
  rw [sub3,look_eq,sub9,List.filter_filter]
  congr 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  omega
set_option maxRecDepth 32768 in
lemma sub1_eq (l : List ℕ) (r g : ℕ) :
    sub1 l r g = l.filter fun x => decide (primeOf x  %  r = g) := by
  rw [sub1,look_eq,sub3_eq,List.filter_filter]
  congr 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  omega
set_option maxRecDepth 32768 in
def tab3 (a : Book) (u r g j : ℕ) :=
  charge a.toData (if r = 0 then a.extra u j else sub1 (a.extra u j) r (g+1))
set_option maxRecDepth 32768 in
lemma tab3_eq (a : Book) (u r g : ℕ) : tab3 a u r g = tab a u r g := by
  funext j
  unfold tab3 tab choices select
  split
  · rename_i hr
    simp [hr]
  · rename_i hr
    simp [hr,sub1_eq]
set_option maxRecDepth 32768 in
def cash3 (a : Book) (t u r g : ℕ) :=
  vec 1 (fun i => lookup (tab3 a u r g) (slot t i)) 15
set_option maxRecDepth 32768 in
def excess3 (a : Book) (w t u r : ℕ) :=
  Multi.pool a.toGrid (fun g => cash3 a t u r g * vec R (lane32 w) 128) (r-1)
set_option maxRecDepth 32768 in
def cost3 (a : Book) (w t u : ℕ) : List ℕ → ℕ
  | [] => 0
  | r::l => excess3 a w t u r + cost3 a w t u l
set_option maxRecDepth 32768 in
def rebate3 (a : Book) (w t u : ℕ) (l : List ℕ) :=
  Multi.Third.diff a.width (cash3 a t u 0 0 * vec R (lane32 w) 128) (cost3 a w t u l)
set_option maxRecDepth 32768 in
lemma cost3_eq (a : Book) (w t u : ℕ) (l : List ℕ) : cost3 a w t u l = cost15 a w t u l := by
  induction l with
  | nil => rfl
  | cons r l ih => simp only [cost3,cost15,ih,excess3,excess15,cash3,cash15,tab3_eq]
set_option maxRecDepth 32768 in
theorem rebate3_eq {a : Book} {t u : ℕ} (h : Sound a) (hu : u < a.q-1) (ht : t < 105)
    (ha : pass t 0 = true) (w : ℕ) (l : List ℕ) : rebate3 a w t u l = rebate a w t u l := by
  rw [←rebate15_eq h hu ht ha,rebate15,rebate3,cost3_eq]
  simp only [cash3,cash15,tab3_eq]
end SignedReflection.Reciprocal.Micro.Joint.Seq.Project
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Project
def averageFields (d x : ℕ) : ℕ → ℕ
 | 0 => 0
 | i+1 => ((x % R)/d) + (averageFields d (x >>> 88) i <<< 88)
def completed (n : ℕ) (f : ℕ → ℕ) (t : ℕ) :=
  if pass t 0 then f t else
  let s := vec 1 (fun i => if peer t i then f i else 0) 105
  if mult t = 1 then s else averageFields (mult t) s n
lemma completed_pass (n : ℕ) (f : ℕ → ℕ) (t : ℕ) (ht : pass t 0 = true) :
    completed n f t = f t := by rw [completed,ite_eq_left ht]
end SignedReflection.Reciprocal.Micro.Joint.Seq.Project
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
def fee29 : ℕ := 0x9836eb016413a3023bb9a0031fc1f90410ce04050f87ec061ca3280738dd1f0864fdbd09a1d8310af04ba10c5143e00dc5ba680f4eb73310ed51a912a2b1c5147011341656bc8a185814c21a75906f1cb0bd8b1f0b43292186e33624257cb926e90dcb29d3b64f2ce7ba743027859f3395adab3734f6723b0855b23f12f73c4358419c47dbdba44ca1b1b651adfc955705483f5cac7bd762a8e2ab6900360d6fb8a80776d8f0457e6859d0866ed2df8ef4fe97980449a9a1a700d7abe86bafb6d4ea45c27a1806cee6f379debf306ee86352dce4bab78ce0e4261bdd27ddb6d8c6d36ad3aec33fcdcb1e51c7049553bf40a227b660f8aeac42d94fa0be3c4f93a4cb8484c09dd273d29fb26090913b4aa27707319f4d261508ba9100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def fee30 : ℕ := 0x9843db01643275023bec07032009c804112d340510009d061d37a307398fdd0865d16609a2cfa40af169f50c528c690dc730bd0f505f3510ef2f8412a4c9fb147268a01659586a185afabe1a78c6a31cb44a8e1f0f2e1b218b33c7242a3b3926ee433529d96c5d2cedfba8302e5d59339d283e373d21353b113f1b3f1caefa4362d8b347e7648b4cae407d51bba70a571426185cbca6e362ba77076913525c6fcd6db476ef83d07e80e31986897d858f11fa5c9823cae5a1c940faac0da9d1b6fd6bccc2a6295dcf16e8e8def3feb9e89b9d91e4f3741ee11d3b20dd615388d9007edfd3e86f37ce048c14c73d7af8bf78a8adb697b9beac77dc8aa0f0f41493d4910784ecac5f73fa0ee460b24de04abd3a4731b191851510ae0500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def fee31 : ℕ := 0x984ff601644f4b023c1b2e03204cf60411864005107185061dc28b073a37130866976809a3b7200af275cf0c53bfbf0dc88eed0f51ebdc10f0ee8b12a6bf9914749960165bc934185db0dc1a7bc7cc1cb79cec1f12d857218f3d14242eab5d26f3229929dec4172cf3d58e3034c41033a4274b3744c5143b1995543f25c639436cc0e147f22eef4cb9ffdd51c86fca57220e675ccbc6e662cae90a692533086fe0dc4e7704a27b7e97d72486a26fbd8f2d176f984143cba1e94b6eac3080d8b7235052c2cf62e0cf43c640df2564dde8d0468de528879ee152a15edd971455d93671dad41e62acce3a4558c772b4e5bfad11dfb6caf27baca97436a12066309401418a8515e346741ef2ca60d1dd504ad6438331c2a83015181e2700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def fee32 : ℕ := 0x985b4e01646a53023c476203208bf00411d9bb0510db5e061e44c3073ad3d60867510909a490240af370ec0c54dfe10dc9d7390f535fb810f291a112a895dc1476a714165e12f018603b981a7e98e11cbaba241f1647f0219305cd2432d48026f7b40729e3c6562cf951d5303ac45b33aab667374beeb53b21662a3f2e4c0343760a8c47fc4cae4cc5034651d46bfd572f18315cd9f4e962da53ec6935f5a96ff313ff77186f3b7ead5bee86b9d2d18f4682b0985ce522a207553aac512a6fb746d690c2f608cccf6dd5c3df53b49fe901a4f8e55a49e5e184b138ddc97916d96905a4d450f6eace6ca307c7a49b32bfde347fb6faf7abacd7f266a14ce12b942b2705853c86bf7441887160ef73ca4aedbc2c31d2ad71151f174700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def fee33 : ℕ := 0x9865f7016483b7023c70e80320c7190412282805113ecc061ebf18073b67180867ff6b09a55c010af45cd10c55ee8c0dcb0b9f0f54bd0b10f41b5212aa4fa0147894eb1660392d18629ee31a813e431cbda70b1f19823a219693cf2436bd1426fbfe9529e87ade2cfe79013040678a33b0dfc03752a9363b28bdbc3f364d93437ec41d4805cd784ccf5bd051dfae3e573b57b15ce746ec62e8cf9b6945b44170043109772b08c97ec192da86cfcb0b8f5e63919876d9c9a2238cfaac6fd943b76835a3c31a5715cf9558b2df7f35d9e930056de589082ae1b3b85bddf8cff9d99888b8d4807a6ace9bf347c7d37b4dc00c5cc7b72813d1ad039f3fa176aa06945282788560d2bc74620582610b3f344b03c8ab31e1ba221525a43700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def fee34 : ℕ := 0x986fff01649b9d023c97fd0320fec8041271f705119c62061f323a073bf1b10868a38a09a61be10af53ad50c56ed4a0dcc2de20f5605d210f58dd912abef67147a65b616623f0c1864de391a83bbcd1cc067e41f1c8be82199ec4a243a6acd2700088329ece88c2d0352943045b5d533b6ac4f3758fe633b2fa6be3f3dd6924386fa4b480ebf274cd9188e51ea46f25746debf5cf3d05862f6712f695485c170144c5f773c8a407ed4995e86e4786f8f74dcdd988f4794a23e1bcdac8cba0ab7879e2dc33c82a6cfba88a2dfa827f3e95bab80e5b50687e1dffb4fde255dfcd9c54052d4ad326acec87b0ac7ff9984c037cdfcb75288a9ad2cba65a19dfda794778d3f8582fc2374809956612568114b18892331efe432152bce8200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def fee35 : ℕ := 0x9879750164b226023cbcd6032133480412b78e0511f49e061f9ec8073c745e08693e4909a6d0c90af60c2a0c57dd7b0dcd3f8e0f573bcf10f6eb3512ad776c147c1bf1166427541866fcaf1a8614e81cc300771f1f6927219d13d4243de2b62703d75d29f115712d07e535304ab68233bc240a375ef6ed3b362aaa3f44f157438eb85a48172dff4ce246db51f444a45751bd2d5cffa25e63034b5d69627e7b70237c16774d0ba17ee6899186f7f7588f8a0d6698a65002a257261eaca7f45fb7a53b42c35cba5acfdd9892dfcec310e984d30fe5de8156e209b6c6de4f603ad9ef69c6d4d75c3ecef27764c8293259c060c3b2b77a906ead537c38a1c311fe949a7a2685a331cd749d6ddc613e12404b2c1a0831fd3f0e15319e9d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
