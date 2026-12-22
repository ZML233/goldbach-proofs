import Conjectures.Goldbach.ZwsAllSpectral.Reflect10
import Conjectures.Goldbach.ZwsAllSpectral.Reflect11
import Conjectures.Goldbach.ZwsAllSpectral.Reflect13
import Conjectures.Goldbach.ZwsAllSpectral.Reflect14
import Conjectures.Goldbach.ZwsAllSpectral.Reflect15
import Conjectures.Goldbach.ZwsAllSpectral.Reflect16
import Conjectures.Goldbach.ZwsAllSpectral.Reflect17
import Conjectures.Goldbach.ZwsAllSpectral.Reflect18
import Conjectures.Goldbach.ZwsAllSpectral.Reflect19
import Conjectures.Goldbach.ZwsAllSpectral.Reflect20
import Conjectures.Goldbach.ZwsAllSpectral.Reflect21
import Conjectures.Goldbach.ZwsAllSpectral.Reflect23
import Conjectures.Goldbach.ZwsAllSpectral.Reflect32
import Conjectures.Goldbach.ZwsAllSpectral.Reflect33
import Conjectures.Goldbach.ZwsAllSpectral.Reflect34
import Conjectures.Goldbach.ZwsAllSpectral.Reflect35
import Conjectures.Goldbach.ZwsAllSpectral.Reflect36
import Conjectures.Goldbach.ZwsAllSpectral.Reflect38

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
def plan29 : Plan := ⟨d29,[19,17,13,11],fun w => (advance stage29_17 (advance stage29_13 (advance stage29_11 (packet d29 w))))⟩
theorem fee29_zero : lane32 fee29 0 = 0 := by decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
theorem reserve29 {a : Multi.Grid} {w : ℕ} {value : ℕ → ℕ} {l : List ℕ}
    (q : ℕ) (prev : Paid a w l value) : Paid a w (q::l) value := by
  refine ⟨prev.base, prev.zero, prev.raw, ?_⟩
  intro f t k hf hk s hs
  refine prev.bound (f:=f) (t:=t) (k:=k) (fun r hr => hf r (List.mem_cons_of_mem _ hr)) hk s ?_
  intro p hp
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hs p hp
  exact ⟨h₁,h₂,h₃,h₄,fun j hj => h₅ j (List.mem_cons_of_mem _ hj)⟩
set_option maxHeartbeats 12500000 in
theorem receipt29 : Ready plan29 fee29 := by
  have s0 := initial (a:=d29) ok29 fee29_zero
  have s1 := Project.progress receipt29_11.release s0
  have s2 := Project.progress receipt29_13.release s1
  have s3 := Project.progress receipt29_17.release s2
  have s4 := reserve29 19 s3
  exact s4
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
def coeff29 : ℕ := SignedReflection.Reciprocal.Micro.Joint.Multi.Tight.coeff27
def J596 : ℕ := 0x604f1e37013bdba0000000601bb7680ce83ab00000005fe8685313af86700000005fb5337027cefa600000005f821c9317b58b700000005f4f2f5c992437e00000005f1c5ea696ff72300000005ee9a7695bfcca000000005eb70cd3a841a2700000005e849f410c642a800000005e525a7598e1b7200000005e2036b0b97788c00000005dee359bdf0e7b700000005dbc59e4174e8f900000005d8aa5bfdc2e86e00000005d5923c14011a4a00000005d27d72ab910bb000000005cf6b636fc5c4ea00000005cc5b824cac285e00000005c94eab25f7ed1b00000005c6450b359f688700000005c33f39c79deaa600000005c03cec6a81e6d800000005bd3e0c1e2cd18b00000005ba431286bc1b6b00000005b74bab70388ce700000005b456de3ef3f04f00000005b165e1d4499b8c00000005ae786b134270e100000005ab8e9a5be122e200000005a8a8acc496e18900000005a5c6606fb8226d00000005a2e815106c0f4d00000005a00ebe8023f050000000059d3aa5b413315d000000059a6b420f8841670000000597a0be836e90390000000594db2c06c2428700000005921abf5990001b000000058f5f60ea45c839000000058ca9716051130b0000000589f8df3cfee4e000000005874e85341f07940000000584aad98783857600000005820dc00f9ce212000000057f784726bf96ce000000057cea34f2f43e54000000057a63e706adce7c0000000577e515a9b92f1100000005756e2a0c5e0ee900000005730042739b25fd00000005709af296a1a813000000056e3e8caaa5fb4f000000056bea08cb48a61a00000005699dc679b9923000000005675967a4340f0700000005651bd3bb6d93460000000562e54a4e78d9db0000000560b5e02f85acf7000000055e8bf99f36f311000000055c68d666e2dc9e000000055a4afbcf82179c0000000558322bfd072e3700000005561dee55d0fb8600000005540c94c37681fd0000000551fcbcb064ac42000000054feb65e01111c9000000054dd88321cdb61d000000054bc43607f0801a0000000549addad487762b000000054796baa696946f00000005457e2f1991f56a000000054363f9b465d638000000054148a4943fb243000000053f2b86d38403ba000000053d0c5a59f1d031000000053aebb812146b590000000538c93afb183cb60000000536a52c17225df40000000534802829ef7555000000053258c77153e397000000053030732c3bcfb8000000052e06561efb5283000000052bda9259dd9c1e0000000529accb796afed300000005277d5a0c715dfa00000005254cc6add994c600000005231b84af285f070000000520e8eeda07226e000000051eb49f638825c0000000051c7de6b128991f000000051a4579efeb80d000000005180afca6cdecd00000000515cf45f09fd03b000000051391d50307e1870000000511527074ce5d61000000050f110f060aca56000000050ccd89482f7f33000000050a8906bea24b7d000000050843600becbbee0000000505fbe1946430a50000000503b268603bff6d00000005016700a1d5e3b400000004ff1a730570bcf200000004fcccbb39e2ec5800000004fa7d0a7ca571c900000004f82b8a7566ab2800000004f5d8cca7fb043800000004f38461c23afa3e00000004f12ddd76034b2600000004eed57a1843a47b00000004ec7b7164d2343000000004ea1ff0873bc1b400000004e7c1e53e51b9fd00000004e561e8659ab20000000004e300954931823b00000004e09d9a76329d7400000004de389429b6911b00000004dbd2350a1ccdc400000004d9699ddc7a323c00000004d6feec8cef4e1b00000004d492339a7fc2c900000004d2233c3857937600000004cfb2f19ef6426a00000004cd41efec6fef2f00000004cace98a6aa57cd00000004c858e1b8ea8b4d00000004c5e2157c0b006800000004c36a292a3f3efa00000004c0ef64be003fa900000004be71db54766ccb00000004bbf35e8310297b00000004b97361fafd720100000004b6f216f614edf500000004b46de429d4221300000004b1e7e0c6810d8100000004af60184770703400000004acd6c8d6d9df3300000004aa4b7c33e523ec00000004a7bf5cde9343e200000004a5309162c0d8a600000004a29e30133aa58000000004a009e915069e1e000000049d758f90621752000000049adf7ba58f8bc200000004984726c59299930000000495acd0c94fe7db00000004930fe756c54bf400000004906f92a39f4b33000000048dcdb1f90760a9000000048b29936fa587ac000000048883c6ebb9ae850000000485dc91813db86a000000048333339150e1e7000000048086b6ad84379c000000047dd789f4fbac95000000047b263ea646eb50000000047873397f7184d00000000475be3336c13ee80000000473052b1c55b77900000004704a2fbca9ab38000000046d8e3e502659b4000000046acf9a6d55d87d00000004680e897ce77b4f00000004654bf2486a763c000000046287cd95f1937b000000045fc234bf30569a000000045cfa902bad6cd2000000045a30b779af303c0000000457650006369f0d000000045497e17cdb21ad0000000451c93b196272cd000000044ef82f3d0600cd000000044c242bdbcfa85700000004494d54fc7be19f0000000446744dc45beb4000000004439930285513ec0000000440bcc855247018000000043dddee81a560d7000000043afc4448b9111d00000004381917bee3f88700000004353438f6d69f0b00000004324ddf8f0717df000000042f649db236ef4c000000042c788233101feb000000042988b4fe6f29ca0000000426965948644b6b0000000423a2f08bdf58730000000420ac92534bf0bb000000041db38f29fc20e6000000041ab71614ba21750000000417b893662828320000000414b75307a995030000000411b4e2fc5ca80e000000040eb12261030d23000000040bab641069097c0000000408a317946223680000000405991460dbc00b00000004028dc4160f748800000003ff7ec2a83bffae00000003fc6d3a043bf55b00000003f95a7a52ea197300000003f644931432951f00000003f32cca9e07023e00000003f013ed510541bf00000003ecf7e6fc2a01fb00000003e9d9869428cdb800000003e6b8dda177bef300000003e394695c7c8b5a00000003e06dd5fd44535f00000003dd44013f28ffb400000003da169f0a1103cf00000003d6e86b1247209f00000003d3b8e221dfda0b00000003d0858f9772391900000003cd4ffdef01cba500000003ca177b748dccb600000003c6dae1ddb01ed100000003c39c0372ec4b0d00000003c05923df32c29300000003bd135acbd3506e00000003b9cb4daaca05ae00000003b681216df0b29800000003b3371889bbf81e00000003afe99597920e7800000003ac999ccd49e66b00000003a946e2f595ef1d00000003a5f1c1df6d7c1c00000003a29a349535c295000000039f40fd5ca6a7e4000000039be4b0c7d4a41d0000000398849e9de66f340000000395256f7d726c6c0000000391c0d00b0c19b9000000038e57a06ff0e29d000000038aeb1a49e9f3ad00000003877c9942fefd5200000003840b36cd14caaa0000000380963508dbb5da000000037d1f9ca92addbd0000000379a5a6f2cd732e00000003762c1cdf494f350000000372afd19692d90d000000036f30d984825990000000036bad944c7587f5000000036827e491944d2400000003649de487f07e1b0000000361103de22e5a82000000035d7f4433810aef0000000359ed4da877f84000000003565ab5542a173d0000000352c4cf3e8bfa11000000034f2b0b4be15e39000000034b8ef4c38086d30000000347ef5c186ef90200000003444bfc1070819f0000000340a6179cad4d48000000033cfef137542a6b0000000339550ac9bfa82e0000000335a7e31bf85a2f0000000331f7cd43c07a5a000000032e447e7487196b000000032a8e1e7dc60b990000000326d471b780b95d000000032318c51eb203c7000000031f594183fddf8d000000031b957a3399d9ba0000000317d02ef1fe6623000000031405814c1b619500000003103669042cd696000000030c642a0a944cae00000003088e83dcd7f55b0000000304b51050fe76540000000300d7559959e94400000002fcf5a893ed54ab00000002f910df3a6ea65c00000002f529b636216bf600000002f13eed2554606a00000002ed5075ad373c4f00000002e95fba1fbda94700000002e56eb6b3d2409c00000002e17a2ee988109300000002dd831e46ccf11e00000002d987ec5218fbff00000002d588e6ae77ac9900000002d1861417c66fc600000002cd7e1b383256ac00000002c973b792815da000000002c5678f8a03321f00000002c157dbc927bd0a00000002bd44334b695ec200000002b92c51d574463a00000002b50f2fe96f943400000002b0ec3f50dedc7800000002acc6483de6000d00000002a8a1280ac4327f00000002a47e0b8d287d6800000002a0560ff0da1724000000029c25d3dafbb38f0000000297f0d635851bd00000000293b60eb35bf27e000000028f786242ec5185000000028b37a9499bd3350000000286f55d87741eea0000000282b04bcb813862000000027e686e51bb5773000000027a1e71e0cf0eb30000000275ccf3ce9637d2000000027179172e00bea5000000026d2498745e0da30000000268cd8179db0b3c00000002647251db30534300000002601431c5618999000000025bb15afb6e35b1000000025748ba787136250000000252dab764d3b831000000024e684c4331b5d80000000249efb7b4228506000000024572b2a5a681d30000000240f7cb96239355000000023c77c5212a49410000000237f46c37523b6800000002336bc4c775aa5e000000022edea52ca77f99000000022a4c9db20f214a0000000225b3a2909933880000000221157b4d129e38000000021c72fe46cb2ff80000000217cb66521627880000000213207e3970cbb4000000020e70206f1898ea0000000209ba3e30ccc7b00000000204ffa6fca4793e00000002003f7767e8f73400000001fb7c994fb1b19e00000001f6b618a1dc7aec00000001f1ea4f45f3efe300000001ed18fb4d4044d000000001e8463a75df85c000000001e371fbb7c4ab1a00000001de9a332ff4590800000001d9bee89a85bd2500000001d4dcf809e42bf600000001cff8840de7b54800000001cb1008cea6af2100000001c62287a3bd332500000001c12fd6284d34e300000001bc3858bab0f14600000001b73aa02ad51a0800000001b23ad8299474f600000001ad356e2df7301000000001a82d1514bf6b1a00000001a31e96dd30435f000000019e099e76640a0e0000000198f06300155a2c0000000193d12b7f742fe7000000018eaa6e4f1c900800000001897f2b18c3898500000001844ffd7dab3f8b000000017f1d692a87d53b0000000179e398885db45a0000000174a942a2c19d40000000016f703743e5fb01000000016a320090f23ee90000000164ed89d8310d86000000015fa14d1fb77161000000015a5117e45893160000000154feb0c470cdc0000000014fa66e4f4456fc000000014a4aff850831b20000000144ecde46165509000000013f87b3140b6ed1000000013a1d67b1a7d1140000000134abbf340e163c000000012f326bf817c5d10000000129b87e4ea5630c000000012438f74d407cf1000000011eb73dfd719a250000000119304bcb5ee1e90000000113a3e53dfb1987000000010e12689ffbf1ca00000001087ebb5bb074c40000000102e2764fc8912d00000000fd43c80d057acf00000000f7ac50692ec65e00000000f211b70e4c4b0d00000000ec713fe316c4dc00000000e6cb05f50f5b0b00000000e11ca699c1ce4f00000000db6bf6c75fcfd600000000d5be34afb2910600000000d010ea28facb8c00000000ca65694437e2f700000000c4ba8ebc29f88500000000bf1aaddf5b055100000000b976fb90a4cb2a00000000b3d10aded47bd900000000ae2d4b5c2748f700000000a8969ba4da449f00000000a302f62a5ce580000000009d6ef68542e1c40000000097e0270aa650d1000000009256ae2efd0d35000000008cd9de522c2aed000000008763503507c9420000000081f29236ec4c46000000007c8ad192626a1e00000000772934d776dd750000000071cd5492a05e47000000006c7f3cb4b0dca5000000006739a35b4b51a70000000061fcb74dd0eba7000000005ccfc6d3b085cb0000000057ae75d98af31700000000529fe55eb8708b000000004da636290bb4a10000000048c0543601a1e80000000043ee56d298daac000000003f353f8652380d000000003a970029eef5220000000036145d3c0122f40000000031ae1432b9a4db000000002d650643694c5000000000294013e7defe8b000000002549caacc021de000000002181682eada328000000001de5accb59b2e2000000001a79ddc65ba4790000000017423ef3b672b5000000001444900c3aafaf00000000117cf5a31e692d000000000eeb80ddaead40000000000c92329141051c000000000a7192807e895d000000000887f8b39d9c3b0000000006d475c80a27820000000005584b54e1a7c5000000000413ee05ba2d790000000003011b4fb420a8000000000221584923423300000000016fd05311054d0000000000e72f7cb953d9000000000085e4791d984c000000000043942c85eadf00000000001a4db80e1c4b0000000000066cdab8f5220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem priceVerified29 : Fine.Verified 29 fee29 coeff29 := by
  exact ⟨by decide, by decide +kernel⟩
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
def hull29 (t : ℕ) := planned plan29 fee29 t
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
lemma hull29_eq (t : ℕ) (_ht : t < 105) : hull29 t = planned plan29 fee29 t := rfl
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
def cached29 (t : ℕ) :=
  vec 1 (fun j => Ext.stripAt plan29.toData j * Cmp.clip plan29.width
    (Multi.remember 105 hull29 (turn t j))) 105
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
lemma cached29_eq (t : ℕ) : cached29 t = joint plan29 fee29 t := by
  unfold cached29 joint jointAtom
  simp only [Multi.remember_eq _ _ _ (turn_lt _ _),hull29_eq _ (turn_lt _ _)]
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
def covers29 (t : ℕ) := Cmp.below 465 (cached29 t * 15) (J596 * score t)
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem auditAll29 : ∀ t : Fin 105, covers29 t.val = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem sieve596 : Sieve plan29 fee29 465 J596 := by
  refine ⟨receipt29,by decide,by decide +kernel,by decide +kernel,?_⟩
  intro t
  rw [←cached29_eq]
  exact (auditAll29 t)
end SignedReflection.Reciprocal.Micro.Joint.Seq
namespace ChenLoghat
def bounds29 (i : ℕ) : ℕ := [201668, 205156, 208664, 212194, 215746, 219324, 222928, 226559, 230219, 233907, 237625, 241376, 245159, 248976, 252826, 256709][i]?.getD 0
end ChenLoghat
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
def b29 : Ext.Slice := ⟨28,50,149,by decide,by decide⟩
theorem packet29 : Packet plan29 b29 11075 465 fee29 coeff29 J596 := by
  exact ⟨by decide,by decide,enabled50,limit50,by decide +kernel,by decide,by decide,by decide,by decide,sieve596,priceVerified29⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 32768 in
theorem paid29 : ∀ i : Fin 16, Ext.bill b29 i.val J596 (ChenLoghat.bounds29 i.val) 935 4096 := by
  unfold Ext.bill
  decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Seq
namespace ChenLoghat
open Real SpectralChen.Intervals.Rows SignedReflection.Reciprocal.Micro
open SignedReflection.Reciprocal.Micro.Joint
open SignedReflection.Reciprocal.Micro.Joint.Seq
theorem reflected29 {N i : ℕ} (hn : 4 ≤ N) (hi : i < 16)
    (hl : 28+(i:ℝ)/16 ≤ log N) (hu : log N ≤ 28+((i:ℝ)+1)/16) :
    (∑ p ∈ SpectralChen.Intervals.Rows.rows .first N (exp (50/16)), ChenLoghat.weight N p * triples (exp (149/16)) (N-p) / 2) ≤
      ((bounds29 i:ℝ)/1000000) * B .first N (exp (50/16)) := by
  have hv : ((↑(935:ℕ):ℝ)/(↑(4096:ℕ):ℝ))*((score N:ℝ)/15) ≤
      Seq.loss [19,17,13,11] N * V N (exp ((b29.z:ℝ)/16)) := by
    have hx := Seq.v50 N
    norm_num [b29] at hx ⊢
    exact hx
  have hh := packet29.reflection hn hi (by decide) (paid29 ⟨i,hi⟩) hv
  dsimp [b29] at hh
  exact hh hl hu
end ChenLoghat
end
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
def plan30 : Plan := ⟨d30,[23,19,17,13,11],fun w => (advance stage30_19 (renew stage30_17 stage29_17 (renew stage30_13 stage29_13 (renew stage30_11 stage29_11 (packet d30 w)))))⟩
theorem fee30_zero : lane32 fee30 0 = 0 := by decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
theorem reserve30 {a : Multi.Grid} {w : ℕ} {value : ℕ → ℕ} {l : List ℕ}
    (q : ℕ) (prev : Paid a w l value) : Paid a w (q::l) value := by
  refine ⟨prev.base, prev.zero, prev.raw, ?_⟩
  intro f t k hf hk s hs
  refine prev.bound (f:=f) (t:=t) (k:=k) (fun r hr => hf r (List.mem_cons_of_mem _ hr)) hk s ?_
  intro p hp
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hs p hp
  exact ⟨h₁,h₂,h₃,h₄,fun j hj => h₅ j (List.mem_cons_of_mem _ hj)⟩
theorem nondec29_30 : ∀ i : Fin 128, lane32 fee29 i.val ≤ lane32 fee30 i.val := by decide +kernel
theorem link30_11 : Project.Link stage30_11 stage29_11 fee30 fee29 :=
  ⟨receipt30_11.release,receipt29_11.release,fee29_zero,rfl,rfl,by decide,by decide,nondec29_30⟩
theorem link30_13 : Project.Link stage30_13 stage29_13 fee30 fee29 :=
  ⟨receipt30_13.release,receipt29_13.release,fee29_zero,rfl,rfl,by decide,by decide,nondec29_30⟩
theorem link30_17 : Project.Link stage30_17 stage29_17 fee30 fee29 :=
  ⟨receipt30_17.release,receipt29_17.release,fee29_zero,rfl,rfl,by decide,by decide,nondec29_30⟩
set_option maxHeartbeats 12500000 in
theorem receipt30 : Ready plan30 fee30 := by
  have s0 := initial (a:=d30) ok30 fee30_zero
  have s1 := Project.progress_reuse link30_11 s0
  have s2 := Project.progress_reuse link30_13 s1
  have s3 := Project.progress_reuse link30_17 s2
  have s4 := Project.progress receipt30_19.release s3
  have s5 := reserve30 23 s4
  exact s5
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
def plan31 : Plan := ⟨d31,[23,19,17,13,11],fun w => (renew stage31_19 stage30_19 (renew stage31_17 stage29_17 (renew stage31_13 stage29_13 (renew stage31_11 stage29_11 (packet d31 w)))))⟩
theorem fee31_zero : lane32 fee31 0 = 0 := by decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
theorem reserve31 {a : Multi.Grid} {w : ℕ} {value : ℕ → ℕ} {l : List ℕ}
    (q : ℕ) (prev : Paid a w l value) : Paid a w (q::l) value := by
  refine ⟨prev.base, prev.zero, prev.raw, ?_⟩
  intro f t k hf hk s hs
  refine prev.bound (f:=f) (t:=t) (k:=k) (fun r hr => hf r (List.mem_cons_of_mem _ hr)) hk s ?_
  intro p hp
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hs p hp
  exact ⟨h₁,h₂,h₃,h₄,fun j hj => h₅ j (List.mem_cons_of_mem _ hj)⟩
theorem nondec29_31 : ∀ i : Fin 128, lane32 fee29 i.val ≤ lane32 fee31 i.val := by decide +kernel
theorem nondec30_31 : ∀ i : Fin 128, lane32 fee30 i.val ≤ lane32 fee31 i.val := by decide +kernel
theorem link31_11 : Project.Link stage31_11 stage29_11 fee31 fee29 :=
  ⟨receipt31_11.release,receipt29_11.release,fee29_zero,rfl,rfl,by decide,by decide,nondec29_31⟩
theorem link31_13 : Project.Link stage31_13 stage29_13 fee31 fee29 :=
  ⟨receipt31_13.release,receipt29_13.release,fee29_zero,rfl,rfl,by decide,by decide,nondec29_31⟩
theorem link31_17 : Project.Link stage31_17 stage29_17 fee31 fee29 :=
  ⟨receipt31_17.release,receipt29_17.release,fee29_zero,rfl,rfl,by decide,by decide,nondec29_31⟩
theorem link31_19 : Project.Link stage31_19 stage30_19 fee31 fee30 :=
  ⟨receipt31_19.release,receipt30_19.release,fee30_zero,rfl,rfl,by decide,by decide,nondec30_31⟩
set_option maxHeartbeats 12500000 in
theorem receipt31 : Ready plan31 fee31 := by
  have s0 := initial (a:=d31) ok31 fee31_zero
  have s1 := Project.progress_reuse link31_11 s0
  have s2 := Project.progress_reuse link31_13 s1
  have s3 := Project.progress_reuse link31_17 s2
  have s4 := Project.progress_reuse link31_19 s3
  have s5 := reserve31 23 s4
  exact s5
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
def plan32 : Plan := ⟨d32,[23,19,17,13,11],fun w => (renew stage32_19 stage30_19 (renew stage32_17 stage29_17 (renew stage32_13 stage29_13 (renew stage32_11 stage29_11 (packet d32 w)))))⟩
theorem fee32_zero : lane32 fee32 0 = 0 := by decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
theorem reserve32 {a : Multi.Grid} {w : ℕ} {value : ℕ → ℕ} {l : List ℕ}
    (q : ℕ) (prev : Paid a w l value) : Paid a w (q::l) value := by
  refine ⟨prev.base, prev.zero, prev.raw, ?_⟩
  intro f t k hf hk s hs
  refine prev.bound (f:=f) (t:=t) (k:=k) (fun r hr => hf r (List.mem_cons_of_mem _ hr)) hk s ?_
  intro p hp
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hs p hp
  exact ⟨h₁,h₂,h₃,h₄,fun j hj => h₅ j (List.mem_cons_of_mem _ hj)⟩
theorem nondec29_32 : ∀ i : Fin 128, lane32 fee29 i.val ≤ lane32 fee32 i.val := by decide +kernel
theorem nondec30_32 : ∀ i : Fin 128, lane32 fee30 i.val ≤ lane32 fee32 i.val := by decide +kernel
theorem link32_11 : Project.Link stage32_11 stage29_11 fee32 fee29 :=
  ⟨receipt32_11.release,receipt29_11.release,fee29_zero,rfl,rfl,by decide,by decide,nondec29_32⟩
theorem link32_13 : Project.Link stage32_13 stage29_13 fee32 fee29 :=
  ⟨receipt32_13.release,receipt29_13.release,fee29_zero,rfl,rfl,by decide,by decide,nondec29_32⟩
theorem link32_17 : Project.Link stage32_17 stage29_17 fee32 fee29 :=
  ⟨receipt32_17.release,receipt29_17.release,fee29_zero,rfl,rfl,by decide,by decide,nondec29_32⟩
theorem link32_19 : Project.Link stage32_19 stage30_19 fee32 fee30 :=
  ⟨receipt32_19.release,receipt30_19.release,fee30_zero,rfl,rfl,by decide,by decide,nondec30_32⟩
set_option maxHeartbeats 12500000 in
theorem receipt32 : Ready plan32 fee32 := by
  have s0 := initial (a:=d32) ok32 fee32_zero
  have s1 := Project.progress_reuse link32_11 s0
  have s2 := Project.progress_reuse link32_13 s1
  have s3 := Project.progress_reuse link32_17 s2
  have s4 := Project.progress_reuse link32_19 s3
  have s5 := reserve32 23 s4
  exact s5
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
def plan33 : Plan := ⟨d33,[29,23,19,17,13,11],fun w => (advance stage33_23 (renew stage33_19 stage30_19 (renew stage33_17 stage29_17 (renew stage33_13 stage29_13 (renew stage33_11 stage29_11 (packet d33 w))))))⟩
theorem fee33_zero : lane32 fee33 0 = 0 := by decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
theorem reserve33 {a : Multi.Grid} {w : ℕ} {value : ℕ → ℕ} {l : List ℕ}
    (q : ℕ) (prev : Paid a w l value) : Paid a w (q::l) value := by
  refine ⟨prev.base, prev.zero, prev.raw, ?_⟩
  intro f t k hf hk s hs
  refine prev.bound (f:=f) (t:=t) (k:=k) (fun r hr => hf r (List.mem_cons_of_mem _ hr)) hk s ?_
  intro p hp
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hs p hp
  exact ⟨h₁,h₂,h₃,h₄,fun j hj => h₅ j (List.mem_cons_of_mem _ hj)⟩
theorem nondec29_33 : ∀ i : Fin 128, lane32 fee29 i.val ≤ lane32 fee33 i.val := by decide +kernel
theorem nondec30_33 : ∀ i : Fin 128, lane32 fee30 i.val ≤ lane32 fee33 i.val := by decide +kernel
theorem link33_11 : Project.Link stage33_11 stage29_11 fee33 fee29 :=
  ⟨receipt33_11.release,receipt29_11.release,fee29_zero,rfl,rfl,by decide,by decide,nondec29_33⟩
theorem link33_13 : Project.Link stage33_13 stage29_13 fee33 fee29 :=
  ⟨receipt33_13.release,receipt29_13.release,fee29_zero,rfl,rfl,by decide,by decide,nondec29_33⟩
theorem link33_17 : Project.Link stage33_17 stage29_17 fee33 fee29 :=
  ⟨receipt33_17.release,receipt29_17.release,fee29_zero,rfl,rfl,by decide,by decide,nondec29_33⟩
theorem link33_19 : Project.Link stage33_19 stage30_19 fee33 fee30 :=
  ⟨receipt33_19.release,receipt30_19.release,fee30_zero,rfl,rfl,by decide,by decide,nondec30_33⟩
set_option maxHeartbeats 12500000 in
theorem receipt33 : Ready plan33 fee33 := by
  have s0 := initial (a:=d33) ok33 fee33_zero
  have s1 := Project.progress_reuse link33_11 s0
  have s2 := Project.progress_reuse link33_13 s1
  have s3 := Project.progress_reuse link33_17 s2
  have s4 := Project.progress_reuse link33_19 s3
  have s5 := Project.progress receipt33_23.release s4
  have s6 := reserve33 29 s5
  exact s6
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
def plan34 : Plan := ⟨d34,[31,29,23,19,17,13,11],fun w => (advance stage34_29 (renew stage34_23 stage33_23 (renew stage34_19 stage30_19 (renew stage34_17 stage29_17 (renew stage34_13 stage29_13 (renew stage34_11 stage29_11 (packet d34 w)))))))⟩
theorem fee34_zero : lane32 fee34 0 = 0 := by decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
theorem reserve34 {a : Multi.Grid} {w : ℕ} {value : ℕ → ℕ} {l : List ℕ}
    (q : ℕ) (prev : Paid a w l value) : Paid a w (q::l) value := by
  refine ⟨prev.base, prev.zero, prev.raw, ?_⟩
  intro f t k hf hk s hs
  refine prev.bound (f:=f) (t:=t) (k:=k) (fun r hr => hf r (List.mem_cons_of_mem _ hr)) hk s ?_
  intro p hp
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hs p hp
  exact ⟨h₁,h₂,h₃,h₄,fun j hj => h₅ j (List.mem_cons_of_mem _ hj)⟩
theorem nondec29_34 : ∀ i : Fin 128, lane32 fee29 i.val ≤ lane32 fee34 i.val := by decide +kernel
theorem nondec30_34 : ∀ i : Fin 128, lane32 fee30 i.val ≤ lane32 fee34 i.val := by decide +kernel
theorem nondec33_34 : ∀ i : Fin 128, lane32 fee33 i.val ≤ lane32 fee34 i.val := by decide +kernel
theorem link34_11 : Project.Link stage34_11 stage29_11 fee34 fee29 :=
  ⟨receipt34_11.release,receipt29_11.release,fee29_zero,rfl,rfl,by decide,by decide,nondec29_34⟩
theorem link34_13 : Project.Link stage34_13 stage29_13 fee34 fee29 :=
  ⟨receipt34_13.release,receipt29_13.release,fee29_zero,rfl,rfl,by decide,by decide,nondec29_34⟩
theorem link34_17 : Project.Link stage34_17 stage29_17 fee34 fee29 :=
  ⟨receipt34_17.release,receipt29_17.release,fee29_zero,rfl,rfl,by decide,by decide,nondec29_34⟩
theorem link34_19 : Project.Link stage34_19 stage30_19 fee34 fee30 :=
  ⟨receipt34_19.release,receipt30_19.release,fee30_zero,rfl,rfl,by decide,by decide,nondec30_34⟩
theorem link34_23 : Project.Link stage34_23 stage33_23 fee34 fee33 :=
  ⟨receipt34_23.release,receipt33_23.release,fee33_zero,rfl,rfl,by decide,by decide,nondec33_34⟩
set_option maxHeartbeats 12500000 in
theorem receipt34 : Ready plan34 fee34 := by
  have s0 := initial (a:=d34) ok34 fee34_zero
  have s1 := Project.progress_reuse link34_11 s0
  have s2 := Project.progress_reuse link34_13 s1
  have s3 := Project.progress_reuse link34_17 s2
  have s4 := Project.progress_reuse link34_19 s3
  have s5 := Project.progress_reuse link34_23 s4
  have s6 := Project.progress receipt34_29.release s5
  have s7 := reserve34 31 s6
  exact s7
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
def plan35 : Plan := ⟨d35,[41,37,31,29,23,19,17,13,11],fun w => (advance stage35_31 (renew stage35_29 stage34_29 (renew stage35_23 stage33_23 (renew stage35_19 stage30_19 (renew stage35_17 stage29_17 (renew stage35_13 stage29_13 (renew stage35_11 stage29_11 (packet d35 w))))))))⟩
theorem fee35_zero : lane32 fee35 0 = 0 := by decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
theorem reserve35 {a : Multi.Grid} {w : ℕ} {value : ℕ → ℕ} {l : List ℕ}
    (q : ℕ) (prev : Paid a w l value) : Paid a w (q::l) value := by
  refine ⟨prev.base, prev.zero, prev.raw, ?_⟩
  intro f t k hf hk s hs
  refine prev.bound (f:=f) (t:=t) (k:=k) (fun r hr => hf r (List.mem_cons_of_mem _ hr)) hk s ?_
  intro p hp
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hs p hp
  exact ⟨h₁,h₂,h₃,h₄,fun j hj => h₅ j (List.mem_cons_of_mem _ hj)⟩
theorem nondec29_35 : ∀ i : Fin 128, lane32 fee29 i.val ≤ lane32 fee35 i.val := by decide +kernel
theorem nondec30_35 : ∀ i : Fin 128, lane32 fee30 i.val ≤ lane32 fee35 i.val := by decide +kernel
theorem nondec33_35 : ∀ i : Fin 128, lane32 fee33 i.val ≤ lane32 fee35 i.val := by decide +kernel
theorem nondec34_35 : ∀ i : Fin 128, lane32 fee34 i.val ≤ lane32 fee35 i.val := by decide +kernel
theorem link35_11 : Project.Link stage35_11 stage29_11 fee35 fee29 :=
  ⟨receipt35_11.release,receipt29_11.release,fee29_zero,rfl,rfl,by decide,by decide,nondec29_35⟩
theorem link35_13 : Project.Link stage35_13 stage29_13 fee35 fee29 :=
  ⟨receipt35_13.release,receipt29_13.release,fee29_zero,rfl,rfl,by decide,by decide,nondec29_35⟩
theorem link35_17 : Project.Link stage35_17 stage29_17 fee35 fee29 :=
  ⟨receipt35_17.release,receipt29_17.release,fee29_zero,rfl,rfl,by decide,by decide,nondec29_35⟩
theorem link35_19 : Project.Link stage35_19 stage30_19 fee35 fee30 :=
  ⟨receipt35_19.release,receipt30_19.release,fee30_zero,rfl,rfl,by decide,by decide,nondec30_35⟩
theorem link35_23 : Project.Link stage35_23 stage33_23 fee35 fee33 :=
  ⟨receipt35_23.release,receipt33_23.release,fee33_zero,rfl,rfl,by decide,by decide,nondec33_35⟩
theorem link35_29 : Project.Link stage35_29 stage34_29 fee35 fee34 :=
  ⟨receipt35_29.release,receipt34_29.release,fee34_zero,rfl,rfl,by decide,by decide,nondec34_35⟩
set_option maxHeartbeats 12500000 in
theorem receipt35 : Ready plan35 fee35 := by
  have s0 := initial (a:=d35) ok35 fee35_zero
  have s1 := Project.progress_reuse link35_11 s0
  have s2 := Project.progress_reuse link35_13 s1
  have s3 := Project.progress_reuse link35_17 s2
  have s4 := Project.progress_reuse link35_19 s3
  have s5 := Project.progress_reuse link35_23 s4
  have s6 := Project.progress_reuse link35_29 s5
  have s7 := Project.progress receipt35_31.release s6
  have s8 := reserve35 37 s7
  have s9 := reserve35 41 s8
  exact s9
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
