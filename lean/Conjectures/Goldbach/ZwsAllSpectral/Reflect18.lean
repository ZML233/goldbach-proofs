import Conjectures.Goldbach.ZwsAllSpectral.Reflect09
import Conjectures.Goldbach.ZwsAllSpectral.Reflect48
import Conjectures.Goldbach.ZwsAllSpectral.Reflect12

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

namespace SignedReflection.Reciprocal.Micro.Joint.Multi.Third.Quicker

noncomputable def marked (a : Book) (g : ℕ) : List ℕ → ℕ :=
  List.rec (motive:=fun _ => ℕ) 0 fun x _ z =>
    let p := Nat.mod x 1048576
    if select g p then Nat.add (Nat.shiftLeft (Nat.div E p)
      (Nat.mul 88 (Nat.sub (Nat.div x 1048576) a.y))) z else z

lemma marked_eq (a : Book) (g : ℕ) (l : List ℕ) :
    marked a g l = Ext.charge a.toData (l.filter fun x => decide (select g (Ext.primeOf x))) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change (if select g (Ext.primeOf x) then
        ((E / Ext.primeOf x) <<< (88*(Ext.binOf x-a.y))) + marked a g xs else marked a g xs) = _
    rw [List.filter_cons,ih]
    by_cases h : select g (Ext.primeOf x)
    · simp only [h,decide_true,ite_true,Ext.charge,Nat.shiftLeft_eq, R, Nat.pow_mul]
    · simp only [h,decide_false,Bool.false_eq_true,ite_false]

noncomputable def tabulation (a : Book) (u g j : ℕ) := marked a g (a.extra u j)
noncomputable def pot (a : Book) (w t u g : ℕ) :=
  Nat.mul (Fast.sweep (tabulation a u g) t) (vec R (lane32 w) 128)

lemma pot_eq (a : Book) (w t u g : ℕ) : pot a w t u g = amount a w t u g := by
  have h : tabulation a u g = tab a u g := by
    funext j
    exact marked_eq a g (a.extra u j)
  change Fast.sweep (tabulation a u g) t * vec R (lane32 w) 128 = _
  rw [amount,funds,vec_one,Fast.sweep_eq,h]

noncomputable def credit (a : Book) (w t u : ℕ) :=
  diff a.width (pot a w t u 0)
    (Multi.pool a.toGrid (fun i => pot a w t u (i+1)) 10 +
     Multi.pool a.toGrid (fun i => pot a w t u (i+11)) 12)

lemma credit_eq (a : Book) (w t u : ℕ) : credit a w t u = refund17 a w t u := by
  simp only [credit,pot_eq,refund17,over11,over13]

noncomputable def paid (u t : ℕ) := Cmp.below 512 (label28 t) (credit data28 fee28 t u)
theorem paid_eq (u t : ℕ) : paid u t = pays u t := by rw [paid,credit_eq,pays]

end SignedReflection.Reciprocal.Micro.Joint.Multi.Third.Quicker
section
namespace SignedReflection.Reciprocal.Micro.Joint.Fold
def c35_29p0 : ℕ → ℕ
  | 1 => 0x6118669c78ac67a960304c8787536921448d52864c5e71ef67c92f0f64be658082708055763980305afb6c0e5cff6ed5623769ce6b2d381b84a2837476c15525b853acb79b897d967308a168d432b0668c03894e9166b2b9b25dc155c91fbb4fd324b445a23fb935355bb971b658aed3d0cba8f0b753baa9937ec012b2c27a8882854185603e94f776f953f932530f2d229068c5b82214ef4098a6c39a72162b0233505aaf5116894c2475e4f2cb61325e8099715db52059a8cd18e6d83323ad72292ccd739e0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 2 => 0x64095d2847e35d346411671e7c8b61a6429179ae783d5fef68e07c4478cd20523e0566ad8c72751258fe562e47a175ac7fd576f670a251207e02697a802e7f17b90c8da19ca0c119a7ab4dd8abcea516aafd8e4ccd09c49ec95fbed6ac0fa467a7de91d79a20bd0fc3166c3a88dbafe7aeb99551d4e7b5668eebb507cea7c1cf84d3c81fd69eccf998b50503f64fcd08636c44c758a53b91c1a677bb44066e5f054a6a7930b292978acee77b5440c9c3e8e9296890abea1d0cea287122c38931de4f592d0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 4 => 0x58bb49f56cd67cca72564f6967b63a7636f12ac574cb6dfe679a6a4e78d8781375f665b67bd475f3778a8217489f392f6cbe721f82a74f8d545f708f6d2b3b49a4e6a88ba460badca8f29d60be8cb9535164ae4293e978c7a22cc167cb849e70a7e9aadcd52ef990cc5eb10597e6c9f4c85b904dc2fbd161aaec29dca025d8ed675ac78aa08c2cca26f0744b62127b5d228bb3b89f62e19492792adcb03e6a850f215219ab39d6098d1022fe2b6b6ce77a97f95fbdba7bde628831160163d739cc0acd582ecf5e8533130e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 8 => 0x5fec6b0d606f5aac5d7f499166ea6aca6f2343c651c372195f344b0360127e7484c668275b5038aa6537760077ed7d6355de6c1a725967f858f38baa8fe44076a2d7b4528da39a9eba99b9cc84d8a160b498b0f1a2ebb876d94e753b1e069fbdafb8d055e6b8cb829aa5b0bbb16d8509865caa88ccb1c142caa1cce284ab95688f5931ebda333115d8b52c04fe57aefa1f8883cc052798f22928947cb14e550aeb574441adab59cc4deeb8580baaf16b84b08641d791111621cff306813b7b51b15ae8ba1eed4abd0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 11 => 0x753f5876534d45a9674259b76944661e61c1346b83ea6bf66bc869806fa061b94183790f3c7f97e0902a67675d4f6dc6653c657d8073935d5ba7596f62e361ff782bbb5abb7a74b49953bfdcc9fba65b6ffba9679bab910f83929919bd87c30bae46bc8fa125c102ce92c23f9bee8824b58bc3c6c7e0c6f4c34a81a469b2d1b597784334e3158fc3b85ad48305e0fed6a78fd14ee706f27219c93a549f0189f536b86316a6155b84d036272b928fbd7588e1f26d7eaec291d3882a179923c0e5f22cfd3f3b000e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 13 => 0x621984d05fc43df360742e5f65d2732373726d136c5c4bf24c97597d70877d805ae8664d64ea321480099035698a4ca26d30511f7dcb62a27663888b89e77666b7fbb2ecb7efc4d1abb2bfa165db9028b87bad0d886663099584bc5fc566b67cc2f57396a278a3149637bbc6c216a82cba64be9a99a8acc59a36c2fabebd8ede934cc28c231af0ed5913cc1f9d93a903e29d6f44cd289d6ebce55dfd50a1a2deb8e26a7129271b3a2cf48663531a19957cb6a85c11ab7a0f80ac76b5e974548712f4d7760e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 16 => 0x2dd33b5a503c60c2596764b3998d70e7421a5830710762a669ab6388793570b344156cf77344656d8dbd58e6654c6e5f76b57b1061881a566eb582e29606556a9039abe266ddb775a3cac4bac05f9d29959872bcac5fcc71ab2d83558f51bd31b8409cbfd612b375aec6a1d091a6b95ac3f6c291963bcb7ed65695a64ef6d300927647146318d0559697641c8defd6fabf6ffccfc263865266a9d79390ce151b500b5de92dd75250450f06043b1cf15696b8d874d93738dacf28eef5aea40895bd0af05b0b4b3e6d49af0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 17 => 0x622a6e66693948013da25ff8732b567564a97ddc6d3354324e4178ff76d86cc940e54b157cf7733581ac45e772f76e0864ba8bf76e7d6ba186366a88204e549dbf53b4448c2fad90ac1d8f519a7aa699b6ee896fd43ee144d26281f8a34daff08a93a6a19c64b029b2f7b27281baab4bc280aaeab1a2986a95ff9fe16add8e2484ae494622e3d44fd8f624d47695dd20317539c2412467f09cd872d4d6b40000ecf46c93aeb256e1ad3c675b839eb1bef2f1ce6dd236751cd78d77567a726d5560869aa642124d680e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 19 => 0x4b39562956687b3b28444c046e6a746f693b3b6580d876856f907b0075ed48a51f908f1b73bb637392da5f823cb78f056d637eb77f771fe26af577b087200643abf69eaeae3adae69fe59e70b4c090897555d3eaadce701884a0c442b8c198509191cc60c81aed8cbe08affb9c1ebca5da0db740a881c8dca1b97e405c78b61a70e3b9f8e73ad2acb84a039112705115a482d641d565b4316cf8635c8d09120915ff76acab285a3e0be2a578ab6949c056682d2b5732931b922f7917b8937ac182a8b5b3228781dc247d0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 22 => 0x4aa44e04670062df632c541f7e7868ba64466cf5719555304dbb75f3755459e941044ff871c65e8d7293922d67936bb8588d54f87c4b7d6e5db2502139f58554c80eadc490729833a675afb08971a36ea5b5a030b4fdaa12a3f0c1c0d30ba49ba1649e71a25fadc2935eb9d1d89eb0fcc7f9497a9533c68ab8ecbcbfb562d3549211c7966272ec831891eb76edb9a702949c16d263dfc54f1e3a8a4c11758e96fb2c53a7ae2e58ad8dc2665ecb284d6626be3064892f5c14888f0a17452295c18978b2177f163df50e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 23 => 0x66d96de74ac40f5a5ffc75f2759a629e52a1611c70066fd65d86747a69c96f0c765f53af477f6e576acc798170e3540575fa55216e737b6375457a727c535e52a12eb58dbddac252bd234083b28fb952b0808305beb9a80a91669e4a9a2eba22c156be1cb9855ce196ffd333b1788c5da39c8a38bc46b9d0d336ba4f91a6a9e88096cef354e452b058274b2be64c40f2898b844b31ab6c109cf86b4bd69615a1063b4746310e1799ca62080e040b35f342a7ee5260308015a10c0796c012b8c96dfec64126c580390eab0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 26 => 0x3dbd493e81a380266b2663df64ea4b096a02675570845bd17c7a77155fb2578473e9884565c257176e156f9e4009578f7e044da17d55868472da7ee474ff47d19c68a88fb632966791b98061a7629e45a37abe73b09a9a14a478a900b41aa85bb3ea907ead39c3f0b359b633c66c9b6d98fdab2f8df8ac78ac47c3fea75e9a8a9636c26e1ff85009d94e2483b5981f03cf97bb47711f7d0ed29960cc8c4220127e6971e6b26897e36a26d6da6b0bf98774e8025fb9b3ca5b3fcd2e771ed1e694fd70d0d7c8232e0d0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 29 => 0x46bf5c7567bc64c25a5955ed76af880f6c7e5b6a7651611a434c34ce55a6449955f76e52822a83567f0d77c172cb6eb474d5470852e26cf7688d60797b5f9ffc8d7e9817a80cb21b90bcbeb8bc819a52c6d9bb048b116839ab90b42bb6beb76b9939bc48846cc8f2b5a140c38cf4c588c236e8a798d69a7cc003b068bce4be0994dbcd2ea68586ecf762cbc86624dd0fbb908bcdb21eae4cae89efec5601f308f29e568db3371cb4ac50252663fe7e0a6c9678304d3d3299c4adb81603dad552219b0d630e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 31 => 0x671f76677658740a68916a5350fa2f3334df750684ea6b4365d07c836b1a59b574a33ee54211a00064ad58017cb652ec6b4a8320253c745093eb845b7ecd857aaa58b2f57e2d7ddec25e6014afe897c076f1a903b3e3d775da665e9cac6ac92bee944c6bd198c034d8c76533c6a8b4597d70b6cebb17be6f8bb99afcbbb89fe287a34040a980f39a4894590cc20b555ffc69a4b7f3aa46926e49fde3ef0a009d29d75fafac5a5dc66b9b84490204919ed0c854741737a3905a2c9a767dd27be567cccd4e78137bf70e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 32 => 0x6eda547b639474d931d57c2a62aa5bb456077bff6943357361cf6f945c0c2f52695486a77f865fd24e825e80681a6f4455c17da377036b147ea86faa829970038b98a0a6a076abc8abf8b197a8f7c712a66e8edaa0f8baac8d67804bb845a38eb841cd56c7a5b3ddab829482ac354291badfb9ddd54c9cff8835c97396698c48a6044db8e2f4d1b917856c292e35fae9a06250c5902253304ef727729af23156fba878efbc8dd79a4a8a077abbe5bdc1b4da496117aedcdb210d01d6755afa5cc074bf76ad1212a10e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 34 => 0x51515a385d6d73fc1d743770766771725b356033663183825d106a1974cd7b1e5b49784a4da07f144bf40eb36010770484ba679075e1535b7e177de46d5a4151a3febdc1d453c801ae60b43494178e25ab23c177a69a865f0000c63dd5ddae31b35cbb30d212d739b52999c391fe9a92d61364b0d1dcd149866b82a4b38d958a826341f124905239d8ee73cd5229a3128f88b1462325e7f1ffb8bdbd0e4573e6935a5c06b8be9444483e0704b442f96298c5f773122f5a95cf09b7060f737dc94d1cf0a4a9540e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 37 => 0x75a07d3d4c445b7302744e1f6f9871a96e7e69be68536a7567ef488e5dda6e6c82f8364e4b2681958352745c7e916bc26cf41bc19fc43db6005181999a3483a1c6b1d04f8668a3eab420b1c3b312783c55c8cbbdb97c94a8ac8aa62da526bfdbb6e2cd43daf7cc619e118efe74d98e0587f39ef7d896e8c3956798cab3639ef786174c579f8dcf9b6823240c6a33890da075b5c9b6272af256e4520d5722466ee4054731b5aad5d98b5a05ae0b6291801acbc678062bd8dd8e4cbc5560a340c1b4f4a5bb43b1343735de0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 38 => 0x622569d162074c93542f75e380257759641664194ac070d959d559545f1860ca514081936ad8622a6fad6c1f723185304db64774668965426c2785056ed56acaae0cacb6a4b4c83f7bb85d1cae57b2069785a21f9f07c903d28fb20dad49b085701fcc96df6aba51ab5e9a54b6b375356749b1cac070a767d1b5c19ec0548bc18559c564222d8af957d3db670208cb3aeca65ac34e62fcf2b99525acbab21da511ba57f12c601b03cdfc77ec8be5bd91289b246318a817cfb24d01a63a93dc58fd54e280170c1f9576ca19000e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 41 => 0x58a56534611a69a26cfa5ffd5d544fb76825633a716e72536f14684163d34ba26e356cd02fbc7d5c70da71bf7b49693b7a3d913d7752719262b35c2e640575ef568fc0a5bdfdc8c7b1c9a8cd9a6e65a79099b9738a9cc3d979259941b1c77d3ebd0bdf94bec4ca56b5a87c3da73097d8dbb6d63fbfe59d2e667abcec9f02c53b8ce4bb9ea0e53209e8103becc1af670ec2a8294ea01ae9b05e77102428ca75dccd042db82dcada33cf3777ed3b3f5d38fee0737093b7a7dc11cc4904d08314ed5960b58932f27aaf1d230e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 43 => 0x56bd5ec1743f7ba856eb7219661681c078ba55ee341c387a6226664f622e592075b492b37c405fcb6fe46d296dd8703551e24060733d302d6cd573d77aca8628b62eb5b098a5b360b76ca851a49dc296b9942f11b5b2aa3ab315ae2c654ab469d6d8bfb5ae9fb1fca8ac9eafbb57974ea276ba99b129b0a4c6994cbce12bc930886ea320a6d1f16b397fa4fa3df78f12b39050b081e36c0f7be8b18ccb7a2ec6d9275722c15158f46b3334343a7e0172d28b556e10b129d7524e70964e2bd375b550b6512a1709fe7f5b120a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 44 => 0x71bd69bb1f115989454f65a85f087c966dd56a585a38634981bd846f4d842080882d81eb76376f4d30f579545cc75cdc575274fd8f5876fe750486e68ffb720abd8896f383185586895ccdcbc1c09e2e88908f359b36a30ab73d9bacbf0ec9669ddeb1a29b0da852b1bbb860976753c8b424d204af43ad90cd75c797b5a9a3d5948b43d5a39a91c3d773a3c21959f3080d7833bb1f6657140e2aac750841cf90d8487a1f297a56f4a777d6e1abbc45b5dec28a4153300e1845ec302844d37c1d905683df000074b93ef60e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 46 => 0x6728544728f56bb2615559e538e02cd0863c5e3375a578ec76264e9650d36ac18fc1634853a9610d5cc383c4900c76fc50798342669b6bee5b444a7b7e4886c6a5c4913093a2ab9597fb9dd3bcd5a84d7d8a5e3fb1ccbc51b35ebaaab9eeaec8daa7bd6e9e4ad38b946f81c7a1abb9aba423a84da136b6d1f300788888aba79196c3bb4fdf1952c11942aa38664b19163b5f0339d125c633ba09c294afdec6931b0840ec2e145c784af7a56f09e92d40feb52b7354b49d986eac3e96796bd0f9798ab034260d127b86230e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 47 => 0x541871ba6d21699275116b0c474839c4699e6ac962845d9467607e3036fe53736d628b917dd76bf17ea254357cc4783069866cbb247155945373867492538fe5d426aa6e6045a460a6d1958c94e2aea1cae9d03ab21885fa854db2d05c03bbbfc49dcd57c75a7bc473c0864cba0cac0cc391a698b7f1ad97abbab366bddcbff88a85be1aa23f9058f9b4f3ff71f06147a184c5c81c5e774719b6e30463ca43fd19836faca1d895a14c20c6de742591bc4ec5155d50405458826cf8f5092294f9b574d5fc718b0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 52 => 0x84b5600457d96138276d8208878c0ab86e305570614e675b806a6800667a6a06698d3d7b77718d4a58c536116e3f3e93753ea426a9017f362f991c24800e59d9af55bc61af68aa61b8ecadaaad90a1b186567a24a965c554c0e2b224ab548e3f9cfda6b7aacdbca7878e9666b302c076df01c074af53d69bb329af68982f7426953746201b05cfa178968b198631dcf3c48f0c3f49df32f4041a0be5027a158918f1590cadea1a9dee07f403f244fd69aebfb161d134331a386b41435522efd9be7cf0b2262b8ffb26ce0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 53 => 0x796b6a45415778ea74bf078565a36d6f81f674a42ff475376ebd78685fe566ce7ad975e97c9111f5507581727f6f64d26f705e4b5af5903c6ad17f7a823a5597c239bb9e72e57a71951dc21ac441bd6f9a1185d26b2fa04ec12ea755918fb4a3becad317b673a20ab63a79ce93ae9decbcdbca269c2aa43bcde7dbc6c5338fa87ff642caa31628e99870c492faaca90c6181fdb22926f4f29b06d5b3a3863cbd138359d8aa6a56770f0148d9db613da9827c0d4221b2b1db240d29470cc313e1748cc5882fa15f810e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 58 => 0x48985adc6b7270324ffe538577728b9784a5473a5023563f5fa525346e356581821974154595691779e07d6689e85ad0820578f5462f6df92466551986178dd6d923b167536284aca8f4cf8cbc8d6872b9f19a1fb3a7b771a7c6ae2a98d7a946c3a2b6fdceb5d0750000986ad6e2b6ada56295d4b545c4abdc1e754371c3d40b9d334c262232f055a96c53e75e1dd10c8f9732d098962a2cbc6846e46e75989d00156c042e189802ec5013924b6185a65c7e446d61b8c89bedfa1b46ba5afc917e48bf240e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 59 => 0x3aa15ad55e6146e453da664c7d7792c279b65c61481c626d580379347f9b2850806263f350047fc96edc706740f65b896c745eca69508a60731383c884525488a9d9a2cca4e3bb0389cc7b7f961bb494aa84b4ba9ef6a4f6aa57b030aa8d6c6d9f22b232bcdaa7bbb3f1ca6f95e0a466be21ab3bbb6c9bb4c0ccc9f3aab4989f7b07baeaa06b5064a7c9040e423acf118e77b1444fa78472ae495ac5493e47eaca5c462637835338aa7347609bf0f902426e775a073f921b0fec6395f1caf895c2a50e7145b40e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 61 => 0x82661fdd1b9f6ca766c266e4910571644c106ec956a54c6253ac7be882435977725d67a5744f6aee6df560f64c5c5c92928d5660660d74714d6366b97f1170c3b71cae6a7d9381edb608aef591cb98c5aad7b137914e924bba5aa1f99ecbd326d33ad30fb0df9292aed0bcc6a26b4ee2c0829550a849ab38c1edc4a99504bcb788e9becba8664fb337c0b4b5da4256c3d9778ac52fe5ee35e836b17c29fa4c371ea33eb8a06dd5ec0abff55949cfc172b311b46bd1b7901d36297f56c2739591d70b2f1d1fa20e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 62 => 0x5a1c5d4b6ff06d5060535b4367ef617272976ce1754a36af35b276e2587659f27a2e83527a9366846c536d567d49786b74897d0e6efc2394361c6502844a85f1bda190069242b08fa728b35bc0315b4abbbba4367ebb9deabec0d5cb9db28d80b4c0ab8c9f02c843d386c6aec3b22dcbaf057b1ad954c18b9eef8ff4ca13accf717344ade72e3142394a9d282a63e6fa3e92e83a991085ca73a9afbcfcae05c6d980632fb281d5e76b654792db8989a998d378631b38691702ac2025c32b0e0559f0b5ee1bac99a913bf0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 64 => 0x6c8579234e05523d751e63bd688368896998614670a86d492ca95dec58233c53698c992d71bf760a71df5dc622817bd185e7688773d37802832040f374e456ac9a6fbc2bbd3fa41cac1fc89062a86c4986f6845995a5a6ddaec0c031b996a50cbcf9d6ecd0bcd4d8af30b562b415b51ac8ddb6d3abded0c3b5aeab76309c41bc8b25448a6567d203384c04200643e8f17588d1ca68e4ef318437e659fc7e5a1efd765a9d36631a638ca0a6d7abbee17168bff74c0dafef18244bb8b4bf339125bc48edbc7f600e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 67 => 0x506c607f738550fa6b1f6f8a778a6eab4f4a5f1e6cec4db15db257e55945420484f36608539b67b07c0b74e07d677be75077598b5a8e4398562584a78154847b9879a994ba36a257634ba44ea53b978aa334b363baceadd799dfc564d2efa802c6f6a580b43cc3649a49ab707ac18f3ede10c8c9b47bc412ae10455b7273cb1c8dd1c2cfa023efb8b966647d557312f8008f834d5967d1b14ba8100ce03e101111905dfca53714aceda246ebfa52fda61c88ea6d51241018ec4a68a5f39c8dbd87e0e036612432f40e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 68 => 0x65a267b566d85eaf5b275d2177d579984d3521736ea9735c6e11665458205b5974fa7bef503877188fe548e15b467f0b640f5d485ca0591567168db08401657ab29098b1bfd974e85c22b32bc819af639781ba5ba2b0a6f8a8cba331b26fb1387745d742b92ccf25a2e8b93fbeeec160535ca943a8c9d3c8cd136561be92e1e9718d35cc62ead288e803db6491f766f97b8c86c8f468f28e6537cea4a3ea4606efd3522e27415aadad6ec86303cff9640ca6a153fcaf57548c0ca706444afc3562dad7784c5669f80e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 71 => 0x76f643516d8475d75a85627745f372d667b01d325ce86726814266ef6aab61b2688c7d1556ff6f6f7a716798642970ef49c981f1941c8cbf4225812d85cd3bc3857879e7a054bb90b0c286009dd8c481cf7fbf9b9f9ea259578bb5afa027aaa2c4fda3579eb6a7e09328cccfaf26ae6cc0ed4946c54eb443cee5b381b5a7c65f960bb68ddde871d2d93584314625a0fbc576ac3e871f73ca3779443cad9a840d152d4e67aabddfff4942565972e401c97ef6ed6efeb52ddcc8ccb895d522a5e86deeca9a50cd814d20810e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 73 => 0x4e1840805a175acd5bef493e32ef83ec6b09718773eb6a1a6801592e77ee80af68850e187a9d676b76987b695f7f30b928078a7688cb672969d77767878578cdb715bf30a4aeaa0ba61b9226a8fde111bcd9b3f773e6303ba557afd9bcebb896cd319cc9ab68a66eabeac406c154c0c09933784fe23ecb1212ead7bcb257c18c9503c4e1a26acc6a46c3141c2e36b73c098b0dd07863876db3364914e911fb4d09c266e3b24a1e520b10128e5bbd559580bcfd5d4b1d1d975ceb74a6749bd98df932cdee7b892be50e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 74 => 0x56b92b8b6066699059d16c838cac736d3816595f732f647437f578e5783073397c7d8f5d6ddb81c0778737194f4e6ca4425c4bda5e096f76630b567e817daae7bee6ac6f87acb81ea4116f9282968e62c228cbaba4e29132b4acbbbcdf7bd70c83c6cccf87c977b98f85b8d99a24b7afe01dc6c9a9059cc9ad329d39a1b1a1868e024991de0aad51980c3c0d453b8917c37be33de8a56e149cc963ecfb020967200f608f2fe35acf0c601624e322c980d0614869503f78da876dc0555982c881c26525860e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 76 => 0x6bf52dac04f16ff167df6c0d7fbf7a073935101e74826e6b5cf480b676276526666a40002e7a780e7b9d92e9761957cc57986fd571b86efb791e6a237c437932ae92b858c9e6b032b1aca8d09ff7a105548337bd9c90cb8fc2d4c2fab26c9e9b97a2c1e9e7e9a70eabd297835f25b25aab84b0c1a162c265c2c5b9d1c6018f08798bb9be6261d4dc6920eccaea5a2926d447824294e57b9182e9999344ba6cd2d8956042205cd377caf835e9bb020d40b2b69e6266355214282dfa68f233a559b2d4f5454b6d0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 79 => 0x73fc5deb6e807d215d7e69655b9000003c0980dc77187e5a8187532e6c6b6c29708f558273d65f6f1f85787a7b448dc278bf8fce1e3e292281067e1c75b57bdda2297d8e9c21b012c664d44f9cb39b2c58b697a789e3b403a1419059d22caf42b945c047e439f567bdeead9a8abcaab93aecac60ae1b9e09af43b82ebd5cb2c18cd94b699bddb1491952b3510a473906ec6685cd55225d91afc8b6c3d7168b290d096312bb9a8d86a938c5d1013859b7badb19632eb82a5ec54dd235ba128545781af68a0f1058c02a7424c50e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 82 => 0x7820014f53d27500511a72b092a873a256104c847bf463d6646b6dd658a64c915b988d4521c97a5a6404777f79ef6fc84a79492f59af55135fb15c168f077cdac5b2d0439e36b5c3bbcbc126b3f894c18f2a9f9d4e13a961965db858caca91149646bc51c399d2dca31049946df5bee5cab9c7f1d341d5088bf8b4ffb553cc5d6999c72ae2c8f18f17fe8b0482352d35049d73430c26b79043c4c054d6de07b8fb6667893482189e6b0386e212dd79dfdc666b4e8f3aca5b060bafc4e8d36c419108d5fd35513a954d480e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 83 => 0x7632567c58f76665481e583a63c543ea711b8fde710518e155f26bdf6eb762e6757691343d4b75d88ebc67ed747e3e2643116cb88a50840e581952de85f67258b8209aeb8cdf96deb4c78158be12b7d4994da3b5a3acb3979a639c06c0eeb4bb8c1cab77da17ccf4b008ba1cc1b247c4b0ee6c97bfdca5ade335bb4c9d6cb2d38d13ad96626eb0249878a4fa4a5f7b1160787dc3ac659f49e9b78e2c532e3e710b1d6098b24857d36bbaf6ccd413dda5cc9a396035b4be98386917b5cb1b1b85a7e4e38f0cb343192d4c35cc0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 86 => 0x5a4c662a566d30d345d24a1266f272487f217f81680f6c2540a676c64d09607e737859ad7c347beb80f76f8f672a5f4c4bf272387a9e67375ef063913d98587aa4cac791bae6d43bd448cc1f81ae77caa157768da3acb889abd378e98a90a42ac5fcc29fb355d052b2df7c6b9fbcc179d7d2ccc452c8aafdb515c64fa4b7b4da8dd0c3da97532ca23814dc616e47f12fd490934515209830ecb7f3d3bb5a62c32cf95376a95fd4060ce516790a952dd31305de5ee42a1b19986d4867265322a8d438def573cd32e00e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 88 => 0x6316604773a5570c377c669c8ae08bcb407e1a624f576c185650779a6e6d54286bdb7b377b3c7d3c834c7a7c354f0f796fdd86047a4e51ba54ce8b2c91e972d5b4ccb232a059aed9a041a6ab882dc960adeba8de4eec577dd125d5fa96eeb4b2f78eaf14aa2d8b8dabbcbce7d4e7a23c84b990bf7a569759a282cdb0ce6bafb18b15ca9520a0ced8b9e6ca0cf233e5152e8d10c76fa4eaf1af46bacc43f66aaf20a1677a2a1d4f7c2e02d626e2b9e13d22a42c59d32d779bf7ec1866ebecf25e5400bf240e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 89 => 0x538242753de37ae662cc6a85664a73fc3fbd31bd61d55abb6d758743769d781a8673887f702c7591752e5a3f192e81977d4590e472766d685e9960b375894f48a580db840799b5caba5f8e0cb1d9a6d0a758d71dab04a8a1a686973baea6c5629d2dad66bbcaac0d3d71d9ada4debb988818b02caa8f997bb68ab24ec4c3bd2d8812c736a220146d09e2ac70451c2ebcd1a73651d12657eba4073a33a529b87b062374e0218c570c0c215611039bf9b69cd1186f6d3f5e1989cce0b63b7a9ab9c32d13460e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 92 => 0x5c50620d727762c029e04a625f5a70c072e95ffd695a61034f7f4f12565b72337f1e838c71438716636662195dab6cf7721367ee7a665a2029b7529e80b9867ebf7fada494d8935aacd0bd5eba78b24382f094ffae48a5bfaf3bb32f6f3dc393c872964b8e747a43bbc3acbc9f80e0c2e743a96aa6e95e8ecf459048a782d5337e03b917a64151a218be73f3de098d029687fb4746e091b37af8c160cc3a326d119d65383cc99a18eda9f704db64a540fcc36c71a6abbf8af54ee667c873e0a15f19232b286a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 94 => 0x69135c6e545e478d6f5264da379f37555b486a1e667e5d93569071838da37680668968a666f46cdf5fc26e847dc5692451d7576f860d82ad737e64c75f526e8bbe23b0036ca2666cbc4898b8b92897979be3995fa58193d376aeaf48cc2abdaabba5a052c25ee515d0a19090ab3ddceeb6287850aa5ac016b3b29e81923ab9447e20b9d7a28e91ad04c94bdf929893597991984d80db559276e8123280821bdd45ea6af1ae5edd87491f252b4b57ed8cd4842423b0bd321acb0d04c6a25be9c5c2def80559910e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 97 => 0x2e8b5ac63e6d6dba71303e70783e861f6f4d64b6712f58bc83a274ff6805577978c67d9882b206f7391d70877fba43296e107bbc754d614c7b4517eb802f7d74cae7d4129e64c15eacbb6c978e987070b937b539987fb3887b8ac376d501b4ccd6c0a2dd9c40b157ab8bafbba1ba9dcab747c41abdda52a079e2b253a9926b6994accf8862a171e908d894a1b24d19244a747ea869267231764964151459bde52f8b5772aaa6511bcea497171b547571a49a575edca5db8d07ce78f6f8d36431d58cd8dc1a1c708f19e50e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 101 => 0xdc7793781908161743b4b353ece637929c986e7752b556b793d7989454463816612823d8adb64ce61d6618278e7639947a158cd7f4574434bf3844272ba61018d72a955cc1db9aa878383a5dcc49e13536ba90bc7f8ce7569fa6d70b593cfdcc3858c2b8704c508c50bc581c2afa74ebf0fb21b7b81b8d6cde8ce59a1c6a680960243a35ee0cb51d88aac9ac6174efe6d7755c8916442ea62d8b21c73be79ad40dc65f39e8f11e9ccca261ee28189b5a4fa76658aa916596b2bc2c42c5b00058112d843bab6348e0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 103 => 0x84695d7f60b6695a4c3d655570c95c854eff6a0c6c7c5e1d5e6b60d1738d44356b606e6b7c9c535b6ab57b40704765a0920f5ca04ed000006a836ba277d9843ea52bbc639f13b8a1cc30be4eae18a423c4bf997819e9b08eb7abad1e9eb5a1eedcbedb22bc66a968afc6a10cc145c239a449af2187c96092d6412edab34be598a2d9509b9c55b012d87b14a125093d3da69104d7e4a321ce8c288a7424418a872a414f1f334c1fb38f83900001e0f18a1eb4096dd438fa9880ceee0717437665ad60a4b958ec66280e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | 104 => 0x53e232cf6ce1576c65a06fd47f6c4b735e89087a6c2866596ee36cd16e0865228529758a79bb6f41489c42628f27796e737a78317b3d61e62581226a9d357f51afb983c5b610b19bb5e2b462b9e3799ca44ac173b175a1a589f0ada6c474ced5b17ca5e534b1c5fd983cc622a3d19f69c37ace23a65d95c4b102aea7be4dbae47a9ec29b631ecbbd8a3abc9665da8b21958a85ce631ac98eb447e43c06523e76e135514135ba1c310b7eb67c92eb1d7384c6575edf3869d9f88c08c645a2ffb97f6b2a5b3eb80e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a0e1a
  | _ => 0
end SignedReflection.Reciprocal.Micro.Joint.Fold
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
def book35_29 : Book := ⟨d35,29,Fold.stage 752 861 29⟩
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem verified35_29 : Sound book35_29 := by
  refine ⟨ok35,?_⟩
  exact Fold.Domain.restore Fold.Domain.audited (a:=book35_29) (l:=752) (h:=861)
    rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold Fold.Domain.Group; decide +kernel)
def values35_29 (t : ℕ) := Fold.recover 8 2 0x842108c600 0x616500006b3b0000a5a30000afc7000113100000bf2400000e1a00000000 (Fold.c35_29p0 t)
def label35_29 (t : ℕ) := Project.completed 128 values35_29 t * Cmp.unit
def stage35_29 : Stage := ⟨book35_29,[23,19,17,13,11],label35_29⟩
noncomputable def pays35_29 (u t : ℕ) := Cmp.below 512 (label35_29 t) (Wide.rebateWide book35_29 fee35 t u [23,19,17,13,11])
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem cap35_29 : ∀ t : Fin 105, vec 1 (atN R (label35_29 t.val)) 512 ≤ singleCap := by decide +kernel
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem covered35_29 : ∀ t : Fin 105, Project.checkCover stage35_29 t.val = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check35_29u0 (t : Fin 48) : pays35_29 0 (Project.unitAt t.val) = true :=
  Fold.whole24 (fun j => pays35_29 0 (Project.unitAt j)) (by decide +kernel) (by decide +kernel) t
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check35_29u1 (t : Fin 48) : pays35_29 1 (Project.unitAt t.val) = true :=
  Fold.whole24 (fun j => pays35_29 1 (Project.unitAt j)) (by decide +kernel) (by decide +kernel) t
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check35_29u2 (t : Fin 48) : pays35_29 2 (Project.unitAt t.val) = true :=
  Fold.whole24 (fun j => pays35_29 2 (Project.unitAt j)) (by decide +kernel) (by decide +kernel) t
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check35_29u3 (t : Fin 48) : pays35_29 3 (Project.unitAt t.val) = true :=
  Fold.whole24 (fun j => pays35_29 3 (Project.unitAt j)) (by decide +kernel) (by decide +kernel) t
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check35_29u4 (t : Fin 48) : pays35_29 4 (Project.unitAt t.val) = true :=
  Fold.whole24 (fun j => pays35_29 4 (Project.unitAt j)) (by decide +kernel) (by decide +kernel) t
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check35_29u5 (t : Fin 48) : pays35_29 5 (Project.unitAt t.val) = true :=
  Fold.whole24 (fun j => pays35_29 5 (Project.unitAt j)) (by decide +kernel) (by decide +kernel) t
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check35_29u6 (t : Fin 48) : pays35_29 6 (Project.unitAt t.val) = true :=
  Fold.whole24 (fun j => pays35_29 6 (Project.unitAt j)) (by decide +kernel) (by decide +kernel) t
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check35_29u7 (t : Fin 48) : pays35_29 7 (Project.unitAt t.val) = true :=
  Fold.whole24 (fun j => pays35_29 7 (Project.unitAt j)) (by decide +kernel) (by decide +kernel) t
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check35_29u8 (t : Fin 48) : pays35_29 8 (Project.unitAt t.val) = true :=
  Fold.whole24 (fun j => pays35_29 8 (Project.unitAt j)) (by decide +kernel) (by decide +kernel) t
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check35_29u9 (t : Fin 48) : pays35_29 9 (Project.unitAt t.val) = true :=
  Fold.whole24 (fun j => pays35_29 9 (Project.unitAt j)) (by decide +kernel) (by decide +kernel) t
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check35_29u10 (t : Fin 48) : pays35_29 10 (Project.unitAt t.val) = true :=
  Fold.whole24 (fun j => pays35_29 10 (Project.unitAt j)) (by decide +kernel) (by decide +kernel) t
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check35_29u11 (t : Fin 48) : pays35_29 11 (Project.unitAt t.val) = true :=
  Fold.whole24 (fun j => pays35_29 11 (Project.unitAt j)) (by decide +kernel) (by decide +kernel) t
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check35_29u12 (t : Fin 48) : pays35_29 12 (Project.unitAt t.val) = true :=
  Fold.whole24 (fun j => pays35_29 12 (Project.unitAt j)) (by decide +kernel) (by decide +kernel) t
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check35_29u13 (t : Fin 48) : pays35_29 13 (Project.unitAt t.val) = true :=
  Fold.whole24 (fun j => pays35_29 13 (Project.unitAt j)) (by decide +kernel) (by decide +kernel) t
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check35_29u14 (t : Fin 48) : pays35_29 14 (Project.unitAt t.val) = true :=
  Fold.whole24 (fun j => pays35_29 14 (Project.unitAt j)) (by decide +kernel) (by decide +kernel) t
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check35_29u15 (t : Fin 48) : pays35_29 15 (Project.unitAt t.val) = true :=
  Fold.whole24 (fun j => pays35_29 15 (Project.unitAt j)) (by decide +kernel) (by decide +kernel) t
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check35_29u16 (t : Fin 48) : pays35_29 16 (Project.unitAt t.val) = true :=
  Fold.whole24 (fun j => pays35_29 16 (Project.unitAt j)) (by decide +kernel) (by decide +kernel) t
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check35_29u17 (t : Fin 48) : pays35_29 17 (Project.unitAt t.val) = true :=
  Fold.whole24 (fun j => pays35_29 17 (Project.unitAt j)) (by decide +kernel) (by decide +kernel) t
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check35_29u18 (t : Fin 48) : pays35_29 18 (Project.unitAt t.val) = true :=
  Fold.whole24 (fun j => pays35_29 18 (Project.unitAt j)) (by decide +kernel) (by decide +kernel) t
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check35_29u19 (t : Fin 48) : pays35_29 19 (Project.unitAt t.val) = true :=
  Fold.whole24 (fun j => pays35_29 19 (Project.unitAt j)) (by decide +kernel) (by decide +kernel) t
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check35_29u20 (t : Fin 48) : pays35_29 20 (Project.unitAt t.val) = true :=
  Fold.whole24 (fun j => pays35_29 20 (Project.unitAt j)) (by decide +kernel) (by decide +kernel) t
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check35_29u21 (t : Fin 48) : pays35_29 21 (Project.unitAt t.val) = true :=
  Fold.whole24 (fun j => pays35_29 21 (Project.unitAt j)) (by decide +kernel) (by decide +kernel) t
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check35_29u22 (t : Fin 48) : pays35_29 22 (Project.unitAt t.val) = true :=
  Fold.whole24 (fun j => pays35_29 22 (Project.unitAt j)) (by decide +kernel) (by decide +kernel) t
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check35_29u23 (t : Fin 48) : pays35_29 23 (Project.unitAt t.val) = true :=
  Fold.whole24 (fun j => pays35_29 23 (Project.unitAt j)) (by decide +kernel) (by decide +kernel) t
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check35_29u24 (t : Fin 48) : pays35_29 24 (Project.unitAt t.val) = true :=
  Fold.whole24 (fun j => pays35_29 24 (Project.unitAt j)) (by decide +kernel) (by decide +kernel) t
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check35_29u25 (t : Fin 48) : pays35_29 25 (Project.unitAt t.val) = true :=
  Fold.whole24 (fun j => pays35_29 25 (Project.unitAt j)) (by decide +kernel) (by decide +kernel) t
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check35_29u26 (t : Fin 48) : pays35_29 26 (Project.unitAt t.val) = true :=
  Fold.whole24 (fun j => pays35_29 26 (Project.unitAt j)) (by decide +kernel) (by decide +kernel) t
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check35_29u27 (t : Fin 48) : pays35_29 27 (Project.unitAt t.val) = true :=
  Fold.whole24 (fun j => pays35_29 27 (Project.unitAt j)) (by decide +kernel) (by decide +kernel) t
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 65536 in
theorem receipt35_29 : Project.Audit stage35_29 fee35 := by
  refine ⟨verified35_29, by decide, cap35_29,covered35_29,?_⟩
  intro u t ht
  obtain ⟨v,hv⟩ := Project.unit_surj t ht
  change Cmp.below 512 (label35_29 t.val) (rebate book35_29 fee35 t.val u.val [23,19,17,13,11]) = true
  rw [←Wide.rebate_eq verified35_29 u.isLt t.isLt ht]
  change pays35_29 u.val t.val = true
  rw [←hv]
  have hu : u.val < 28 := u.isLt
  generalize u.val = z at hu ⊢
  interval_cases z
  · exact check35_29u0 v
  · exact check35_29u1 v
  · exact check35_29u2 v
  · exact check35_29u3 v
  · exact check35_29u4 v
  · exact check35_29u5 v
  · exact check35_29u6 v
  · exact check35_29u7 v
  · exact check35_29u8 v
  · exact check35_29u9 v
  · exact check35_29u10 v
  · exact check35_29u11 v
  · exact check35_29u12 v
  · exact check35_29u13 v
  · exact check35_29u14 v
  · exact check35_29u15 v
  · exact check35_29u16 v
  · exact check35_29u17 v
  · exact check35_29u18 v
  · exact check35_29u19 v
  · exact check35_29u20 v
  · exact check35_29u21 v
  · exact check35_29u22 v
  · exact check35_29u23 v
  · exact check35_29u24 v
  · exact check35_29u25 v
  · exact check35_29u26 v
  · exact check35_29u27 v
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
