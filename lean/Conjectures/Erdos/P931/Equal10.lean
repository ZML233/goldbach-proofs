import Conjectures.Erdos.P931.Equal09

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Erdős 931 task from Xiru An with Claude and OpenAI Codex,
with the proof and finite identity data of Peilin Liu.
https://github.com/dawncx0825/erdos-931-palomar/tree/291365a98bee2671e0d6733ca752fce9498cce63
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
OpenAI math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1. Mathlib contributors.
Related Vojta work by Alpöge et al., Anthropic, PBC and Luke Sernau with Claude.
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Changes include proofs, certificate computations, coefficients and rearranged dependencies.
Apache License, Version 2.0. The entry file contains the full license and notices.
-/

/- JSP773.Cert.EqBTable4 -/
section
noncomputable section
namespace JSP773.EqB

set_option maxRecDepth 262144 in
set_option maxHeartbeats 12000000 in
theorem group4At33 : groupAt 10 (dPTab 4) (phiTab 4 10 18) g4 3 3 = true := by decide +kernel

end JSP773.EqB
end
end

/- JSP773.Cert.EqBTable4 -/
section
noncomputable section
namespace JSP773.EqB

theorem tbl4_cert : certOK 4 10 tbl4 = true := by
  apply groups_sound 4 10 18 g4 max4
  rw [groupOK,show List.range 4 = [0,1,2,3] from rfl]
  simp only [List.all_cons,List.all_nil,
    group4At00, group4At01, group4At02, group4At03, group4At10, group4At11, group4At12, group4At13, group4At20, group4At21, group4At22, group4At23, group4At30, group4At31, group4At32, group4At33,Bool.and_self]

end JSP773.EqB
end
end

/- JSP773.Cert.EqBData5 -/
section
noncomputable section
namespace JSP773.EqB

set_option maxRecDepth 32768 in
def comp5_00 : Bundle := ⟨0,6,0,[
  ⟨2,[(0,0x2dc5590ffd94f10c35e3b7ac101cf9f8b8279ab629bfe690409d5ed8e24c5488180000),(2,0x2268b62aff494acf5745fc2c7950eebd8991f351befabd3a4e2378228ca1fbf3110000),(4,-0x87068cb350cad74594ccd9c9b1ed72319dfe83547b8c783d6f7b5f127bf11eea1d800),(6,0xea020776e4945cafc248ae0b58c31f8f42e1e5b8df2bfbe219e37a366fb84a528300),(8,-0x8a64371a4a4ce7312a72f27f9e7addfc2672cce3a802d0be7b4dded875a23bfec00)]⟩,
  ⟨4,[(0,-0x1e44525c82614fc37b79c7c3eb63b612fbc9e0dc181757bb537f692ece1b1843f38000),(2,-0x101bc2f81eaa209d6b5d56b6371c83e3534424f414fc2fafffae35a9c2341572e24000),(4,0x26993f4c7ea7e455d8478c6bbdb0c5c9cebbb889191455b308676a051bcc8cdfb2280),(6,-0x4c6fe09aef95419166e14c27eb10c3d5b8bbd2639381455d89c118224c8daa6b41b0),(8,0x2b3f51383738083f5d43ebc7e186655ecc03e0072480e13b868855a3a4c2b2bf9c0)]⟩,
  ⟨6,[(0,0x742ab06ab148a8d71982809ac0c2078e7ac0ea8b8064e67de51fb5e209e088de16000),(2,0x2beff334a8bb482e3e20ee2225c8dbe4aa79e45c98f7bcd1068dc6c0bb2bc38f26f00),(4,-0x651d4917067c5f68886f7d662c432dcabb0409acce2912b6bcd5773883636e9c250),(6,0x4b0cb93aa1e78e3053671858b2d3b9c093e29e6f3c9ca03aeecae8440c22728bfc8),(8,-0x22990dc6929339cc4a9cbc9fe79eb77f099cb338ea00b42f9ed377b61d688effb0)]⟩,
  ⟨8,[(0,-0xcd762df3fc27831b106ed7aabdba9eb8e9658ef97766d8133722f1148cc9721aa400),(2,-0x457ce2dc96acec4fb0a062f6a9655f41dff54a89343065f2c968bc8d6dbb507a3ac0),(4,-0x3da63ef6948945986cbb68a7206dcc97039cc6883de3f310353994176c47878d150),(6,-0xd3cf917209b9269e8aa57117d4f27e3cf54ea67370e1a9b86a807c526904cc5e3)]⟩,
  ⟨10,[(0,0xbe44ed661d7b3c5ba31a8739282b8403bb6cbeb37816bdc96e5b135e6fe9bddbc00),(2,0x3ca18ceae7b67ba50c68a210a86bbcda85746c623a1b751da8ee41f0f0205d1db90),(4,0x25cf3d06bb55d4ad7647a1ae60a010ccfa7136cf396af60c6f97377700704385c7)]⟩,
  ⟨12,[(0,-0x5ea5fa52475dd0fb8afdb40ccbcd979fc0a31904e12e2c95052b8e844a9063efc0),(2,-0x151f65ad8b0f4b9324003648b547c485d54e0076a5d6481f8b474dfca426da7ef4)]⟩,
  ⟨14,[(0,0x15148740f7496f9696eb102ccafc9139e42265f01594b9b3384949999d85e24c0)]⟩]⟩

set_option maxRecDepth 32768 in
def comp5_01 : Bundle := ⟨1,5,0,[
  ⟨2,[(0,0x6d781b4cde4f8f32bbf03da0848c2d7b14a81c3b105d98539771d9919998f509300000),(2,-0xd0357a75cfdac51b5d2b561b2838e79fea748b19b5005397971bd266f1590ead858000),(4,0x27262ee8b9c21676f2f574df896f7eaf5875e6143f62ccd074631f5365500226f0a800),(6,-0xaaddeec7dfae840170094b47c19b95aca863ec66aa3d6f156201a74457c2bdab1c00),(8,-0x2734cfc0aced159e5b898014a3e260efad237d7b5fcce84a566f9e1a21fde4be2900)]⟩,
  ⟨4,[(0,-0x42a7a4704ad6b285a517843f302e986dbdbeb38d218485f901a1230a91572d43f08000),(2,0x5f3747afb4a15d606c4a88dddaf9b73eafd2bce67b7243cfff2452b4cf99bb161e7000),(4,-0xac7982d1bec2402ff1bc76cfa8cb58d7c7565379604c1a6189b93dfa18b201985aa80),(6,0x6ced0faeb36ac9cf34d5888424951dbf139d3a68dd1b76130cf1e314e571c7cb74c0),(8,0xc4080ec360a16c17c9af8067336be4ae61b17368df008973b02e1682a9f577b6cd0)]⟩,
  ⟨6,[(0,0xe5871eeb71cb9b30e71684ea511cedc60dbe6a606d94032babc8fb598c8239f5cb800),(2,-0x11222288b9266f6eb0860b071a61981e3e48c5066322de5e5efc34cdae08310586df80),(4,-0x1bcc7a8bf2eec25564a92dc2e39aab36316df3f39c1e963a097baefdc58ca7470f80),(6,-0x1405e05032b80e3ca251f77c688cd6048c50efdc59218ac93301743dec8094e08b30),(8,-0x9cd33f02b3b456796e2600528f8983beb48df5ed7f33a12959be786887f792f8a4)]⟩,
  ⟨8,[(0,-0x111b1dd70b60a1dee0f1654a911e9b7494126661dd4abd4fece01979c24dbaa417600),(2,0x2129061941875e59f72268409310ba52661ae97204da62653fd16228f591969a5ba60),(4,0x1b1488caab7279a1b2043d59ea8ae9189f21537fde70917ebd6b319c83ec8aef4d58),(6,0xde1ed440f611023b074a83f6e051fbe47bf802231fa10d7179457b3e2813b217f0)]⟩,
  ⟨10,[(0,-0xbd0f4614bf6c03bc8c021a2e0961eccf0071caf3c6b707d6025fc15c74d02260d80),(2,-0x227eb9fd99388b3024de5f16240cfa15e550b3f3281d4724838f7e0af490fce818c8),(4,-0x11028be35bf38ae0cbcd3a5eba5b80c2b51c6d6a52a013420b7e14c23c5da083c5c)]⟩,
  ⟨12,[(0,0x23d3db4ffbd6e6365e538f194ba94d86436e547bfb2dc33e8abc79d9fc02e8785e0),(2,0xd54976c8b5d6133f2da84a4e8d67555726bd84438639f343a5f2756c6ff54b08fa)]⟩,
  ⟨14,[(0,-0x118338daa3cd22359b7de8742c8804c7bf6974f45148eadcbbf053a8f3b4756e60)]⟩]⟩

set_option maxRecDepth 32768 in
def comp5_02 : Bundle := ⟨2,4,0,[
  ⟨2,[(0,-0x18a9d81b29eb6ccee4d9928b18ece991a85d9b91a2690f4f995e7de98afdf8daea00000),(2,-0xe750c581743d463f1aa25c088436929b2e0b72a88e7a760c96b4b55e2050fbe2e0000),(4,-0x59333899155d1109549234b1ceec1877c717c48d24b19e862f4a4935e53c599a4000),(6,0x2b62e1b0b929d623ac93e75b9612d361c1c9cef735271ca6a45ab5820a479740fc00)]⟩,
  ⟨4,[(0,0x1156edc372671bf65b381b194b2535c7987b61b144c5b744f087f12dbd8b38e4f920000),(2,-0x20eee5cf864fc5ed4b4eec41ce06789f968d4351e0cf2626f277ae4527c98de852c000),(4,-0x4a3a23edd342672a2dc39a628019228f3ba3c708de3c1c5b6193d5baa4d04f3d4300),(6,-0xd8ee68739dd12eb25ee384c9ee5e20e8c8f10ad409c38f4135c58b8a3365f444ec0)]⟩,
  ⟨6,[(0,-0x369d4086041c172d9849dd9bca0cac7dfdae0c1d43665372501702beb3d456c1a10000),(2,0x12a4f9c01fd89b65b3a1b10411d26a67ad26cc96e0fc7547bdc4c2eac9f800e60b9700),(4,0x23d4a372df97031eb3aae74df954d13b4f83ec5b142ef670da4b1cea2aa78cf4acf0),(6,0xad8b86c2e4a7588eb24f9d6e584b4d8707273bdcd49c729a916ad608291e5d03f0)]⟩,
  ⟨8,[(0,0x23b14eff58ceccc88ee9e42372b4009b08702c55bcd26d18339bdf2af040c1009400),(2,-0x31ff18a360395bd8ca60d34b35a00168c8c2d5a77db4b566e9e44e58b7c7102699450),(4,-0x341ce04b6494018a0d313e658cd2b4acca31c448e40cf159c5b1ddbef7d74f06c18)]⟩,
  ⟨10,[(0,0xd96f42c6ef39035ac7e83be8a854044bdf170270354d9237b053cdfb83dd29e75f40),(2,0x34aa0cbe14df3149f89b8689a1e1786f12b32d83a27af8c2d4b943a1cefabdbc95d8),(4,0x1545124ffb4681ef05b722f26d4e61b2e62f2c22eae66e4d27af4879ad62035f83)]⟩,
  ⟨12,[(0,-0x12c7f79dc6e6c57de709004f614181cf54c6379d25d1889ef36829d8991d5cb16e60),(2,-0x13328a71840230a3a935cb58a0ab367ad3fb6f86bd2cde99d8a8d20438cd108dc4d)]⟩,
  ⟨14,[(0,0x77a61269cdfa19bb4b188676650f1def3c7df8c1e4c4fe085c1a0b0aeded9289d4)]⟩]⟩

set_option maxRecDepth 32768 in
def comp5_03 : Bundle := ⟨3,3,0,[
  ⟨2,[(0,-0x1ba9decd12eb5a4d22ca4b30dc773f2d2537405b469fa5f9e6e5e0be145c32bdbf80000),(2,0x1770cbbbd40f27b403f90e000d9c9df464cd990158e562538ee8b2963f5d77709f78000),(4,-0x34f17456d4513e476947006799cc40b06cf883aa5e51d940e3891c1feff2128f4c4000),(6,0x23b3437e5f05b3fd33ccfc990ca9e1b677c8c69129232a5c4029adfde18d0ecc65000)]⟩,
  ⟨4,[(0,0x17cb921b63997bb8f2827d6fafe03ef8f845f5e0bba0183c1bd89c53ff78abc2ab70000),(2,-0x9c974bc4a406c2751bbd811be31a86bb27b22379a80e4f8f5b414d2b38a19f146af000),(4,0xd1355668d14644d712b4e427a79ba3771a13e822cb6db661e3fa2d8b70f42ca5ce800),(6,-0x79d16504f5d59bb076cadd8e482c1e4d06a4bc0ce4f24c39c68526af4795eb150200)]⟩,
  ⟨6,[(0,-0x733d3a980059895e77432f99dfcad86a0110b7296c7b5e3c952a6c53362c3ea50d3800),(2,0x1452d5b9f55441a9bbe09850a02067b6fe31b10e3c99f72bb4f87f7fd3ad457ec39380),(4,0x41c3db13544ac3a8454a93b957b71d256dff444bc3924269365c6ae57a16a68438c0),(6,-0x8c9d9044fe4bb952edda64c6a112ec76b2409da7e726fc7062d184671aa49f5b3f0)]⟩,
  ⟨8,[(0,0xf78ae7d608a9a48192530a111a239d0aa0f2c1556aefd3c4a871dd1416532722ce400),(2,-0x149ed38589ecec034c155a7ecedf3cdfaa62e38eaab1a5ca4848fcf498aec53554b40),(4,-0xde07bd25513fca37eeb8777965867fec1b1aa8c430ae1f8a36cd7c50fb18c09abb0),(6,0xe2bbb1cb951ba10630d845bbdc95290d411c9323a2f61e4de92cfd1880ad7ba3dc)]⟩,
  ⟨10,[(0,-0xff9876b062b2aee91c45eec362a8139c4f4f492f1b51f58a8d41927ba518a67ff880),(2,0x89e65cc21982405a1b1095fec16b3b5185f7b27f30a3d725016071e1495c230cdd8)]⟩,
  ⟨12,[(0,0x78cc329707ea42c3c615bd74497fb77974f880bbd4b76e7722f9eada3e96b5ffd80)]⟩,
  ⟨14,[(0,-0x13925d533ff27511e53581e4c3493383eb7dc393bf100c51266a076797d7e09470)]⟩]⟩

set_option maxRecDepth 32768 in
def comp5_04 : Bundle := ⟨4,2,0,[
  ⟨2,[(0,0x36e6d8348d4c2d56f957b59b3201fefcbaa79f7969b8a335b095bd5d59aba56ec700000),(2,-0x7ea26ecf50fabe46bbab5f1e3a67fb1637347d8756b33c2dd1a01e119cef6f16b90000),(4,0xa510b2cd284090847b3eee15d230a94a8fd5cea8bba59c96f08039acf1ec06245c000),(6,-0x5b72869a63116bb5fbcd998b30e27e5ebcced8edf9d213987eadddf69952cac4a000)]⟩,
  ⟨4,[(0,-0x24f0bba8a8cde6e9b2f86753974727be96a4cb53e3b37f5bfa5b65cce1b581f5e1d0000),(2,0x42308e47e0980f9f7eb1b8fdef8fa1e9f8cb582f932c5c11d36dae19162ae92d366000),(4,-0x3a9570a5e2a20e8c2eff74e76a9f6fd3b1e82d8bba28428e8c53a14d9d42939ab6000),(6,0x1c93ca103ef571a8deb03ffb7f46c77d9b00a3ca5e11a61fa796555d0fe9df5d7200)]⟩,
  ⟨6,[(0,0x857ae6443962b7dd4959b3497e15e2ecd7411bbfb2e62391fd3effe55065096d8c5000),(2,-0xbb665ef455c7e79434c34fc440118661666ed97bbd24a705e124705ef9d3d5c8b1900),(4,0x4c45489028558b0f093ab008713d50f09cc0447d2c7fef42a1f9dad114c719f5d540),(6,-0x16dca1a698c45aed7ef36662cc389f97af33b63b7e7484e61fab777da654b2b1280)]⟩,
  ⟨8,[(0,-0xbb3579c8b6c4a64ce4f9a8170461bb83f666ff3b35a27500152ac367e275ce0483700),(2,0xdbc31b8d9ea250a7683acb512fd7bd9b9cc2de629babe55a77598989a1560a5eb8c0),(4,-0x1c00e3171837858b21ef2a0263c0ebb193d573dbfe12067d84ae3d1e46a346bd650)]⟩,
  ⟨10,[(0,0x66ccec72e5b44fa43ee193b15ef2b403e24ec17d5cb59128808c4c693e2d30f51780),(2,-0x5aa323f43462ccce466e7e98fbaf5972cbac153dfc4866a38c88c562a3de26d1d20)]⟩,
  ⟨12,[(0,-0xf900ac908593d205fdeb2e9f47fd39df82e8ca58ce14a91c94e7eefa001a4bf2b0)]⟩]⟩

set_option maxRecDepth 32768 in
def comp5_05 : Bundle := ⟨5,1,0,[
  ⟨2,[(0,0x69275016c21b5a40fee690e66dcbc6ce4e659bb814292e4473912c991bf201df200000),(2,-0x62c640d6648e4508007e792eb8058b8e2c6d6b370bda9b8aeee032f6fe9838ba0c0000),(4,0xa099caac7e2492e2928f45b4846be088769b7dedaa9aa0d94b6d04317b73b54150000),(6,-0x4a35b049df5c8d39a7f0a8ce57a2df30cf838966f651c09aa58153cb6c32f6e38000)]⟩,
  ⟨4,[(0,-0x583a6f99a371c2f203c5598a5286d39ad490af26cae4357857a4e7bf63f05aebec0000),(2,0x41762f623e86757d961b700feeb19787c0b4c738456d872d9edb5be70da78080400000),(4,-0x4fdeb0a48b8fb76737424caff0200288345a3d08672daae1923ffeda2bcde6165e000),(6,0x1730c71715ccec22047b34c07b62e5bf40d91af02cf98c3053b86a2f91cfed271800)]⟩,
  ⟨6,[(0,0xe4cbd8f88baac437e2622b90e8ab79f44a83c43feba4b28b3d22d7da98032137fa000),(2,-0xc20fccde076ea2024728705b3ecefd8bf2febd1552d4e3c9f91eb51dee376dae5c400),(4,0xbc8f9934543e943ab3ef73f2c2d275f5ea171be213f9634aa840e4c1e8fda08a1d00),(6,-0x128d6c1277d7234e69fc2a3395e8b7cc33e0e259bd947026a96054f2db0cbdb8e00)]⟩,
  ⟨8,[(0,0xd6c703003a09d23b7c601bd5d1a6056220420bcd97d262a19d98a34405c362e04000),(2,0x785a55b9fa5555789629e441d716fafc3c2aa3615b25b685eaa20e61b0e0473eed00),(4,-0x76ba853a90912601a5d61b9e1af931763d2696b887756276aab7b62ad4e6f5c7d40)]⟩,
  ⟨10,[(0,-0x26c4aa8465b546cecf7f95351cb91d69910e4b3241b867bb1dd1bf93589da3f86c00),(2,0xe6babcf34dbbb5c9aeb039c6486c3c0d8e6292f22ff4fcf1e8f4e049f99297ad00)]⟩,
  ⟨12,[(0,0x1025fc6e5ccefe3c78d0dfc66fcea6e7095c93881e1b1091912cc530cbe44f63c80)]⟩]⟩

set_option maxRecDepth 32768 in
def comp5_06 : Bundle := ⟨6,0,0,[
  ⟨2,[(0,-0x12d96d938a5563e2f0bf80426cc525220ec618b7159458beb50b6505f3ceee8d2400000),(2,0x269dc48b5c6bd6be742877fb4fcf096a2a8ba79b5324f03de458cd3eec6c533f700000),(4,-0x1321fb1189e88496259b754a65e73bfcc0bedd9203c680b4d7c488a65aafbaa380000)]⟩,
  ⟨4,[(0,0x760a23039d7eb8e178339237323451fbec507fae395b10db8c72f8ab0e7c7557a40000),(2,-0xe635e36bcec68ac19ce6ef5147f0cb3d432634f5ae8ae1af7f148340296250b0b0000),(4,0x5fa9e757b18a96eebc094a73fd842befc3ba53da12e0838836d6ab3fc56ea5318000)]⟩,
  ⟨6,[(0,-0x2f49ef686c2703e026c189692263558a78100ab6e43356d7ae8bb18306630ec10c000),(2,0xfb7fec62e17ad3e89c6df88b7f3d5a6082f3aa0912d8030a9d32d242ef453eb7b000),(4,-0x4c87ec4627a21258966dd529979ceff302fb76480f1a02d35f1222996abeea8e000)]⟩,
  ⟨8,[(0,-0x2bd0253b11912957cd3681dc258a8a7f8d25a0fe9e27a6d8774a2baf146a1c1a6e400),(2,0x12689c7a3df14f11a3f5bf07feacfc7e3d3015f6757e8afa38934831038bec0d7d00)]⟩,
  ⟨10,[(0,0x37c5d9b5a553ae74114df2692c4ac89f02c37b798d7f7e0781ea43697da99c9fff00),(2,-0x1627195264e3510ffb30b71b571eb60713d5a7c160f5ac13c8bab9f51eb0e021e40)]⟩,
  ⟨12,[(0,-0xf3420db0e32aa2e2a229915c0f0fb946bf5803ef3510d435d2dd5dc8a842806280)]⟩]⟩

set_option maxRecDepth 32768 in
def comp5_07 : Bundle := ⟨0,3,1,[
  ⟨2,[(0,0xf1f03a76c9a534261414839172cc8ba1c6a16a373ae18619e79b5e032d2f188d6000),(2,0x1c703db5f559c499e0c62fc9c53ee560e5d742be6fb6a22c18bc80fc0d1b9b823200),(4,0xbc695de74359a9f0961c6444f3e8265b2266863309513a6fbc89d54aaa5c5f0e00)]⟩,
  ⟨4,[(0,-0xa9915fc648ff52ea258b2321ae5bfae0049a214469e9db30d68d2ac6b206f4388600),(2,-0xae934d37d6a9aae92891812b94d4e4e7081d8dde516660ed410c2c4817c59794020),(4,-0x3ae0ed58450c051b2ee8df558c388bfc7ac009eff2e96242eaeb12a7553cddb460)]⟩,
  ⟨6,[(0,0x2610cda28454efc922d05a945d30ea2e8aac2684ba1faf134f42608cc6032c298100),(2,0x113ab722a10f335ee5a959a4cb9ffa7904deb4bb86d0497043dc648bb63983435f0),(4,0x2f1a5779d0d66a7c258719113cfa0996c899a18cc2544e9bef227552aa9717c38)]⟩,
  ⟨8,[(0,-0x3019f9e1c6cd6c6b0175f678e839c3ff66460d322e285d370c9930d222675f6c460),(2,-0x818862a82fa34f9f12ca48eaea69a80a2ba500988b54d84315769d6f58ee38242)]⟩,
  ⟨10,[(0,0x13b05201303ecc9c5aea3993147bccf33a1ce757836c6a50b0d80793c457736dc0)]⟩]⟩

set_option maxRecDepth 32768 in
def comp5_08 : Bundle := ⟨1,2,1,[
  ⟨2,[(0,0x2a93bf9d038413d8972ff098c01d0dc232eac113e435a31ebf026aa84dcf23e8fc000),(2,0x31e7922f87e5293057cbeae457df1a7acf7071b1d8c30ee35e28506a3663681e7400)]⟩,
  ⟨4,[(0,-0x1e5981e71daa068ec7e2bfed5fbfc51bfd7bfd63037cfd8be1a8ab2d225bd9ffc4c00),(2,-0x13cee1ff74985b006725ecf3bc72fdd90181e2b4aa1c380b1edef9f9bd34c24c2740)]⟩,
  ⟨6,[(0,0x6e57137ddc65fff8ebe66518e3eec5c0abaebc2b9e9cd865c9a65046229e38a94100),(2,0x218a7a1ee49d00f29081fc76faea227bd745d84de60d14ad2ec5f8554aa552d4cc0)]⟩,
  ⟨8,[(0,-0x8c8ca37201b91f94d914e92f15890a8f3dbd05747c2c6016c4265d48f8eaa818dc0),(2,-0x10da11426882f8852ed8ce3183f5164a82bafcb4597d0d9045c9836230d6c70a8c)]⟩,
  ⟨10,[(0,0x39e5d5e172c4e4ed2b9e44fa0558390e6c5b9a9aa2c92b0af038918573cb5730d0)]⟩]⟩

set_option maxRecDepth 32768 in
def comp5_09 : Bundle := ⟨2,1,1,[
  ⟨2,[(0,-0x567e0be6f0ff0c38eb4c3eb5047674b871048f3e781d4b94dd830f86ad8b877b8000),(2,0xafabb3e7f5842434d3619ddaf7f8dfc3371ed051095e4c9dddd1c76cae3cbff6000)]⟩,
  ⟨4,[(0,0x195134c753542e42b198a20c1b9a67d9d5df7fc5baea257b7fd7909c9419673e7800),(2,-0x36e5a8387cb94b50820e81546d7dc5ed0139a11952ed77f155518e51f672fbfce00)]⟩,
  ⟨6,[(0,-0xd10984584562742c32717eef4288e0f190782daa8ec48361c79ceae20b7e266400),(2,0x2beaecf9fd61090d34d86776bdfe37f0cdc7b41442579327777471db2b8f2ffd80)]⟩,
  ⟨8,[(0,-0x6d8bbc35fee163c5fbcc631d72a727f35c7b3f72a7c088c158590f60888cc6080)]⟩]⟩

set_option maxRecDepth 32768 in
def comp5_10 : Bundle := ⟨3,0,1,[
  ⟨2,[(0,0x34a53675385745abf1f08777405869f254840899fc69869d93de3a5269d3493e0000),(2,-0x4489f145dc9fc28ba75e3e0f6e1c7ec99e7f1216ad1cb4f2fb91cc295407c1c0000)]⟩,
  ⟨4,[(0,-0xb05bde41c48d14671c6b66b154d7b448fd751a7a90333ffcc9ac4329178d6197000),(2,0x156b1b65d4f1eccba44d7364d268e79f0187b5a71618f88bee9d8fccea426c8c000)]⟩,
  ⟨6,[(0,-0xdfc22054c86751174aa21b519f0a2b73fb8b303ce3a7cafd30dd78f538921a2300),(2,-0x11227c517727f0a2e9d78f83db871fb2679fc485ab472d3cbee4730a5501f07000)]⟩,
  ⟨8,[(0,0x15b78c821549d1fd2751cfa8bb38975caa47c421d7771845c66ab81cbe64c327c0)]⟩]⟩

end JSP773.EqB
end
end

/- JSP773.Cert.EqBData5 -/
section
noncomputable section
namespace JSP773.EqB

def g5 : List Bundle := [comp5_00, comp5_01, comp5_02, comp5_03, comp5_04, comp5_05, comp5_06, comp5_07, comp5_08, comp5_09, comp5_10]

def tbl5 : List (Term × ℤ) := unpack g5

set_option maxRecDepth 131072 in
set_option maxHeartbeats 5000000 in
theorem tbl5_nodup : (tbl5.map Prod.fst).Nodup := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 5000000 in
theorem tbl5_wt : ∀ ex ∈ tbl5, ex.1.wt = 6 := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 5000000 in
theorem tbl5_endpoint : endpointOK 5 6 1 tbl5 = true := by
  decide +kernel


set_option maxRecDepth 131072 in
theorem max5 : maxAB (unpack g5) = 14 := by decide +kernel

end JSP773.EqB
end
end

/- JSP773.Cert.EqBData5 -/
section
noncomputable section
namespace JSP773.EqB

set_option maxRecDepth 262144 in
set_option maxHeartbeats 12000000 in
theorem tbl5_cert : certOK 5 6 tbl5 = true := by
  apply groups_sound 5 6 14 g5 max5
  decide +kernel

end JSP773.EqB
end
end

/- JSP773.Cert.EqBData6 -/
section
noncomputable section
namespace JSP773.EqB

set_option maxRecDepth 32768 in
def comp6_00 : Bundle := ⟨0,5,0,[
  ⟨1,[(0,-0x2e7eea6591a388f71cb388620341bc7555485c236703c9ea583bdae5e6a7631b3a8),(2,0x30365c2b4308b1ab5bb98c0d147b8b58e84c3320ee174c047ad194c9c92200db4a6),(4,0x38d95daa7a4c7336fa7bac8f851b66afcb2c678d1b191124899b5240d7c256ce20),(6,-0x1a2b6a39c8ff855225261ecb6666ab93e89029603cb1f4d48cf2ccf7567c6a70d3),(8,0x134c4bf6464e7fad9e77edd68b8c055f1a09ecd58a886f89a4bc51e162ce21be8),(10,-0x376be74d8787a99414c31cbd9f67c30837e8c9123890ca1d8d448fd8cbeb666)]⟩,
  ⟨3,[(0,0xfbaafcb337105def8c848c141046ed541f7b9af1aacd11634d5a2e32a2ee7bf3ca),(2,-0x160a91138996dac7e4f410913b44ec9c98c7919e1f8f59472a4a34da7c4a3102126),(4,0x21e7e5340d7196ed338fe2355438f7a4f4e4e80e3ed5e14442b68ae4ec349b44ad),(6,0x37acfb03dbd3fcc1778b6040f95b34a95a636ed24f920f4c004887d8329d6e0e1),(8,-0x23078b028a9da16790f8bd1b73813397546bb0e7d76c8b99560511c5a80c1a32),(10,0x25c9cc899a5ee2d82fbdbcc48345262a9ee7813ecdf588f623d3441b17ae06)]⟩,
  ⟨5,[(0,-0x13a373f0463347afd25d29fe6a12eea315d6fa7c2dbdc945e6ddf33903c9f58f52),(2,0x1de9521f47d193c7d54a996cccbc5e216212ca067d5da13e42e637be844f39d77b),(4,-0x7534229908320957d3eb916de2d51325aeadea037d903e69f0d5cd3a92e2efaef),(6,-0x121b22303f16806899defcd576da46aab087e3cd583c3f0122aa50f83d0a0485),(8,0xe569aa30fc6eab95122a59eed792a310e2fc294d7b108052e7a313bf86682a)]⟩,
  ⟨7,[(0,0xaeb111bd94127297953c88b52982734b0f6a50e9599213495fd33de4da0e63cb),(2,0xaff6a2a459fae739fefcc4bdf16c39314755ac8c0879a987671fb240963f9d6f),(4,0x6076411bd56a3fe1f8f9f283700d3cf5f5f2e8d9ab952eb8223a48d6f594ce53),(6,-0x45312330d325e5566db1314992ec243608e3c68b67a21418f9ba571d79ff49)]⟩,
  ⟨9,[(0,-0x1c2450d6807df5b06abc3979f65bf72229ac37427ed43093ee9875e9a457ac21),(2,-0x1d517c9715ea024975189114c20f212b74de62c221170cd77d8b04ac8df718b3),(4,-0x1737c7694bcd0cac55a00600bf2c38835b9b3d894a10682c4f581867a9f5271)]⟩,
  ⟨11,[(0,0x1fae0957638808398db8a98389b9ada769f3c5f4c247e1ef69ac7e62dc240ed),(2,0x9cbc361ae7f8fccc42305a84063d2e2a01c204e8e226f27ebd62cbea8d2669)]⟩,
  ⟨13,[(0,-0x9ce97021f265c8feb5f02760c4beaeef43d4970e2ff8dc8bebcbb3a312107)]⟩]⟩

set_option maxRecDepth 32768 in
def comp6_01 : Bundle := ⟨1,4,0,[
  ⟨0,[(1,0x549ca1da2871d1d64a3987cbe0025dab4168febcec1b0e2fdf23d9c079f6a281218),(3,-0x76a29020ec6257bd64667f36caec3271f98e975b906704ec71da4eeea4b49c171ae),(5,0x293ac2eb02aaf640d01060294120b96fdc95a899a7a2608682520ab484a0e5caae8),(7,-0x5ca00bc111a98801f2887018916796103902fd400157d6de922adc46fb8a847e6c),(9,0x5f185182f3f0e60ce0165f538d4c7600778aefa62ddc2ce2626099acfca59a0ae),(11,-0x2f2bde030b84980afd09f22d417628957422b07e8c0caeaa8027bcbb7c7b4f6c),(13,0x93c8f9fd2db024b01cfaecdc4136dd7457c262fd8fc271b374a9a5b15e2a22)]⟩,
  ⟨2,[(1,0x3e3a908f77170eeaad9efc4213b44c01d8bd76cf1153e1275b7ecb4bf9c08bcbce),(3,-0x65589dc899a2155b4365b033030abbcd9cd40b70da38df17ef549f943583f27fae),(5,0xc74fddc1dd4d4cef3ab46122b4183fe2d5e52336f07c01208060d7cbb7ed59b4e),(7,0x827c18c1420a93a1c7140ee69cf5e6e06b0b9f374300bfba89e372a017f85a48),(9,-0x2ac4cbca240fd5c825643abfafe679a252e47294ad6f1eb14ea02c8cd1ca990)]⟩,
  ⟨4,[(1,-0x11484324ceb244815cd4d9c3e0335b35afd61505a7594d95a4dbb84d2f3356c402),(3,0x2403ed03b402fcac60a75eebdaac70ffa020da864fd180f21e9805c62b3de430ac),(5,-0x2a4d15621c30f0d3f58b96455efd1a69def80bc81e4d34140c757c9d0fbe5153a),(7,-0xa36de7a66ac1b245afe2010b57459710fb6a59c4ab41f5ea0d6dbb78b31cc4)]⟩,
  ⟨6,[(1,-0x11ba438de6e77042842bc20c37f8e60a2df26896068bce149f0e44852b35bc6b0e),(3,-0x47e6f7f9f8d118f17731dd5e91f8556b8b71061684ae5d0683cd67aedb2511028),(5,0x13f9de14801abac2b5efb1abba6be3f359a7527abc94094f89591469abc84942)]⟩,
  ⟨8,[(1,0x3b9a3d0f0e9710de8190407c60fa6f2440b7bd77bd51c153edaf0981be91b82f4),(3,0x46c3341fba97856bc6c4164f019567c7441810e71fdcd20fbd72c5f46d28d50e)]⟩,
  ⟨10,[(1,-0x3855a904a3af85e078ea83b9ec6c0ca2cf68704140b62f2999ff7453b57b4d30),(3,-0x18038bb05b661bd9bbcb1fc3554a0175b253413d3f971d705ab3f80975a8222)]⟩,
  ⟨12,[(1,0x106fc44fab9081a5dceaf31ed444fd9dc00a0e9f22a2a8e311bb54ff31b8e28)]⟩]⟩

set_option maxRecDepth 32768 in
def comp6_02 : Bundle := ⟨2,3,0,[
  ⟨1,[(0,-0x3e07033f81a97acef0ef0e7dd2cf5c564adec4c44877e5190d10396a1818a430a88),(2,0x1bbb52f77cab0a96b97934bcd7aa683c74bacff8e22fc7250ba14843738fc92db3c),(4,-0x3f5771cb715bbf9a9c611ad0cd5118ec6c639bdf7871c3f4e40960574442a9ead0),(6,0x29035af20d6f9a9f086b21ee5f87cfb8b53dfa4a45e00915e58a862359fa53788),(8,-0xd6fb0c8d6eac4b62c321347496043fec96d09dcbc4d69c00fcff5fe05c081e8),(10,0x46172071ccb5606047945068a9b2557c99f9fc595e7a62566564a3b5117e28)]⟩,
  ⟨3,[(0,0x3b050ecf520a9cc0134256e85f3e398c7fec8f304c4805069a8d7479b9d9397adcc),(2,-0x610d4f981768be8ded11aa77198b081ff9900209f158fc16f42250c5c5e7dbeab0),(4,0xb2091799bec9dfa36f5d8a5c2963d0bbe7f8474068680068fa764178543db2bd8),(6,-0x522448b20fb039236e12c5f8d1ca984d952236e3b1fcbc977c5dd3c02b16bb70),(8,-0xb2c7b32e0e66cedd3e0d3225bdee7433e87f3e5f7ee11b44c9a37e95406ee0)]⟩,
  ⟨5,[(0,-0x11dd8dc110c8071429d48f43414e29e8d14821a4597c20cd4f9dcd513b817bbb350),(2,0xa8e3b1bb5ef1295d16d563c6573a8410186f8e8181f6f24d64e7d35391b4e2440),(4,-0x3522e2267c7c3c5f7879f2307b51fd6b92ebffbcd96644bb6679147b6a362eb0),(6,0x4398abafb11357e19b6d9a9b2fac922d911184e029bf41c224694a509f8a378)]⟩,
  ⟨7,[(0,0x1ce14c51fc9c2087bef80a4021154c942ad3d8c4a39d7acb11386113e4ce98cdf0),(2,-0x11a8f5dd1056aa9606b74c421091f491f3e70dbbd77c12bf9ec09c0ccf2e101c0),(4,-0x2b4e35acb9ff1f066baae2bf8995b7edc2eec6d2f990816c793940f3a22f9e8)]⟩,
  ⟨9,[(0,-0xd3b6514a6f48e74c8790d0d48fdc4e592c1bf7a16c38e6cf541913b993019260),(2,0x892b4c1bb941ea8cbddfa61353bb7fad68ec66b8610e574d0bbb1b3160ba9bc)]⟩,
  ⟨11,[(0,0xb84882dc6345d015dc77f40fa91a17fdc1c20cc5a842858f257be68a305254)]⟩]⟩

set_option maxRecDepth 32768 in
def comp6_03 : Bundle := ⟨3,2,0,[
  ⟨0,[(1,-0x3c3c27c26ad42c96f43d68ea044f7f96ff81b057b170706a7ed910589cd0bc0f68),(3,0xb236bff901a5c500ec83fd88c1938df1a089e3a8d51d758559cd2980bafeb18ec4),(5,-0x2b194a8b9e14dadf8791aa24bd42550e5cd4226ed0ac289591a4b3d66b649c8c3a),(7,0x3d6a773e659575b4bf4d652adf4267286b0a3f3f4073fce2eec2ee12b1d3854f4),(9,-0x1fb4e96e42c91bbfa833cdf85ce68cfa6fc766465453d1c66383af8474738938),(11,0x4d79614b9cb83e0a075b8d232814b5a046ff07c4998e0d07ce736aa52d92e8)]⟩,
  ⟨2,[(1,-0x9520d63db6c728bc8431716270e97e40789da1208201186999d780206b6834ee7c),(3,0x2ceaa3d0211b092db834b55ad59fad8416c6e13410f38081571dbd3c16beaeb864),(5,-0x5813ab61059eac29d3b5e8de75f636ffaf0c5e5b327f55db97e72de476b2d226e),(7,0x4c80f6a632372efedcacb6958247138806119a54a076714efa54732b6da5cef8),(9,-0x1a7e769918742ba62268d7726721577d522795a687acc2de8f803408129c6d0)]⟩,
  ⟨4,[(1,0x26c79baac053b175ae1916167d86d4df058f4715e6635eac356d2ab0a4fcc80346),(3,-0x13743b60302691a0ef132340cd36b74e114d6f19029dbbdef7399a4bdf7e5c7168),(5,0x278df033b79e63ab5687720af1a1bcab409064b460a0528bc177aa9f699439ba),(7,0x2606319f0e6c2e2e9460c5a2f07752d7c42dde101572cd1f344a96600a2524)]⟩,
  ⟨6,[(1,0xaf1bdb053b2e4172593a972a07d74c0d04a08ae99c81efd505c3eef70da0708f2),(3,0x2862ffed14057e8682ef1c152f516bbeacff61fea6b3935e849dbf5d8a3f7d874),(5,-0x14756331954c6ccad650c424ac1e31d38b25ca1634d3aa53aacbd2d372ba322)]⟩,
  ⟨8,[(1,-0x21c0da7a44a8c5bfdad3d57b63aa58a1c9b3de78ce0b9bc38cbf0345ec3d54e76),(3,-0x12379d77d7a55431728acfd7144247fe780185436969d78bff052f65ecdaf7ac)]⟩,
  ⟨10,[(1,0x109110cc0aefb5bf3183697cd3ac5b515928ad98c8ef99b692453d9a32bf15ba)]⟩]⟩

set_option maxRecDepth 32768 in
def comp6_04 : Bundle := ⟨4,1,0,[
  ⟨1,[(0,0x1c84fc52bae10273d3ee290fe22032d6f63a3c2306f2906014163d4e8184a4555d0),(2,-0x50b3389b7650e9b5907766cac9969ec5c47a90985b8560db92eb0c142c2fbbcd9c),(4,0x116a31b8f270cc078dbfc1c0b2ba9aa444a1f5d0a3a66e2aa7f48f87ce2a535304),(6,-0x1aad42c577765b4c5d326e2f23e5285dc8835ce2fd5d02f2110af9712f8693330),(8,0xa2eead68ef09f88b45bf62ab114206e8f5294152c8a961f6c62c67db20445e0)]⟩,
  ⟨3,[(0,-0x2267c85b92ac06f8c5d14213a949ac5b84b42f61472f34dde11849458ec90a4c714),(2,0x1167adb2fdf2377f44b79b63829525f7da57a383ef174677e2a36874cf80022088),(4,0x1b91bb79f52595eb808881ce241285a2fa4840286069b51fd11820f021fbf3104),(6,0x41de22edcfa342e51bdc2d64c1c80c9735f9a275f0677bbd80e860f4101f02e0),(8,-0x21375339b2cbd8b92c6faddc0d7606dfe5b92e0351490865144ccab42adb8e0)]⟩,
  ⟨5,[(0,0x9f9eae7048bb0d0318af42d3094a55a96d71278f2d220607e159514aa0c88b7b14),(2,-0x16ab35e09ea0073519a0e71e5cec0dddb11ab4b2c02f00d62537a350047f23e780),(4,-0xbd61b32ea287f4a303e5f9fa79a99de695faca275e73af30b7240119acf100d4),(6,0x28cb82e66ba1aae19d2959501d27071ba228c021909df5d0f164fb089aa5050)]⟩,
  ⟨7,[(0,0x2589d76ff07009702d4fd3b69133863056e7eea24128df81509a87926aa73c7cc),(2,0x3674a5ba4d040624ebc58c201aa1f12cb2f7e6202bb72525ea48bf619b6573a58),(4,0x2dc78d2ee5fb91c0adc370bbfd3523d16f33f40db080fb2f6253b5032220ecc)]⟩,
  ⟨9,[(0,-0x2407ba6452c1a1574678e4cae2589f1d35abd7ef5e1a5e284b6b73f789751e4b4),(2,-0x18e09e8f18e3822f0ba8dbfa330341b5026784c8bed64c2cf5237dcd9e845dc4)]⟩,
  ⟨11,[(0,0x13ccfddd9ff8a033718424501e8d9ed56a8629dac323e44864db7f2fa1c28c18)]⟩]⟩

set_option maxRecDepth 32768 in
def comp6_05 : Bundle := ⟨5,0,0,[
  ⟨0,[(1,-0xd7ee0ba9588dbaa141436d4bcc7fbd2783fef2c87ae885e60071b972ee33c9a50),(3,0x200a3e7d629796fca140e6d1608e2cf9db2ad24821932291431c4837168d7d1e8),(5,-0x2eb9e8c9df326a143eb2c5bd29ff9d27b1a1acee9ffce722348d86610bf4d800),(7,0x2bb4b08a12dc093386666370793aa3373c16bf5ce7a673c7537bede64d2a800),(9,-0xcf42ac53613da61a5b61d9fc46c4c4a80bed473b467acd25ee4533860b000)]⟩,
  ⟨2,[(1,0x18f0c65c7c21c2674017dd63cc038da91b95d6567aa0f8af350f0f859dab8d96e8),(3,-0x251e7a44f22b313cb5fad87185eaff75679f0ad783000f6013b8a2ce8d334fae0),(5,0x119e76eb2e55f0c4a6da2298e78506d9086352d71fcdc52675ec2c6ec5875400),(7,-0x80ded384fb2422e0321e3ee20b1d73ea4bfb0d75efefb0a448938e22e69c00)]⟩,
  ⟨4,[(1,-0xbe36a0e2b37a49dfd31999598be02a9f8d838886b2735ab006944407754b44740),(3,0xee50109289650407caed677f94a5fa248261d57e9c6bf23b6a7d6b599c921f30)]⟩,
  ⟨6,[(1,-0x24b054ba93f09e31179ab7c0e693dfb95a0652641ae04c45ae7fc1c4d2a10a90),(3,-0x1c04fb863423c1fbb2076e4afebf97ccb8c3bd987e96e374602e650ccd1a6160)]⟩,
  ⟨8,[(1,0x311030b3c627fde6006f185bd28c818e77ad880aabe8693ecd481de09a87bad0),(3,0xc4bc3e37cf1aa28d6541e6c25180bc61b913e61f74a8da04b31baa81f80f28)]⟩,
  ⟨10,[(1,-0x1b98ab1cd7046d7744369e0af3c13ff951fd200e7649b6502a36f9de5b3e198)]⟩]⟩

set_option maxRecDepth 32768 in
def comp6_06 : Bundle := ⟨0,2,1,[
  ⟨0,[(0,0x1ed8597bb4bc1dd8869722d7d98a5416571d6d0b12b6625b78aa956c5d82dc720),(2,-0xcb52bede27c80675e04a2822a30a7b0023309ab5c536d3b4dbe2c563e294f88c),(4,0x1b79e2710c4b767ea1c4d4fdc3016a9150dd0dfce34c9926473a5206943da50c),(6,-0xc8f7d7581f69c91a90985f059253807ea73ae9f7dd9df9c78552ccfcebd184)]⟩,
  ⟨2,[(0,-0x16cc677300e6d9b402e23a81ae16f7af1cacd7f9d9126dcd4765c2cb79b6248d4)]⟩,
  ⟨4,[(0,0x314b4089f41ca646f17a70a9afc2f4f03e00182a0cb239847eb282955a2fe054)]⟩,
  ⟨6,[(0,-0x1688cd0bdd4eeced3b30a88815d5774940ea19acd29a9df36d1e6794bb8399c)]⟩]⟩

set_option maxRecDepth 32768 in
def comp6_07 : Bundle := ⟨2,0,1,[
  ⟨0,[(0,-0x2425d20e5016988f6eed18884d7b9bed84fc083fd991e5b9344edb697aebfcbc),(2,0x166043038e37c8567aca18b7a1b6dca870b3f2ca65003a5504e0d354efd2bbcc),(4,-0x30616e4ce0789c67f4bbe26a7268c8577038f832267d088079400e1f6e5204c),(6,0x161de947b71290a48d22b0a5b0a4edded4374ce3b9d2c20ed857cbf11c7d44)]⟩,
  ⟨2,[(0,0x133be9f2c051bae7171a742988d40334a21e863525f1abf8c6b1b2e82e2bd8e8)]⟩,
  ⟨4,[(0,-0x29964cdc6f649b08694df43e20ed00031956c150520a88966f56b3421ea3fe8)]⟩,
  ⟨6,[(0,0x1302e14ed3d6383e5c0661067573a83bee538b926ea5bac86d697684a04af8)]⟩]⟩

end JSP773.EqB
end
end

/- JSP773.Cert.EqBData6 -/
section
noncomputable section
namespace JSP773.EqB

def g6 : List Bundle := [comp6_00, comp6_01, comp6_02, comp6_03, comp6_04, comp6_05, comp6_06, comp6_07]

def tbl6 : List (Term × ℤ) := unpack g6

set_option maxRecDepth 131072 in
set_option maxHeartbeats 5000000 in
theorem tbl6_nodup : (tbl6.map Prod.fst).Nodup := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 5000000 in
theorem tbl6_wt : ∀ ex ∈ tbl6, ex.1.wt = 5 := by
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 5000000 in
theorem tbl6_endpoint : endpointOK 6 5 1 tbl6 = true := by
  decide +kernel


set_option maxRecDepth 131072 in
theorem max6 : maxAB (unpack g6) = 13 := by decide +kernel

end JSP773.EqB
end
end

/- JSP773.Cert.EqBData6 -/
section
noncomputable section
namespace JSP773.EqB

set_option maxRecDepth 262144 in
set_option maxHeartbeats 12000000 in
theorem tbl6_cert : certOK 6 5 tbl6 = true := by
  apply groups_sound 6 5 13 g6 max6
  decide +kernel

end JSP773.EqB
end
end

/- FastLow -/
section
noncomputable section

namespace JSP773.EqB

open Polynomial Finset OAI.NumberTheory.Vojta.Unbounded.Four

open scoped Classical

private theorem onePole_of_table {k w beta : ℕ} (hk4 : 4 ≤ k) (hw : 1 ≤ w) (hbeta : 1 ≤ beta)
    {tb : List (Term × ℤ)} (hnd : (tb.map Prod.fst).Nodup) (hwt : ∀ ex ∈ tb, ex.1.wt = w)
    (hchk : certOK k w tb = true) (hep : endpointOK k w beta tb = true) :
    IsEmpty (OnePoleData k k) := by
  refine ⟨fun D => ?_⟩
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hmF, hdeg⟩ := onePole_degrees (by omega) D
  have hmG : 1 ≤ D.G.natDegree := by omega
  have hub : (k - 1) * D.G.natDegree < k * D.F.natDegree :=
    OnePoleData.strict_degree_bound_equal (by omega) D
  obtain ⟨t₀, ht₀, hc₀, hpos, huniq⟩ := thmX_slack_data hk4 hbeta hnd hep hmF hdeg hub
  obtain ⟨tstar, hlone⟩ := exists_lone D
  have hdf : (cenP K k D.F).natDegree = D.F.natDegree := natDegree_cenP hmF
  have hdg : (cenP K k D.G).natDegree = D.G.natDegree := natDegree_cenP hmG
  have hwt' : ∀ x ∈ tblSupp tb, (id x).wt = w := by
    intro x hx
    simp only [tblSupp, List.mem_toFinset, List.mem_map] at hx
    obtain ⟨ex, hex, rfl⟩ := hx
    exact hwt ex hex
  refine exclusion_onePole (𝕜 := K) (k := k) (w := w) (ι := Term) hk4 hw
    (F := cenP K k D.F) (G := cenP K k D.G) (by rw [hdf]; exact hmF) (by rw [hdg]; exact hmG)
    (by rw [hdf, hdg]; omega) (δ := tstar) ?_ (s := tblSupp tb) (tm := id) (Cc := tblCoef tb)
    hwt' ?_ ?_ ht₀ hc₀ ?_
  ·
    intro τ hτ
    rw [isMark_polyF hk1 hmF, isMark_polyF hk1 hmG, marksP_cenP hk1 hmF, marksP_cenP hk1 hmG]
    constructor
    · intro hF; by_contra hG; exact hτ (hlone τ (Or.inl ⟨hF, hG⟩))
    · intro hG; by_contra hF; exact hτ (hlone τ (Or.inr ⟨hG, hF⟩))
  ·
    intro i hi j hj p q hp hq
    exact localCert_of_certOK hk4 hw hnd hwt hchk hi hj hp hq
  ·
    intro x hx hc
    rw [hdf, hdg]
    exact hpos x hx hc
  ·
    intro x hx hne hc
    rw [hdf, hdg]
    exact huniq x hx hne hc

private theorem twoPole_of_table {k w beta : ℕ} (hk4 : 4 ≤ k) (hw : 1 ≤ w) (hbeta : 1 ≤ beta)
    {tb : List (Term × ℤ)} (hnd : (tb.map Prod.fst).Nodup) (hwt : ∀ ex ∈ tb, ex.1.wt = w)
    (hchk : certOK k w tb = true) (hep : endpointOK k w beta tb = true) :
    IsEmpty (TwoPoleData k k) := by
  refine ⟨fun D => ?_⟩
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hm, hmn⟩ := twoPole_orders (by omega) D
  have hn : 1 ≤ D.n := by omega
  have hub : (k - 1) * D.n < k * D.m := TwoPoleData.strict_degree_bound (by omega) le_rfl D
  obtain ⟨t₀, ht₀, hc₀, hpos, huniq⟩ := thmX_slack_data hk4 hbeta hnd hep hm hmn hub
  obtain ⟨hF0, hdF⟩ := cenL_facts (𝕜 := K) (k := k) hm D.F0 D.degF
  obtain ⟨hG0, hdG⟩ := cenL_facts (𝕜 := K) (k := k) hn D.G0 D.degG
  have hwt' : ∀ x ∈ tblSupp tb, (id x).wt = w := by
    intro x hx
    simp only [tblSupp, List.mem_toFinset, List.mem_map] at hx
    obtain ⟨ex, hex, rfl⟩ := hx
    exact hwt ex hex
  refine exclusion_twoPole (𝕜 := K) (k := k) (w := w) (ι := Term) hk4 hw
    (F := cenL K k D.m D.F) (G := cenL K k D.n D.G) (m := D.m) (n := D.n)
    hm hn (by omega) hF0 hG0 hdF hdG ?_ (s := tblSupp tb) (tm := id) (Cc := tblCoef tb)
    hwt' ?_ hpos ht₀ hc₀ huniq
  ·
    intro τ hτ
    rw [isMark_lauF hk1 hm D.F0 D.degF hτ, isMark_lauF hk1 hn D.G0 D.degG hτ]
    exact D.matching τ hτ
  ·
    intro i hi j hj p q hp hq
    exact localCert_of_certOK hk4 hw hnd hwt hchk hi hj hp hq

theorem onePole_low {k : ℕ} (hk4 : 4 ≤ k) (hk6 : k ≤ 6) : IsEmpty (OnePoleData k k) := by
  interval_cases k
  · exact onePole_of_table (by norm_num) (by norm_num) (by norm_num) tbl4_nodup tbl4_wt
      tbl4_cert tbl4_endpoint
  · exact onePole_of_table (by norm_num) (by norm_num) (by norm_num) tbl5_nodup tbl5_wt
      tbl5_cert tbl5_endpoint
  · exact onePole_of_table (by norm_num) (by norm_num) (by norm_num) tbl6_nodup tbl6_wt
      tbl6_cert tbl6_endpoint

theorem twoPole_low {k : ℕ} (hk4 : 4 ≤ k) (hk6 : k ≤ 6) : IsEmpty (TwoPoleData k k) := by
  interval_cases k
  · exact twoPole_of_table (by norm_num) (by norm_num) (by norm_num) tbl4_nodup tbl4_wt
      tbl4_cert tbl4_endpoint
  · exact twoPole_of_table (by norm_num) (by norm_num) (by norm_num) tbl5_nodup tbl5_wt
      tbl5_cert tbl5_endpoint
  · exact twoPole_of_table (by norm_num) (by norm_num) (by norm_num) tbl6_nodup tbl6_wt
      tbl6_cert tbl6_endpoint

end JSP773.EqB
end
end

/- FastEqual -/
section
noncomputable section

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four

theorem equalLengths_onePole_isEmpty {k : ℕ} (hk : 4 ≤ k) : IsEmpty (OnePoleData k k) := by
  rcases Nat.lt_or_ge k 7 with h | h
  · exact EqB.onePole_low hk (by omega)
  · exact EqB.onePole_ge7 h

theorem equalLengths_twoPole_isEmpty {k : ℕ} (hk : 4 ≤ k) : IsEmpty (TwoPoleData k k) := by
  rcases Nat.lt_or_ge k 7 with h | h
  · exact EqB.twoPole_low hk (by omega)
  · exact EqB.twoPole_ge7 h

end JSP773
end
end
