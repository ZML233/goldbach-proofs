import Conjectures.TriangleLogSaving.Jr08.Rows

/- SPDX-License-Identifier: Apache-2.0
Adapted from the verified goldbach-proofs module
Conjectures.TriangleLogSaving.Jr06, SHA256
1ec332bb05816800c5c74899e7e640c960be76a1674433b75f03d15f48e75776.
Adapted from goldbach-proofs at 584a98cfe0290466e76cc07de4260b9e30c2d92d,
Conjectures.TriangleLogSaving.Je02 and its Rows, Inverse, Dense, Clique,
Screen and Pairs files. Original reference Je01 has SHA256
2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.

For JR08 we retain the 28 parent sets and replace 68 children.
The new column table, inverse, dual relations, and pair hints are
recomputed. We verify a second mark on the same family, reuse the
recovery argument, and omit the JR06 frame constraints. -/

open Finset
namespace JR08Recovery
lemma recover_matrix {n : ℕ} (a : Matrix (Fin n) (Fin n) ℤ)
    (ha : ∀ i j, a i j % 3 = if i = j then 1 else 0)
    (v : Fin n → ℝ) (hv : ∀ i, ∑ j, (a i j : ℝ) * v j = 0) : v = 0 := by
  have hm : (Int.castRingHom (ZMod 3)).mapMatrix a = 1 := by
    ext i j
    change (a i j : ZMod 3) = _
    have he : a i j ≡ (if i = j then 1 else 0) [ZMOD (3 : ℕ)] := by
      change a i j % 3 = (if i = j then 1 else 0) % 3
      rw [ha]
      split <;> decide
    have hh := (ZMod.intCast_eq_intCast_iff _ _ 3).mpr he
    rw [hh,Matrix.one_apply]
    split <;> simp
  have hn : a.det ≠ 0 := by
    intro h
    have hm' := (Int.castRingHom (ZMod 3)).map_det a
    rw [h, map_zero, hm, Matrix.det_one] at hm'
    exact zero_ne_one hm'
  apply Matrix.eq_zero_of_mulVec_eq_zero (M := (Int.castRingHom ℝ).mapMatrix a)
  · rw [← RingHom.map_det]
    change (a.det : ℝ) ≠ 0
    exact_mod_cast hn
  · funext i
    exact hv i
open Puncture (I)

def packed : List ℕ :=
  [0x9abd60d75b5ae5b54496221c135c96a855cc675ed3050f44676555f1821c373b31a,
   0x1d03822861210b11fcdc266543a15c3f90165361c790f2dcd363001d1ec8742e1aee,
   0x220b347aa4d076d5fbc6c12b6fb66b3e7f3c75331947ecc7baa0e47a6a359418d637,
   0x1051f936b6a2963a1e3bd598f60ac3e3c10c8ee70041889c36e7b01056e98bceaf8de,
   0x125e46b16c88fd1ff6e09619d72c8406ca6c05b6933d69c5b632235214f655c635332,
   0x11e55ec862fa54d6d8f60af1d1c2d62d1b6ee89aac9865ea9616389f9e67dcad5d307,
   0x108767f9e61c85e0aa249b72556bcff8da88557c45333196174658c8261ac42ee4b,
   0x2916ef2a4b09a77444c2fea8aa7387ba6487c8c7b3682b0b7d32b3f75f78918712f7,
   0x11d3aded7e6f411cc59b76c6911064c88bbe68b0e642a8b866d0137f15083e837e5ba,
   0x3f890cb5fc045fff3db27d177e32532eb6ff07a074eb54802cd3385b971,
   0xbe9b2621f40d1ffdb91777467a96f98c24fd16e15ec1fd7f3992f7aad23,
   0x2687721ee06109e3598a7f0fd320a09e76f57650c01cbc88f040a17877ef9a0137b6,
   0x8829485c7cebc22736694fe071000747a73473687a79f390e8eadcfdecca80bba0f4,
   0x23bd17265dc275ff92b4665d36fc4eca46ef744a41c45f87c5fd23598839,
   0x1211aab1adf9c83a49093ee8bf7f5d867681b72704aad083bc636a4213a7b7db949e9,
   0x6b374573194761feb81d3317a4f4ec5ed4ce5cdec54d1e973d28fef6197b,
   0x130a2e5e415f883d6844ac7f1931c15b3ddf87660809f3d93825ac5034744b5679022,
   0x141a5d0594bd625fc28579946eedec51c7e6b169c4fe75bc5a2ac91cbcd41,
   0x1b359d91f1c861b3196a4c31b7ee60ffc6c9804e17ce7e6f2fbe02213102085589e9,
   0x9e882f7bdc040dccb7e495ae7a074010ab7d8223563686bd947c74f7d1d6b52c4b09,
   0xa6142dd174eb061872b336b3849bfd43e29c8ab8d8c12713fe1b95144abb60ef2ff8,
   0x3c4f1710be38271f47906cbd4cc9c4f557b4143d4efb61350d3374a4ce893,
   0x1177d8165571633d2c7f12b3cee79179b8ebc5608a7c4a4dc7c0a8f1b6bad18277b09,
   0xb4ed45323aa8755dd6b14637e65d4ee0071c3cb7ecf2239f264d773d03a89,
   0x187744e8bd00c27a00fad908a50136413368484a67cd7c4576e48c688d37339ff5d6,
   0x21ec7cf96aff960198413d2a7b317eca01554b627c6d66add719b7f05a306b,
   0x9555da5c4c91c8a58bd6fc6fddc4c8bea7b9142cf0fb2267dbb09559618517bbbf90,
   0x1230e4aab06a1c82aa7fface1192c302ed6c78a47ef1f4ded7a78e4c86163552da637,
   0x65c576ec40fec204c8c3b77f71947c5e03ffe2277548340985385965f81211,
   0x236af40e219ccb8afece9db19391d8803f5460cbf56ca53f464cee15a91108efecb8,
   0x1315064c4c2fc460e5a4b267e54bd751a0bffa6765fd89c1c8f943dc6d1b703,
   0x393f12e4e48f4d22b0ee1737afe385f4e23fef3631f89d455aea7eae95ea5d9,
   0xabbd38aeadade76812ca45a70faa91dea6bfcda295e9d7d010be2f25105725b,
   0x8f38744ca492c021615d26b0c01bc170e8a1b18be18c83656ce4cf6875976851f917,
   0x1a03f52c09e22f5faac7900be4ae04579307642fe420092cfefd754df59d4c6df650,
   0x10b361e2a7e902fb22565f3b9fb73213f1b68662ea073986d108d70019925ea77309d,
   0x9a55001611f2aa7bc4327cf5a8d9655152b2c26bc4cdfd80b2c37f9ce9c0914da935,
   0x919d2e5c954c684441afaf84d1aea3730b745f5007b236e3cbb657dd48e9f990c64c,
   0x10b32b8bc5a003db8354b1f47252758277fc72257d82db6ab7ebbf66af29f1c3023a2,
   0x25fde66d7b6acf852af99de4fd9b345572f25c9e706d2aa924feab5af6a77042c1d1,
   0x20337aa0c0909b638385ed0f52effb59bf43f68e7c1bd8770323940887f9d7e1,
   0xfb9a42c6358106a74c6da2b5190d7772f2660dcc86ae743d0c4df1260f3a5222b14,
   0x609a6fe241b1d22a8a91c72df8cff20d3dcbe3ab74538965096aa74b2cd70873,
   0x11a1be65357e1803f3838a4acdc1eece3a451d05615dfa8cdca671ee95b2efd4d8dc8,
   0x121cf4fa6c515767f9fb55589ea6fd627b963ab025cfa9c2f1c3fe1131b6e9a29,
   0x93ec9cff5b52211d3dbf80b36d5bcb9249b56eecd279ac7deeeafc164d4f9a812077,
   0x1852d33d68bbfbf0bacbfeaeb653ac4de69d913e7181198fdcdd27204354dab27995,
   0xa288e1a527d21a267480b457508d626d725ed178a0341ddd4f230e505535fe7345da,
   0x3656deef44f40637edf20009dbf4f82772c2b010716efd48d54bf8e6ae7354f4b,
   0xa3049ccdcedc12a7c9d6001d93dee87658481031544cf7da7fe3e96724a896eb1,
   0x14d0a09b7031a0e397c243f3c355d3466f3147f9b3f42242e80e4ff9483a838bbdec,
   0x1e90dd6696c9437f75d820058bb9cb96308d83093fce6e78f7fabbae887485cce3,
   0xa58de0192d5ae210d1d05a36e0a038ee7fe155bd889b90b0f8083502d9f8e50be904,
   0x1c079f72f016e80427005a9eabc806a43fe96c59fed55d0630994b78e397f3ef867c,
   0x1d5b3c05805534de1ffa7ee2d1c163ecb34cc45747e65e24501109a56f6ff565576a,
   0x9e6c0a22b969f77834f452eba2522947edfd92a6381e3cef8ebb156349aa147ca65e,
   0x561d7e6c3acf6ec4eac67d018c7cc036779f7be29e1e44f8c1f90a4127b5cc625c5,
   0x5bb29833c45bca7e61886010a32d62c291a8891bbf6b4b6ae7f032f6caf27ae779,
   0x11317c89b4d135f7b24992031e9882847b4f99b533e41e240b7d098cf926c5a373b,
   0x3394759d1e73a1e716dcb6095bc9878d71eecd1f9bac5a6c22771ca59e8d9f82681,
   0x304d37f120d8e9154548e396fc67f9069ee5f1d5ba29c4b284b56da6648979dd,
   0xa5bbe45acbc7418cd650387d4b82db9d4e37c4956e1a26bf7217610baa28fbb6be69,
   0x12595d87fbe1853b3104d9978cee35b04fb8f901b4d5429dca11cc542198e218a5c63,
   0x10f63e7cb57fcb00cc209e953d98bf6500aaa5b13e36b356ebd07ad3c8bc5f,
   0x32e2bb76207f61026461dbbfb8ca3e2f01fff113baa41a04c35ca21043b5ed,
   0x232c41ffe4f40a15090a3858a366f6e6e487c239b6410a1b87744d5515d7bb4f9082,
   0x1fe0ce7a5df39e10b5cf8a2c684740c24b6ff5b602342a6826f7c4d258556616cbb6,
   0x8d50a55057280472ceba54d3576a746e1e02cc21b2d2134c64d1176abed744bf11cb,
   0x10b08b1d74ffb929f2c3bc6ab38c239e7bd97499119cc9c25b550f8ce6d11a7a042bc,
   0x98a83262617e23072d25933f2a5eba8d05ffd33b2fec4e0e4a0117c5b4a297,
   0x21f36e9edd490b20295d60512fbf551733edfc711b6051b70225888c339d775de1b9,
   0x359ba2b98ca3b0ff5c0e998bd27a762f6a672e9f7c561e80fde91c346525,
   0x9b9f97141d37362973ab56332c9f1c3629ab50b6cc82343422292e85a7e52857e3b8,
   0x92f27f0629ec9062b7cab76bd9d2ec24af47dbfca9e752e7f263aa786e6fa6e90ce1,
   0x11e560033ddeb822c69049ac2621233d2ca1ded350f1826b2e015c051706c1b23e1ce,
   0x119fdb667740a1cdeeacc372d48aaa0ba73aa65284d83180842c937c10c59a8412a2e,
   0x1e278b885f1c138fa3c8365ea664e27aabda0a1eaaa877af8b7df30148b6f,
   0xabba6aa1a45bb3663997c5c16ef1f115a714b347ae940d8e8eb225423b88a022fd5d,
   0x10c87f4b1f083bb153989bf40df7787a1ca66a8cf5c0cc15ab51323cc61312b4044f3,
   0x2573c97444aa95e0ca1c3336ab4a60ceedb61be52654fdc333ae630649614ac7eb57,
   0x4d5eb06badad72daa24b110e09ae4b542ae633af698287a233b2cc4bff037c060c9,
   0xe81c11430908588fe6e1332a1d0ae1fc80b29b0e3c8796e69b1864e3fd0a741225b,
   0x8cda868ec6685fb6e48ed68281c6513ac34fa45f8fa521a4037e343a17fe5f0307ba,
   0xa8574a98f0df6cdc9a75e4267b0762e425cecf06aca1447d8a7344a30b6c5691bc89,
   0x188b4c5e4a11fec476db9694212318c506d4f34ce8985787dcc9d3dd2f9aa7006091,
   0x828fc9b5b514b1d0f1deacc7b0561f1e08647738020c44e1b73db8c03e55e14a3533,
   0x92f27f0629ec9062b7cab76bd9d2ec24af47dbfca9e752e7f26452f5e2f2dcf8c279,
   0x12358570b417b80997cb790f4b8959b023b553920ce83d93b9d5568b75503605e7060,
   0x879b78ba5d61934d96e965d177bed1ae248d6bc0a25892f915bbebf56e146e6b843e,
   0x152a59a885759de3a2d2339f3d227480cd53c81f0486c19b57ed2cd0816d1dfb1c5,
   0x5a76a2991d543aaeeb58a31bf32ea770038e1e5bf67970b778e82c6a8687d,
   0x1fc4865afe022fff9ed93e8bbf1929975b7f83d03b9261f0b448ae5eb2f,
   0x5f4d9310fa068ffedc8bbba33d4b7cc6127e8b70b2b725d0cff359b425d,
   0x8cdc3945cdc57d0270acedadfad982e9971b8d46e1b198846bd0f30b11a23eed6920,
   0x1a8d80d22003db1ae68330d25d869ca94d62fa7bd11ec62bd4e9ff8f64872c648290,
   0x11de8b932ee13affc95a332e9b7e27652377ba2521825717122f35bb47e7,
   0x359ba2b98ca3b0ff5c0e998bd27a762f6a672e6f6487054521bf361b5885,
   0x110433961c7af0911b236c4ee82175a390e74b54bc37c2b951a3bd59d15a78f3c9918,
   0xa0d2e82ca5eb12fe142bcca3776f628e3f358b4e2d950fcf506f373b8a5f,
   0x12339c62e69d91623937014fc9b56608e76b054841caa9c2bae8d8fba08ef633fe6cc,
   0x12269e3e92b1201045e3857c0639bd9737eb65f0a14a3320232ec8700638b744a884f,
   0x1e278b885f1c138fa3c8365ea664e27aabda0a1ea88bf2f6ddc7f3a9c1fed,
   0x12134b389b7315a219e85ba52c4cfb3ae0ff77bf221f9081bc4d994c58c722ffd2423,
   0x19ca3ace8f39d0f38b6e5b04ade4c3c6b8f7a8751ad5e7ef5539539afcec50b8e47,
   0x90e7a7d3628abb3fcfdaaac4f537eb13dcb1d5812e7de61ce210d0e951e0549d,
   0x1b2b6f77a27a031bf6f90004edfa7c13b961580838b79b256a6325ded8a8a7ea7,
   0x8a776001ffb17684c1f5fa5b1141d8874dd71f5f2e22905b701598d8bebb9e707091,
   0x8d3639268ef56f71ec3b706753326074d9671ee4ae6d3a68fe3e8b610b2bf2c1b8e4,
   0x51824e66e76e0953e4eb000ec9ef743b2c240818aa26d1703f29704fa3488fcc5,
   0xf486eb34b64a1bfbaec1002c5dce5cb1846c1849fe747450bd7c4fa203284771f,
   0x2dd94c19e22de53f30c430085196b1614cbd0f0f4b99836e121c56a4aeaaca49dd,
   0x898be44da689afbd924c9018f4c41423da7ccda99f21816d6a95ec77e81a4e3357,
   0x1821ac655b03b70aa4000fe0a6da4d51af947440e02f728989563c2fdcb099904a85,
   0xabba6aa1a45bb3663997c5c16ef1f115a714b347ae9412a144363f30fd96fbcb5be5,
   0x227d0314e8b49b268d6695411507499c37f603d65fab7e845ef700792a8edc64a6ff,
   0x4d5eb06badad72daa24b110e09ae4b542ae633af69837b243c77a91061b4ab97c61,
   0xe81c11430908588fe6e1332a1d0ae1fc80b29b0e3c8a716cb566fb31251e02c7523,
   0x1c554a43e7919512120211846e2af68c1508a5dff8f58b38d475a7c4d193f9528b6e,
   0xa71f82acb5ebb211586730c00099e04a4cb3face9a2fdf0302ec45235d731ea29104,
   0x188b4c5e4a11fec476db9694212318c506d4f34ce8985787dcc9c124946fa0fea1b9,
   0x828fc9b5b514b1d0f1deacc7b0561f1e08647738020c44e1b73d80966cd4cf44f8ab,
   0x11f248f06f06a013ae2798c0ccf20cf073faa7dfc65d44fa29acef3edbc7c52324e2d,
   0xa7ebf8ce5b8f370aa3aefbb56a684a86372ae150f468e2f08e290f88dea49f443025,
   0x55de9c5756d6f3b4096522d387d548ef535fe6eaf9abd8aed4eeea8594ae01f,
   0x898be44da689afbd924c9018f4c41423da7ccda9ad9338058bbb5d215e9243e537,
   0xa5bc09eba17194c1807fcf98fe23711dd5ec312b6782f62c56814164256c61670e03,
   0x19ca3ace8f39d0f38b6e5b04ade4c3c6b8f7668fd08b9a810a332174f4d4bb53075,
   0x90e7a7d3628abb3fcfdaaac4f537eb13dcb1d60332fb5cc5f9b66c5eedbea7d7,
   0x1b2b6f77a27a031bf6f90004edfa7c13b9615820998f21651ed23304e5e257855,
   0x51824e66e76e0953e4eb000ec9ef743b2c240861ccad642f5c7697c1caf59e9cf,
   0xf486eb34b64a1bfbaec1002c5dce5cb1846c192566082c8e1563c5f87a2f73e3d,
   0x15300e7ff67371f0e011a907733fb99e2ad081157cc77550f86aa45948ff1f1dd38,
   0x1473def13435ee26c31a6c3d61c015bd16215e35e5a881534d435d801c7926f392c5,
   0x2dd94c19e22de53f30c430085196b16148d4448ddfb5a5b575f2439c67a5e18bf7,
   0x1019bd5060484db1c1c2f687a977fdacdfa276b181b5dbcba1646e3d70c0b5cd,
   0x186ec4a7f145886f6efa601204e48f87761a4307abc83b1b0854a689b9c1f56cc878,
   0x304d37f120d8e9154548e396fc67f9069ee7641485219362e42d35e9e72ba237,
   0x10f63e7cb57fcb00cc209e953d98bf650501621225a2c4755329455baf356d,
   0x32e2bb76207f61026461dbbfb8ca3e2f0f04263670e84d5ff96701a7f72117,
   0x98a83262617e23072d25933f2a5eba8d2d0c72a352b8e81fec20368ccee415,
   0x1c9f89727247a69158770b9bd7f1c2fa7872557e9f82ab85fc44bd53b562d0f,
   0x11f6ce20f90135f418264df7899e069b224e9892acb0a975c5dbda0bd52eaa6c24e83,
   0x10fe332eb96d4cb358b07c360d33b1f5a96aaa5167b649cd3b2250a3dc8ca9d82a31e,
   0x90e4222166fcd8154b659ec918231a306335aabdfdee23ca01ce38c065e8ebb432da,
   0x11564681d657826dfe724580356381f1513dcb5239669ef95231f2007463709f4e69f,
   0x108a502dd124762c5cc795a0dc301b64e4c7ecaf671e7ff9ced80ef17fedbf52d20,
   0x12217f2c1602ce0b71e94a41fb5c1cfd81573d7f68489bcaa3c4e2622ea1ed6491a9d,
   0x55de9c5756d6f3b4096522d387d548ef6957007bde880291f4cceb146ec07fd,
   0x10f898e63b75aee76daf63cd50deafb9eb27332a52f2cfe652ed25c5c66dcf27a0b5e,
   0x1019bd5060484db1c1c2f687a977fdacdfa1fb4c0ed038a0c7ecb72aa0ca212d,
   0x5a76a2991d543aaeeb58a31bf32ea835b3751d8c22450b1f6cfc92d088fcd,
   0x1fc4865afe022fff9ed93e8bbf1b7aa7107d14539e6199ccf17be06611f,
   0x5f4d9310fa068ffedc8bbba33d526ff531773cfadb24cd65878cefca42d,
   0x13d4e6f2d6be1be4ae037c301ea318b087938c0e04efe7d385cd22a06a7e74c18950,
   0x11de8b932ee13affc95a332e9b7f74fdf9465b6f0916e682f49c01df6d57,
   0x1c9f89727247a69158770b9bd7f1c2fa711ff7a3a88e9d8f9c5012796cb1fc5,
   0x8c517cc2bcf7157c5b0b4d06bddd44a4edae8543c9d4fd2fb349cd6ffd9c1508d50e,
   0x115f259b30a364412ed9a455656a0eccb779e1a5f72dbafac88ffa172ecae49093929,
   0xa0d2e82ca5eb12fe142bcca3777b1cedc37936e751ce1a9a46426480db4f,
   0x1821ac655b03b70aa4000fe0a6da4d51af9474410952dcbb475a3deb3bdedb400b17,
   0x908c2ac2d97d04bc26934e5e1a043ffe4ef73753ebaf05ea35e6eda7da355bec6e0a,
   0x82947021922cd9ef9a871a94a8163702ca0cd6f3e25806180b966abf998fc6aaac47,
   0x931073cdedbed45a6d5b39efa0f2c71f91b40f41c73292247debf369f18008c3aa78,
   0xa7699ebfdd33ac006411a7df63f51505fdf1e4931ed233435898946c77c33554a27b,
   0x123dfa7822eecf72a90f979a01ec04e02da4a4530348b6861372b79bb79fab98ed011,
   0x9425534c49460cca737c5ecd72598efc92f94c8c66482a41f41b9813edea407cd735,
   0x10d1bf4563f719c40ffb7aaf2ea1c0484d24a181d0d8ad65a9824e541c29f37dabd58,
   0x11975858647e430e0db9575d54b651937fe20c59829a9e70395dc07b07bd7691e5377,
   0x11b3d71a154facb6be4deb83fe4ba1b2e52f74264281745469eb3de85f303049c8ecf,
   0x59dfb58c5e1208e7129ae34997ce59b47a43c4f713bd3216c93ef1c20e0ab548fe,
   0x129b8c4ebe7aec844b10c02049c93341333218acb72dbe6ba57565b749ea960ac0cac]

def tails : List (List ℤ) :=
  [[-13,15,15,5,7,-17,-15,-9,19,3,-33,-17,-11,-9,-11,17,-33,-29,-13,3,-9,9,-5,-13,9,-11,-27,5,26,2,-38,-4,-28,12,-4,24,-24,-22,24,2,8,-4,-8,-36,2,30,32,24,14,-18,8,16,4,-10,26,6,-4,-30,-12,-16,-18,20,24,10,-18,-30,20,2,8,28,-16,-36,12,20,30,22,4,-30,18,26,-12,-8,36,-30,2,-2,-22,-14,14,14,6,-8,-28,12,36,4,32,10,-6,-26,34,22,8,-8,-6,-12,-2,0,-32,-14,24,-16,14,-16,-32,-2,-24,26,26,4,-18,-8,36,24,-8,-12,10,-4,40,28,16,-4,16,-22,10,16,-10,6,26,4,0,-28,-24,-20,-20,20,10,-6,-6,-16,12,8,2,8,2,-20,18,26,-2,-16,10,0,6,-2,-8,8,6,-8,-2,-24,-14,-8,-28,6,0],
   [-31,35,-9,-3,29,-33,29,-32,7,-17,-15,-12,-41,1,6,8,7,19,20,-47,13,-8,38,-24,-16,22,12,7,19,-19,4,-11,-27,26,-49,17,-2,-6,19,19,29,-19,-27,11,-21,-21,-24,54,1,32,-17,-1,36,1,4,3,63,-52,32,-12,-45,33,2,7,-11,1,-1,13,31,-3,7,-12,-32,-25,-16,41,-36,2,-21,34,20,-6,-19,-5,20,-38,0,9,-24,46,-28,2,13,6,29,8,43,12,-7,8,3,-28,-4,54,11,1,-31,14,17,-12,-7,-22,36,-31,4,-7,-38,22,-47,37,7,4,21,16,49,-9,-7,6,-2,-16,-12,45,-14,-16,-21,17,10,-29,0,-11,27,-33,1,-4,-39,21,-28,23,10,6,3,20,24,8,-22,-5,-20,-34,-17,38,-11,8,-31,28,12,-18,-13,3,16,-25,0,4,-31,23,-45],
   [73,49,92,-20,39,30,41,90,57,38,-3,84,13,3,45,29,3,43,25,11,-4,61,28,44,-24,48,17,21,-42,-34,-67,51,-44,1,-43,-61,-41,-4,4,-7,38,29,-25,-47,27,-25,27,0,25,-7,-13,-21,34,15,22,18,-54,-31,-93,25,-16,28,-15,-58,6,-26,40,-50,36,36,6,32,25,-9,29,11,9,-57,37,-28,25,-16,-9,-28,-32,-11,-62,48,6,1,-2,-54,-30,27,23,-63,2,13,-33,8,25,-28,-1,15,42,-35,-2,-18,21,0,21,4,-36,4,-38,38,-8,-16,-2,-65,-21,9,21,-25,5,29,-13,15,36,-34,5,7,35,-49,-5,-19,28,-6,26,7,-70,0,-55,38,-2,-21,-32,-59,-28,-10,-1,-44,17,30,-9,-6,38,-32,16,35,17,-43,10,3,53,-19,8,8,-50,-20,-54,42,6,20,-21],
   [-48,-7,-54,22,15,67,-1,29,31,14,67,-22,-20,-12,48,32,-3,-15,-19,-18,53,46,-20,-61,-6,25,-34,4,3,36,36,-14,-4,-65,22,4,1,-44,-14,8,-6,13,-58,-27,-30,26,2,47,-30,-39,10,79,43,-39,-6,18,40,-15,80,25,0,-71,-4,-7,-24,-40,-55,56,50,-37,-15,-30,-64,11,24,28,-20,-47,52,37,18,-40,18,-1,41,31,67,-35,-4,-49,20,-60,-42,-2,-48,39,35,31,-55,-27,9,5,9,10,-86,-47,11,50,13,-16,45,-18,80,22,16,6,7,-46,13,-25,-9,-40,-49,-7,56,0,-42,-2,-11,21,36,39,-57,-27,65,60,37,-23,25,-32,44,8,52,-31,-26,-62,-2,-6,-30,-28,-58,8,26,12,-26,-40,-13,18,26,10,-43,-35,40,51,-12,-17,42,-8,81,22,51,-18,-22,-71,-17]]

def totals : List ℤ := [66,66,173,66,164,157,171,169,192,39,39,172,166,39,189,39,182,39,173,165,172,39,149,39,168,39,172,163,39,164,39,39,39,161,170,177,171,160,174,169,39,166,39,176,39,169,161,188,39,39,188,39,164,166,184,168,153,39,39,39,33,173,175,33,33,164,158,159,154,33,167,33,156,151,160,166,33,165,163,175,9,9,162,169,181,9,151,158,152,177,33,33,33,174,170,33,33,182,33,170,183,33,195,33,33,33,175,168,33,33,33,33,179,165,161,9,9,184,180,181,9,177,151,33,33,161,33,33,33,33,33,174,159,33,33,186,33,33,33,33,33,161,174,166,181,162,175,33,156,33,33,33,33,162,33,33,156,173,33,179,168,167,182,171,165,181,170,179,171,158,180,-30,-6,176,20]

def adj (j i : ℕ) : ℤ :=
  if j < 171 then ((packed.getD j 0 / 3^i) % 3 : ℕ) else
  (tails.getD (j-171) []).getD i 0

def total (j : ℕ) := totals.getD j 0
def entry (j x : ℕ) := total j - 2 * ∑ i ∈ points x, adj j i
def certCol (j x : ℕ) : Prop :=
  if j < 171 then entry j x % 3 = if j = x then 1 else 0 else entry j x = 0

instance (j x : ℕ) : Decidable (certCol j x) := by unfold certCol; infer_instance

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma sums : ∀ j : Fin 175, (∑ i ∈ I, adj j i) = total j := by decide +kernel

set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
lemma checked0 : ∀ z : Fin 35, ∀ x : Fin 171, certCol (0 + z.val) x := by decide +kernel

set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
lemma checked1 : ∀ z : Fin 35, ∀ x : Fin 171, certCol (35 + z.val) x := by decide +kernel

set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
lemma checked2 : ∀ z : Fin 35, ∀ x : Fin 171, certCol (70 + z.val) x := by decide +kernel

set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
lemma checked3 : ∀ z : Fin 35, ∀ x : Fin 171, certCol (105 + z.val) x := by decide +kernel

set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
lemma checked4 : ∀ z : Fin 35, ∀ x : Fin 171, certCol (140 + z.val) x := by decide +kernel

set_option maxRecDepth 16384 in
lemma checked {i : ℕ} (hi : i < 175) : ∀ x : Fin 171, certCol i x := by
  by_cases h0 : i < 35
  · have h : ∀ x : Fin 171, certCol (0 + (i - 0)) x := checked0 ⟨i - 0, by omega⟩
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases h1 : i < 70
  · have h : ∀ x : Fin 171, certCol (35 + (i - 35)) x := checked1 ⟨i - 35, by omega⟩
    rwa [show 35 + (i - 35) = i by omega] at h
  by_cases h2 : i < 105
  · have h : ∀ x : Fin 171, certCol (70 + (i - 70)) x := checked2 ⟨i - 70, by omega⟩
    rwa [show 70 + (i - 70) = i by omega] at h
  by_cases h3 : i < 140
  · have h : ∀ x : Fin 171, certCol (105 + (i - 105)) x := checked3 ⟨i - 105, by omega⟩
    rwa [show 105 + (i - 105) = i by omega] at h
  have h : ∀ x : Fin 171, certCol (140 + (i - 140)) x := checked4 ⟨i - 140, by omega⟩
  rwa [show 140 + (i - 140) = i by omega] at h

lemma column {j x : ℕ} (hj : j ∈ I) (hx : x ∈ D) :
    (∑ i ∈ I, adj j i) - 2*(∑ i ∈ traceCol x, adj j i) = entry j x := by
  have hs : (∑ i ∈ I, adj j i) = total j := sums ⟨_,mem_range.mp hj⟩
  rw [hs,point_eq hx,entry]

noncomputable def score (w : ℕ → ℝ) (i : ℕ) :=
  (∑ x ∈ D, w x) - 2 * ∑ x ∈ R i, w x

lemma expansion (d : ℕ → ℝ) {j : ℕ} (hj : j ∈ I) :
    (∑ i ∈ I, (adj j i : ℝ) * score d i) =
      ∑ x ∈ D, (entry j x : ℝ) * d x := by
  have he (i : ℕ) :
      (adj j i : ℝ) * score d i =
        ∑ x ∈ D, ((adj j i : ℝ) - 2 * if hit x i then (adj j i : ℝ) else 0) * d x := by
    rw [score,R,sum_filter]
    simp only [sub_mul,mul_assoc,ite_mul,zero_mul,sum_sub_distrib,← mul_sum]
    rw [mul_sub, mul_left_comm _ 2]
    simp only [mul_sum,mul_ite,mul_zero]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun x h => ?_
  have hc : (∑ i ∈ I, (adj j i : ℝ)) - 2*(∑ i ∈ traceCol x,(adj j i : ℝ)) =
      (entry j x:ℝ) := by exact_mod_cast column hj h
  rw [← sum_mul,sum_sub_distrib,← mul_sum,← sum_filter]
  unfold traceCol at hc
  rw [hc]

lemma from_zero (d : ℕ → ℝ) (h : ∀ i ∈ I, score d i = 0) : ∀ x ∈ D, d x = 0 := by
  let B : Matrix (Fin 171) (Fin 171) ℤ := Matrix.of fun i j => entry i j
  have one (i j : Fin 171) : B i j % 3 = if i = j then 1 else 0 := by
    have q := checked (i:=i.val) (by omega) j
    unfold certCol at q
    rw [ite_eq_left i.isLt] at q
    by_cases hj : i = j
    · subst j
      rw [ite_eq_left rfl] at q
      rw [ite_eq_left rfl]
      exact q
    have hne : i.val ≠ j.val := fun h => hj (Fin.ext h)
    rw [ite_eq_right hne] at q
    rw [ite_eq_right hj]
    exact q
  have zv (i : Fin 171) : ∑ j : Fin 171, (B i j : ℝ) * d j = 0 := by
    have eq := expansion d (j:=i.val) (mem_range.mpr (by omega))
    rw [sum_eq_zero (fun i hi => by rw [h i hi,mul_zero]),D,Finset.sum_range] at eq
    exact eq.symm
  have z := recover_matrix B one (fun j => d j) zv
  intro x hx
  exact congrFun z ⟨x,mem_range.mp hx⟩

def vec (i : ℕ) (l : Fin 4) := adj (171 + l.val) i

lemma annihilate (d : ℕ → ℝ) (l : Fin 4) :
    ∑ i ∈ I, (vec i l : ℝ) * score d i = 0 := by
  unfold vec
  rw [expansion d (mem_range.mpr (by omega))]
  refine sum_eq_zero fun x hx => ?_
  have e : certCol (171 + l.val) x :=
    checked (i:=171 + l.val) (by omega) ⟨x,mem_range.mp hx⟩
  unfold certCol at e
  rw [ite_eq_right (by omega)] at e
  rw [e,Int.cast_zero,zero_mul]

end JR08Recovery
