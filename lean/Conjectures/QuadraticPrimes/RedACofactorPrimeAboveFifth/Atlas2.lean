import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Atlas1

/- Index of coefficients for finite profile comparisons. -/

noncomputable section
open scoped BigOperators Classical
open Finset Filter
open Conjectures.QuadraticPrimes.LpfBaselineAux
open Conjectures.QuadraticPrimes.LpfBaselineRootPhases
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Conjectures.QuadraticPrimes.RedAForcedClass
open Conjectures.QuadraticPrimes.RedAForcedSieve
open Conjectures.QuadraticPrimes.RedASquarefreeMod
open Conjectures.QuadraticPrimes.RedASquarefreeSieve
open Conjectures.QuadraticPrimes.RedASquarefreeChebyshev

namespace Conjectures.QuadraticPrimes.MarkedCofactor

namespace Profile
namespace Lift
open Columns Sift Columns.Grid
namespace Rosser
namespace Scope
namespace Desk
namespace Engine
namespace Packed
namespace Island

open Screen Aero
def tree628 : Book := .node ((0x72ed60a0000000000000573df035b8effffffffffffb24aa5a3d798) + (-0x3167a180000000000000540fd630881ffffffffffffc48aa2cd04be) * 2^2304 + (-0x3f5e7ee0000000000000032e143021dffffffffffffe24551436e0c) * 2^2880 + (0x1d666900000000000000000016d528000000000000123ffd6ded2f) * 2^7488) (fun _ => .leaf)

def tree629 : Book := .node ((0x5d4240ffffffffffffe47b5f4b528f) + (0x1fd84e0000000000001b84a0ccacb0) * 2^2304 + (0x3034310000000000000dc250739ce1) * 2^2880 + (0x27a7960000000000000dc25062c189) * 2^8064) (fun _ => .leaf)

def tree630 : Book := .node ((0x316b26ffffffffffffffffffa1f5ec) + (0xd88a2a0000000000000000010656d0) * 2^2304 + (0x50d87300000000000000000078bccc) * 2^2880 + (0x1135931000000000000000000e85648) * 2^8640) (fun _ => .leaf)

def tree631 : Book := .node ((0x11180aaf97db8fffffffffff9c3e8a7f412cc00000000000311f7144682f3) + (0x39cae0722bd5fffffffffffff85ad28a0b99ffffffffffff75674a777b66) * 2^2304 + (0x5cbf897718a20000000000006cd62cdb37c3fffffffffffeb91bf1163b1a) * 2^3456) (fun i => match i with
    | 6 => tree316
    | 7 => tree317
    | 8 => tree318
    | 9 => tree319
    | _ => .leaf)

def tree632 : Book := .node ((0x1245fa72926a6fffffffffffb123fc95ecc6b000000000000e2e3efe2292f) + (0x27e3f17887520000000000001c422eb05f35ffffffffffff95a7b05d3698) * 2^2304 + (0x1bf50bd6589900000000000036a27ee2ad9affffffffffff9b3616478ed4) * 2^3456 + (-0xb1d4acaf2bfffffffffffff107770e5e771000000000000b3c78680eccc) * 2^4032) (fun i => match i with
    | 7 => tree320
    | 8 => tree321
    | 9 => tree322
    | _ => .leaf)

def tree633 : Book := .node ((0x10c1bae559e69fffffffffffc9556ce14cf74ffffffffffff5e19698330cb) + (0xa9fee43016e0000000000004e45b8ca4137ffffffffffffb7481e25d560) * 2^2304 + (-0x8982f7ffffffffffffaa6f4a9a7e6b000000000000496453c5319b) * 2^3456 + (-0x30b8eb5bedf9fffffffffffec500d96d256d00000000000098a571c420de) * 2^4608) (fun _ => .leaf)

def tree634 : Book := .node ((0x3752b3336b750000000000000477a40865b3fffffffffffdaa5354d50b74) + (-0x5db1c6b1535ffffffffffffa7f334d57aae00000000000028f50aa1d832) * 2^2304 + (-0x25d605cffffffffffffdad8fcf4739100000000000010c8c86c579f) * 2^3456 + (-0x2eee66e6beedffffffffffff58c8684e3050ffffffffffffee13aafa76fb) * 2^5184) (fun _ => .leaf)

def tree635 : Book := .node ((0x9f556be464b000000000000906ec06c7b42fffffffffffe402e3d209bf3) + (-0x4067377b297ffffffffffffc8a6d6566fa00000000000000b4dce72d654) * 2^2304 + (0xcb9d0e0000000000001058bdff0521fffffffffffffdb84ce938d3) * 2^3456 + (-0x5dc42ec0000000000000eee8bc3f7f9ffffffffffffa47151b83fab) * 2^5760) (fun _ => .leaf)

def tree636 : Book := .node ((0x76c408f00000000000055ede2f829a2ffffffffffff16a518387be5) + (0x3e8f2000000000000073dbd3fd1e800000000000027cd66113994) * 2^2304 + (0xad75a0000000000000040ac5ab1fb7000000000000023ff6902800) * 2^3456 + (-0x154b900000000000002a6277347c29ffffffffffffa4d34bdbd4e0) * 2^6336) (fun _ => .leaf)

def tree637 : Book := .node ((0x146a54cc00000000000005410428bf28ffffffffffffac25385dfdaa) + (-0x3167a180000000000000540fd630881ffffffffffffc48aa2cd04be) * 2^2304 + (0x5a932d0000000000000000012857a0ffffffffffffff6034adddfa) * 2^3456 + (-0xfdde3c6000000000000000004f10a8bffffffffffffe2454ff26f32) * 2^6912) (fun _ => .leaf)

def tree638 : Book := .node ((0x8db259ffffffffffffe47b5f8b6450) + (0x1fd84e0000000000001b84a0ccacb0) * 2^2304 + (0x5fe2270000000000000000003d62a5) * 2^3456 + (-0x164068fffffffffffff23dafc19e73) * 2^7488) (fun _ => .leaf)

def tree639 : Book := .node ((0xbc8c99ffffffffffffffffffc7f316) + (0xd88a2a0000000000000000010656d0) * 2^2304 + (-0x206577000000000000000000098c61) * 2^3456 + (0x35863c0000000000000000007bf5f8) * 2^8064) (fun _ => .leaf)

def tree640 : Book := .node ((0xc0475c00000000000000000075d420) + (0xae707ffffffffffffffffffe56a82) * 2^2304 + (-0x20319b00000000000000000013837e) * 2^3456 + (0x3e69640000000000000000001f4945) * 2^8640) (fun _ => .leaf)

def tree641 : Book := .node ((0xdcbc818356fbfffffffffffce4fb831c9c0fffffffffffff4bdbeaab1ee4) + (0xa9fee43016e0000000000004e5fdfebeda9ffffffffffffb7481e25d560) * 2^2304 + (-0x27af2844158dfffffffffffe838a59e2cdb6000000000000b381317f3d7e) * 2^4032) (fun i => match i with
    | 7 => tree323
    | 8 => tree324
    | _ => .leaf)

def tree642 : Book := .node ((0x6be228d622d5ffffffffffff064ff5c78fa2fffffffffffdceab3df76c9a) + (-0x5db1c6b1535ffffffffffffa7f334d57aae00000000000028f50aa1d832) * 2^2304 + (-0x2102b2e2ba62ffffffffffff5e5cc03f0cd4000000000000295873eead01) * 2^4032 + (-0x1c2473f1c7dfffffffffffff5e5cc013ab16000000000000168dbc1fde4f) * 2^4608) (fun _ => .leaf)

def tree643 : Book := .node ((0x4b34334712140000000000000e559ae74088fffffffffffdb7f85618d7ac) + (-0x4067377b297ffffffffffffc8a6d6566fa00000000000000b4dce72d654) * 2^2304 + (-0x5c50622bf43ffffffffffffde5325497326ffffffffffffd8645c146cea) * 2^4032 + (-0x1638a71936cfffffffffffffaf98ea6e98f5ffffffffffffd5b2d1fa54cb) * 2^5184) (fun _ => .leaf)

def tree644 : Book := .node ((0x1ba1bb8c593d000000000000539e8c0d4ee4fffffffffffecf0a7f0b486d) + (0x3e8f2000000000000073dbd3fd1e800000000000027cd66113994) * 2^2304 + (-0x20b4132000000000000010587c9acfcffffffffffffd3ac9abf5ee8) * 2^4032 + (-0x3aa2400000000000001461da8a1112ffffffffffffb309a1094937) * 2^5760) (fun _ => .leaf)

def tree645 : Book := .node ((0x7bcf04700000000000005410a24cc1dffffffffffffa6cff46e8050) + (-0x3167a180000000000000540fd630881ffffffffffffc48aa2cd04be) * 2^2304 + (-0x1f77e0100000000000000000c295f4fffffffffffffe2455181c594) * 2^4032 + (-0xd017c0fffffffffffffffffff06f57ffffffffffffe2454fca299d) * 2^6336) (fun _ => .leaf)

def tree646 : Book := .node ((0xdf7105ffffffffffffe47b5f7820ed) + (0x1fd84e0000000000001b84a0ccacb0) * 2^2304 + (-0x320b04fffffffffffff23dafa25b70) * 2^4032 + (0x1b9b950000000000000dc2507d08c7) * 2^6912) (fun _ => .leaf)

def tree647 : Book := .node ((0xfc12180000000000000000008741f2) + (0xd88a2a0000000000000000010656d0) * 2^2304 + (0x58e20c000000000000000000609f12) * 2^4032 + (0x309a8b000000000000000000697a6d) * 2^7488) (fun _ => .leaf)

def tree648 : Book := .node ((0xed4ef6000000000000000000a3e3d1) + (0xae707ffffffffffffffffffe56a82) * 2^2304 + (0x3f5a9a000000000000000000086b08) * 2^4032 + (-0x32a9d90000000000000000001bd303) * 2^8064) (fun _ => .leaf)

def tree649 : Book := .node ((0x87f7aa) + (-0x2f736) * 2^2304 + (-0x557f1) * 2^4032 + (0x1e33d) * 2^8640) (fun _ => .leaf)

def tree650 : Book := .node ((0xc2b501c90e7ffffffffffffc8a6d7625028fffffffffffdf44e88001bcf) + (-0x4067377b297ffffffffffffc8a6d6566fa00000000000000b4dce72d654) * 2^2304 + (0x243ac200000000000055e00ef596e80000000000004319d3d676c2) * 2^4608) (fun _ => .leaf)

def tree651 : Book := .node ((0x54fab260000000000004f56fc54bdc9fffffffffffed2684cffd574) + (0x3e8f2000000000000073dbd3fd1e800000000000027cd66113994) * 2^2304 + (0x272790000000000000039edeb50cb300000000000033c184d6343b) * 2^4608 + (-0x21ba216fffffffffffff3aa189ed0a7ffffffffffffcd5f3e0878c6) * 2^5184) (fun _ => .leaf)

def tree652 : Book := .node ((0x52381b80000000000000540fdfa093dffffffffffffa6cff2be5ebc) + (-0x3167a180000000000000540fd630881ffffffffffffc48aa2cd04be) * 2^2304 + (-0x13f29830000000000000000004123a2ffffffffffffe2454fdfd3b7) * 2^4608 + (-0x5e9eb1ffffffffffffffffffdbbf53ffffffffffffe2454fd4887e) * 2^5760) (fun _ => .leaf)

def tree653 : Book := .node ((0x1f8255bffffffffffffe47b5f958980) + (0x1fd84e0000000000001b84a0ccacb0) * 2^2304 + (-0x21fec9fffffffffffff23dafa2b478) * 2^4608 + (-0xabcf6dfffffffffffff23dafb258be) * 2^6336) (fun _ => .leaf)

def tree654 : Book := .node ((0xb25138fffffffffffffffffffd6dd3) + (0xd88a2a0000000000000000010656d0) * 2^2304 + (0x2deb630000000000000000006e244f) * 2^4608 + (0x4c27220000000000000000005becec) * 2^6912) (fun _ => .leaf)

def tree655 : Book := .node ((0x394f8a90000000000000540fdaf2d36ffffffffffffa6cff2b74e40) + (-0x3167a180000000000000540fd630881ffffffffffffc48aa2cd04be) * 2^2304 + (0x1c25b10000000000000000000b7e3de0000000000003b756056da06) * 2^5184) (fun _ => .leaf)

def tree656 : Book := .node ((0x36b5fc2ffffffffffffe47b5f979841) + (0x1fd84e0000000000001b84a0ccacb0) * 2^2304 + (-0x558433fffffffffffff23dafabf51f) * 2^5184 + (0xbfb8c0000000000000dc250605961) * 2^5760) (fun _ => .leaf)

def tree657 : Book := .node ((0x103e6d20000000000000000004eab1c) + (0xd88a2a0000000000000000010656d0) * 2^2304 + (-0x26b96affffffffffffffffffcdc840) * 2^5184 + (0x3889540000000000000000003a6d3c) * 2^6336) (fun _ => .leaf)

def tree658 : Book := .node ((0x73fad10000000000000000002a58ba4) + (0xd88a2a0000000000000000010656d0) * 2^2304 + (0x8249f600000000000000000061a08e) * 2^5760) (fun _ => .leaf)

def tree659 : Book := .node ((0x966e1621b940fffffffffff9754d15b726fc0000000000055aeb73114404) + (0x2be8d0fcb60fffffffffffffc30af5e4a2d7ffffffffffffcb8292cbb379) * 2^2304 + (0xa50740c7ce4f0000000000000646935c9428fffffffffffe1201b7de2efc) * 2^2880) (fun i => match i with
    | 5 => tree325
    | 6 => tree326
    | 7 => tree327
    | 8 => tree328
    | 9 => tree329
    | _ => .leaf)

def tree660 : Book := .node ((0x1014da8a98525fffffffffff9ec3c23270184000000000002f5080d040257) + (0x1ce5703915eafffffffffffffc2d694505ccffffffffffffbab3a53bbdb3) * 2^2304 + (0x45e45281d592000000000000686e3641e253fffffffffffed8a820746f40) * 2^2880 + (0x2e5fc4bb8c51000000000000365c395dcac1ffffffffffff5c8df88b1d8d) * 2^3456) (fun i => match i with
    | 6 => tree330
    | 7 => tree331
    | 8 => tree332
    | 9 => tree333
    | _ => .leaf)

def tree661 : Book := .node ((0x118c9f232484ffffffffffffb78e6c3021dda0000000000005c4bdcb2de3a) + (0x13f1f8bc43a90000000000000e248600232bffffffffffffcad3d82e9b4c) * 2^2304 + (0x1e2ba040e330000000000000a8b2baa04889ffffffffffff0456e1aa41fc) * 2^2880 + (-0xb1d4acaf2bfffffffffffff107770e5e771000000000000b3c78680eccc) * 2^4032) (fun i => match i with
    | 7 => tree334
    | 8 => tree335
    | 9 => tree336
    | _ => .leaf)

def tree662 : Book := .node ((0xe85d494f2096fffffffffffd4ad0b2437260fffffffffffed8f7486edcc2) + (0x54ff72180b7000000000000272c29429851ffffffffffffdba40f12eab0) * 2^2304 + (-0x643c95c08d9ffffffffffff32beaae1621a000000000000be74088c3490) * 2^2880 + (-0x30b8eb5bedf9fffffffffffec500d96d256d00000000000098a571c420de) * 2^4608) (fun _ => .leaf)

def tree663 : Book := .node ((0x3ffc9b7de37cffffffffffffa763a9f18ff1fffffffffffe51a66a5c6872) + (-0x2ed8e358a9affffffffffffd3f99a6abd570000000000001476865d0de4) * 2^2304 + (-0xe20a59668e1ffffffffffff6516cc75d1bc000000000000662db76ed816) * 2^2880 + (-0x2eee66e6beedffffffffffff58c8684e3050ffffffffffffee13aafa76fb) * 2^5184) (fun _ => .leaf)

def tree664 : Book := .node ((0x264e4709ddd00000000000056e3463aa7b9fffffffffffebdad4c585b11) + (-0x20339bbd94bffffffffffffe4536b2b37d000000000000005a6e7396b2a) * 2^2304 + (-0x61a41d64cdffffffffffffc14b3a790be00000000000000f3db983466c) * 2^2880 + (-0x5dc42ec0000000000000eee8bc3f7f9ffffffffffffa46dbd5de638) * 2^5760) (fun _ => .leaf)

def tree665 : Book := .node ((0x4eff97a0000000000003ff73c45848bffffffffffff4d9ac9156520) + (0x1f479000000000000039ede9fe8f400000000000013e6b3089cca) * 2^2304 + (0x277a4b20000000000000ee3a74eb4240000000000001ff8c6a6d32a) * 2^2880 + (-0x154b900000000000002a6277347c29ffffffffffffa4d34bdbd4e0) * 2^6336) (fun _ => .leaf)

def tree666 : Book := .node ((0x19947aff000000000000030646a4fa55ffffffffffffb88d78adcd09) + (-0x18b3d0c00000000000002a07eb18440ffffffffffffe2455166825f) * 2^2304 + (-0x7ebcfdc0000000000000065c286043bffffffffffffc48aa286dc18) * 2^2880 + (-0xfdde3c6000000000000000004f10a8bffffffffffffe2454ff26f32) * 2^6912) (fun _ => .leaf)

def tree667 : Book := .node ((0x7fdb15ffffffffffffe47b5f7450f8) + (0xfec270000000000000dc250665658) * 2^2304 + (0x6068620000000000001b84a0e739c2) * 2^2880 + (-0x164068fffffffffffff23dafc19e73) * 2^7488) (fun _ => .leaf)

def tree668 : Book := .node ((0x2a43d1ffffffffffffffffffa1f09b) + (0x6c4515000000000000000000832b68) * 2^2304 + (0xa1b0e6000000000000000000f17998) * 2^2880 + (0x35863c0000000000000000007bf5f8) * 2^8064) (fun _ => .leaf)

def tree669 : Book := .node ((0xded3773930aefffffffffffc09d5d30f997f0000000000001cf4f08ba452) + (0x13f1f8bc43a90000000000000e1d46f83e65ffffffffffffcad3d82e9b4c) * 2^2304 + (0xf15d020719800000000000054595d502444ffffffffffff822b70d520fe) * 2^2880 + (0x37ea17acb1320000000000006d44fdc55b35ffffffffffff366c2c8f1da8) * 2^3456) (fun i => match i with
    | 6 => tree337
    | 7 => tree338
    | 8 => tree339
    | _ => .leaf)

def tree670 : Book := .node ((0xdcd45d7313ecfffffffffffd169517e9e8e3fffffffffffeda2767bf0ec2) + (0x54ff72180b700000000000027411a6e910cffffffffffffdba40f12eab0) * 2^2304 + (-0x321e4ae046cffffffffffff998ea9c2b95f0000000000005f3a04461a48) * 2^2880 + (-0x8982f7ffffffffffffaa852e571d90000000000000496453c5319b) * 2^3456 + (-0x13d794220ac6ffffffffffff41bbbf5309fb00000000000059c098bf9ebf) * 2^4032) (fun i => match i with
    | 7 => tree340
    | 8 => tree341
    | _ => .leaf)

def tree671 : Book := .node ((0x8d913a903cf7fffffffffffee733d7416339fffffffffffdc3b15f6f03cf) + (-0x2ed8e358a9affffffffffffd3f99a6abd57000000000000147a8550ec19) * 2^2304 + (-0x71052cb3470ffffffffffffb28b663ae8de0000000000003316dbb76c0b) * 2^2880 + (-0x25d605cffffffffffffdad8fcf4739100000000000010c8c86c579f) * 2^3456 + (-0x1c2473f1c7dfffffffffffff5e5cc013ab16000000000000168dbc1fde4f) * 2^4608) (fun _ => .leaf)

def tree672 : Book := .node ((0x186cb3e6502000000000000085faf09aed81fffffffffffd9e939f1a2bde) + (-0x20339bbd94bffffffffffffe4536b2b37d000000000000005a6e7396b2a) * 2^2304 + (-0x30d20eb266ffffffffffffe0a59d3c85f0000000000000079edcc1a336) * 2^2880 + (0xcb9d0e0000000000001058bdff0521fffffffffffffdb84ce938d3) * 2^3456 + (-0x1638a71936cfffffffffffffaf98ea6e98f5ffffffffffffd5b2d1fa54cb) * 2^5184) (fun _ => .leaf)

def tree673 : Book := .node ((0x362355f0000000000009369807751ebfffffffffffe941e98d70ddf) + (0x1f479000000000000039ede9fe8f400000000000013e6b3089cca) * 2^2304 + (0x13bd2590000000000000771d3a75a120000000000000ffc63536995) * 2^2880 + (0xad75a0000000000000040ac5ab1fb7000000000000023ff6902800) * 2^3456 + (-0x3aa2400000000000001461da8a1112ffffffffffffb309a1094937) * 2^5760) (fun _ => .leaf)

def tree674 : Book := .node ((0x19ea3546000000000000162ed9fcb08cffffffffffff8e6f23e17275) + (-0x18b3d0c00000000000002a07eb18440ffffffffffffe2455166825f) * 2^2304 + (-0x3f5e7ee0000000000000032e143021dffffffffffffe24551436e0c) * 2^2880 + (0x5a932d0000000000000000012857a0ffffffffffffff6034adddfa) * 2^3456 + (-0xd017c0fffffffffffffffffff06f57ffffffffffffe2454fca299d) * 2^6336) (fun _ => .leaf)

def tree675 : Book := .node ((0x2d416bffffffffffffe47b5f3b3dd0) + (0xfec270000000000000dc250665658) * 2^2304 + (0x3034310000000000000dc250739ce1) * 2^2880 + (0x5fe2270000000000000000003d62a5) * 2^3456 + (0x1b9b950000000000000dc2507d08c7) * 2^6912) (fun _ => .leaf)

def tree676 : Book := .node ((0x657cd5ffffffffffffffffffc1bf50) + (0x6c4515000000000000000000832b68) * 2^2304 + (0x50d87300000000000000000078bccc) * 2^2880 + (-0x206577000000000000000000098c61) * 2^3456 + (0x309a8b000000000000000000697a6d) * 2^7488) (fun _ => .leaf)

def tree677 : Book := .node ((0x1332652000000000000000000a7b9f9) + (0x57383fffffffffffffffffff2b541) * 2^2304 + (-0x153a6c00000000000000000031e175) * 2^2880 + (-0x20319b00000000000000000013837e) * 2^3456 + (-0x32a9d90000000000000000001bd303) * 2^8064) (fun _ => .leaf)

def tree678 : Book := .node ((0x706539a5e170fffffffffffee4e1c165e021fffffffffffdd9b10420b52d) + (-0x2ed8e358a9affffffffffffd3f99a6abd57000000000000147a8550ec19) * 2^2304 + (-0x71052cb3470ffffffffffffb28b663ae8de0000000000003316dbb76c0b) * 2^2880 + (-0x420565c574c5fffffffffffebcb9807e19a800000000000052b0e7dd5a02) * 2^4032) (fun i => match i with
    | 7 => tree342
    | _ => .leaf)

def tree679 : Book := .node ((0x43e57843d1ecffffffffffffc4f90a8c7810fffffffffffdd3789e111b76) + (-0x20339bbd94bffffffffffffe4536b2b37d000000000000005a6e7396b2a) * 2^2304 + (-0x30d20eb266ffffffffffffe0a59d3c85f0000000000000079edcc1a336) * 2^2880 + (-0x5c50622bf43ffffffffffffde5325497326ffffffffffffd8645c146cea) * 2^4032 + (0x121d610000000000002af0077acb74000000000000218ce9eb3b61) * 2^4608) (fun _ => .leaf)

def tree680 : Book := .node ((0x9c39008000000000000476f164a23a2fffffffffffebf39a5171f2b) + (0x1f479000000000000039ede9fe8f400000000000013e6b3089cca) * 2^2304 + (0x13bd2590000000000000771d3a75a120000000000000ffc63536995) * 2^2880 + (-0x20b4132000000000000010587c9acfcffffffffffffd3ac9abf5ee8) * 2^4032 + (-0x21ba216fffffffffffff3aa189ed0a7ffffffffffffcd5f3e0878c6) * 2^5184) (fun _ => .leaf)

def tree681 : Book := .node ((0x812d46100000000000002d36c3f63acffffffffffffa6cff432f4c5) + (-0x18b3d0c00000000000002a07eb18440ffffffffffffe2455166825f) * 2^2304 + (-0x3f5e7ee0000000000000032e143021dffffffffffffe24551436e0c) * 2^2880 + (-0x1f77e0100000000000000000c295f4fffffffffffffe2455181c594) * 2^4032 + (-0x5e9eb1ffffffffffffffffffdbbf53ffffffffffffe2454fd4887e) * 2^5760) (fun _ => .leaf)

def tree682 : Book := .node ((0x14556b6ffffffffffffe47b5f6e273a) + (0xfec270000000000000dc250665658) * 2^2304 + (0x3034310000000000000dc250739ce1) * 2^2880 + (-0x320b04fffffffffffff23dafa25b70) * 2^4032 + (-0xabcf6dfffffffffffff23dafb258be) * 2^6336) (fun _ => .leaf)

def tree683 : Book := .node ((0x4e14abffffffffffffffffffecd151) + (0x6c4515000000000000000000832b68) * 2^2304 + (0x50d87300000000000000000078bccc) * 2^2880 + (0x58e20c000000000000000000609f12) * 2^4032 + (0x4c27220000000000000000005becec) * 2^6912) (fun _ => .leaf)

def tree684 : Book := .node ((0x292f9d5000000000000000001029e0a) + (0x57383fffffffffffffffffff2b541) * 2^2304 + (-0x153a6c00000000000000000031e175) * 2^2880 + (0x3f5a9a000000000000000000086b08) * 2^4032 + (-0x20401d0000000000000000000a500d) * 2^7488) (fun _ => .leaf)

def tree685 : Book := .node ((0xe9c836) + (-0x17b9b) * 2^2304 + (-0x56ca3f) * 2^2880 + (-0x557f1) * 2^4032 + (-0x16ce80) * 2^8064) (fun _ => .leaf)

def tree686 : Book := .node ((0x7dc65d5fffffffffffffe765912a267fffffffffffef275497c8fd3) + (0x1f479000000000000039ede9fe8f400000000000013e6b3089cca) * 2^2304 + (0x13bd2590000000000000771d3a75a120000000000000ffc63536995) * 2^2880 + (0x4e4f20000000000000073dbd6a1966000000000000678309ac6876) * 2^4608) (fun _ => .leaf)

def tree687 : Book := .node ((0x6edd4b700000000000002d36066c057ffffffffffffa6cff295451c) + (-0x18b3d0c00000000000002a07eb18440ffffffffffffe2455166825f) * 2^2304 + (-0x3f5e7ee0000000000000032e143021dffffffffffffe24551436e0c) * 2^2880 + (-0x13f29830000000000000000004123a2ffffffffffffe2454fdfd3b7) * 2^4608 + (0xe12d880000000000000000005bf1ef0000000000001dbab02b6d03) * 2^5184) (fun _ => .leaf)

def tree688 : Book := .node ((0xd66e2cffffffffffffe47b5f6dbaa3) + (0xfec270000000000000dc250665658) * 2^2304 + (0x3034310000000000000dc250739ce1) * 2^2880 + (-0x21fec9fffffffffffff23dafa2b478) * 2^4608 + (0xbfb8c0000000000000dc250605961) * 2^5760) (fun _ => .leaf)

def tree689 : Book := .node ((0x1d81e160000000000000000004a186e) + (0x6c4515000000000000000000832b68) * 2^2304 + (0x50d87300000000000000000078bccc) * 2^2880 + (0x2deb630000000000000000006e244f) * 2^4608 + (0x3889540000000000000000003a6d3c) * 2^6336) (fun _ => .leaf)

def tree690 : Book := .node ((0x9908325ffffffffffffe47b5fb31bcb) + (0xfec270000000000000dc250665658) * 2^2304 + (0x3034310000000000000dc250739ce1) * 2^2880 + (-0xab0867ffffffffffffe47b5f57ea3e) * 2^5184) (fun _ => .leaf)

def tree691 : Book := .node ((0x50c3e5400000000000000000120e742) + (0x6c4515000000000000000000832b68) * 2^2304 + (0x50d87300000000000000000078bccc) * 2^2880 + (-0x26b96affffffffffffffffffcdc840) * 2^5184 + (0x4124fb00000000000000000030d047) * 2^5760) (fun _ => .leaf)

def tree692 : Book := .node ((0xcab29c7d1d81fffffffffffd8eaa38635a2dfffffffffffe65e0fc32f40c) + (0x54ff72180b70000000000002722dc65209bffffffffffffdba40f12eab0) * 2^2304 + (-0x19c88e7fffffffffffeff617d694526000000000000dc2cfb4f94d1) * 2^3456) (fun i => match i with
    | 6 => tree343
    | 7 => tree344
    | _ => .leaf)

def tree693 : Book := .node ((0x9ad897757d2cfffffffffffeaf32db9ad557fffffffffffdbc174382b65e) + (-0x2ed8e358a9affffffffffffd3f99a6abd57000000000000147a8550ec19) * 2^2304 + (-0x4bac0b9ffffffffffffb5b1f9e8e722000000000000219190d8af3e) * 2^3456 + (-0x2102b2e2ba62ffffffffffff5e5cc03f0cd4000000000000295873eead01) * 2^4032) (fun i => match i with
    | 7 => tree345
    | _ => .leaf)

def tree694 : Book := .node ((0x44e67d2afb89ffffffffffffe2fa21f5531afffffffffffd9eee62fadb2a) + (-0x20339bbd94bffffffffffffe4536b2b37d000000000000005a6e7396b2a) * 2^2304 + (0x1973a1c00000000000020b17bfe0a43fffffffffffffb59a85a5932) * 2^3456 + (0x121d610000000000002af0077acb74000000000000218ce9eb3b61) * 2^4608) (fun _ => .leaf)

def tree695 : Book := .node ((0x7b757bb0000000000008e11f85c313dfffffffffffe4dbaf3e42d7a) + (0x1f479000000000000039ede9fe8f400000000000013e6b3089cca) * 2^2304 + (0x15aeb4000000000000008158b563f6e000000000000047fed205000) * 2^3456 + (-0x21ba216fffffffffffff3aa189ed0a7ffffffffffffcd5f3e0878c6) * 2^5184) (fun _ => .leaf)

def tree696 : Book := .node ((0x11f810f8000000000000349ad9cb327bffffffffffff6b053a207707) + (-0x18b3d0c00000000000002a07eb18440ffffffffffffe2455166825f) * 2^2304 + (0xb5265a00000000000000000250af41fffffffffffffec0695bbbf4) * 2^3456 + (-0x5e9eb1ffffffffffffffffffdbbf53ffffffffffffe2454fd4887e) * 2^5760) (fun _ => .leaf)

def tree697 : Book := .node ((0xfe6b87fffffffffffff23daf8a1c3b) + (0xfec270000000000000dc250665658) * 2^2304 + (0xbfc44e0000000000000000007ac54a) * 2^3456 + (-0xabcf6dfffffffffffff23dafb258be) * 2^6336) (fun _ => .leaf)

def tree698 : Book := .node ((0x22be0e40000000000000000017f843e) + (0x6c4515000000000000000000832b68) * 2^2304 + (-0x40caee0000000000000000001318c2) * 2^3456 + (0x4c27220000000000000000005becec) * 2^6912) (fun _ => .leaf)

def tree699 : Book := .node ((0x11ffee3c000000000000000004503e55) + (0x57383fffffffffffffffffff2b541) * 2^2304 + (-0x4063360000000000000000002706fc) * 2^3456 + (-0x20401d0000000000000000000a500d) * 2^7488) (fun _ => .leaf)

def tree700 : Book := .node ((0x42eb55f5e054ffffffffffffc2a694c9078afffffffffffdad97e04a6d07) + (-0x20339bbd94bffffffffffffe4536b2b37d000000000000005a6e7396b2a) * 2^2304 + (0xcb9d0e0000000000001058bdff0521fffffffffffffdb84ce938d3) * 2^3456 + (-0xb8a0c457e87ffffffffffffbca64a92e64dffffffffffffb0c8b828d9d4) * 2^4032) (fun _ => .leaf)

def tree701 : Book := .node ((0x838f7bb00000000000058d16413efc8fffffffffffe52438df25698) + (0x1f479000000000000039ede9fe8f400000000000013e6b3089cca) * 2^2304 + (0xad75a0000000000000040ac5ab1fb7000000000000023ff6902800) * 2^3456 + (-0x20b4132000000000000010587c9acfcffffffffffffd3ac9abf5ee8) * 2^4032 + (0x272790000000000000039edeb50cb300000000000033c184d6343b) * 2^4608) (fun _ => .leaf)

def tree702 : Book := .node ((0x9b82b7100000000000044ec3ea2a18ffffffffffffee8eaa303b232) + (-0x18b3d0c00000000000002a07eb18440ffffffffffffe2455166825f) * 2^2304 + (0x5a932d0000000000000000012857a0ffffffffffffff6034adddfa) * 2^3456 + (-0x1f77e0100000000000000000c295f4fffffffffffffe2455181c594) * 2^4032 + (0xe12d880000000000000000005bf1ef0000000000001dbab02b6d03) * 2^5184) (fun _ => .leaf)

def tree703 : Book := .node ((0xaa81b9ffffffffffffe47b5f555dab) + (0xfec270000000000000dc250665658) * 2^2304 + (0x5fe2270000000000000000003d62a5) * 2^3456 + (-0x320b04fffffffffffff23dafa25b70) * 2^4032 + (0xbfb8c0000000000000dc250605961) * 2^5760) (fun _ => .leaf)

def tree704 : Book := .node ((0x17b71ee00000000000000000092b16a) + (0x6c4515000000000000000000832b68) * 2^2304 + (-0x206577000000000000000000098c61) * 2^3456 + (0x58e20c000000000000000000609f12) * 2^4032 + (0x3889540000000000000000003a6d3c) * 2^6336) (fun _ => .leaf)

def tree705 : Book := .node ((0x26997cf000000000000000000e79361) + (0x57383fffffffffffffffffff2b541) * 2^2304 + (-0x20319b00000000000000000013837e) * 2^3456 + (0x3f5a9a000000000000000000086b08) * 2^4032 + (-0xdc864100000000000000000065971a) * 2^6912) (fun _ => .leaf)

def tree706 : Book := .node ((0xecce9e) + (-0x17b9b) * 2^2304 + (-0x35185f) * 2^3456 + (-0x557f1) * 2^4032 + (0x3ff21) * 2^7488) (fun _ => .leaf)

def tree707 : Book := .node ((0x6e9e21400000000000024823fe7be2effffffffffff28038cf43848) + (-0x18b3d0c00000000000002a07eb18440ffffffffffffe2455166825f) * 2^2304 + (0x5a932d0000000000000000012857a0ffffffffffffff6034adddfa) * 2^3456 + (-0x27e5306000000000000000000824745ffffffffffffc48a9fbfa76e) * 2^4608) (fun _ => .leaf)

def tree708 : Book := .node ((0xee29e0ffffffffffffe47b5f638b88) + (0xfec270000000000000dc250665658) * 2^2304 + (0x5fe2270000000000000000003d62a5) * 2^3456 + (-0x21fec9fffffffffffff23dafa2b478) * 2^4608 + (-0x558433fffffffffffff23dafabf51f) * 2^5184) (fun _ => .leaf)

def tree709 : Book := .node ((0x1583cd500000000000000000041cf96) + (0x6c4515000000000000000000832b68) * 2^2304 + (-0x206577000000000000000000098c61) * 2^3456 + (0x2deb630000000000000000006e244f) * 2^4608 + (0x4124fb00000000000000000030d047) * 2^5760) (fun _ => .leaf)

def tree710 : Book := .node ((0x3584ae700000000000000000125d288) + (0x57383fffffffffffffffffff2b541) * 2^2304 + (-0x20319b00000000000000000013837e) * 2^3456 + (0x731dae0000000000000000003eefbe) * 2^4608 + (-0x15ce6750000000000000000008ede01) * 2^6336) (fun _ => .leaf)

def tree711 : Book := .node ((0x30ac29b000000000000000000b33ee0) + (0x6c4515000000000000000000832b68) * 2^2304 + (-0x206577000000000000000000098c61) * 2^3456 + (-0x4d72d5ffffffffffffffffff9b9080) * 2^5184) (fun _ => .leaf)

def tree712 : Book := .node ((0x31d5aa7000000000000000001593804) + (0x57383fffffffffffffffffff2b541) * 2^2304 + (-0x20319b00000000000000000013837e) * 2^3456 + (0x4f8a800000000000000000007c3dd) * 2^5184 + (-0x14ec7e500000000000000000082dc79) * 2^5760) (fun _ => .leaf)

def tree713 : Book := .node ((0x918eb4300000000000010cb3b5f93c8ffffffffffff44fbb029c17c) + (0x1f479000000000000039ede9fe8f400000000000013e6b3089cca) * 2^2304 + (-0x621c3960000000000000310975d06f6ffffffffffff7b05d03e1cb8) * 2^4032) (fun _ => .leaf)

def tree714 : Book := .node ((0x11dc01f00000000000000d3d5ee996cdffffffffffffa6cff4b65839) + (-0x18b3d0c00000000000002a07eb18440ffffffffffffe2455166825f) * 2^2304 + (-0x3eefc0200000000000000001852be9fffffffffffffc48aa3038b28) * 2^4032 + (-0x13f29830000000000000000004123a2ffffffffffffe2454fdfd3b7) * 2^4608) (fun _ => .leaf)

def tree715 : Book := .node ((0x1f1ca49ffffffffffffe47b5f794140) + (0xfec270000000000000dc250665658) * 2^2304 + (-0x641609ffffffffffffe47b5f44b6e0) * 2^4032 + (-0x558433fffffffffffff23dafabf51f) * 2^5184) (fun _ => .leaf)

def tree716 : Book := .node ((0x477404f0000000000000da0d0dc865b) + (0x6c4515000000000000000000832b68) * 2^2304 + (0xb1c418000000000000000000c13e24) * 2^4032 + (0x4124fb00000000000000000030d047) * 2^5760) (fun _ => .leaf)

def tree717 : Book := .node ((0x38348e2000000000000000001994a9c) + (0x57383fffffffffffffffffff2b541) * 2^2304 + (0x7eb53400000000000000000010d610) * 2^4032 + (-0x15ce6750000000000000000008ede01) * 2^6336) (fun _ => .leaf)

def tree718 : Book := .node ((0x26f7421) + (-0x17b9b) * 2^2304 + (-0xaafe2) * 2^4032 + (-0xc7c1c4) * 2^6912) (fun _ => .leaf)

def tree719 : Book := .node ((0x1884970ffffffffffffe47b5f8222fc) + (0xfec270000000000000dc250665658) * 2^2304 + (-0x320b04fffffffffffff23dafa25b70) * 2^4032 + (-0x43fd93ffffffffffffe47b5f4568f0) * 2^4608) (fun _ => .leaf)

def tree720 : Book := .node ((0x36db07f00000000000008de96885f1f) + (0x6c4515000000000000000000832b68) * 2^2304 + (0x58e20c000000000000000000609f12) * 2^4032 + (0x2deb630000000000000000006e244f) * 2^4608 + (-0x26b96affffffffffffffffffcdc840) * 2^5184) (fun _ => .leaf)

def tree721 : Book := .node ((0x529b4ef000000000000000002a524b6) + (0x57383fffffffffffffffffff2b541) * 2^2304 + (0x3f5a9a000000000000000000086b08) * 2^4032 + (0x731dae0000000000000000003eefbe) * 2^4608 + (-0x14ec7e500000000000000000082dc79) * 2^5760) (fun _ => .leaf)

def tree722 : Book := .node ((0x5402b8) + (-0x17b9b) * 2^2304 + (-0x557f1) * 2^4032 + (0x2b4281) * 2^4608 + (-0xd5466) * 2^6336) (fun _ => .leaf)

def tree723 : Book := .node ((0x5ca3641000000000000000002cd5be9) + (0x57383fffffffffffffffffff2b541) * 2^2304 + (0x3f5a9a000000000000000000086b08) * 2^4032 + (0x9f1500000000000000000000f87ba) * 2^5184) (fun _ => .leaf)

def tree724 : Book := .node ((0x9fd6b1) + (-0x17b9b) * 2^2304 + (-0x557f1) * 2^4032 + (0x496947) * 2^5184 + (-0x19beb5) * 2^5760) (fun _ => .leaf)

def tree725 : Book := .node ((0xde9ce0500000000000000000311cd34) + (0x6c4515000000000000000000832b68) * 2^2304 + (0x89c2290000000000000000014a6ced) * 2^4608) (fun _ => .leaf)

def tree726 : Book := .node ((0xa427992b2154fffffffffffac8d2d8033ae600000000000242919d3f08b2) + (0x8bc8a503ab24000000000000d0dc6c83c4a7fffffffffffdb15040e8de80) * 2^2880) (fun i => match i with
    | 5 => tree346
    | 6 => tree347
    | 7 => tree348
    | 8 => tree349
    | _ => .leaf)

def tree727 : Book := .node ((0xd4ccbdbdd009fffffffffffc12ea1155f125ffffffffffffdfbd6f1ca8be) + (0x2d41706154c8000000000000fd0c17f06ccefffffffffffe8682527f62fa) * 2^2880 + (0x1bf50bd6589900000000000036a27ee2ad9affffffffffff9b3616478ed4) * 2^3456) (fun i => match i with
    | 6 => tree350
    | 7 => tree351
    | 8 => tree352
    | _ => .leaf)

def tree728 : Book := .node ((0xf760b645ff9dfffffffffffd347733ad45a9fffffffffffe9c6b1c52e5f6) + (-0x965ae0a0d46fffffffffffecc1e005213270000000000011dae0cd24ed8) * 2^2880 + (-0x13d794220ac6ffffffffffff41bbbf5309fb00000000000059c098bf9ebf) * 2^4032) (fun i => match i with
    | 7 => tree353
    | 8 => tree354
    | _ => .leaf)

def tree729 : Book := .node ((0x7e0104b53ec9ffffffffffff18f34613c8d0fffffffffffdad499754fd00) + (-0x1530f8619d52ffffffffffff17a232b0ba9a000000000000994493264421) * 2^2880 + (-0x1c2473f1c7dfffffffffffff5e5cc013ab16000000000000168dbc1fde4f) * 2^4608) (fun _ => .leaf)

def tree730 : Book := .node ((0x16cb235abce70000000000000c057508f992fffffffffffe5ae3f99b0593) + (-0x92762c1734ffffffffffffa1f0d7b591d000000000000016dc9644e9a2) * 2^2880 + (-0x1638a71936cfffffffffffffaf98ea6e98f5ffffffffffffd5b2d1fa54cb) * 2^5184) (fun _ => .leaf)

def tree731 : Book := .node ((0x8fdbf2500000000000036001a01cf5ffffffffffffef5c204f239c9) + (0x3b3770b00000000000016557af60e360000000000002ff529fa3cbf) * 2^2880 + (-0x3aa2400000000000001461da8a1112ffffffffffffb309a1094937) * 2^5760) (fun _ => .leaf)

def tree732 : Book := .node ((0xdecdcb00000000000000098a4b13cdeffffffffffffa6cff4084e51) + (-0xbe1b7ca0000000000000098a3c90659ffffffffffffa6cff3ca4a24) * 2^2880 + (-0xd017c0fffffffffffffffffff06f57ffffffffffffe2454fca299d) * 2^6336) (fun _ => .leaf)

def tree733 : Book := .node ((0x1a0ed2cffffffffffffe47b5f7c9ae6) + (0x909c930000000000002946f15ad6a3) * 2^2880 + (0x1b9b950000000000000dc2507d08c7) * 2^6912) (fun _ => .leaf)

def tree734 : Book := .node ((0x13f1963000000000000000000082e9e) + (0xf289590000000000000000016a3664) * 2^2880 + (0x309a8b000000000000000000697a6d) * 2^7488) (fun _ => .leaf)

def tree735 : Book := .node ((0xb7d1ade49712fffffffffffdb88a515cf440fffffffffffe318c1ceda94c) + (-0x643c95c08d9ffffffffffff32beaae1621a000000000000be74088c3490) * 2^2880 + (-0x11305efffffffffffff54eba8f0d8c400000000000092c8a78a6336) * 2^3456) (fun i => match i with
    | 6 => tree355
    | 7 => tree356
    | _ => .leaf)

def tree736 : Book := .node ((0x7ef6acf3a68dffffffffffff139485e24cd2fffffffffffd7e0bd2f6e398) + (-0xe20a59668e1ffffffffffff6516cc75d1bc000000000000662db76ed816) * 2^2880 + (-0x25d605cffffffffffffdad8fcf4739100000000000010dd4fbf87b1) * 2^3456 + (-0x2102b2e2ba62ffffffffffff5e5cc03f0cd4000000000000296dacee0fe6) * 2^4032) (fun i => match i with
    | 7 => tree357
    | _ => .leaf)

def tree737 : Book := .node ((0x3b19f210429200000000000003571966adecfffffffffffd74666cbd6f19) + (-0x61a41d64cdffffffffffffc14b3a790be00000000000000f3db983466c) * 2^2880 + (0xcb9d0e0000000000001058bdff0521fffffffffffffdb84ce938d3) * 2^3456 + (0x121d610000000000002af0077acb74000000000000218ce9eb3b61) * 2^4608) (fun _ => .leaf)

def tree738 : Book := .node ((0x724c03ad1bf0000000000008c0d21bb1a6afffffffffffe230363d99307) + (0x277a4b20000000000000ee3a74eb4240000000000001ff8c6a6d32a) * 2^2880 + (0xad75a0000000000000040ac5ab1fb7000000000000023ff6902800) * 2^3456 + (-0x21ba216fffffffffffff3aa189ed0a7ffffffffffffcd5f3e0878c6) * 2^5184) (fun _ => .leaf)

def tree739 : Book := .node ((0xcab70160000000000006ef5ed450bfefffffffffffee3c52fbae4c8) + (-0x7ebcfdc0000000000000065c286043bffffffffffffc48aa286dc18) * 2^2880 + (0x5a932d0000000000000000012857a0ffffffffffffff6034adddfa) * 2^3456 + (-0x5e9eb1ffffffffffffffffffdbbf53ffffffffffffe2454fd4887e) * 2^5760) (fun _ => .leaf)

def tree740 : Book := .node ((0xf57ea2ffffffffffffe47b5f502c20) + (0x6068620000000000001b84a0e739c2) * 2^2880 + (0x5fe2270000000000000000003d62a5) * 2^3456 + (-0xabcf6dfffffffffffff23dafb258be) * 2^6336) (fun _ => .leaf)

def tree741 : Book := .node ((0x1109af80000000000000000001d7c90) + (0xa1b0e6000000000000000000f17998) * 2^2880 + (-0x206577000000000000000000098c61) * 2^3456 + (0x4c27220000000000000000005becec) * 2^6912) (fun _ => .leaf)

def tree742 : Book := .node ((0x3b20df90000000000000000020221a0) + (-0x2a74d800000000000000000063c2ea) * 2^2880 + (-0x20319b00000000000000000013837e) * 2^3456 + (-0x20401d0000000000000000000a500d) * 2^7488) (fun _ => .leaf)

def tree743 : Book := .node ((0x5b0acb4da115ffffffffffffc14b3c68b7befffffffffffd8c494bc1b8dd) + (-0x61a41d64cdffffffffffffc14b3a790be00000000000000f3db983466c) * 2^2880 + (-0xb8a0c457e87ffffffffffffbca64a92e64dffffffffffffb0c8b828d9d4) * 2^4032) (fun _ => .leaf)

def tree744 : Book := .node ((0x35e06410e030000000000000010589673b91fffffffffffe549660c22caf) + (0x277a4b20000000000000ee3a74eb4240000000000001ff8c6a6d32a) * 2^2880 + (-0x20b4132000000000000010587c9acfcffffffffffffd3ac9abf5ee8) * 2^4032 + (0x272790000000000000039edeb50cb300000000000033c184d6343b) * 2^4608) (fun _ => .leaf)

def tree745 : Book := .node ((0xa0d83210000000000000065cedf722cffffffffffffa6cff416fe1e) + (-0x7ebcfdc0000000000000065c286043bffffffffffffc48aa286dc18) * 2^2880 + (-0x1f77e0100000000000000000c295f4fffffffffffffe2455181c594) * 2^4032 + (0xe12d880000000000000000005bf1ef0000000000001dbab02b6d03) * 2^5184) (fun _ => .leaf)

def tree746 : Book := .node ((0x109d704ffffffffffffe47b5f6c969b) + (0x6068620000000000001b84a0e739c2) * 2^2880 + (-0x320b04fffffffffffff23dafa25b70) * 2^4032 + (0xbfb8c0000000000000dc250605961) * 2^5760) (fun _ => .leaf)

def tree747 : Book := .node ((0x6b1221e000000000000000006c52772) + (0xa1b0e6000000000000000000f17998) * 2^2880 + (0x58e20c000000000000000000609f12) * 2^4032 + (0x3889540000000000000000003a6d3c) * 2^6336) (fun _ => .leaf)

def tree748 : Book := .node ((0x1847e4bc00000000000002f2ee1417b8) + (-0x2a74d800000000000000000063c2ea) * 2^2880 + (0x3f5a9a000000000000000000086b08) * 2^4032 + (-0xdc864100000000000000000065971a) * 2^6912) (fun _ => .leaf)

def tree749 : Book := .node ((0xa6c7a58) + (-0xad947e) * 2^2880 + (-0x557f1) * 2^4032 + (0x3ff21) * 2^7488) (fun _ => .leaf)

def tree750 : Book := .node ((0xb5a7a490000000000000065c4f06a46ffffffffffffa6cff293b7b7) + (-0x7ebcfdc0000000000000065c286043bffffffffffffc48aa286dc18) * 2^2880 + (-0x27e5306000000000000000000824745ffffffffffffc48a9fbfa76e) * 2^4608) (fun _ => .leaf)

def tree751 : Book := .node ((0x1b9af0dffffffffffffe47b5f819669) + (0x6068620000000000001b84a0e739c2) * 2^2880 + (-0x21fec9fffffffffffff23dafa2b478) * 2^4608 + (-0x558433fffffffffffff23dafabf51f) * 2^5184) (fun _ => .leaf)

def tree752 : Book := .node ((0x307f60e00000000000000000074c954) + (0xa1b0e6000000000000000000f17998) * 2^2880 + (0x2deb630000000000000000006e244f) * 2^4608 + (0x4124fb00000000000000000030d047) * 2^5760) (fun _ => .leaf)

def tree753 : Book := .node ((0x11a9dbd200000000000000000189a9f2) + (0xa1b0e6000000000000000000f17998) * 2^2880 + (-0x4d72d5ffffffffffffffffff9b9080) * 2^5184) (fun _ => .leaf)

def tree754 : Book := .node ((0x746843eae28bffffffffffff44a515f4d205fffffffffffd63e499d26c68) + (-0x71052cb3470ffffffffffffb28b663ae8de0000000000003316dbb76c0b) * 2^2880 + (-0x7182116ffffffffffff908af6dd5ab3000000000000325a594506dd) * 2^3456) (fun i => match i with
    | 6 => tree358
    | 7 => tree359
    | _ => .leaf)

def tree755 : Book := .node ((0x10fe7ef41e9100000000000054df43e13d43fffffffffffd61b26324e286) + (-0x30d20eb266ffffffffffffe0a59d3c85f0000000000000079edcc1a336) * 2^2880 + (0x1973a1c00000000000020b17bfe0a43fffffffffffffb7099d271a6) * 2^3456 + (-0x5c50622bf43ffffffffffffde5325497326ffffffffffffd8645c146cea) * 2^4032) (fun _ => .leaf)

def tree756 : Book := .node ((0x1e54ee1632680000000000002c7eb3a7493bfffffffffffe1c4ea2ff1213) + (0x13bd2590000000000000771d3a75a120000000000000ffc63536995) * 2^2880 + (0x15aeb4000000000000008158b563f6e000000000000047fed205000) * 2^3456 + (0x272790000000000000039edeb50cb300000000000033c184d6343b) * 2^4608) (fun _ => .leaf)

def tree757 : Book := .node ((0x99e075500000000000072882a6fa653fffffffffffec7718009af25) + (-0x3f5e7ee0000000000000032e143021dffffffffffffe24551436e0c) * 2^2880 + (0xb5265a00000000000000000250af41fffffffffffffec0695bbbf4) * 2^3456 + (0xe12d880000000000000000005bf1ef0000000000001dbab02b6d03) * 2^5184) (fun _ => .leaf)

def tree758 : Book := .node ((0xe5c780fffffffffffff23daf7846c8) + (0x3034310000000000000dc250739ce1) * 2^2880 + (0xbfc44e0000000000000000007ac54a) * 2^3456 + (0xbfb8c0000000000000dc250605961) * 2^5760) (fun _ => .leaf)

def tree759 : Book := .node ((0x2ebeaa30000000000000000022c68bc) + (0x50d87300000000000000000078bccc) * 2^2880 + (-0x40caee0000000000000000001318c2) * 2^3456 + (0x3889540000000000000000003a6d3c) * 2^6336) (fun _ => .leaf)

def tree760 : Book := .node ((0x9a8d4f00000000000000000064a0d48) + (-0x153a6c00000000000000000031e175) * 2^2880 + (-0x4063360000000000000000002706fc) * 2^3456 + (-0xdc864100000000000000000065971a) * 2^6912) (fun _ => .leaf)

def tree761 : Book := .node ((0x11cdeebc5c300000000000001cee58d6ee07fffffffffffe2cc802e00ce8) + (0x13bd2590000000000000771d3a75a120000000000000ffc63536995) * 2^2880 + (0xad75a0000000000000040ac5ab1fb7000000000000023ff6902800) * 2^3456 + (-0x4168264000000000000020b0f9359f9ffffffffffffa759357ebdd0) * 2^4032) (fun _ => .leaf)

def tree762 : Book := .node ((0x158bfcd2caa00000000000000033198769b8fffffffffffefc4e8761d05e) + (-0x3f5e7ee0000000000000032e143021dffffffffffffe24551436e0c) * 2^2880 + (0x5a932d0000000000000000012857a0ffffffffffffff6034adddfa) * 2^3456 + (-0x1f77e0100000000000000000c295f4fffffffffffffe2455181c594) * 2^4032 + (-0x13f29830000000000000000004123a2ffffffffffffe2454fdfd3b7) * 2^4608) (fun _ => .leaf)

def tree763 : Book := .node ((0x155b45fffffffffffffe47b5f5f37d3) + (0x3034310000000000000dc250739ce1) * 2^2880 + (0x5fe2270000000000000000003d62a5) * 2^3456 + (-0x320b04fffffffffffff23dafa25b70) * 2^4032 + (-0x558433fffffffffffff23dafabf51f) * 2^5184) (fun _ => .leaf)

def tree764 : Book := .node ((0x4af674500000000000000000462e651) + (0x50d87300000000000000000078bccc) * 2^2880 + (-0x206577000000000000000000098c61) * 2^3456 + (0x58e20c000000000000000000609f12) * 2^4032 + (0x4124fb00000000000000000030d047) * 2^5760) (fun _ => .leaf)

def tree765 : Book := .node ((0x2be8ebd000000000000000001c409a9) + (-0x153a6c00000000000000000031e175) * 2^2880 + (-0x20319b00000000000000000013837e) * 2^3456 + (0x3f5a9a000000000000000000086b08) * 2^4032 + (-0x15ce6750000000000000000008ede01) * 2^6336) (fun _ => .leaf)

def tree766 : Book := .node ((0x477902f) + (-0x56ca3f) * 2^2880 + (-0x35185f) * 2^3456 + (-0x557f1) * 2^4032 + (-0xc7c1c4) * 2^6912) (fun _ => .leaf)

def tree767 : Book := .node ((0x8c403dcffffffffffffe47b5f8a9557) + (0x3034310000000000000dc250739ce1) * 2^2880 + (0x5fe2270000000000000000003d62a5) * 2^3456 + (-0x43fd93ffffffffffffe47b5f4568f0) * 2^4608) (fun _ => .leaf)

def tree768 : Book := .node ((0x36d6f7b000000000000000000b0dc07) + (0x50d87300000000000000000078bccc) * 2^2880 + (-0x206577000000000000000000098c61) * 2^3456 + (0x2deb630000000000000000006e244f) * 2^4608 + (-0x26b96affffffffffffffffffcdc840) * 2^5184) (fun _ => .leaf)

def tree769 : Book := .node ((0x2f71a6700000000000000000146c35b) + (-0x153a6c00000000000000000031e175) * 2^2880 + (-0x20319b00000000000000000013837e) * 2^3456 + (0x731dae0000000000000000003eefbe) * 2^4608 + (-0x14ec7e500000000000000000082dc79) * 2^5760) (fun _ => .leaf)

def tree770 : Book := .node ((0x4506e61000000000000000001ace918) + (-0x153a6c00000000000000000031e175) * 2^2880 + (-0x20319b00000000000000000013837e) * 2^3456 + (0x9f1500000000000000000000f87ba) * 2^5184) (fun _ => .leaf)

def tree771 : Book := .node ((0x1b88f5cc00000000000000331614830fffffffffffffa6cff4c26c65) + (-0x3f5e7ee0000000000000032e143021dffffffffffffe24551436e0c) * 2^2880 + (-0x5e67a030000000000000000247c1defffffffffffffa6cff48550bc) * 2^4032) (fun _ => .leaf)

def tree772 : Book := .node ((0x3fcce43ffffffffffffe47b5f8c262e) + (0x3034310000000000000dc250739ce1) * 2^2880 + (-0x641609ffffffffffffe47b5f44b6e0) * 2^4032 + (-0x21fec9fffffffffffff23dafa2b478) * 2^4608) (fun _ => .leaf)

def tree773 : Book := .node ((0xa67646900000000000010d3ceabf1be) + (0x50d87300000000000000000078bccc) * 2^2880 + (0xb1c418000000000000000000c13e24) * 2^4032 + (-0x26b96affffffffffffffffffcdc840) * 2^5184) (fun _ => .leaf)

def tree774 : Book := .node ((0x63f111f000000000000000003837926) + (-0x153a6c00000000000000000031e175) * 2^2880 + (0x7eb53400000000000000000010d610) * 2^4032 + (-0x14ec7e500000000000000000082dc79) * 2^5760) (fun _ => .leaf)

def tree775 : Book := .node ((0x13ce3ae) + (-0x56ca3f) * 2^2880 + (-0xaafe2) * 2^4032 + (-0xd5466) * 2^6336) (fun _ => .leaf)

def tree776 : Book := .node ((0x3b6b89cb71100000000000000000129af3d) + (0x50d87300000000000000000078bccc) * 2^2880 + (0x58e20c000000000000000000609f12) * 2^4032 + (0x5bd6c6000000000000000000dc489e) * 2^4608) (fun _ => .leaf)

def tree777 : Book := .node ((0x1c048f300000000000000000130d674) + (-0x153a6c00000000000000000031e175) * 2^2880 + (0x3f5a9a000000000000000000086b08) * 2^4032 + (0x731dae0000000000000000003eefbe) * 2^4608 + (0x4f8a800000000000000000007c3dd) * 2^5184) (fun _ => .leaf)

def tree778 : Book := .node ((0x1031707) + (-0x56ca3f) * 2^2880 + (-0x557f1) * 2^4032 + (0x2b4281) * 2^4608 + (-0x19beb5) * 2^5760) (fun _ => .leaf)

def tree779 : Book := .node ((0x305b65a) + (-0x56ca3f) * 2^2880 + (-0x557f1) * 2^4032 + (0x92d28e) * 2^5184) (fun _ => .leaf)

def tree780 : Book := .node ((0x2073de77897a00000000000074dee04ccdacfffffffffffd371b7c1fc735) + (0x32e74380000000000004162f7fc1487fffffffffffff6e133a4e34c) * 2^3456) (fun _ => .leaf)

def tree781 : Book := .node ((0x1be7056b9fa70000000000005797a7ba94bffffffffffffdf4804535e7f9) + (0x20860e00000000000000c2051015f2500000000000006bfe3b07800) * 2^3456 + (-0x20b4132000000000000010587c9acfcffffffffffffd3aec1be0fe7) * 2^4032) (fun _ => .leaf)

def tree782 : Book := .node ((0x1f7b85b13efc00000000000031a934c5bf34fffffffffffeaa8c6c81285a) + (0x10fb9870000000000000000037906e2fffffffffffffe209e0999ee) * 2^3456 + (-0x13f29830000000000000000004123a2ffffffffffffe2454fdfd3b7) * 2^4608) (fun _ => .leaf)

def tree783 : Book := .node ((0x2332615ffffffffffffffffffaf553d) + (0x11fa675000000000000000000b827ef) * 2^3456 + (-0x558433fffffffffffff23dafabf51f) * 2^5184) (fun _ => .leaf)

def tree784 : Book := .node ((0x9bdd41b000000000000000013ae07f3) + (-0x6130650000000000000000001ca523) * 2^3456 + (0x4124fb00000000000000000030d047) * 2^5760) (fun _ => .leaf)

def tree785 : Book := .node ((0xa7817d5000000000000000004c491c8) + (-0x6094d10000000000000000003a8a7a) * 2^3456 + (-0x15ce6750000000000000000008ede01) * 2^6336) (fun _ => .leaf)

def tree786 : Book := .node ((0x197ec2f7bc4300000000000000001f9de75efffffffffffec728cbad2ac7) + (0xb5265a00000000000000000250af41fffffffffffffec0695bbbf4) * 2^3456 + (-0x3eefc0200000000000000001852be9fffffffffffffc48aa3038b28) * 2^4032) (fun _ => .leaf)

def tree787 : Book := .node ((0x1458c93fffffffffffff23daf7c91d1) + (0xbfc44e0000000000000000007ac54a) * 2^3456 + (-0x320b04fffffffffffff23dafa25b70) * 2^4032 + (-0x21fec9fffffffffffff23dafa2b478) * 2^4608) (fun _ => .leaf)

def tree788 : Book := .node ((0x252361a06000000000000000009daa461) + (-0x40caee0000000000000000001318c2) * 2^3456 + (0x58e20c000000000000000000609f12) * 2^4032 + (-0x26b96affffffffffffffffffcdc840) * 2^5184) (fun _ => .leaf)

def tree789 : Book := .node ((0x9152f80000000000000000004569341) + (-0x4063360000000000000000002706fc) * 2^3456 + (0x3f5a9a000000000000000000086b08) * 2^4032 + (-0x14ec7e500000000000000000082dc79) * 2^5760) (fun _ => .leaf)

def tree790 : Book := .node ((0x4224d67) + (-0x6a30be) * 2^3456 + (-0x557f1) * 2^4032 + (-0xd5466) * 2^6336) (fun _ => .leaf)

def tree791 : Book := .node ((0x76c0ce9000000000000000000adbe2e) + (-0x40caee0000000000000000001318c2) * 2^3456 + (0x5bd6c6000000000000000000dc489e) * 2^4608) (fun _ => .leaf)

def tree792 : Book := .node ((0xf92137e000000000000000003ad7055) + (-0x4063360000000000000000002706fc) * 2^3456 + (0x731dae0000000000000000003eefbe) * 2^4608 + (0x4f8a800000000000000000007c3dd) * 2^5184) (fun _ => .leaf)

def tree793 : Book := .node ((0x983e1b6ffffffffffffec52f6d88523) + (0x5fe2270000000000000000003d62a5) * 2^3456 + (-0x96210effffffffffffd6b90ee71250) * 2^4032) (fun _ => .leaf)

def tree794 : Book := .node ((0x47f25200000000000000000007d9089) + (-0x206577000000000000000000098c61) * 2^3456 + (0xb1c418000000000000000000c13e24) * 2^4032 + (0x2deb630000000000000000006e244f) * 2^4608) (fun _ => .leaf)

def tree795 : Book := .node ((0x50e528136c200000000000000000ab201fb) + (-0x20319b00000000000000000013837e) * 2^3456 + (0x7eb53400000000000000000010d610) * 2^4032 + (0x4f8a800000000000000000007c3dd) * 2^5184) (fun _ => .leaf)

def tree796 : Book := .node ((0x211da75) + (-0x35185f) * 2^3456 + (-0xaafe2) * 2^4032 + (-0x19beb5) * 2^5760) (fun _ => .leaf)

def tree797 : Book := .node ((0x2f33236000000000000000000bb92fb) + (-0x20319b00000000000000000013837e) * 2^3456 + (0x3f5a9a000000000000000000086b08) * 2^4032 + (0xe63b5c0000000000000000007ddf7c) * 2^4608) (fun _ => .leaf)

def tree798 : Book := .node ((0x45d8bd0) + (-0x35185f) * 2^3456 + (-0x557f1) * 2^4032 + (0x2b4281) * 2^4608 + (0x496947) * 2^5184) (fun _ => .leaf)

def tree799 : Book := .node ((0xc1fc864000000000000000000622678) + (0x1638830000000000000000001827c48) * 2^4032) (fun _ => .leaf)

def tree800 : Book := .node ((0x23173fc000000000000000000ca168d) + (0xbe0fce000000000000000000194118) * 2^4032 + (0x731dae0000000000000000003eefbe) * 2^4608) (fun _ => .leaf)

def tree801 : Book := .node ((0x2b5a351) + (-0x1007d3) * 2^4032 + (0x496947) * 2^5184) (fun _ => .leaf)

def tree802 : Book := .node ((0x177dfa3) + (-0xaafe2) * 2^4032 + (0x568502) * 2^4608) (fun _ => .leaf)

def tree803 : Book := .node ((-0x168fe65a036000000000000111c7178c04affffffffffff47511ee0784400000000000142c316a5ad7900000000000069d7020c849cffffffffffff42bc767d889e) + (0x53ed82a9790ffffffffffff98633611c97e000000000001ecc833f12a62fffffffffffd8af0baa91f52000000000000ccf48e5e163dffffffffffff7060f4ad2e65) * 2^1728) (fun i => match i with
    | 3 => tree360
    | 4 => tree361
    | 5 => tree362
    | 6 => tree363
    | 7 => tree364
    | 8 => tree365
    | 9 => tree366
    | 10 => tree367
    | 11 => tree368
    | 12 => tree369
    | 13 => tree370
    | 14 => tree371
    | 15 => tree372
    | 16 => tree373
    | 17 => tree374
    | 18 => tree375
    | 19 => tree376
    | 20 => tree377
    | _ => .leaf)

def tree804 : Book := .node ((0x24adc85a1c3ffffffffffffaabdc1490d03000000000001f224fc736d25fffffffffffd5107919acda4ffffffffffffced1d74bc32f000000000000aa46f7f4a1b1) + (0x6d1ddf7a0b1ffffffffffff9c16d14d71f00000000000018aea3b8e531dfffffffffffe25927e6ee1fc000000000000ee1ea5eb40c7ffffffffffff4e16931ff8dc) * 2^1728 + (0x9075b95f6b5ffffffffffff9da7aee8e34b00000000000131b3844773d6fffffffffffeb71889d9b6a6000000000000ca7ffb866641ffffffffffff8c25e3ee917e) * 2^2304) (fun i => match i with
    | 4 => tree378
    | 5 => tree379
    | 6 => tree380
    | 7 => tree381
    | 8 => tree382
    | 9 => tree383
    | 10 => tree384
    | 11 => tree385
    | 12 => tree386
    | 13 => tree387
    | 14 => tree388
    | 15 => tree389
    | 16 => tree390
    | 17 => tree391
    | 18 => tree392
    | 19 => tree393
    | 20 => tree394
    | _ => .leaf)

def tree805 : Book := .node ((0x657212e511dffffffffffff8c5085249339000000000001d0e7564c047dffffffffffff2138165df827fffffffffffe3406d3d79169ffffffffffffffb036c37e9a) + (0x5bdf6eff6e3ffffffffffffb3e0355bc76800000000000108292352878dfffffffffffed3c6a96cef20000000000001094f6f7bc109ffffffffffff3535e11c9d98) * 2^1728 + (0x734de9b8438ffffffffffffcd88e57710e00000000000004227e8cb27dffffffffffffff680d7a4d6d700000000000068cab7d4cc09ffffffffffffd2ce386c7917) * 2^2880) (fun i => match i with
    | 5 => tree395
    | 6 => tree396
    | 7 => tree397
    | 8 => tree398
    | 9 => tree399
    | 10 => tree400
    | 11 => tree401
    | 12 => tree402
    | 13 => tree403
    | 14 => tree404
    | 15 => tree405
    | 16 => tree406
    | 17 => tree407
    | 18 => tree408
    | _ => .leaf)

def tree806 : Book := .node ((0xb1364edc1e5ffffffffffff8bef31bb561f00000000000112b4268a8bdd0000000000003e51d4e235d20000000000008911dd7af2cdfffffffffffdab7754793774) + (0x4724f4717e9ffffffffffffcaf0093d561e000000000000bbe79ddf3441fffffffffffed4a2e0f7461a0000000000015e4a137b927bffffffffffff6fcf9f60de8a) * 2^1728 + (-0x3a64359984effffffffffffc4538ddeff32000000000000f6cacb684156ffffffffffff54efd2a83eedffffffffffff2cbf78f0263c0000000000001c66642de1a9) * 2^3456) (fun i => match i with
    | 6 => tree409
    | 7 => tree410
    | 8 => tree411
    | 9 => tree412
    | 10 => tree413
    | 11 => tree414
    | 12 => tree415
    | 13 => tree416
    | 14 => tree417
    | 15 => tree418
    | 16 => tree419
    | 17 => tree420
    | _ => .leaf)

def tree807 : Book := .node ((0x1eecc2d581600000000000005c9efb91648ffffffffffff41edc4b14ecd00000000000160d7106bd729000000000002c62c1ecfb117fffffffffffd3440be5a0f25) + (0x32f9600000000000013096bfc16a5ffffffffffff7914d7a77672000000000000e10bdbc945d9ffffffffffffff84ad30c975ffffffffffffdaa088a8b51c) * 2^1728 + (-0x1eecc1b4af2ffffffffffffdaa63e9be6c5000000000000926d3df1fec7ffffffffffff9ffd5d332b42000000000000360e8b0cb239ffffffffffff94d299866463) * 2^4032) (fun i => match i with
    | 7 => tree421
    | 8 => tree422
    | 9 => tree423
    | 10 => tree424
    | 11 => tree425
    | 12 => tree426
    | 13 => tree427
    | 14 => tree428
    | 15 => tree429
    | 16 => tree430
    | 17 => tree431
    | _ => .leaf)

def tree808 : Book := .node ((0x226b4a14eafffffffffffffe5b624b724a0000000000000e863d5673e1fffffffffffde131a080b4ae000000000006bb1de9bdf0b6fffffffffffd3a099d2190d7) + (-0x226b2eb79dffffffffffffe8aa33b0aa5400000000000096f35afef1c3ffffffffffff0ebc99bd6b4200000000000042ec369b4743ffffffffffffe2abd9d73a5e) * 2^1728 + (-0x136a6f000000000000058092dc90a8ffffffffffffabfa304c515d0000000000011251e12dd06c000000000000284b08aab5daffffffffffff0c63c0df953c) * 2^4608) (fun i => match i with
    | 8 => tree432
    | 9 => tree433
    | 10 => tree434
    | 11 => tree435
    | 12 => tree436
    | 13 => tree437
    | 14 => tree438
    | 15 => tree439
    | _ => .leaf)

def tree809 : Book := .node ((0x1d6acbffffffffffffefd79b40ea3b000000000000a92aae557b5bfffffffffffd4bdb6eee24c50000000000034bc43043dbf50000000000010169785a1b13) + (-0x192f81ffffffffffffefd79b2f9b180000000000005784a858ecfdffffffffffffb267bce1b893ffffffffffffe64ba34e1ea1ffffffffffffd21e6cd5f798) * 2^1728 + (-0x226bfffffffffffff7ebcd9d514a00000000000052052069a0c1fffffffffffeb39556b359420000000000028d960e35421afffffffffffeeb87097c3e55) * 2^5184) (fun i => match i with
    | 9 => tree440
    | 10 => tree441
    | 11 => tree442
    | 12 => tree443
    | 13 => tree444
    | 14 => tree445
    | _ => .leaf)

def tree810 : Book := .node ((0x3dd83ffffffffffffffcf5b4f4e33fffffffffffff3b1c2b9fb9a0000000000005d892a267a0dfffffffffffe5a25c15a02b0000000000002a55ed5e14165) + (0x23bd64000000000000006149870ace0000000000001a5ff2d065a1ffffffffffff5ccf961cf612000000000000a656675fa53a0000000000001f98486a2b8e) * 2^1728 + (0x3019a0000000000000030a4c64626fffffffffffffaba9be5f0a400000000000012bd976b5c9cfffffffffffffe74dc433cc4ffffffffffff74f7da7b92dd) * 2^5760) (fun i => match i with
    | 10 => tree446
    | 11 => tree447
    | 12 => tree448
    | 13 => tree449
    | _ => .leaf)

def tree811 : Book := .node ((0x3bd3a1f492000000000000000000ee4f58ffffffffffffd869131a549d00000000000099e6f68171f2fffffffffffec9859006dd8b000000000001681e7c853533) + (0x56d8600000000000000000023bd3a0000000000001a948340c921ffffffffffff8ad0d7525d8c0000000000003c72bc0f15e80000000000003de77027dfaa) * 2^1728 + (-0x3bd2466644fffffffffffff8a6ef813cb500000000000025ffcf6dadcdffffffffffffb1e68073c2e70000000000002c2a4d4f049d000000000000409ad6c43533) * 2^6336) (fun i => match i with
    | 11 => tree450
    | 12 => tree451
    | _ => .leaf)

def tree812 : Book := .node ((0x80231fffffffffffffecdcde52265000000000000030bacdac4097ffffffffffff9820e8020e96000000000000bd11788e774d) + (-0x7707b1ffffffffffffecdcde3fd6100000000000003df790771d9c0000000000000762c5ec1a4dffffffffffffc038e2b507a6) * 2^1728 + (0x4e54f3000000000000099190fe6ce0ffffffffffffdf68f6fb796d0000000000002db91a2d3a12ffffffffffffc9dba3f695b2) * 2^6912) (fun _ => .leaf)

def tree813 : Book := .node ((0xb4876e7096fffffffffffffe56c732de28ffffffffffffdca325b50ec70000000000001484d8dc126b0000000000006f3f36c9d4aa) + (-0x1a691fffffffffffffcad8d1bd4d9fffffffffffff65faadc7f08000000000000407c38bc4027ffffffffffffc2707bd52f28) * 2^1728 + (-0xb48668df01ffffffffffffee53fabf4ac800000000000031e0b752251affffffffffffec8aee12665ffffffffffffffa9ce28942e7) * 2^7488) (fun _ => .leaf)

def tree814 : Book := .node ((0x732e9c000000000000105b99abc4a1ffffffffffffa314b8c3b5a5000000000000338c5d6450ac0000000000006c77b35eeaf1) + (-0x4b695ffffffffffffffffffe34807ffffffffffffef56407528e0000000000000290dc92ae4c5ffffffffffffd6ea831d1810) * 2^1728 + (-0x1ae78efffffffffffffcba018ab82cfffffffffffff64940ff1c47000000000000281f19c1bdb5fffffffffffff79b3e1b430f) * 2^8064) (fun _ => .leaf)

def tree815 : Book := .node ((0x6a784b15366ffffffffffffe4f32383ae01ffffffffffffb8c14a591a59000000000000962a9a24ab9d) + (-0x3a53025e89dffffffffffffe4f323566d200000000000001e9216e238d7ffffffffffffdc7f122cab32) * 2^1728 + (-0xca5d0b6be5fffffffffffff279919c8e20fffffffffffff95ed287fadb0000000000001241e32c3907) * 2^8640) (fun _ => .leaf)

def tree816 : Book := .node ((0x2da8b8064d6fffffffffffffe1fb6763ca8ffffffffffffb3310b41805900000000000091d04b2e582c) + (-0xab47c9fffffffffffffc3f6bc69007ffffffffffffe5af38b5ffadfffffffffffff6355fd77f3a) * 2^1728 + (-0x24d2d146a1cfffffffffffffe1fb5d67f98ffffffffffffe0793783b0c9000000000000210c802b625d) * 2^9216) (fun _ => .leaf)

def tree817 : Book := .node ((0x5d3ce9000000000000000000727b27ffffffffffffe3a73a2cbbbf0000000000005ac8210a1284) + (-0x4a8208000000000000000000497bb5ffffffffffffdc6a5b7990dfffffffffffffeb7d7f68ded2) * 2^1728 + (-0x2227ffffffffffffffffffec13e700000000000003d786bf5718fffffffffffff7a227ab18b2) * 2^9792) (fun _ => .leaf)

def tree818 : Book := .node ((0x92fba6ffffffffffffe9fb20cd5ea90000000000005b64abefe6e2) + (0x128a9c0000000000001604e2e4b3d000000000000031ac01ef824e) * 2^1728 + (-0x816f62fffffffffffff4fd9232948000000000000014139d5097c4) * 2^10368) (fun _ => .leaf)

def tree819 : Book := .node ((0x167f92ffffffffffffffffffd69f130000000000003a0cb94befde) + (0x2b670e0000000000000000007e9050000000000000491e505fe19a) * 2^1728 + (-0x93574ffffffffffffffffffc409f200000000000004f64e21b9f0) * 2^10944) (fun _ => .leaf)

def tree820 : Book := .node ((0x1498ae0000000000000000002479b300000000000037c44837d105) + (0x295fffffffffffffffffffffead6800000000000033fbd1ee4648) * 2^1728 + (-0x69c500000000000000000007fa630000000000001c3da2d97594) * 2^11520) (fun _ => .leaf)

def tree821 : Book := .node ((0x16ac130000000000001e5a55b9a21c) + (0x21d4bc0000000000001cea743f4732) * 2^1728 + (0x3ecc9ffffffffffffe6c6acc39b66) * 2^12096) (fun _ => .leaf)

def tree822 : Book := .node ((0x1148bb000000000000157d37ac4690) + (0x59ec360000000000000000011a50ea) * 2^1728 + (0x1a20cffffffffffffea82c8708678) * 2^12672) (fun _ => .leaf)

def tree823 : Book := .node ((0x49787500000000000000000010f25a) + (0xe0996000000000000000000066cce) * 2^1728 + (-0x37bb760000000000000000000ceaf3) * 2^13248) (fun _ => .leaf)

def tree824 : Book := .node ((0x56117819e4fffffffffffff8b87ea1eb049000000000001f4ce48b47969fffffffffffeead99c2e0790fffffffffffdf1ebc5b8bdda0000000000003fff8f24069d) + (0x2df88326c3cffffffffffffd9eea4578eb800000000000084158a986f7dffffffffffff69e354b6779000000000000084a7b7bde084ffffffffffff9a9af08e4ecc) * 2^1728 + (0xb04ecfc1a89ffffffffffff94da1cbacff00000000000010b55039f43f9ffffffffffff1c97f1a53b920000000000013fb8c6883fc1ffffffffffff0699a6764d1e) * 2^2304) (fun i => match i with
    | 4 => tree452
    | 5 => tree453
    | 6 => tree454
    | 7 => tree455
    | 8 => tree456
    | 9 => tree457
    | 10 => tree458
    | 11 => tree459
    | 12 => tree460
    | 13 => tree461
    | 14 => tree462
    | 15 => tree463
    | 16 => tree464
    | 17 => tree465
    | 18 => tree466
    | 19 => tree467
    | _ => .leaf)

def tree825 : Book := .node ((0x813a93e9c03ffffffffffff81775cc1c4a9000000000001affab570af07ffffffffffff33a4c947a235000000000000a99e170ee4d3fffffffffffda2382443cce0) + (0x23927a38bf4ffffffffffffe56cdae6e6540000000000005e118077256bffffffffffff6a3db1774295000000000000af2509bdc93dffffffffffffb7e7cfb06f45) * 2^1728 + (0x5b04fd41023ffffffffffffc8bc972f0fa3000000000000a56fa4e1ba00ffffffffffff0ed0bd724150000000000000ff9520fd1158ffffffffffffaa859d4a804c) * 2^2304 + (0x41f39a37227ffffffffffffe99544d930900000000000000aa920518dbdffffffffffffe64370c58c6200000000000084f8c3555ded000000000000049141b63716) * 2^2880) (fun i => match i with
    | 5 => tree468
    | 6 => tree469
    | 7 => tree470
    | 8 => tree471
    | 9 => tree472
    | 10 => tree473
    | 11 => tree474
    | 12 => tree475
    | 13 => tree476
    | 14 => tree477
    | 15 => tree478
    | 16 => tree479
    | 17 => tree480
    | 18 => tree481
    | _ => .leaf)

def tree826 : Book := .node ((0x9bdd45a8403ffffffffffff9515e8b78f86000000000000fc09b3f5a620ffffffffffffd5a37141f567000000000001fc999b86498efffffffffffd88a263664610) + (0x197cb0000000000000984b5fe0b52ffffffffffffbc8a6bd3bb390000000000007085ede4a2ecffffffffffffffc2569864baffffffffffffed5044545a8e) * 2^1728 + (0x3af3bae2025ffffffffffffdfe6ab2f1de70000000000005686147fe88dffffffffffff7b694bb8502a0000000000008eda2f0823e7ffffffffffffe8c2f58dd565) * 2^2304 + (-0x5719beeeca6ffffffffffffaf20ae7fbba300000000000143d24db9269cfffffffffffeb1c30501790600000000000012c5b49ec2cfffffffffffffb8a6f03ff46c) * 2^3456) (fun i => match i with
    | 6 => tree482
    | 7 => tree483
    | 8 => tree484
    | 9 => tree485
    | 10 => tree486
    | 11 => tree487
    | 12 => tree488
    | 13 => tree489
    | 14 => tree490
    | 15 => tree491
    | 16 => tree492
    | 17 => tree493
    | _ => .leaf)

def tree827 : Book := .node ((0x1135a17ba20000000000001afa928e4454ffffffffffff207e6f9abe95000000000000dc9d1d67593a000000000003b5f9a90d1be8fffffffffffd7fd0370e6944) + (-0x1135975bcefffffffffffff453f074acb70000000000004b79b446c557ffffffffffff8761135319d000000000000021746f334613fffffffffffff155eceb9d2f) * 2^1728 + (-0x83f3fffffffffffff958f266ccaa0000000000002ac5edad6a37ffffffffffffd2dd4c1f12d3fffffffffffff31995c8793cffffffffffffe87df0208934) * 2^2304 + (-0x5f167fffffffffffffd354044e659ffffffffffffecaaee848b55000000000000a9b6a12a83c9ffffffffffffc721d82631dcffffffffffff81dfdcb7c3e1) * 2^4032) (fun i => match i with
    | 7 => tree494
    | 8 => tree495
    | 9 => tree496
    | 10 => tree497
    | 11 => tree498
    | 12 => tree499
    | 13 => tree500
    | 14 => tree501
    | 15 => tree502
    | 16 => tree503
    | _ => .leaf)

def tree828 : Book := .node ((0x60fa7300000000000003d8d7e340730000000000002307d018536afffffffffffd5f8283ff38fa000000000006ca471f122bcdfffffffffffe118bb8851751) + (-0xc97c0fffffffffffff7ebcd97cd8c0000000000002bc43eb3687affffffffffffd9306b7df585fffffffffffff3275efac3f5ffffffffffffe90f366afbcc) * 2^1728 + (0xed17b000000000000027bd62c63cafffffffffffff9035c243697ffffffffffffe31186c6dd70000000000000143b76177ef30000000000002d7ace5bb58a) * 2^2304 + (-0x441cfc0000000000000654ad6ff15bffffffffffffbc8b7d101c850000000000007b4af080d092000000000001408725269c66fffffffffffe9a2e989efc98) * 2^4608) (fun i => match i with
    | 8 => tree504
    | 9 => tree505
    | 10 => tree506
    | 11 => tree507
    | 12 => tree508
    | 13 => tree509
    | 14 => tree510
    | 15 => tree511
    | _ => .leaf)

def tree829 : Book := .node ((0x539ba000000000000000000088460e000000000000267aef1e8462fffffffffffeb392bc794f4d000000000001aabf0f5861d9000000000001b120f7d79710) + (0x11deb20000000000000030a4c385670000000000000d3a9ea0abddffffffffffffae52b1ea05df0000000000005335fbdf1d700000000000000fcc243515c7) * 2^1728 + (-0x1984ba0000000000000000004d0d4affffffffffffeda917af93b800000000000054649db86af1ffffffffffffdc5fb10bd2d7ffffffffffffcf8ee89e0c7d) * 2^2304 + (-0x31c43e00000000000000000016e301000000000000043a18d6d8ecffffffffffff8b7fdedf8b06000000000001920695501f99ffffffffffff7410695216ae) * 2^5184) (fun i => match i with
    | 9 => tree512
    | 10 => tree513
    | 11 => tree514
    | 12 => tree515
    | 13 => tree516
    | 14 => tree517
    | _ => .leaf)

def tree830 : Book := .node ((0x32494700000000000001e36e06c179ffffffffffffebe99f9417e3000000000000365ebbed0d37fffffffffffebd61ffbfc23000000000000265616eb0b6bf) + (0x2b6c300000000000000000011de9d0000000000000d4d090ba054ffffffffffffc5636b1b5ccb0000000000001e3b9e475ca50000000000001ef3b813efd5) * 2^1728 + (-0x2ee72200000000000001e36df9d1e3ffffffffffffe375354dadf200000000000058d51eacb1efffffffffffffe3a03f2c5544ffffffffffffdb280c2681da) * 2^2304 + (0x77c2000000000000000000029043000000000000034b04030e120000000000000313b7453896000000000000086116fe37f5ffffffffffff66f615315740) * 2^5760) (fun i => match i with
    | 10 => tree518
    | 11 => tree519
    | 12 => tree520
    | 13 => tree521
    | _ => .leaf)

def tree831 : Book := .node ((0xee82770c34ffffffffffffecdcdf6d79580000000000002b09efd8ee19ffffffffffff505411f17a310000000000012ee151476060) + (-0x3b83d8fffffffffffff66e6f1feb080000000000001ef7cb1cdb7600000000000003b5c6316c07ffffffffffffe01b3c76fcef) * 2^1728 + (-0x3482c232bfffffffffffff66e6f49d9ec00000000000017885e61b52f0000000000001dde5446bedaffffffffffffdbc88b56a890) * 2^2304 + (-0xeb39f0b744fffffffffffff66e6fe99447000000000000055c6e89e4d6fffffffffffffac726df2d9e0000000000004e248ab5c620) * 2^6336) (fun i => match i with
    | 11 => tree522
    | 12 => tree523
    | _ => .leaf)

def tree832 : Book := .node ((0x957befffffffffffffe56c69e74b6ffffffffffffefa7d7286259ffffffffffffd0cc90fde70400000000000097be8e046b09) + (-0xd348fffffffffffffe56c68dea6cfffffffffffffb328b29c554000000000000203b21430ce2ffffffffffffe1390fc53cdb) * 2^1728 + (0x4bd70c6ff900000000000001a93a1c2555000000000000073b099c09f6ffffffffffffd1e2d19dae680000000000001cc579cd2300) * 2^2304 + (0xe080512cf700000000000001a93a1e4495fffffffffffff3c4bc1338910000000000001e60bf03b9eeffffffffffffceb5029bec8e) * 2^6912) (fun _ => .leaf)

def tree833 : Book := .node ((0xe4896c000000000000108ca5de6042ffffffffffff9fdd20a68df0000000000000522e2911284900000000000045810f7b18c2) + (-0x25b4afffffffffffffffffff1a403fffffffffffff7b517059bc8000000000000147beeb61d82ffffffffffffeb78452bf693) * 2^1728 + (0x43daf000000000000000000371df80000000000000f3bba9c72a0ffffffffffffdb0e1daa3e1700000000000013d28f61e624) * 2^2304 + (-0x749e25fffffffffffffc8e090aa0f6000000000000038ed360829c00000000000002451ac2bb7900000000000006efff13bb71) * 2^7488) (fun _ => .leaf)

def tree834 : Book := .node ((0x4331799ca6effffffffffffe4f323cb850cfffffffffffff42e46fce8090000000000005bfc804f2a76) + (-0x1d29812f44efffffffffffff27991ab36900000000000000f3f41f17da6ffffffffffffee3f89165599) * 2^1728 + (-0x4d5d64fffffffffffff27991e4dc420000000000001f90f80d2923ffffffffffffe62b359ffe2d) * 2^2304 + (-0x16698ba2caafffffffffffff27991acc0b0000000000000125211c69476000000000000009339f398cd) * 2^8064) (fun _ => .leaf)

def tree835 : Book := .node ((0x1c397d966dbfffffffffffffe1fb6706797ffffffffffffcd602bc5e45d0000000000005eaed1463784) + (-0x55a3e4fffffffffffffe1fb5e34803fffffffffffff2d79c5affd6fffffffffffffb1aafebbf9d) * 2^1728 + (0x4527b300000000000004f5133d907ffffffffffffffbaa0332e7f20000000000000c8b1c72925d) * 2^2304 + (-0x11823f96c6efffffffffffffe1fb6134eeffffffffffffff1bdb173f2030000000000000cb8546eecc5) * 2^8640) (fun _ => .leaf)

def tree836 : Book := .node ((0xec54500000000000000000019fa1e7ffffffffffffecf69feea8a90000000000003a917cfb06fe) + (-0x25410400000000000000000024bddaffffffffffffee33dfb4b80dfffffffffffff5bebfb46f69) * 2^1728 + (0x27dedc000000000000000001161d6300000000000009d52ebf7ce300000000000008a4bb736c82) * 2^2304 + (-0xae881e0000000000000000014e702efffffffffffffd659b1a8f51000000000000014b2312ad80) * 2^9216) (fun _ => .leaf)

def tree837 : Book := .node ((0x41338fa9fffffffffffff021fb68496600000000000036f0ea3727e8) + (0x9454e0000000000000b02717259e800000000000018d594fc0991) * 2^1728 + (-0x3647d6bfffffffffffff54e2d82453cfffffffffffff4773be187d1) * 2^2304 + (-0x3dc386cefffffffffffffad3cdde07a00000000000000cc569732e33) * 2^9792) (fun _ => .leaf)

def tree838 : Book := .node ((0x15e40290000000000000000019c98d20000000000001f24314ca7c9) + (0x15b3870000000000000000003f482800000000000024918662d447) * 2^1728 + (0x159d980000000000000000004722d100000000000018af1b320e08) * 2^2304 + (-0x14e96f80000000000000000018fdd700000000000000616282bd678) * 2^10368) (fun _ => .leaf)

def tree839 : Book := .node ((0x2299bc0000000000000000003b2ced00000000000024629c719394) + (0x14affffffffffffffffffffff56b400000000000019fba358589f) * 2^1728 + (-0x2c41900000000000000000009becbffffffffffffef87f1657a27) * 2^2304 + (-0x1286c90000000000000000001e58860000000000000a9a73421492) * 2^10944) (fun _ => .leaf)

def tree840 : Book := .node ((0xc40ea00000000000022081e83a712) + (0x10ea5e0000000000000e753a1fa399) * 2^1728 + (0x2154600000000000000767266a4b2b) * 2^2304 + (-0x1b3d40000000000001a36effb9ce2) * 2^11520) (fun _ => .leaf)

def tree841 : Book := .node ((0xf9a1e0000000000000bbc3fa56135) + (0x2cf61b0000000000000000008d2875) * 2^1728 + (0x225dd200000000000000000011f46a) * 2^2304 + (-0x494390000000000000bbc3f9dddc0) * 2^12096) (fun _ => .leaf)

def tree842 : Book := .node ((0x2847a80000000000000000001ab5a7) + (0x704cb000000000000000000033667) * 2^1728 + (0x176ca00000000000000000002439c) * 2^2304 + (-0x1c5b0500000000000000000014394f) * 2^12672) (fun _ => .leaf)

def tree843 : Book := .node ((0x5ece3) + (0xdeef) * 2^1728 + (0x2a083) * 2^2304 + (-0x1f2dd) * 2^13248) (fun _ => .leaf)

def tree844 : Book := .node ((0xa172c6ea3d7ffffffffffff795768ef184c00000000000198056d8bb15cffffffffffff05d5610d2ccb000000000002411941fc42d8fffffffffffd218189d573e8) + (0x197cb000000000000097fab0217bfffffffffffffbc97d5d8527f000000000000707d02456c67ffffffffffffffc2569864baffffffffffffed5044545a8e) * 2^1728 + (0x608b50a99b5ffffffffffffe06917b989b600000000000013582e374e39ffffffffffffbb155d277b0a00000000000079576ab5ab7a000000000000889cd93e6d28) * 2^2880) (fun i => match i with
    | 5 => tree524
    | 6 => tree525
    | 7 => tree526
    | 8 => tree527
    | 9 => tree528
    | 10 => tree529
    | 11 => tree530
    | 12 => tree531
    | 13 => tree532
    | 14 => tree533
    | 15 => tree534
    | _ => .leaf)

def tree845 : Book := .node ((0xa21fb27541fffffffffffff945dbafe5f280000000000010e31a22b2badffffffffffff23908f9a8ea400000000000331951fc89df7fffffffffffd95fa185ef7ec) + (-0x1135975bcefffffffffffff4537d4147670000000000004b7c9428f80cffffffffffff875cfeac093400000000000021761b4da3a1fffffffffffff155eceb9d2f) * 2^1728 + (0x16ae5042facfffffffffffffa97da83cccefffffffffffff95eb977c21ffffffffffffff67ece677820fffffffffffff34e7a8159500000000000006691d4fb9a71) * 2^2880 + (-0x466222e7192ffffffffffffc071404d83c5000000000000f6408246f690ffffffffffff04c2f96c2d6d000000000000416500bfaae0ffffffffffff99684a8ed91e) * 2^3456) (fun i => match i with
    | 6 => tree535
    | 7 => tree536
    | 8 => tree537
    | 9 => tree538
    | 10 => tree539
    | 11 => tree540
    | 12 => tree541
    | 13 => tree542
    | 14 => tree543
    | 15 => tree544
    | _ => .leaf)

def tree846 : Book := .node ((0x2742e00ecceffffffffffffef80a0c4102efffffffffffff11efbc09f0effffffffffff6bf84ce39665000000000004632147d059dffffffffffffdebd0b4ca8a28) + (-0xc97c0fffffffffffff7ebcd97cd8c0000000000002bb97d7d5358ffffffffffffd943c745b527fffffffffffff31ea8e0e0ecffffffffffffe90f366afbcc) * 2^1728 + (-0x74fad7acf7fffffffffffff794d2f89254000000000000245f829fd2c5ffffffffffffe261451e1f6500000000000044da2c6cff9affffffffffff8c85ffe1f756) * 2^2880 + (-0x50279c67f8fffffffffffff794d2fd3517fffffffffffffff3590e31be0000000000006ca07f4e741d0000000000002ba24cc2ab42ffffffffffff640f1d38314e) * 2^4032) (fun i => match i with
    | 7 => tree545
    | 8 => tree546
    | 9 => tree547
    | 10 => tree548
    | 11 => tree549
    | 12 => tree550
    | 13 => tree551
    | 14 => tree552
    | 15 => tree553
    | _ => .leaf)

def tree847 : Book := .node ((0x2478cce000000000000138dc0e825f8ffffffffffff98b183beb4eaffffffffffff28e0723f68f50000000000045cfc4ed43687fffffffffffefe54caf96382) + (0x11deb20000000000000030a4c385670000000000000d33d02ad430ffffffffffffae5ef257bd4a0000000000005330787a8ae60000000000000fcc243515c7) * 2^1728 + (0x1c134a00000000000002e9f25021c8fffffffffffff627efcfb9fcfffffffffffffdc70323cb1dffffffffffffae6eb143a9980000000000006b3f2dd70253) * 2^2880 + (-0x23ee2630000000000000744c9840872ffffffffffffa889d8fad2f9000000000000c0af1ff4812f000000000000b46fbcc27173ffffffffffff160b6981ccee) * 2^4608) (fun i => match i with
    | 8 => tree554
    | 9 => tree555
    | 10 => tree556
    | 11 => tree557
    | 12 => tree558
    | _ => .leaf)

def tree848 : Book := .node ((0x98409f00000000000000000271a2e500000000000028ef9cdef5a5fffffffffffeaa4d1f19d346000000000001b9b69796ae440000000000016c374583bae7) + (0x2b6c300000000000000000011de9d0000000000000d47399a4e85ffffffffffffc56de080f00c0000000000001e36e97340c70000000000001ef3b813efd5) * 2^1728 + (-0x909b61000000000000000002573ac8ffffffffffffeff47726e06200000000000036e66a264be2000000000000273cd5bad504ffffffffffffb6b97e4923e2) * 2^2880 + (-0x5ee9000000000000000000012b2850000000000000527db552153ffffffffffff77febf46a175000000000001908e3f4465eeffffffffffffa78f8b20fb41) * 2^5184) (fun i => match i with
    | 9 => tree559
    | 10 => tree560
    | 11 => tree561
    | _ => .leaf)

def tree849 : Book := .node ((0x9b9fb4b065000000000000065509e57ba2ffffffffffffc428051d5ba4ffffffffffff58197a8649d3000000000001ed3ff9519c54) + (-0x3b83d8fffffffffffff66e6f1feb080000000000001efa6abea39400000000000003b2e365dcb2ffffffffffffe01c07a22ac0) * 2^1728 + (-0x9b9f63b389fffffffffffff384361c08440000000000001113e9c18d4e0000000000004caa64a17ce4ffffffffffffc04841b8f7c2) * 2^2880 + (0x119031fffffffffffffcc823f42c7a000000000000320d40952594ffffffffffffbda9ba28f0dfffffffffffff83baf1114f9b) * 2^5760) (fun i => match i with
    | 10 => tree562
    | _ => .leaf)

def tree850 : Book := .node ((0x17f171ffffffffffffffe56c95d9f93fffffffffffffac289107c9affffffffffff82b6540c17b4000000000000dc29a31fa427) + (-0xd348fffffffffffffe56c68dea6cfffffffffffffb338ef30833000000000000203a037f4353ffffffffffffe1395e5b1449) * 2^1728 + (0xf745e00000000000004ffd6d1af2500000000000008f5f005e63dffffffffffffb10ca16ad7b50000000000002eb542e465f6) * 2^2880 + (-0xdf55c7fffffffffffffbffb33ac13a000000000000031064ce0834ffffffffffffdbf0451533680000000000006378c2d71c0a) * 2^6336) (fun _ => .leaf)

def tree851 : Book := .node ((0x27525e00000000000000000053bc8bffffffffffffee453e3b3ae6ffffffffffffed7718e23c390000000000003cdfc9bb5a95) + (-0x25b4afffffffffffffffffff1a403fffffffffffff7b517059bc8000000000000147beeb61d82ffffffffffffeb78452bf693) * 2^1728 + (0x15208f0000000000000000007c8b0e000000000000191938ddfe59ffffffffffffbac7e6253a0e000000000000201143b69424) * 2^2880 + (0x3015b4700000000000002f4cd16eeeefffffffffffff7aaf316975b00000000000024ebac13f97bffffffffffffcf3f39dfa36d) * 2^6912) (fun _ => .leaf)

def tree852 : Book := .node ((0x1d2990cd00cffffffffffffe4f323ca31430000000000001a7a5bc4e22200000000000021aa8f520a12) + (-0x1d29812f44efffffffffffff27991ab36900000000000000f4811a69faaffffffffffffee3f89165599) * 2^1728 + (-0x7923b8fffffffffffff279918392690000000000001c8947453732fffffffffffff2cda7d0c8ae) * 2^2880 + (-0x3af0a3fffffffffffff27991f2469b0000000000001c53291082c4ffffffffffffedefab599512) * 2^7488) (fun _ => .leaf)

def tree853 : Book := .node ((0x2630da6fffffffffffffff200bc011bffffffffffffde7e4fdf7bf1000000000000465ad8a357a6) + (-0x55a3e4fffffffffffffe1fb5e34803fffffffffffff2d79c5affd6fffffffffffffb1aafebbf9d) * 2^1728 + (-0x3ee406fffffffffffffde711943944fffffffffffff7a6eccdc512000000000000039a24789824) * 2^2880 + (0x6b30d85ced00000000000004f51602ef6dfffffffffffff7128f5f97a20000000000000339d1e6c09e) * 2^8064) (fun _ => .leaf)

def tree854 : Book := .node ((0xecd5e58f1d000000000000000001984262ffffffffffffe09a9d80266900000000000045dee339a738) + (-0x25410400000000000000000024bddaffffffffffffee352dbcc86ffffffffffffff5bebfb46f69) * 2^1728 + (-0x152452fffffffffffffffffff0257bfffffffffffff5a5745aa55b000000000000034b667b1ecc) * 2^2880 + (0xbbd12ffffffffffffffffffdfc1d9000000000000082f7c8e0114fffffffffffff75e176921bd) * 2^8640) (fun _ => .leaf)

def tree855 : Book := .node ((0x31d519b6fd9ffffffffffffea9c56e2f3c4000000000000393240572f0a) + (0x9454e0000000000000b02717259e800000000000018d594fc0991) * 2^1728 + (-0x1732672fffffffffffff54e2dcb6a97ffffffffffffff8e2f463842) * 2^2880 + (-0x31d4ffde34cfffffffffffff54e2908da2b00000000000016e7aacd9f68) * 2^9216) (fun _ => .leaf)

def tree856 : Book := .node ((0xa40a5200000000000000000fe59a4f0000000000001708a53513ea) + (0x15b3870000000000000000003f4828000000000000248bed4ddeb7) * 2^1728 + (0x11f9820000000000000000004784b60000000000000ea1006394a7) * 2^2880 + (-0x77c5d400000000000000000fc649fb0000000000001186bfd9ddd7) * 2^9792) (fun _ => .leaf)

def tree857 : Book := .node ((0x1c6db80000000000000000002657e10000000000000a5e4e983937) + (0x14affffffffffffffffffffff56b400000000000019fdf6beae7f) * 2^1728 + (0xe16ad0000000000000000000ae2d500000000000009da218a1bf4) * 2^2880 + (-0xfd42e000000000000000000158fe50000000000000d7f4a18a316) * 2^10368) (fun _ => .leaf)

def tree858 : Book := .node ((0x24b5cefffffffffffffe0536a621c1) + (0x10ea5e0000000000000e753a1fa399) * 2^1728 + (0x8b79500000000000004dcbbcb4744) * 2^2880 + (-0x17a88500000000000002e1f2653b5a) * 2^10944) (fun _ => .leaf)

def tree859 : Book := .node ((0xdce8400000000000000000006f7d1) + (0x2cf61b0000000000000000008d2875) * 2^1728 + (0x188465000000000000000000063e5f) * 2^2880 + (-0x1ca77fffffffffffffffffff8dba7) * 2^11520) (fun _ => .leaf)

def tree860 : Book := .node ((0x4ee20264368ffffffffffffccdc6829d6610000000000004ca21cde8320ffffffffffffd33f4285324a000000000002e3ca712b2a44fffffffffffe56648c90e90d) + (-0xc97c0fffffffffffff7ebcd97cd8c0000000000002bcff4f32cebffffffffffffd916deca2e8dfffffffffffff335d6f559ffffffffffffffe90f366afbcc) * 2^1728 + (0x41d254ed80000000000000ff461776699ffffffffffffcd0d384f1c9bffffffffffff989ac785736a0000000000003d0074dba69c000000000000d09a29f52b0a) * 2^3456) (fun i => match i with
    | 6 => tree563
    | 7 => tree564
    | 8 => tree565
    | 9 => tree566
    | 10 => tree567
    | 11 => tree568
    | 12 => tree569
    | 13 => tree570
    | 14 => tree571
    | _ => .leaf)

def tree861 : Book := .node ((0x28467f86b9200000000000002838f839a97ffffffffffff5d30a32406b8000000000000ca597cea6330000000000002c1669854fcdefffffffffffed76d290f620b) + (0x11deb20000000000000030a4c385670000000000000d2165ea61a4ffffffffffffae8a7f6eb3600000000000005315f433f8ed0000000000000fcc243515c7) * 2^1728 + (-0x3ea9bbfffffffffffffe1013986e4afffffffffffffac31076b18a0000000000003aab9e1c3f450000000000001d466a5ca7feffffffffffff906ea65f6782) * 2^3456 + (-0x1fb565b2ee00000000000002838f1ffc0cffffffffffffc7719749fa77000000000000b0cffddafe740000000000000f5559354273ffffffffffff812816f19fd1) * 2^4032) (fun i => match i with
    | 7 => tree572
    | 8 => tree573
    | 9 => tree574
    | 10 => tree575
    | 11 => tree576
    | 12 => tree577
    | 13 => tree578
    | 14 => tree579
    | _ => .leaf)

def tree862 : Book := .node ((0x1180f07000000000000182de10fdf4cffffffffffff7bf23915d000ffffffffffff540cf55988f4000000000003ff84d770ac7bffffffffffff4f9bc2336ab8) + (0x2b6c300000000000000000011de9d0000000000000d4bc8864bc1ffffffffffffc565ac0b5b6d0000000000001e3a9aa82a0f0000000000001ef3b813efd5) * 2^1728 + (0x400a7dfffffffffffffda841e315f30000000000001fceeae6c473ffffffffffffa2094d1c41c6fffffffffffffadef7380ce30000000000004932d24c4a31) * 2^3456 + (-0x10551850000000000000b1267366f4affffffffffff966f9b0f8cf7000000000000cfd7f1914eae00000000000079fd20a349d9ffffffffffff62a12649c3be) * 2^4608) (fun i => match i with
    | 8 => tree580
    | 9 => tree581
    | 10 => tree582
    | 11 => tree583
    | 12 => tree584
    | _ => .leaf)

def tree863 : Book := .node ((0x1f0ac1bb92b000000000000214f232f4a7ffffffffffffeaed31a0f28f10000000000019934c74013f600000000000171913cbb4a3f) + (-0x3b83d8fffffffffffff66e6f1feb080000000000001efa6abea39400000000000003b2e365dcb2ffffffffffffe01c07a22ac0) * 2^1728 + (-0x273ebcfffffffffffff587ffea2fde000000000000127d33d47ea90000000000004bea02d99b59ffffffffffffb4bb7812f51f) * 2^3456 + (-0x1f0aba1c527fffffffffffffbc5f61e2b70ffffffffffff826c808f7e4400000000000166aafc34ab21ffffffffffffc5ee35e2b60d) * 2^5184) (fun i => match i with
    | 9 => tree585
    | 10 => tree586
    | 11 => tree587
    | _ => .leaf)

def tree864 : Book := .node ((0x4ee72f000000000000083c31a8c0ffffffffffffffe0a964806cabffffffffffff0eb9ebe0eb3e000000000001efe567ec0c49) + (-0xd348fffffffffffffe56c68dea6cfffffffffffffb338ef30833000000000000203a037f4353ffffffffffffe1395e5b1449) * 2^1728 + (0x6e45f3000000000000039bd496190e000000000000138773ba2575ffffffffffff9ce75a1c89bf00000000000043db93f3da70) * 2^3456 + (-0x3b167d000000000000083c316b7ff6ffffffffffffaf3fcb385cb90000000000006759a363fbb8000000000000622bbbfaacc3) * 2^5760) (fun i => match i with
    | 10 => tree588
    | _ => .leaf)

def tree865 : Book := .node ((0xc77be000000000000000000239c430000000000001168204d341affffffffffff3cc204dde164000000000000dc84a929dda4) + (-0x25b4afffffffffffffffffff1a403fffffffffffff7b517059bc8000000000000147beeb61d82ffffffffffffeb78452bf693) * 2^1728 + (0x77cb300000000000000000027ead800000000000017a6b8cc5de6ffffffffffffc126198640ea000000000000291711ba8a2c) * 2^3456 + (0x9ad990000000000000000001a9efc0000000000000d6194b10bc00000000000001730e066db23ffffffffffffb39ca603b960) * 2^6336) (fun _ => .leaf)

def tree866 : Book := .node ((0x1d298e8d6d9fffffffffffffea219d81af4ffffffffffffb7988f466bc000000000000049ccb8d19b5d) + (-0x1d29812f44efffffffffffff27991ab36900000000000000f3a2db9d215ffffffffffffee3f89165599) * 2^1728 + (-0x9fc9e7fffffffffffff3d97afa7810000000000000169686fbf9a7ffffffffffffe33ce7db286b) * 2^3456 + (0x4f29000000000000003799e1296c10000000000001141f6c2ce7efffffffffffff07fb0605684) * 2^6912) (fun _ => .leaf)

def tree867 : Book := .node ((0x902f3ebb680000000000000046542697a6ffffffffffffd1a23396f8bb0000000000004650f107f4c4) + (-0x55a3e4fffffffffffffe1fb5e34803fffffffffffff2d79c5affd6fffffffffffffb1aafebbf9d) * 2^1728 + (0x6e60a5100000000000000f7e018756b0000000000000ba273dd93960000000000000f8508d0c587) * 2^3456 + (0x3d3d3f3ca700000000000000a5ef8960210000000000000af87ebf595f00000000000001aebefa06f0) * 2^7488) (fun _ => .leaf)

def tree868 : Book := .node ((0xa38bce0000000000000559b19f2d5cffffffffffffdb2deadb61a50000000000004251de8efd2c) + (-0x25410400000000000000000024bddaffffffffffffee352dbcc86ffffffffffffff5bebfb46f69) * 2^1728 + (-0x45994600000000000000000174212dfffffffffffff6d270f55809fffffffffffff09d0c5ab39a) * 2^3456 + (0xd23f05000000000000046f3f96b1d3fffffffffffffc89b9cc927a00000000000006eb8efadf42) * 2^8064) (fun _ => .leaf)

def tree869 : Book := .node ((0x8fddbed5be6ffffffffffffd81350556ffc0000000000004ca165702e77) + (0x9454e0000000000000b02717259e800000000000018d594fc0991) * 2^1728 + (-0x1d31adfffffffffffff9c1c31422defffffffffffff4c0b1b7090e) * 2^3456 + (0x1ca520d48200000000000003480a321c79fffffffffffffe3672b1b56f) * 2^8640) (fun _ => .leaf)

def tree870 : Book := .node ((0x1c67ebffffffffffffffffffdb5033000000000000309632ba1922) + (0x15b3870000000000000000003f482800000000000024918662d447) * 2^1728 + (0x39e92c000000000000000000565d590000000000000ec92187ba5b) * 2^3456 + (0x2a2c23c000000000000013539f56ab9fffffffffffff6ffd98f0472) * 2^9216) (fun _ => .leaf)

def tree871 : Book := .node ((0x29832b000000000000000000507d6100000000000034475fb6be26) + (0x14affffffffffffffffffffff56b400000000000019fdf6beae7f) * 2^1728 + (0x8a224000000000000000000262ff60000000000000a25f81f7f44) * 2^3456 + (0xd2258ffffffffffffffffffee5715ffffffffffffe4489a2e6fe2) * 2^9792) (fun _ => .leaf)

def tree872 : Book := .node ((0x467b5c000000000000193249b25052) + (0x10ea5e0000000000000e753a1fa399) * 2^1728 + (0xeedcf0000000000000909e100394b) * 2^3456 + (-0x321a0e00000000000016d3895cd354) * 2^10368) (fun _ => .leaf)

def tree873 : Book := .node ((0x1bb4c3000000000000012f64c88ace) + (0x2cf61b0000000000000000008d2875) * 2^1728 + (0x2ffc940000000000000000035b671e) * 2^3456 + (-0xd17a40000000000000000001d7a3d) * 2^10944) (fun _ => .leaf)

def tree874 : Book := .node ((0xfba740000000000000000000a8de1) + (0x704cb000000000000000000033667) * 2^1728 + (0x10eea5000000000000000000091c72) * 2^3456 + (-0x34c2c0000000000000000000535f7) * 2^11520) (fun _ => .leaf)

def tree875 : Book := .node ((0xe7f11d00000000000020cae203a972ffffffffffff1c43c9c67d1d000000000000563e84fe36a60000000000037f54d1d8aff0fffffffffffeeda1e871c217) + (0x2b6c300000000000000000011de9d0000000000000d38618dcc17ffffffffffffc5889897746c0000000000001e2ae3691ecf0000000000001ef3b813efd5) * 2^1728 + (-0xc9f7b200000000000007db2bd67775ffffffffffffa3839583492a000000000000c8e5572b2236000000000000ac8cb8a04d3fffffffffffff1652ede65684) * 2^4032) (fun i => match i with
    | 7 => tree589
    | 8 => tree590
    | 9 => tree591
    | 10 => tree592
    | 11 => tree593
    | 12 => tree594
    | 13 => tree595
    | _ => .leaf)

def tree876 : Book := .node ((0x9f3eea8b8abffffffffffffe87981864527fffffffffffe4c39e286fcad0000000000045fbd3892e66affffffffffff940cd0283586) + (-0x3b83d8fffffffffffff66e6f1feb080000000000001f05df02e74800000000000003a649e79239ffffffffffffe01f7ea4e5a1) * 2^1728 + (-0x15b8b8521affffffffffffff20b1202f7d2fffffffffffffa2cc1701b220000000000009a7631003f63ffffffffffff9e3824d8cedd) * 2^4032 + (-0x7c6b31818caffffffffffffc0a349b9b1e800000000000042302b38601e000000000000d1a0f2ebec91ffffffffffff79de4ff09cd5) * 2^4608) (fun i => match i with
    | 8 => tree596
    | 9 => tree597
    | 10 => tree598
    | 11 => tree599
    | 12 => tree600
    | _ => .leaf)

def tree877 : Book := .node ((0x48f7b11aa5100000000000010052a207ef6fffffffffffeea7ef6f867980000000000011a8a452d630a000000000001bc9c88c7eb5d) + (-0xd348fffffffffffffe56c68dea6cfffffffffffffb3552831b9b000000000000203812c72df9ffffffffffffe139e6f41a28) * 2^1728 + (-0xdb0ebb1b86ffffffffffffefc61c38f88000000000000015f2c8e81aff0000000000003a756182a648ffffffffffffd94f70e32c93) * 2^4032 + (-0x3b46c03be35fffffffffffff93804417a67ffffffffffff84e32a551d1d000000000001271a65ab9f96ffffffffffffe983920051ea) * 2^5184) (fun i => match i with
    | 9 => tree601
    | 10 => tree602
    | 11 => tree603
    | _ => .leaf)

def tree878 : Book := .node ((0xe0ef635e0c0000000000000000029433e6fffffffffffffdfd9e89810cfffffffffffeeb1a9df468f9000000000002022fcd151db4) + (-0x25b4afffffffffffffffffff1a403fffffffffffff7b3479d450b000000000000147dec75b01effffffffffffeb77b8fdae41) * 2^1728 + (0x1640df20000000000000251660422b6000000000000188b8512c604ffffffffffffb65cbc6bcc930000000000001dccd7c4f775) * 2^4032 + (-0xe0ef52b5e50000000000000000026dc879ffffffffffffd75cecf062c600000000000013a8cfc70db300000000000074866490790f) * 2^5760) (fun i => match i with
    | 10 => tree604
    | _ => .leaf)

def tree879 : Book := .node ((0x1d2983f6d0e0000000000000652b6ce20ccffffffffffff6a71de90dc70000000000000c3e8070165de) + (-0x1d29812f44efffffffffffff27991ab36900000000000000f4811a69faaffffffffffffee3f89165599) * 2^1728 + (-0xc9237ffffffffffffed096fb059da000000000000211c8e02a840ffffffffffffe9b8d72d63fd) * 2^4032 + (0x4b96f000000000000041e59f53639000000000000347787ec7079ffffffffffffb2aa13de7ebe) * 2^6336) (fun _ => .leaf)

def tree880 : Book := .node ((0x73627e00000000000008f61904ddecffffffffffffa4a107dde2d50000000000006a09c1a033d7) + (-0x55a3e4fffffffffffffe1fb5e34803fffffffffffff2db3560d11bfffffffffffffb1aafebbf9d) * 2^1728 + (0x1961a000000000000086aeddc2177fffffffffffffdd3eba152f6000000000000121d02421d75) * 2^4032 + (0xe04720000000000000218f035e525000000000000188e3d4e514bffffffffffffee54351964a3) * 2^6912) (fun _ => .leaf)

def tree881 : Book := .node ((0x8372790000000000000f39ac88df8fffffffffffffad99240ad4d30000000000005b6653f25635) + (-0x25410400000000000000000024bddaffffffffffffee35229402e2fffffffffffff5bebfb46f69) * 2^1728 + (0x3843efffffffffffffffffff5882a0000000000000a0ec73b02a9000000000000197088662d6c) * 2^4032 + (0x4652820000000000000000019762c40000000000000d8d2893ec45000000000000064ee2e51a2d) * 2^7488) (fun _ => .leaf)

def tree882 : Book := .node ((0xe12a69ffffffffffffebd17013340e0000000000004769a508a0fe) + (0x9454e0000000000000b02717259e800000000000018d594fc0991) * 2^1728 + (-0x98a45bfffffffffffff6d3e15715deffffffffffffead2588ebe62) * 2^4032 + (-0xe52c8fffffffffffff4fd8eab9a33000000000000021801a8dc43) * 2^8064) (fun _ => .leaf)

def tree883 : Book := .node ((0x255aa1000000000000000000076caf0000000000004165dd23c0a2) + (0x15b3870000000000000000003f482800000000000024918662d447) * 2^1728 + (-0xf841dffffffffffffffffffe92661ffffffffffffe73878795136) * 2^4032 + (0x1e18920000000000000000004c162800000000000005097076419d) * 2^8640) (fun _ => .leaf)

def tree884 : Book := .node ((0x7548220000000000000024cc1da6160000000000004c3a8854df88) + (0x14affffffffffffffffffffff56b400000000000019fdf6beae7f) * 2^1728 + (-0x18eae600000000000000000041999ffffffffffffff2e463be4166) * 2^4032 + (-0x4c87960000000000000024cbb8a174000000000000043e0abe9cb2) * 2^9216) (fun _ => .leaf)

def tree885 : Book := .node ((0x2d3dba00000000000050aaee71a0ed) + (0x10ea5e0000000000000e753a1fa399) * 2^1728 + (0x26cb6900000000000003dff6f77b80) * 2^4032 + (-0x1ff1f10000000000001b2731ec04bc) * 2^9792) (fun _ => .leaf)

def tree886 : Book := .node ((0x1f290e000000000000206ad5b0b4cb) + (0x2cf61b0000000000000000008d2875) * 2^1728 + (0x607cacffffffffffffff6a75648cdd) * 2^4032 + (-0xe5742000000000000111719ca0e13) * 2^10368) (fun _ => .leaf)

def tree887 : Book := .node ((0x27a4ed000000000000000000174d1b) + (0x704cb000000000000000000033667) * 2^1728 + (0x27e5250000000000000000000491a9) * 2^4032 + (-0xc4d1300000000000000000008568f) * 2^10944) (fun _ => .leaf)

def tree888 : Book := .node ((0xc594f) + (0xdeef) * 2^1728 + (0x2ea96) * 2^4032 + (-0x3364f) * 2^11520) (fun _ => .leaf)

def tree889 : Book := .node ((0x7075859b47500000000000046aad95266e3fffffffffffd3da35ac268f40000000000047b94de73d64f000000000000317677c9f895) + (-0xd348fffffffffffffe56c68dea6cfffffffffffffb45b49fe5e000000000000020260d411c48ffffffffffffe13edbac2bd3) * 2^1728 + (-0x70757a51459ffffffffffffd3b993e06363ffffffffffffc47fab80d2a2000000000001a6335cd470a3ffffffffffff55dd23ee937c) * 2^4608) (fun i => match i with
    | 8 => tree605
    | 9 => tree606
    | _ => .leaf)

def tree890 : Book := .node ((0xf5c3ff00000000000051ad3c8d369afffffffffffe38d57fcb4cd700000000000154e146ab6443000000000001dd2dda2fddc0) + (-0x25b4afffffffffffffffffff1a403fffffffffffff78e6947c25300000000000014ddb96e3709ffffffffffffeb44845cc94e) * 2^1728 + (-0xd38648fffffffffffffe06de5dfb65ffffffffffffd558a1245183000000000000901f48132d7affffffffffffceb6d7f4503c) * 2^4608 + (0x11c2c63ffffffffffffe925e6f81f92000000000000aae69c72114cfffffffffffeefdd857d34d300000000000009f20bc842d8) * 2^5184) (fun _ => .leaf)

def tree891 : Book := .node ((0xc87b48df938fffffffffffff71cbca1d391fffffffffffec002fd06d08c000000000001e09257097f9f) + (-0x1d29812f44efffffffffffff27991ab36900000000000000f4811a69faaffffffffffffee3f89165599) * 2^1728 + (-0x96e5ffffffffffffe6f19813fd1e00000000000039167ff11a45fffffffffffff2d891cfd45d) * 2^4608 + (-0x93737e9cc6cffffffffffffc9962c39f8cb0000000000000fd41dc16dff0000000000005515e32f56d7) * 2^5760) (fun _ => .leaf)

def tree892 : Book := .node ((0xf0556c0000000000003c06d321d9d3fffffffffffedf645186d71e000000000001161d4aaccc04) + (-0x55a3e4fffffffffffffe1fb5e34803fffffffffffff2d79c5affd6fffffffffffffb1aafebbf9d) * 2^1728 + (0xd6394000000000000086aee06deeffffffffffffffc77059b1810000000000000016987cdd0ee) * 2^4608 + (-0x54384c0000000000000a7398bc7bebffffffffffffaab41ea37e5e00000000000056ca5d97f929) * 2^6336) (fun _ => .leaf)

def tree893 : Book := .node ((0x2c9feba000000000000116268673062ffffffffffff953649db29e600000000000081bec7282f5e) + (-0x25410400000000000000000024bddaffffffffffffee352dbcc86ffffffffffffff5bebfb46f69) * 2^1728 + (0x35273ffffffffffffffffffe9fb3b0000000000000fa343741b3500000000000000b7b25056c6) * 2^4608 + (-0x123bc10000000000000523cc3f83d3ffffffffffffd77362552b3f0000000000001a977097f86c) * 2^6912) (fun _ => .leaf)

def tree894 : Book := .node ((0xcb3fa66338ffffffffffffea4bbe4b8feb0000000000003940389efe73) + (0x9454e0000000000000b02717259e800000000000018d594fc0991) * 2^1728 + (-0xcb3f5893a8fffffffffffff4fd8ec1f58cfffffffffffff639ada7e11b) * 2^4608 + (-0x391d10fffffffffffff54e2f7c2fea00000000000000b425bf75d8) * 2^7488) (fun _ => .leaf)

def tree895 : Book := .node ((0x11416effffffffffffffffffe1299a00000000000031b09cbdccd8) + (0x15b3870000000000000000003f482800000000000024918662d447) * 2^1728 + (-0x3f3d8ffffffffffffffffffd3dc1fffffffffffffefc8bbd9568b) * 2^4608 + (0x2a16fb0000000000000000003dc132000000000000070a8d0d917d) * 2^8064) (fun _ => .leaf)

def tree896 : Book := .node ((0x285c5a0000000000000000003124ab0000000000004274d5af3655) + (0x14affffffffffffffffffffff56b400000000000019fdf6beae7f) * 2^1728 + (-0xa7bbb00000000000000000009814bfffffffffffffc9cda9a4f9a) * 2^4608 + (-0xc36170000000000000000000f350c00000000000006eb7d50e04d) * 2^8640) (fun _ => .leaf)

def tree897 : Book := .node ((0xfc07b0000000000003e73f2757417) + (0x10ea5e0000000000000e753a1fa399) * 2^1728 + (0x15d2e1fffffffffffffc1aa17027c6) * 2^4608 + (0x15026dffffffffffffef7fdf31aee2) * 2^9216) (fun _ => .leaf)

def tree898 : Book := .node ((0x7ad6de0000000000001e5a5014a235) + (0x2cf61b0000000000000000008d2875) * 2^1728 + (0x3637aaffffffffffffffffff84a719) * 2^4608 + (-0x7a7f70000000000001915acb6f074) * 2^9792) (fun _ => .leaf)

def tree899 : Book := .node ((0x10bed33376e4ffffffffffffd96b28cf8a0ffffffffffffe9ac31fef345100000000000249a15c4f7276) + (-0x1d29812f44efffffffffffff27991ab36900000000000000f4811a69faaffffffffffffee3f89165599) * 2^1728 + (0x6bcdeecf8d4000000000000321cd217cae3ffffffffffff93732b80d823ffffffffffffd2e5fd7023e2) * 2^5184) (fun _ => .leaf)

def tree900 : Book := .node ((0x3a7e35673d100000000000047fa61f9e7a7fffffffffffe4210f2191fdb000000000001bf00ef63834d) + (-0x55a3e4fffffffffffffe1fb5e34803fffffffffffff2d79c5affd6fffffffffffffb1aafebbf9d) * 2^1728 + (0xd7cdf7000000000000086aee0a27230000000000000cf95e2a2542ffffffffffffd8e612d92321) * 2^5184 + (-0x323ec7f4569ffffffffffffeef16a65cf01ffffffffffffdf47fe84e0ce000000000000432e8b8edc4a) * 2^5760) (fun _ => .leaf)

def tree901 : Book := .node ((0xe656030000000000003c7a6306a87efffffffffffef9f29ecb26e3000000000000de4f8172dbae) + (-0x25410400000000000000000024bddaffffffffffffee352dbcc86ffffffffffffff5bebfb46f69) * 2^1728 + (0xb68ed0000000000000000001db90c0000000000001c98d9fa33ebffffffffffffe58da2e39d80) * 2^5184 + (-0x3ce43e0000000000000c9d55148967ffffffffffffb40ea5a3f2c40000000000003c79f5ba057c) * 2^6336) (fun _ => .leaf)


end Island
end Packed
end Engine
end Desk
end Scope
end Rosser
end Lift
end Profile

end Conjectures.QuadraticPrimes.MarkedCofactor

end
