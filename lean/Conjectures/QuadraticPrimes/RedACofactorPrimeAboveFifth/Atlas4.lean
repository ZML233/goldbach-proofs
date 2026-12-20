import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Atlas3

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
def tree1162 : Book := .node ((0x50b9449f67fffffffffffffe6d0a32bb0100000000000002ace4a3084effffffffffffb9a83ba3831c00000000000186f1d2bc1d42fffffffffffec8f801ff57ec) + (-0x50b93d1cbcfffffffffffffaea89afcc8a000000000000172f3b3a1298ffffffffffffd983b6f1bfaf00000000000003cfe044369f0000000000002cd19f30a7bb) * 2^1728 + (0x2a0454a1ccfffffffffffffab38891c38a000000000000202acd876cbdffffffffffffb59a5ae2bd7d0000000000000b237438d3a40000000000005cfacfec5fab) * 2^6336) (fun i => match i with
    | 11 => tree913
    | 12 => tree914
    | 13 => tree915
    | 14 => tree916
    | _ => .leaf)

def tree1163 : Book := .node ((-0x926cac400dfffffffffffff14d8e50b99d00000000000049083220ff5effffffffffffc76481f3055bfffffffffffeb8c110e8ce240000000000013707fe00a814) + (0x1dc5571461fffffffffffffe193d164c85000000000000075f21a0d86ffffffffffffff7cc41d347ed00000000000012953ef58461ffffffffffffd32e60cf5845) * 2^1728 + (0x8f8e764424fffffffffffff4f71cce7084000000000000379fac1366c6ffffffffffff95006cc590b8000000000000175f6e9be4320000000000005cfacfec5fab) * 2^6336) (fun i => match i with
    | 11 => tree913
    | 12 => tree914
    | 13 => tree915
    | 14 => tree916
    | _ => .leaf)

def tree1164 : Book := .node ((0x2fb51e3d66dffffffffffffdb02aacabe5d0000000000009c0b7bb98f2dfffffffffffeceed8b6d95d9000000000001925c826600e5ffffffffffff66cffb9c6ea9) + (0x38d7640348fffffffffffffdc19def51a800000000000006f8a417d475fffffffffffff6c2476a92ad00000000000011ae72c5aaf9ffffffffffffd76b12fe8206) * 2^1728 + (0x21d6be962e00000000000001ba3bb468a6ffffffffffffe54e2e424d5e000000000000568210c675d6ffffffffffff8e827acdb64700000000000038cb865c7191) * 2^6912) (fun i => match i with
    | 12 => tree917
    | 13 => tree918
    | _ => .leaf)

def tree1165 : Book := .node ((0xdc6f177f7afffffffffffff63152cf0bb20000000000002a5473a5d84cffffffffffff8a228528d2890000000000012febf0f93b3bffffffffffff66cffb9c6ea9) + (-0xa16044d7fcfffffffffffffa3fe61fd04000000000000011036fb185a0ffffffffffffee5b358b4a0bfffffffffffff5e091662dac0000000000002894ed017dfa) * 2^1728 + (0xf2aa6a5b40fffffffffffff3f04fe943610000000000002be4c4f94019ffffffffffffcc2f4e3f78adffffffffffffea14fda6323400000000000038cb865c7191) * 2^6912) (fun i => match i with
    | 12 => tree917
    | 13 => tree918
    | _ => .leaf)

def tree1166 : Book := .node ((0x51db2dc559fffffffffffffc58f948482f000000000000043bed52c5dcfffffffffffffe66557a09350000000000007a4f26b1d34fffffffffffffcb8d1efad407) + (-0x51db2b7a0efffffffffffffc58f93e432d0000000000000e226a4aa3e5ffffffffffffec33844bbb35fffffffffffffb54e26186050000000000002a6e6e9681ad) * 2^1728 + (0xa7f5d00000000000003a706caba5bffffffffffffe2cbf3c912da000000000000458dff86c0a7ffffffffffffc0a8990a5f9100000000000011eccf01e997) * 2^7488) (fun _ => .leaf)

def tree1167 : Book := .node ((0x1f20051dd25ffffffffffffedbed7f750ac000000000000328ba5bda307ffffffffffffc3ff196b3d4c000000000000984222604296ffffffffffffcb8d1efad407) + (0x10dd1fcd73fffffffffffffeedcdee9eef000000000000049a96fea790fffffffffffff82f74a7bf880000000000001369e6a18f60ffffffffffffd59191697e53) * 2^1728 + (-0xefc11a43c7fffffffffffff317433307d700000000000038dac8649a0fffffffffffffa294d0a60a600000000000003e3c07b8f93bffffffffffffee1330fe1669) * 2^7488) (fun _ => .leaf)

def tree1168 : Book := .node ((0x8fb14a8a840000000000000094571dd31cffffffffffffdd41183cd09100000000000059c1d162f2e80000000000002f9eeba0e10affffffffffffdb161564e1ff) + (0xa2d5f1fdeffffffffffffff6ba9f155eb0000000000000485c61e6dcdfffffffffffff219965a04dd0000000000001814651f6669ffffffffffffd73ac2678aad) * 2^1728 + (-0x5474bf6576fffffffffffffc1ed32efc460000000000000ba1e0b2a24bfffffffffffffb27c3366d23fffffffffffffb098d0c21410000000000000038b0109090) * 2^8064) (fun _ => .leaf)

def tree1169 : Book := .node ((0xc52312ca7efffffffffffffbc5c820e41dfffffffffffff93721bb3167000000000000204b81e6bfc20000000000005ce2571ba549ffffffffffffdb161564e1ff) + (-0x37aa1a3673fffffffffffffd13ccb325970000000000000b8e35cc3afefffffffffffff20f25bdeed8fffffffffffff6240120546600000000000028c53d987553) * 2^1728 + (-0x17b6d65326fffffffffffffe941b8abb81000000000000034beba40da70000000000000496c66c87d1fffffffffffffa9a9b567dbe0000000000000038b0109090) * 2^8064) (fun _ => .leaf)

def tree1170 : Book := .node ((0x88e86c6ec93ffffffffffffc4ad9340cef100000000000069d555e2b4550000000000002ee72d3814dbffffffffffffddf836b9e044) + (0x18fd8c49daffffffffffffff633e206c60fffffffffffffc42f7e2d5e400000000000017d7eef3bf65ffffffffffffd2d9eabc40b1) * 2^1728 + (-0x2138bb996a5ffffffffffffeb166fbddabf00000000000036c141f6c4f1ffffffffffffd72fbcbdee9000000000000004dffc79aafc) * 2^8640) (fun _ => .leaf)

def tree1171 : Book := .node ((0x64fc0857321ffffffffffffd0329e7283ca00000000000056283377acf300000000000044a307307e02ffffffffffffddf836b9e044) + (-0x19714d03f49fffffffffffff1fab86c4a2d00000000000024a32a4d55b4ffffffffffffd75efa73ebce0000000000002d261543bf4f) * 2^1728 + (-0x35ccc726112ffffffffffffe282b7e75814000000000000439272309a9effffffffffffd913846cb0c700000000000004dffc79aafc) * 2^8640) (fun _ => .leaf)

def tree1172 : Book := .node ((0x19defe638d20000000000000000001d255dffffffffffffd940850d247800000000000091ab1df73697ffffffffffffd626bf412bea) + (-0xf3fdfb1e7d00000000000000000006b671fffffffffffff186be244f6100000000000002ba1da34efe00000000000028ca382f05e8) * 2^1728 + (-0xa9f1e8e45c0000000000000000000660ddfffffffffffff01e51f38ec600000000000010d3b39abafefffffffffffffcba4b3516d0) * 2^9216) (fun _ => .leaf)

def tree1173 : Book := .node ((0xf16b814ab7fffffffffffffda97b9fbb48ffffffffffffef58d6822d130000000000007c4bb1bf779bffffffffffffd626bf412bea) + (-0xf16b255d84fffffffffffffb1a9f82e63700000000000006acad4c8071ffffffffffffed276a94382200000000000028ca382f05e8) * 2^1728 + (0x1275ee77521fffffffffffff6ea61339b530000000000001b94b81fe111ffffffffffffebfd07c471180000000000000345b4cae930) * 2^9216) (fun _ => .leaf)

def tree1174 : Book := .node ((0x9d9eefcc7000000000000000000130684dfffffffffffff19c068b9513000000000000731883777016ffffffffffffda1bc12b798f) + (-0x9088073657000000000000000000cba6c2fffffffffffffb43cfa2b9d4ffffffffffffe9644b227e6100000000000029b2ec0b14f2) * 2^1728 + (-0xd16e46a290000000000000000004dbd12000000000000012a05370f40ffffffffffffea3447d44268fffffffffffffed3d9b6c701) * 2^9792) (fun _ => .leaf)

def tree1175 : Book := .node ((0x2b6a6a0000000000000341a3e546e7fffffffffffff22406b8dbf50000000000006c0163e205e7ffffffffffffda1bc12b798f) + (0x1c84636933bfffffffffffff23a64a7ad20000000000000203d46b1422100000000000005df62f1dcb8ffffffffffffd64d13f4eb0e) * 2^1728 + (0x1614a923214fffffffffffff1f49902ccda00000000000028e30dcdb4e7fffffffffffff3efc6138d16000000000000012c264938ff) * 2^9792) (fun _ => .leaf)

def tree1176 : Book := .node ((0x234307fffffffffffffdf6411f4da300000000000077e978c612d4ffffffffffffd49d07a18c5f) + (0x4a6d24ebddfffffffffffff546a410eb0e0000000000003a251a9271dbffffffffffffd6fc072e9e2b) * 2^1728 + (0x3fd5a7663d5ffffffffffffe7377ffe2433000000000000270d3e32b01f0000000000001d06fdd9df71) * 2^10368) (fun _ => .leaf)

def tree1177 : Book := .node ((-0x7e0f835f1ccffffffffffffddb52232c661ffffffffffffaa8691d2b5940000000000002b62f85e73a1) + (0x981124106efffffffffffffd46f4cdf1cc000000000000054a45b04b807ffffffffffffd6fc072e9e2b) * 2^1728 + (-0x7df9ac94400000000000007d2217efdc4ffffffffffffe652a0b8c680ffffffffffffe2f90226208f) * 2^10368) (fun _ => .leaf)

def tree1178 : Book := .node ((0x3dfcb4b00000000000000000090bbfd0000000000007f0844ecb30cffffffffffffed2c7800b06b) + (0xfed0000000000000000000044ec4000000000000193d2c7b866c00000000000006bec116944a) * 2^1728 + (-0x3de023c000000000000000000899db5fffffffffffffc25c45c3ad3ffffffffffffdd3a577207c5) * 2^10944) (fun _ => .leaf)

def tree1179 : Book := .node ((-0x576ee853eb0ffffffffffffea42fb8c18e0ffffffffffff8c4d8a9d631600000000000012d387ff4f95) + (0x576eeaf3117fffffffffffff191f32230bd000000000000200aae7dac1800000000000006bec116944a) * 2^1728 + (0x576ee979a19ffffffffffffdd9105fe644a00000000000033d9e51c070000000000000022c5a88df83b) * 2^10944) (fun _ => .leaf)

def tree1180 : Book := .node ((0x2274c0000000000000000000ba71500000000000087ccc86dcb280000000000000dfb0a094244) + (0x1f491700000000000003fe639bf2c50000000000000b6b26255b7c00000000000019c2828bf15d) * 2^1728 + (-0x99dd00000000000000000003d76300000000000013eeb404db77ffffffffffffb19f8c8e59f4) * 2^11520) (fun _ => .leaf)

def tree1181 : Book := .node ((0x26c9d3fffffffffffff6ca90b65351000000000000a129f04e7bfb0000000000000dfb0a094244) + (0x466323acfe2fffffffffffff650791975550000000000001a0cd87f771500000000000019c2828bf15d) * 2^1728 + (-0xac83e00000000000000f7d3bbe4aa00000000000010fc578c73c6ffffffffffffb19f8c8e59f4) * 2^11520) (fun _ => .leaf)

def tree1182 : Book := .node ((0x3cb2e958d760000000000006e0b2c97d1b100000000000060fa9ffcf022) + (0x1329ef0000000000000c8bd7a0599200000000000025b1eca276eb) * 2^1728 + (-0x3cb2e89c1a30000000000001b79d5d8b6c0ffffffffffffb7ed9cde12c5) * 2^12096) (fun _ => .leaf)

def tree1183 : Book := .node ((-0x6e2385abcccffffffffffff74f841ae93dbffffffffffff9f0560030fde) + (0x5ba4b2f18ee0000000000000b780dd2a93f00000000000025b1eca276eb) * 2^1728 + (0x279c22db0d6ffffffffffffdf04f625d54b00000000000048126321ed3b) * 2^12096) (fun _ => .leaf)

def tree1184 : Book := .node ((0x86ea1b00000000000051d43f57416b000000000000aa6b0e0301ed) + (-0x1890eefffffffffffff7ba60ba8c97ffffffffffffd59b11c4b31f) * 2^1728 + (-0x6817510000000000002b7e6de056ddffffffffffffc3d5b1a6a277) * 2^12672) (fun _ => .leaf)

def tree1185 : Book := .node ((-0xbae2301466ffffffffffff9a26cb3007feffffffffffff5594f1fcfe13) + (0xbae2866aa30000000000000ae79c2af0bc0000000000002a64ee3b4ce1) * 2^1728 + (0xbae2354766ffffffffffffd142e794f5230000000000003c2a4e595d89) * 2^12672) (fun _ => .leaf)

def tree1186 : Book := .node ((0x3a01b5778b10000000000001edcf13e12a1000000000000e8e274b27fe7) + (-0x171fa00000000000000000005a6b1ffffffffffffd1885c784149) * 2^1728 + (-0x3a01b501fdf0000000000001edcf1306eecfffffffffffff05ab9333a99) * 2^13248) (fun _ => .leaf)

def tree1187 : Book := .node ((0xfcbbe0000000000003531b109f5b8000000000000e8e274b27fe7) + (0x17ad000000000000003505e8b76190000000000002e77a387beb7) * 2^1728 + (-0x7727e000000000000267dd86bf59dfffffffffffff05ab9333a99) * 2^13248) (fun _ => .leaf)

def tree1188 : Book := .node ((0x26378000000000000f8cddaa10d67) + (-0x13e4ffffffffffffdaddb5be8981) * 2^1728 + (-0xff980000000000002d9925ca01ff) * 2^13824) (fun _ => .leaf)

def tree1189 : Book := .node ((0xde547925905000000000000f8cddaa10d67) + (0x1ff3f48fead00000000000025224a41767f) * 2^1728 + (-0xff944d99cc00000000000002d9925ca01ff) * 2^13824) (fun _ => .leaf)

def tree1190 : Book := .node ((0x1f745000000000000cb053ea5b24c) + (0x2e385000000000000159f92b636e8) * 2^1728 + (-0x5fa500000000000049b4abc066ce) * 2^14400) (fun _ => .leaf)

def tree1191 : Book := .node ((-0x1fc8fd4cf68ffffffffffff34fac15a4db4) + (0x1fc8fdc3aaa000000000000159f92b636e8) * 2^1728 + (0x3742f7fbdd0ffffffffffffb64b543f9932) * 2^14400) (fun _ => .leaf)

def tree1192 : Book := .node ((-0x9796542f67bffffffffffff8da0fdcba2a90000000000018bb50f60039dfffffffffffe41cde4cdaaba000000000000cad4e7b3d65e0000000000000fc41c8dddc0) + (-0x4b3a2779505ffffffffffffd663569f1d2a0000000000005ad068b4c277ffffffffffffc7547d4541a200000000000049faad7ff71fffffffffffffed796b757e00) * 2^2304) (fun i => match i with
    | 4 => tree919
    | 5 => tree920
    | 6 => tree921
    | 7 => tree922
    | 8 => tree923
    | 9 => tree924
    | 10 => tree925
    | 11 => tree926
    | 12 => tree927
    | 13 => tree928
    | 14 => tree929
    | 15 => tree930
    | 16 => tree931
    | 17 => tree932
    | 18 => tree933
    | 19 => tree934
    | 20 => tree935
    | _ => .leaf)

def tree1193 : Book := .node ((-0x6ab60916949ffffffffffffa853ca1545ba000000000001341c0686033cfffffffffffeba8da72ac8e00000000000009304d7943f5a0000000000000fc41c8dddc0) + (-0x53ff34fd3d3ffffffffffffd6e3b8b1bec800000000000047a4358bbaa9fffffffffffffcc81fef5b040000000000001f0ebb8d7661ffffffffffffed796b757e00) * 2^2304) (fun i => match i with
    | 4 => tree919
    | 5 => tree920
    | 6 => tree921
    | 7 => tree922
    | 8 => tree923
    | 9 => tree924
    | 10 => tree925
    | 11 => tree926
    | 12 => tree927
    | 13 => tree928
    | 14 => tree929
    | 15 => tree930
    | 16 => tree931
    | 17 => tree932
    | 18 => tree933
    | 19 => tree934
    | 20 => tree935
    | _ => .leaf)

def tree1194 : Book := .node ((-0x6532bf4e762ffffffffffffc509725a5cf900000000000065600ea5e4f00000000000003d11e130d9fe0000000000005364f71c5694ffffffffffffc623e3909920) + (-0x2815b8eb830ffffffffffffeab4ee426a1e0000000000003aaffef96450ffffffffffffa9af975bc30a00000000000051f18fa2e11500000000000007f57abe2a98) * 2^2304 + (-0x17d76ea853ffffffffffffffc46149fc554ffffffffffffe7aae948f59b00000000000030c2064c859cfffffffffffffac42ea08aab000000000000209b2482c3bb) * 2^2880) (fun i => match i with
    | 5 => tree936
    | 6 => tree937
    | 7 => tree938
    | 8 => tree939
    | 9 => tree940
    | 10 => tree941
    | 11 => tree942
    | 12 => tree943
    | 13 => tree944
    | 14 => tree945
    | 15 => tree946
    | 16 => tree947
    | 17 => tree948
    | 18 => tree949
    | 19 => tree950
    | _ => .leaf)

def tree1195 : Book := .node ((-0x5f631d8546fffffffffffffc26c5f10700e0000000000007edee17049750000000000000ec8300a2fa60000000000006a397f8f3253ffffffffffffc623e3909920) + (-0x29fb3fd3499ffffffffffffee33096ff44e00000000000021450bd0164affffffffffffddc18a92e03a00000000000032c51b294ada00000000000007f57abe2a98) * 2^2304 + (-0x14bd3a21629fffffffffffffe8007dc8efbffffffffffffdee9556dd7210000000000003a48d38830c8fffffffffffffb0c99d92267000000000000209b2482c3bb) * 2^2880) (fun i => match i with
    | 5 => tree936
    | 6 => tree937
    | 7 => tree938
    | 8 => tree939
    | 9 => tree940
    | 10 => tree941
    | 11 => tree942
    | 12 => tree943
    | 13 => tree944
    | 14 => tree945
    | 15 => tree946
    | 16 => tree947
    | 17 => tree948
    | 18 => tree949
    | 19 => tree950
    | _ => .leaf)

def tree1196 : Book := .node ((0x1238ea3830cffffffffffffd381629e8b3c000000000001491c5c6a2ae4fffffffffffd9fb2543a08cafffffffffffff8bf3bbfeaaa0000000000000c8675f61650) + (0x5259e6760bfffffffffffffa6e9fe284ee00000000000011fa8dd0956a0000000000000427795e28ccffffffffffffe3f1829a4fc5ffffffffffffebd98472ea8a) * 2^2304 + (0x320dbcc4e72ffffffffffffd54e5546ee300000000000009990d012dd35ffffffffffff739dd3cb4dd30000000000000891131cadafffffffffffffc98790ac0718) * 2^3456) (fun i => match i with
    | 6 => tree951
    | 7 => tree952
    | 8 => tree953
    | 9 => tree954
    | 10 => tree955
    | 11 => tree956
    | 12 => tree957
    | 13 => tree958
    | 14 => tree959
    | 15 => tree960
    | 16 => tree961
    | 17 => tree962
    | 18 => tree963
    | 19 => tree964
    | _ => .leaf)

def tree1197 : Book := .node ((0x9528610ddeffffffffffffdb9ea008a0330000000000012db3a7442e99fffffffffffdb7c662aec7bdfffffffffffff2844c2831300000000000000c8675f61650) + (-0xa586b7a17dfffffffffffffd07f8c64d1c00000000000008c4cacd48aeffffffffffffda08e62827ad0000000000002ae4389564a200000000000014267b8d1576) * 2^2304 + (0x2cbf32ec643ffffffffffffd9d70356814800000000000088aceb51d300ffffffffffff8ab1a5c734efffffffffffffffedaa7aec3fffffffffffffc98790ac0718) * 2^3456) (fun i => match i with
    | 6 => tree951
    | 7 => tree952
    | 8 => tree953
    | 9 => tree954
    | 10 => tree955
    | 11 => tree956
    | 12 => tree957
    | 13 => tree958
    | 14 => tree959
    | 15 => tree960
    | 16 => tree961
    | 17 => tree962
    | 18 => tree963
    | 19 => tree964
    | _ => .leaf)

def tree1198 : Book := .node ((0x312fb45086effffffffffffbf4f9204f16500000000000140a475966948fffffffffffee9dc923fb1c8fffffffffffe426aba6691f7fffffffffffff5e1686c5994) + (0xbe51ea20b4fffffffffffff5ade372d0280000000000001e0e4d154177fffffffffffff5b9c080e68cfffffffffffffc4b829f0a32ffffffffffffdfeeb932bf54) * 2^2304 + (0x1c4cbaefdc1ffffffffffffebfc9ce843bf0000000000001c12babc2ca2000000000000640e23f30407ffffffffffff9f766abd93afffffffffffffbe12ae3c7d9b) * 2^4032) (fun i => match i with
    | 7 => tree965
    | 8 => tree966
    | 9 => tree967
    | 10 => tree968
    | 11 => tree969
    | 12 => tree970
    | 13 => tree971
    | 14 => tree972
    | 15 => tree973
    | 16 => tree974
    | 17 => tree975
    | 18 => tree976
    | 19 => tree977
    | _ => .leaf)

def tree1199 : Book := .node ((0x4a4524a2d25ffffffffffffa78521da38fb000000000001b6ab1e459de4fffffffffffe03a2af40cba9fffffffffffecac83a917f35fffffffffffff5e1686c5994) + (0x137ea3773e3fffffffffffff2d34cbbba0c0000000000002125e1f0e89afffffffffffffc4e6a60620dfffffffffffff0fb37256a8affffffffffffdfeeb932bf54) * 2^2304 + (0xd8b0faced3fffffffffffff5d2e8e09870fffffffffffff8213504a50c0000000000009a8e228e983affffffffffff85b5ed5e569affffffffffffbe12ae3c7d9b) * 2^4032) (fun i => match i with
    | 7 => tree965
    | 8 => tree966
    | 9 => tree967
    | 10 => tree968
    | 11 => tree969
    | 12 => tree970
    | 13 => tree971
    | 14 => tree972
    | 15 => tree973
    | 16 => tree974
    | 17 => tree975
    | 18 => tree976
    | 19 => tree977
    | _ => .leaf)

def tree1200 : Book := .node ((0x2059270eefeffffffffffffde1b5d5fd8c000000000000036b86a43e3ed000000000001cb21e7085ed2fffffffffffc56e018725c31ffffffffffff98b71bcfaf68) + (-0xc2e6537195fffffffffffff7c0b10ea6c000000000000022ac9c70be21ffffffffffffcf0fef8dff75ffffffffffffe7feb1f6e1f50000000000003f33f6be6573) * 2^2304 + (0xbada08f5b500000000000005423a99dfaaffffffffffffa4f7667b70c7000000000000cb66425780e40000000000004ad1a0060f65ffffffffffff6797c0359265) * 2^4608) (fun i => match i with
    | 8 => tree978
    | 9 => tree979
    | 10 => tree980
    | 11 => tree981
    | 12 => tree982
    | 13 => tree983
    | 14 => tree984
    | 15 => tree985
    | 16 => tree986
    | _ => .leaf)

def tree1201 : Book := .node ((0x149fbc84b0fffffffffffffe61d54f31a12000000000000205e63ae30d6000000000001da1d18b84d59fffffffffffc5465dcca673dffffffffffff98b71bcfaf68) + (-0x9408b312e7fffffffffffffba2597c6aea00000000000011ebe41a8655ffffffffffffe72e38129b86ffffffffffffdd543ef94eb70000000000003f33f6be6573) * 2^2304 + (0xcf2bcb83dd00000000000003b69aad61cfffffffffffffab7fcb4e188a000000000000c7eb8bed4baf00000000000047836e3fded2ffffffffffff6797c0359265) * 2^4608) (fun i => match i with
    | 8 => tree978
    | 9 => tree979
    | 10 => tree980
    | 11 => tree981
    | 12 => tree982
    | 13 => tree983
    | 14 => tree984
    | 15 => tree985
    | 16 => tree986
    | _ => .leaf)

def tree1202 : Book := .node ((0x393c7a14606ffffffffffffdf09becd559e0000000000001c39f17f27b5000000000000ff3f02afe370ffffffffffffa11de9068810fffffffffffde9218ea13d55) + (0x1746e132086fffffffffffff19616cb7ace0000000000002f36d5711a87ffffffffffffb3e69837d0e600000000000054eb6d085efcffffffffffffd01cd70386c8) * 2^2304 + (-0x9d71f6bdeafffffffffffff4306dac8fa600000000000027bf500832e100000000000049060ff7ef8cfffffffffffed49816db5f41000000000000245bbd7b4acb) * 2^5184) (fun i => match i with
    | 9 => tree987
    | 10 => tree988
    | 11 => tree989
    | 12 => tree990
    | 13 => tree991
    | 14 => tree992
    | 15 => tree993
    | _ => .leaf)

def tree1203 : Book := .node ((0x399c44b0e0bffffffffffffdbab79c5a8c40000000000002eb3769be1d1000000000000e40579a2bc26ffffffffffffa801b8ec4835fffffffffffde9218ea13d55) + (0x16771b85c49fffffffffffff132b2df2c9f00000000000031757b55ad06ffffffffffffb3d9e054677e000000000000522a1c256404ffffffffffffd01cd70386c8) * 2^2304 + (0xc5a9bb3580fffffffffffffa7842ab34dd000000000000202ce4f8786dffffffffffff3f79ea33df7b00000000000170f141e52560ffffffffffffdba44284b535) * 2^5184) (fun i => match i with
    | 9 => tree987
    | 10 => tree988
    | 11 => tree989
    | 12 => tree990
    | 13 => tree991
    | 14 => tree992
    | 15 => tree993
    | _ => .leaf)

def tree1204 : Book := .node ((0x57c8b26a8b0000000000000808bb766d32ffffffffffffa2824f6f3133000000000000cfe238211c36000000000000faf66698b49dfffffffffffe16d2a4eb5cbe) + (0x1e50d6e00000000000001d177a4e960ffffffffffffeda70ef7355400000000000029f013b7959dfffffffffffff7908f61650cffffffffffffe823dafded6e) * 2^2304 + (-0x57c8a68f93fffffffffffffdcf9ccdb679fffffffffffff0a137c68aa600000000000071fbc5e9fbc2ffffffffffff8b8a02c2235affffffffffff8abe301fe787) * 2^5760) (fun i => match i with
    | 10 => tree994
    | 11 => tree995
    | 12 => tree996
    | 13 => tree997
    | 14 => tree998
    | _ => .leaf)

def tree1205 : Book := .node ((0x23dbb8037a4fffffffffffff4a0ae9c3896ffffffffffffe84c2b7ee3940000000000006b676315491b0000000000012cf87c164cd2fffffffffffe16d2a4eb5cbe) + (0x12d82d6a835fffffffffffff2bd499959aa00000000000027ef0a625cc5ffffffffffffda1ff7418d57000000000000163bc6352d0dffffffffffffe823dafded6e) * 2^2304 + (-0x98d28fdcc5fffffffffffff9ca1935908100000000000002ad0864c13500000000000058765df36a0dffffffffffff908783ec1658ffffffffffff8abe301fe787) * 2^5760) (fun i => match i with
    | 10 => tree994
    | 11 => tree995
    | 12 => tree996
    | 13 => tree997
    | 14 => tree998
    | _ => .leaf)

def tree1206 : Book := .node ((0x3a91e9a044fffffffffffffd067f68298c0000000000000c4cbe4d8d85ffffffffffffb031d32b0b1f00000000000167ddfcf773a7ffffffffffff27376e991cf2) + (-0x3a91b70d9ffffffffffffffa14139eb1e10000000000002265fcfaeebfffffffffffffbfca355b1b3000000000000010362583cd830000000000001a6abf5779f2) * 2^2304 + (0x73c88b3b96fffffffffffff955e77dbac8000000000000234b99959a5fffffffffffffb3cb7d551ff900000000000006d283a427e700000000000061ed9fb5935d) * 2^6336) (fun i => match i with
    | 11 => tree999
    | 12 => tree1000
    | 13 => tree1001
    | _ => .leaf)

def tree1207 : Book := .node ((-0x1a35aafdde4ffffffffffffedb04250e24400000000000042a5cd73dc7cffffffffffffde5f9e1500a8fffffffffffec795871e73be000000000000d8c89166e30e) + (0x24e87360a9fffffffffffffe84c19eb23c70000000000004b492ffe8db2ffffffffffffa62d5465c42800000000000033a387ad7b11ffffffffffffe59540a8860e) * 2^2304 + (0x169c5e630ecffffffffffffefd44f0eebf700000000000041863987e658ffffffffffff92798a7390700000000000001032d429a75300000000000061ed9fb5935d) * 2^6336) (fun i => match i with
    | 11 => tree999
    | 12 => tree1000
    | 13 => tree1001
    | _ => .leaf)

def tree1208 : Book := .node ((0x209cafffffffffffffb505dde370d00000000000020a98f0aa985ffffffffffff932fdf3fc32700000000000103bf0d1c981effffffffffffc73256436afa) + (0x7e2300000000000004afa229009effffffffffffe0af269811900000000000003be40e45c027fffffffffffff1061186256fffffffffffffeb3da419a026) * 2^2304 + (-0x9accfffffffffffffb505dd85d44000000000000239cb46787edffffffffffffa4e33b3c86930000000000006a0f54331a61ffffffffffffc744d4ad78cc) * 2^6912) (fun i => match i with
    | 12 => tree1002
    | _ => .leaf)

def tree1209 : Book := .node ((0xc6a4ce36fcfffffffffffff4aef4ecfc4b000000000000359278697961ffffffffffff75e23992e66b0000000000011c5fc24cb379ffffffffffffc73256436afa) + (0x19952352df1ffffffffffffefb86449cc8c00000000000033dc1c158219ffffffffffffc1a75619e26700000000000028d51d8eaa42ffffffffffffeb3da419a026) * 2^2304 + (0x15df1f59c21fffffffffffff1750a8f5c6c00000000000033cb626bef50ffffffffffffc20139854c62ffffffffffffedb8d698099f00000000000038bb2b528734) * 2^6912) (fun i => match i with
    | 12 => tree1002
    | _ => .leaf)

def tree1210 : Book := .node ((0x1b37f0000000000000000000243296fffffffffffff7a4c53bca55000000000000181b9c36629f0000000000004b94decc72790000000000002374d218e95b) + (0x27a9f000000000000000000041be6fffffffffffffde56f1708a80000000000000632e7c75edb000000000000094b07b6626afffffffffffff0145328d097) * 2^2304 + (-0x11e320ffffffffffffffffffff841f00000000000003e8f5e6641fffffffffffffeb71aaf7e82300000000000023f3d1f8ab7affffffffffffe97bc1778b1b) * 2^7488) (fun _ => .leaf)

def tree1211 : Book := .node ((0x1f319f0b1b8ffffffffffffe99bcd6ba1050000000000004ee875ed7f88ffffffffffff8bd65ea5ecf3000000000000a0d71e700eb40000000000002374d218e95b) + (0x1b22ffed54effffffffffffef4eac7c9c8300000000000031c0d4572783ffffffffffffcde672bf846f00000000000019b5f34db039fffffffffffff0145328d097) * 2^2304 + (-0xc526fff6b4fffffffffffff746fedb176800000000000021553f0aaa8affffffffffffc58e4a2c49ba00000000000031dbc30f5618ffffffffffffe97bc1778b1b) * 2^7488) (fun _ => .leaf)

def tree1212 : Book := .node ((0x2f4a76eb97affffffffffffe68fa965069b0000000000003cb8f796efcf0000000000001f9b9810901f00000000000039672f771cb8) + (0x1e82af3c4cefffffffffffff3850be649270000000000001969f18771d2000000000000002b47e37420ffffffffffffed69480a0e0a) * 2^2304 + (0x27a2b0875c9ffffffffffffee0f1d39dae100000000000026c2bc3c838dffffffffffffeb06dab5a7050000000000000060e6659e78) * 2^8064) (fun _ => .leaf)

def tree1213 : Book := .node ((-0x16dd9641402fffffffffffffa29f44aa545000000000000089e6dcc4306ffffffffffffa56d42280321ffffffffffffc698d088e348) + (-0x30c4338cd2ffffffffffffff45d803979ac00000000000007dad7652b0afffffffffffff4e04543f5660000000000001296b7f5f1f6) * 2^2304 + (-0xc84ad60954fffffffffffffac68fa6dfaf0000000000000838168a8935fffffffffffffde3a0b0a753ffffffffffffff9f199a6188) * 2^8064) (fun _ => .leaf)

def tree1214 : Book := .node ((0x2e77efffffffffffffe7f8f804d4f000000000000057b5d6cdfeb0000000000003f7db2f8d27d0000000000003a1a1cbb6da9) + (-0x1a3d8fffffffffffffe7f8f7b851500000000000007d6e4b3b40fffffffffffffe07f6c5432040000000000001251cf9a2376) * 2^2304 + (0x1b7dc00000000000001807087a1e2fffffffffffff68ecca76a640000000000001a68fcc0815000000000000000ac662b0098) * 2^8640) (fun _ => .leaf)

def tree1215 : Book := .node ((-0x9271357f91fffffffffffffcc7ff5a2063000000000000089f11293ce9ffffffffffffa5163993d65effffffffffffc5e5e3449257) + (0x23449b14b6bffffffffffffef8298cf868d0000000000002712bdf83926fffffffffffff824a4c0705effffffffffffedae3065dc8a) * 2^2304 + (0x1778211a42dfffffffffffff856f5e91bda00000000000011ed7310dd11fffffffffffff7e7d1c70ca600000000000000ac662b0098) * 2^8640) (fun _ => .leaf)

def tree1216 : Book := .node ((0x2446e0000000000000000000c0e540000000000000066d2845d4a0000000000004d71f57dd0b20000000000003f2c0659b891) + (0x4861e64b920000000000000000003293dafffffffffffffab9bb14d6d000000000000020273fa2090affffffffffffecce0ec2aa1e) * 2^2304 + (0x2601ddd000000000000000005026769fffffffffffffec1c15a5f6d00000000000018549efe6b4afffffffffffffab250e86968) * 2^9216) (fun _ => .leaf)

def tree1217 : Book := .node ((0x2e52cbcc91affffffffffffebf17515e547000000000000316b33148ab00000000000002abbe1f06e3f0000000000003f2c0659b891) + (0x20095c7f655fffffffffffff458978b0e3b000000000000150c26f5abc90000000000001118e2ad63b6ffffffffffffecce0ec2aa1e) * 2^2304 + (-0x44b06ab56afffffffffffffcbd13518a9d000000000000087d55c71be9ffffffffffffe1e111519742000000000000054daf179698) * 2^9216) (fun _ => .leaf)

def tree1218 : Book := .node ((0x3e9c397d7ffffffffffffffe8b163f30520000000000006bd1882b4d480000000000002d9c3c7a737d) + (0x4efe14c0ef8ffffffffffffe6b859cd6acc0000000000003abb7964fa2afffffffffffff30f82e74a58) * 2^2304 + (-0x3e99a500a9000000000000058e898b9a6dffffffffffffe05b5d615eabfffffffffffff500b2a9e16d) * 2^9792) (fun _ => .leaf)

def tree1219 : Book := .node ((-0x45b0fc5cc4fffffffffffffeaef50a4b290ffffffffffffa3f9d5697aefffffffffffffd263c3858c83) + (0x8b43ac9a078ffffffffffffda1b55b261e0000000000000467acd1b83c6fffffffffffff30f82e74a58) * 2^2304 + (0x85facebc69bffffffffffffdd189375e47b0000000000003745dddd02a40000000000000aff4d561e93) * 2^9792) (fun _ => .leaf)

def tree1220 : Book := .node ((0xb0389fffffffffffffffffff743320000000000007d895b2ea38700000000000039b9aa805995) + (0x15d8d0000000000000000001ff43a00000000000018eb4627a65f0000000000000e5a914bd122) * 2^2304 + (-0x8917afffffffffffffffffff132f0ffffffffffffffff5082f543ffffffffffffcde9bca1192e) * 2^10368) (fun _ => .leaf)

def tree1221 : Book := .node ((0x1535394a6c2fffffffffffffcf406738fd20000000000008c56d7dc23fe00000000000039b9aa805995) + (0x1eb6707d3c6fffffffffffff94ea6e9e8480000000000001c98cfba0b220000000000000e5a914bd122) * 2^2304 + (-0xf34fe8dc62fffffffffffffc8f9cf4c2d8000000000000016a78a31d9effffffffffffcde9bca1192e) * 2^10368) (fun _ => .leaf)

def tree1222 : Book := .node ((0x4942e0000000000000000000fa41100000000000082a92dc34671000000000000674f77d3b6cf) + (0xd5cb000000000000000000030a3800000000000011c3071f28aa0000000000001eb7b2bcf7e4) * 2^2304 + (-0x2ac2900000000000000000007ee00fffffffffffffeda9ca43506ffffffffffffdd0e47d5b71b) * 2^10944) (fun _ => .leaf)

def tree1223 : Book := .node ((0x8434c000000000000068594c3fec3000000000000831e5d5b89c0000000000000674f77d3b6cf) + (0x9ead7fffffffffffffe0667d1cc430000000000001b32fb7431270000000000001eb7b2bcf7e4) * 2^2304 + (0x292d92ffffffffffffeef9f18578a0000000000000245e0f3ad6b400000000000022f1b82a48e5) * 2^10944) (fun _ => .leaf)

def tree1224 : Book := .node ((0x94664000000000000875702fb1f5d00000000000088456de6b969) + (-0x14573fffffffffffff4ccb4316b00ffffffffffffd1a0e7274ef2) * 2^2304 + (-0x22efb00000000000015b7c00a952fffffffffffffc34872afbffb) * 2^11520) (fun _ => .leaf)

def tree1225 : Book := .node ((-0x71b0217f32bffffffffffff5cf443b2be0bffffffffffff77ba92194697) + (0xa832d417910000000000000f3acf0375480000000000002e5f18d8b10e) * 2^2304 + (0x7af1a43a5cffffffffffffecb4766748ae0000000000003cb78d504005) * 2^11520) (fun _ => .leaf)

def tree1226 : Book := .node ((0x6048900000000000074ad3d56c2d0000000000000c7898819413f) + (0xb94e000000000000046a34f5b35500000000000035e9c06f5f04) * 2^2304 + (-0x108930000000000002bdac1439a5bffffffffffffbdd550012182) * 2^12096) (fun _ => .leaf)

def tree1227 : Book := .node ((-0x2c538668e7dffffffffffff74f9466ce167ffffffffffff387677e6bec1) + (0x2c5386c7884000000000000053626cb23df00000000000035e9c06f5f04) * 2^2304 + (0x2c5386cbd1dffffffffffffd0e3ce41e085000000000000422aaffede7e) * 2^12096) (fun _ => .leaf)

def tree1228 : Book := .node ((0x676b9000000000000469d0b18a9310000000000010c66e4934c1e) + (0x23da70000000000000346655e3a2f0000000000002e03b25fb1a3) * 2^2304 + (0xa849ffffffffffffc4a489864e0d00000000000033eddacbf00a) * 2^12672) (fun _ => .leaf)

def tree1229 : Book := .node ((0xe1f6c0000000000005afa3ffb31f00000000000010c66e4934c1e) + (0x1ba88b00000000000005b9c2eb04e50000000000002e03b25fb1a3) * 2^2304 + (0x264cd02ffffffffffffbeb01747bdb100000000000033eddacbf00a) * 2^12672) (fun _ => .leaf)

def tree1230 : Book := .node ((0x492bfd37de30000000000014378a71cd562) + (-0x20de7ffffffffffffd585cea67fc2) * 2^2304 + (-0x492bfcf7eff0000000000002ed3da15b6ef) * 2^13248) (fun _ => .leaf)

def tree1231 : Book := .node ((0x15aa48ed3e880000000000014378a71cd562) + (0x11271ca39410000000000002a7a3159803e) * 2^2304 + (-0x15253f4068a90000000000002ed3da15b6ef) * 2^13248) (fun _ => .leaf)

def tree1232 : Book := .node ((0x2182000000000000114a11c07d644) + (0x3a1370000000000001b0468a48898) * 2^2304 + (0x15c2affffffffffff9a26f02fc163) * 2^13824) (fun _ => .leaf)

def tree1233 : Book := .node ((0xdde300000000000114a11c07d644) + (0x1ad7770000000000001b0468a48898) * 2^2304 + (0x780aeffffffffffff9a26f02fc163) * 2^13824) (fun _ => .leaf)

def tree1234 : Book := .node ((-0x69fde5a0b60000000000001afd87a25e4afffffffffffefa939705782b000000000001fc9d2a95e40a0000000000005cf605328b92ffffffffffffc78a4bc911e7) + (-0x1ffb515f5e7fffffffffffff443278682d4000000000000240fd6c25dd3ffffffffffff914c96322e2e00000000000037e8a1c4cf0a0000000000005e4195fd49c8) * 2^2880) (fun i => match i with
    | 5 => tree1003
    | 6 => tree1004
    | 7 => tree1005
    | 8 => tree1006
    | 9 => tree1007
    | 10 => tree1008
    | 11 => tree1009
    | 12 => tree1010
    | 13 => tree1011
    | 14 => tree1012
    | 15 => tree1013
    | 16 => tree1014
    | 17 => tree1015
    | 18 => tree1016
    | _ => .leaf)

def tree1235 : Book := .node ((-0x2948926bb8d000000000000057c4d103ac2ffffffffffff47ea286bc5c20000000000019067676582da000000000000923698eaac63ffffffffffffc78a4bc911e7) + (-0x1e5883c1b9bfffffffffffff877f1dd1062000000000000031f0a83ca57ffffffffffffe08f474195f00000000000000175b96e71620000000000005e4195fd49c8) * 2^2880) (fun i => match i with
    | 5 => tree1003
    | 6 => tree1004
    | 7 => tree1005
    | 8 => tree1006
    | 9 => tree1007
    | 10 => tree1008
    | 11 => tree1009
    | 12 => tree1010
    | 13 => tree1011
    | 14 => tree1012
    | 15 => tree1013
    | 16 => tree1014
    | 17 => tree1015
    | 18 => tree1016
    | _ => .leaf)

def tree1236 : Book := .node ((-0x2ff78e007d000000000000149de4967d83ffffffffffff69530c00b59000000000000057c14ade0494000000000001d90d4d78717b00000000000013afc4c7f3a8) + (-0xe249b4bfb6fffffffffffffaa8d62a7cc1000000000000156e044319a0ffffffffffffcb7c422b0cd5fffffffffffffdcfee9998ae00000000000038ccb15124ee) * 2^2880 + (0x11fede1c98dfffffffffffff02aec2cd62b0000000000002f1af8d05e3bfffffffffffff0749a24bc410000000000000d212ad6c9cdffffffffffffbb477775f636) * 2^3456) (fun i => match i with
    | 6 => tree1017
    | 7 => tree1018
    | 8 => tree1019
    | 9 => tree1020
    | 10 => tree1021
    | 11 => tree1022
    | 12 => tree1023
    | 13 => tree1024
    | 14 => tree1025
    | 15 => tree1026
    | 16 => tree1027
    | 17 => tree1028
    | 18 => tree1029
    | _ => .leaf)

def tree1237 : Book := .node ((0x15ff59de5b1ffffffffffffdc328894ef73000000000000cd2cdab696feffffffffffff4c1ead908e5bfffffffffffe5905a6abce81ffffffffffffec503b380c58) + (0x17097f38a6fffffffffffffc11da4012680000000000000e3ddb556a93fffffffffffff885740ba2f300000000000023700df5e6dbffffffffffffc7334eaedb12) * 2^2880 + (0x19fe507bebfffffffffffffe72c8a92fd480000000000005e47e5a45f7effffffffffff966714029feb0000000000004387b5d64cf3ffffffffffffbb477775f636) * 2^3456) (fun i => match i with
    | 6 => tree1017
    | 7 => tree1018
    | 8 => tree1019
    | 9 => tree1020
    | 10 => tree1021
    | 11 => tree1022
    | 12 => tree1023
    | 13 => tree1024
    | 14 => tree1025
    | 15 => tree1026
    | 16 => tree1027
    | 17 => tree1028
    | 18 => tree1029
    | _ => .leaf)

def tree1238 : Book := .node ((-0x6f261ac89500000000000006e9301b01eaffffffffffffe87a1ab88a93fffffffffffee199fa07d5c6000000000002dfe8836915fc0000000000005c29b1192465) + (0xa08f707febfffffffffffff84ced57ca05000000000000188179069510ffffffffffffd46b7bc0f76b000000000000605c4274fdc6ffffffffffffbafcf23a669f) * 2^2880 + (0x21f648f09c4ffffffffffffeca409040d3f00000000000024c9215a82f10000000000000796f6df41240000000000002e2defc1db5effffffffffffa497fead20b6) * 2^4032) (fun i => match i with
    | 7 => tree1030
    | 8 => tree1031
    | 9 => tree1032
    | 10 => tree1033
    | 11 => tree1034
    | 12 => tree1035
    | 13 => tree1036
    | 14 => tree1037
    | 15 => tree1038
    | 16 => tree1039
    | 17 => tree1040
    | 18 => tree1041
    | _ => .leaf)

def tree1239 : Book := .node ((-0x157aea91b58fffffffffffff2ef2c5f1e4100000000000045220ed633bafffffffffffe527cffb8ecc6000000000003267571fa090c0000000000005c29b1192465) + (-0x1b638714448fffffffffffff4564a9f71c00000000000001a2644057adbfffffffffffffddc75fdc1edffffffffffffaac7a6261cc800000000000045030dc59961) * 2^2880 + (0x1b7bd60b499ffffffffffffeacf2a0f2dec0000000000003d14106a1c37ffffffffffffd1f83c3de9110000000000004cd855bc6c15ffffffffffffa497fead20b6) * 2^4032) (fun i => match i with
    | 7 => tree1030
    | 8 => tree1031
    | 9 => tree1032
    | 10 => tree1033
    | 11 => tree1034
    | 12 => tree1035
    | 13 => tree1036
    | 14 => tree1037
    | 15 => tree1038
    | 16 => tree1039
    | 17 => tree1040
    | 18 => tree1041
    | _ => .leaf)

def tree1240 : Book := .node ((0x57b55cf2f72ffffffffffffb55faa6defcd000000000001087f3770e9f7ffffffffffff96a742454bd1ffffffffffff01e7409c539cfffffffffffea873f0f24bed) + (0x356b1876248ffffffffffffda9da9ef468300000000000091051a540029fffffffffffef90431150362000000000000f5febb36d078ffffffffffffb362382aa970) * 2^2880 + (0x12864f65226fffffffffffffeec379fc93cffffffffffffca51cf38a7860000000000008143dfc49a6a000000000000403b38127185ffffffffffffb45c98b4444e) * 2^4608) (fun i => match i with
    | 8 => tree1042
    | 9 => tree1043
    | 10 => tree1044
    | 11 => tree1045
    | 12 => tree1046
    | 13 => tree1047
    | 14 => tree1048
    | 15 => tree1049
    | _ => .leaf)

def tree1241 : Book := .node ((0x197e11d39f4ffffffffffffdf584dc6560e0000000000007432292eaec200000000000063ce335b5480fffffffffffe9d746a8cbe4bfffffffffffea873f0f24bed) + (0x4c8a259fc49ffffffffffffc641d3f984e3000000000000e521bf67cc89fffffffffffe77b8052ae4f000000000000133c2385e1769ffffffffffffb362382aa970) * 2^2880 + (0x343be139ea2ffffffffffffe3b2d6e5c4ee0000000000003892cceb3d34ffffffffffffd8d589eae14a0000000000009579f7cb6d95ffffffffffffb45c98b4444e) * 2^4608) (fun i => match i with
    | 8 => tree1042
    | 9 => tree1043
    | 10 => tree1044
    | 11 => tree1045
    | 12 => tree1046
    | 13 => tree1047
    | 14 => tree1048
    | 15 => tree1049
    | _ => .leaf)

def tree1242 : Book := .node ((0x5304c4c2a9cffffffffffffd03e6e4fa2a7000000000000564c41dba8f60000000000007f63d5ad27cffffffffffffff32402d01acdfffffffffffe2bd871cff08e) + (0x1f7af7153f2fffffffffffff067460cce830000000000001dcf4b32136cfffffffffffff8b44388232cfffffffffffffd775eacb9130000000000000ee934f8b938) * 2^2880 + (-0xe1ff7eb2adfffffffffffff08e554bf75300000000000035ded203216800000000000029b594df5f56ffffffffffff12c02002ff01fffffffffffff4d421b7b34a) * 2^5184) (fun i => match i with
    | 9 => tree1050
    | 10 => tree1051
    | 11 => tree1052
    | 12 => tree1053
    | 13 => tree1054
    | 14 => tree1055
    | _ => .leaf)

def tree1243 : Book := .node ((0x4b41324f869ffffffffffffd23c6dc4f5300000000000005739a73d615b0000000000007a39e6fa05f5fffffffffffff024a9b2a7c6fffffffffffe2bd871cff08e) + (0x16934934a19fffffffffffff44c31b075250000000000001687a7148475fffffffffffffd7235685548fffffffffffffaf5ec60bf480000000000000ee934f8b938) * 2^2880 + (0x4bb0c81597fffffffffffffea48084de8b00000000000012afa7d2c840ffffffffffff5ec0d513c0d900000000000133c3295d2ecb0000000000000b2bde484cb6) * 2^5184) (fun i => match i with
    | 9 => tree1050
    | 10 => tree1051
    | 11 => tree1052
    | 12 => tree1053
    | 13 => tree1054
    | 14 => tree1055
    | _ => .leaf)

def tree1244 : Book := .node ((0x22de8fff245fffffffffffff6b0df890475ffffffffffffd73501523ed10000000000008e70365aad6b000000000000e544d13c4c0efffffffffffe8c6f5137bfcc) + (-0x9d750a1e2dfffffffffffff3986cc790ca000000000000450698e52175ffffffffffff80c59fcdcfc60000000000003fe0adac73c6fffffffffffff7d44afe6160) * 2^2880 + (-0xeff44a1bdffffffffffffffb1bf1a4e8ddffffffffffffeb6192d6c78a00000000000092154ffcb324ffffffffffff6948309d5560ffffffffffff9147ee7a6097) * 2^5760) (fun i => match i with
    | 10 => tree1056
    | 11 => tree1057
    | 12 => tree1058
    | 13 => tree1059
    | _ => .leaf)

def tree1245 : Book := .node ((0x1c6af85a669fffffffffffff7f4428214acffffffffffffdd1e2c619c310000000000007a8187f05c60000000000000f5a8941f6044fffffffffffe8c6f5137bfcc) + (0x2f71dd9af24ffffffffffffe68eed990545000000000000410c95de9cafffffffffffffc69f94ac2af500000000000011993bf4c563000000000000082bb5019ea0) * 2^2880 + (0x1810c87801fffffffffffffaf046734c8600000000000032a67fd72150ffffffffffff49b82a14945e000000000000a92208c5bcff0000000000006eb811859f69) * 2^5760) (fun i => match i with
    | 10 => tree1056
    | 11 => tree1057
    | 12 => tree1058
    | 13 => tree1059
    | _ => .leaf)

def tree1246 : Book := .node ((0x1dc5c6d0b00000000000001a52d80158efffffffffffff593320bae1cffffffffffffd67dbeadec8100000000000123fbe7a00bb7ffffffffffff94a76dc998d5) + (0x2c5be1f00000000000000c7fd1fe04bfffffffffffff90751d53b900000000000000959ec782ef40000000000000766d799934b00000000000007d2d4fa8173) * 2^2880 + (-0x1dc5a205600000000000001a52d73bb6dffffffffffffeaace2d1206800000000000041fa8edd2d1afffffffffffff5f05dcd5bb6ffffffffffff9c4897622ac2) * 2^6336) (fun i => match i with
    | 11 => tree1060
    | 12 => tree1061
    | _ => .leaf)

def tree1247 : Book := .node ((-0x30c30fc339ffffffffffffff2be507ac2dffffffffffffff3965a7a38a0000000000004259a0425717fffffffffffec355b71f2c4d0000000000006b589236672b) + (0x1d3854fccc9fffffffffffff0e8ddb3d90500000000000025fe66f1693affffffffffffdcc772de20510000000000000efc17989ce900000000000007d2d4fa8173) * 2^2880 + (0x30c31986d1fffffffffffff9c5c9e56dd00000000000002832cf7fe9e4ffffffffffffa63080baceca000000000000104b95c8e0d700000000000063b7689dd53e) * 2^6336) (fun i => match i with
    | 11 => tree1060
    | 12 => tree1061
    | _ => .leaf)

def tree1248 : Book := .node ((0x1dbf10000000000000000000cc1cf000000000000066dc1cfe8e8ffffffffffffbbb5c8b6e2ce000000000000cafb0109a8d60000000000002be023b897f5) + (0x3b8aeb000000000000000000350296ffffffffffffff5c60690d5c00000000000004576bdb0fd7fffffffffffff8bdeca3781400000000000017b6e8616fe9) * 2^2880 + (0x23dc00000000000000000000708dffffffffffffffd9a94558a70000000000000d2fff49e6edffffffffffffca7868d94630000000000000380150331127) * 2^6912) (fun _ => .leaf)

def tree1249 : Book := .node ((0x1854c8ec7f8ffffffffffffe86a2a1ceeaa0000000000006f5390a69b56ffffffffffff0c2e308a414700000000000137bb3817b2ce0000000000002be023b897f5) + (0xa62527523bfffffffffffffa70a52dfa560000000000000b6868f0d52700000000000003130ff5d184ffffffffffffecde2f5332ba00000000000017b6e8616fe9) * 2^2880 + (0x15504ec6decfffffffffffff2535b239df100000000000031059c7ca73bffffffffffffc4ed116932e1ffffffffffffed50cf08d217000000000000380150331127) * 2^6912) (fun _ => .leaf)

def tree1250 : Book := .node ((0x1169c5fffffffffffffd56720263f1fffffffffffffe065915e2480000000000004d0623ac2a7f00000000000073464b0e80f8) + (0x4fb28d8ac87ffffffffffffe4c3433a24270000000000002e15096127aeffffffffffffec92cbbe8dc0000000000000179c9b676825) * 2^2880 + (0x269d9153fbbffffffffffffe99ab497fb020000000000004b5f567134b7ffffffffffffa105863ce4ee00000000000034303d58de01) * 2^7488) (fun _ => .leaf)

def tree1251 : Book := .node ((-0xd27b3072403ffffffffffffac827b21096a000000000000b3db84a5fa0bffffffffffff38fc69be8e53ffffffffffff8cb9b4f17f08) + (-0x685bcd5be0000000000000042337d0c07effffffffffffe647a44d3215000000000000177a774a41cfffffffffffffe863649897db) * 2^2880 + (0xe125a9af23fffffffffffff2fb64066b8c0000000000003a5538dcea48ffffffffffffa92fea30976d00000000000034303d58de01) * 2^7488) (fun _ => .leaf)

def tree1252 : Book := .node ((0x2bdc2fffffffffffffea363e3122e00000000000009d64c82fe0d000000000000230febce630a0000000000009dbb3ed40f0c) + (0x1baca000000000000015c9c258536fffffffffffffb084073c7e0000000000000122a650de75c00000000000011dabc275256) * 2^2880 + (-0x1070dfffffffffffffea363dca46d0000000000000821f5e9d550ffffffffffffeb8063da345fffffffffffffed7515bcda00) * 2^8064) (fun _ => .leaf)

def tree1253 : Book := .node ((-0x933c45aeeefffffffffffffc35ea56a7796000000000000753bdb99dfb6ffffffffffff89afa0577417ffffffffffff6244c12bf0f4) + (0x933c462ab83ffffffffffffc0a14515a9620000000000008662e728d840ffffffffffffbc6fec067dc800000000000011dabc275256) * 2^2880 + (0x933c4612b6dffffffffffffc39d97f622830000000000007fa4712523efffffffffffffb38aedbdc952000000000000128aea432600) * 2^8064) (fun _ => .leaf)

def tree1254 : Book := .node ((0x222600000000000000000000deb8d00000000000003e3418ffe7a00000000000034a142b7de09000000000000adce3768e566) + (0x2b4eadf7fc0000000000000000007c4396fffffffffffff6f459ce310f00000000000029ea21f24fa6000000000000097ae01085ea) * 2^2880 + (0x482f6a8a0f0000000000000000005984e2fffffffffffff4c6949b56950000000000002f58ab621aaafffffffffffffe545d28b3dd) * 2^8640) (fun _ => .leaf)

def tree1255 : Book := .node ((0x4a126dfffffffffffff92f597921470000000000002b1a087c390800000000000008b1ec436185000000000000adce3768e566) + (0x43e6496c2efffffffffffffe759de8dddeb0000000000002203dbed69920000000000001875cda30ab9000000000000097ae01085ea) * 2^2880 + (0x2077ee5cb3efffffffffffff83af911ba83fffffffffffffa72592da62f00000000000032f60464af32fffffffffffffe545d28b3dd) * 2^8640) (fun _ => .leaf)

def tree1256 : Book := .node ((0x6b07771c4dbffffffffffffdb5915052fb70000000000008ebfc42f12400000000000009680c36ecce5) + (-0x2648fc68e3dfffffffffffff7db449d4833fffffffffffff59cc9fb0e4bffffffffffffe345c19e5146) * 2^2880 + (0x4d9602b5243ffffffffffffeca74b74ed9f000000000000201747a84378000000000000146f12b6af47) * 2^9216) (fun _ => .leaf)

def tree1257 : Book := .node ((-0x9fcb474434affffffffffffe015b9e34d77ffffffffffffae2846877f36ffffffffffff697f3c91331b) + (0x56d1623c285ffffffffffffe9a3d844d1ac00000000000029a8b9ee593a0000000000001cba3e61aeba) * 2^2880 + (0xed614ffb99affffffffffffc520b9f813ac0000000000004905b2f18cbb000000000000146f12b6af47) * 2^9216) (fun _ => .leaf)

def tree1258 : Book := .node ((0x3d767ffffffffffffffffffa3b4ff0000000000006d358d3aa779000000000000abf689b279bb) + (-0x12015ffffffffffffffffff9df957fffffffffffff76cd54a78efffffffffffffcc94d7bc3d6e) * 2^2880 + (0x559b000000000000000000632167000000000000041dba541e750000000000002dc5343febbc) * 2^9792) (fun _ => .leaf)

def tree1259 : Book := .node ((0x5226a407b38ffffffffffffeb7fe7df02830000000000008b849c1ce311000000000000abf689b279bb) + (-0x1fe5993a8d1fffffffffffff7fe1c408c94fffffffffffffcb28d0cf4feffffffffffffcc94d7bc3d6e) * 2^2880 + (0x1ec5478f487fffffffffffff8cbe9f0fdbb0000000000000ee4aa9e530d0000000000002dc5343febbc) * 2^9792) (fun _ => .leaf)

def tree1260 : Book := .node ((0x49be800000000000000000016c95500000000000076ba79358441000000000000d661975c520a) + (-0x92c40000000000000000000202c0fffffffffffff4eb2d4af383ffffffffffffcc733dd46cbe) * 2^2880 + (-0x250140000000000000000000db1c2fffffffffffffaf6fc18f5a7ffffffffffffe1f1c136aaea) * 2^10368) (fun _ => .leaf)

def tree1261 : Book := .node ((0x37dcc0ba88cfffffffffffff7b6ced8e636000000000000880ae53c1dcf000000000000d661975c520a) + (0xdc8d6fffffffffffff9389ebf638e0000000000001900a4c72a91000000000000338cc22b9342) * 2^2880 + (-0x37dcbff8ecefffffffffffff5f7a85f240afffffffffffffc66ffdea1faffffffffffffe1f1c136aaea) * 2^10368) (fun _ => .leaf)

def tree1262 : Book := .node ((0x4bbed0000000000008409ddd37c28000000000000e9bf58350d99) + (0x25345ffffffffffffff1ba1cfa0f2000000000000442cd82a03d9) * 2^2880 + (0xbb5efffffffffffff183b922dcc80000000000001ff23bb63dbe) * 2^10944) (fun _ => .leaf)

def tree1263 : Book := .node ((-0x28f079dadaaffffffffffff65029217b288ffffffffffff1640a7caf267) + (-0x35b10992857fffffffffffff60147198626ffffffffffffbbd327d5fc27) * 2^2880 + (-0x619f63c2bf3fffffffffffffe7acf928c68ffffffffffffe00dc449c242) * 2^10944) (fun _ => .leaf)

def tree1264 : Book := .node ((0x57c350000000000007638844681ff0000000000010c72ffea1cdd) + (-0x874800000000000007c53fccaa43ffffffffffffb63d87efd066) * 2^2880 + (0x10dfaffffffffffffdbbea161f7210000000000002bd8e8ed52ea) * 2^11520) (fun _ => .leaf)

def tree1265 : Book := .node ((-0x922bbdc1a1ffffffffffff73c1969ac50afffffffffffef38d0015e323) + (0x922bc300bbfffffffffffffb1dd463037c00000000000049c278102f9a) * 2^2880 + (0x922bc3483cffffffffffffda9a85dbc3e80000000000002bd8e8ed52ea) * 2^11520) (fun _ => .leaf)

def tree1266 : Book := .node ((0x7ee310000000000004f4d562430100000000000013d9992f2525d) + (0x25086fffffffffffff8f6474103d20000000000004587d15d9387) * 2^2880 + (-0x1dde60000000000002eaaa195615effffffffffffe56d44652aaf) * 2^12096) (fun _ => .leaf)

def tree1267 : Book := .node ((0x96db30000000000006232d879da890000000000013d9992f2525d) + (0xed2cffffffffffffffd372e6ab1270000000000004587d15d9387) * 2^2880 + (0x2c3fa2ffffffffffffce9ab7782de10000000000001a92bb9ad551) * 2^12096) (fun _ => .leaf)

def tree1268 : Book := .node ((0x1a8eb71abaaa0000000000015f14c66939ec) + (-0x121f9ffffffffffffccdc129e5316) * 2^2880 + (-0x1a8eb716ad8300000000000016deda5f1da5) * 2^12672) (fun _ => .leaf)

def tree1269 : Book := .node ((0x2be8d35d7aa00000000000015f14c66939ec) + (0x1c2b0aa9aa80000000000003323ed61acea) * 2^2880 + (-0x246bf37c115500000000000016deda5f1da5) * 2^12672) (fun _ => .leaf)

def tree1270 : Book := .node ((0x29ea500000000000145b0759e435f) + (0x2b47a00000000000022ede304d45d) * 2^2880 + (0x29cd2ffffffffffff9095c02a1118) * 2^13248) (fun _ => .leaf)

def tree1271 : Book := .node ((0x71246ada59b00000000000145b0759e435f) + (-0x5a2aaffffffffffffdd121cfb2ba3) * 2^2880 + (-0x7124695c7d30000000000006f6a3fd5eee8) * 2^13248) (fun _ => .leaf)

def tree1272 : Book := .node ((-0x226e260d78ffffffffffffffa3a52e76048ffffffffffffe6f917b1e6faffffffffffff7358bb3c637e000000000002029626a4318b00000000000092768537d8eb) + (0x1b744b6a0d5ffffffffffffec6fb6c602e80000000000002a03e17700b9fffffffffffffc28a24e76ca000000000000530d6022aae1ffffffffffff9749d8fbeba6) * 2^3456) (fun i => match i with
    | 6 => tree1062
    | 7 => tree1063
    | 8 => tree1064
    | 9 => tree1065
    | 10 => tree1066
    | 11 => tree1067
    | 12 => tree1068
    | 13 => tree1069
    | 14 => tree1070
    | 15 => tree1071
    | 16 => tree1072
    | 17 => tree1073
    | _ => .leaf)

def tree1273 : Book := .node ((-0x24768fe6266fffffffffffff3f41b5d246b0000000000000408c0568fceffffffffffff5505c3fb62f70000000000020755aa08edce00000000000092768537d8eb) + (0x1166d742af7fffffffffffff27a14155c5400000000000020627f688cf5fffffffffffff684de1551f20000000000005b4d77b6e90dffffffffffff9749d8fbeba6) * 2^3456) (fun i => match i with
    | 6 => tree1062
    | 7 => tree1063
    | 8 => tree1064
    | 9 => tree1065
    | 10 => tree1066
    | 11 => tree1067
    | 12 => tree1068
    | 13 => tree1069
    | 14 => tree1070
    | 15 => tree1071
    | 16 => tree1072
    | 17 => tree1073
    | _ => .leaf)

def tree1274 : Book := .node ((0x1b2917baf3dffffffffffffd16ff7575505000000000000fbd2f041aa85fffffffffffef07f761f0922ffffffffffff7b1c312d9a33fffffffffffed5bea7ec96cb) + (0xb024d4ab50fffffffffffff8f9ac20537100000000000008f015e0066900000000000001f95417a7aa0000000000003a18a61276d0ffffffffffffc930416c1b22) * 2^3456 + (0x172dcd86605fffffffffffff57b71ae966cffffffffffffffc0a9c420fc000000000000406c3d79177600000000000000cac007530effffffffffffcc15bf046d1b) * 2^4032) (fun i => match i with
    | 7 => tree1074
    | 8 => tree1075
    | 9 => tree1076
    | 10 => tree1077
    | 11 => tree1078
    | 12 => tree1079
    | 13 => tree1080
    | 14 => tree1081
    | 15 => tree1082
    | 16 => tree1083
    | 17 => tree1084
    | _ => .leaf)

def tree1275 : Book := .node ((-0x119c126dcd8000000000000088c2879f7a7ffffffffffff9588915cefa0000000000000484ac6a6c80c000000000000de1d269c514f0000000000012a4158136935) + (0x16461f1309dffffffffffffeed83d991504000000000000361ad265f827ffffffffffffb58a0197b8ba00000000000060b7ada73990ffffffffffffc930416c1b22) * 2^3456 + (0x219a0872ac0ffffffffffffeb75258599320000000000002a3a52f9112cffffffffffffffff3ee4eb560000000000001a79f8b99562ffffffffffffcc15bf046d1b) * 2^4032) (fun i => match i with
    | 7 => tree1074
    | 8 => tree1075
    | 9 => tree1076
    | 10 => tree1077
    | 11 => tree1078
    | 12 => tree1079
    | 13 => tree1080
    | 14 => tree1081
    | 15 => tree1082
    | 16 => tree1083
    | 17 => tree1084
    | _ => .leaf)

def tree1276 : Book := .node ((0x82ed70805d8ffffffffffff9902f49ba31b000000000001789df2d0015dfffffffffffec1c709d392dcffffffffffffbca8383404b6fffffffffffe8e9b49ef1d3c) + (-0x29d0a623f9fffffffffffffa58f6e74ccf000000000000280016d212e8ffffffffffffbc4e37d9a246fffffffffffff1366615b8640000000000001f403f767308) * 2^3456 + (0xcec10febcf00000000000003eb9ad1bd81ffffffffffffba21442406ac0000000000009df1a3009f2cfffffffffffff8d6d7a946cefffffffffffffb2bc19b272b) * 2^4608) (fun i => match i with
    | 8 => tree1085
    | 9 => tree1086
    | 10 => tree1087
    | 11 => tree1088
    | 12 => tree1089
    | 13 => tree1090
    | 14 => tree1091
    | 15 => tree1092
    | _ => .leaf)

def tree1277 : Book := .node ((0x70e54be7944ffffffffffffa1e6f5dd33a500000000000167cfe8a7292afffffffffffebfb8e3641fc9ffffffffffffc5936dfeedc1fffffffffffe8e9b49ef1d3c) + (0x13aea921b9bfffffffffffff35dceff02c20000000000001c48e57de956ffffffffffffeb6079d7c1cc0000000000002715adba830effffffffffffe0bfc0898cf8) * 2^3456 + (0x19770935470fffffffffffffb4dbbb25c70ffffffffffffd476a16d01cf0000000000008748f74f1620fffffffffffff85f75d64fc3fffffffffffffb2bc19b272b) * 2^4608) (fun i => match i with
    | 8 => tree1085
    | 9 => tree1086
    | 10 => tree1087
    | 11 => tree1088
    | 12 => tree1089
    | 13 => tree1090
    | 14 => tree1091
    | 15 => tree1092
    | _ => .leaf)

def tree1278 : Book := .node ((0x5d55cca7096ffffffffffffcc26d226f6110000000000005bb1469660f800000000000084836f785d95ffffffffffffcaaba08e6e9efffffffffffe7a365cd9a9a0) + (-0x117553da38cfffffffffffff0a31df592c1000000000000417ca5ae898effffffffffffb086f6700d27ffffffffffffeac324a38e120000000000001bf619fb6392) * 2^3456 + (-0x28bb158c090ffffffffffffdd60f1fb51920000000000007fcf91819477ffffffffffffaa6d41cb6b38ffffffffffff828f1c8eecd2ffffffffffffd2361e2def52) * 2^5184) (fun i => match i with
    | 9 => tree1093
    | 10 => tree1094
    | 11 => tree1095
    | 12 => tree1096
    | 13 => tree1097
    | 14 => tree1098
    | _ => .leaf)

def tree1279 : Book := .node ((0x5a6840a8695ffffffffffffc7f0f91f5b4d0000000000007647786256270000000000005e8a5025fde8ffffffffffffd1e1baa3be5cfffffffffffe7a365cd9a9a0) + (0x87c6f8cc10ffffffffffffff6aa0171407fffffffffffff0c40aa9890b00000000000013e50daa67f200000000000027223c68ce86ffffffffffffe409e6049c6e) * 2^3456 + (-0xde2cb702f6ffffffffffffecabf687b6450000000000004c4895325526fffffffffffff62b3246d2f8ffffffffffff53e75a75cb62ffffffffffffd2361e2def52) * 2^5184) (fun i => match i with
    | 9 => tree1093
    | 10 => tree1094
    | 11 => tree1095
    | 12 => tree1096
    | 13 => tree1097
    | 14 => tree1098
    | _ => .leaf)

def tree1280 : Book := .node ((0x19ea73e38cbffffffffffffff7f2eb1e852ffffffffffffb571fd454963000000000000b71fc71a43f0000000000000acc1a165ff40fffffffffffedf406dfdff6d) + (-0x112a11bd687fffffffffffff01869aef73300000000000044e9d2fc6fd8ffffffffffffa16afa28846f0000000000000ce7e13de05f0000000000000fa6a453ac85) * 2^3456 + (-0x8c061c29f6fffffffffffffe2090bcd999ffffffffffffe2e691b4a43200000000000098ff8ccd5deeffffffffffff6c55c407101affffffffffff8fd59d9df4ab) * 2^5760) (fun i => match i with
    | 10 => tree1099
    | 11 => tree1100
    | 12 => tree1101
    | 13 => tree1102
    | _ => .leaf)

def tree1281 : Book := .node ((0x4009c47c604ffffffffffffe8bf5835cbe1ffffffffffffff6a211268370000000000005dae51b63daa000000000000d26963eccaf2fffffffffffedf406dfdff6d) + (-0xc2ecab4a36fffffffffffff0734ddf676d0000000000004c033513d0b0ffffffffffff88e67f48aa1300000000000023feb109b3c40000000000000fa6a453ac85) * 2^3456 + (-0x1c5136f16400000000000004130b001e5bffffffffffffce615ab55ef6000000000000b1d86d0bad47ffffffffffff5ee4354dc359ffffffffffff8fd59d9df4ab) * 2^5760) (fun i => match i with
    | 10 => tree1099
    | 11 => tree1100
    | 12 => tree1101
    | 13 => tree1102
    | _ => .leaf)

def tree1282 : Book := .node ((0xbcc7ef74e00000000000002c226fea3f7ffffffffffffec7ee845582cffffffffffffec200dae0cb9000000000000fb8c6f3f6fe4ffffffffffffde71a2e918f4) + (-0x50648fffffffffffffd89070ca4260000000000000ea609e23d57ffffffffffffeac762e6e88a000000000000048156ee25e4ffffffffffffffde34eac453) * 2^3456 + (-0xbcc778ccb00000000000002c226dd6399ffffffffffffe6781fb759340000000000003b7aa9e6da7100000000000007413b2bc32cffffffffffff9939565bc16e) * 2^6336) (fun i => match i with
    | 11 => tree1103
    | 12 => tree1104
    | _ => .leaf)

def tree1283 : Book := .node ((0x18e98533d02ffffffffffffedf330966b1a00000000000043e50fb9a4cfffffffffffff62a01d24964600000000000149784baafdb7ffffffffffffde71a2e918f4) + (-0x18e98348b54ffffffffffffe461865efb510000000000008188cdd9d817ffffffffffff26405cd2b0d000000000000071855e62ec00ffffffffffffffde34eac453) * 2^3456 + (0x615fcf8133fffffffffffff6819da35ee70000000000003217e506ef69ffffffffffffa61d0515336a0000000000000150362b464000000000000066c6a9a43e92) * 2^6336) (fun i => match i with
    | 11 => tree1103
    | 12 => tree1104
    | _ => .leaf)

def tree1284 : Book := .node ((0x1aa588bb73000000000000027269321cb9ffffffffffffd4291df76c76000000000000997928d0120800000000000074a0ee03b99d) + (0x32844392767ffffffffffffeabe36961156000000000000319c5e8e10efffffffffffffd8a5bd412d0d0000000000000cae320d4acf) * 2^3456 + (-0x1aa55ba769fffffffffffffc07086c7b61000000000000018fd2a01057000000000000218d69ab6df3ffffffffffffc32aa0862dc2) * 2^6912) (fun _ => .leaf)

def tree1285 : Book := .node ((-0xe5209e26680ffffffffffffa457a4a6320b000000000000d5c1ca6881b2fffffffffffefa3c39c41e1dffffffffffff8b5f11fc4663) + (0xc2c272800daffffffffffffb7dbb92923f90000000000008bb5ce0c02ddffffffffffffa46dd005571d0000000000000cae320d4acf) * 2^3456 + (-0x8eff3f6d7f6ffffffffffffcd843df485d9000000000000480969c640070000000000000a1f2f8df20bffffffffffffc32aa0862dc2) * 2^6912) (fun _ => .leaf)

def tree1286 : Book := .node ((0x4f30577ccb9ffffffffffffdc5ba7a149d40000000000004c7ee64d2a74000000000000045d25c1e449000000000000c2435079bbdc) + (0x69108c1edbffffffffffffff70536ec2bffffffffffffffc47df721a1e0000000000001238793876d4000000000000048627809e5d) * 2^3456 + (0x303366d8899ffffffffffffebbb7aae4c6200000000000032d53125b724ffffffffffffce60597c55250000000000003123ae9b16be) * 2^7488) (fun _ => .leaf)

def tree1287 : Book := .node ((-0x7a23d568466ffffffffffffccda2225124400000000000066d2fe5566d4ffffffffffff8e5f79d0b164ffffffffffff3dbcaf864424) + (0x7a23d69e5ccffffffffffffce28fecec1ee000000000000673a49e3115cffffffffffffcdb98fd361d3000000000000048627809e5d) * 2^3456 + (0x7a23d63da08ffffffffffffcf4c04f577740000000000006d854a5e6c16ffffffffffffa5ea46b67a620000000000003123ae9b16be) * 2^7488) (fun _ => .leaf)

def tree1288 : Book := .node ((0x4fe3400000000000000000017024e00000000000008ebec1ee04500000000000024151dc374fa000000000000e82d1b7f5a27) + (0x12aed0b3ffb00000000000000000054bf2effffffffffffe685f0e7167e0000000000004b7388920b25ffffffffffffeb88041efac9) * 2^3456 + (0x3396ec71470000000000000000002f9913fffffffffffffd18563b1f090000000000000ffd1903668a0000000000001a4c952e645d) * 2^8064) (fun _ => .leaf)

def tree1289 : Book := .node ((0x1b3d5efffffffffffffdac584964a10000000000002000f9d57457000000000000019bf7738b86000000000000e82d1b7f5a27) + (0x1fb95a1e146fffffffffffff978393ef573fffffffffffff54b5d7b877600000000000043588cd6bc92ffffffffffffeb88041efac9) * 2^3456 + (0x22b6ab090bfffffffffffffeec7887e0ba1000000000000287f4cdb8238fffffffffffff2700120a0650000000000001a4c952e645d) * 2^8064) (fun _ => .leaf)

def tree1290 : Book := .node ((0x167c4e07951fffffffffffffc7a8812cd4400000000000055e538b217e8000000000000e64692e47336) + (0xbe585cc3cf1ffffffffffffc4ad6dcd753500000000000064bdffe7011bfffffffffffff7c23e2d3082) * 2^3456 + (0x33b979a989dffffffffffffee6bc7ec6645000000000000276ad99bb93500000000000016e59910b234) * 2^8640) (fun _ => .leaf)

def tree1291 : Book := .node ((-0x86dad1e73aeffffffffffffd127d4370cb5ffffffffffffe284ed8ac9c2ffffffffffff19b96d1b8cca) + (0xdde83108da3ffffffffffffba9ebff92ace00000000000073bd30cf9087fffffffffffff7c23e2d3082) * 2^3456 + (0xabdf913acbbffffffffffffce5b3080910c0000000000004a2a204fe76400000000000016e59910b234) * 2^8640) (fun _ => .leaf)

def tree1292 : Book := .node ((0xb697f06d9ccffffffffffffc89ba56c6083000000000000b3cd87c1616d000000000000df556fbc67f1) + (0x1b090cfbc0dfffffffffffffcf634a24da400000000000002fb3a150bd80000000000002a4a3b200a7e) * 2^3456 + (-0x9cb6861735fffffffffffff88eec112b7200000000000017ff8fbca9c5ffffffffffffbfb983dfedf1) * 2^9216) (fun _ => .leaf)

def tree1293 : Book := .node ((0xec3a1d3bb12ffffffffffffc4ce9d7068bb000000000000b2a49c621907000000000000df556fbc67f1) + (-0x1d098667680fffffffffffff72187eb0307ffffffffffffffbadd3b615fffffffffffffd5b5c4dff582) * 2^3456 + (0x21641aca71b00000000000000cf22532060fffffffffffff115c35df5b500000000000040467c20120f) * 2^9216) (fun _ => .leaf)

def tree1294 : Book := .node ((0xb9db2be9de0000000000000000005199950000000000005cad00c638f30000000000012edda3b7d975) + (0x15dc0f0000000000000378db826d76fffffffffffffe1d860626ff0000000000002ac7c8f87021) * 2^3456 + (-0xb9db1ef6b000000000000000000031feb0fffffffffffff628b39f3d68ffffffffffffddc219d1ba37) * 2^9792) (fun _ => .leaf)

def tree1295 : Book := .node ((0x6e7a95c1e56fffffffffffff25ec618a4b20000000000006c54d31fd4a40000000000012edda3b7d975) + (0x6909ab81eefffffffffffffe87d187dc4c0000000000000a7d87933c100000000000002ac7c8f87021) * 2^3456 + (-0x774912365800000000000005ca80a2b509ffffffffffffe8df143fc329ffffffffffffddc219d1ba37) * 2^9792) (fun _ => .leaf)

def tree1296 : Book := .node ((0x1f4cfd0000000000006d872a46966a0000000000014d3c53d56fe7) + (-0x5266100000000000002dcef1cc6c5ffffffffffffcba31d6e7dc4) * 2^3456 + (-0x1568fefffffffffffffe486980915cffffffffffffe2244319097e) * 2^10368) (fun _ => .leaf)

def tree1297 : Book := .node ((0x4b0d01a344800000000000074a80b3c0bf60000000000014d3c53d56fe7) + (-0x762b772c5cdfffffffffffff4c90475309affffffffffffcba31d6e7dc4) * 2^3456 + (-0x6fcc56978aeffffffffffffeadee7f8a94cffffffffffffe2244319097e) * 2^10368) (fun _ => .leaf)

def tree1298 : Book := .node ((0x4d06300000000000072bf441b370e0000000000016931d78d28de) + (0x22c55fffffffffffff3e74cd0340c0000000000003ee890c326ee) * 2^3456 + (-0x8f61000000000000199bf1b80a4fffffffffffffdf9363a7b039) * 2^10944) (fun _ => .leaf)

def tree1299 : Book := .node ((-0x26336cffffffffffff779d0bbceb76fffffffffffe96ce2872d722) + (0x2adcabfffffffffffff9b73dda65fe0000000000003ee890c326ee) * 2^3456 + (0x2ad992ffffffffffffeafe8104f8d5000000000000206c9c584fc7) * 2^10944) (fun _ => .leaf)

def tree1300 : Book := .node ((0x3ff0f000000000000590a69051ce600000000000189e9a58009d3) + (0x2af98fffffffffffff097f2d4315900000000000042f9d755e0cf) * 2^3456 + (0xb6baffffffffffffd7e244cbefc80000000000001d1bc24c2954) * 2^11520) (fun _ => .leaf)

def tree1301 : Book := .node ((0xf16c200000000000075c96743c9b800000000000189e9a58009d3) + (-0xb34f0000000000000da0aaa3b372ffffffffffffbd0628aa1f31) * 2^3456 + (-0x5e2a6000000000000299da5494c07ffffffffffffe2e43db3d6ac) * 2^11520) (fun _ => .leaf)

def tree1302 : Book := .node ((0x27824c3bd6b9000000000001ac962eb0925c) + (-0x5fdbe6d8480ffffffffffffc233f479e238) * 2^3456 + (-0x21848dc6baecfffffffffffffe0ab84ca06e) * 2^12096) (fun _ => .leaf)

def tree1303 : Book := .node ((0x44b69b1c0464000000000001ac962eb0925c) + (-0xa5b8c75b3baffffffffffffc233f479e238) * 2^3456 + (-0x2a52bf327334fffffffffffffe0ab84ca06e) * 2^12096) (fun _ => .leaf)

def tree1304 : Book := .node ((0x85701000000000001b6b8f3942268) + (0x3acc000000000000270d8dbabc57) * 2^3456 + (-0x64ab8000000000000571167e2c362) * 2^12672) (fun _ => .leaf)

def tree1305 : Book := .node ((0x1453a52609f9000000000001b6b8f3942268) + (-0x1dd3b31abd4ffffffffffffd8f2724543a9) * 2^3456 + (-0xc5c4f2a50a5000000000000571167e2c362) * 2^12672) (fun _ => .leaf)

def tree1306 : Book := .node ((0x5a0910000000000015b7a6f656a3a) + (0x6e1100000000000026974f52cfc6) * 2^3456 + (0x2d7ae5ffffffffffff7b7c4ba70e6e) * 2^13248) (fun _ => .leaf)

def tree1307 : Book := .node ((0x641a1839fd50000000000015b7a6f656a3a) + (-0x872f761dadffffffffffffd968b0ad303a) * 2^3456 + (-0x50552a3021a0000000000008483b458f192) * 2^13248) (fun _ => .leaf)

def tree1308 : Book := .node ((0x2c021e27394ffffffffffffc7f8ba6e0d6a00000000000100cd9065a01effffffffffff1224ca01f288ffffffffffff7b0081d4baa3fffffffffffeb3d234a5a10a) + (0x1b95d36d559fffffffffffff3cfb285299bfffffffffffff95a8f830d2000000000000059471a037f040000000000000f087e0617a3ffffffffffffbb910dc41310) * 2^4032) (fun i => match i with
    | 7 => tree1105
    | 8 => tree1106
    | 9 => tree1107
    | 10 => tree1108
    | 11 => tree1109
    | 12 => tree1110
    | 13 => tree1111
    | 14 => tree1112
    | 15 => tree1113
    | 16 => tree1114
    | _ => .leaf)

def tree1309 : Book := .node ((0x23e6ca275b7ffffffffffffd1844dadd288000000000000deacf3c95ea2ffffffffffff377818cbb428ffffffffffff6662e00b052bfffffffffffeb3d234a5a10a) + (0xfd913c938bfffffffffffff8b924725f8dffffffffffffefeba3fa6a46000000000000586decabbf7e000000000000172f675fb517ffffffffffffbb910dc41310) * 2^4032) (fun i => match i with
    | 7 => tree1105
    | 8 => tree1106
    | 9 => tree1107
    | 10 => tree1108
    | 11 => tree1109
    | 12 => tree1110
    | 13 => tree1111
    | 14 => tree1112
    | 15 => tree1113
    | 16 => tree1114
    | _ => .leaf)

def tree1310 : Book := .node ((0x733e6411e98ffffffffffffa7364d9e54f300000000000129cfc1aab551ffffffffffff57ee5532355fffffffffffff8050015cf18ffffffffffffe7466b738af71) + (-0xd1ff7ef38fffffffffffffd7c5014c1fe00000000000019766f88f94dffffffffffffcf426080fdc1ffffffffffffefa03fa11e890000000000001ece2c6ac1ab) * 2^4032 + (-0x504539181afffffffffffff3772e84d7d1000000000000491937116bbdffffffffffffa0e554ccfbaaffffffffffffc35d6dbba4bcfffffffffffffa8b9b24090d) * 2^4608) (fun i => match i with
    | 8 => tree1115
    | 9 => tree1116
    | 10 => tree1117
    | 11 => tree1118
    | 12 => tree1119
    | 13 => tree1120
    | 14 => tree1121
    | 15 => tree1122
    | _ => .leaf)

def tree1311 : Book := .node ((0x733c2fd32d4ffffffffffffa28af79520f600000000000152aea497f4ccfffffffffffef43f6292b4abffffffffffffbd15bbf94ad4fffffffffffe7466b738af71) + (0x11104326054fffffffffffff4e593d4bd37000000000000157702c514c4fffffffffffff7a1f6aa6583000000000000206732dd2136ffffffffffffe131d3953e55) * 2^4032 + (0x11e0091dc1d00000000000001080a3e866cffffffffffffccda1ba59cd900000000000066f9a419441e0000000000001ebd8000a891000000000000057464dbf6f3) * 2^4608) (fun i => match i with
    | 8 => tree1115
    | 9 => tree1116
    | 10 => tree1117
    | 11 => tree1118
    | 12 => tree1119
    | 13 => tree1120
    | 14 => tree1121
    | 15 => tree1122
    | _ => .leaf)

def tree1312 : Book := .node ((0x13e0391a64800000000000000d4f00ef07fffffffffffff96e9a589b3fc00000000000194fb8d8f740fffffffffffff58a6572a2d17fffffffffffe7d950c79aa78) + (-0x1c85fc2c45fffffffffffffe8a0743c3dc00000000000005cbd454b4090000000000000f8fd67b1c4effffffffffffb4dfc99ef834000000000000314c9be478cd) * 2^4032 + (-0xc8bea28cc7fffffffffffff2b8f8c70d2f000000000000270187d194820000000000002f47bcb054efffffffffffff5ee423d45468ffffffffffffbe16b7d2d792) * 2^5184) (fun i => match i with
    | 9 => tree1123
    | 10 => tree1124
    | 11 => tree1125
    | 12 => tree1126
    | 13 => tree1127
    | 14 => tree1128
    | _ => .leaf)

def tree1313 : Book := .node ((0x4c527714ab2ffffffffffffdb543a78c21a0000000000001c483c6f8d35000000000000dff511433effffffffffffff9f1b7915798afffffffffffe7d950c79aa78) + (0xc123081fddfffffffffffff63c884b9f12000000000000269c217dd8a4ffffffffffffb2704ad2816a0000000000005f16861b7742ffffffffffffceb3641b8733) * 2^4032 + (-0x2aeb3417af7ffffffffffffdb5544e479190000000000007d3600df3880ffffffffffffbbe9c14d6664ffffffffffff8221fe8881ebffffffffffffbe16b7d2d792) * 2^5184) (fun i => match i with
    | 9 => tree1123
    | 10 => tree1124
    | 11 => tree1125
    | 12 => tree1126
    | 13 => tree1127
    | 14 => tree1128
    | _ => .leaf)

def tree1314 : Book := .node ((0x47b4e00000000000014ec1e635305ffffffffffff5f2163ea3caa0000000000013e70f5a7c9a20000000000005a67b449dca8fffffffffffef9977f5654be) + (0x35c840000000000000214cb71aaf3fffffffffffff08e9ad0d80800000000000017478c403f650000000000000ae723a82012ffffffffffffe4af0c47a2e8) * 2^4032 + (0x16638fffffffffffff9642c2dbff8000000000000457edeb5f7c9ffffffffffff2d8ff02748150000000000009394e9687f160000000000007ba4b8f5ef59) * 2^5760) (fun i => match i with
    | 10 => tree1129
    | 11 => tree1130
    | 12 => tree1131
    | 13 => tree1132
    | _ => .leaf)

def tree1315 : Book := .node ((0x1913fe41b3200000000000009ea59962c35ffffffffffff7a41a90c9c050000000000012a3ce351fa900000000000005ab1b2736106fffffffffffef9977f5654be) + (-0x1833efced1fffffffffffffde1f7a381870000000000000a5ca2250334fffffffffffff9fecdcfb779ffffffffffffe713588fe14a0000000000001b50f3b85d18) * 2^4032 + (-0xa39ec2b42dfffffffffffffd91b8cd2244ffffffffffffe5cd479d7d6b00000000000083520aaa43d8ffffffffffff92fda4375d88ffffffffffff845b470a10a7) * 2^5760) (fun i => match i with
    | 10 => tree1129
    | 11 => tree1130
    | 12 => tree1131
    | 13 => tree1132
    | _ => .leaf)

def tree1316 : Book := .node ((0x58e057df01cffffffffffffdee3daffb14a0000000000000609687daba1000000000000d8682975c3ddffffffffffffff7301da14f1) + (-0xb09d52f737fffffffffffffe93aaeba8c4fffffffffffffef75ddb6af9fffffffffffffd59077fceb8000000000000175fa3d24e20) * 2^4032 + (-0x4dd67be5619ffffffffffffdb1bea181b2e00000000000043f268729ad600000000000013bdf9cd62c9ffffffffffff935a0d6bb68c) * 2^6336) (fun i => match i with
    | 11 => tree1133
    | 12 => tree1134
    | _ => .leaf)

def tree1317 : Book := .node ((0x970f2ff6ca6ffffffffffffca377bcfbe8c0000000000002f4097142418000000000000bfad50be1476ffffffffffffff7301da14f1) + (-0x1c2bfed38a6fffffffffffff28e575b90850000000000001ad5cfc2c9e2ffffffffffffe9f5cb52e4b0000000000000175fa3d24e20) * 2^4032 + (-0x29983d2530dfffffffffffff496b4febaf20000000000000333feaca3170000000000003db46fefdf90ffffffffffff935a0d6bb68c) * 2^6336) (fun i => match i with
    | 11 => tree1133
    | 12 => tree1134
    | _ => .leaf)

def tree1318 : Book := .node ((0x12bdc2d7902fffffffffffffbd89eb98851ffffffffffffedbf4afd30d900000000000073c4ccc1dab8000000000000985097910405) + (-0x12bdc255950fffffffffffff8b620d6360e0000000000000a3c5a475cdafffffffffffffd755a4ac52bffffffffffffffe1d666bef4) * 2^4032 + (0x18107e00000000000004276186ec63fffffffffffffbb465d09fbeffffffffffffefd8e6ead3c3000000000000312e801ea00c) * 2^6912) (fun _ => .leaf)

def tree1319 : Book := .node ((-0x20cb9d8ad13ffffffffffffeb9d4fd59604000000000000441651fabe08ffffffffffff6a9499723fcdffffffffffff67af686efbfb) + (0x20cb9e6b21afffffffffffff18027264ce9000000000000283cec4ec627ffffffffffffde67c22bebbe000000000000001e2999410c) * 2^4032 + (0x20cba14553dffffffffffffede957e1873e00000000000038d0e4cdbfd0ffffffffffffbeeb6a5029b8000000000000312e801ea00c) * 2^6912) (fun _ => .leaf)

def tree1320 : Book := .node ((0x5faafbf37c0000000000000000007c90bcfffffffffffffa9e1a371cbf0000000000004f51bb7c43e0000000000000ca8360f2b9ab) + (-0x19f4f68b25ffffffffffffffcba747a3f4fffffffffffffaba45ea35d7fffffffffffffe47af4e9e6ffffffffffffff541a776d557) * 2^4032 + (0xaddb6418de000000000000000000004f5dfffffffffffff9634603fb820000000000000d58b1d31ec6000000000000273ae23b35e9) * 2^7488) (fun _ => .leaf)

def tree1321 : Book := .node ((0xc35a718e3c00000000000000132f92e5f600000000000000daca2da218000000000000437157f0d322000000000000ca8360f2b9ab) + (0x31060714a9dffffffffffffebb181be2d3c000000000000310a44e84d44ffffffffffffe59246b236730000000000000abe58892aa9) * 2^4032 + (0x2867a9711c3ffffffffffffe7e1a9a78d7e0000000000003efbe78b6668ffffffffffffd83495f7ad43000000000000273ae23b35e9) * 2^7488) (fun _ => .leaf)

def tree1322 : Book := .node ((0x8967a1727e2ffffffffffffe09b0a6bcb89000000000000755af3b5f5e6000000000000dd7e2d999308) + (-0x3b045167785ffffffffffffef962b91c07bfffffffffffffc614014c9f2fffffffffffff3dd9776f61c) * 2^4032 + (0x1da231f37cefffffffffffff96ecd7f77190000000000000ef2660afa3200000000000023cced6aab94) * 2^8064) (fun _ => .leaf)

def tree1323 : Book := .node ((-0x41b3eb9d54bffffffffffffdf7e94959e31ffffffffffffd0b382ed483fffffffffffff2281d2666cf8) + (0x27171e8086fffffffffffffeee8418866630000000000002f4aa7a0a8780000000000000c22688909e4) * 2^4032 + (0xbab46e9124bffffffffffffd42bc2d3b99400000000000035b6525359ff00000000000023cced6aab94) * 2^8064) (fun _ => .leaf)

def tree1324 : Book := .node ((0x5e4c9ce370fffffffffffffeee8824a2aa6000000000000749cb0b7a85c000000000000fab462ee4b43) + (-0x3710949b57effffffffffffeee882224d57000000000000099741e96ec3ffffffffffffe00197d62f6f) * 2^4032 + (-0x273c07b44c1ffffffffffffeee88211f80c00000000000018057905f354ffffffffffffc4c5cc3ef16a) * 2^8640) (fun _ => .leaf)

def tree1325 : Book := .node ((0x9122bf18cd1ffffffffffffebcf3ce1b5aa00000000000076d79b9d0c3a000000000000fab462ee4b43) + (-0x22fddf15dfffffffffffffff8835d8a05befffffffffffff98e7ee1ed02ffffffffffffe00197d62f6f) * 2^4032 + (-0x28035002010ffffffffffffeaebe7700d660000000000001dda8f07b5abffffffffffffc4c5cc3ef16a) * 2^8640) (fun _ => .leaf)

def tree1326 : Book := .node ((0x27179f0000000000001341c82d001300000000000045c9e1516693000000000001351626452d1b) + (-0x1419c10000000000000270cc35dd10fffffffffffff7230ec946b4ffffffffffffd67fbbafb15c) * 2^4032 + (-0x17e06000000000000064cf43a478ffffffffffffff10c104a4e41ffffffffffffcf75ef6717d7) * 2^9216) (fun _ => .leaf)

def tree1327 : Book := .node ((0x4eceaac8a040000000000000ac3df31a15b0000000000004ded24d3c6e9000000000001351626452d1b) + (-0x2c203dc1822fffffffffffff653b9cfd4cbfffffffffffffd127b2f2801ffffffffffffd67fbbafb15c) * 2^4032 + (-0x22ae657c0d1fffffffffffffc1252f3c36ffffffffffffff8adb593ea2fffffffffffffcf75ef6717d7) * 2^9216) (fun _ => .leaf)

def tree1328 : Book := .node ((0x6c803c07c2200000000000069f2e961ae0900000000000152bad7f13ac2) + (-0x3936f3048a0000000000000ca23067c237ffffffffffffbece7d897751) * 2^4032 + (-0x68eccc702dbfffffffffffff6e0b1f553f4ffffffffffffcedec6749836) * 2^9792) (fun _ => .leaf)

def tree1329 : Book := .node ((0x1251445d8e1d000000000000640ff0d6c6f900000000000152bad7f13ac2) + (-0x1e0e9522002000000000000065b992696e1ffffffffffffbece7d897751) * 2^4032 + (-0xf681269a406ffffffffffffe5f7dfcba4b8ffffffffffffcedec6749836) * 2^9792) (fun _ => .leaf)

def tree1330 : Book := .node ((0x2e51f70000000000007b92ff9e4b210000000000017f39c062b974) + (-0x1531800000000000017905bcd50a1ffffffffffffb72ce32e8fbf) * 2^4032 + (-0x273ad10000000000001884999e4ffbffffffffffffbea435e0b774) * 2^10368) (fun _ => .leaf)

def tree1331 : Book := .node ((0x4e2808e9bf4000000000000810843148ffd0000000000017f39c062b974) + (-0x424065d000000000000123c46c3fc53ffffffffffffb72ce32e8fbf) * 2^4032 + (-0x4e27c62509b00000000000005ba7b05e511ffffffffffffbea435e0b774) * 2^10368) (fun _ => .leaf)

def tree1332 : Book := .node ((0x3ecc4000000000000638a398e0f27000000000001bff10e37f515) + (0x5e95bffffffffffffe250bd99052300000000000045f2de026083) * 2^4032 + (0x30feeffffffffffffe15b23414d6d0000000000001821d3f700ae) * 2^10944) (fun _ => .leaf)

def tree1333 : Book := .node ((0x2dd6690000000000007f4413821b10000000000001bff10e37f515) + (-0x5662c0000000000001bb95027f39bffffffffffffba0d21fd9f7d) * 2^4032 + (-0x225c5a0000000000001a3b5153ca36ffffffffffffe7de2c08ff52) * 2^10944) (fun _ => .leaf)

def tree1334 : Book := .node ((0x40e97191ba50000000000001da70b0712f9e) + (-0x1f847b780554ffffffffffffc124aa340e34) * 2^4032 + (-0x2164f61322fffffffffffffff87acda84459) * 2^11520) (fun _ => .leaf)

def tree1335 : Book := .node ((0x630bd04a7aa5000000000001da70b0712f9e) + (-0x1eca09985c7effffffffffffc124aa340e34) * 2^4032 + (-0x264af050c197fffffffffffff87acda84459) * 2^11520) (fun _ => .leaf)

def tree1336 : Book := .node ((0xd832ebd41f000000000001e5cbb76f6cd0) + (-0x3f33affffffffffffd59e878cb53e) * 2^4032 + (-0xd832e3860e00000000000017da297f4b0c) * 2^12096) (fun _ => .leaf)

def tree1337 : Book := .node ((0x31940a9ca537000000000001e5cbb76f6cd0) + (-0x13c58fa4763affffffffffffd59e878cb53e) * 2^4032 + (-0x1dce7adc6b6900000000000017da297f4b0c) * 2^12096) (fun _ => .leaf)

def tree1338 : Book := .node ((0x298d35000000000001a42fc1d0e1f3) + (0x594590000000000002e8cce93bc42) * 2^4032 + (-0x2502b20000000000002a68b5b15d00) * 2^12672) (fun _ => .leaf)

def tree1339 : Book := .node ((0x16ba358d1e86000000000001a42fc1d0e1f3) + (-0xb2b15ed28b4ffffffffffffd173316c43be) * 2^4032 + (-0xb8f1f8cf59f0000000000002a68b5b15d00) * 2^12672) (fun _ => .leaf)

def tree1340 : Book := .node ((0x175021cc24b19) + (0x1238bcafd9d2) * 2^4032 + (-0x8ad944cc129c) * 2^13248) (fun _ => .leaf)

def tree1341 : Book := .node ((0x175021cc24b19) + (0x1238bcafd9d2) * 2^4032 + (-0x8ad944cc129c) * 2^13248) (fun _ => .leaf)

def tree1342 : Book := .node ((0xa10fdf7b97fffffffffffff2d52223f453ffffffffffffe2d12e5caa9a0000000000016e43491c9330fffffffffffebbbda10b6fbcfffffffffffe428bf3f7a743) + (-0xa10fdb35b5ffffffffffffe5aa4423bb22000000000000899afd45fe5dffffffffffff62bbc4bdc129ffffffffffff8d789e5d6295fffffffffffff193064a1eee) * 2^4608) (fun i => match i with
    | 8 => tree1135
    | 9 => tree1136
    | 10 => tree1137
    | 11 => tree1138
    | 12 => tree1139
    | _ => .leaf)

def tree1343 : Book := .node ((0x3afadabcdf1ffffffffffffcf26a88780b3000000000000771e43c282c4000000000000783a0889b3a3ffffffffffff38a06b0a2da0fffffffffffe428bf3f7a743) + (0x680e80ddf05ffffffffffffc7be15188a6e0000000000009eff21274dabffffffffffff10af7984423e00000000000115f5846b337a0000000000000e6cf9b5e112) * 2^4608) (fun i => match i with
    | 8 => tree1135
    | 9 => tree1136
    | 10 => tree1137
    | 11 => tree1138
    | 12 => tree1139
    | _ => .leaf)

def tree1344 : Book := .node ((0x1d2cb1d6caf000000000000000001a4bcacffffffffffff78f3724c6ae2000000000001e47e3d1015c6ffffffffffff69917656d08dfffffffffffe5c0c82d78f90) + (-0xfdf51c7b0bfffffffffffff735d3b7dc500000000000001070d4f7213f0000000000001d65feb8606affffffffffff9ea5fc409a1e0000000000000a194f8fb244) * 2^4608 + (-0xd4d5f862e4fffffffffffff866b0a3165ffffffffffffff4f1b834232f000000000000a16b6e45e928ffffffffffff1ec5f3b46faeffffffffffffb4d3d405e5aa) * 2^5184) (fun i => match i with
    | 9 => tree1140
    | 10 => tree1141
    | 11 => tree1142
    | _ => .leaf)

def tree1345 : Book := .node ((0x4b12c709ab4ffffffffffffdbd6a58edf4e0000000000000d4078e044930000000000010576b23ee30fffffffffffffc4d69612d791fffffffffffe5c0c82d78f90) + (0x51a6db0a100000000000000084df7a5c6affffffffffffee012319a8aa0000000000001eb0e5fd23e90000000000001f5fd958e88afffffffffffff5e6b0704dbc) * 2^4608 + (-0x238d0dd7d3affffffffffffe6c2c0d5a4340000000000003d5e88f6c7830000000000003860c3e03a75ffffffffffff3be31ef6337effffffffffffb4d3d405e5aa) * 2^5184) (fun i => match i with
    | 9 => tree1140
    | 10 => tree1141
    | 11 => tree1142
    | _ => .leaf)

def tree1346 : Book := .node ((0x11270994ec1dffffffffffff7d50154eb871000000000000e89c3f06f110000000000000bf1c555b5704ffffffffffff027c6faff070) + (-0xc05e3c8de1fffffffffffff57bd340aea700000000000028d24339b1bfffffffffffffb99d95b447910000000000001e9ccad0ec1a) * 2^4608 + (-0x595c5761a40ffffffffffffc81864ecfff50000000000009a6ff7365554ffffffffffffad3ad75b02d7ffffffffffff83f8cbdd380a) * 2^5760) (fun i => match i with
    | 10 => tree1143
    | _ => .leaf)

def tree1347 : Book := .node ((0x190249bf6963ffffffffffff42a6dddc395b00000000000173e0117b5e9f0000000000005b007a058d7affffffffffff027c6faff070) + (-0x2e82642f615ffffffffffffe55b24a003d60000000000004c06c1968499ffffffffffffa2fb32ac32470000000000001e9ccad0ec1a) * 2^4608 + (-0x13b826fc6b2ffffffffffffe49a0de1fd1100000000000063651c35ba2cffffffffffffc6d2ea8583c7ffffffffffff83f8cbdd380a) * 2^5760) (fun i => match i with
    | 10 => tree1143
    | _ => .leaf)

def tree1348 : Book := .node ((0xf5a8890875fffffffffffffb845ab2c924ffffffffffffc92f9b215f3400000000000108cf38f233f20000000000000e45161b230e) + (-0x76b5187ca7fffffffffffff81e9ff10cc600000000000019fbcb86019fffffffffffffd407fd7cc65d00000000000017d5f59d284f) * 2^4608 + (-0x7ef365df84fffffffffffffb845310f8fdfffffffffffff5bd1ae094cc000000000000446e1652b2eeffffffffffff9dd6c1005fc6) * 2^6336) (fun _ => .leaf)

def tree1349 : Book := .node ((0xcaff023e55fffffffffffffadf34255f6600000000000007438bc633bd200000000000095e072eea6340000000000000e45161b230e) + (-0x430a733bb36ffffffffffffdec7f42c9e34000000000000536deed75fa5ffffffffffffa99a643b8c2700000000000017d5f59d284f) * 2^4608 + (-0x66561437e0bffffffffffffda317d3f38c500000000000033554a750cf60000000000001de76a944f74ffffffffffff9dd6c1005fc6) * 2^6336) (fun _ => .leaf)

def tree1350 : Book := .node ((0x8598c00000000000001216abf3637ffffffffffffefb5ff1e514f0000000000006c003c345e4e000000000000b415e3d0f57c) + (0x50f0700000000000003b02f7cb538ffffffffffffef8ba771ae69000000000000271adb4e49e4fffffffffffff4b6999cc0aa) * 2^4608 + (0xbcaf700000000000000c0bd2b01e5000000000000087eeb4db6eaffffffffffffea207ee3e1c70000000000002c2b741cf980) * 2^6912) (fun _ => .leaf)

def tree1351 : Book := .node ((0x1a007bfffffffffffffb5a969d0f9b00000000000015c52861f77a00000000000040d7a140a5c2000000000000b415e3d0f57c) + (0x3b285b000000000000048f77ef3160ffffffffffffe57a880eafc900000000000036a699ed9ad8fffffffffffff4b6999cc0aa) * 2^4608 + (0x474a4fffffffffffffc7d80f55ee6000000000000170901579f8bffffffffffffdeb648b6b8520000000000002c2b741cf980) * 2^6912) (fun _ => .leaf)

def tree1352 : Book := .node ((0x28c307dffbcfffffffffffffb1b6fbd0b18000000000000463bd69f2421000000000000ff8ad0e63f75) + (-0x26d3a04e1aafffffffffffff416f121bae4fffffffffffff4db459d09dfffffffffffffff63ee696f1f) * 2^4608 + (0x87fd72d1f07ffffffffffffd7c4768858280000000000004132446fd4e80000000000000cc3e70dae75) * 2^7488) (fun _ => .leaf)

def tree1353 : Book := .node ((-0x17ae0fd7c43ffffffffffffe55860c30625ffffffffffffdef91ef88022ffffffffffff00752f19c08b) + (0x27237a371e6ffffffffffffed479cd410b10000000000003269662be68d000000000000009c119690e1) * 2^4608 + (0x54ba8a5ffb1ffffffffffffe1dd1601394e0000000000003cadc6653ddf0000000000000cc3e70dae75) * 2^7488) (fun _ => .leaf)

def tree1354 : Book := .node ((0x53070a1f724fffffffffffff077b8b70ac1000000000000680f47c63ded0000000000010d95b8fb8c96) + (-0x346e2fc5bc7fffffffffffff077b84213e400000000000006937b491870ffffffffffffda71d5c705b4) * 2^4608 + (-0x1e98d9c8894fffffffffffff077b8110d5c00000000000015b22c5ab7fbffffffffffffd221ef807486) * 2^8064) (fun _ => .leaf)

def tree1355 : Book := .node ((-0xd9e5ddf154ffffffffffffee506798efb9ffffffffffffb64f25cd8650fffffffffffef26a4704736a) + (0xd9e6576fccfffffffffffff6efd480f0d100000000000015948efe2ae0000000000000258e2a38fa4c) * 2^4608 + (0x310506aa454fffffffffffffc4b222b09fd0000000000000024fd2a6ae10000000000002dde107f8b7a) * 2^8064) (fun _ => .leaf)

def tree1356 : Book := .node ((0x33367a000000000000154a92af734300000000000034ec7217817900000000000145965d0c9dae) + (-0x23b4b300000000000005f243d71569ffffffffffffeaf3320884c6ffffffffffffd8f77ea2f165) * 2^4608 + (-0xb78300000000000003f28de09d86fffffffffffff348aa5e188fffffffffffffd59c1f909c1b) * 2^8640) (fun _ => .leaf)

def tree1357 : Book := .node ((0x11c33f00000000000021e0554af49f000000000000298c0cb0d1af00000000000145965d0c9dae) + (0xe6e6cffffffffffffefe5b3bf36160000000000002566bc2fc2a00000000000002708815d0e9b) * 2^4608 + (0xc0776ffffffffffffffba2a0e7043e00000000000010cbec33d5a00000000000002a63e06f63e5) * 2^8640) (fun _ => .leaf)

def tree1358 : Book := .node ((0xba46f98588e0000000000005929156804f70000000000015ec0099a7d8b) + (-0x231f07e6c600000000000006ca6936e633ffffffffffffc51e385ee774) * 2^4608 + (-0xb8150857a27fffffffffffff0e2490ef636ffffffffffffc9e0cfd392e4) * 2^9216) (fun _ => .leaf)

def tree1359 : Book := .node ((0x1998fc4053cd0000000000004e8d21223e510000000000015ec0099a7d8b) + (-0x7a743e83fb8fffffffffffffc086df2507effffffffffffc51e385ee774) * 2^4608 + (-0xc0b93938fe9ffffffffffffede6c81a8e0bffffffffffffc9e0cfd392e4) * 2^9216) (fun _ => .leaf)

def tree1360 : Book := .node ((0x1f48aff00000000000078055a65289f000000000001836d4b148cae) + (0x110f4ffffffffffffe0271f6df02e0000000000004aad75aaebe5) * 2^4608 + (-0x1ee403c0000000000002042d001c87affffffffffffb13468294940) * 2^9792) (fun _ => .leaf)

def tree1361 : Book := .node ((0xeb2ce4a4a990000000000007005c359b300000000000001836d4b148cae) + (-0x49f883803ca0000000000001b517417c755ffffffffffffb5528a55141b) * 2^4608 + (-0xa1345e149dc0000000000000c76045dc86effffffffffffb13468294940) * 2^9792) (fun _ => .leaf)

def tree1362 : Book := .node ((0xbe1f900000000000058f6dd248b2f000000000001d24fa7d24f66) + (-0x3734b0000000000001f3544871f5effffffffffffc6bfd84983c7) * 2^4608 + (-0x145ef00000000000039c1988e3781ffffffffffffa798ccdf0066) * 2^10368) (fun _ => .leaf)

def tree1363 : Book := .node ((0x7772a5000000000000690962af0d24000000000001d24fa7d24f66) + (-0x2551a8000000000000266b55d625e3ffffffffffffc6bfd84983c7) * 2^4608 + (-0x486e790000000000002a952a896e46ffffffffffffa798ccdf0066) * 2^10368) (fun _ => .leaf)

def tree1364 : Book := .node ((0x708c470000000000022f88056f2792) + (-0x42760ffffffffffffe6bab92f634b) * 2^4608 + (-0x6a4b2a000000000000023b0cc4262d) * 2^10944) (fun _ => .leaf)

def tree1365 : Book := .node ((0x33f3a25634250000000000022f88056f2792) + (-0x1b1b9b4a30e2ffffffffffffe6bab92f634b) * 2^4608 + (-0x19d9ba1a113c000000000000023b0cc4262d) * 2^10944) (fun _ => .leaf)

def tree1366 : Book := .node ((0x80c9900000000000229d35514df9e) + (0x57844ffffffffffffcb1dff2675a6) * 2^4608 + (-0x2b763000000000000822780253041) * 2^11520) (fun _ => .leaf)

def tree1367 : Book := .node ((0x19d08701570100000000000229d35514df9e) + (-0x13dd44e9c49e00000000000034e200d98a5a) * 2^4608 + (-0x5f341edb45f000000000000822780253041) * 2^11520) (fun _ => .leaf)

def tree1368 : Book := .node ((0xfbf368a7cbaffffffffffff779e187341c4000000000000f933d7db7ca1000000000001318c6ffadab4fffffffffffe11e8567b483c) + (-0x74fd4ccdabfffffffffffffa1451de44f3800000000000144fe3e479335fffffffffffed65d4961a71fffffffffffff44e7f514b856) * 2^5184) (fun i => match i with
    | 9 => tree1144
    | 10 => tree1145
    | _ => .leaf)

def tree1369 : Book := .node ((0x17641765ba05ffffffffffff3535b1942c76000000000001a58b674c0c9a000000000000ad90b3ae05eafffffffffffe11e8567b483c) + (-0xf5e1e867039ffffffffffff60e795be1a1e000000000001de86bda8d1b7fffffffffffe6014ef572391ffffffffffff44e7f514b856) * 2^5184) (fun i => match i with
    | 9 => tree1144
    | 10 => tree1145
    | _ => .leaf)

def tree1370 : Book := .node ((0x3fa7a2305f80000000000000663eda039c1ffffffffffff0fd0d8b2574a000000000002fb11f3d57f12fffffffffffe83e89539b196) + (-0x8456fe9386fffffffffffffa222466650f000000000000018a0ac2fbb3000000000000204c4061395fffffffffffffa850845f8965) * 2^5184 + (-0x19fb6d9485efffffffffffff1dea1a5b92400000000000006aaf5beaab60000000000005ca5d472054affffffffffff43ca4b761653) * 2^5760) (fun _ => .leaf)

def tree1371 : Book := .node ((0xcf805a018b8ffffffffffffc4c207488dffffffffffffffa2c1aea15aa10000000000029ccf0a16498ffffffffffffe83e89539b196) + (-0x5f87c2beebbffffffffffffd4c30ee1559d0000000000004bb632ae7cb0fffffffffffff8581f05312fffffffffffffa850845f8965) * 2^5184 + (-0x4787692c9b0ffffffffffffe0398c525e2200000000000026596f4fb59400000000000049ee99c3e8e8ffffffffffff43ca4b761653) * 2^5760) (fun _ => .leaf)

def tree1372 : Book := .node ((0x886ba0000000000001aaf7665287dffffffffffff3a2e592cc519000000000001db6205512215ffffffffffffea5434ca8cb1) + (0x533484ed81fffffffffffffbe82ea0c782000000000000114ddb31fd79fffffffffffff4bdd2bb52700000000000001e879c0b5ec5) * 2^5184 + (0xd5470fffffffffffffcf62773eba70000000000002956678bdf7affffffffffff919521126dd300000000000087f9dd5ccd57) * 2^6336) (fun _ => .leaf)

def tree1373 : Book := .node ((0x1815c400000000000019b57fc0c414ffffffffffff47af66f8c9cb000000000001cf1b3e5b1634ffffffffffffea5434ca8cb1) + (0x103d1e00000000000001a480f79b5bfffffffffffffebf814cd0b400000000000000f7ae26ddcb0000000000001e879c0b5ec5) * 2^5184 + (0x6e8ceefffffffffffff7e946229e370000000000003cbdb76ea4bbffffffffffff8089059586cc00000000000087f9dd5ccd57) * 2^6336) (fun _ => .leaf)

def tree1374 : Book := .node ((0xc5f9d6c96d4ffffffffffffb35cb342a04b000000000000c8ec296a5b3c000000000000cf4c6338325d) + (0x1af004574effffffffffffffd5520353ae3fffffffffffffdcbcce4e5b200000000000029d5d7c4382e) * 2^5184 + (-0x1d318689284fffffffffffff824557f4999ffffffffffffec4feecc02bbfffffffffffff2d1edaed6d8) * 2^6912) (fun _ => .leaf)

def tree1375 : Book := .node ((0x516b8c07bb8ffffffffffffdab59ea0db81000000000000a1d24d10e32e000000000000cf4c6338325d) + (0x348348fb2b5fffffffffffff83dc1e7223900000000000002c3d369cc8600000000000029d5d7c4382e) * 2^5184 + (0x1fe35e3433cfffffffffffff22a658134470000000000002c22f8dec4e80000000000000d2e12512928) * 2^6912) (fun _ => .leaf)

def tree1376 : Book := .node ((0xd7130fffffffffffffffffff29c0f0000000000005e3530c6737d0000000000012709531692a4) + (-0xe512ffffffffffffffffffd7dbe0fffffffffffffdbfed3c60bcffffffffffffd97a959b7623) * 2^5184 + (-0x855b1ffffffffffffffffffe18c80fffffffffffff20a07021ef3ffffffffffffdf70ddf86651) * 2^7488) (fun _ => .leaf)

def tree1377 : Book := .node ((0xca86e8a4cf000000000000029b9987e79a0000000000005e76cf04a23a0000000000012709531692a4) + (-0xca86caaeb5fffffffffffffeeb2dff9763fffffffffffffe25aa1c499cffffffffffffd97a959b7623) * 2^5184 + (0x11c681ffffffffffffff77dc3fdd5e0000000000000e0c0aedd4c5000000000000208f220799af) * 2^7488) (fun _ => .leaf)

def tree1378 : Book := .node ((0x280fdd00000000000000000322f542000000000000735da76d17d90000000000013a09ceefdb78) + (-0x2527500000000000000000031653570000000000000dcec03ea6baffffffffffffc28c5e15f73d) * 2^5184 + (0x4a231000000000000000f96cbb6820000000000000035d4f30f1d00000000000026704f01ed5c) * 2^8064) (fun _ => .leaf)

def tree1379 : Book := .node ((0x1ba55700000000000001f0d16df26b000000000000789f4f7006600000000000013a09ceefdb78) + (0xc3b74fffffffffffffad8aeec4ce1fffffffffffff9fb3e9c99a40000000000003d73a1ea08c3) * 2^5184 + (0xae2af00000000000002aae269c865fffffffffffffdd69a6c487200000000000026704f01ed5c) * 2^8064) (fun _ => .leaf)

def tree1380 : Book := .node ((0x2750b7000000000000758fc39c86bb0000000000015dc06c298bd4) + (-0x1faf5f0000000000001450a0204ff1ffffffffffffc6cfde683f1a) * 2^5184 + (0x967ef7b881fffffffffffff11b371f6bb5000000000000352ba2df7e3f) * 2^8640) (fun _ => .leaf)

def tree1381 : Book := .node ((0x55eae348a6c0000000000007791babf804a0000000000015dc06c298bd4) + (-0xa22abf8920800000000000003fc3602b563ffffffffffffc6cfde683f1a) * 2^5184 + (0x31062407888ffffffffffffedf9c92f0339000000000000352ba2df7e3f) * 2^8640) (fun _ => .leaf)

def tree1382 : Book := .node ((0x32b3350000000000006ce72f3d975a0000000000018c5a7e0abb3e) + (-0x7d20000000000001eced6beb7ceffffffffffffc735b002b277) * 2^5184 + (-0x8091500000000000023d38f8a3c6cffffffffffffbb37aa7b4d21) * 2^9216) (fun _ => .leaf)

def tree1383 : Book := .node ((0x81813fb5b440000000000006d3b61da4e630000000000018c5a7e0abb3e) + (-0x81813ebaca900000000000015b7c8a30869ffffffffffffc735b002b277) * 2^5184 + (0x49c0262ffffffffffffdc7a100f171600000000000044c85584b2df) * 2^9216) (fun _ => .leaf)

def tree1384 : Book := .node ((0x2594e20000000000004f5d9f11213f000000000001ca2b751e5a4d) + (-0xc0a3800000000000026115e6bac37ffffffffffffd6341455cd92) * 2^5184 + (-0x151a3d000000000000294c409db89bffffffffffffc1c527b4424d) * 2^9792) (fun _ => .leaf)

def tree1385 : Book := .node ((0x5345f2ebd1f000000000000550160faa3da000000000001ca2b751e5a4d) + (-0x3e082609a8e000000000000259fd0b875a5ffffffffffffd6341455cd92) * 2^5184 + (-0x153dcba6cca00000000000025abf7190cdbffffffffffffc1c527b4424d) * 2^9792) (fun _ => .leaf)

def tree1386 : Book := .node ((0x53ffcd0000000000020e3ce023990b) + (-0x3d170fffffffffffff8709b61d79f) * 2^5184 + (-0x4dca34ffffffffffffecb56256e304) * 2^10368) (fun _ => .leaf)

def tree1387 : Book := .node ((0x29d753bcac4d0000000000020e3ce023990b) + (-0x1e5244ed2ef8fffffffffffff8709b61d79f) * 2^5184 + (-0x17dccd79e559ffffffffffffecb56256e304) * 2^10368) (fun _ => .leaf)

def tree1388 : Book := .node ((0x2eb3b00000000000225700ff7a907) + (0x769cfffffffffffff953068d78511) * 2^5184 + (0x373f7ffffffffffff69cc5a85badb) * 2^10944) (fun _ => .leaf)

def tree1389 : Book := .node ((0x93a63be9b7d00000000000225700ff7a907) + (-0x6ad294f953f0000000000006acf97287aef) * 2^5184 + (-0x28d3a5ed7aa0000000000009633a57a4525) * 2^10944) (fun _ => .leaf)

def tree1390 : Book := .node ((0x80b6a00000000000031681437ecc1fffffffffffea60da224c9e0000000000002f11c78ac8d37ffffffffffff279de0931ddf) + (0x3e64dfffffffffffff0dad8f62eb800000000000080f9c861018ffffffffffffef9845a01996400000000000144e02dd81ee2) * 2^5760) (fun _ => .leaf)

def tree1391 : Book := .node ((0x10af2100000000000039c958310f6bfffffffffffe861bfdd1dda50000000000030fc09a80af06ffffffffffff279de0931ddf) + (0x3b95c7ffffffffffffe235680d341a000000000000ba32d8d876ebfffffffffffec42c50bbca2c00000000000144e02dd81ee2) * 2^5760) (fun _ => .leaf)

def tree1392 : Book := .node ((0x253885a0446bffffffffffff2536fcc10519000000000001ad28295393aa0000000000005a3e1cf1b182) + (-0x788d189b1a2ffffffffffffd165f0a184580000000000003b32d78afec7ffffffffffffbf767cc89c32) * 2^5760 + (-0xcb893771667ffffffffffffae29402835d600000000000087c723f9ddb6ffffffffffff8145ce9f0394) * 2^6336) (fun _ => .leaf)

def tree1393 : Book := .node ((0x240bef033793ffffffffffff31e20a804ca3000000000001a1f1ba9b57bd0000000000005a3e1cf1b182) + (-0x36e98932bffffffffffffffe57a433e456e00000000000028cbcac01b55ffffffffffffbf767cc89c32) * 2^5760 + (-0x890f1ed2fd7ffffffffffffc2d198030d390000000000007341df169139ffffffffffff8145ce9f0394) * 2^6336) (fun _ => .leaf)

def tree1394 : Book := .node ((0x195a45712d00000000000000000027c76d00000000000045c5206e016a000000000001373c118de827) + (-0x195a01f595000000000000000000102d30ffffffffffffeae17bb34425fffffffffffffbf2c6a49b6f) * 2^5760 + (-0x3ca9bdfffffffffffffffffff8c36efffffffffffffca37d2c9e87ffffffffffffc24e1afcdbc1) * 2^6912) (fun _ => .leaf)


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
