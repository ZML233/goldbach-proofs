import Conjectures.ArxivProblems.KendallPerfect.P11Data0
import Conjectures.ArxivProblems.KendallPerfect.P11Data1
import Conjectures.ArxivProblems.KendallPerfect.P11Data10
import Conjectures.ArxivProblems.KendallPerfect.P11Data11
import Conjectures.ArxivProblems.KendallPerfect.P11Data12
import Conjectures.ArxivProblems.KendallPerfect.P11Data13
import Conjectures.ArxivProblems.KendallPerfect.P11Data14
import Conjectures.ArxivProblems.KendallPerfect.P11Data15
import Conjectures.ArxivProblems.KendallPerfect.P11Data16
import Conjectures.ArxivProblems.KendallPerfect.P11Data17
import Conjectures.ArxivProblems.KendallPerfect.P11Data18
import Conjectures.ArxivProblems.KendallPerfect.P11Data19
import Conjectures.ArxivProblems.KendallPerfect.P11Data2
import Conjectures.ArxivProblems.KendallPerfect.P11Data20
import Conjectures.ArxivProblems.KendallPerfect.P11Data21
import Conjectures.ArxivProblems.KendallPerfect.P11Data22
import Conjectures.ArxivProblems.KendallPerfect.P11Data23
import Conjectures.ArxivProblems.KendallPerfect.P11Data24
import Conjectures.ArxivProblems.KendallPerfect.P11Data25
import Conjectures.ArxivProblems.KendallPerfect.P11Data26
import Conjectures.ArxivProblems.KendallPerfect.P11Data27
import Conjectures.ArxivProblems.KendallPerfect.P11Data3
import Conjectures.ArxivProblems.KendallPerfect.P11Data4
import Conjectures.ArxivProblems.KendallPerfect.P11Data5
import Conjectures.ArxivProblems.KendallPerfect.P11Data6
import Conjectures.ArxivProblems.KendallPerfect.P11Data7
import Conjectures.ArxivProblems.KendallPerfect.P11Data8
import Conjectures.ArxivProblems.KendallPerfect.P11Data9

noncomputable section
namespace Kendall.Weights

namespace Case11
def shield := fanout 1 0x1fffff07ffff81ffffc07fffe01ffff007fff801fffc007ffe001fff0007ff8001ffc0007fe0001ff00007f80001fc00007e00001f000007800001c000006000001 * fence
def ops : List Job := [
  ⟨0,0,0,fanout 1 0x1ffffd07fffe81ffff407fffa01fffd007ffe801fff4007ffa001ffd0007fe8001ff40007fa0001fd00007e80001f400007a00001d0000068000014000000000001 * (radix-1)⟩,
  ⟨1,0,0,fanout 1 0x1ffffb07fffd81fffec07fff601fffb007ffd801ffec007ff6001ffb0007fd8001fec0007f60001fb00007d80001ec00007600001b0000058000000000006000001 * (radix-1)⟩,
  ⟨2,0,0,fanout 1 0x1ffff707fffb81fffdc07ffee01fff7007ffb801ffdc007fee001ff70007fb8001fdc0007ee0001f700007b80001dc00006e000017000000000001c000006000001 * (radix-1)⟩,
  ⟨3,0,0,fanout 1 0x1fffef07fff781fffbc07ffde01ffef007ff7801ffbc007fde001fef0007f78001fbc0007de0001ef00007780001bc00005e000000000007800001c000006000001 * (radix-1)⟩,
  ⟨4,0,0,fanout 1 0x1fffdf07ffef81fff7c07ffbe01ffdf007fef801ff7c007fbe001fdf0007ef8001f7c0007be0001df00006f800017c00000000001f000007800001c000006000001 * (radix-1)⟩,
  ⟨5,0,0,fanout 1 0x1fffbf07ffdf81ffefc07ff7e01ffbf007fdf801fefc007f7e001fbf0007df8001efc00077e0001bf00005f800000000007e00001f000007800001c000006000001 * (radix-1)⟩,
  ⟨6,0,0,fanout 1 0x1fff7f07ffbf81ffdfc07fefe01ff7f007fbf801fdfc007efe001f7f0007bf8001dfc0006fe00017f00000000001fc00007e00001f000007800001c000006000001 * (radix-1)⟩,
  ⟨7,0,0,fanout 1 0x1ffeff07ff7f81ffbfc07fdfe01feff007f7f801fbfc007dfe001eff00077f8001bfc0005fe00000000007f80001fc00007e00001f000007800001c000006000001 * (radix-1)⟩,
  ⟨8,0,0,fanout 1 0x1ffdff07feff81ff7fc07fbfe01fdff007eff801f7fc007bfe001dff0006ff80017fc0000000001ff00007f80001fc00007e00001f000007800001c000006000001 * (radix-1)⟩,
  ⟨9,0,0,fanout 1 0x1ffbff07fdff81feffc07f7fe01fbff007dff801effc0077fe001bff0005ff80000000007fe0001ff00007f80001fc00007e00001f000007800001c000006000001 * (radix-1)⟩,
  ⟨10,0,0,fanout 1 0x1ff7ff07fbff81fdffc07effe01f7ff007bff801dffc006ffe0017ff0000000001ffc0007fe0001ff00007f80001fc00007e00001f000007800001c000006000001 * (radix-1)⟩,
  ⟨11,0,0,fanout 1 0x1fefff07f7ff81fbffc07dffe01efff0077ff801bffc005ffe0000000007ff8001ffc0007fe0001ff00007f80001fc00007e00001f000007800001c000006000001 * (radix-1)⟩,
  ⟨12,0,0,fanout 1 0x1fdfff07efff81f7ffc07bffe01dfff006fff8017ffc000000001fff0007ff8001ffc0007fe0001ff00007f80001fc00007e00001f000007800001c000006000001 * (radix-1)⟩,
  ⟨13,0,0,fanout 1 0x1fbfff07dfff81efffc077ffe01bfff005fff8000000007ffe001fff0007ff8001ffc0007fe0001ff00007f80001fc00007e00001f000007800001c000006000001 * (radix-1)⟩,
  ⟨14,0,0,fanout 1 0x1f7fff07bfff81dfffc06fffe017fff000000001fffc007ffe001fff0007ff8001ffc0007fe0001ff00007f80001fc00007e00001f000007800001c000006000001 * (radix-1)⟩,
  ⟨15,0,0,fanout 1 0x1effff077fff81bfffc05fffe000000007fff801fffc007ffe001fff0007ff8001ffc0007fe0001ff00007f80001fc00007e00001f000007800001c000006000001 * (radix-1)⟩,
  ⟨16,0,0,fanout 1 0x1dffff06ffff817fffc00000001ffff007fff801fffc007ffe001fff0007ff8001ffc0007fe0001ff00007f80001fc00007e00001f000007800001c000006000001 * (radix-1)⟩,
  ⟨17,0,0,fanout 1 0x1bffff05ffff800000007fffe01ffff007fff801fffc007ffe001fff0007ff8001ffc0007fe0001ff00007f80001fc00007e00001f000007800001c000006000001 * (radix-1)⟩,
  ⟨18,0,0,fanout 1 0x17ffff00000001ffffc07fffe01ffff007fff801fffc007ffe001fff0007ff8001ffc0007fe0001ff00007f80001fc00007e00001f000007800001c000006000001 * (radix-1)⟩,
  ⟨20,0,0,fanout 1 0x1fffff07ffff81ffffc07fffe01ffff007fff801fffc007ffe001fff0007ff8001ffc0007fe0001ff00007f80001fc00007e00001f000007800001c000006000001 * (radix-1)⟩,
  ⟨20,0,0,fanout 1 0x10000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001 * (radix-1)⟩,
  ⟨20,0,1,fanout 1 0x1ffffe07ffff01ffff807fffc01fffe007fff001fff8007ffc001ffe0007ff0001ff80007fc0001fe00007f00001f800007c00001e0000070000018000004000000 * (radix-1)⟩,
  ⟨20,0,25,fanout 1 0xfffff03ffff80ffffc03fffe00ffff003fff800fffc003ffe000fff0003ff8000ffc0003fe0000ff00003f80000fc00003e00000f000003800000c000002000000 * (radix-1)⟩,
  ⟨20,1,0,fanout 1 0xfffff03ffff80ffffc03fffe00ffff003fff800fffc003ffe000fff0003ff8000ffc0003fe0000ff00003f80000fc00003e00000f000003800000c000002000000 * (radix-1)⟩,
  ⟨20,25,0,fanout 1 0x7ffff81ffffc07fffe01ffff007fff801fffc007ffe001fff0007ff8001ffc0007fe0001ff00007f80001fc00007e00001f000007800001c000006000001 * (radix-1)⟩]


theorem positions : (frames 10).all (audit 20 shield ops) = true := by decide +kernel
theorem sortedKeys : census.ordered 0 (2^20) = true := by decide +kernel
theorem rootEstimate : entry 10 1767404468510392320000 ops census = true := by decide +kernel

end Case11
end Kendall.Weights
