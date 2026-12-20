import Conjectures.Erdos.P114.M1436
import Conjectures.Erdos.P114.M1414
import Conjectures.Erdos.P114.M1394
section
open Inclusion
namespace EHP.QuarticCertificates.S2P032To036
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterRange 32 36) 60
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-6906885) 24) (Dyadic.ofIntWithPrec (-5925429) 24)), (.Icc (Dyadic.ofIntWithPrec (-15952127) 24) (Dyadic.ofIntWithPrec (-15069237) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 6812273 24) (Dyadic.ofIntWithPrec 8101248 24)), (.Icc (Dyadic.ofIntWithPrec 12422481 24) (Dyadic.ofIntWithPrec 13595440 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 7615197 24) (Dyadic.ofIntWithPrec 8558248 24)), (.Icc (Dyadic.ofIntWithPrec (-241948) 24) (Dyadic.ofIntWithPrec 833776 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-14958998) 24) (Dyadic.ofIntWithPrec (-14767040) 24)), (.Icc (Dyadic.ofIntWithPrec (-2043387) 24) (Dyadic.ofIntWithPrec (-1777786) 24))⟩
  F := (3774479 / 4194304)
  G := (8265721 / 16777216)
  gamma := (14313395 / 16777216)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel
end EHP.QuarticCertificates.S2P032To036
end
section
open Inclusion
namespace EHP.QuarticCertificates.S2P032To036
def rectangle000 : GridRectangle := ⟨88, 96, 88, 96⟩
def rectangle001 : GridRectangle := ⟨64, 72, 104, 112⟩
def rectangle002 : GridRectangle := ⟨72, 80, 96, 104⟩
def rectangle003 : GridRectangle := ⟨72, 80, 104, 112⟩
def rectangle004 : GridRectangle := ⟨64, 72, 112, 120⟩
def rectangle005 : GridRectangle := ⟨64, 72, 120, 128⟩
def rectangle006 : GridRectangle := ⟨72, 80, 112, 120⟩
def rectangle007 : GridRectangle := ⟨72, 80, 120, 128⟩
def rectangle008 : GridRectangle := ⟨80, 88, 96, 104⟩
def rectangle009 : GridRectangle := ⟨80, 88, 104, 112⟩
def rectangle010 : GridRectangle := ⟨88, 96, 96, 104⟩
def rectangle011 : GridRectangle := ⟨88, 96, 104, 112⟩
def rectangle012 : GridRectangle := ⟨80, 88, 112, 120⟩
def rectangle013 : GridRectangle := ⟨96, 104, 88, 96⟩
def rectangle014 : GridRectangle := ⟨104, 112, 88, 96⟩
def rectangle015 : GridRectangle := ⟨112, 120, 88, 96⟩
def rectangle016 : GridRectangle := ⟨96, 104, 96, 104⟩
def rectangle017 : GridRectangle := ⟨104, 112, 96, 104⟩
def rectangle018 : GridRectangle := ⟨112, 120, 96, 104⟩
def rectangle019 : GridRectangle := ⟨120, 128, 96, 104⟩
def rectangle020 : GridRectangle := ⟨120, 128, 120, 128⟩
def rectangle021 : GridRectangle := ⟨120, 128, 128, 136⟩
def rectangle022 : GridRectangle := ⟨128, 136, 104, 112⟩
def rectangle023 : GridRectangle := ⟨128, 136, 112, 120⟩
def rectangle024 : GridRectangle := ⟨128, 136, 120, 128⟩
def rectangle025 : GridRectangle := ⟨136, 144, 112, 120⟩
def rectangle026 : GridRectangle := ⟨136, 144, 120, 128⟩
def rectangle027 : GridRectangle := ⟨144, 152, 120, 128⟩
def rectangle028 : GridRectangle := ⟨128, 136, 128, 136⟩
def rectangle029 : GridRectangle := ⟨136, 144, 128, 136⟩
def rectangle030 : GridRectangle := ⟨184, 192, 144, 152⟩
def rectangle031 : GridRectangle := ⟨192, 200, 136, 144⟩
def rectangle032 : GridRectangle := ⟨192, 200, 144, 152⟩
def rectangle033 : GridRectangle := ⟨60, 64, 104, 112⟩
def rectangle034 : GridRectangle := ⟨56, 60, 112, 120⟩
def rectangle035 : GridRectangle := ⟨60, 64, 112, 120⟩
def rectangle036 : GridRectangle := ⟨56, 60, 120, 128⟩
def rectangle037 : GridRectangle := ⟨60, 64, 120, 128⟩
def rectangle038 : GridRectangle := ⟨80, 84, 88, 96⟩
def rectangle039 : GridRectangle := ⟨84, 88, 88, 96⟩
def rectangle040 : GridRectangle := ⟨68, 72, 96, 104⟩
def rectangle041 : GridRectangle := ⟨80, 84, 120, 128⟩
def rectangle042 : GridRectangle := ⟨84, 88, 120, 128⟩
def rectangle043 : GridRectangle := ⟨88, 92, 112, 120⟩
def rectangle044 : GridRectangle := ⟨88, 92, 120, 128⟩
def rectangle045 : GridRectangle := ⟨120, 124, 88, 96⟩
def rectangle046 : GridRectangle := ⟨96, 100, 104, 112⟩
def rectangle047 : GridRectangle := ⟨100, 104, 104, 112⟩
def rectangle048 : GridRectangle := ⟨120, 124, 104, 112⟩
def rectangle049 : GridRectangle := ⟨124, 128, 104, 112⟩
def rectangle050 : GridRectangle := ⟨116, 120, 120, 128⟩
def rectangle051 : GridRectangle := ⟨120, 124, 112, 120⟩
def rectangle052 : GridRectangle := ⟨124, 128, 112, 120⟩
def rectangle053 : GridRectangle := ⟨116, 120, 128, 136⟩
def rectangle054 : GridRectangle := ⟨128, 132, 96, 104⟩
def rectangle055 : GridRectangle := ⟨132, 136, 96, 104⟩
def rectangle056 : GridRectangle := ⟨136, 140, 104, 112⟩
def rectangle057 : GridRectangle := ⟨140, 144, 104, 112⟩
def rectangle058 : GridRectangle := ⟨144, 148, 112, 120⟩
def rectangle059 : GridRectangle := ⟨148, 152, 112, 120⟩
def rectangle060 : GridRectangle := ⟨152, 156, 120, 128⟩
def rectangle061 : GridRectangle := ⟨156, 160, 120, 128⟩
def rectangle062 : GridRectangle := ⟨128, 132, 136, 144⟩
def rectangle063 : GridRectangle := ⟨132, 136, 136, 144⟩
def rectangle064 : GridRectangle := ⟨144, 148, 128, 136⟩
def rectangle065 : GridRectangle := ⟨148, 152, 128, 136⟩
def rectangle066 : GridRectangle := ⟨168, 172, 152, 160⟩
def rectangle067 : GridRectangle := ⟨172, 176, 152, 160⟩
def rectangle068 : GridRectangle := ⟨184, 188, 136, 144⟩
def rectangle069 : GridRectangle := ⟨188, 192, 136, 144⟩
def rectangle070 : GridRectangle := ⟨176, 180, 144, 152⟩
def rectangle071 : GridRectangle := ⟨180, 184, 144, 152⟩
def rectangle072 : GridRectangle := ⟨176, 180, 152, 160⟩
def rectangle073 : GridRectangle := ⟨180, 184, 152, 160⟩
def rectangle074 : GridRectangle := ⟨192, 196, 128, 136⟩
def rectangle075 : GridRectangle := ⟨196, 200, 128, 136⟩
def rectangle076 : GridRectangle := ⟨200, 204, 128, 136⟩
def rectangle077 : GridRectangle := ⟨200, 204, 136, 144⟩
def rectangle078 : GridRectangle := ⟨204, 208, 136, 144⟩
def rectangle079 : GridRectangle := ⟨208, 212, 136, 144⟩
def rectangle080 : GridRectangle := ⟨56, 60, 108, 112⟩
def rectangle081 : GridRectangle := ⟨52, 56, 112, 116⟩
def rectangle082 : GridRectangle := ⟨52, 56, 116, 120⟩
def rectangle083 : GridRectangle := ⟨48, 52, 120, 124⟩
def rectangle084 : GridRectangle := ⟨48, 52, 124, 128⟩
def rectangle085 : GridRectangle := ⟨52, 56, 120, 124⟩
def rectangle086 : GridRectangle := ⟨52, 56, 124, 128⟩
def rectangle087 : GridRectangle := ⟨72, 76, 92, 96⟩
def rectangle088 : GridRectangle := ⟨76, 80, 92, 96⟩
def rectangle089 : GridRectangle := ⟨92, 96, 84, 88⟩
def rectangle090 : GridRectangle := ⟨64, 68, 100, 104⟩
def rectangle091 : GridRectangle := ⟨92, 96, 112, 116⟩
def rectangle092 : GridRectangle := ⟨92, 96, 116, 120⟩
def rectangle093 : GridRectangle := ⟨92, 96, 120, 124⟩
def rectangle094 : GridRectangle := ⟨92, 96, 124, 128⟩
def rectangle095 : GridRectangle := ⟨96, 100, 84, 88⟩
def rectangle096 : GridRectangle := ⟨100, 104, 84, 88⟩
def rectangle097 : GridRectangle := ⟨104, 108, 84, 88⟩
def rectangle098 : GridRectangle := ⟨108, 112, 84, 88⟩
def rectangle099 : GridRectangle := ⟨112, 116, 84, 88⟩
def rectangle100 : GridRectangle := ⟨124, 128, 88, 92⟩
def rectangle101 : GridRectangle := ⟨124, 128, 92, 96⟩
def rectangle102 : GridRectangle := ⟨104, 108, 104, 108⟩
def rectangle103 : GridRectangle := ⟨104, 108, 108, 112⟩
def rectangle104 : GridRectangle := ⟨108, 112, 104, 108⟩
def rectangle105 : GridRectangle := ⟨108, 112, 108, 112⟩
def rectangle106 : GridRectangle := ⟨96, 100, 112, 116⟩
def rectangle107 : GridRectangle := ⟨96, 100, 116, 120⟩
def rectangle108 : GridRectangle := ⟨100, 104, 112, 116⟩
def rectangle109 : GridRectangle := ⟨112, 116, 104, 108⟩
def rectangle110 : GridRectangle := ⟨112, 116, 108, 112⟩
def rectangle111 : GridRectangle := ⟨116, 120, 104, 108⟩
def rectangle112 : GridRectangle := ⟨116, 120, 108, 112⟩
def rectangle113 : GridRectangle := ⟨112, 116, 112, 116⟩
def rectangle114 : GridRectangle := ⟨116, 120, 112, 116⟩
def rectangle115 : GridRectangle := ⟨116, 120, 116, 120⟩
def rectangle116 : GridRectangle := ⟨112, 116, 124, 128⟩
def rectangle117 : GridRectangle := ⟨56, 60, 128, 132⟩
def rectangle118 : GridRectangle := ⟨60, 64, 128, 132⟩
def rectangle119 : GridRectangle := ⟨64, 68, 128, 132⟩
def rectangle120 : GridRectangle := ⟨68, 72, 128, 132⟩
def rectangle121 : GridRectangle := ⟨68, 72, 132, 136⟩
def rectangle122 : GridRectangle := ⟨72, 76, 128, 132⟩
def rectangle123 : GridRectangle := ⟨72, 76, 132, 136⟩
def rectangle124 : GridRectangle := ⟨76, 80, 128, 132⟩
def rectangle125 : GridRectangle := ⟨76, 80, 132, 136⟩
def rectangle126 : GridRectangle := ⟨80, 84, 128, 132⟩
def rectangle127 : GridRectangle := ⟨80, 84, 132, 136⟩
def rectangle128 : GridRectangle := ⟨84, 88, 128, 132⟩
def rectangle129 : GridRectangle := ⟨88, 92, 128, 132⟩
def rectangle130 : GridRectangle := ⟨112, 116, 128, 132⟩
def rectangle131 : GridRectangle := ⟨120, 124, 136, 140⟩
def rectangle132 : GridRectangle := ⟨124, 128, 136, 140⟩
def rectangle133 : GridRectangle := ⟨124, 128, 140, 144⟩
def rectangle134 : GridRectangle := ⟨128, 132, 92, 96⟩
def rectangle135 : GridRectangle := ⟨136, 140, 100, 104⟩
def rectangle136 : GridRectangle := ⟨144, 148, 108, 112⟩
def rectangle137 : GridRectangle := ⟨148, 152, 108, 112⟩
def rectangle138 : GridRectangle := ⟨152, 156, 112, 116⟩
def rectangle139 : GridRectangle := ⟨152, 156, 116, 120⟩
def rectangle140 : GridRectangle := ⟨156, 160, 116, 120⟩
def rectangle141 : GridRectangle := ⟨196, 200, 124, 128⟩
def rectangle142 : GridRectangle := ⟨200, 204, 124, 128⟩
def rectangle143 : GridRectangle := ⟨136, 140, 136, 140⟩
def rectangle144 : GridRectangle := ⟨136, 140, 140, 144⟩
def rectangle145 : GridRectangle := ⟨140, 144, 136, 140⟩
def rectangle146 : GridRectangle := ⟨140, 144, 140, 144⟩
def rectangle147 : GridRectangle := ⟨132, 136, 144, 148⟩
def rectangle148 : GridRectangle := ⟨144, 148, 136, 140⟩
def rectangle149 : GridRectangle := ⟨152, 156, 128, 132⟩
def rectangle150 : GridRectangle := ⟨152, 156, 132, 136⟩
def rectangle151 : GridRectangle := ⟨156, 160, 128, 132⟩
def rectangle152 : GridRectangle := ⟨172, 176, 140, 144⟩
def rectangle153 : GridRectangle := ⟨160, 164, 152, 156⟩
def rectangle154 : GridRectangle := ⟨160, 164, 156, 160⟩
def rectangle155 : GridRectangle := ⟨164, 168, 152, 156⟩
def rectangle156 : GridRectangle := ⟨164, 168, 156, 160⟩
def rectangle157 : GridRectangle := ⟨168, 172, 148, 152⟩
def rectangle158 : GridRectangle := ⟨172, 176, 144, 148⟩
def rectangle159 : GridRectangle := ⟨172, 176, 148, 152⟩
def rectangle160 : GridRectangle := ⟨180, 184, 132, 136⟩
def rectangle161 : GridRectangle := ⟨176, 180, 136, 140⟩
def rectangle162 : GridRectangle := ⟨176, 180, 140, 144⟩
def rectangle163 : GridRectangle := ⟨180, 184, 136, 140⟩
def rectangle164 : GridRectangle := ⟨180, 184, 140, 144⟩
def rectangle165 : GridRectangle := ⟨184, 188, 128, 132⟩
def rectangle166 : GridRectangle := ⟨184, 188, 132, 136⟩
def rectangle167 : GridRectangle := ⟨188, 192, 128, 132⟩
def rectangle168 : GridRectangle := ⟨188, 192, 132, 136⟩
def rectangle169 : GridRectangle := ⟨184, 188, 152, 156⟩
def rectangle170 : GridRectangle := ⟨184, 188, 156, 160⟩
def rectangle171 : GridRectangle := ⟨188, 192, 152, 156⟩
def rectangle172 : GridRectangle := ⟨204, 208, 128, 132⟩
def rectangle173 : GridRectangle := ⟨204, 208, 132, 136⟩
def rectangle174 : GridRectangle := ⟨192, 196, 152, 156⟩
def rectangle175 : GridRectangle := ⟨200, 204, 144, 148⟩
def rectangle176 : GridRectangle := ⟨200, 204, 148, 152⟩
def rectangle177 : GridRectangle := ⟨204, 208, 144, 148⟩
def rectangle178 : GridRectangle := ⟨208, 212, 128, 132⟩
def rectangle179 : GridRectangle := ⟨208, 212, 132, 136⟩
def rectangle180 : GridRectangle := ⟨212, 216, 132, 136⟩
def rectangle181 : GridRectangle := ⟨212, 216, 136, 140⟩
def rectangle182 : GridRectangle := ⟨212, 216, 140, 144⟩
def rectangle183 : GridRectangle := ⟨46, 48, 120, 124⟩
def rectangle184 : GridRectangle := ⟨44, 46, 124, 128⟩
def rectangle185 : GridRectangle := ⟨46, 48, 124, 128⟩
def rectangle186 : GridRectangle := ⟨54, 56, 108, 112⟩
def rectangle187 : GridRectangle := ⟨62, 64, 100, 104⟩
def rectangle188 : GridRectangle := ⟨58, 60, 104, 108⟩
def rectangle189 : GridRectangle := ⟨48, 50, 116, 120⟩
def rectangle190 : GridRectangle := ⟨50, 52, 116, 120⟩
def rectangle191 : GridRectangle := ⟨100, 102, 116, 120⟩
def rectangle192 : GridRectangle := ⟨96, 98, 120, 124⟩
def rectangle193 : GridRectangle := ⟨98, 100, 120, 124⟩
def rectangle194 : GridRectangle := ⟨96, 98, 124, 128⟩
def rectangle195 : GridRectangle := ⟨104, 106, 112, 116⟩
def rectangle196 : GridRectangle := ⟨106, 108, 112, 116⟩
def rectangle197 : GridRectangle := ⟨108, 110, 112, 116⟩
def rectangle198 : GridRectangle := ⟨110, 112, 112, 116⟩
def rectangle199 : GridRectangle := ⟨110, 112, 124, 128⟩
def rectangle200 : GridRectangle := ⟨112, 114, 116, 120⟩
def rectangle201 : GridRectangle := ⟨114, 116, 116, 120⟩
def rectangle202 : GridRectangle := ⟨112, 114, 120, 124⟩
def rectangle203 : GridRectangle := ⟨114, 116, 120, 124⟩
def rectangle204 : GridRectangle := ⟨48, 50, 128, 132⟩
def rectangle205 : GridRectangle := ⟨50, 52, 128, 132⟩
def rectangle206 : GridRectangle := ⟨52, 54, 128, 132⟩
def rectangle207 : GridRectangle := ⟨54, 56, 128, 132⟩
def rectangle208 : GridRectangle := ⟨62, 64, 132, 136⟩
def rectangle209 : GridRectangle := ⟨64, 66, 132, 136⟩
def rectangle210 : GridRectangle := ⟨66, 68, 132, 136⟩
def rectangle211 : GridRectangle := ⟨84, 86, 132, 136⟩
def rectangle212 : GridRectangle := ⟨86, 88, 132, 136⟩
def rectangle213 : GridRectangle := ⟨92, 94, 128, 132⟩
def rectangle214 : GridRectangle := ⟨108, 110, 128, 132⟩
def rectangle215 : GridRectangle := ⟨110, 112, 128, 132⟩
def rectangle216 : GridRectangle := ⟨112, 114, 132, 136⟩
def rectangle217 : GridRectangle := ⟨114, 116, 132, 136⟩
def rectangle218 : GridRectangle := ⟨116, 118, 136, 140⟩
def rectangle219 : GridRectangle := ⟨118, 120, 136, 140⟩
def rectangle220 : GridRectangle := ⟨122, 124, 140, 144⟩
def rectangle221 : GridRectangle := ⟨132, 134, 92, 96⟩
def rectangle222 : GridRectangle := ⟨136, 138, 96, 100⟩
def rectangle223 : GridRectangle := ⟨138, 140, 96, 100⟩
def rectangle224 : GridRectangle := ⟨140, 142, 100, 104⟩
def rectangle225 : GridRectangle := ⟨142, 144, 100, 104⟩
def rectangle226 : GridRectangle := ⟨144, 146, 104, 108⟩
def rectangle227 : GridRectangle := ⟨146, 148, 104, 108⟩
def rectangle228 : GridRectangle := ⟨160, 162, 120, 124⟩
def rectangle229 : GridRectangle := ⟨160, 162, 124, 128⟩
def rectangle230 : GridRectangle := ⟨162, 164, 124, 128⟩
def rectangle231 : GridRectangle := ⟨192, 194, 124, 128⟩
def rectangle232 : GridRectangle := ⟨194, 196, 124, 128⟩
def rectangle233 : GridRectangle := ⟨204, 206, 124, 128⟩
def rectangle234 : GridRectangle := ⟨206, 208, 124, 128⟩
def rectangle235 : GridRectangle := ⟨208, 210, 124, 128⟩
def rectangle236 : GridRectangle := ⟨210, 212, 124, 128⟩
def rectangle237 : GridRectangle := ⟨128, 130, 144, 148⟩
def rectangle238 : GridRectangle := ⟨130, 132, 144, 148⟩
def rectangle239 : GridRectangle := ⟨136, 138, 144, 148⟩
def rectangle240 : GridRectangle := ⟨138, 140, 144, 148⟩
def rectangle241 : GridRectangle := ⟨140, 142, 144, 148⟩
def rectangle242 : GridRectangle := ⟨144, 146, 140, 144⟩
def rectangle243 : GridRectangle := ⟨148, 150, 136, 140⟩
def rectangle244 : GridRectangle := ⟨150, 152, 136, 140⟩
def rectangle245 : GridRectangle := ⟨156, 158, 132, 136⟩
def rectangle246 : GridRectangle := ⟨152, 154, 152, 156⟩
def rectangle247 : GridRectangle := ⟨154, 156, 152, 156⟩
def rectangle248 : GridRectangle := ⟨156, 158, 152, 156⟩
def rectangle249 : GridRectangle := ⟨158, 160, 152, 156⟩
def rectangle250 : GridRectangle := ⟨156, 158, 156, 160⟩
def rectangle251 : GridRectangle := ⟨158, 160, 156, 160⟩
def rectangle252 : GridRectangle := ⟨160, 162, 128, 132⟩
def rectangle253 : GridRectangle := ⟨174, 176, 136, 140⟩
def rectangle254 : GridRectangle := ⟨164, 166, 148, 152⟩
def rectangle255 : GridRectangle := ⟨166, 168, 148, 152⟩
def rectangle256 : GridRectangle := ⟨168, 170, 144, 148⟩
def rectangle257 : GridRectangle := ⟨170, 172, 144, 148⟩
def rectangle258 : GridRectangle := ⟨178, 180, 132, 136⟩
def rectangle259 : GridRectangle := ⟨182, 184, 128, 132⟩
def rectangle260 : GridRectangle := ⟨196, 198, 152, 156⟩
def rectangle261 : GridRectangle := ⟨204, 206, 148, 152⟩
def rectangle262 : GridRectangle := ⟨212, 214, 128, 132⟩
def rectangle263 : GridRectangle := ⟨214, 216, 128, 132⟩
def rectangle264 : GridRectangle := ⟨216, 218, 128, 132⟩
def rectangle265 : GridRectangle := ⟨216, 218, 132, 136⟩
def rectangle266 : GridRectangle := ⟨218, 220, 132, 136⟩
def rectangle267 : GridRectangle := ⟨220, 222, 132, 136⟩
def rectangle268 : GridRectangle := ⟨216, 218, 136, 140⟩
def rectangle269 : GridRectangle := ⟨218, 220, 136, 140⟩
def rectangle270 : GridRectangle := ⟨208, 210, 144, 148⟩
def rectangle271 : GridRectangle := ⟨210, 212, 144, 148⟩
def rectangle272 : GridRectangle := ⟨46, 48, 118, 120⟩
def rectangle273 : GridRectangle := ⟨42, 44, 126, 128⟩
def rectangle274 : GridRectangle := ⟨44, 46, 122, 124⟩
def rectangle275 : GridRectangle := ⟨52, 54, 110, 112⟩

def lit (k₀ k₁ j₀ j₁ : ℕ) : Bool :=
  witnessRectangleCheck TrigTable.entry 4 k₀ k₁ j₀ j₁ input.F input.G input.E input.J input.C input.Z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem block0 : ((((((lit 42 44 126 128 = true ∧ lit 44 46 122 124 = true) ∧ (lit 44 46 124 128 = true ∧ lit 46 48 118 120 = true)) ∧ ((lit 46 48 120 124 = true ∧ lit 46 48 124 128 = true) ∧ (lit 48 50 116 120 = true ∧ lit 48 50 128 132 = true))) ∧ (((lit 48 52 120 124 = true ∧ lit 48 52 124 128 = true) ∧ (lit 50 52 116 120 = true ∧ lit 50 52 128 132 = true)) ∧ ((lit 52 54 110 112 = true ∧ lit 52 54 128 132 = true) ∧ (lit 52 56 112 116 = true ∧ lit 52 56 116 120 = true)))) ∧ ((((lit 52 56 120 124 = true ∧ lit 52 56 124 128 = true) ∧ (lit 54 56 108 112 = true ∧ lit 54 56 128 132 = true)) ∧ ((lit 56 60 108 112 = true ∧ lit 56 60 112 120 = true) ∧ (lit 56 60 120 128 = true ∧ lit 56 60 128 132 = true))) ∧ (((lit 58 60 104 108 = true ∧ lit 60 64 104 112 = true) ∧ (lit 60 64 112 120 = true ∧ lit 60 64 120 128 = true)) ∧ ((lit 60 64 128 132 = true ∧ lit 62 64 100 104 = true) ∧ (lit 62 64 132 136 = true ∧ lit 64 66 132 136 = true))))) ∧ (((((lit 64 68 100 104 = true ∧ lit 64 68 128 132 = true) ∧ (lit 64 72 104 112 = true ∧ lit 64 72 112 120 = true)) ∧ ((lit 64 72 120 128 = true ∧ lit 66 68 132 136 = true) ∧ (lit 68 72 96 104 = true ∧ lit 68 72 128 132 = true))) ∧ (((lit 68 72 132 136 = true ∧ lit 72 76 92 96 = true) ∧ (lit 72 76 128 132 = true ∧ lit 72 76 132 136 = true)) ∧ ((lit 72 80 96 104 = true ∧ lit 72 80 104 112 = true) ∧ (lit 72 80 112 120 = true ∧ lit 72 80 120 128 = true)))) ∧ ((((lit 76 80 92 96 = true ∧ lit 76 80 128 132 = true) ∧ (lit 76 80 132 136 = true ∧ lit 80 84 88 96 = true)) ∧ ((lit 80 84 120 128 = true ∧ lit 80 84 128 132 = true) ∧ (lit 80 84 132 136 = true ∧ lit 80 88 96 104 = true))) ∧ (((lit 80 88 104 112 = true ∧ lit 80 88 112 120 = true) ∧ (lit 84 86 132 136 = true ∧ lit 84 88 88 96 = true)) ∧ ((lit 84 88 120 128 = true ∧ lit 84 88 128 132 = true) ∧ (lit 86 88 132 136 = true ∧ lit 88 92 112 120 = true)))))) := by
  decide +kernel
theorem checked273 : quarticRectangleCheck TrigTable.entry input rectangle273 = true := block0.1.1.1.1.1.1
theorem checked274 : quarticRectangleCheck TrigTable.entry input rectangle274 = true := block0.1.1.1.1.1.2
theorem checked184 : quarticRectangleCheck TrigTable.entry input rectangle184 = true := block0.1.1.1.1.2.1
theorem checked272 : quarticRectangleCheck TrigTable.entry input rectangle272 = true := block0.1.1.1.1.2.2
theorem checked183 : quarticRectangleCheck TrigTable.entry input rectangle183 = true := block0.1.1.1.2.1.1
theorem checked185 : quarticRectangleCheck TrigTable.entry input rectangle185 = true := block0.1.1.1.2.1.2
theorem checked189 : quarticRectangleCheck TrigTable.entry input rectangle189 = true := block0.1.1.1.2.2.1
theorem checked204 : quarticRectangleCheck TrigTable.entry input rectangle204 = true := block0.1.1.1.2.2.2
theorem checked083 : quarticRectangleCheck TrigTable.entry input rectangle083 = true := block0.1.1.2.1.1.1
theorem checked084 : quarticRectangleCheck TrigTable.entry input rectangle084 = true := block0.1.1.2.1.1.2
theorem checked190 : quarticRectangleCheck TrigTable.entry input rectangle190 = true := block0.1.1.2.1.2.1
theorem checked205 : quarticRectangleCheck TrigTable.entry input rectangle205 = true := block0.1.1.2.1.2.2
theorem checked275 : quarticRectangleCheck TrigTable.entry input rectangle275 = true := block0.1.1.2.2.1.1
theorem checked206 : quarticRectangleCheck TrigTable.entry input rectangle206 = true := block0.1.1.2.2.1.2
theorem checked081 : quarticRectangleCheck TrigTable.entry input rectangle081 = true := block0.1.1.2.2.2.1
theorem checked082 : quarticRectangleCheck TrigTable.entry input rectangle082 = true := block0.1.1.2.2.2.2
theorem checked085 : quarticRectangleCheck TrigTable.entry input rectangle085 = true := block0.1.2.1.1.1.1
theorem checked086 : quarticRectangleCheck TrigTable.entry input rectangle086 = true := block0.1.2.1.1.1.2
theorem checked186 : quarticRectangleCheck TrigTable.entry input rectangle186 = true := block0.1.2.1.1.2.1
theorem checked207 : quarticRectangleCheck TrigTable.entry input rectangle207 = true := block0.1.2.1.1.2.2
theorem checked080 : quarticRectangleCheck TrigTable.entry input rectangle080 = true := block0.1.2.1.2.1.1
theorem checked034 : quarticRectangleCheck TrigTable.entry input rectangle034 = true := block0.1.2.1.2.1.2
theorem checked036 : quarticRectangleCheck TrigTable.entry input rectangle036 = true := block0.1.2.1.2.2.1
theorem checked117 : quarticRectangleCheck TrigTable.entry input rectangle117 = true := block0.1.2.1.2.2.2
theorem checked188 : quarticRectangleCheck TrigTable.entry input rectangle188 = true := block0.1.2.2.1.1.1
theorem checked033 : quarticRectangleCheck TrigTable.entry input rectangle033 = true := block0.1.2.2.1.1.2
theorem checked035 : quarticRectangleCheck TrigTable.entry input rectangle035 = true := block0.1.2.2.1.2.1
theorem checked037 : quarticRectangleCheck TrigTable.entry input rectangle037 = true := block0.1.2.2.1.2.2
theorem checked118 : quarticRectangleCheck TrigTable.entry input rectangle118 = true := block0.1.2.2.2.1.1
theorem checked187 : quarticRectangleCheck TrigTable.entry input rectangle187 = true := block0.1.2.2.2.1.2
theorem checked208 : quarticRectangleCheck TrigTable.entry input rectangle208 = true := block0.1.2.2.2.2.1
theorem checked209 : quarticRectangleCheck TrigTable.entry input rectangle209 = true := block0.1.2.2.2.2.2
theorem checked090 : quarticRectangleCheck TrigTable.entry input rectangle090 = true := block0.2.1.1.1.1.1
theorem checked119 : quarticRectangleCheck TrigTable.entry input rectangle119 = true := block0.2.1.1.1.1.2
theorem checked001 : quarticRectangleCheck TrigTable.entry input rectangle001 = true := block0.2.1.1.1.2.1
theorem checked004 : quarticRectangleCheck TrigTable.entry input rectangle004 = true := block0.2.1.1.1.2.2
theorem checked005 : quarticRectangleCheck TrigTable.entry input rectangle005 = true := block0.2.1.1.2.1.1
theorem checked210 : quarticRectangleCheck TrigTable.entry input rectangle210 = true := block0.2.1.1.2.1.2
theorem checked040 : quarticRectangleCheck TrigTable.entry input rectangle040 = true := block0.2.1.1.2.2.1
theorem checked120 : quarticRectangleCheck TrigTable.entry input rectangle120 = true := block0.2.1.1.2.2.2
theorem checked121 : quarticRectangleCheck TrigTable.entry input rectangle121 = true := block0.2.1.2.1.1.1
theorem checked087 : quarticRectangleCheck TrigTable.entry input rectangle087 = true := block0.2.1.2.1.1.2
theorem checked122 : quarticRectangleCheck TrigTable.entry input rectangle122 = true := block0.2.1.2.1.2.1
theorem checked123 : quarticRectangleCheck TrigTable.entry input rectangle123 = true := block0.2.1.2.1.2.2
theorem checked002 : quarticRectangleCheck TrigTable.entry input rectangle002 = true := block0.2.1.2.2.1.1
theorem checked003 : quarticRectangleCheck TrigTable.entry input rectangle003 = true := block0.2.1.2.2.1.2
theorem checked006 : quarticRectangleCheck TrigTable.entry input rectangle006 = true := block0.2.1.2.2.2.1
theorem checked007 : quarticRectangleCheck TrigTable.entry input rectangle007 = true := block0.2.1.2.2.2.2
theorem checked088 : quarticRectangleCheck TrigTable.entry input rectangle088 = true := block0.2.2.1.1.1.1
theorem checked124 : quarticRectangleCheck TrigTable.entry input rectangle124 = true := block0.2.2.1.1.1.2
theorem checked125 : quarticRectangleCheck TrigTable.entry input rectangle125 = true := block0.2.2.1.1.2.1
theorem checked038 : quarticRectangleCheck TrigTable.entry input rectangle038 = true := block0.2.2.1.1.2.2
theorem checked041 : quarticRectangleCheck TrigTable.entry input rectangle041 = true := block0.2.2.1.2.1.1
theorem checked126 : quarticRectangleCheck TrigTable.entry input rectangle126 = true := block0.2.2.1.2.1.2
theorem checked127 : quarticRectangleCheck TrigTable.entry input rectangle127 = true := block0.2.2.1.2.2.1
theorem checked008 : quarticRectangleCheck TrigTable.entry input rectangle008 = true := block0.2.2.1.2.2.2
theorem checked009 : quarticRectangleCheck TrigTable.entry input rectangle009 = true := block0.2.2.2.1.1.1
theorem checked012 : quarticRectangleCheck TrigTable.entry input rectangle012 = true := block0.2.2.2.1.1.2
theorem checked211 : quarticRectangleCheck TrigTable.entry input rectangle211 = true := block0.2.2.2.1.2.1
theorem checked039 : quarticRectangleCheck TrigTable.entry input rectangle039 = true := block0.2.2.2.1.2.2
theorem checked042 : quarticRectangleCheck TrigTable.entry input rectangle042 = true := block0.2.2.2.2.1.1
theorem checked128 : quarticRectangleCheck TrigTable.entry input rectangle128 = true := block0.2.2.2.2.1.2
theorem checked212 : quarticRectangleCheck TrigTable.entry input rectangle212 = true := block0.2.2.2.2.2.1
theorem checked043 : quarticRectangleCheck TrigTable.entry input rectangle043 = true := block0.2.2.2.2.2.2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem block64 : ((((((lit 88 92 120 128 = true ∧ lit 88 92 128 132 = true) ∧ (lit 88 96 88 96 = true ∧ lit 88 96 96 104 = true)) ∧ ((lit 88 96 104 112 = true ∧ lit 92 94 128 132 = true) ∧ (lit 92 96 84 88 = true ∧ lit 92 96 112 116 = true))) ∧ (((lit 92 96 116 120 = true ∧ lit 92 96 120 124 = true) ∧ (lit 92 96 124 128 = true ∧ lit 96 98 120 124 = true)) ∧ ((lit 96 98 124 128 = true ∧ lit 96 100 84 88 = true) ∧ (lit 96 100 104 112 = true ∧ lit 96 100 112 116 = true)))) ∧ ((((lit 96 100 116 120 = true ∧ lit 96 104 88 96 = true) ∧ (lit 96 104 96 104 = true ∧ lit 98 100 120 124 = true)) ∧ ((lit 100 102 116 120 = true ∧ lit 100 104 84 88 = true) ∧ (lit 100 104 104 112 = true ∧ lit 100 104 112 116 = true))) ∧ (((lit 104 106 112 116 = true ∧ lit 104 108 84 88 = true) ∧ (lit 104 108 104 108 = true ∧ lit 104 108 108 112 = true)) ∧ ((lit 104 112 88 96 = true ∧ lit 104 112 96 104 = true) ∧ (lit 106 108 112 116 = true ∧ lit 108 110 112 116 = true))))) ∧ (((((lit 108 110 128 132 = true ∧ lit 108 112 84 88 = true) ∧ (lit 108 112 104 108 = true ∧ lit 108 112 108 112 = true)) ∧ ((lit 110 112 112 116 = true ∧ lit 110 112 124 128 = true) ∧ (lit 110 112 128 132 = true ∧ lit 112 114 116 120 = true))) ∧ (((lit 112 114 120 124 = true ∧ lit 112 114 132 136 = true) ∧ (lit 112 116 84 88 = true ∧ lit 112 116 104 108 = true)) ∧ ((lit 112 116 108 112 = true ∧ lit 112 116 112 116 = true) ∧ (lit 112 116 124 128 = true ∧ lit 112 116 128 132 = true)))) ∧ ((((lit 112 120 88 96 = true ∧ lit 112 120 96 104 = true) ∧ (lit 114 116 116 120 = true ∧ lit 114 116 120 124 = true)) ∧ ((lit 114 116 132 136 = true ∧ lit 116 118 136 140 = true) ∧ (lit 116 120 104 108 = true ∧ lit 116 120 108 112 = true))) ∧ (((lit 116 120 112 116 = true ∧ lit 116 120 116 120 = true) ∧ (lit 116 120 120 128 = true ∧ lit 116 120 128 136 = true)) ∧ ((lit 118 120 136 140 = true ∧ lit 120 124 88 96 = true) ∧ (lit 120 124 104 112 = true ∧ lit 120 124 112 120 = true)))))) := by
  decide +kernel
theorem checked044 : quarticRectangleCheck TrigTable.entry input rectangle044 = true := block64.1.1.1.1.1.1
theorem checked129 : quarticRectangleCheck TrigTable.entry input rectangle129 = true := block64.1.1.1.1.1.2
theorem checked000 : quarticRectangleCheck TrigTable.entry input rectangle000 = true := block64.1.1.1.1.2.1
theorem checked010 : quarticRectangleCheck TrigTable.entry input rectangle010 = true := block64.1.1.1.1.2.2
theorem checked011 : quarticRectangleCheck TrigTable.entry input rectangle011 = true := block64.1.1.1.2.1.1
theorem checked213 : quarticRectangleCheck TrigTable.entry input rectangle213 = true := block64.1.1.1.2.1.2
theorem checked089 : quarticRectangleCheck TrigTable.entry input rectangle089 = true := block64.1.1.1.2.2.1
theorem checked091 : quarticRectangleCheck TrigTable.entry input rectangle091 = true := block64.1.1.1.2.2.2
theorem checked092 : quarticRectangleCheck TrigTable.entry input rectangle092 = true := block64.1.1.2.1.1.1
theorem checked093 : quarticRectangleCheck TrigTable.entry input rectangle093 = true := block64.1.1.2.1.1.2
theorem checked094 : quarticRectangleCheck TrigTable.entry input rectangle094 = true := block64.1.1.2.1.2.1
theorem checked192 : quarticRectangleCheck TrigTable.entry input rectangle192 = true := block64.1.1.2.1.2.2
theorem checked194 : quarticRectangleCheck TrigTable.entry input rectangle194 = true := block64.1.1.2.2.1.1
theorem checked095 : quarticRectangleCheck TrigTable.entry input rectangle095 = true := block64.1.1.2.2.1.2
theorem checked046 : quarticRectangleCheck TrigTable.entry input rectangle046 = true := block64.1.1.2.2.2.1
theorem checked106 : quarticRectangleCheck TrigTable.entry input rectangle106 = true := block64.1.1.2.2.2.2
theorem checked107 : quarticRectangleCheck TrigTable.entry input rectangle107 = true := block64.1.2.1.1.1.1
theorem checked013 : quarticRectangleCheck TrigTable.entry input rectangle013 = true := block64.1.2.1.1.1.2
theorem checked016 : quarticRectangleCheck TrigTable.entry input rectangle016 = true := block64.1.2.1.1.2.1
theorem checked193 : quarticRectangleCheck TrigTable.entry input rectangle193 = true := block64.1.2.1.1.2.2
theorem checked191 : quarticRectangleCheck TrigTable.entry input rectangle191 = true := block64.1.2.1.2.1.1
theorem checked096 : quarticRectangleCheck TrigTable.entry input rectangle096 = true := block64.1.2.1.2.1.2
theorem checked047 : quarticRectangleCheck TrigTable.entry input rectangle047 = true := block64.1.2.1.2.2.1
theorem checked108 : quarticRectangleCheck TrigTable.entry input rectangle108 = true := block64.1.2.1.2.2.2
theorem checked195 : quarticRectangleCheck TrigTable.entry input rectangle195 = true := block64.1.2.2.1.1.1
theorem checked097 : quarticRectangleCheck TrigTable.entry input rectangle097 = true := block64.1.2.2.1.1.2
theorem checked102 : quarticRectangleCheck TrigTable.entry input rectangle102 = true := block64.1.2.2.1.2.1
theorem checked103 : quarticRectangleCheck TrigTable.entry input rectangle103 = true := block64.1.2.2.1.2.2
theorem checked014 : quarticRectangleCheck TrigTable.entry input rectangle014 = true := block64.1.2.2.2.1.1
theorem checked017 : quarticRectangleCheck TrigTable.entry input rectangle017 = true := block64.1.2.2.2.1.2
theorem checked196 : quarticRectangleCheck TrigTable.entry input rectangle196 = true := block64.1.2.2.2.2.1
theorem checked197 : quarticRectangleCheck TrigTable.entry input rectangle197 = true := block64.1.2.2.2.2.2
theorem checked214 : quarticRectangleCheck TrigTable.entry input rectangle214 = true := block64.2.1.1.1.1.1
theorem checked098 : quarticRectangleCheck TrigTable.entry input rectangle098 = true := block64.2.1.1.1.1.2
theorem checked104 : quarticRectangleCheck TrigTable.entry input rectangle104 = true := block64.2.1.1.1.2.1
theorem checked105 : quarticRectangleCheck TrigTable.entry input rectangle105 = true := block64.2.1.1.1.2.2
theorem checked198 : quarticRectangleCheck TrigTable.entry input rectangle198 = true := block64.2.1.1.2.1.1
theorem checked199 : quarticRectangleCheck TrigTable.entry input rectangle199 = true := block64.2.1.1.2.1.2
theorem checked215 : quarticRectangleCheck TrigTable.entry input rectangle215 = true := block64.2.1.1.2.2.1
theorem checked200 : quarticRectangleCheck TrigTable.entry input rectangle200 = true := block64.2.1.1.2.2.2
theorem checked202 : quarticRectangleCheck TrigTable.entry input rectangle202 = true := block64.2.1.2.1.1.1
theorem checked216 : quarticRectangleCheck TrigTable.entry input rectangle216 = true := block64.2.1.2.1.1.2
theorem checked099 : quarticRectangleCheck TrigTable.entry input rectangle099 = true := block64.2.1.2.1.2.1
theorem checked109 : quarticRectangleCheck TrigTable.entry input rectangle109 = true := block64.2.1.2.1.2.2
theorem checked110 : quarticRectangleCheck TrigTable.entry input rectangle110 = true := block64.2.1.2.2.1.1
theorem checked113 : quarticRectangleCheck TrigTable.entry input rectangle113 = true := block64.2.1.2.2.1.2
theorem checked116 : quarticRectangleCheck TrigTable.entry input rectangle116 = true := block64.2.1.2.2.2.1
theorem checked130 : quarticRectangleCheck TrigTable.entry input rectangle130 = true := block64.2.1.2.2.2.2
theorem checked015 : quarticRectangleCheck TrigTable.entry input rectangle015 = true := block64.2.2.1.1.1.1
theorem checked018 : quarticRectangleCheck TrigTable.entry input rectangle018 = true := block64.2.2.1.1.1.2
theorem checked201 : quarticRectangleCheck TrigTable.entry input rectangle201 = true := block64.2.2.1.1.2.1
theorem checked203 : quarticRectangleCheck TrigTable.entry input rectangle203 = true := block64.2.2.1.1.2.2
theorem checked217 : quarticRectangleCheck TrigTable.entry input rectangle217 = true := block64.2.2.1.2.1.1
theorem checked218 : quarticRectangleCheck TrigTable.entry input rectangle218 = true := block64.2.2.1.2.1.2
theorem checked111 : quarticRectangleCheck TrigTable.entry input rectangle111 = true := block64.2.2.1.2.2.1
theorem checked112 : quarticRectangleCheck TrigTable.entry input rectangle112 = true := block64.2.2.1.2.2.2
theorem checked114 : quarticRectangleCheck TrigTable.entry input rectangle114 = true := block64.2.2.2.1.1.1
theorem checked115 : quarticRectangleCheck TrigTable.entry input rectangle115 = true := block64.2.2.2.1.1.2
theorem checked050 : quarticRectangleCheck TrigTable.entry input rectangle050 = true := block64.2.2.2.1.2.1
theorem checked053 : quarticRectangleCheck TrigTable.entry input rectangle053 = true := block64.2.2.2.1.2.2
theorem checked219 : quarticRectangleCheck TrigTable.entry input rectangle219 = true := block64.2.2.2.2.1.1
theorem checked045 : quarticRectangleCheck TrigTable.entry input rectangle045 = true := block64.2.2.2.2.1.2
theorem checked048 : quarticRectangleCheck TrigTable.entry input rectangle048 = true := block64.2.2.2.2.2.1
theorem checked051 : quarticRectangleCheck TrigTable.entry input rectangle051 = true := block64.2.2.2.2.2.2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem block128 : ((((((lit 120 124 136 140 = true ∧ lit 120 128 96 104 = true) ∧ (lit 120 128 120 128 = true ∧ lit 120 128 128 136 = true)) ∧ ((lit 122 124 140 144 = true ∧ lit 124 128 88 92 = true) ∧ (lit 124 128 92 96 = true ∧ lit 124 128 104 112 = true))) ∧ (((lit 124 128 112 120 = true ∧ lit 124 128 136 140 = true) ∧ (lit 124 128 140 144 = true ∧ lit 128 130 144 148 = true)) ∧ ((lit 128 132 92 96 = true ∧ lit 128 132 96 104 = true) ∧ (lit 128 132 136 144 = true ∧ lit 128 136 104 112 = true)))) ∧ ((((lit 128 136 112 120 = true ∧ lit 128 136 120 128 = true) ∧ (lit 128 136 128 136 = true ∧ lit 130 132 144 148 = true)) ∧ ((lit 132 134 92 96 = true ∧ lit 132 136 96 104 = true) ∧ (lit 132 136 136 144 = true ∧ lit 132 136 144 148 = true))) ∧ (((lit 136 138 96 100 = true ∧ lit 136 138 144 148 = true) ∧ (lit 136 140 100 104 = true ∧ lit 136 140 104 112 = true)) ∧ ((lit 136 140 136 140 = true ∧ lit 136 140 140 144 = true) ∧ (lit 136 144 112 120 = true ∧ lit 136 144 120 128 = true))))) ∧ (((((lit 136 144 128 136 = true ∧ lit 138 140 96 100 = true) ∧ (lit 138 140 144 148 = true ∧ lit 140 142 100 104 = true)) ∧ ((lit 140 142 144 148 = true ∧ lit 140 144 104 112 = true) ∧ (lit 140 144 136 140 = true ∧ lit 140 144 140 144 = true))) ∧ (((lit 142 144 100 104 = true ∧ lit 144 146 104 108 = true) ∧ (lit 144 146 140 144 = true ∧ lit 144 148 108 112 = true)) ∧ ((lit 144 148 112 120 = true ∧ lit 144 148 128 136 = true) ∧ (lit 144 148 136 140 = true ∧ lit 144 152 120 128 = true)))) ∧ ((((lit 146 148 104 108 = true ∧ lit 148 150 136 140 = true) ∧ (lit 148 152 108 112 = true ∧ lit 148 152 112 120 = true)) ∧ ((lit 148 152 128 136 = true ∧ lit 150 152 136 140 = true) ∧ (lit 152 154 152 156 = true ∧ lit 152 156 112 116 = true))) ∧ (((lit 152 156 116 120 = true ∧ lit 152 156 120 128 = true) ∧ (lit 152 156 128 132 = true ∧ lit 152 156 132 136 = true)) ∧ ((lit 154 156 152 156 = true ∧ lit 156 158 132 136 = true) ∧ (lit 156 158 152 156 = true ∧ lit 156 158 156 160 = true)))))) := by
  decide +kernel
theorem checked131 : quarticRectangleCheck TrigTable.entry input rectangle131 = true := block128.1.1.1.1.1.1
theorem checked019 : quarticRectangleCheck TrigTable.entry input rectangle019 = true := block128.1.1.1.1.1.2
theorem checked020 : quarticRectangleCheck TrigTable.entry input rectangle020 = true := block128.1.1.1.1.2.1
theorem checked021 : quarticRectangleCheck TrigTable.entry input rectangle021 = true := block128.1.1.1.1.2.2
theorem checked220 : quarticRectangleCheck TrigTable.entry input rectangle220 = true := block128.1.1.1.2.1.1
theorem checked100 : quarticRectangleCheck TrigTable.entry input rectangle100 = true := block128.1.1.1.2.1.2
theorem checked101 : quarticRectangleCheck TrigTable.entry input rectangle101 = true := block128.1.1.1.2.2.1
theorem checked049 : quarticRectangleCheck TrigTable.entry input rectangle049 = true := block128.1.1.1.2.2.2
theorem checked052 : quarticRectangleCheck TrigTable.entry input rectangle052 = true := block128.1.1.2.1.1.1
theorem checked132 : quarticRectangleCheck TrigTable.entry input rectangle132 = true := block128.1.1.2.1.1.2
theorem checked133 : quarticRectangleCheck TrigTable.entry input rectangle133 = true := block128.1.1.2.1.2.1
theorem checked237 : quarticRectangleCheck TrigTable.entry input rectangle237 = true := block128.1.1.2.1.2.2
theorem checked134 : quarticRectangleCheck TrigTable.entry input rectangle134 = true := block128.1.1.2.2.1.1
theorem checked054 : quarticRectangleCheck TrigTable.entry input rectangle054 = true := block128.1.1.2.2.1.2
theorem checked062 : quarticRectangleCheck TrigTable.entry input rectangle062 = true := block128.1.1.2.2.2.1
theorem checked022 : quarticRectangleCheck TrigTable.entry input rectangle022 = true := block128.1.1.2.2.2.2
theorem checked023 : quarticRectangleCheck TrigTable.entry input rectangle023 = true := block128.1.2.1.1.1.1
theorem checked024 : quarticRectangleCheck TrigTable.entry input rectangle024 = true := block128.1.2.1.1.1.2
theorem checked028 : quarticRectangleCheck TrigTable.entry input rectangle028 = true := block128.1.2.1.1.2.1
theorem checked238 : quarticRectangleCheck TrigTable.entry input rectangle238 = true := block128.1.2.1.1.2.2
theorem checked221 : quarticRectangleCheck TrigTable.entry input rectangle221 = true := block128.1.2.1.2.1.1
theorem checked055 : quarticRectangleCheck TrigTable.entry input rectangle055 = true := block128.1.2.1.2.1.2
theorem checked063 : quarticRectangleCheck TrigTable.entry input rectangle063 = true := block128.1.2.1.2.2.1
theorem checked147 : quarticRectangleCheck TrigTable.entry input rectangle147 = true := block128.1.2.1.2.2.2
theorem checked222 : quarticRectangleCheck TrigTable.entry input rectangle222 = true := block128.1.2.2.1.1.1
theorem checked239 : quarticRectangleCheck TrigTable.entry input rectangle239 = true := block128.1.2.2.1.1.2
theorem checked135 : quarticRectangleCheck TrigTable.entry input rectangle135 = true := block128.1.2.2.1.2.1
theorem checked056 : quarticRectangleCheck TrigTable.entry input rectangle056 = true := block128.1.2.2.1.2.2
theorem checked143 : quarticRectangleCheck TrigTable.entry input rectangle143 = true := block128.1.2.2.2.1.1
theorem checked144 : quarticRectangleCheck TrigTable.entry input rectangle144 = true := block128.1.2.2.2.1.2
theorem checked025 : quarticRectangleCheck TrigTable.entry input rectangle025 = true := block128.1.2.2.2.2.1
theorem checked026 : quarticRectangleCheck TrigTable.entry input rectangle026 = true := block128.1.2.2.2.2.2
theorem checked029 : quarticRectangleCheck TrigTable.entry input rectangle029 = true := block128.2.1.1.1.1.1
theorem checked223 : quarticRectangleCheck TrigTable.entry input rectangle223 = true := block128.2.1.1.1.1.2
theorem checked240 : quarticRectangleCheck TrigTable.entry input rectangle240 = true := block128.2.1.1.1.2.1
theorem checked224 : quarticRectangleCheck TrigTable.entry input rectangle224 = true := block128.2.1.1.1.2.2
theorem checked241 : quarticRectangleCheck TrigTable.entry input rectangle241 = true := block128.2.1.1.2.1.1
theorem checked057 : quarticRectangleCheck TrigTable.entry input rectangle057 = true := block128.2.1.1.2.1.2
theorem checked145 : quarticRectangleCheck TrigTable.entry input rectangle145 = true := block128.2.1.1.2.2.1
theorem checked146 : quarticRectangleCheck TrigTable.entry input rectangle146 = true := block128.2.1.1.2.2.2
theorem checked225 : quarticRectangleCheck TrigTable.entry input rectangle225 = true := block128.2.1.2.1.1.1
theorem checked226 : quarticRectangleCheck TrigTable.entry input rectangle226 = true := block128.2.1.2.1.1.2
theorem checked242 : quarticRectangleCheck TrigTable.entry input rectangle242 = true := block128.2.1.2.1.2.1
theorem checked136 : quarticRectangleCheck TrigTable.entry input rectangle136 = true := block128.2.1.2.1.2.2
theorem checked058 : quarticRectangleCheck TrigTable.entry input rectangle058 = true := block128.2.1.2.2.1.1
theorem checked064 : quarticRectangleCheck TrigTable.entry input rectangle064 = true := block128.2.1.2.2.1.2
theorem checked148 : quarticRectangleCheck TrigTable.entry input rectangle148 = true := block128.2.1.2.2.2.1
theorem checked027 : quarticRectangleCheck TrigTable.entry input rectangle027 = true := block128.2.1.2.2.2.2
theorem checked227 : quarticRectangleCheck TrigTable.entry input rectangle227 = true := block128.2.2.1.1.1.1
theorem checked243 : quarticRectangleCheck TrigTable.entry input rectangle243 = true := block128.2.2.1.1.1.2
theorem checked137 : quarticRectangleCheck TrigTable.entry input rectangle137 = true := block128.2.2.1.1.2.1
theorem checked059 : quarticRectangleCheck TrigTable.entry input rectangle059 = true := block128.2.2.1.1.2.2
theorem checked065 : quarticRectangleCheck TrigTable.entry input rectangle065 = true := block128.2.2.1.2.1.1
theorem checked244 : quarticRectangleCheck TrigTable.entry input rectangle244 = true := block128.2.2.1.2.1.2
theorem checked246 : quarticRectangleCheck TrigTable.entry input rectangle246 = true := block128.2.2.1.2.2.1
theorem checked138 : quarticRectangleCheck TrigTable.entry input rectangle138 = true := block128.2.2.1.2.2.2
theorem checked139 : quarticRectangleCheck TrigTable.entry input rectangle139 = true := block128.2.2.2.1.1.1
theorem checked060 : quarticRectangleCheck TrigTable.entry input rectangle060 = true := block128.2.2.2.1.1.2
theorem checked149 : quarticRectangleCheck TrigTable.entry input rectangle149 = true := block128.2.2.2.1.2.1
theorem checked150 : quarticRectangleCheck TrigTable.entry input rectangle150 = true := block128.2.2.2.1.2.2
theorem checked247 : quarticRectangleCheck TrigTable.entry input rectangle247 = true := block128.2.2.2.2.1.1
theorem checked245 : quarticRectangleCheck TrigTable.entry input rectangle245 = true := block128.2.2.2.2.1.2
theorem checked248 : quarticRectangleCheck TrigTable.entry input rectangle248 = true := block128.2.2.2.2.2.1
theorem checked250 : quarticRectangleCheck TrigTable.entry input rectangle250 = true := block128.2.2.2.2.2.2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem block192 : ((((((lit 156 160 116 120 = true ∧ lit 156 160 120 128 = true) ∧ (lit 156 160 128 132 = true ∧ lit 158 160 152 156 = true)) ∧ ((lit 158 160 156 160 = true ∧ lit 160 162 120 124 = true) ∧ (lit 160 162 124 128 = true ∧ lit 160 162 128 132 = true))) ∧ (((lit 160 164 152 156 = true ∧ lit 160 164 156 160 = true) ∧ (lit 162 164 124 128 = true ∧ lit 164 166 148 152 = true)) ∧ ((lit 164 168 152 156 = true ∧ lit 164 168 156 160 = true) ∧ (lit 166 168 148 152 = true ∧ lit 168 170 144 148 = true)))) ∧ ((((lit 168 172 148 152 = true ∧ lit 168 172 152 160 = true) ∧ (lit 170 172 144 148 = true ∧ lit 172 176 140 144 = true)) ∧ ((lit 172 176 144 148 = true ∧ lit 172 176 148 152 = true) ∧ (lit 172 176 152 160 = true ∧ lit 174 176 136 140 = true))) ∧ (((lit 176 180 136 140 = true ∧ lit 176 180 140 144 = true) ∧ (lit 176 180 144 152 = true ∧ lit 176 180 152 160 = true)) ∧ ((lit 178 180 132 136 = true ∧ lit 180 184 132 136 = true) ∧ (lit 180 184 136 140 = true ∧ lit 180 184 140 144 = true))))) ∧ (((((lit 180 184 144 152 = true ∧ lit 180 184 152 160 = true) ∧ (lit 182 184 128 132 = true ∧ lit 184 188 128 132 = true)) ∧ ((lit 184 188 132 136 = true ∧ lit 184 188 136 144 = true) ∧ (lit 184 188 152 156 = true ∧ lit 184 188 156 160 = true))) ∧ (((lit 184 192 144 152 = true ∧ lit 188 192 128 132 = true) ∧ (lit 188 192 132 136 = true ∧ lit 188 192 136 144 = true)) ∧ ((lit 188 192 152 156 = true ∧ lit 192 194 124 128 = true) ∧ (lit 192 196 128 136 = true ∧ lit 192 196 152 156 = true)))) ∧ ((((lit 192 200 136 144 = true ∧ lit 192 200 144 152 = true) ∧ (lit 194 196 124 128 = true ∧ lit 196 198 152 156 = true)) ∧ ((lit 196 200 124 128 = true ∧ lit 196 200 128 136 = true) ∧ (lit 200 204 124 128 = true ∧ lit 200 204 128 136 = true))) ∧ (((lit 200 204 136 144 = true ∧ lit 200 204 144 148 = true) ∧ (lit 200 204 148 152 = true ∧ lit 204 206 124 128 = true)) ∧ ((lit 204 206 148 152 = true ∧ lit 204 208 128 132 = true) ∧ (lit 204 208 132 136 = true ∧ lit 204 208 136 144 = true)))))) := by
  decide +kernel
theorem checked140 : quarticRectangleCheck TrigTable.entry input rectangle140 = true := block192.1.1.1.1.1.1
theorem checked061 : quarticRectangleCheck TrigTable.entry input rectangle061 = true := block192.1.1.1.1.1.2
theorem checked151 : quarticRectangleCheck TrigTable.entry input rectangle151 = true := block192.1.1.1.1.2.1
theorem checked249 : quarticRectangleCheck TrigTable.entry input rectangle249 = true := block192.1.1.1.1.2.2
theorem checked251 : quarticRectangleCheck TrigTable.entry input rectangle251 = true := block192.1.1.1.2.1.1
theorem checked228 : quarticRectangleCheck TrigTable.entry input rectangle228 = true := block192.1.1.1.2.1.2
theorem checked229 : quarticRectangleCheck TrigTable.entry input rectangle229 = true := block192.1.1.1.2.2.1
theorem checked252 : quarticRectangleCheck TrigTable.entry input rectangle252 = true := block192.1.1.1.2.2.2
theorem checked153 : quarticRectangleCheck TrigTable.entry input rectangle153 = true := block192.1.1.2.1.1.1
theorem checked154 : quarticRectangleCheck TrigTable.entry input rectangle154 = true := block192.1.1.2.1.1.2
theorem checked230 : quarticRectangleCheck TrigTable.entry input rectangle230 = true := block192.1.1.2.1.2.1
theorem checked254 : quarticRectangleCheck TrigTable.entry input rectangle254 = true := block192.1.1.2.1.2.2
theorem checked155 : quarticRectangleCheck TrigTable.entry input rectangle155 = true := block192.1.1.2.2.1.1
theorem checked156 : quarticRectangleCheck TrigTable.entry input rectangle156 = true := block192.1.1.2.2.1.2
theorem checked255 : quarticRectangleCheck TrigTable.entry input rectangle255 = true := block192.1.1.2.2.2.1
theorem checked256 : quarticRectangleCheck TrigTable.entry input rectangle256 = true := block192.1.1.2.2.2.2
theorem checked157 : quarticRectangleCheck TrigTable.entry input rectangle157 = true := block192.1.2.1.1.1.1
theorem checked066 : quarticRectangleCheck TrigTable.entry input rectangle066 = true := block192.1.2.1.1.1.2
theorem checked257 : quarticRectangleCheck TrigTable.entry input rectangle257 = true := block192.1.2.1.1.2.1
theorem checked152 : quarticRectangleCheck TrigTable.entry input rectangle152 = true := block192.1.2.1.1.2.2
theorem checked158 : quarticRectangleCheck TrigTable.entry input rectangle158 = true := block192.1.2.1.2.1.1
theorem checked159 : quarticRectangleCheck TrigTable.entry input rectangle159 = true := block192.1.2.1.2.1.2
theorem checked067 : quarticRectangleCheck TrigTable.entry input rectangle067 = true := block192.1.2.1.2.2.1
theorem checked253 : quarticRectangleCheck TrigTable.entry input rectangle253 = true := block192.1.2.1.2.2.2
theorem checked161 : quarticRectangleCheck TrigTable.entry input rectangle161 = true := block192.1.2.2.1.1.1
theorem checked162 : quarticRectangleCheck TrigTable.entry input rectangle162 = true := block192.1.2.2.1.1.2
theorem checked070 : quarticRectangleCheck TrigTable.entry input rectangle070 = true := block192.1.2.2.1.2.1
theorem checked072 : quarticRectangleCheck TrigTable.entry input rectangle072 = true := block192.1.2.2.1.2.2
theorem checked258 : quarticRectangleCheck TrigTable.entry input rectangle258 = true := block192.1.2.2.2.1.1
theorem checked160 : quarticRectangleCheck TrigTable.entry input rectangle160 = true := block192.1.2.2.2.1.2
theorem checked163 : quarticRectangleCheck TrigTable.entry input rectangle163 = true := block192.1.2.2.2.2.1
theorem checked164 : quarticRectangleCheck TrigTable.entry input rectangle164 = true := block192.1.2.2.2.2.2
theorem checked071 : quarticRectangleCheck TrigTable.entry input rectangle071 = true := block192.2.1.1.1.1.1
theorem checked073 : quarticRectangleCheck TrigTable.entry input rectangle073 = true := block192.2.1.1.1.1.2
theorem checked259 : quarticRectangleCheck TrigTable.entry input rectangle259 = true := block192.2.1.1.1.2.1
theorem checked165 : quarticRectangleCheck TrigTable.entry input rectangle165 = true := block192.2.1.1.1.2.2
theorem checked166 : quarticRectangleCheck TrigTable.entry input rectangle166 = true := block192.2.1.1.2.1.1
theorem checked068 : quarticRectangleCheck TrigTable.entry input rectangle068 = true := block192.2.1.1.2.1.2
theorem checked169 : quarticRectangleCheck TrigTable.entry input rectangle169 = true := block192.2.1.1.2.2.1
theorem checked170 : quarticRectangleCheck TrigTable.entry input rectangle170 = true := block192.2.1.1.2.2.2
theorem checked030 : quarticRectangleCheck TrigTable.entry input rectangle030 = true := block192.2.1.2.1.1.1
theorem checked167 : quarticRectangleCheck TrigTable.entry input rectangle167 = true := block192.2.1.2.1.1.2
theorem checked168 : quarticRectangleCheck TrigTable.entry input rectangle168 = true := block192.2.1.2.1.2.1
theorem checked069 : quarticRectangleCheck TrigTable.entry input rectangle069 = true := block192.2.1.2.1.2.2
theorem checked171 : quarticRectangleCheck TrigTable.entry input rectangle171 = true := block192.2.1.2.2.1.1
theorem checked231 : quarticRectangleCheck TrigTable.entry input rectangle231 = true := block192.2.1.2.2.1.2
theorem checked074 : quarticRectangleCheck TrigTable.entry input rectangle074 = true := block192.2.1.2.2.2.1
theorem checked174 : quarticRectangleCheck TrigTable.entry input rectangle174 = true := block192.2.1.2.2.2.2
theorem checked031 : quarticRectangleCheck TrigTable.entry input rectangle031 = true := block192.2.2.1.1.1.1
theorem checked032 : quarticRectangleCheck TrigTable.entry input rectangle032 = true := block192.2.2.1.1.1.2
theorem checked232 : quarticRectangleCheck TrigTable.entry input rectangle232 = true := block192.2.2.1.1.2.1
theorem checked260 : quarticRectangleCheck TrigTable.entry input rectangle260 = true := block192.2.2.1.1.2.2
theorem checked141 : quarticRectangleCheck TrigTable.entry input rectangle141 = true := block192.2.2.1.2.1.1
theorem checked075 : quarticRectangleCheck TrigTable.entry input rectangle075 = true := block192.2.2.1.2.1.2
theorem checked142 : quarticRectangleCheck TrigTable.entry input rectangle142 = true := block192.2.2.1.2.2.1
theorem checked076 : quarticRectangleCheck TrigTable.entry input rectangle076 = true := block192.2.2.1.2.2.2
theorem checked077 : quarticRectangleCheck TrigTable.entry input rectangle077 = true := block192.2.2.2.1.1.1
theorem checked175 : quarticRectangleCheck TrigTable.entry input rectangle175 = true := block192.2.2.2.1.1.2
theorem checked176 : quarticRectangleCheck TrigTable.entry input rectangle176 = true := block192.2.2.2.1.2.1
theorem checked233 : quarticRectangleCheck TrigTable.entry input rectangle233 = true := block192.2.2.2.1.2.2
theorem checked261 : quarticRectangleCheck TrigTable.entry input rectangle261 = true := block192.2.2.2.2.1.1
theorem checked172 : quarticRectangleCheck TrigTable.entry input rectangle172 = true := block192.2.2.2.2.1.2
theorem checked173 : quarticRectangleCheck TrigTable.entry input rectangle173 = true := block192.2.2.2.2.2.1
theorem checked078 : quarticRectangleCheck TrigTable.entry input rectangle078 = true := block192.2.2.2.2.2.2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem block256 : ((((lit 204 208 144 148 = true ∧ lit 206 208 124 128 = true) ∧ (lit 208 210 124 128 = true ∧ (lit 208 210 144 148 = true ∧ lit 208 212 128 132 = true))) ∧ ((lit 208 212 132 136 = true ∧ lit 208 212 136 144 = true) ∧ (lit 210 212 124 128 = true ∧ (lit 210 212 144 148 = true ∧ lit 212 214 128 132 = true)))) ∧ (((lit 212 216 132 136 = true ∧ lit 212 216 136 140 = true) ∧ (lit 212 216 140 144 = true ∧ (lit 214 216 128 132 = true ∧ lit 216 218 128 132 = true))) ∧ ((lit 216 218 132 136 = true ∧ lit 216 218 136 140 = true) ∧ (lit 218 220 132 136 = true ∧ (lit 218 220 136 140 = true ∧ lit 220 222 132 136 = true))))) := by
  decide +kernel
theorem checked177 : quarticRectangleCheck TrigTable.entry input rectangle177 = true := block256.1.1.1.1
theorem checked234 : quarticRectangleCheck TrigTable.entry input rectangle234 = true := block256.1.1.1.2
theorem checked235 : quarticRectangleCheck TrigTable.entry input rectangle235 = true := block256.1.1.2.1
theorem checked270 : quarticRectangleCheck TrigTable.entry input rectangle270 = true := block256.1.1.2.2.1
theorem checked178 : quarticRectangleCheck TrigTable.entry input rectangle178 = true := block256.1.1.2.2.2
theorem checked179 : quarticRectangleCheck TrigTable.entry input rectangle179 = true := block256.1.2.1.1
theorem checked079 : quarticRectangleCheck TrigTable.entry input rectangle079 = true := block256.1.2.1.2
theorem checked236 : quarticRectangleCheck TrigTable.entry input rectangle236 = true := block256.1.2.2.1
theorem checked271 : quarticRectangleCheck TrigTable.entry input rectangle271 = true := block256.1.2.2.2.1
theorem checked262 : quarticRectangleCheck TrigTable.entry input rectangle262 = true := block256.1.2.2.2.2
theorem checked180 : quarticRectangleCheck TrigTable.entry input rectangle180 = true := block256.2.1.1.1
theorem checked181 : quarticRectangleCheck TrigTable.entry input rectangle181 = true := block256.2.1.1.2
theorem checked182 : quarticRectangleCheck TrigTable.entry input rectangle182 = true := block256.2.1.2.1
theorem checked263 : quarticRectangleCheck TrigTable.entry input rectangle263 = true := block256.2.1.2.2.1
theorem checked264 : quarticRectangleCheck TrigTable.entry input rectangle264 = true := block256.2.1.2.2.2
theorem checked265 : quarticRectangleCheck TrigTable.entry input rectangle265 = true := block256.2.2.1.1
theorem checked268 : quarticRectangleCheck TrigTable.entry input rectangle268 = true := block256.2.2.1.2
theorem checked266 : quarticRectangleCheck TrigTable.entry input rectangle266 = true := block256.2.2.2.1
theorem checked269 : quarticRectangleCheck TrigTable.entry input rectangle269 = true := block256.2.2.2.2.1
theorem checked267 : quarticRectangleCheck TrigTable.entry input rectangle267 = true := block256.2.2.2.2.2
end EHP.QuarticCertificates.S2P032To036
end
